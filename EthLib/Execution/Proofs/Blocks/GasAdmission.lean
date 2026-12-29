module

public import EthLib.Execution.Proofs.Blocks.TransactionsFromAccessList
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.StateGas

/-!
# Proofs: gas admission for consecutive groups of transactions

From Glamsterdam, runs alone pass the gas checks in order exactly when their combined summary fits.

The access-list model then succeeds, with the final gas counts and receipts in block order.

Sources: [EIP-7928][bal], EIP-8037 [validation][validation] and [charges][charges].

Also [EIP-7778][refunds] for refunds and [EIP-4844][blobs] for blob gas.

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#abstract
[validation]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-validation
[charges]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#integration-with-eip-7778
[refunds]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7778.md#gas-accounting-changes
[blobs]: https://eips.ethereum.org/EIPS/eip-4844#execution-layer-validation
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.State (BlockState State)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- A transaction with its own starting state and the results to check. -/
structure IndependentTransaction where
  /-- The block state that the transaction starts from. -/
  block : BlockState
  /-- The transaction. -/
  tx : Transaction
  /-- What the inclusion check returns. -/
  included : Included
  /-- What the run leaves. -/
  out : TransactionOutput

/-- The inclusion check and the run give the stated results at the given block counts. -/
def IndependentTransaction.Passes (r : IndependentTransaction) (env : BlockEnvironment fork)
    (used : BlockGas) : Prop :=
  checkInclusion env.chainId env used (.ofBlock r.block) r.tx = .ok r.included ∧
    processTransaction env r.block r.included r.tx = .ok r.out

/-- Check the results in block order, passing only the three block gas counts between runs. -/
def AdmittedInOrder (env : BlockEnvironment fork) (used : BlockGas) :
    List IndependentTransaction → BlockGas → Prop
  | [], final => final = used
  | r :: rs, final => r.Passes env used ∧ AdmittedInOrder env (used.add r.out.blockGas) rs final

/-- The gas a group spends and the gas it needs at entry. -/
structure GasSummary where
  /-- The amounts to add to the three block counts. -/
  spent : BlockGas
  /-- The largest sum of an execution reservation and the execution charges before it. -/
  executionNeeded : Nat
  /-- The largest sum of a state reservation and the state charges before it. -/
  stateNeeded : Nat

namespace GasSummary

/-- An empty group spends and needs no gas. -/
def empty : GasSummary := { spent := .zero, executionNeeded := 0, stateNeeded := 0 }

/-- Combine consecutive groups, with the first group on the left. -/
def combine (a b : GasSummary) : GasSummary :=
  { spent := a.spent.add b.spent
    -- The second group starts after the first has paid its charges.
    executionNeeded := max a.executionNeeded (a.spent.execution + b.executionNeeded)
    stateNeeded := max a.stateNeeded (a.spent.state + b.stateNeeded) }

/-- Regrouping consecutive summaries preserves both charges and reservations. -/
theorem combine_assoc (a b c : GasSummary) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  simp only [combine, BlockGas.add, ← Nat.add_max_add_left, Nat.max_assoc, Nat.add_assoc]

/-- Summarize the block charges and reservations of a group in block order, from Glamsterdam.

Before Glamsterdam no check reads the state gas reservation. -/
def ofList (fork : Fork) (rs : List IndependentTransaction) : GasSummary :=
  rs.foldr (fun r rest =>
    -- From Glamsterdam, only the execution reservation has the `2^24` cap of EIP-7825 (EIP-8037).
    combine { spent := r.out.blockGas, executionNeeded := executionCapacity fork r.tx,
              stateNeeded := r.tx.gas.toNat } rest) empty

/-- Splitting a group at any position gives the same summary. -/
theorem ofList_append (fork : Fork) (xs ys : List IndependentTransaction) :
    ofList fork (xs ++ ys) = (ofList fork xs).combine (ofList fork ys) := by
  induction xs with
  | nil => simp [ofList, combine, empty, BlockGas.zero, BlockGas.add]
  | cons r rs ih =>
    simp only [List.cons_append, ofList, List.foldr_cons] at ih ⊢
    rw [ih, combine_assoc]

/-- Combining the parts in order gives the same summary for any partition. -/
theorem ofList_flatten (fork : Fork) (groups : List (List IndependentTransaction)) :
    ofList fork groups.flatten = (groups.map (ofList fork)).foldr combine empty := by
  induction groups with
  | nil => rfl
  | cons group groups ih => rw [List.flatten_cons, ofList_append, ih]; rfl

/-- The reservations fit after the gas already spent, and the blob charges fit in the blob limit. -/
def Fits (s : GasSummary) (env : BlockEnvironment fork) (used : BlockGas) : Prop :=
  used.execution + s.executionNeeded ≤ env.gasLimit ∧
  used.state + s.stateNeeded ≤ env.gasLimit ∧
  used.blob + s.spent.blob ≤ maxBlobGasPerBlock env

/-- An empty group fits from no gas spent. -/
private theorem empty_fits_zero {env : BlockEnvironment fork} : empty.Fits env .zero := by
  simp [Fits, empty, BlockGas.zero]

end GasSummary

open GasSummary

/-- Only the three gas checks depend on the amounts spent before this transaction. -/
private theorem passes_iff {env : BlockEnvironment fork} {r : IndependentTransaction}
    {used : BlockGas} :
    r.Passes env used ↔ r.Passes env .zero ∧ checkBlockGas env used r.tx = .ok () := by
  constructor
  · rintro ⟨checked, run⟩
    obtain ⟨step, result⟩ := checkInclusion_steps checked
    refine ⟨⟨?_, run⟩, step.checkBlockGas_ok⟩
    rw [result]
    exact checkInclusion_eq_result { step with
      gasOk := Nat.le_trans step.gasOk (Nat.sub_le _ _)
      stateGasOk := fun h => Nat.le_trans (step.stateGasOk h) (Nat.sub_le _ _)
      blobGasOk := Nat.le_trans step.blobGasOk (Nat.sub_le _ _) }
  · rintro ⟨⟨checked, run⟩, gas⟩
    obtain ⟨step, result⟩ := checkInclusion_steps checked
    obtain ⟨execution, state, blob⟩ := checkBlockGas_ok_iff.mp gas
    refine ⟨?_, run⟩
    rw [result]
    exact checkInclusion_eq_result { step with
      gasOk := execution, stateGasOk := state, blobGasOk := blob }

/-- From Glamsterdam, from counts within the limits, admission in order is runs alone and a fit.

The final counts then add the charges of the group to the initial counts. -/
theorem admittedInOrder_iff
    -- The block environment, initial counts, transactions and final counts.
    {env : BlockEnvironment fork} {used : BlockGas} {rs : List IndependentTransaction}
    {final : BlockGas}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- The counts before the group already fit.
    (start : empty.Fits env used) :
    -- The run in order gives the final counts exactly under the following conditions.
    AdmittedInOrder env used rs final ↔
      -- Each transaction passes on its own state with the full block budgets.
      (∀ r ∈ rs, r.Passes env .zero) ∧
      -- The group fits in the remaining budgets.
      (ofList fork rs).Fits env used ∧
      -- The final counts add the group's charges to the initial counts.
      final = used.add (ofList fork rs).spent := by
  induction rs generalizing used with
  | nil =>
    simp [AdmittedInOrder, ofList, start]
    rfl
  | cons r rs ih =>
    rw [AdmittedInOrder, passes_iff, and_assoc, List.forall_mem_cons, and_assoc]
    refine and_congr_right fun pass => ?_
    have blob := processTransaction_blockGas_blob pass.2
    -- Split the peak at the first reservation and the charges before the remaining group.
    have fits : (ofList fork (r :: rs)).Fits env used ↔
        checkBlockGas env used r.tx = .ok () ∧
        (ofList fork rs).Fits env (used.add r.out.blockGas) := by
      simp only [Fits, ofList, List.foldr_cons, combine, BlockGas.add, checkBlockGas_ok_iff,
        ge_iff_le, glam, true_implies, blob]
      simp only [Fits, empty, BlockGas.zero] at start
      omega
    have spent : used.add (ofList fork (r :: rs)).spent =
        (used.add r.out.blockGas).add (ofList fork rs).spent := by
      simp only [ofList, List.foldr_cons, combine, BlockGas.add, Nat.add_assoc]
    rw [fits, spent, and_assoc, and_left_comm]
    refine and_congr_right fun gas => ih ?_
    -- A run spends no more than it reserved, so the next counts are still in range.
    have exec := processTransaction_blockGas_execution_le_of_glamsterdam glam
      (checkInclusion_validateTransaction pass.1) pass.2
    have state := processTransaction_blockGas_state_le_of_glamsterdam glam pass.2
    obtain ⟨fitExec, fitState, fitBlob⟩ := checkBlockGas_ok_iff.mp gas
    have := fitState glam
    simp only [Fits, empty, BlockGas.add, BlockGas.zero] at start ⊢
    omega

/-- From Glamsterdam, independent runs pass in order exactly when their combined summary fits. -/
theorem exists_admittedInOrder_flatten_iff
    -- The block environment and the consecutive groups of transactions.
    {env : BlockEnvironment fork} {groups : List (List IndependentTransaction)}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- Each transaction passes on its own state with the full block budgets.
    (runs : ∀ r ∈ groups.flatten, r.Passes env .zero) :
    -- Some final counts witness admission in block order.
    (∃ final, AdmittedInOrder env .zero groups.flatten final) ↔
      -- Equivalently, the summary of the groups fits in the block.
      ((groups.map (ofList fork)).foldr combine empty).Fits env .zero := by
  simp only [admittedInOrder_iff glam empty_fits_zero, ofList_flatten]
  exact ⟨fun ⟨_, _, fit, _⟩ => fit, fun fit => ⟨_, runs, fit, rfl⟩⟩

/-- A successful fold of runs on given block states is admitted, with one result per transaction. -/
private theorem admitted_of_foldlM {env : BlockEnvironment fork} {stateAt : Nat → BlockState} :
    -- For any transactions, first index, and outputs before and after them.
    ∀ (transactions : List Transaction) (start : Nat) (before output : BodyOutput fork),
      -- Each transaction runs from the block state for its index, with the counts so far.
      (transactions.zipIdx start).foldlM
          (fun before (tx, index) => applyTransaction env index
            { before with body := { before.body with blockState := stateAt index } } tx)
          before = .ok output →
      -- Some results hold the transactions, in order.
      ∃ rs : List IndependentTransaction, rs.map (·.tx) = transactions ∧
        -- The result at index `i` runs on the state for index `start + i`.
        (∀ (i : Nat) (hi : i < rs.length), rs[i].block = stateAt (start + i)) ∧
        -- They pass in order from the counts before to the counts of the output.
        AdmittedInOrder env before.gas rs output.gas
  | [], _, before, output, h => by
    cases h
    exact ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | tx :: transactions, start, before, output, h => by
    rw [List.zipIdx_cons, List.foldlM_cons] at h
    obtain ⟨next, step, rest⟩ := bind_ok_iff.mp h
    obtain ⟨run, rfl⟩ := applyTransaction_steps step
    obtain ⟨rs, txs, blocks, admitted⟩ :=
      admitted_of_foldlM transactions (start + 1) run.result output rest
    refine ⟨{ block := stateAt start, tx, included := run.included, out := run.out } :: rs,
      by rw [List.map_cons, txs], fun i hi => ?_, ⟨run.includedOk, run.outOk⟩, admitted⟩
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem_cons_succ, blocks i (by simpa using hi)]
      congr 1
      omega

/-- A run of the access-list model is admitted in order, with its final gas counts.

Each result runs on the state that the claimed list gives at its position. -/
theorem admitted_of_applyTransactionsFromAccessList {env : BlockEnvironment fork} {pre : State}
    {bal : BlockAccessList} {body : BodyState} {transactions : List Transaction}
    {output : BodyOutput fork}
    -- The model runs every transaction of the list and gives `output`.
    (h : applyTransactionsFromAccessList env pre bal body transactions = .ok output) :
    -- Some results, one per transaction, are admitted in order from no gas to the final counts.
    ∃ rs : List IndependentTransaction,
      -- They hold the transactions of the list, in order.
      rs.map (·.tx) = transactions ∧
      -- The transaction at index `i` runs on the list's changes up to position `i`, in 32 bits.
      (∀ (i : Nat) (hi : i < rs.length), rs[i].block =
        { preState := applyAccessList pre (bal.upTo (UInt32.ofNat i)), accountWrites := ∅,
          storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }) ∧
      -- They pass in order, and end with the gas counts of the model.
      AdmittedInOrder env .zero rs output.gas := by
  obtain ⟨rs, txs, blocks, admitted⟩ := admitted_of_foldlM (env := env)
    (stateAt := fun index =>
      { preState := applyAccessList pre (bal.upTo (UInt32.ofNat index)), accountWrites := ∅,
        storageWrites := ∅, codeWrites := ∅, storageClears := ∅ })
    transactions 0 _ output h
  exact ⟨rs, txs, fun i hi => (blocks i hi).trans (by rw [Nat.zero_add]), admitted⟩

/-! ## Gas and receipts of the access-list model

If the state before the block holds every account's code, each run joins the builder.

The fold then succeeds exactly when the summary fits, with the gas counts and receipts in order.

[EIP-7928][index] gives transaction `i`, counting from 0, the position `i + 1`.

Receipts use the [type][type], [status][status], [cumulative gas paid by senders][gas] and logs.

Section 4.4.1 of the [Yellow Paper][yp], Shanghai version, defines the logs of a receipt.

[index]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#blockaccessindex-assignment
[type]: https://eips.ethereum.org/EIPS/eip-2718#receipts
[status]: https://eips.ethereum.org/EIPS/eip-658#specification
[gas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#receipt-semantics
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

section AccessListModel

variable {env : BlockEnvironment fork} {pre : State} {bal : BlockAccessList}

/-- Each admitted run joins the builder and adds its receipt to those of the earlier runs. -/
private theorem exists_foldlM_of_admittedInOrder
    -- Each receipt records success or failure of the top-level call.
    (byz : .byzantium ≤ fork)
    -- Every starting state holds the code of each of its accounts.
    {stateAt : Nat → BlockState} (codes : ∀ i, HasCodes (.ofBlock (stateAt i)))
    -- The runs, first index, output so far and final gas counts.
    (rs : List IndependentTransaction) (start : Nat) (before : BodyOutput fork) {final : BlockGas}
    -- Each run starts on the state for its index.
    (blocks : ∀ (i : Nat) (hi : i < rs.length), rs[i].block = stateAt (start + i))
    -- The gas checks pass in order from the counts so far.
    (admitted : AdmittedInOrder env before.gas rs final) :
    -- The fold on those states succeeds.
    ∃ output, ((rs.map (·.tx)).zipIdx start).foldlM
        (fun before (tx, index) => applyTransaction env index
          { before with body := { before.body with blockState := stateAt index } } tx)
        before = .ok output ∧
      -- Its three counts are the final counts.
      output.gas = final ∧
      -- Receipt gas adds what each sender paid.
      output.cumulativeGasUsed = before.cumulativeGasUsed + (rs.map (·.out.gasUsed)).sum ∧
      -- Each receipt has its transaction type, status, cumulative gas and logs, in order.
      output.receipts = before.receipts ++ (rs.map (·.tx.type)).zip
        (makeReceiptsFrom before.cumulativeGasUsed
          (rs.map fun r =>
            (.status byz r.out.error.isNone, r.out.gasUsed, r.out.logs.toList))) := by
  induction rs generalizing start before with
  | nil =>
    exact ⟨before, rfl, Eq.symm admitted, rfl, (List.append_nil _).symm⟩
  | cons r rs ih =>
    obtain ⟨pass, rest⟩ := admitted
    have here : r.block = stateAt start := blocks 0 (by simp)
    rw [IndependentTransaction.Passes, here] at pass
    let input := { before with body := { before.body with blockState := stateAt start } }
    -- Even a reverted call leaves the codes needed to record the account writes.
    have held := (processTransaction_hasCodes pass.2 (codes start)).1
    obtain ⟨body, joined⟩ :=
      (input.body.beginBlockAccessIndex (UInt32.ofNat (start + 1))).joinCall_ok_of_hasCodes held
    let run : ApplyTransactionRun env start input r.tx {} :=
      { included := r.included, includedOk := pass.1, out := r.out, outOk := pass.2
        body, bodyOk := joined, outcome := .status byz r.out.error.isNone
        outcomeOk := fun _ => rfl, outcomeBefore := fun h => absurd byz h }
    -- Pass the actual result, including the joined builder, to the remaining runs.
    have tail : ∀ (i : Nat) (hi : i < rs.length), rs[i].block = stateAt (start + 1 + i) := by
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact blocks (i + 1) (by simpa using hi)
    obtain ⟨output, fold, gas, paid, receipts⟩ := ih (start + 1) run.result tail rest
    rw [List.map_cons, List.zipIdx_cons, List.foldlM_cons]
    refine ⟨output, bind_ok_iff.mpr ⟨_, applyTransaction_eq_result run, fold⟩, gas, ?_, ?_⟩
    · rw [paid, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    · rw [receipts, List.map_cons, List.map_cons, makeReceiptsFrom, List.zip_cons_cons]
      exact List.append_assoc _ [_] _

/-- From Glamsterdam, a fitting summary gives a run with the stated counts and ordered receipts. -/
theorem applyTransactionsFromAccessList_of_fits
    -- The body supplies the initial builder, and the results are in block order.
    (body : BodyState) {rs : List IndependentTransaction}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    (available : pre.HasCodes)
    -- Run `i`, from 0, starts with the claimed changes through position `i`, in 32 bits.
    (blocks : ∀ (i : Nat) (hi : i < rs.length), rs[i].block =
      { preState := applyAccessList pre (bal.upTo (UInt32.ofNat i)), accountWrites := ∅,
        storageWrites := ∅, codeWrites := ∅, storageClears := ∅ })
    -- Each inclusion check and run passes with the full budgets.
    (runs : ∀ r ∈ rs, r.Passes env .zero)
    -- The combined summary fits in the block.
    (fits : (ofList fork rs).Fits env .zero) :
    -- The model succeeds on those transactions.
    ∃ output, applyTransactionsFromAccessList env pre bal body (rs.map (·.tx)) = .ok output ∧
      -- Its counts are the execution, state and blob charges.
      output.gas = (ofList fork rs).spent ∧
      -- Its cumulative gas counts what the senders paid.
      output.cumulativeGasUsed = (rs.map (·.out.gasUsed)).sum ∧
      -- Each receipt records the type, status, logs and cumulative gas through that transaction.
      output.receipts = (rs.map (·.tx.type)).zip (makeReceipts (rs.map fun r =>
        (.status (Nat.le_trans (by decide) glam) r.out.error.isNone,
          r.out.gasUsed, r.out.logs.toList))) := by
  let stateAt := fun i : Nat =>
    { preState := applyAccessList pre (bal.upTo (UInt32.ofNat i)), accountWrites := ∅,
      storageWrites := ∅, codeWrites := ∅, storageClears := ∅ : BlockState }
  -- Applying any prefix keeps codes available, even on an incorrect claim.
  have codes : ∀ i, HasCodes (.ofBlock (stateAt i)) := fun i =>
    (State.hasCodes_ofState_iff _).mpr fun address _ read =>
      exists_getCode_applyAccessList _ (available address) read
  have admitted : AdmittedInOrder env .zero rs (ofList fork rs).spent :=
    (admittedInOrder_iff glam empty_fits_zero).mpr
      ⟨runs, fits, by simp [BlockGas.add, BlockGas.zero]⟩
  obtain ⟨output, fold, gas, paid, receipts⟩ :=
    exists_foldlM_of_admittedInOrder (Nat.le_trans (by decide) glam) codes rs 0
      { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
        transactionResults := [] }
      (fun i hi => by simpa only [Nat.zero_add] using blocks i hi) admitted
  exact ⟨output, fold, gas, paid.trans (Nat.zero_add _), receipts⟩

/-- The same transaction and starting state determine the results at the full budgets. -/
private theorem eq_of_passes {a b : IndependentTransaction}
    (ha : a.Passes env .zero) (hb : b.Passes env .zero)
    (block : a.block = b.block) (tx : a.tx = b.tx) : a = b := by
  cases a
  cases b
  dsimp only [IndependentTransaction.Passes] at ha hb block tx
  cases block
  cases tx
  cases Except.ok.inj (ha.1.symm.trans hb.1)
  cases Except.ok.inj (ha.2.symm.trans hb.2)
  rfl

/-- From Glamsterdam, the fold succeeds exactly when the summary of the groups, in order, fits. -/
theorem exists_applyTransactionsFromAccessList_iff
    -- The initial builder and groups of results in block order.
    (body : BodyState) {groups : List (List IndependentTransaction)}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    (available : pre.HasCodes)
    -- Transaction `i` of the groups, from 0, starts with the changes through `i`, in 32 bits.
    (blocks : ∀ (i : Nat) (hi : i < groups.flatten.length), groups.flatten[i].block =
      { preState := applyAccessList pre (bal.upTo (UInt32.ofNat i)), accountWrites := ∅,
        storageWrites := ∅, codeWrites := ∅, storageClears := ∅ })
    -- Each transaction passes on its own with the full budgets.
    (runs : ∀ r ∈ groups.flatten, r.Passes env .zero) :
    -- The model succeeds on the transactions in order.
    (∃ output, applyTransactionsFromAccessList env pre bal body
      (groups.flatten.map (·.tx)) = .ok output) ↔
      -- Equivalently, the summary of the groups fits in the block.
      ((groups.map (ofList fork)).foldr combine empty).Fits env .zero := by
  constructor
  · rintro ⟨output, fold⟩
    obtain ⟨rs, txs, states, admitted⟩ := admitted_of_applyTransactionsFromAccessList fold
    obtain ⟨alone, fit, _⟩ := (admittedInOrder_iff glam empty_fits_zero).mp admitted
    -- Identify the results by position, even if a transaction occurs more than once.
    have same : rs = groups.flatten := by
      apply List.ext_getElem (by simpa only [List.length_map] using congrArg List.length txs)
      intro i hi hj
      refine eq_of_passes (alone _ (List.getElem_mem hi)) (runs _ (List.getElem_mem hj))
        ((states i hi).trans (blocks i hj).symm) ?_
      have tx := List.getElem_of_eq txs (i := i) (by rwa [List.length_map])
      rw [List.getElem_map, List.getElem_map] at tx
      exact tx
    rwa [same, ofList_flatten] at fit
  · intro fit
    rw [← ofList_flatten] at fit
    obtain ⟨output, fold, _⟩ :=
      applyTransactionsFromAccessList_of_fits body glam available blocks runs fit
    exact ⟨output, fold⟩

end AccessListModel

end EthLib.Execution.Blocks
