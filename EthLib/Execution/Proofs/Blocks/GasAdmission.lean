module

public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.StateGas

/-!
# Proofs: gas admission for consecutive groups of transactions

Each transaction can run on its own input state, as [EIP-7928][bal] allows.

[EIP-8037][validation] reserves execution and state gas before the run.

[Block charges][charges] count execution before [refunds][refunds] and state after refills.

[Blob gas][blobs] has its own limit and the run uses all it reserves.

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
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- A transaction with its own starting state and the results to check. -/
structure IndependentTransaction where
  block : BlockState
  tx : Transaction
  included : Included
  out : TransactionOutput

/-- The inclusion check and the run give the stated results at the given block counts. -/
def IndependentTransaction.Passes (r : IndependentTransaction) (env : BlockEnvironment fork)
    (used : BlockGas) : Prop :=
  checkInclusion env.chainId env used (.ofBlock r.block) r.tx = .ok r.included ∧
    processTransaction env r.block r.included r.tx = .ok r.out

/-- Check the results in block order, passing only the three block gas counts between runs. -/
def Admitted (env : BlockEnvironment fork) (used : BlockGas) :
    List IndependentTransaction → BlockGas → Prop
  | [], final => final = used
  | r :: rs, final => r.Passes env used ∧ Admitted env (used.add r.out.blockGas) rs final

/-- The gas a group spends and the gas it needs at entry, from Glamsterdam. -/
structure GasSummary where
  /-- The amounts to add to the three block counts. -/
  spent : BlockGas
  /-- The largest execution gas reservation including the charges before it. -/
  execution : Nat
  /-- The largest state gas reservation including the charges before it. -/
  state : Nat

namespace GasSummary

/-- An empty group spends and needs no gas. -/
def empty : GasSummary := { spent := .zero, execution := 0, state := 0 }

/-- Combine consecutive groups, with the first group on the left. -/
def combine (a b : GasSummary) : GasSummary :=
  { spent := a.spent.add b.spent
    -- The second group starts after the first has paid its charges.
    execution := max a.execution (a.spent.execution + b.execution)
    state := max a.state (a.spent.state + b.state) }

/-- Regrouping consecutive summaries preserves both charges and reservations. -/
theorem combine_assoc (a b c : GasSummary) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  simp only [combine, BlockGas.add, ← Nat.add_max_add_left, Nat.max_assoc, Nat.add_assoc]

/-- Summarize the block charges and reservations of a group in block order. -/
def ofList (fork : Fork) (rs : List IndependentTransaction) : GasSummary :=
  rs.foldr (fun r rest =>
    -- Only the execution reservation has the cap of `2^24`.
    combine { spent := r.out.blockGas, execution := executionCapacity fork r.tx,
              state := r.tx.gas.toNat } rest) empty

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

/-- The reservations fit after the gas already spent, with blob gas counted at its full cost. -/
def Fits (s : GasSummary) (env : BlockEnvironment fork) (used : BlockGas) : Prop :=
  used.execution + s.execution ≤ env.gasLimit ∧
  used.state + s.state ≤ env.gasLimit ∧
  used.blob + s.spent.blob ≤ maxBlobGasPerBlock env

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

/-- From Glamsterdam, admission in order is equivalent to independent runs and one gas check. -/
theorem admitted_iff
    -- The block environment, initial counts, transactions and final counts.
    {env : BlockEnvironment fork} {used : BlockGas} {rs : List IndependentTransaction}
    {final : BlockGas}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- The counts before the group already fit.
    (start : empty.Fits env used) :
    -- The run in order gives the final counts exactly under the following conditions.
    Admitted env used rs final ↔
      -- Each transaction passes on its own state with the full block budgets.
      (∀ r ∈ rs, r.Passes env .zero) ∧
      -- The group fits in the remaining budgets.
      (ofList fork rs).Fits env used ∧
      -- The final counts add the group's charges to the initial counts.
      final = used.add (ofList fork rs).spent := by
  induction rs generalizing used with
  | nil =>
    simp [Admitted, ofList, start]
    rfl
  | cons r rs ih =>
    rw [Admitted, passes_iff, and_assoc, List.forall_mem_cons, and_assoc]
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
theorem exists_admitted_flatten_iff
    -- The block environment and the consecutive groups of transactions.
    {env : BlockEnvironment fork} {groups : List (List IndependentTransaction)}
    -- The fork has separate execution and state gas.
    (glam : .glamsterdam ≤ fork)
    -- Each transaction passes on its own state with the full block budgets.
    (runs : ∀ r ∈ groups.flatten, r.Passes env .zero) :
    -- Some final counts witness admission in block order.
    (∃ final, Admitted env .zero groups.flatten final) ↔
      -- Equivalently, the summary of the groups fits in the block.
      ((groups.map (ofList fork)).foldr combine empty).Fits env .zero := by
  have start : empty.Fits env .zero := by simp [Fits, empty, BlockGas.zero]
  simp only [admitted_iff glam start, ofList_flatten]
  exact ⟨fun ⟨_, _, fit, _⟩ => fit, fun fit => ⟨_, runs, fit, rfl⟩⟩

end EthLib.Execution.Blocks
