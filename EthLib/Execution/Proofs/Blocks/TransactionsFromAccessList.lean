module

public import EthLib.Execution.Proofs.Blocks.AccessListAgrees
public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
import EthLib.Execution.Proofs.Blocks.CodeRules

/-!
# Proofs: transactions that run alone on a block access list

A model of parallel transaction validation, and when its runs match the run in order.

Sources: [EIP-7928, Abstract][eip7928], and [BlockAccessIndex Assignment][bai] for positions.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#abstract
[bai]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#blockaccessindex-assignment
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## The model

EIP-7928 gives no algorithm for parallel runs, and a client chooses its own, so this is a model. -/

/-- Run each transaction of a block alone, on the state that the list `bal` gives before it.

The list is a claim, applied without a check to the state `pre` before the block.

No run reads a write of another one, but the check of the gas left goes from run to run.

Of `body`, only the builder is read: each run replaces the block state. -/
def applyTransactionsFromAccessList (env : BlockEnvironment fork) (pre : State)
    (bal : BlockAccessList) (body : BodyState) (transactions : List Transaction) :
    Except BlockError (BodyOutput fork) :=
  transactions.zipIdx.foldlM
    (fun before (tx, index) =>
      -- EIP-7928 gives the transaction at index `i` the position `i + 1`.
      --
      -- So the changes up to the position `i` are those before it.
      let state := applyAccessList pre (bal.upTo (UInt32.ofNat index))
      -- The gas, receipts, logs, results and recorded changes so far come from the runs before.
      let body := { before.body with
        blockState := { preState := state, accountWrites := ∅, storageWrites := ∅
                        codeWrites := ∅, storageClears := ∅ } }
      applyBodyTransaction env index { before with body } tx)
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }

/-! ## Step 1: the record of a call

The builder reads its start state only to compare the writes of a call with it. -/

namespace AccessListBuilder

/-- An account write gives the same record from a start state with the same account there. -/
private theorem recordAccountWrite_restart {b : AccessListBuilder} {start : BlockState}
    {tx tx' : TransactionState} {address : Address} {written : Option Account}
    -- The other start state has the same account at the address.
    (account : (TransactionState.ofBlock start).getAccount address = b.positionStartAccount address)
    -- Both calls give the same code for the written account.
    (code : tx'.getCode (written.getD EMPTY_ACCOUNT).codeHash =
      tx.getCode (written.getD EMPTY_ACCOUNT).codeHash) :
    -- The two records differ in the start state alone.
    recordAccountWrite { b with positionStartState := start } tx' address written =
      (fun c : AccessListBuilder => { c with positionStartState := start }) <$>
        b.recordAccountWrite tx address written := by
  have setField_restart : ∀ {α : Type} (d : AccessListBuilder) (changed : Bool) (value : α)
      (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
      (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord),
      setField { d with positionStartState := start } address changed value field update =
        { d.setField address changed value field update with positionStartState := start } := by
    intro α d changed value field update
    unfold setField
    split <;> rfl
  unfold recordAccountWrite
  dsimp only [modifyRecord, positionStartAccount] at account ⊢
  rw [account, code]
  split
  · cases tx.getCode (written.getD EMPTY_ACCOUNT).codeHash with
    | error _ => rfl
    | ok found => exact congrArg Except.ok (by simp only [← setField_restart])
  · exact congrArg Except.ok (by simp only [← setField_restart])

/-- Two calls with the same reads and writes give the same record from two start states.

The start states must agree on each account and word that the calls wrote.

The calls must also find the same code for each account that they wrote. -/
theorem recordCall_restart {b c : AccessListBuilder} {start : BlockState}
    {tx tx' : TransactionState}
    -- The two start states have the same account at each address that the first call wrote.
    (account : ∀ address ∈ tx.accountWrites,
      (TransactionState.ofBlock start).getAccount address = b.positionStartAccount address)
    -- They have the same word at each key that it wrote.
    (word : ∀ address keys key, tx.storageWrites[address]? = some keys → key ∈ keys →
      (TransactionState.ofBlock start).getStorage address key = b.positionStartStorage address key)
    -- The two calls recorded the same reads and writes.
    (tracker : TransactionState.SameTracker tx tx')
    -- They give the same code for each written account.
    (code : ∀ (address : Address) (written : Option Account),
      tx.accountWrites[address]? = some written →
        tx'.getCode (written.getD EMPTY_ACCOUNT).codeHash =
          tx.getCode (written.getD EMPTY_ACCOUNT).codeHash)
    -- The builder records the first call, which gives `c`.
    (h : b.recordCall tx = .ok c) :
    -- From the other start state it records the second call, and gives `c` with that start state.
    recordCall { b with positionStartState := start } tx' =
      .ok { c with positionStartState := start } := by
  -- Each step keeps the two builders equal in all but the start state.
  let Restarted (d d' : AccessListBuilder) : Prop :=
    d.positionStartState = b.positionStartState ∧ d' = { d with positionStartState := start }
  have reads : ∀ {α : Type} (key : α → Address) (change : α → AccountRecord → AccountRecord)
      (l : List α) {d d' : AccessListBuilder}, Restarted d d' →
      Restarted (l.foldl (fun d x => d.modifyRecord (key x) (change x)) d)
        (l.foldl (fun d x => d.modifyRecord (key x) (change x)) d') := fun _ _ _ _ _ same =>
    List.foldl_rel (r := Restarted) same fun _ _ _ _ same => ⟨same.1, by rw [same.2]; rfl⟩
  have words : ∀ (address : Address) (l : List (Bytes32 × U256)),
      (∀ y ∈ l, (TransactionState.ofBlock start).getStorage address y.1 =
        b.positionStartStorage address y.1) → ∀ {d d' : AccessListBuilder},
      Restarted d d' → Restarted (l.foldl (fun d y => d.recordStorageWrite address y.1 y.2) d)
        (l.foldl (fun d y => d.recordStorageWrite address y.1 y.2) d') :=
    fun address _ written _ _ same =>
    List.foldl_rel (r := Restarted) same fun y member d d' same => by
      refine ⟨(recordStorageWrite_position _ _ _ _).2.trans same.1, ?_⟩
      have read : d'.positionStartStorage address y.1 = d.positionStartStorage address y.1 := by
        rw [same.2]
        exact (written y member).trans
          (by rw [positionStartStorage, positionStartStorage, same.1])
      unfold recordStorageWrite
      rw [read, same.2]
      split <;> rfl
  have related : ExceptRel (fun c c' => c' = { c with positionStartState := start })
      (b.recordCall tx) (recordCall { b with positionStartState := start } tx') := by
    unfold recordCall
    rw [tracker.accountReads, tracker.storageReads, tracker.accountWrites, tracker.storageWrites]
    simp only [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
      Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine ExceptRel.bind (r := Restarted) (ExceptRel.foldlM (fun x member d d' same => ?_)
      (reads Prod.fst (fun x record =>
          { record with storageReads := record.storageReads.insertMany x.2.toList })
        tx.storageReads.toList
        (reads (fun x => x) (fun _ => id) tx.accountReads.toList ⟨rfl, rfl⟩)))
      fun same _ _ => (List.foldl_rel (r := Restarted) (l := tx.storageWrites.toList) same
        fun x member _ _ same => words x.1 x.2.toList (fun y written => word x.1 x.2 y.1
          (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)
          (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
            rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp written]; rfl))) same).2
    rw [same.2, recordAccountWrite_restart (b := d) (tx := tx)
      (by
        rw [account x.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by
            rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member]; rfl)),
          positionStartAccount, positionStartAccount, same.1])
      (code _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member))]
    cases step : d.recordAccountWrite tx x.1 x.2 with
    | error _ => rfl
    | ok next => exact ⟨(recordAccountWrite_position step).2.trans same.1, rfl⟩
  rw [h] at related
  cases restarted : recordCall { b with positionStartState := start } tx' with
  | error _ => exact absurd (restarted ▸ related) ExceptRel.ok_error
  | ok _ =>
    rw [restarted] at related
    cases ExceptRel.ok_ok.mp related
    rfl

end AccessListBuilder

/-! ## Step 2: one transaction

A transaction reads only accounts, words and codes of accounts from its block state. -/

/-- Two runs that agree on every account and word, and on the code of each account before them.

If the first keeps the code origin, the block states after them read alike. -/
theorem readsAlike_incorporateTxIntoBlock {block : BlockState} {tx tx' : TransactionState}
    -- Each account after the first run has no code, a written code, or its code hash before.
    (origin : KeepsCodeOrigin fork (.ofBlock block) tx)
    -- The runs agree on every account and word, and on the code of each account before them.
    (agrees : tx.AgreesOn (fun _ => True) (fun _ _ => True) (fun codeHash => ∃ address,
      ((TransactionState.ofBlock block).getAccount address).codeHash = codeHash) tx') :
    -- The block states after the two runs read alike.
    tx.incorporateTxIntoBlock.blockState.ReadsAlike tx'.incorporateTxIntoBlock.blockState := by
  refine agrees.incorporateTxIntoBlock.blockState.mono (fun _ _ => .inr trivial)
    (fun _ _ _ => .inr (.inr trivial)) ?_
  rintro _ ⟨address, rfl⟩
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  exact ((origin.codeHash address).ofBlock).imp_right
    (.imp_right fun kept => ⟨address, kept.symm⟩)

/-- From Paris, a transaction enters the body alike on two block states that read alike. -/
theorem applyTransaction_of_readsAlike {env : BlockEnvironment fork} {index : Nat}
    {before next : BodyOutput fork} {tx : Transaction} {body : BodyState}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The block states before the two runs read alike.
    (alike : before.block.ReadsAlike body.blockState)
    -- The builders before them hold the same records.
    (records : body.accessListBuilder.accounts = before.body.accessListBuilder.accounts)
    -- The transaction enters the first body, and gives `next`.
    (h : applyTransaction env index before tx = .ok next) :
    -- A second run gives some body `after`.
    ∃ after : BodyState,
      -- It enters the other body too, with the same output but the body.
      applyTransaction env index { before with body } tx = .ok { next with body := after } ∧
      -- The builders after the two runs hold the same records.
      after.accessListBuilder.accounts = next.body.accessListBuilder.accounts ∧
      -- The block states after the two runs read alike.
      next.block.ReadsAlike after.blockState ∧
      -- Each wipe after the second run is one of the first run, or stood in its state before.
      ∀ address ∈ after.blockState.storageClears,
        address ∈ next.block.storageClears ∨ address ∈ body.blockState.storageClears := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  have fresh := TransactionState.AgreesOn.ofBlock alike
  -- The run reads both states alike, so it gives the same output and the same tracker.
  obtain ⟨out, outOk, same, agrees⟩ := processTransaction_agrees_of_tracker hfork run.outOk
    (alike.mono (fun _ _ => trivial) (fun _ _ _ => trivial)
      fun _ ⟨address, _, hash⟩ => ⟨address, hash⟩)
  generalize out.state = state at same agrees
  subst same
  -- So the builder records the same changes.
  obtain ⟨builder, record, joined⟩ := BodyState.joinCall_eq_ok run.bodyOk
  have record' := AccessListBuilder.recordCall_restart
    (start := body.blockState) (tx' := state)
    (fun address _ => fresh.getAccount_eq (.inr trivial))
    (fun address _ key _ _ => fresh.getStorage_eq (.inr (.inr trivial))) agrees.tracker
    (fun address written wrote => by
      -- The code of a written account is new, or is that of an account in the block state.
      have account : run.out.state.getAccount address = written.getD EMPTY_ACCOUNT := by
        simp [TransactionState.getAccount, TransactionState.getAccountOptional, wrote]
      have origin := ((keepsCodeOrigin_processTransaction run.outOk).codeHash address).ofBlock
      refine agrees.getCode_eq (account ▸ origin.imp_right
        (.imp_right fun kept => ⟨address, .inr ?_, kept.symm⟩))
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [wrote])) record
  have begun : (body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).accessListBuilder =
      { (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).accessListBuilder with
        positionStartState := body.blockState } := by
    simp only [BodyState.beginBlockAccessIndex, AccessListBuilder.beginBlockAccessIndex, records]
  let run' : ApplyTransactionRun env index { before with body } tx {} :=
    { included := run.included
      includedOk := checkInclusion_of_sender run.includedOk (fresh.getAccount_eq (.inr trivial))
        (fresh.getCode_eq (.inr (.inr ⟨_, rfl⟩)))
      out := { run.out with state }
      outOk
      body :=
        { blockState := state.incorporateTxIntoBlock.blockState
          accessListBuilder := { builder with positionStartState := body.blockState } }
      bodyOk := by
        unfold BodyState.joinCall
        rw [begun, record']
        rfl
      outcome := run.outcome
      outcomeOk := run.outcomeOk
      outcomeBefore := fun pre => absurd (Nat.le_trans (by decide) hfork) pre }
  refine ⟨run'.body, applyTransaction_eq_result run',
    by rw [show run.result.body = run.body from rfl, joined], ?_, fun address member => ?_⟩
  · -- The two runs agree on every account and word, and not only on those that they read.
    obtain ⟨_, outOk', -, agrees⟩ := processTransaction_agrees hfork
      ⟨fun address _ => ⟨address, rfl⟩⟩ alike run.outOk ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
    obtain rfl := Except.ok.inj (outOk.symm.trans outOk')
    rw [show run.result.block = run.body.blockState from rfl, joined]
    exact readsAlike_incorporateTxIntoBlock (keepsCodeOrigin_processTransaction run.outOk) agrees
  -- The two runs wipe the same storage.
  rw [show run.result.block = run.body.blockState from rfl, joined]
  refine (mem_storageClears_incorporateTxIntoBlock.mp member).imp
    (fun wiped => mem_storageClears_incorporateTxIntoBlock.mpr
      (.inl (agrees.tracker.storageClears ▸ wiped))) fun wiped => ?_
  rwa [(keepsCodeOrigin_processTransaction outOk).blockState] at wiped

/-- Before Hegotá, a transaction that enters the body with one call enters it as a body step.

No frame transaction passes its checks there. -/
theorem applyBodyTransaction_of_applyTransaction {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction} (hlate : fork < .hegota)
    (h : applyTransaction env index before tx = .ok after) :
    applyBodyTransaction env index before tx = .ok after := by
  rw [applyBodyTransaction_unfold]
  cases tx with
  | frame frame =>
    obtain ⟨run, -⟩ := applyTransaction_steps h
    exact absurd (checkInclusion_type_since_le run.includedOk) (Nat.not_le_of_lt hlate)
  | _ => exact h

/-! ## Step 3: all transactions

The two runs agree after each transaction, by the runs before it and step 2. -/

/-- Run each transaction on the block state that `state` gives for its index and the output so far.

The runs in order and the runs alone on a list are two choices of `state`. -/
private def applyTransactionsOn (env : BlockEnvironment fork)
    (state : Nat → BodyOutput fork → BlockState) (body : BodyState)
    (transactions : List Transaction) : Except BlockError (BodyOutput fork) :=
  transactions.zipIdx.foldlM
    (fun before (tx, index) => applyBodyTransaction env index
      { before with body := { before.body with blockState := state index before } } tx)
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }

variable {env : BlockEnvironment fork} {state state' : Nat → BodyOutput fork → BlockState}
  {started : BodyState} {transactions : List Transaction} {output : BodyOutput fork}

/-- The runs in order take each block state from the output so far. -/
private theorem applyTransactions_eq_applyTransactionsOn (env : BlockEnvironment fork)
    (body : BodyState) (transactions : List Transaction) :
    applyTransactions env body transactions =
      applyTransactionsOn env (fun _ before => before.block) body transactions :=
  applyTransactions_unfold env body transactions {}

/-- The runs of the first `i + 1` transactions are those of the first `i`, and then one more. -/
private theorem applyTransactionsOn_take_succ {i : Nat}
    -- There is a transaction at the index `i`.
    (hi : i < transactions.length) :
    -- The runs of the first `i + 1` transactions give `output` exactly when the following holds.
    applyTransactionsOn env state started (transactions.take (i + 1)) = .ok output ↔
      -- The runs of the first `i` transactions give some output `before`.
      ∃ before, applyTransactionsOn env state started (transactions.take i) = .ok before ∧
        -- The transaction at the index `i` runs on its state after `before`, and gives `output`.
        applyBodyTransaction env i
          { before with body := { before.body with blockState := state i before } }
          transactions[i] = .ok output := by
  unfold applyTransactionsOn
  rw [List.take_succ_eq_append_getElem hi, List.zipIdx_append, List.foldlM_append, bind_ok_iff,
    List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.zero_add]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, bind_pure]

/-- The runs of all transactions go on from the output of the first `i` with the others. -/
private theorem applyTransactionsOn_drop {i : Nat} {before : BodyOutput fork}
    -- The number `i` is at most that of the transactions.
    (hi : i ≤ transactions.length)
    -- The runs of all transactions give `output`.
    (h : applyTransactionsOn env state started transactions = .ok output)
    -- The runs of the first `i` give `before`.
    (ran : applyTransactionsOn env state started (transactions.take i) = .ok before) :
    -- The runs of the others, from `before`, give `output`.
    ((transactions.drop i).zipIdx i).foldlM
      (fun before (tx, index) => applyBodyTransaction env index
        { before with body := { before.body with blockState := state index before } } tx)
      before = .ok output := by
  unfold applyTransactionsOn at h
  rw [← List.take_append_drop i transactions, List.zipIdx_append, List.foldlM_append, bind_ok_iff,
    List.length_take, Nat.min_eq_left hi, Nat.zero_add] at h
  obtain ⟨before', ran', rest⟩ := h
  obtain rfl := Except.ok.inj (ran'.symm.trans ran)
  exact rest

/-- From Paris, runs on two choices of states that read alike give the same output but the body.

The fork is before Hegotá, so each transaction has one call.

If `W` holds at each address whose storage the first runs wipe, it holds for the second runs. -/
private theorem applyTransactionsOn_of_readsAlike {W : Address → Prop}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The fork is before Hegotá.
    (hlate : fork < .hegota)
    -- Each state of the second choice has its wipes among those of the output so far.
    (clears : ∀ i output, ClearsLe (state' i output) output.block)
    -- `W` holds at each address whose storage the first runs wipe.
    (allowed : ∀ i output,
      applyTransactionsOn env state started (transactions.take i) = .ok output →
        WipesIn W output.block)
    -- Take runs of the first `i` transactions, with the same output but the body.
    (alike : ∀ i ≤ transactions.length, ∀ output body,
      applyTransactionsOn env state started (transactions.take i) = .ok output →
      applyTransactionsOn env state' started (transactions.take i) = .ok { output with body } →
      -- Their builders hold the same records, and `W` holds at each wipe.
      body.accessListBuilder.accounts = output.body.accessListBuilder.accounts →
      WipesIn W body.blockState →
      -- Then the two states for the next transaction read alike.
      (state i output).ReadsAlike (state' i { output with body })) :
    -- Take the output of the first runs, for the first `i` transactions.
    ∀ i ≤ transactions.length, ∀ output,
      applyTransactionsOn env state started (transactions.take i) = .ok output → ∃ body,
        -- The second runs give the same output with another body.
        applyTransactionsOn env state' started (transactions.take i) = .ok { output with body } ∧
        -- The builder of that body holds the same records.
        body.accessListBuilder.accounts = output.body.accessListBuilder.accounts ∧
        -- `W` holds at each address whose storage it wiped.
        WipesIn W body.blockState ∧
        -- The two states after them read alike.
        (state i output).ReadsAlike (state' i { output with body }) := by
  intro i
  induction i with
  | zero =>
    intro hi output h
    have start : ∀ choice : Nat → BodyOutput fork → BlockState,
        applyTransactionsOn env choice started (transactions.take 0) =
          .ok { body := started, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
                transactionResults := [] } := fun _ => rfl
    obtain rfl := Except.ok.inj ((start state).symm.trans h)
    have wipes := allowed 0 _ h
    exact ⟨started, start state', rfl, wipes, alike 0 hi _ started h (start state') rfl wipes⟩
  | succ i ih =>
    intro hi output h
    obtain ⟨before, ran, step⟩ := (applyTransactionsOn_take_succ hi).mp h
    obtain ⟨body, ran', records, wipes, same⟩ := ih (Nat.le_of_lt hi) before ran
    obtain ⟨-, step⟩ := applyBodyTransaction_regular step (.inl hlate)
    obtain ⟨after, step', records', -, wipes'⟩ := applyTransaction_of_readsAlike
      (before := { before with body := { before.body with blockState := state i before } })
      (body := { body with blockState := state' i { before with body } }) hfork same records step
    have step' := applyBodyTransaction_of_applyTransaction hlate step'
    have ran := (applyTransactionsOn_take_succ hi).mpr ⟨_, ran', step'⟩
    have wipes : WipesIn W after.blockState := fun address member =>
      (wipes' address member).elim (allowed _ output h address) fun wiped =>
        wipes address (clears i _ address wiped)
    exact ⟨after, ran, records', wipes, alike _ hi output after h ran records' wipes⟩

/-- A builder with the changes that all runs record has those that the first `i` runs record. -/
private theorem sameChangesThrough_applyTransactionsOn_take {last : AccessListBuilder} {i : Nat}
    {before : BodyOutput fork}
    -- The number `i` is at most that of the transactions.
    (hi : i ≤ transactions.length)
    -- There are fewer than 2^32 transactions, so each position fits in 32 bits.
    (hlength : transactions.length < 2 ^ 32)
    -- The runs of all transactions give `output`.
    (h : applyTransactionsOn env state started transactions = .ok output)
    -- The builder `last` holds the changes that they record.
    (same : last.SameChangesThrough (UInt32.ofNat transactions.length)
      output.body.accessListBuilder)
    -- The runs of the first `i` give `before`.
    (ran : applyTransactionsOn env state started (transactions.take i) = .ok before) :
    -- The builder `last` holds the changes that those runs record.
    last.SameChangesThrough (UInt32.ofNat i) before.body.accessListBuilder := by
  have hi' : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (show i < 2 ^ 32 by omega)
  refine (same.mono ?_).trans (applyTransactions_sameChangesThrough (state := state) _ i before
    output (Nat.le_of_eq hi') (by rw [List.length_drop]; omega) (applyTransactionsOn_drop hi h ran))
  rw [UInt32.le_iff_toNat_le, hi', UInt32.toNat_ofNat_of_lt' hlength]
  exact hi

/-- A run in order keeps each wipe of its first `i` transactions. -/
private theorem clearsLe_applyTransactions_take {i : Nat} {before : BodyOutput fork}
    -- The fork is before Hegotá, so each transaction has one call.
    (hlate : fork < .hegota)
    -- The number `i` is at most that of the transactions.
    (hi : i ≤ transactions.length)
    -- All transactions run in order, and give `output`.
    (h : applyTransactions env started transactions = .ok output)
    -- The first `i` of them give `before`.
    (ran : applyTransactions env started (transactions.take i) = .ok before) :
    -- Each wipe in the block state of `before` is one in that of `output`.
    ClearsLe before.block output.block := by
  rw [applyTransactions_eq_applyTransactionsOn] at h ran
  refine foldlM_ok_rel (fun a b : BodyOutput fork => ClearsLe a.block b.block)
    (fun _ _ member => member) ClearsLe.trans
    (fun _ _ _ step address member => ?_) (applyTransactionsOn_drop hi h ran)
  obtain ⟨-, step⟩ := applyBodyTransaction_regular step (.inl hlate)
  obtain ⟨run, rfl⟩ := applyTransaction_steps step
  obtain ⟨_, -, joined⟩ := BodyState.joinCall_eq_ok run.bodyOk
  rw [show run.result.block = run.body.blockState from rfl, joined]
  refine mem_storageClears_incorporateTxIntoBlock.mpr (.inr ?_)
  rw [(keepsCodeOrigin_processTransaction run.outOk).blockState]
  exact member

/-! ## The theorems

The runs alone and the run in order are two choices of block states, so step 3 joins them. -/

variable {pre : State} {parentHash : Hash32} {last : AccessListBuilder}

/-- The runs alone take each block state from the list. -/
private theorem applyTransactionsFromAccessList_eq_applyTransactionsOn (l : List Transaction) :
    applyTransactionsFromAccessList env pre last.build started l =
      applyTransactionsOn env (fun index _ =>
        { preState := applyAccessList pre (last.build.upTo (UInt32.ofNat index))
          accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ })
        started l :=
  rfl

/-- From Dencun, runs alone that record the changes of their list match the run in order.

The fork is before Hegotá.

The only other case is a Keccak-256 collision of two codes.

A client has `confirmed` when its builder after the withdrawals and requests builds the list.

Those last steps change nothing that the builder holds at earlier positions. -/
theorem applyTransactions_of_applyTransactionsFromAccessList
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The fork is before Hegotá, so each transaction has one call.
    (hlate : fork < .hegota)
    -- Assumed of the state before, as on mainnet: no account is empty.
    --
    -- An entry that leaves an account empty deletes it, so a run alone finds no account there.
    (noEmpty : pre.NoEmptyAccount)
    -- Assumed of the state before, as on mainnet: no empty or absent account holds a nonzero word.
    --
    -- An entry that leaves an address without an account deletes its words, so a run alone reads 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    --
    -- The result compares the code of every account, and the type of a state allows a missing one.
    (available : pre.HasCodes)
    -- Assumed of the state before, as on mainnet: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed of the state before, as on mainnet: no account with nonce 0 has a delegation.
    (hdelegations : DelegationsHaveNonce fork (.ofBlock
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- There are fewer than 2^32 transactions, so each position fits in 32 bits.
    (hlength : transactions.length < 2 ^ 32)
    -- The system calls at the start run in order on that state, and give `started`.
    (hstart : startSystemCalls env parentHash
      (.init { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started)
    -- The output of the runs alone.
    {alone : BodyOutput fork}
    -- The runs alone start from the list of the builder `last`, and give `alone`.
    (h : applyTransactionsFromAccessList env pre last.build started transactions = .ok alone)
    -- The builder `last` holds the changes that these runs record.
    (confirmed : last.SameChangesThrough (UInt32.ofNat transactions.length)
      alone.body.accessListBuilder)
    -- Each account whose storage a run wipes had a nonzero nonce or code, or no storage, in `pre`.
    --
    -- At any other account, the list does not show that the storage is gone.
    (hwipes : ∀ i before,
      applyTransactionsFromAccessList env pre last.build started (transactions.take i) =
        .ok before →
      ∀ address ∈ before.block.storageClears, WipeAllowed pre address) :
    -- Case 1: the transactions run in order, with the same output but the body.
    (∃ body, applyTransactions env started transactions = .ok { alone with body } ∧
      -- The builder holds the same records, so it gives the same list.
      body.accessListBuilder.accounts = alone.body.accessListBuilder.accounts ∧
      -- The block state reads as the state before the block with the changes of the list.
      body.blockState.ReadsAlike
        { preState := applyAccessList pre (last.build.upTo (UInt32.ofNat transactions.length))
          accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }) ∨
      -- Case 2: after some transactions in order, two codes are a Keccak-256 collision.
      ∃ i ≤ transactions.length, ∃ before,
        applyTransactions env started (transactions.take i) = .ok before ∧
          CodesCollide before.block
            (applyAccessList pre (last.build.upTo (UInt32.ofNat i))) := by
  refine Classical.or_iff_not_imp_right.mpr fun noCollision => ?_
  simp only [applyTransactionsFromAccessList_eq_applyTransactionsOn] at h hwipes
  obtain ⟨body, ran, records, -, alike⟩ := applyTransactionsOn_of_readsAlike
    (W := WipeAllowed pre) (state' := fun _ before => before.block)
    (Nat.le_trans (by decide) hfork) hlate (fun _ _ _ member => member) hwipes
    (fun i hi output body ran ran' records wipes => by
      -- The list holds the changes so far, so it gives the state in order.
      have length : (transactions.take i).length = i := List.length_take_of_le hi
      rw [← applyTransactions_eq_applyTransactionsOn] at ran'
      have same := (sameChangesThrough_applyTransactionsOn_take hi hlength h confirmed ran).trans
        (.of_accounts records _)
      have reads := readsAlike_applyAccessList_of_applyTransactions hfork noEmpty noStorage
        available hcode hdelegations (fun hf => absurd hf (Nat.not_le_of_lt hlate))
        (by rw [length]; omega) hstart ran' (fun _ _ _ hf => absurd hf (Nat.not_le_of_lt hlate))
        wipes (by rw [length]; exact same)
      rw [length] at reads
      exact (reads.resolve_right fun collide => noCollision ⟨i, hi, _, ran', collide⟩).symm)
    transactions.length (Nat.le_refl _) alone (by rw [List.take_length]; exact h)
  rw [List.take_length, ← applyTransactions_eq_applyTransactionsOn] at ran
  exact ⟨body, ran, records, alike.symm⟩

/-- From Dencun, transactions that run in order run alone with the same output on their list.

The fork is before Hegotá.

The list is that of a builder `last` with the changes that the run in order records.

The only other case is a Keccak-256 collision of two codes. -/
theorem applyTransactionsFromAccessList_of_applyTransactions
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- The fork is before Hegotá, so each transaction has one call.
    (hlate : fork < .hegota)
    -- Assumed of the state before, as on mainnet: no account is empty.
    --
    -- An entry that leaves an account empty deletes it, so a run alone finds no account there.
    (noEmpty : pre.NoEmptyAccount)
    -- Assumed of the state before, as on mainnet: no empty or absent account holds a nonzero word.
    --
    -- An entry that leaves an address without an account deletes its words, so a run alone reads 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    --
    -- The result compares the code of every account, and the type of a state allows a missing one.
    (available : pre.HasCodes)
    -- Assumed of the state before, as on mainnet: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed of the state before, as on mainnet: no account with nonce 0 has a delegation.
    (hdelegations : DelegationsHaveNonce fork (.ofBlock
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- There are fewer than 2^32 transactions, so each position fits in 32 bits.
    (hlength : transactions.length < 2 ^ 32)
    -- The system calls at the start run in order on that state, and give `started`.
    (hstart : startSystemCalls env parentHash
      (.init { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started)
    -- The transactions run in order, and give `ordered`.
    {ordered : BodyOutput fork} (h : applyTransactions env started transactions = .ok ordered)
    -- The builder `last` holds the changes that these runs record.
    (built : last.SameChangesThrough (UInt32.ofNat transactions.length)
      ordered.body.accessListBuilder)
    -- Each account whose storage they wipe had a nonzero nonce or code, or no storage, in `pre`.
    --
    -- At any other account, the list does not show that the storage is gone.
    (hwipes : ∀ address ∈ ordered.block.storageClears, WipeAllowed pre address) :
    -- Case 1: the runs alone on the list of `last` succeed, with the same output but the body.
    (∃ body, applyTransactionsFromAccessList env pre last.build started transactions =
        .ok { ordered with body } ∧
      -- The builder holds the same records, so it gives the same list.
      body.accessListBuilder.accounts = ordered.body.accessListBuilder.accounts) ∨
      -- Case 2: after some transactions in order, two codes are a Keccak-256 collision.
      ∃ i ≤ transactions.length, ∃ before,
        applyTransactions env started (transactions.take i) = .ok before ∧
          CodesCollide before.block
            (applyAccessList pre (last.build.upTo (UInt32.ofNat i))) := by
  refine Classical.or_iff_not_imp_right.mpr fun noCollision => ?_
  rw [applyTransactions_eq_applyTransactionsOn] at h
  obtain ⟨body, ran, records, -, -⟩ := applyTransactionsOn_of_readsAlike (W := fun _ => True)
    (state' := fun index _ =>
      { preState := applyAccessList pre (last.build.upTo (UInt32.ofNat index))
        accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ })
    (Nat.le_trans (by decide) hfork) hlate
    (fun _ _ _ member => absurd member Std.ExtTreeSet.not_mem_empty) (fun _ _ _ _ _ => trivial)
    (fun i hi output _ ran _ _ _ => by
      have length : (transactions.take i).length = i := List.length_take_of_le hi
      have same := sameChangesThrough_applyTransactionsOn_take hi hlength h built ran
      rw [← applyTransactions_eq_applyTransactionsOn] at h ran
      have reads := readsAlike_applyAccessList_of_applyTransactions hfork noEmpty noStorage
        available hcode hdelegations (fun hf => absurd hf (Nat.not_le_of_lt hlate))
        (by rw [length]; omega) hstart ran (fun _ _ _ hf => absurd hf (Nat.not_le_of_lt hlate))
        (WipesIn.of_clearsLe hwipes (clearsLe_applyTransactions_take hlate hi h ran))
        (by rw [length]; exact same)
      rw [length] at reads
      exact reads.resolve_right fun collide => noCollision ⟨i, hi, _, ran, collide⟩)
    transactions.length (Nat.le_refl _) ordered (by rw [List.take_length]; exact h)
  rw [List.take_length, ← applyTransactionsFromAccessList_eq_applyTransactionsOn] at ran
  exact ⟨body, ran, records⟩

end EthLib.Execution.Blocks
