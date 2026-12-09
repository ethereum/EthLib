module

public import EthLib.Execution.Evm.TransactionDiff
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: EIP-7906 transaction diff isolation and TXTRACE soundness

Rolling back to a same-block checkpoint restores the transaction diff and keeps reads.

Applying state-gas refill refunds leaves all five transaction diff tables unchanged.

Every balance, storage slot, code, and nonce diff entry records a strict net change.

Out-of-range and nonzero scalar trace queries return none, and topic queries decode topics.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

private theorem unrolled_logs_empty (receipts : List FrameReceipt) :
    ((receipts.map FrameReceipt.unrolled).map FrameReceipt.logs).flatten = [] := by
  induction receipts with
  | nil => rfl
  | cons _ rest ih =>
    change [] ++ ((rest.map FrameReceipt.unrolled).map FrameReceipt.logs).flatten = []
    exact ih

private theorem unrolled_stateGas_zero (receipts : List FrameReceipt) :
    ((receipts.map FrameReceipt.unrolled).map fun r => r.gasUsed.state).sum = 0 := by
  induction receipts with
  | nil => rfl
  | cons _ rest ih =>
    change 0 + ((rest.map FrameReceipt.unrolled).map fun r => r.gasUsed.state).sum = 0
    rw [Nat.zero_add]
    exact ih

private theorem applyRefunds_map_logs (receipts : List FrameReceipt)
    (refunds : Std.ExtTreeMap Nat Nat) :
    (applyRefunds receipts refunds).map FrameReceipt.logs =
      receipts.map FrameReceipt.logs := by
  apply List.ext_getElem
  · simp [applyRefunds]
  · intro i _ _
    simp [applyRefunds]

private theorem option_bind_some_eq_map {α β : Type} (o : Option α) (f : α → β) :
    (o.bind fun x => some (f x)) = o.map f := by
  cases o <;> rfl

/-- Rolling back to a same-block checkpoint restores the diff, keeps reads, and clears state gas. -/
theorem transactionDiff_rollback
    (run : FrameRun) (checkpoint : FrameCheckpoint)
    (hparent : run.state.parent = checkpoint.run.state.parent) :
    let reverted := run.rollback checkpoint
    transactionDiff reverted.state reverted.receipts =
        transactionDiff checkpoint.run.state checkpoint.run.receipts ∧
      reverted.state.accountReads = run.state.accountReads ∧
      reverted.state.storageReads = run.state.storageReads ∧
      reverted.state.createdAccounts = run.state.createdAccounts ∧
      (reverted.receipts.map fun r => r.gasUsed.state).sum =
        (checkpoint.run.receipts.map fun r => r.gasUsed.state).sum := by
  have haccW : (run.rollback checkpoint).state.accountWrites =
      checkpoint.run.state.accountWrites := rfl
  have hstoW : (run.rollback checkpoint).state.storageWrites =
      checkpoint.run.state.storageWrites := rfl
  have hpar : (run.rollback checkpoint).state.parent = checkpoint.run.state.parent := hparent
  have hpreAccFn : (run.rollback checkpoint).state.getPreStateAccount =
      checkpoint.run.state.getPreStateAccount := by
    funext a
    unfold TransactionState.getPreStateAccount TransactionState.getPreStateAccountOptional
    rw [hpar]
  have hpreStoFn : preStateStorage (run.rollback checkpoint).state =
      preStateStorage checkpoint.run.state := by
    funext a k
    unfold preStateStorage
    rw [hpar]
  have hev : ((run.rollback checkpoint).receipts.map FrameReceipt.logs).flatten =
      (checkpoint.run.receipts.map FrameReceipt.logs).flatten := by
    change ((checkpoint.run.receipts ++
      (run.receipts.drop checkpoint.first).map FrameReceipt.unrolled).map
        FrameReceipt.logs).flatten = _
    rw [List.map_append, List.flatten_append, unrolled_logs_empty, List.append_nil]
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · unfold transactionDiff
    dsimp only
    rw [haccW, hstoW, hpreAccFn, hpreStoFn, hev]
  · change ((checkpoint.run.receipts ++
      (run.receipts.drop checkpoint.first).map FrameReceipt.unrolled).map
        fun r => r.gasUsed.state).sum = _
    rw [List.map_append, List.sum_append, unrolled_stateGas_zero, Nat.add_zero]

/-- Applying state-gas refill refunds leaves all five transaction diff tables unchanged. -/
theorem transactionDiff_applyRefunds
    (state : TransactionState) (receipts : List FrameReceipt)
    (refunds : Std.ExtTreeMap Nat Nat) :
    transactionDiff state (applyRefunds receipts refunds) =
      transactionDiff state receipts := by
  unfold transactionDiff
  dsimp only
  rw [applyRefunds_map_logs]

/-- Every balance entry in a transaction diff has distinct pre-state and post-state balances. -/
theorem transactionDiff_balances_ne (state : TransactionState)
    (receipts : List FrameReceipt) {a : Address} {b₁ b₂ : U256}
    (h : (a, b₁, b₂) ∈ (transactionDiff state receipts).balances) :
    b₁ ≠ b₂ := by
  unfold transactionDiff at h
  dsimp only at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨_, before, after⟩, -, heq⟩
  by_cases hsame : before.balance = after.balance
  · simp only [hsame, ↓reduceIte] at heq
    cases heq
  · simp only [hsame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨-, rfl, rfl⟩
    exact hsame

/-- Every storage slot entry in a transaction diff has distinct pre-state and post-state values. -/
theorem transactionDiff_slots_ne (state : TransactionState)
    (receipts : List FrameReceipt) {a : Address} {v₁ v₂ : U256} {k : Bytes32}
    (h : (a, v₁, v₂, k) ∈ (transactionDiff state receipts).slots) :
    v₁ ≠ v₂ := by
  unfold transactionDiff at h
  dsimp only at h
  rw [List.mem_flatMap] at h
  rcases h with ⟨⟨a', written⟩, -, hmem⟩
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨⟨k', after⟩, -, heq⟩
  dsimp only at heq
  by_cases hsame : preStateStorage state a' k' = after
  · simp only [hsame, ↓reduceIte] at heq
    cases heq
  · simp only [hsame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨-, rfl, rfl, -⟩
    exact hsame

/-- Every code entry in a transaction diff has distinct pre-state and post-state code hashes. -/
theorem transactionDiff_codes_ne (state : TransactionState)
    (receipts : List FrameReceipt) {a : Address} {c₁ c₂ : Hash32}
    (h : (a, c₁, c₂) ∈ (transactionDiff state receipts).codes) :
    c₁ ≠ c₂ := by
  unfold transactionDiff at h
  dsimp only at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨_, before, after⟩, -, heq⟩
  by_cases hsame : before.codeHash = after.codeHash
  · simp only [hsame, ↓reduceIte] at heq
    cases heq
  · simp only [hsame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨-, rfl, rfl⟩
    exact hsame

/-- Every nonce entry in a transaction diff has distinct pre-state and post-state nonces. -/
theorem transactionDiff_nonces_ne (state : TransactionState)
    (receipts : List FrameReceipt) {a : Address} {n₁ n₂ : Nat}
    (h : (a, n₁, n₂) ∈ (transactionDiff state receipts).nonces) :
    n₁ ≠ n₂ := by
  unfold transactionDiff at h
  dsimp only at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨_, before, after⟩, -, heq⟩
  by_cases hsame : before.nonce = after.nonce
  · simp only [hsame, ↓reduceIte] at heq
    cases heq
  · simp only [hsame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨-, rfl, rfl⟩
    exact hsame

/-- Every trace query above the last defined parameter code returns none. -/
theorem transactionDiff_trace_out_of_range (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) (param index : U256) (h : 0x1A < param.toNat) :
    diff.trace maxCost payer param index = none := by
  have ⟨k, hk⟩ : ∃ k, param.toNat = k + 27 := ⟨param.toNat - 27, by omega⟩
  unfold TransactionDiff.trace
  dsimp only
  rw [hk]
  rfl

/-- Every scalar count or payment trace query rejects nonzero indices. -/
theorem transactionDiff_trace_scalar_nonzero (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) (index : U256) (hne : index ≠ 0) :
    diff.trace maxCost payer (BitVec.ofNat 256 0x00) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x01) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x02) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x03) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x11) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x19) index = none ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x1A) index = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (if index = 0 then some (BitVec.ofNat 256 diff.balances.length) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then some (BitVec.ofNat 256 diff.slots.length) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then some (BitVec.ofNat 256 diff.codes.length) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then some (BitVec.ofNat 256 diff.nonces.length) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then some (BitVec.ofNat 256 diff.events.length) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then some (BitVec.ofNat 256 maxCost) else none) = none
    simp only [hne, ↓reduceIte]
  · change (if index = 0 then
      some (match payer with | some p => p.toU256 | none => 0) else none) = none
    simp only [hne, ↓reduceIte]

/-- Topic trace queries decode the four topic slots of the indexed event as big-endian words. -/
theorem transactionDiff_trace_topics (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) (index : U256) :
    diff.trace maxCost payer (BitVec.ofNat 256 0x14) index =
        (diff.events[index.toNat]?.bind fun e => e.topics[0]?.map U256.fromBeBytes) ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x15) index =
        (diff.events[index.toNat]?.bind fun e => e.topics[1]?.map U256.fromBeBytes) ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x16) index =
        (diff.events[index.toNat]?.bind fun e => e.topics[2]?.map U256.fromBeBytes) ∧
      diff.trace maxCost payer (BitVec.ofNat 256 0x17) index =
        (diff.events[index.toNat]?.bind fun e => e.topics[3]?.map U256.fromBeBytes) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (diff.events[index.toNat]?.bind fun e =>
      e.topics[0]?.bind fun t => some (U256.fromBeBytes t)) = _
    cases diff.events[index.toNat]? with
    | none => rfl
    | some e => exact option_bind_some_eq_map e.topics[0]? U256.fromBeBytes
  · change (diff.events[index.toNat]?.bind fun e =>
      e.topics[1]?.bind fun t => some (U256.fromBeBytes t)) = _
    cases diff.events[index.toNat]? with
    | none => rfl
    | some e => exact option_bind_some_eq_map e.topics[1]? U256.fromBeBytes
  · change (diff.events[index.toNat]?.bind fun e =>
      e.topics[2]?.bind fun t => some (U256.fromBeBytes t)) = _
    cases diff.events[index.toNat]? with
    | none => rfl
    | some e => exact option_bind_some_eq_map e.topics[2]? U256.fromBeBytes
  · change (diff.events[index.toNat]?.bind fun e =>
      e.topics[3]?.bind fun t => some (U256.fromBeBytes t)) = _
    cases diff.events[index.toNat]? with
    | none => rfl
    | some e => exact option_bind_some_eq_map e.topics[3]? U256.fromBeBytes

/-- Starting a frame loop from a fresh block state produces an empty five-table transaction diff. -/
theorem transactionDiff_frameLoop_start (tx : FrameTransaction) (block : BlockState) :
    transactionDiff (FrameLoop.start tx (TransactionState.ofBlock block)).run.state
      (FrameLoop.start tx (TransactionState.ofBlock block)).run.receipts =
      ⟨[], [], [], [], []⟩ := rfl

end EthLib.Execution.Transactions
