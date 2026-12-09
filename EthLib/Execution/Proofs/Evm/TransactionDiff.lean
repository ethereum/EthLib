module

public import EthLib.Execution.Evm.TransactionDiff

/-!
# Proofs: the transaction diff and `TXTRACE`

The diff reads a state only through its writes and the block that it started from.

Every balance, slot, code and nonce entry of the diff records a change.

`TXTRACE` halts on a parameter above `0x1A`, and on a nonzero index where it takes none.

Source: [EIP-7906][eip-7906].

[eip-7906]: https://github.com/ethereum/EIPs/blob/25ac2920ea3a958911e380498bb7c8fbca201542/EIPS/eip-7906.md#transaction-trace-opcode
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.State

/-- Two states with one block, one set of account writes and one of storage writes have one diff. -/
theorem transactionDiff_congr_of_eq {s1 s2 : TransactionState} (hparent : s1.parent = s2.parent)
    (haccount : s1.accountWrites = s2.accountWrites)
    (hstorage : s1.storageWrites = s2.storageWrites) (receipts : List FrameReceipt) :
    transactionDiff s1 receipts = transactionDiff s2 receipts := by
  have hpreAccount : s1.getPreStateAccount = s2.getPreStateAccount := by
    funext a
    unfold TransactionState.getPreStateAccount TransactionState.getPreStateAccountOptional
    rw [hparent]
  have hpreStorage : preStateStorage s1 = preStateStorage s2 := by
    funext a k
    unfold preStateStorage
    rw [hparent]
  unfold transactionDiff
  rw [haccount, hstorage, hpreAccount, hpreStorage]

/-- Every balance entry of the diff has distinct balances before and now. -/
theorem ne_of_mem_balances_transactionDiff {state : TransactionState}
    {receipts : List FrameReceipt} {a : Address} {b₁ b₂ : U256}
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

/-- Every slot entry of the diff has distinct words before and now. -/
theorem ne_of_mem_slots_transactionDiff {state : TransactionState}
    {receipts : List FrameReceipt} {a : Address} {v₁ v₂ : U256} {k : Bytes32}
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

/-- Every code entry of the diff has distinct code hashes before and now. -/
theorem ne_of_mem_codes_transactionDiff {state : TransactionState}
    {receipts : List FrameReceipt} {a : Address} {c₁ c₂ : Hash32}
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

/-- Every nonce entry of the diff has distinct nonces before and now. -/
theorem ne_of_mem_nonces_transactionDiff {state : TransactionState}
    {receipts : List FrameReceipt} {a : Address} {n₁ n₂ : Nat}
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

/-- `TXTRACE` halts on every parameter above `0x1A`. -/
theorem TransactionDiff.trace_eq_none_of_lt (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) {param : U256} (index : U256) (h : 0x1A < param.toNat) :
    diff.trace maxCost payer param index = none := by
  obtain ⟨k, hk⟩ : ∃ k, param.toNat = k + 0x1B := ⟨param.toNat - 0x1B, by omega⟩
  unfold TransactionDiff.trace
  dsimp only
  rw [hk]
  rfl

/-- `TXTRACE` halts on a nonzero index for the counts, the gas pre-charge and the payer. -/
theorem TransactionDiff.trace_eq_none_of_ne_zero (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) {param index : U256}
    (hparam : param.toNat ∈ [0x00, 0x01, 0x02, 0x03, 0x11, 0x19, 0x1A]) (hne : index ≠ 0) :
    diff.trace maxCost payer param index = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hparam
  unfold TransactionDiff.trace
  dsimp only
  rcases hparam with h | h | h | h | h | h | h <;> rw [h] <;>
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- `TXTRACE` reads the topic `n` of the event at an index, and halts if it has none. -/
theorem TransactionDiff.trace_topic (diff : TransactionDiff) (maxCost : Nat)
    (payer : Option Address) (index : U256) {n : Nat} (hn : n < 4) :
    diff.trace maxCost payer (BitVec.ofNat 256 (0x14 + n)) index =
      diff.events[index.toNat]?.bind fun e =>
        e.topics[n]?.bind fun t => some (U256.fromBeBytes t) := by
  have hparam : (BitVec.ofNat 256 (0x14 + n)).toNat = 0x14 + n := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold TransactionDiff.trace
  dsimp only
  rw [hparam]
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

end EthLib.Execution.Evm
