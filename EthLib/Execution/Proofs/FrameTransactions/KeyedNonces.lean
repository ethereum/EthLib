module

public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.FrameTransactions.KeyedNonces

/-!
# Proofs: keyed nonces give replay protection

Consuming the nonce domain of a frame transaction writes one value into every selected slot.

That value is never the one that the stateful check asks for.

So once a transaction with keys has consumed its domain, the same transaction fails the check.

With no keys, the same holds once the account nonce has reached the sequence.
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState

/-- Writing one value into slots of an address keeps every slot there that already holds it. -/
theorem getStorage_foldlM_setStorage_of_eq {address : Address} {slot : U256 → Bytes32}
    {value : U256} {x : Bytes32} :
    ∀ (keys : List U256) {s s' : TransactionState},
      keys.foldlM (fun s key => s.setStorage address (slot key) value) s = .ok s' →
      s.getStorage address x = value → s'.getStorage address x = value
  | [], s, s', h, hx => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hx
  | key :: keys, s, s', h, hx => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s₁ h₁
      refine getStorage_foldlM_setStorage_of_eq keys h ?_
      by_cases hk : x = slot key
      · exact hk ▸ getStorage_setStorage_self h₁
      · exact (getStorage_setStorage_of_ne h₁ (.inr hk)).trans hx

/-- After writing one value into the slot of each key, every such slot holds it. -/
theorem getStorage_foldlM_setStorage {address : Address} {slot : U256 → Bytes32}
    {value : U256} :
    ∀ (keys : List U256) {s s' : TransactionState},
      keys.foldlM (fun s key => s.setStorage address (slot key) value) s = .ok s' →
      ∀ key ∈ keys, s'.getStorage address (slot key) = value
  | [], _, _, _, _, hk => by cases hk
  | key :: keys, s, s', h, k, hk => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s₁ h₁
      rcases List.mem_cons.mp hk with rfl | hk
      · exact getStorage_foldlM_setStorage_of_eq keys h (getStorage_setStorage_self h₁)
      · exact getStorage_foldlM_setStorage keys h k hk

/-- The value that consuming a keyed domain writes, as a number. -/
private theorem consumed_toNat (seq : UInt64) :
    (BitVec.ofNat 256 (if seq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else seq.toNat + 1)).toNat
      = if seq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else seq.toNat + 1 := by
  have hs := seq.toNat_lt
  apply Nat.mod_eq_of_lt
  unfold MAX_NONCE_SEQ
  split <;> omega

/-- Once a transaction with keys has consumed its domain, the same transaction fails the check.

A sequential use leaves the sequence plus one, and a single-use one leaves a used key. -/
theorem checkNonceSet_consumeNonceSet_keyed {fork : Fork} {state state' : TransactionState}
    {tx : FrameTransaction} (hKeys : tx.nonceKeys ≠ [])
    (h : consumeNonceSet fork state tx = .ok state') :
    checkNonceSet state' tx = .error (if tx.nonceSeq.toNat = MAX_NONCE_SEQ then
      .keyUsed MAX_NONCE_SEQ else .tooLow (tx.nonceSeq.toNat + 1) tx.nonceSeq.toNat) := by
  obtain ⟨key, keys, hcons⟩ := List.exists_cons_of_ne_nil hKeys
  have hEmpty : tx.nonceKeys.isEmpty = false := by simp [hcons]
  simp only [consumeNonceSet, hEmpty, Bool.false_eq_true, ↓reduceIte] at h
  have hSlot := getStorage_foldlM_setStorage _ h key (by simp [hcons])
  have hCur : currentNonceSeq state' tx.sender key =
      if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1 := by
    unfold currentNonceSeq
    rw [hSlot, consumed_toNat]
  simp only [checkNonceSet, hcons, List.forIn_cons]
  by_cases hMax : tx.nonceSeq.toNat = MAX_NONCE_SEQ
  · simp only [hMax, ↓reduceIte] at hCur
    have hne : ¬currentNonceSeq state' tx.sender key = 0 := by
      rw [hCur]; unfold MAX_NONCE_SEQ; decide
    have h0 : MAX_NONCE_SEQ ≠ 0 := by unfold MAX_NONCE_SEQ; decide
    simp [hMax, hCur, h0, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp only [hMax, ↓reduceIte] at hCur
    simp [hMax, hCur, checkSequence, bind, Except.bind]

/-- A transaction without keys fails the check once it consumed its domain.

The account nonce before the consumption must be at least the sequence. -/
theorem checkNonceSet_consumeNonceSet_legacy {fork : Fork} {state state' : TransactionState}
    {tx : FrameTransaction} (hKeys : tx.nonceKeys = [])
    (hNonce : tx.nonceSeq.toNat ≤ (state.getAccount tx.sender).nonce)
    (h : consumeNonceSet fork state tx = .ok state') :
    checkNonceSet state' tx =
      .error (.tooLow ((state.getAccount tx.sender).nonce + 1) tx.nonceSeq.toNat) := by
  simp only [consumeNonceSet, hKeys, List.isEmpty_nil, ↓reduceIte] at h
  have hAcc := (getAccount_incrementNonce h).1
  have hlt : tx.nonceSeq.toNat < (state.getAccount tx.sender).nonce + 1 := by omega
  simp [checkNonceSet, hKeys, checkSequence, hAcc, hlt, bind, Except.bind]

end EthLib.Execution.FrameTransactions
