module

public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.FrameTransactions.KeyedNonces
public import EthLib.Execution.Transactions.FrameValidity
import EthLib.Base.Proofs.MapM

/-!
# Proofs: keyed nonces give replay protection

Consuming the nonce domain of a frame transaction writes one value into every selected slot.

That value is never the one that the stateful check asks for.

So once a transaction with keys has consumed its domain, the same transaction fails the check.

With no keys, the same holds once the account nonce has reached the sequence.

It also states when the check passes, its first uses, and what consumption leaves unchanged.
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Transactions (checkKeysIncreasing validateNonceKeys)

private theorem pairwise_toNat_lt_cons {first second : U256} {rest : List U256}
    (ordered : first.toNat < second.toNat) :
    (first :: second :: rest).Pairwise (fun a b => a.toNat < b.toNat) ↔
      (second :: rest).Pairwise (fun a b => a.toNat < b.toNat) := by
  rw [List.pairwise_cons]
  refine ⟨And.right, fun tail => ⟨?_, tail⟩⟩
  intro key member
  cases member with
  | head => exact ordered
  | tail _ member =>
    exact Nat.lt_trans ordered ((List.pairwise_cons.mp tail).1 key member)

private theorem checkKeysIncreasing_step (a b : U256) (rest : List U256) (index : Nat) :
    checkKeysIncreasing (a :: b :: rest) index =
      (ensure (a.toNat < b.toNat) (.nonceKeysNotIncreasing (index + 1)) >>=
        fun _ => checkKeysIncreasing (b :: rest) (index + 1)) := rfl

private theorem checkKeysIncreasing_eq_ok_iff (keys : List U256) (index : Nat) :
    checkKeysIncreasing keys index = .ok () ↔
      keys.Pairwise (fun a b => a.toNat < b.toNat) := by
  induction keys generalizing index with
  | nil => simp [checkKeysIncreasing]
  | cons a keys ih =>
    cases keys with
    | nil => simp [checkKeysIncreasing]
    | cons b rest =>
      rw [checkKeysIncreasing_step, bind_unit_ok_iff, ensure_ok_iff, ih]
      refine ⟨fun ⟨ordered, tail⟩ => (pairwise_toNat_lt_cons ordered).mpr tail, ?_⟩
      intro pairwise
      exact ⟨(List.pairwise_cons.mp pairwise).1 b (by simp), (List.pairwise_cons.mp pairwise).2⟩

private theorem checkKeysIncreasing_error_of_not_pairwise (keys : List U256) (index : Nat)
    (unordered : ¬ keys.Pairwise (fun a b => a.toNat < b.toNat)) :
    ∃ i, checkKeysIncreasing keys index = .error (.nonceKeysNotIncreasing i) ∧
      index + 1 ≤ i ∧ i < index + keys.length := by
  induction keys generalizing index with
  | nil => exact (unordered (by simp)).elim
  | cons a keys ih =>
    cases keys with
    | nil => exact (unordered (by simp)).elim
    | cons b rest =>
      rw [checkKeysIncreasing_step]
      by_cases ordered : a.toNat < b.toNat
      · have tail : ¬ (b :: rest).Pairwise (fun a b => a.toNat < b.toNat) :=
          fun h => unordered ((pairwise_toNat_lt_cons ordered).mpr h)
        obtain ⟨i, failed, lower, upper⟩ := ih (index := index + 1) tail
        simp only [ensure, ordered, ↓reduceIte, bind, Except.bind, List.length_cons]
        simp only [List.length_cons] at upper
        exact ⟨i, failed, by omega, by omega⟩
      · simp only [ensure, ordered, ↓reduceIte, bind, Except.bind, List.length_cons]
        exact ⟨index + 1, rfl, Nat.le_refl _, by omega⟩

/-- Nonce key validation requires the count bound and strictly increasing keys. -/
theorem validateNonceKeys_eq_ok_iff (keys : List U256) :
    validateNonceKeys keys = .ok () ↔
      keys.length ≤ MAX_NONCE_KEYS ∧ keys.Pairwise (fun a b => a.toNat < b.toNat) := by
  simp only [validateNonceKeys, bind_unit_ok_iff, ensure_ok_iff, checkKeysIncreasing_eq_ok_iff]

/-- Nonce key validation reports an excessive count before checking the order. -/
theorem validateNonceKeys_error_of_count {keys : List U256} (large : MAX_NONCE_KEYS < keys.length) :
    validateNonceKeys keys = .error (.nonceKeyCount keys.length) := by
  have exceeds := Nat.not_le.mpr large
  simp only [validateNonceKeys, ensure, exceeds, ↓reduceIte, bind, Except.bind]

/-- An unordered list within the count limit reports a nonzero index within the list. -/
theorem validateNonceKeys_error_of_not_pairwise {keys : List U256}
    (count : keys.length ≤ MAX_NONCE_KEYS)
    (unordered : ¬ keys.Pairwise (fun a b => a.toNat < b.toNat)) :
    ∃ index, validateNonceKeys keys = .error (.nonceKeysNotIncreasing index) ∧
      1 ≤ index ∧ index < keys.length := by
  simp only [validateNonceKeys, ensure, count, ↓reduceIte, bind, Except.bind]
  obtain ⟨index, failed, lower, upper⟩ := checkKeysIncreasing_error_of_not_pairwise keys 0 unordered
  exact ⟨index, failed, lower, by simpa using upper⟩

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

/-- After a transaction with keys consumed its domain, each of its keys holds the consumed value.

That value is the sequence plus one, or the single-use sequence itself. -/
theorem currentNonceSeq_consumeNonceSet {fork : Fork} {state state' : TransactionState}
    {tx : FrameTransaction} (hKeys : tx.nonceKeys ≠ [])
    (h : consumeNonceSet fork state tx = .ok state') :
    ∀ key ∈ tx.nonceKeys, currentNonceSeq state' tx.sender key =
      if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1 := by
  obtain ⟨key, keys, hcons⟩ := List.exists_cons_of_ne_nil hKeys
  have hEmpty : tx.nonceKeys.isEmpty = false := by simp [hcons]
  simp only [consumeNonceSet, hEmpty, Bool.false_eq_true, ↓reduceIte] at h
  intro k hk
  unfold currentNonceSeq
  rw [getStorage_foldlM_setStorage _ h k hk, consumed_toNat]

/-- Once a transaction with keys has consumed its domain, the same transaction fails the check.

A sequential use leaves the sequence plus one, and a single-use one leaves a used key. -/
theorem checkNonceSet_consumeNonceSet_keyed {fork : Fork} {state state' : TransactionState}
    {tx : FrameTransaction} (hKeys : tx.nonceKeys ≠ [])
    (h : consumeNonceSet fork state tx = .ok state') :
    checkNonceSet state' tx = .error (if tx.nonceSeq.toNat = MAX_NONCE_SEQ then
      .keyUsed MAX_NONCE_SEQ else .tooLow (tx.nonceSeq.toNat + 1) tx.nonceSeq.toNat) := by
  obtain ⟨key, keys, hcons⟩ := List.exists_cons_of_ne_nil hKeys
  have hCur := currentNonceSeq_consumeNonceSet hKeys h key (by simp [hcons])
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

/-- The sequence check passes exactly when the domain holds the sequence. -/
private theorem checkSequence_eq_ok_iff (current seq : Nat) :
    checkSequence current seq = .ok () ↔ current = seq := by
  unfold checkSequence
  split
  · exact ⟨nofun, fun h => by omega⟩
  · split
    · exact ⟨nofun, fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The loop over the keys passes exactly when each key meets the condition of the sequence. -/
private theorem forIn_nonceKeys_ok_iff (state : TransactionState) (sender : Address)
    (seq : Nat) (keys : List U256) :
    (forIn (m := Except NonceError) keys PUnit.unit fun key _ => do
      let current := currentNonceSeq state sender key
      if seq = MAX_NONCE_SEQ then
        unless current = 0 do throw (.keyUsed current)
      else checkSequence current seq
      pure (ForInStep.yield ())) = .ok () ↔
    ∀ key ∈ keys,
      if seq = MAX_NONCE_SEQ then currentNonceSeq state sender key = 0
      else currentNonceSeq state sender key = seq := by
  rw [forIn_unit_ok_iff fun key => by
    -- No step stops the loop early.
    by_cases hmax : seq = MAX_NONCE_SEQ
    · by_cases hz : currentNonceSeq state sender key = 0 <;>
        simp [hmax, hz, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw]
    · cases h : checkSequence (currentNonceSeq state sender key) seq <;>
        simp [hmax, h, bind, Except.bind, pure, Except.pure]]
  refine forall₂_congr fun key _ => ?_
  by_cases hmax : seq = MAX_NONCE_SEQ
  · by_cases hz : currentNonceSeq state sender key = 0 <;>
      simp [hmax, hz, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp only [hmax, ↓reduceIte, ← checkSequence_eq_ok_iff]
    cases checkSequence (currentNonceSeq state sender key) seq <;>
      simp [bind, Except.bind, pure, Except.pure]

/-- Writing one value into slots of the nonce manager keeps every account record. -/
private theorem getAccountOptional_foldlM_setStorage {slot : U256 → Bytes32} {value : U256} :
    ∀ (keys : List U256) {s s' : TransactionState},
      keys.foldlM (fun s key => s.setStorage NONCE_MANAGER (slot key) value) s = .ok s' →
      ∀ address, s'.getAccountOptional address = s.getAccountOptional address
  | [], s, s', h, _ => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | key :: keys, s, s', h, address => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s₁ h₁
      rw [getAccountOptional_foldlM_setStorage keys h address, getAccountOptional_setStorage h₁]

/-- Writing one value into slots of an address keeps every other slot. -/
private theorem getStorage_foldlM_setStorage_of_ne {address : Address} {slot : U256 → Bytes32}
    {value : U256} {other : Address} {x : Bytes32} :
    ∀ (keys : List U256) {s s' : TransactionState},
      keys.foldlM (fun s key => s.setStorage address (slot key) value) s = .ok s' →
      (other ≠ address ∨ ∀ key ∈ keys, x ≠ slot key) →
      s'.getStorage other x = s.getStorage other x
  | [], s, s', h, _ => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | key :: keys, s, s', h, apart => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s₁ h₁
      rw [getStorage_foldlM_setStorage_of_ne keys h
        (apart.imp_right fun hx k hk => hx k (List.mem_cons_of_mem _ hk))]
      exact getStorage_setStorage_of_ne h₁
        (apart.imp_right fun hx => hx key List.mem_cons_self)

/-- Writing one value into slots of the nonce manager succeeds when it has an account. -/
private theorem foldlM_setStorage_isOk {slot : U256 → Bytes32} {value : U256} :
    ∀ (keys : List U256) (s : TransactionState), (s.getAccountOptional NONCE_MANAGER).isSome →
      ∃ s', keys.foldlM (fun s key => s.setStorage NONCE_MANAGER (slot key) value) s = .ok s'
  | [], s, _ => ⟨s, rfl⟩
  | key :: keys, s, exists_ => by
    obtain ⟨s₁, h₁⟩ := exists_setStorage (slot key) value exists_
    obtain ⟨s', rest⟩ := foldlM_setStorage_isOk (slot := slot) (value := value) keys s₁
      (by rw [getAccountOptional_setStorage h₁]; exact exists_)
    exact ⟨s', by simp only [List.foldlM_cons, bind, Except.bind, h₁, rest]⟩

/-- The nonce check passes exactly when its stateful condition holds, and returns its reads.

With no keys, the account nonce must equal the sequence.

With keys, every key must be unused for the single-use sequence, and hold the sequence otherwise. -/
theorem checkNonceSet_eq_ok_iff (state : TransactionState) (tx : FrameTransaction)
    (after : TransactionState) :
    checkNonceSet state tx = .ok after ↔
      if tx.nonceKeys.isEmpty then
        (state.getAccount tx.sender).nonce = tx.nonceSeq.toNat ∧
        after = state.recordAccountRead tx.sender
      else
        (∀ key ∈ tx.nonceKeys,
          if tx.nonceSeq.toNat = MAX_NONCE_SEQ then currentNonceSeq state tx.sender key = 0
          else currentNonceSeq state tx.sender key = tx.nonceSeq.toNat) ∧
        after = recordNonceReads state tx.sender tx.nonceKeys := by
  unfold checkNonceSet
  by_cases hemp : tx.nonceKeys.isEmpty
  · simp only [hemp, ↓reduceIte, bind_ok_iff, ← checkSequence_eq_ok_iff]
    constructor
    · rintro ⟨⟨⟩, hc, h⟩
      exact ⟨hc, (Except.ok.inj h).symm⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨(), hc, rfl⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind_ok_iff,
      ← forIn_nonceKeys_ok_iff state tx.sender tx.nonceSeq.toNat tx.nonceKeys]
    constructor
    · rintro ⟨⟨⟩, hc, h⟩
      exact ⟨hc, (Except.ok.inj h).symm⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨(), hc, rfl⟩

/-- A passing nonce check without keys records the read of the sender. -/
theorem mem_accountReads_checkNonceSet {state after : TransactionState} {tx : FrameTransaction}
    (hok : checkNonceSet state tx = .ok after) (hKeys : tx.nonceKeys = []) :
    tx.sender ∈ after.accountReads := by
  have hiff := (checkNonceSet_eq_ok_iff state tx after).mp hok
  simp only [hKeys, List.isEmpty_nil, ↓reduceIte] at hiff
  rw [hiff.2]
  exact (TransactionState.mem_accountReads_recordAccountRead state tx.sender tx.sender).mpr
    (.inl rfl)

/-- At most every nonce key is a first use. -/
theorem countFirstUses_le (state : TransactionState) (tx : FrameTransaction) :
    countFirstUses state tx ≤ tx.nonceKeys.length :=
  List.length_filter_le _ _

/-- After a passing check with keys, either every key is a first use or none is.

Every key is one for sequence 0 and for the single-use sequence. -/
theorem countFirstUses_of_checkNonceSet {state after : TransactionState} {tx : FrameTransaction}
    (hok : checkNonceSet state tx = .ok after) (hne : tx.nonceKeys ≠ []) :
    countFirstUses state tx =
      if tx.nonceSeq.toNat = MAX_NONCE_SEQ ∨ tx.nonceSeq.toNat = 0 then tx.nonceKeys.length
      else 0 := by
  have hiff := (checkNonceSet_eq_ok_iff state tx after).mp hok
  have hemp : tx.nonceKeys.isEmpty = false := by
    cases hks : tx.nonceKeys with
    | nil => exact absurd hks hne
    | cons _ _ => rfl
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hiff
  have hall := hiff.1
  unfold countFirstUses
  split
  · -- Every key is unused: the single-use sequence asks it, and sequence 0 is its value.
    rename_i hcond
    congr 1
    refine List.filter_eq_self.mpr fun k hk => decide_eq_true ?_
    have hcur := hall k hk
    by_cases hmax : tx.nonceSeq.toNat = MAX_NONCE_SEQ
    · simpa only [hmax, ↓reduceIte] using hcur
    · simp only [hmax, ↓reduceIte] at hcur
      omega
  · -- Every key holds a positive sequence, so none is unused.
    rename_i hcond
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro k hk
    have hcur := hall k hk
    simp only [not_or] at hcond
    simp only [hcond.1, ↓reduceIte] at hcur
    simp only [decide_eq_true_eq, hcur]
    exact hcond.2

/-- With keys, consuming the nonce domain succeeds exactly when the nonce manager exists. -/
theorem consumeNonceSet_keyed_isOk_iff {fork : Fork} (state : TransactionState)
    (tx : FrameTransaction) (hne : tx.nonceKeys ≠ []) :
    (∃ after, consumeNonceSet fork state tx = .ok after) ↔
      (state.getAccountOptional NONCE_MANAGER).isSome := by
  obtain ⟨key, keys, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hEmpty : tx.nonceKeys.isEmpty = false := by simp [hcons]
  simp only [consumeNonceSet, hEmpty, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun ⟨after, h⟩ => ?_, fun exists_ => foldlM_setStorage_isOk _ state exists_⟩
  -- The first write needs the account of the nonce manager.
  rw [hcons, List.foldlM_cons] at h
  obtain ⟨s₁, h₁, -⟩ := bind_ok_iff.mp h
  cases hnone : state.getAccountOptional NONCE_MANAGER with
  | some _ => rfl
  | none =>
    rw [(setStorage_eq_error_iff state NONCE_MANAGER _ _ (.noAccount NONCE_MANAGER)).mpr
      ⟨hnone, rfl⟩] at h₁
    cases h₁

/-- Consuming the nonce domain with keys keeps every account record. -/
theorem getAccountOptional_consumeNonceSet_keyed {fork : Fork} {state consumed : TransactionState}
    {tx : FrameTransaction} (hne : tx.nonceKeys ≠ [])
    (hcon : consumeNonceSet fork state tx = .ok consumed) (address : Address) :
    consumed.getAccountOptional address = state.getAccountOptional address := by
  have hEmpty : tx.nonceKeys.isEmpty = false := by
    simpa [List.isEmpty_iff] using hne
  simp only [consumeNonceSet, hEmpty, Bool.false_eq_true, ↓reduceIte] at hcon
  exact getAccountOptional_foldlM_setStorage _ hcon address

/-- Consuming the nonce domain with keys keeps every slot other than those of its keys. -/
theorem getStorage_consumeNonceSet_keyed_of_ne {fork : Fork} {state consumed : TransactionState}
    {tx : FrameTransaction} (hne : tx.nonceKeys ≠ [])
    (hcon : consumeNonceSet fork state tx = .ok consumed) {address : Address} {slot : Bytes32}
    (apart : address ≠ NONCE_MANAGER ∨ ∀ k ∈ tx.nonceKeys, slot ≠ nonceSlot tx.sender k) :
    consumed.getStorage address slot = state.getStorage address slot := by
  have hEmpty : tx.nonceKeys.isEmpty = false := by
    simpa [List.isEmpty_iff] using hne
  simp only [consumeNonceSet, hEmpty, Bool.false_eq_true, ↓reduceIte] at hcon
  exact getStorage_foldlM_setStorage_of_ne _ hcon apart

end EthLib.Execution.FrameTransactions
