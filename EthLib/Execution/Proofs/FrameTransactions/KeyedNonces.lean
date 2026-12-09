module

public import EthLib.Execution.FrameTransactions.KeyedNonces
import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: keyed nonce validation, reads, accounting, isolation, and replay

Checking a nonce set matches the expected sequence and records reads without mutating writes.

First-use accounting is bounded by the key count and is exact after a passing keyed check.

Consuming keyed nonces requires the nonce manager, isolates storage, and blocks replay.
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

private theorem checkSequence_eq_ok_iff (current seq : Nat) :
    checkSequence current seq = .ok () ↔ current = seq := by
  unfold checkSequence
  by_cases h1 : seq < current
  · simp only [h1, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h; omega
  · by_cases h2 : current < seq
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; omega
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · intro _; omega
      · intro _; trivial

private theorem recordNonceReads_preserves (state : TransactionState) (sender : Address)
    (keys : List U256) :
    (recordNonceReads state sender keys).parent = state.parent ∧
    (recordNonceReads state sender keys).accountWrites = state.accountWrites ∧
    (recordNonceReads state sender keys).storageWrites = state.storageWrites := by
  induction keys generalizing state with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih =>
    have hstep : recordNonceReads state sender (k :: ks) =
        recordNonceReads (state.recordStorageRead NONCE_MANAGER (nonceSlot sender k)) sender ks :=
      rfl
    rw [hstep]
    exact ih (state.recordStorageRead NONCE_MANAGER (nonceSlot sender k))

private theorem mem_storageReads_recordNonceReads_of_mem (state : TransactionState)
    (sender : Address) (keys : List U256) (slot : Bytes32)
    (h : slot ∈ state.storageReads.getD NONCE_MANAGER ∅) :
    slot ∈ (recordNonceReads state sender keys).storageReads.getD NONCE_MANAGER ∅ := by
  induction keys generalizing state with
  | nil => exact h
  | cons k ks ih =>
    have hstep : recordNonceReads state sender (k :: ks) =
        recordNonceReads (state.recordStorageRead NONCE_MANAGER (nonceSlot sender k)) sender ks :=
      rfl
    rw [hstep]
    apply ih
    exact (TransactionState.mem_storageReads_recordStorageRead state NONCE_MANAGER NONCE_MANAGER
      (nonceSlot sender k) slot).mpr (.inr h)

private theorem mem_storageReads_recordNonceReads (state : TransactionState)
    (sender : Address) (keys : List U256) {k : U256} (hk : k ∈ keys) :
    nonceSlot sender k ∈
      (recordNonceReads state sender keys).storageReads.getD NONCE_MANAGER ∅ := by
  have hmem0 : ∀ (s : TransactionState) (slot : Bytes32),
      slot ∈ (s.recordStorageRead NONCE_MANAGER slot).storageReads.getD NONCE_MANAGER ∅ :=
    fun s slot => (TransactionState.mem_storageReads_recordStorageRead s NONCE_MANAGER NONCE_MANAGER
      slot slot).mpr (.inl ⟨rfl, rfl⟩)
  induction keys generalizing state with
  | nil => cases hk
  | cons hd tl ih =>
    have hstep : recordNonceReads state sender (hd :: tl) =
        recordNonceReads (state.recordStorageRead NONCE_MANAGER (nonceSlot sender hd)) sender tl :=
      rfl
    rw [hstep]
    rcases List.mem_cons.mp hk with hEq | htl
    · rw [hEq]
      exact mem_storageReads_recordNonceReads_of_mem
        (state.recordStorageRead NONCE_MANAGER (nonceSlot sender hd)) sender tl
        (nonceSlot sender hd) (hmem0 state (nonceSlot sender hd))
    · exact ih (state.recordStorageRead NONCE_MANAGER (nonceSlot sender hd)) htl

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
  let body : U256 → PUnit → Except NonceError (ForInStep PUnit) := fun key _ => do
    let current := currentNonceSeq state sender key
    if seq = MAX_NONCE_SEQ then
      unless current = 0 do throw (.keyUsed current)
    else checkSequence current seq
    pure (ForInStep.yield ())
  change forIn (m := Except NonceError) keys PUnit.unit body = .ok () ↔ _
  induction keys with
  | nil =>
    constructor
    · intro _ _ hk; cases hk
    · intro _; rfl
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases hmax : seq = MAX_NONCE_SEQ
    · by_cases hz : currentNonceSeq state sender k = 0
      · have hhead : body k PUnit.unit = .ok (ForInStep.yield ()) := by
          dsimp only [body]
          simp only [hmax, hz, ↓reduceIte, pure, Except.pure]
        rw [hhead]
        change forIn (m := Except NonceError) ks PUnit.unit body = .ok () ↔ _
        rw [ih]
        constructor
        · intro hall key hmem
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp only [hmax, ↓reduceIte]; exact hz
          · exact hall key htl
        · intro hall key htl
          exact hall key (List.mem_cons_of_mem k htl)
      · have hhead : body k PUnit.unit = .error (.keyUsed (currentNonceSeq state sender k)) := by
          dsimp only [body]
          simp only [hmax, hz, ↓reduceIte, bind, Except.bind, pure, Except.pure,
            throw, MonadExcept.throw]
          rfl
        rw [hhead]
        change Except.error (NonceError.keyUsed (currentNonceSeq state sender k)) = .ok () ↔ _
        constructor
        · intro h; cases h
        · intro hall
          have hk := hall k (List.mem_cons_self ..)
          simp only [hmax, ↓reduceIte] at hk
          exact absurd hk hz
    · cases hc : checkSequence (currentNonceSeq state sender k) seq with
      | error e =>
        have hhead : body k PUnit.unit = .error e := by
          dsimp only [body]
          simp only [hmax, ↓reduceIte, bind, Except.bind, hc]
        rw [hhead]
        change Except.error e = .ok () ↔ _
        constructor
        · intro h; cases h
        · intro hall
          have hk := hall k (List.mem_cons_self ..)
          simp only [hmax, ↓reduceIte] at hk
          have hok := (checkSequence_eq_ok_iff (currentNonceSeq state sender k) seq).mpr hk
          rw [hc] at hok
          cases hok
      | ok u =>
        have hkEq := (checkSequence_eq_ok_iff (currentNonceSeq state sender k) seq).mp hc
        have hhead : body k PUnit.unit = .ok (ForInStep.yield ()) := by
          dsimp only [body]
          simp only [hmax, ↓reduceIte, bind, Except.bind, pure, Except.pure, hc]
        rw [hhead]
        change forIn (m := Except NonceError) ks PUnit.unit body = .ok () ↔ _
        rw [ih]
        constructor
        · intro hall key hmem
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp only [hmax, ↓reduceIte]; exact hkEq
          · exact hall key htl
        · intro hall key htl
          exact hall key (List.mem_cons_of_mem k htl)

private theorem foldlM_setStorage_isolation (sender : Address) (val : U256)
    (keys : List U256) (state after : TransactionState)
    (h : keys.foldlM
      (fun s key => s.setStorage NONCE_MANAGER (nonceSlot sender key) val) state = .ok after) :
    (∀ addr, after.getAccountOptional addr = state.getAccountOptional addr) ∧
    (∀ addr slot, (addr ≠ NONCE_MANAGER ∨ ∀ k ∈ keys, slot ≠ nonceSlot sender k) →
      after.getStorage addr slot = state.getStorage addr slot) := by
  induction keys generalizing state with
  | nil =>
    cases h
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | cons hd tl ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : state.setStorage NONCE_MANAGER (nonceSlot sender hd) val with
    | error e =>
      rw [h1] at h
      cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨hacc, hiso⟩ := ih s1 h
      refine ⟨?_, ?_⟩
      · intro addr
        rw [hacc, TransactionState.getAccountOptional_setStorage h1]
      · intro addr slot hcond
        have htlCond : addr ≠ NONCE_MANAGER ∨ ∀ k ∈ tl, slot ≠ nonceSlot sender k := by
          rcases hcond with hne | hall
          · exact .inl hne
          · exact .inr fun k hk => hall k (List.mem_cons_of_mem hd hk)
        have hhdCond : addr ≠ NONCE_MANAGER ∨ slot ≠ nonceSlot sender hd := by
          rcases hcond with hne | hall
          · exact .inl hne
          · exact .inr (hall hd (List.mem_cons_self ..))
        rw [hiso addr slot htlCond]
        exact TransactionState.getStorage_setStorage_of_ne h1 hhdCond

private theorem foldlM_setStorage_exists (sender : Address) (val : U256)
    (keys : List U256) (state : TransactionState)
    (hex : (state.getAccountOptional NONCE_MANAGER).isSome = true) :
    ∃ after, keys.foldlM
      (fun s key => s.setStorage NONCE_MANAGER (nonceSlot sender key) val) state = .ok after := by
  induction keys generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons hd tl ih =>
    obtain ⟨s1, h1⟩ := TransactionState.exists_setStorage (nonceSlot sender hd) val hex
    have hex1 : (s1.getAccountOptional NONCE_MANAGER).isSome = true := by
      rw [TransactionState.getAccountOptional_setStorage h1]
      exact hex
    obtain ⟨after, htl⟩ := ih s1 hex1
    refine ⟨after, ?_⟩
    simp only [List.foldlM_cons, bind, Except.bind, h1, htl]

private theorem foldlM_setStorage_none (sender : Address) (val : U256)
    (hd : U256) (tl : List U256) (state : TransactionState)
    (hnone : state.getAccountOptional NONCE_MANAGER = none) :
    (hd :: tl).foldlM
      (fun s key => s.setStorage NONCE_MANAGER (nonceSlot sender key) val) state =
      .error (.noAccount NONCE_MANAGER) := by
  have herr : state.setStorage NONCE_MANAGER (nonceSlot sender hd) val =
      .error (.noAccount NONCE_MANAGER) :=
    (TransactionState.setStorage_eq_error_iff state NONCE_MANAGER (nonceSlot sender hd) val
      (.noAccount NONCE_MANAGER)).mpr ⟨hnone, rfl⟩
  simp only [List.foldlM_cons, bind, Except.bind, herr]

private theorem countFirstUses_all (state : TransactionState) (tx : FrameTransaction)
    (hall : ∀ k ∈ tx.nonceKeys, currentNonceSeq state tx.sender k = 0) :
    countFirstUses state tx = tx.nonceKeys.length := by
  unfold countFirstUses
  have hf : tx.nonceKeys.filter (fun key => decide (currentNonceSeq state tx.sender key = 0)) =
      tx.nonceKeys := by
    apply List.filter_eq_self.mpr
    intro k hk
    exact decide_eq_true (hall k hk)
  rw [hf]

private theorem countFirstUses_zero (state : TransactionState) (tx : FrameTransaction)
    (hnone : ∀ k ∈ tx.nonceKeys, currentNonceSeq state tx.sender k ≠ 0) :
    countFirstUses state tx = 0 := by
  unfold countFirstUses
  have hf : tx.nonceKeys.filter (fun key => decide (currentNonceSeq state tx.sender key = 0)) =
      [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    simp only [decide_eq_true_eq]
    exact hnone k hk
  rw [hf]
  rfl

/-- Checking a nonce set succeeds iff the nonce or every keyed slot matches the sequence. -/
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
  · simp only [hemp, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    cases hc : checkSequence (state.getAccount tx.sender).nonce tx.nonceSeq.toNat with
    | error e =>
      constructor
      · intro h; cases h
      · intro ⟨heq, _⟩
        have hok := (checkSequence_eq_ok_iff _ _).mpr heq
        rw [hc] at hok
        cases hok
    | ok u =>
      have heq := (checkSequence_eq_ok_iff _ _).mp hc
      constructor
      · intro h
        cases h
        exact ⟨heq, rfl⟩
      · intro ⟨_, rfl⟩
        rfl
  · simp only [hemp]
    have hiff := forIn_nonceKeys_ok_iff state tx.sender tx.nonceSeq.toNat tx.nonceKeys
    cases hf : (forIn (m := Except NonceError) tx.nonceKeys PUnit.unit fun key _ => do
        let current := currentNonceSeq state tx.sender key
        if tx.nonceSeq.toNat = MAX_NONCE_SEQ then
          unless current = 0 do throw (.keyUsed current)
        else checkSequence current tx.nonceSeq.toNat
        pure (ForInStep.yield ())) with
    | error e =>
      simp only [bind, Except.bind, pure, Except.pure]
      constructor
      · intro h; cases h
      · intro ⟨hall, _⟩
        have hok := hiff.mpr hall
        rw [hf] at hok
        cases hok
    | ok u =>
      simp only [bind, Except.bind, pure, Except.pure]
      have hall := hiff.mp hf
      constructor
      · intro h
        cases h
        exact ⟨hall, rfl⟩
      · intro ⟨_, rfl⟩
        rfl

/-- A passing nonce check preserves writes and records the sender or keyed storage reads. -/
theorem checkNonceSet_reads_and_state {state after : TransactionState} {tx : FrameTransaction}
    (hok : checkNonceSet state tx = .ok after) :
    after.parent = state.parent ∧
      after.accountWrites = state.accountWrites ∧
      after.storageWrites = state.storageWrites ∧
      (tx.nonceKeys = [] → tx.sender ∈ after.accountReads) ∧
      (∀ k ∈ tx.nonceKeys,
        nonceSlot tx.sender k ∈ after.storageReads.getD NONCE_MANAGER ∅) := by
  have hiff := (checkNonceSet_eq_ok_iff state tx after).mp hok
  by_cases hemp : tx.nonceKeys.isEmpty
  · simp only [hemp, ↓reduceIte] at hiff
    rcases hiff with ⟨-, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro _
      exact (TransactionState.mem_accountReads_recordAccountRead state tx.sender tx.sender).mpr
        (.inl rfl)
    · intro k hk
      cases hks : tx.nonceKeys with
      | nil => rw [hks] at hk; cases hk
      | cons _ _ => rw [hks] at hemp; cases hemp
  · simp only [hemp] at hiff
    rcases hiff with ⟨-, rfl⟩
    obtain ⟨hp, ha, hs⟩ := recordNonceReads_preserves state tx.sender tx.nonceKeys
    refine ⟨hp, ha, hs, ?_,
      fun k hk => mem_storageReads_recordNonceReads state tx.sender tx.nonceKeys hk⟩
    intro hnil
    rw [hnil] at hemp
    exact absurd rfl hemp

/-- The number of first-use keys never exceeds the total number of nonce keys. -/
theorem countFirstUses_le (state : TransactionState) (tx : FrameTransaction) :
    countFirstUses state tx ≤ tx.nonceKeys.length := by
  unfold countFirstUses
  exact List.length_filter_le _ _

/-- After a passing keyed check, every key is a first use iff the sequence is zero or max. -/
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
  rcases hiff with ⟨hall, -⟩
  by_cases hcond : tx.nonceSeq.toNat = MAX_NONCE_SEQ ∨ tx.nonceSeq.toNat = 0
  · simp only [hcond, ↓reduceIte]
    apply countFirstUses_all
    intro k hk
    have hcur := hall k hk
    rcases hcond with hmax | hz
    · simp only [hmax, ↓reduceIte] at hcur; exact hcur
    · by_cases hmax : tx.nonceSeq.toNat = MAX_NONCE_SEQ
      · simp only [hmax, ↓reduceIte] at hcur; exact hcur
      · simp only [hmax, ↓reduceIte] at hcur; omega
  · simp only [hcond, ↓reduceIte]
    apply countFirstUses_zero
    intro k hk
    have hcur := hall k hk
    have hmax : tx.nonceSeq.toNat ≠ MAX_NONCE_SEQ := fun h => hcond (.inl h)
    have hz : tx.nonceSeq.toNat ≠ 0 := fun h => hcond (.inr h)
    simp only [hmax, ↓reduceIte] at hcur
    rw [hcur]
    exact hz

/-- In keyed mode, consuming a nonce set succeeds iff the nonce manager account exists. -/
theorem consumeNonceSet_keyed_exists_or_error {fork : Fork} (state : TransactionState)
    (tx : FrameTransaction) (hne : tx.nonceKeys ≠ []) :
    ((state.getAccountOptional NONCE_MANAGER).isSome = true →
      ∃ after, consumeNonceSet fork state tx = .ok after) ∧
    (state.getAccountOptional NONCE_MANAGER = none →
      consumeNonceSet fork state tx = .error (.noAccount NONCE_MANAGER)) := by
  cases hks : tx.nonceKeys with
  | nil => exact absurd hks hne
  | cons hd tl =>
    let consumedVal := BitVec.ofNat 256
      (if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1)
    refine ⟨?_, ?_⟩
    · intro hex
      obtain ⟨after, ha⟩ := foldlM_setStorage_exists tx.sender consumedVal (hd :: tl) state hex
      refine ⟨after, ?_⟩
      unfold consumeNonceSet
      rw [hks]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact ha
    · intro hnone
      unfold consumeNonceSet
      rw [hks]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact foldlM_setStorage_none tx.sender consumedVal hd tl state hnone

/-- Consuming keyed nonces preserves accounts and unrelated slots while updating selected keys. -/
theorem consumeNonceSet_keyed_isolation {fork : Fork} {state consumed : TransactionState}
    {tx : FrameTransaction} (hne : tx.nonceKeys ≠ [])
    (hcon : consumeNonceSet fork state tx = .ok consumed) :
    (∀ addr, consumed.getAccountOptional addr = state.getAccountOptional addr) ∧
      (∀ k ∈ tx.nonceKeys,
        currentNonceSeq consumed tx.sender k =
          if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1) ∧
      (∀ addr slot,
        (addr ≠ NONCE_MANAGER ∨ ∀ k ∈ tx.nonceKeys, slot ≠ nonceSlot tx.sender k) →
        consumed.getStorage addr slot = state.getStorage addr slot) := by
  cases hks : tx.nonceKeys with
  | nil => exact absurd hks hne
  | cons hd tl =>
    unfold consumeNonceSet at hcon
    rw [hks] at hcon
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hcon
    obtain ⟨hacc, hiso⟩ := foldlM_setStorage_isolation tx.sender _ (hd :: tl) state consumed hcon
    have hcurAll : ∀ k ∈ hd :: tl,
        currentNonceSeq consumed tx.sender k =
          if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1 := by
      intro k hk
      unfold currentNonceSeq
      rw [getStorage_foldlM_setStorage (hd :: tl) hcon k hk, consumed_toNat]
    exact ⟨hacc, hcurAll, hiso⟩

end EthLib.Execution.FrameTransactions
