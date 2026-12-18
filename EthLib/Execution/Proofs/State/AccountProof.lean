module

public import EthLib.Execution.State.AccountProof
public import EthLib.Execution.Proofs.State.Root
public import EthLib.Execution.Proofs.Trie.Binding
public import EthLib.Execution.Trie.Range
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the check of an answer of `eth_getProof`

The theorems prove that the account and slot checks of an answer are sound.

They also prove that the checks are complete.

Others name the first check that fails.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

namespace AccountProof

variable {hash : ByteArray → Hash32}

/-- The value that the account check reads, and the outcome that it gives on that value. -/
theorem verifyAccount_eq_ok {stateRoot : Hash32} {p : AccountProof} {present : Bool}
    -- The account check passes against the state root, with the outcome `present`.
    (h : p.verifyAccount hash stateRoot = .ok present) :
    -- The proof verifies against the state root, with the result `value` under the address.
    ∃ value,
      verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof = .ok value ∧
      -- The rest depends on whether the proof reads a value.
      match value with
      -- A value decodes to the account and the storage root of the answer.
      | some bytes => decodeAccount bytes = .ok (p.account, p.storageHash) ∧
        -- The check then reports the account present.
        present = true
      -- No value means no account, and the fields of the answer fit an address with no account.
      | none =>
        p.absentFields = true ∧
        -- The check then reports the account absent.
        present = false := by
  unfold verifyAccount at h
  cases hv : verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof with
  | error e => simp [hv, Except.mapError, bind, Except.bind] at h
  | ok value =>
    refine ⟨value, rfl, ?_⟩
    simp only [hv, Except.mapError, bind, Except.bind] at h
    cases value with
    | none =>
      by_cases hm : p.absentFields = true
      · simp only [hm, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨hm, h.symm⟩
      · simp [hm, throw, throwThe, MonadExceptOf.throw] at h
    | some bytes =>
      cases hd : decodeAccount bytes with
      | error e => simp [hd] at h
      | ok decoded =>
        obtain ⟨account, storageRoot⟩ := decoded
        simp only [hd] at h
        by_cases hm : account = p.account ∧ storageRoot = p.storageHash
        · obtain ⟨rfl, rfl⟩ := hm
          simp only [and_self, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨hd, h.symm⟩
        · simp [hm, throw, throwThe, MonadExceptOf.throw] at h

/-- The account check passes exactly when the proof gives no value, or a matching value. -/
theorem verifyAccount_eq_ok_iff {stateRoot : Hash32} {p : AccountProof} {present : Bool} :
    -- The account check passes with the outcome `present` exactly when the rest holds.
    p.verifyAccount hash stateRoot = .ok present ↔
      -- The proof verifies against the state root, with the result `value` under the address.
      ∃ value,
        verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof = .ok value ∧
        -- The rest depends on whether the proof reads a value.
        match value with
        -- A value decodes to the account and the storage root of the answer.
        | some bytes => decodeAccount bytes = .ok (p.account, p.storageHash) ∧
          -- The check then reports the account present.
          present = true
        -- No value means no account, and the fields of the answer fit an address with no account.
        | none =>
          p.absentFields = true ∧
          -- The check then reports the account absent.
          present = false := by
  refine ⟨verifyAccount_eq_ok, fun ⟨value, hv, hmatch⟩ => ?_⟩
  unfold verifyAccount
  cases value with
  | none =>
    obtain ⟨ha, rfl⟩ := hmatch
    simp [hv, ha, Except.mapError, bind, Except.bind, pure, Except.pure]
  | some bytes =>
    obtain ⟨hd, rfl⟩ := hmatch
    simp [hv, hd, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The value that the slot check reads, and the outcome that it gives on that value. -/
theorem verifySlot_eq_ok {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    {outcome : SlotOutcome} (h : verifySlot hash storageRoot index s = .ok outcome) :
    ∃ value, verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof = .ok value ∧
      match value with
      | some bytes => (Codec.decode bytes : Except RlpError U256) = .ok s.value ∧ outcome = .set
      | none => s.value = 0 ∧ outcome = .absent := by
  unfold verifySlot at h
  cases hv : verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof with
  | error e => simp [hv, Except.mapError, bind, Except.bind] at h
  | ok value =>
    refine ⟨value, rfl, ?_⟩
    simp only [hv, Except.mapError, bind, Except.bind] at h
    cases value with
    | none =>
      by_cases hz : s.value = 0
      · simp [hz, pure, Except.pure] at h
        exact ⟨hz, h.symm⟩
      · -- The simp set writes the literal of the definition as `0#256`.
        have hz' : ¬s.value = 0#256 := hz
        simp [hz', throw, throwThe, MonadExceptOf.throw] at h
    | some bytes =>
      cases hd : (Codec.decode bytes : Except RlpError U256) with
      | error e => simp [hd] at h
      | ok word =>
        simp only [hd] at h
        by_cases hm : word = s.value
        · subst hm
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨hd, h.symm⟩
        · simp [hm, throw, throwThe, MonadExceptOf.throw] at h

/-- The slot check passes exactly when the proof gives a matching value, or none and the word `0`.

A value must decode to the word of the answer, and the check reports the slot set.

No value means the slot is absent, and the answer must give it the word `0`. -/
theorem verifySlot_eq_ok_iff {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    {outcome : SlotOutcome} :
    verifySlot hash storageRoot index s = .ok outcome ↔
      ∃ value, verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof = .ok value ∧
        match value with
        | some bytes => (Codec.decode bytes : Except RlpError U256) = .ok s.value ∧ outcome = .set
        | none => s.value = 0 ∧ outcome = .absent := by
  refine ⟨verifySlot_eq_ok, fun ⟨value, hv, hmatch⟩ => ?_⟩
  unfold verifySlot
  cases value with
  | none =>
    obtain ⟨hz, rfl⟩ := hmatch
    simp [hv, hz, Except.mapError, bind, Except.bind, pure, Except.pure]
  | some bytes =>
    obtain ⟨hd, rfl⟩ := hmatch
    simp [hv, hd, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A slot with no proof node passes exactly against the root of the empty trie, as absent.

The answer must then give it the word `0`, as for a slot of an account with no storage. -/
theorem verifySlot_nil_eq_ok_iff {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    {outcome : SlotOutcome} (hproof : s.proof = []) :
    verifySlot hash storageRoot index s = .ok outcome ↔
      storageRoot = emptyTrieRoot hash ∧ s.value = 0 ∧ outcome = .absent := by
  rw [verifySlot_eq_ok_iff, hproof]
  constructor
  · rintro ⟨value, hv, hmatch⟩
    obtain ⟨hroot, rfl⟩ := verifyProof_nil_eq_ok_iff.mp hv
    exact ⟨hroot, hmatch⟩
  · rintro ⟨rfl, hz, rfl⟩
    exact ⟨none, verifyProof_emptyTrieRoot_nil hash true _, hz, rfl⟩

/-- An account whose proven fields differ from those of the answer fails with `accountMismatch`. -/
theorem verifyAccount_eq_accountMismatch {stateRoot : Hash32} {p : AccountProof}
    {bytes : ByteArray} {account : Account} {storageRoot : Hash32}
    (hv : verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof = .ok (some bytes))
    (hd : decodeAccount bytes = .ok (account, storageRoot))
    (hne : ¬(account = p.account ∧ storageRoot = p.storageHash)) :
    p.verifyAccount hash stateRoot = .error .accountMismatch := by
  simp [verifyAccount, hv, hd, hne, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- An absent account whose fields do not fit an address with no account fails with a mismatch. -/
theorem verifyAccount_eq_accountMismatch_absent {stateRoot : Hash32} {p : AccountProof}
    (hv : verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof = .ok none)
    (ha : p.absentFields = false) :
    p.verifyAccount hash stateRoot = .error .accountMismatch := by
  simp [verifyAccount, hv, ha, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A slot whose proven word differs from that of the answer fails with `slotMismatch`. -/
theorem verifySlot_eq_slotMismatch {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    {bytes : ByteArray} {word : U256}
    (hv : verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof = .ok (some bytes))
    (hd : (Codec.decode bytes : Except RlpError U256) = .ok word) (hne : word ≠ s.value) :
    verifySlot hash storageRoot index s = .error (.slotMismatch index word s.value) := by
  simp [verifySlot, hv, hd, hne, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A slot that is not set, with a word other than `0` in the answer, fails with a mismatch. -/
theorem verifySlot_eq_slotMismatch_absent {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    (hv : verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof = .ok none)
    (hz : s.value ≠ 0) :
    verifySlot hash storageRoot index s = .error (.slotMismatch index 0 s.value) := by
  simp only [verifySlot, hv, Except.mapError, bind, Except.bind]
  simp only [ite_eq_right hz, throw, throwThe, MonadExceptOf.throw]

/-- The slot checks pass exactly when each slot passes its check at its own index.

The slots are numbered from `index`, and there is one outcome for each slot, in order. -/
theorem verifySlots_eq_ok_iff {storageRoot : Hash32} :
    ∀ {index : Nat} {slots : List StorageProof} {outcomes : List SlotOutcome},
      verifySlots hash storageRoot index slots = .ok outcomes ↔
        ∃ hlen : outcomes.length = slots.length, ∀ (i : Nat) (hi : i < slots.length),
          verifySlot hash storageRoot (index + i) slots[i] = .ok (outcomes[i]'(hlen ▸ hi))
  | index, [], outcomes => by
    cases outcomes <;> simp [verifySlots, pure, Except.pure]
  | index, s :: rest, outcomes => by
    simp only [verifySlots, bind, Except.bind]
    cases hs : verifySlot hash storageRoot index s with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_exists]
      intro _ h
      have := h 0 (by simp)
      simp [hs] at this
    | ok o =>
      cases hr : verifySlots hash storageRoot (index + 1) rest with
      | error e =>
        simp only [reduceCtorEq, false_iff, not_exists]
        intro hlen h
        cases outcomes with
        | nil => simp at hlen
        | cons o' os =>
          -- The checks of the rest pass too, so the recursive call cannot fail.
          have hrest := (verifySlots_eq_ok_iff (index := index + 1) (slots := rest)
            (outcomes := os)).mpr ⟨by simpa using hlen, fun i hi => by
              have := h (i + 1) (by simp [hi])
              simpa [Nat.add_assoc, Nat.add_comm 1 i] using this⟩
          rw [hr] at hrest
          cases hrest
      | ok os =>
        simp only [pure, Except.pure, Except.ok.injEq]
        constructor
        · rintro rfl
          obtain ⟨hlen, h⟩ := (verifySlots_eq_ok_iff (index := index + 1)).mp hr
          refine ⟨by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hs
          | succ i =>
            have := h i (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
        · rintro ⟨hlen, h⟩
          cases outcomes with
          | nil => simp at hlen
          | cons o' os' =>
            have h0 := h 0 (by simp)
            simp only [Nat.add_zero, List.getElem_cons_zero, hs, Except.ok.injEq] at h0
            have hrest := (verifySlots_eq_ok_iff (index := index + 1) (slots := rest)
              (outcomes := os')).mpr ⟨by simpa using hlen, fun i hi => by
                have := h (i + 1) (by simp [hi])
                simpa [Nat.add_assoc, Nat.add_comm 1 i] using this⟩
            rw [hr] at hrest
            cases hrest
            rw [h0]

/-- The slot checks of an absent account pass exactly when each slot gives the word `0`.

Each slot must also have no proof node. -/
theorem verifyAbsentSlots_eq_ok_iff :
    ∀ {index : Nat} {slots : List StorageProof},
      verifyAbsentSlots index slots = .ok () ↔ ∀ s ∈ slots, s.value = 0 ∧ s.proof = []
  | _, [] => by simp [verifyAbsentSlots, pure, Except.pure]
  | index, s :: rest => by
    have ih := verifyAbsentSlots_eq_ok_iff (index := index + 1) (slots := rest)
    by_cases hs : s.value = 0
    · by_cases hp : s.proof = []
      · simp [verifyAbsentSlots, hs, hp, ih]
      · have hp' : s.proof.isEmpty = false := by simpa using hp
        simp only [verifyAbsentSlots, hs, hp']
        simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, hp]
    · simp only [verifyAbsentSlots, ite_eq_right hs]
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq, false_iff]
      exact fun h => hs (h s List.mem_cons_self).1

/-- A whole answer shows the account exactly when the account check passes with it present.

The slots then come out of the slot checks, from index 0. -/
theorem verify_eq_ok_present_iff {stateRoot : Hash32} {p : AccountProof}
    {slots : List SlotOutcome} :
    p.verify hash stateRoot = .ok (.present slots) ↔
      p.verifyAccount hash stateRoot = .ok true ∧
        verifySlots hash p.storageHash 0 p.storageProof = .ok slots := by
  unfold verify
  cases ha : p.verifyAccount hash stateRoot with
  | error e => simp [bind, Except.bind]
  | ok present =>
    cases present with
    | false =>
      cases verifyAbsentSlots 0 p.storageProof <;> simp [bind, Except.bind, pure, Except.pure]
    | true =>
      cases verifySlots hash p.storageHash 0 p.storageProof <;>
        simp [bind, Except.bind, pure, Except.pure]

/-- A whole answer shows the address absent exactly when the account check passes with it absent.

Each slot of the answer must then give the word `0` and no proof node. -/
theorem verify_eq_ok_absent_iff {stateRoot : Hash32} {p : AccountProof} :
    p.verify hash stateRoot = .ok .absent ↔
      p.verifyAccount hash stateRoot = .ok false ∧
        ∀ s ∈ p.storageProof, s.value = 0 ∧ s.proof = [] := by
  rw [← verifyAbsentSlots_eq_ok_iff (index := 0)]
  unfold verify
  cases ha : p.verifyAccount hash stateRoot with
  | error e => simp [bind, Except.bind]
  | ok present =>
    cases present with
    | false =>
      cases h : verifyAbsentSlots 0 p.storageProof <;>
        simp [bind, Except.bind, pure, Except.pure]
    | true =>
      cases verifySlots hash p.storageHash 0 p.storageProof <;>
        simp [bind, Except.bind, pure, Except.pure]

/-! ## First failure -/

/-- The account check fails at the trie proof, the decoding step, or the field check. -/
theorem verifyAccount_eq_error_iff {stateRoot : Hash32} {p : AccountProof} {e : AccountProofError} :
    -- The account check fails with the error `e` exactly when one of three cases holds.
    p.verifyAccount hash stateRoot = .error e ↔
      -- First case: the proof does not verify against the state root, with an error `pe`.
      (∃ pe, verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof =
          .error pe ∧
        -- The error wraps that error of the proof.
        e = .account pe) ∨
      -- Second case: the proof verifies and reads a value `bytes` under the address.
      (∃ bytes, verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof =
          .ok (some bytes) ∧
        -- Either the value does not decode as an account.
        ((∃ re, decodeAccount bytes = .error re ∧
            -- The error is then the encoding error of the account.
            e = .accountEncoding) ∨
          -- Or the value decodes to an account and a storage root.
          (∃ account storageRoot, decodeAccount bytes = .ok (account, storageRoot) ∧
            -- These two are not both those of the answer.
            ¬(account = p.account ∧ storageRoot = p.storageHash) ∧
            -- The error is then the mismatch of the account.
            e = .accountMismatch))) ∨
      -- Third case: the proof verifies and reads no value under the address.
      (verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof =
          .ok none ∧
        -- The fields of the answer do not fit an address with no account.
        p.absentFields = false ∧
        -- The error is the mismatch of the account.
        e = .accountMismatch) := by
  constructor
  · intro h
    cases hv : verifyProof hash stateRoot true ⟨p.address.toArray⟩ p.accountProof with
    | error pe =>
      have he : p.verifyAccount hash stateRoot = .error (.account pe) := by
        simp only [verifyAccount, hv, Except.mapError, bind, Except.bind]
      rw [he] at h
      exact .inl ⟨pe, rfl, (Except.error.inj h).symm⟩
    | ok value =>
      cases value with
      | none =>
        cases ha : p.absentFields with
        | false =>
          rw [verifyAccount_eq_accountMismatch_absent hv ha] at h
          exact .inr (.inr ⟨rfl, rfl, (Except.error.inj h).symm⟩)
        | true =>
          have hok := (verifyAccount_eq_ok_iff (present := false)).mpr
              ⟨none, hv, ha, rfl⟩
          rw [hok] at h
          cases h
      | some bytes =>
        cases hd : decodeAccount bytes with
        | error re =>
          have he : p.verifyAccount hash stateRoot = .error .accountEncoding := by
            simp only [verifyAccount, hv, hd, Except.mapError, bind, Except.bind]
          rw [he] at h
          exact .inr (.inl ⟨bytes, rfl, .inl ⟨re, hd, (Except.error.inj h).symm⟩⟩)
        | ok decoded =>
          obtain ⟨account, storageRoot⟩ := decoded
          by_cases hm : account = p.account ∧ storageRoot = p.storageHash
          · obtain ⟨rfl, rfl⟩ := hm
            have hok := (verifyAccount_eq_ok_iff (present := true)).mpr
              ⟨some bytes, hv, hd, rfl⟩
            rw [hok] at h
            cases h
          · rw [verifyAccount_eq_accountMismatch hv hd hm] at h
            exact .inr (.inl ⟨bytes, rfl, .inr ⟨account, storageRoot, hd, hm,
              (Except.error.inj h).symm⟩⟩)
  · rintro (⟨pe, hv, rfl⟩ | ⟨bytes, hv, hdecode⟩ | ⟨hv, ha, rfl⟩)
    · simp only [verifyAccount, hv, Except.mapError, bind, Except.bind]
    · rcases hdecode with ⟨re, hd, rfl⟩ | ⟨account, storageRoot, hd, hm, rfl⟩
      · simp only [verifyAccount, hv, hd, Except.mapError, bind, Except.bind]
      · exact verifyAccount_eq_accountMismatch hv hd hm
    · exact verifyAccount_eq_accountMismatch_absent hv ha

/-- A slot check fails at the trie proof, the decoding step, or the word check. -/
theorem verifySlot_eq_error_iff {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    -- Let `e` be an error of the slot check.
    {e : AccountProofError} :
    -- The slot check fails with the error `e` exactly when one of three cases holds.
    verifySlot hash storageRoot index s = .error e ↔
      -- First case: the proof does not verify against the storage root, with an error `pe`.
      (∃ pe, verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof =
          .error pe ∧
        -- The error wraps that error of the proof, at the index of the slot.
        e = .slot index pe) ∨
      -- Second case: the proof verifies and reads a value `bytes` under the slot.
      (∃ bytes, verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof =
          .ok (some bytes) ∧
        -- Either the value does not decode as a word.
        ((∃ re, (Codec.decode bytes : Except RlpError U256) = .error re ∧
            -- The error is then the encoding error of the slot.
            e = .slotEncoding index) ∨
          -- Or the value decodes to a word.
          (∃ word, (Codec.decode bytes : Except RlpError U256) = .ok word ∧
            -- That word is not the word of the answer.
            word ≠ s.value ∧
            -- The error is then the mismatch of the slot, with both words.
            e = .slotMismatch index word s.value))) ∨
      -- Third case: the proof verifies and reads no value under the slot.
      (verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof =
          .ok none ∧
        -- The answer gives the slot a word other than 0.
        s.value ≠ 0 ∧
        -- The error is the mismatch of the slot, with the word 0 and the word of the answer.
        e = .slotMismatch index 0 s.value) := by
  constructor
  · intro h
    cases hv : verifyProof hash storageRoot true ⟨s.key.slot.toArray⟩ s.proof with
    | error pe =>
      have he : verifySlot hash storageRoot index s = .error (.slot index pe) := by
        simp only [verifySlot, hv, Except.mapError, bind, Except.bind]
      rw [he] at h
      exact .inl ⟨pe, rfl, (Except.error.inj h).symm⟩
    | ok value =>
      cases value with
      | none =>
        by_cases hz : s.value = 0
        · have hok := (verifySlot_eq_ok_iff (index := index) (outcome := .absent)).mpr
            ⟨none, hv, hz, rfl⟩
          rw [hok] at h
          cases h
        · rw [verifySlot_eq_slotMismatch_absent hv hz] at h
          exact .inr (.inr ⟨rfl, hz, (Except.error.inj h).symm⟩)
      | some bytes =>
        cases hd : (Codec.decode bytes : Except RlpError U256) with
        | error re =>
          have he : verifySlot hash storageRoot index s = .error (.slotEncoding index) := by
            simp only [verifySlot, hv, hd, Except.mapError, bind, Except.bind]
          rw [he] at h
          exact .inr (.inl ⟨bytes, rfl, .inl ⟨re, hd, (Except.error.inj h).symm⟩⟩)
        | ok word =>
          by_cases hm : word = s.value
          · subst word
            have hok := (verifySlot_eq_ok_iff (index := index) (outcome := .set)).mpr
              ⟨some bytes, hv, hd, rfl⟩
            rw [hok] at h
            cases h
          · rw [verifySlot_eq_slotMismatch hv hd hm] at h
            exact .inr (.inl ⟨bytes, rfl, .inr ⟨word, hd, hm, (Except.error.inj h).symm⟩⟩)
  · rintro (⟨pe, hv, rfl⟩ | ⟨bytes, hv, hdecode⟩ | ⟨hv, hz, rfl⟩)
    · simp only [verifySlot, hv, Except.mapError, bind, Except.bind]
    · rcases hdecode with ⟨re, hd, rfl⟩ | ⟨word, hd, hm, rfl⟩
      · simp only [verifySlot, hv, hd, Except.mapError, bind, Except.bind]
      · exact verifySlot_eq_slotMismatch hv hd hm
    · exact verifySlot_eq_slotMismatch_absent hv hz

/-- The index after a slot and a prefix is the index after that prefix, starting one later. -/
private theorem add_length_cons (index : Nat) (s : StorageProof) (pre : List StorageProof) :
    index + (s :: pre).length = index + 1 + pre.length := by
  simp only [List.length_cons]
  omega

/-- The slot checks report the error of the first slot whose check fails. -/
theorem verifySlots_eq_error_iff {storageRoot : Hash32} :
    ∀ {index : Nat} {slots : List StorageProof} {e : AccountProofError},
      verifySlots hash storageRoot index slots = .error e ↔
        ∃ pre s post outcomes, slots = pre ++ s :: post ∧
          verifySlots hash storageRoot index pre = .ok outcomes ∧
          verifySlot hash storageRoot (index + pre.length) s = .error e
  | _, [], _ => by
    constructor
    · intro h
      cases h
    · rintro ⟨pre, _, _, _, hslots, -, -⟩
      cases pre with
      | nil => cases hslots
      | cons _ _ => cases hslots
  | index, a :: rest, e => by
    cases hs : verifySlot hash storageRoot index a with
    | error _ =>
      simp only [verifySlots, hs, bind, Except.bind]
      constructor
      · intro he
        exact ⟨[], a, rest, [], rfl, rfl, by simpa [Except.error.inj he] using hs⟩
      · rintro ⟨pre, s, post, _, hslots, hpre, herr⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hslots
          obtain ⟨rfl, rfl⟩ := hslots
          simpa [hs] using herr
        | cons b pre =>
          simp only [List.cons_append, List.cons.injEq] at hslots
          obtain ⟨rfl, -⟩ := hslots
          simp [verifySlots, hs, bind, Except.bind] at hpre
    | ok outcome =>
      have hstep : verifySlots hash storageRoot index (a :: rest) =
          List.cons outcome <$> verifySlots hash storageRoot (index + 1) rest := by
        simp only [verifySlots, hs, bind, Except.bind]
        cases verifySlots hash storageRoot (index + 1) rest <;> rfl
      rw [hstep, map_eq_error_iff,
        verifySlots_eq_error_iff (index := index + 1) (slots := rest)]
      constructor
      · rintro ⟨pre, s, post, outcomes, hslots, hpre, herr⟩
        refine ⟨a :: pre, s, post, outcome :: outcomes, ?_, ?_, ?_⟩
        · exact congrArg (List.cons a) hslots
        · simp only [verifySlots, hs, hpre, bind, Except.bind, pure, Except.pure]
        · simpa only [add_length_cons] using herr
      · rintro ⟨pre, s, post, _, hslots, hpre, herr⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hslots
          obtain ⟨rfl, -⟩ := hslots
          simp [hs] at herr
        | cons b pre =>
          simp only [List.cons_append, List.cons.injEq] at hslots
          obtain ⟨hhead, hrest⟩ := hslots
          subst b
          have htail : ∃ os, verifySlots hash storageRoot (index + 1) pre = .ok os := by
            cases ht : verifySlots hash storageRoot (index + 1) pre with
            | error _ => simp [verifySlots, hs, ht, bind, Except.bind] at hpre
            | ok os => exact ⟨os, rfl⟩
          obtain ⟨os, hos⟩ := htail
          exact ⟨pre, s, post, os, hrest, hos,
            by simpa only [add_length_cons] using herr⟩

/-- The absent-account slot checks report the first slot with a nonzero word or a proof node.

The word is checked before the proof at each slot. -/
theorem verifyAbsentSlots_eq_error_iff :
    ∀ {index : Nat} {slots : List StorageProof} {e : AccountProofError},
      verifyAbsentSlots index slots = .error e ↔
        ∃ pre s post, slots = pre ++ s :: post ∧
          (∀ t ∈ pre, t.value = 0 ∧ t.proof = []) ∧
          ((s.value ≠ 0 ∧ e = .slotMismatch (index + pre.length) 0 s.value) ∨
            (s.value = 0 ∧ s.proof ≠ [] ∧ e = .absentSlotProof (index + pre.length)))
  | _, [], _ => by
    constructor
    · intro h
      cases h
    · rintro ⟨pre, _, _, hslots, -, -⟩
      cases pre with
      | nil => cases hslots
      | cons _ _ => cases hslots
  | index, a :: rest, e => by
    by_cases hv : a.value = 0
    · by_cases hp : a.proof = []
      · have hstep : verifyAbsentSlots index (a :: rest) =
            verifyAbsentSlots (index + 1) rest := by
          simp [verifyAbsentSlots, hv, hp]
        rw [hstep, verifyAbsentSlots_eq_error_iff (index := index + 1) (slots := rest)]
        constructor
        · rintro ⟨pre, s, post, hslots, hpre, herr⟩
          refine ⟨a :: pre, s, post, congrArg (List.cons a) hslots, ?_, ?_⟩
          · intro t ht
            cases ht with
            | head => exact ⟨hv, hp⟩
            | tail _ ht => exact hpre t ht
          · simpa only [add_length_cons] using herr
        · rintro ⟨pre, s, post, hslots, hpre, herr⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hslots
            obtain ⟨rfl, -⟩ := hslots
            rcases herr with ⟨hne, -⟩ | ⟨-, hne, -⟩
            · exact (hne hv).elim
            · exact (hne hp).elim
          | cons b pre =>
            simp only [List.cons_append, List.cons.injEq] at hslots
            obtain ⟨hhead, hrest⟩ := hslots
            subst b
            exact ⟨pre, s, post, hrest, fun t ht => hpre t (List.mem_cons_of_mem a ht),
              by simpa only [add_length_cons] using herr⟩
      · have hp' : a.proof.isEmpty = false := by simpa using hp
        simp only [verifyAbsentSlots, hv, hp']
        change (Except.error (.absentSlotProof index) : Except AccountProofError Unit) =
          .error e ↔ _
        constructor
        · intro h
          exact ⟨[], a, rest, rfl, by simp, .inr ⟨hv, hp,
            (Except.error.inj h).symm⟩⟩
        · rintro ⟨pre, s, post, hslots, hpre, herr⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hslots
            obtain ⟨rfl, -⟩ := hslots
            rcases herr with ⟨hne, -⟩ | ⟨-, -, rfl⟩
            · exact (hne hv).elim
            · rfl
          | cons b pre =>
            simp only [List.cons_append, List.cons.injEq] at hslots
            obtain ⟨rfl, -⟩ := hslots
            exact (hp (hpre a List.mem_cons_self).2).elim
    · simp only [verifyAbsentSlots, ite_eq_right hv]
      change (Except.error (.slotMismatch index 0 a.value) : Except AccountProofError Unit) =
        .error e ↔ _
      constructor
      · intro h
        exact ⟨[], a, rest, rfl, by simp, .inl ⟨hv, (Except.error.inj h).symm⟩⟩
      · rintro ⟨pre, s, post, hslots, hpre, herr⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hslots
          obtain ⟨rfl, -⟩ := hslots
          rcases herr with ⟨-, rfl⟩ | ⟨hz, -, -⟩
          · rfl
          · exact (hv hz).elim
        | cons b pre =>
          simp only [List.cons_append, List.cons.injEq] at hslots
          obtain ⟨rfl, -⟩ := hslots
          exact (hv (hpre a List.mem_cons_self).1).elim

/-- The whole check reports an account check error unchanged. -/
theorem verify_eq_error_of_verifyAccount_eq_error {stateRoot : Hash32} {p : AccountProof}
    {e : AccountProofError} (h : p.verifyAccount hash stateRoot = .error e) :
    p.verify hash stateRoot = .error e := by
  simp only [verify, h, bind, Except.bind]

/-- For a present account, the whole check reports the first failing slot. -/
theorem verify_eq_error_present_iff {stateRoot : Hash32} {p : AccountProof}
    {e : AccountProofError} (h : p.verifyAccount hash stateRoot = .ok true) :
    p.verify hash stateRoot = .error e ↔
      ∃ pre s post outcomes, p.storageProof = pre ++ s :: post ∧
        verifySlots hash p.storageHash 0 pre = .ok outcomes ∧
        verifySlot hash p.storageHash pre.length s = .error e := by
  have hstep : p.verify hash stateRoot =
      AccountOutcome.present <$> verifySlots hash p.storageHash 0 p.storageProof := by
    simp only [verify, h, bind, Except.bind, ↓reduceIte]
    cases verifySlots hash p.storageHash 0 p.storageProof <;> rfl
  rw [hstep, map_eq_error_iff]
  simpa only [Nat.zero_add] using
    (verifySlots_eq_error_iff (hash := hash) (storageRoot := p.storageHash)
      (index := 0) (slots := p.storageProof) (e := e))

/-- For an absent account, the whole check reports the first slot with a nonzero word or a node. -/
theorem verify_eq_error_absent_iff {stateRoot : Hash32} {p : AccountProof}
    {e : AccountProofError} (h : p.verifyAccount hash stateRoot = .ok false) :
    p.verify hash stateRoot = .error e ↔
      ∃ pre s post, p.storageProof = pre ++ s :: post ∧
        (∀ t ∈ pre, t.value = 0 ∧ t.proof = []) ∧
        ((s.value ≠ 0 ∧ e = .slotMismatch pre.length 0 s.value) ∨
          (s.value = 0 ∧ s.proof ≠ [] ∧ e = .absentSlotProof pre.length)) := by
  have hstep : p.verify hash stateRoot =
      (fun _ => AccountOutcome.absent) <$> verifyAbsentSlots 0 p.storageProof := by
    simp only [verify, h, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
    cases verifyAbsentSlots 0 p.storageProof <;> rfl
  rw [hstep, map_eq_error_iff]
  simpa only [Nat.zero_add] using
    (verifyAbsentSlots_eq_error_iff (index := 0) (slots := p.storageProof) (e := e))

/-- Every slot index in an error of the whole check is less than the number of slots. -/
theorem lt_length_of_verify_eq_error {stateRoot : Hash32} {p : AccountProof}
    {e : AccountProofError} {i : Nat} (h : p.verify hash stateRoot = .error e)
    (hi : (∃ pe, e = .slot i pe) ∨ e = .slotEncoding i ∨
      (∃ expected actual, e = .slotMismatch i expected actual) ∨ e = .absentSlotProof i) :
    i < p.storageProof.length := by
  have prefix_lt {pre : List StorageProof} {s : StorageProof} {post : List StorageProof}
      (hslots : p.storageProof = pre ++ s :: post) : pre.length < p.storageProof.length := by
    rw [hslots]
    simp only [List.length_append, List.length_cons]
    omega
  cases ha : p.verifyAccount hash stateRoot with
  | error _ =>
    rw [verify_eq_error_of_verifyAccount_eq_error ha] at h
    obtain rfl := Except.error.inj h
    rcases verifyAccount_eq_error_iff.mp ha with
      ⟨_, -, rfl⟩ | ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, _, -, -, rfl⟩⟩ | ⟨-, -, rfl⟩ <;>
      simp at hi
  | ok present =>
    cases present with
    | true =>
      obtain ⟨_, _, _, _, hslots, -, herr⟩ := (verify_eq_error_present_iff ha).mp h
      have hlt := prefix_lt hslots
      rcases verifySlot_eq_error_iff.mp herr with
        ⟨_, -, rfl⟩ | ⟨_, -, ⟨_, -, rfl⟩ | ⟨_, -, -, rfl⟩⟩ | ⟨-, -, rfl⟩ <;>
        simp at hi <;> omega
    | false =>
      obtain ⟨_, _, _, hslots, -, herr⟩ := (verify_eq_error_absent_iff ha).mp h
      have hlt := prefix_lt hslots
      rcases herr with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> simp at hi <;> omega

/-! ## Soundness

The state and storage tries of a state have distinct keys, so soundness holds for them as stated.
-/

/-- Soundness of the account check against a secured trie with distinct keys and its root. -/
theorem verifyAccount_sound {trie : Trie} {stateRoot : Hash32} {honest : List ByteArray}
    -- Let `p` be the answer and `present` the outcome of its account check.
    {p : AccountProof} {present : Bool}
    -- The trie has the root `stateRoot`.
    (hroot : root hash trie = .ok stateRoot)
    -- The trie is secured: it keys each value by the hash of its key.
    (hsecured : trie.secured = true)
    -- The trie's own proof of the address is `honest`.
    (hhonest : getProof hash trie ⟨p.address.toArray⟩ = .ok honest)
    -- The keys of the trie are distinct.
    (hkeys : (trie.data.map Prod.fst).Nodup)
    -- The account check of the answer passes against that root, with the outcome `present`.
    (h : p.verifyAccount hash stateRoot = .ok present) :
    -- Either the trie gives the address what the answer reports.
    (match valueAt hash trie ⟨p.address.toArray⟩ with
      -- A value of the trie decodes to the account and the storage root of the answer.
      | some bytes => decodeAccount bytes = .ok (p.account, p.storageHash) ∧
        -- The check then reports the account present.
        present = true
      -- With no value in the trie, the fields of the answer fit an address with no account.
      | none =>
        p.absentFields = true ∧
        -- The check then reports the account absent.
        present = false) ∨
      -- Or a search finds a collision between the account proof, as read, and the trie's own proof.
      (∃ pair,
        findProofCollision hash (readNodes hash stateRoot p.accountProof) honest = some pair ∧
          -- The two inputs of that pair differ and have one hash.
          IsCollision hash pair) ∨
      -- Or it finds two keys of the trie with one hash.
      ∃ pair, findPathCollision hash trie = some pair ∧ IsCollision hash pair := by
  obtain ⟨value, hverify, hvalue⟩ := verifyAccount_eq_ok h
  rw [← hsecured] at hverify
  rcases verifyProof_sound hash hroot hhonest hkeys hverify with ⟨-, hv⟩ | hfound | hfound
  · exact .inl (hv ▸ hvalue)
  · exact .inr (.inl hfound)
  · exact .inr (.inr hfound)

/-- Soundness of the slot check against a secured storage trie with distinct keys and its root. -/
theorem verifySlot_sound {trie : Trie} {storageRoot : Hash32} {honest : List ByteArray}
    -- Let `index` be the position of the slot, `s` its proof and `outcome` its outcome.
    {index : Nat} {s : StorageProof} {outcome : SlotOutcome}
    -- The trie has the root `storageRoot`.
    (hroot : root hash trie = .ok storageRoot)
    -- The trie is secured: it keys each value by the hash of its key.
    (hsecured : trie.secured = true)
    -- The trie's own proof of the slot is `honest`.
    (hhonest : getProof hash trie ⟨s.key.slot.toArray⟩ = .ok honest)
    -- The keys of the trie are distinct.
    (hkeys : (trie.data.map Prod.fst).Nodup)
    -- The slot check passes against that root, with the outcome `outcome`.
    (h : verifySlot hash storageRoot index s = .ok outcome) :
    -- Either the trie gives the slot what the answer reports.
    (match valueAt hash trie ⟨s.key.slot.toArray⟩ with
      -- A value of the trie decodes to the word of the answer.
      | some bytes => (Codec.decode bytes : Except RlpError U256) = .ok s.value ∧
        -- The check then reports the slot set.
        outcome = .set
      -- With no value in the trie, the answer gives the slot the word 0.
      | none => s.value = 0 ∧
        -- The check then reports the slot absent.
        outcome = .absent) ∨
      -- Or a search finds a collision between the slot proof, as read, and the trie's own proof.
      (∃ pair, findProofCollision hash (readNodes hash storageRoot s.proof) honest = some pair ∧
        -- The two inputs of that pair differ and have one hash.
        IsCollision hash pair) ∨
      -- Or it finds two keys of the trie with one hash.
      ∃ pair, findPathCollision hash trie = some pair ∧ IsCollision hash pair := by
  obtain ⟨value, hverify, hvalue⟩ := verifySlot_eq_ok h
  rw [← hsecured] at hverify
  rcases verifyProof_sound hash hroot hhonest hkeys hverify with ⟨-, hv⟩ | hfound | hfound
  · exact .inl (hv ▸ hvalue)
  · exact .inr (.inl hfound)
  · exact .inr (.inr hfound)

/-- Soundness of the account check against the state trie of a state. -/
theorem verifyAccount_sound_state {state : State} {entries : List (ByteArray × ByteArray)}
    -- Let the root, the trie's own proof, the answer and its outcome be given.
    {stateRoot : Hash32} {honest : List ByteArray} {p : AccountProof} {present : Bool}
    -- The entries of the state trie of `state` are `entries`.
    (hentries : stateEntries hash state = .ok entries)
    -- The secured trie of those entries has the root `stateRoot`.
    (hroot : root hash { secured := true, data := entries } = .ok stateRoot)
    -- That trie's own proof of the address is `honest`.
    (hhonest : getProof hash { secured := true, data := entries } ⟨p.address.toArray⟩ = .ok honest)
    -- The account check of the answer passes against that root, with the outcome `present`.
    (h : p.verifyAccount hash stateRoot = .ok present) :
    -- Either the trie gives the address what the answer reports.
    (match valueAt hash { secured := true, data := entries } ⟨p.address.toArray⟩ with
      -- A value of the trie decodes to the account and the storage root of the answer.
      | some bytes => decodeAccount bytes = .ok (p.account, p.storageHash) ∧
        -- The check then reports the account present.
        present = true
      -- With no value in the trie, the fields of the answer fit an address with no account.
      | none =>
        p.absentFields = true ∧
        -- The check then reports the account absent.
        present = false) ∨
      -- Or a search finds a collision between the account proof, as read, and the trie's own proof.
      (∃ pair,
        findProofCollision hash (readNodes hash stateRoot p.accountProof) honest = some pair ∧
          -- The two inputs of that pair differ and have one hash.
          IsCollision hash pair) ∨
      -- Or it finds two keys of the trie with one hash.
      ∃ pair, findPathCollision hash { secured := true, data := entries } = some pair ∧
          IsCollision hash pair :=
  verifyAccount_sound hroot rfl hhonest (stateEntries_nodup hentries) h

/-- Soundness of the slot check against the storage trie of a storage. -/
theorem verifySlot_sound_storage {storage : Std.ExtTreeMap Bytes32 U256}
    -- Let the entries, the root and the trie's own proof of the slot be given.
    {entries : List (ByteArray × ByteArray)} {storageRoot : Hash32} {honest : List ByteArray}
    -- Let `index` be the position of the slot, `s` its proof and `outcome` its outcome.
    {index : Nat} {s : StorageProof} {outcome : SlotOutcome}
    -- The entries of the storage trie of `storage` are `entries`.
    (hentries : storageEntries storage = .ok entries)
    -- The secured trie of those entries has the root `storageRoot`.
    (hroot : root hash { secured := true, data := entries } = .ok storageRoot)
    -- That trie's own proof of the slot is `honest`.
    (hhonest : getProof hash { secured := true, data := entries } ⟨s.key.slot.toArray⟩ = .ok honest)
    -- The slot check passes against that root, with the outcome `outcome`.
    (h : verifySlot hash storageRoot index s = .ok outcome) :
    -- Either the trie gives the slot what the answer reports.
    (match valueAt hash { secured := true, data := entries } ⟨s.key.slot.toArray⟩ with
      -- A value of the trie decodes to the word of the answer.
      | some bytes => (Codec.decode bytes : Except RlpError U256) = .ok s.value ∧
        -- The check then reports the slot set.
        outcome = .set
      -- With no value in the trie, the answer gives the slot the word 0.
      | none => s.value = 0 ∧
        -- The check then reports the slot absent.
        outcome = .absent) ∨
      -- Or a search finds a collision between the slot proof, as read, and the trie's own proof.
      (∃ pair, findProofCollision hash (readNodes hash storageRoot s.proof) honest = some pair ∧
        -- The two inputs of that pair differ and have one hash.
        IsCollision hash pair) ∨
      -- Or it finds two keys of the trie with one hash.
      ∃ pair, findPathCollision hash { secured := true, data := entries } = some pair ∧
          IsCollision hash pair :=
  verifySlot_sound hroot rfl hhonest (storageEntries_nodup hentries) h

/-! ## Completeness -/

/-- Completeness of the account check: the trie's own proof of the address passes. -/
theorem verifyAccount_getProof {trie : Trie} {stateRoot : Hash32} {p : AccountProof}
    -- The trie has the root `stateRoot`.
    (hroot : root hash trie = .ok stateRoot)
    -- The trie is secured: it keys each value by the hash of its key.
    (hsecured : trie.secured = true)
    -- The account proof of the answer is the trie's own proof of the address.
    (hhonest : getProof hash trie ⟨p.address.toArray⟩ = .ok p.accountProof)
    -- The keys of the trie have distinct paths, which in a secured trie means distinct hashes.
    (hpaths : (trie.data.map fun entry => keyPath hash trie.secured entry.1).Nodup) :
    -- The outcome depends on the value that the trie gives the address.
    match valueAt hash trie ⟨p.address.toArray⟩ with
    -- With a value, the answer with the account and storage root of that value passes as present.
    | some bytes =>
      decodeAccount bytes = .ok (p.account, p.storageHash) →
        p.verifyAccount hash stateRoot = .ok true
    -- With no value, the answer whose fields fit an address with no account passes as absent.
    | none =>
      p.absentFields = true → p.verifyAccount hash stateRoot = .ok false := by
  have hverify := verifyProof_getProof hash hroot hhonest hpaths
  rw [hsecured] at hverify
  unfold verifyAccount
  cases hv : valueAt hash trie ⟨p.address.toArray⟩ with
  | none =>
    intro ha
    simp [hverify, hv, ha, Except.mapError, bind, Except.bind, pure, Except.pure]
  | some bytes =>
    intro hd
    simp [hverify, hv, hd, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Completeness of the slot check: the trie's own proof of the slot passes. -/
theorem verifySlot_getProof {trie : Trie} {storageRoot : Hash32} {index : Nat} {s : StorageProof}
    -- The trie has the root `storageRoot`.
    (hroot : root hash trie = .ok storageRoot)
    -- The trie is secured: it keys each value by the hash of its key.
    (hsecured : trie.secured = true)
    -- The proof of the slot is the trie's own proof of the slot.
    (hhonest : getProof hash trie ⟨s.key.slot.toArray⟩ = .ok s.proof)
    -- The keys of the trie have distinct paths, which in a secured trie means distinct hashes.
    (hpaths : (trie.data.map fun entry => keyPath hash trie.secured entry.1).Nodup) :
    -- The outcome depends on the value that the trie gives the slot.
    match valueAt hash trie ⟨s.key.slot.toArray⟩ with
    -- With a value, a slot whose word that value encodes passes as set.
    | some bytes =>
      (Codec.decode bytes : Except RlpError U256) = .ok s.value →
        verifySlot hash storageRoot index s = .ok .set
    -- With no value, a slot with the word 0 passes as absent.
    | none => s.value = 0 → verifySlot hash storageRoot index s = .ok .absent := by
  have hverify := verifyProof_getProof hash hroot hhonest hpaths
  rw [hsecured] at hverify
  unfold verifySlot
  cases hv : valueAt hash trie ⟨s.key.slot.toArray⟩ with
  | none =>
    intro hz
    simp [hverify, hv, hz, Except.mapError, bind, Except.bind, pure, Except.pure]
  | some bytes =>
    intro hd
    simp [hverify, hv, hd, Except.mapError, bind, Except.bind, pure, Except.pure]

end AccountProof

/-! ## The codes of the errors -/

/-- Two errors with one code come from one constructor. -/
theorem AccountProofError.code_injective (e₁ e₂ : AccountProofError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective AccountProofError.code

/-- An account proof error never has the code of a proof error, so one Python class carries both.
-/
theorem AccountProofError.code_ne_proof (e : AccountProofError) (r : Trie.ProofError) :
    e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [AccountProofError.code, Trie.ProofError.code] <;> decide

/-- An account proof error never has the code of a trie error, so one Python class carries both.
-/
theorem AccountProofError.code_ne_trie (e : AccountProofError) (r : Trie.TrieError) :
    e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [AccountProofError.code, Trie.TrieError.code] <;> decide

/-- An account proof error never has the code of a range error, so one Python class carries both.
-/
theorem AccountProofError.code_ne_range (e : AccountProofError) (r : Trie.RangeError) :
    e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [AccountProofError.code, Trie.RangeError.code] <;> decide

end EthLib.Execution.State
