module

public import EthLib.Execution.Evm.Delegation

/-!
# Proofs: the delegation indicator

The indicator of an address is a valid indicator, and it gives that address back.

Empty code is not an indicator, so an account without code delegates to nothing.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base

/-- An indicator has the size of a marker and an address. -/
theorem size_delegationIndicator (address : Address) :
    (delegationIndicator address).size = DELEGATION_SIZE := by
  rw [delegationIndicator, ByteArray.size_append]
  show 3 + address.toArray.size = 23
  simp

/-- The indicator of an address is a valid indicator. -/
theorem isValidDelegation_delegationIndicator (address : Address) :
    isValidDelegation (delegationIndicator address) = true := by
  simp only [isValidDelegation, size_delegationIndicator, Bool.and_eq_true, decide_eq_true_eq,
    true_and]
  exact ByteArray.extract_append_eq_left rfl

/-- The indicator of an address gives that address back. -/
theorem delegatedAddress_delegationIndicator (address : Address) :
    delegatedAddress (delegationIndicator address) = some address := by
  simp only [delegatedAddress, isValidDelegation_delegationIndicator, ↓reduceDIte,
    Option.some.injEq]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  show (delegationIndicator address)[3 + i]'_ = address[i]
  simp only [delegationIndicator]
  rw [ByteArray.getElem_append_right (by show 3 ≤ 3 + i; omega)]
  simp only [DELEGATION_MARKER, ByteArray.size, Array.size, List.length, Nat.add_sub_cancel_left]
  rfl

/-- Code that delegates is not empty. -/
theorem size_ne_zero_of_delegatedAddress {code : ByteArray} {delegate : Address}
    (h : delegatedAddress code = some delegate) : code.size ≠ 0 := by
  unfold delegatedAddress at h
  split at h
  · rename_i hv
    simp only [isValidDelegation, Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [hv.1, DELEGATION_SIZE]
    omega
  · cases h

/-- Empty code is not a delegation indicator. -/
theorem isValidDelegation_empty : isValidDelegation .empty = false := by
  decide

/-- The delegation marker has three bytes. -/
theorem size_delegationMarker : DELEGATION_MARKER.size = 3 := rfl

/-- The first three bytes of an indicator form the delegation marker. -/
theorem extract_delegationIndicator_marker (address : Address) :
    (delegationIndicator address).extract 0 3 = DELEGATION_MARKER := by
  have h := isValidDelegation_delegationIndicator address
  simp only [isValidDelegation, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Each of the first three indicator bytes equals the corresponding marker byte. -/
theorem getElem_delegationIndicator_marker (address : Address) (i : Nat) (hi : i < 3) :
    (delegationIndicator address)[i]'(by rw [size_delegationIndicator, DELEGATION_SIZE]; omega) =
      DELEGATION_MARKER[i]'(by rw [size_delegationMarker]; exact hi) := by
  unfold delegationIndicator
  exact ByteArray.getElem_append_left (by rw [size_delegationMarker]; exact hi)

/-- The first byte of an indicator is `0xef`. -/
theorem getElem_delegationIndicator_zero (address : Address) :
    (delegationIndicator address)[0]'(by rw [size_delegationIndicator]; decide) = 0xef :=
  getElem_delegationIndicator_marker address 0 (by decide)

/-- The second byte of an indicator is `0x01`. -/
theorem getElem_delegationIndicator_one (address : Address) :
    (delegationIndicator address)[1]'(by rw [size_delegationIndicator]; decide) = 0x01 :=
  getElem_delegationIndicator_marker address 1 (by decide)

/-- The third byte of an indicator is `0x00`. -/
theorem getElem_delegationIndicator_two (address : Address) :
    (delegationIndicator address)[2]'(by rw [size_delegationIndicator]; decide) = 0x00 :=
  getElem_delegationIndicator_marker address 2 (by decide)

/-- The 20 bytes after the marker are the bytes of the address in order. -/
theorem getElem_delegationIndicator_address (address : Address) (i : Fin 20) :
    (delegationIndicator address)[3 + i.val]'(by
      rw [size_delegationIndicator, DELEGATION_SIZE]
      omega) = address[i] := by
  have h := ByteArray.getElem_append_right (a := DELEGATION_MARKER)
    (b := ⟨address.toArray⟩) (i := 3 + i.val) (by rw [size_delegationMarker]; omega)
    (h := by
      rw [ByteArray.size_append, size_delegationMarker]
      show 3 + i.val < 3 + address.toArray.size
      simp
      omega)
  simp only [size_delegationMarker, Nat.add_sub_cancel_left] at h
  exact h.trans (Vector.getElem_toArray _)

/-- Code is a valid delegation indicator exactly when it is the indicator of an address. -/
theorem isValidDelegation_eq_true_iff (code : ByteArray) :
    isValidDelegation code = true ↔ ∃ address, code = delegationIndicator address := by
  constructor
  · intro h
    simp only [isValidDelegation, Bool.and_eq_true, decide_eq_true_eq] at h
    have hsize : code.size = 23 := h.1
    have hmarker : code.extract 0 3 = DELEGATION_MARKER := h.2
    let address := Vector.ofFn fun i : Fin 20 => code[3 + i.val]'(by omega)
    refine ⟨address, ?_⟩
    apply ByteArray.ext_getElem
    · rw [size_delegationIndicator, hsize, DELEGATION_SIZE]
    · intro i hi _
      by_cases hprefix : i < 3
      · have hbyte : (code.extract 0 3)[i]'(by rw [ByteArray.size_extract]; omega) =
            code[i]'hi := by
          rw [ByteArray.getElem_extract]
          simp
        simp only [hmarker] at hbyte
        rw [getElem_delegationIndicator_marker address i hprefix]
        exact hbyte.symm
      · have hindex : 3 + (i - 3) = i := by omega
        have hbyte := getElem_delegationIndicator_address address ⟨i - 3, (by omega)⟩
        simpa [address, hindex] using hbyte.symm
  · rintro ⟨address, rfl⟩
    exact isValidDelegation_delegationIndicator address

/-- The reader returns an address exactly when the code is its indicator. -/
theorem delegatedAddress_eq_some_iff (code : ByteArray) (address : Address) :
    delegatedAddress code = some address ↔ code = delegationIndicator address := by
  constructor
  · intro h
    have hvalid : isValidDelegation code = true := by
      unfold delegatedAddress at h
      split at h
      · assumption
      · cases h
    obtain ⟨delegate, rfl⟩ := (isValidDelegation_eq_true_iff code).mp hvalid
    rw [delegatedAddress_delegationIndicator] at h
    cases h
    rfl
  · rintro rfl
    exact delegatedAddress_delegationIndicator address

/-- The reader returns `none` exactly when the code fails the validity check. -/
theorem delegatedAddress_eq_none_iff (code : ByteArray) :
    delegatedAddress code = none ↔ isValidDelegation code = false := by
  unfold delegatedAddress
  split <;> simp_all

/-- Distinct addresses have distinct delegation indicators. -/
theorem delegationIndicator_injective : Function.Injective delegationIndicator := by
  intro address delegate h
  simpa only [delegatedAddress_delegationIndicator, Option.some.injEq] using
    congrArg delegatedAddress h

end EthLib.Execution.Evm
