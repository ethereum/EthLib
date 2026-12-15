module

public import EthLib.Execution.Evm.Delegation

/-!
# Proofs: the delegation indicator

The indicator of an address is a valid indicator, and it gives that address back.

Code is an indicator exactly when it is the indicator of an address.

Distinct addresses have distinct indicators.

Empty code is not an indicator, so an account without code delegates to nothing.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base

/-- The delegation marker has three bytes. -/
theorem size_delegationMarker : DELEGATION_MARKER.size = 3 := rfl

/-- An indicator has the size of a marker and an address. -/
theorem size_delegationIndicator (address : Address) :
    (delegationIndicator address).size = DELEGATION_SIZE := by
  rw [delegationIndicator, ByteArray.size_append, size_delegationMarker]
  show 3 + address.toArray.size = 23
  simp

/-- The first three bytes of an indicator form the delegation marker. -/
theorem extract_delegationIndicator_marker (address : Address) :
    (delegationIndicator address).extract 0 3 = DELEGATION_MARKER :=
  ByteArray.extract_append_eq_left rfl

/-- Each of the first three bytes of an indicator equals the byte of the marker at that index. -/
theorem getElem_delegationIndicator_marker (address : Address) (i : Nat) (hi : i < 3) :
    (delegationIndicator address)[i]'(by rw [size_delegationIndicator, DELEGATION_SIZE]; omega) =
      DELEGATION_MARKER[i]'(by rw [size_delegationMarker]; exact hi) :=
  ByteArray.getElem_append_left (by rw [size_delegationMarker]; exact hi)

/-- The 20 bytes after the marker are the bytes of the address in order. -/
theorem getElem_delegationIndicator_address (address : Address) (i : Fin 20) :
    (delegationIndicator address)[3 + i.val]'(by
      rw [size_delegationIndicator, DELEGATION_SIZE]
      omega) = address[i] := by
  simp only [delegationIndicator]
  rw [ByteArray.getElem_append_right (by rw [size_delegationMarker]; omega)]
  simp only [size_delegationMarker, Nat.add_sub_cancel_left]
  exact Vector.getElem_toArray _

/-- The indicator of an address is a valid indicator. -/
theorem isValidDelegation_delegationIndicator (address : Address) :
    isValidDelegation (delegationIndicator address) = true := by
  simp only [isValidDelegation, size_delegationIndicator, extract_delegationIndicator_marker,
    Bool.and_self, decide_true]

/-- The indicator of an address gives that address back. -/
theorem delegatedAddress_delegationIndicator (fork : Fork) (address : Address) :
    delegatedAddress fork (delegationIndicator address) = some address := by
  simp only [delegatedAddress, isDelegation, isValidDelegation_delegationIndicator,
    Bool.true_or, ↓reduceDIte, Option.some.injEq]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact getElem_delegationIndicator_address address ⟨i, hi⟩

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
      -- The first three bytes are the marker.
      by_cases hprefix : i < 3
      · have hbyte : (code.extract 0 3)[i]'(by rw [ByteArray.size_extract]; omega) =
            code[i]'hi := by
          rw [ByteArray.getElem_extract]
          simp
        simp only [hmarker] at hbyte
        rw [getElem_delegationIndicator_marker address i hprefix]
        exact hbyte.symm
      -- Each later byte is a byte of the address read back from the code.
      · have hindex : 3 + (i - 3) = i := by omega
        have hbyte := getElem_delegationIndicator_address address ⟨i - 3, (by omega)⟩
        simpa [address, hindex] using hbyte.symm
  · rintro ⟨address, rfl⟩
    exact isValidDelegation_delegationIndicator address

/-- Reading code at `fork` gives no address exactly when the code is no delegation there. -/
theorem delegatedAddress_eq_none_iff (fork : Fork) (code : ByteArray) :
    delegatedAddress fork code = none ↔ isDelegation fork code = false := by
  unfold delegatedAddress
  split <;> simp_all

/-- Before Hegotá, code gives an address exactly when it is the indicator of that address. -/
theorem delegatedAddress_eq_some_iff {fork : Fork} (hfork : fork < .hegota) (code : ByteArray)
    (address : Address) :
    delegatedAddress fork code = some address ↔ code = delegationIndicator address := by
  constructor
  · intro h
    -- Code that fails the check reads as no address, so this code passes it.
    cases hvalid : isValidDelegation code with
    | false =>
      -- Before Hegotá, only the indicators of EIP-7702 count.
      have hd : isDelegation fork code = false := by
        simp only [isDelegation, hvalid, Bool.false_or, Bool.and_eq_false_iff]
        exact .inl (decide_eq_false_iff_not.mpr fun hle => absurd hfork (Nat.not_lt_of_le hle))
      simp [(delegatedAddress_eq_none_iff fork code).mpr hd] at h
    | true =>
      obtain ⟨delegate, rfl⟩ := (isValidDelegation_eq_true_iff code).mp hvalid
      rw [delegatedAddress_delegationIndicator] at h
      cases h
      rfl
  · rintro rfl
    exact delegatedAddress_delegationIndicator fork address

/-- Distinct addresses have distinct delegation indicators. -/
theorem delegationIndicator_injective : Function.Injective delegationIndicator := by
  intro address delegate h
  simpa only [delegatedAddress_delegationIndicator, Option.some.injEq] using
    congrArg (delegatedAddress .frontier) h

/-- Code that delegates is not empty. -/
theorem size_ne_zero_of_delegatedAddress {fork : Fork} {code : ByteArray} {delegate : Address}
    (h : delegatedAddress fork code = some delegate) : code.size ≠ 0 := by
  unfold delegatedAddress at h
  split at h
  · rename_i hv
    simp only [isDelegation, isValidDelegation, isEcdsaDisabledDelegation, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with hv | ⟨-, hv⟩ <;>
    · rw [hv.1, DELEGATION_SIZE]
      omega
  · cases h

/-- Empty code is not a delegation indicator. -/
theorem isValidDelegation_empty : isValidDelegation .empty = false := by
  decide

/-- Empty code is no delegation indicator at any fork. -/
theorem isDelegation_empty (fork : Fork) : isDelegation fork .empty = false := by
  simp only [isDelegation, isValidDelegation_empty, Bool.false_or, Bool.and_eq_false_iff]
  exact .inr (by decide)

/-! ## The indicators of EIP-7851 -/

/-- An indicator of EIP-7851 is no indicator of EIP-7702: their markers differ. -/
theorem isValidDelegation_eq_false_of_isEcdsaDisabledDelegation {code : ByteArray}
    (h : isEcdsaDisabledDelegation code = true) : isValidDelegation code = false := by
  simp only [isEcdsaDisabledDelegation, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isValidDelegation, h.2, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inr (by decide)

/-- An indicator of EIP-7851 is a delegation from Hegotá. -/
theorem isDelegation_of_isEcdsaDisabledDelegation {fork : Fork} {code : ByteArray}
    (hfork : .hegota ≤ fork) (h : isEcdsaDisabledDelegation code = true) :
    isDelegation fork code = true := by
  simp [isDelegation, h, hfork]

/-- An indicator of EIP-7851 has 23 bytes, so it is not empty. -/
theorem size_of_isEcdsaDisabledDelegation {code : ByteArray}
    (h : isEcdsaDisabledDelegation code = true) : code.size = DELEGATION_SIZE := by
  simp only [isEcdsaDisabledDelegation, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The indicator of EIP-7851 of an address is one. -/
theorem isEcdsaDisabledDelegation_ecdsaDisabledIndicator (address : Address) :
    isEcdsaDisabledDelegation (ecdsaDisabledIndicator address) = true := by
  have hsize : (ecdsaDisabledIndicator address).size = DELEGATION_SIZE := by
    rw [ecdsaDisabledIndicator, ByteArray.size_append]
    show 3 + address.toArray.size = 23
    simp
  simp only [isEcdsaDisabledDelegation, hsize, Bool.and_eq_true, decide_eq_true_eq, true_and]
  exact ByteArray.extract_append_eq_left rfl

/-- From Hegotá, the indicator of EIP-7851 of an address gives that address back. -/
theorem delegatedAddress_ecdsaDisabledIndicator {fork : Fork} (hfork : .hegota ≤ fork)
    (address : Address) :
    delegatedAddress fork (ecdsaDisabledIndicator address) = some address := by
  have hd := isDelegation_of_isEcdsaDisabledDelegation hfork
    (isEcdsaDisabledDelegation_ecdsaDisabledIndicator address)
  simp only [delegatedAddress, hd, ↓reduceDIte, Option.some.injEq]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  show (ecdsaDisabledIndicator address)[3 + i]'_ = address[i]
  simp only [ecdsaDisabledIndicator]
  rw [ByteArray.getElem_append_right (by show 3 ≤ 3 + i; omega)]
  simp only [ECDSA_DISABLED_MARKER, ByteArray.size, Array.size, List.length,
    Nat.add_sub_cancel_left]
  rfl

end EthLib.Execution.Evm
