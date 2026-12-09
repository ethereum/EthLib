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
theorem delegatedAddress_delegationIndicator (fork : Fork) (address : Address) :
    delegatedAddress fork (delegationIndicator address) = some address := by
  simp only [delegatedAddress, isDelegation, isValidDelegation_delegationIndicator,
    Bool.true_or, ↓reduceDIte, Option.some.injEq]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  show (delegationIndicator address)[3 + i]'_ = address[i]
  simp only [delegationIndicator]
  rw [ByteArray.getElem_append_right (by show 3 ≤ 3 + i; omega)]
  simp only [DELEGATION_MARKER, ByteArray.size, Array.size, List.length, Nat.add_sub_cancel_left]
  rfl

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
