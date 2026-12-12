module

public import EthLib.Consensus.Credentials

/-!
# Proofs: withdrawal credentials

The first byte determines the kind of credentials.

The fork and the kind of credentials determine the largest effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- A validator has Eth1 withdrawal credentials exactly when their first byte is `0x01`. -/
theorem hasEth1WithdrawalCredential_iff {validator : Validator} :
    hasEth1WithdrawalCredential validator = true ↔ validator.withdrawalCredentials[0] = 0x01 := by
  simp [hasEth1WithdrawalCredential, ETH1_ADDRESS_WITHDRAWAL_PREFIX]

/-- Credentials are compounding exactly when their first byte is the prefix `0x02`. -/
theorem isCompoundingWithdrawalCredential_iff {credentials : Bytes32} :
    isCompoundingWithdrawalCredential credentials = true ↔ credentials[0] = 0x02 := by
  simp [isCompoundingWithdrawalCredential, COMPOUNDING_WITHDRAWAL_PREFIX]

/-- A validator cannot have both Eth1 and compounding withdrawal credentials. -/
theorem hasEth1_and_compoundingWithdrawalCredential_disjoint (validator : Validator) :
    ¬ (hasEth1WithdrawalCredential validator = true ∧
      hasCompoundingWithdrawalCredential validator = true) := by
  intro ⟨eth1, compounding⟩
  have firstByteEth1 := hasEth1WithdrawalCredential_iff.mp eth1
  have firstByteCompounding := isCompoundingWithdrawalCredential_iff.mp compounding
  have distinct : (0x01 : UInt8) ≠ 0x02 := by decide
  exact distinct (firstByteEth1.symm.trans firstByteCompounding)

/-- Eth1 and compounding credentials are the two kinds that name an execution address. -/
theorem hasExecutionWithdrawalCredential_iff {validator : Validator} :
    hasExecutionWithdrawalCredential validator = true ↔
      hasEth1WithdrawalCredential validator = true ∨
        hasCompoundingWithdrawalCredential validator = true := by
  simp only [hasExecutionWithdrawalCredential, Bool.or_eq_true]

/-- Credentials name an execution address exactly when their first byte is `0x01` or `0x02`. -/
theorem hasExecutionWithdrawalCredential_iff_prefix {validator : Validator} :
    hasExecutionWithdrawalCredential validator = true ↔
      validator.withdrawalCredentials[0] = 0x01 ∨ validator.withdrawalCredentials[0] = 0x02 := by
  rw [hasExecutionWithdrawalCredential_iff, hasEth1WithdrawalCredential_iff,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential_iff]

/-- The largest effective balance of a validator, from Electra.

It is the Electra maximum when the first byte of its credentials is `0x02`.

Otherwise it is the activation balance. -/
theorem getMaxEffectiveBalance_eq (preset : Preset) (validator : Validator) :
    getMaxEffectiveBalance preset validator =
      if validator.withdrawalCredentials[0] = 0x02 then preset.MAX_EFFECTIVE_BALANCE_ELECTRA
      else preset.MIN_ACTIVATION_BALANCE := by
  simp only [getMaxEffectiveBalance, hasCompoundingWithdrawalCredential]
  by_cases compounding : validator.withdrawalCredentials[0] = 0x02
  · simp [compounding, isCompoundingWithdrawalCredential_iff.mpr compounding]
  · have notCompounding : isCompoundingWithdrawalCredential validator.withdrawalCredentials =
        false := by
      simpa [← Bool.not_eq_true] using mt isCompoundingWithdrawalCredential_iff.mp compounding
    simp [compounding, notCompounding]

/-- From Electra, a validator with compounding credentials uses the Electra maximum. -/
theorem withdrawalMaxEffectiveBalance_eq_electra_of_compounding
    (preset : Preset) {fork : Fork} {validator : Validator} (atOrAfter : Fork.pectra ≤ fork)
    (compounding : hasCompoundingWithdrawalCredential validator = true) :
    withdrawalMaxEffectiveBalance preset fork validator = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  simp [withdrawalMaxEffectiveBalance, atOrAfter, getMaxEffectiveBalance, compounding]

/-- From Electra, a validator without compounding credentials uses the activation balance. -/
theorem withdrawalMaxEffectiveBalance_eq_activation_of_not_compounding
    (preset : Preset) {fork : Fork} {validator : Validator} (atOrAfter : Fork.pectra ≤ fork)
    (notCompounding : hasCompoundingWithdrawalCredential validator = false) :
    withdrawalMaxEffectiveBalance preset fork validator = preset.MIN_ACTIVATION_BALANCE := by
  simp [withdrawalMaxEffectiveBalance, atOrAfter, getMaxEffectiveBalance, notCompounding]

/-- Before Electra, every validator uses the same maximum effective balance. -/
theorem withdrawalMaxEffectiveBalance_eq_of_lt_electra
    (preset : Preset) {fork : Fork} (validator : Validator) (before : fork < Fork.pectra) :
    withdrawalMaxEffectiveBalance preset fork validator = preset.MAX_EFFECTIVE_BALANCE := by
  have notAtOrAfter : ¬ (Fork.pectra ≤ fork) := Nat.not_le.mpr before
  simp [withdrawalMaxEffectiveBalance, notAtOrAfter]

end EthLib.Consensus
