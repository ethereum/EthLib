module

public import EthLib.Consensus.Credentials

/-!
# Proofs: withdrawal credentials

The first byte determines the kind of credentials, and `0x02` is a kind from Electra.

The Phase 0 and Electra beacon chain specifications set the bytes, §Constants, Withdrawal prefixes.

The fork and the kind of credentials determine the largest effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- A validator has Eth1 withdrawal credentials exactly when its credentials start with `0x01`.

The Phase 0 beacon chain specification sets the prefix `0x01`, §Constants, Withdrawal prefixes. -/
theorem hasEth1WithdrawalCredential_iff {validator : Validator} :
    hasEth1WithdrawalCredential validator = true ↔ validator.withdrawalCredentials[0] = 0x01 := by
  simp [hasEth1WithdrawalCredential, ETH1_ADDRESS_WITHDRAWAL_PREFIX]

/-- Credentials are compounding exactly when their first byte is the prefix `0x02`.

The Electra beacon chain specification sets the prefix `0x02`, §Constants, Withdrawal prefixes. -/
theorem isCompoundingWithdrawalCredential_iff {credentials : Bytes32} :
    isCompoundingWithdrawalCredential credentials = true ↔ credentials[0] = 0x02 := by
  simp [isCompoundingWithdrawalCredential, COMPOUNDING_WITHDRAWAL_PREFIX]

/-- Eth1 withdrawal credentials are not compounding. -/
theorem hasCompoundingWithdrawalCredential_eq_false_of_eth1 {validator : Validator}
    (eth1 : hasEth1WithdrawalCredential validator = true) :
    hasCompoundingWithdrawalCredential validator = false := by
  rw [← Bool.not_eq_true, hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential_iff,
    hasEth1WithdrawalCredential_iff.mp eth1]
  decide

/-- From Electra, credentials whose first byte is `0x01` or `0x02` name an execution address.

No other first byte names one.

The Electra beacon chain specification gives this rule, §Predicates. -/
theorem hasExecutionWithdrawalCredential_iff {validator : Validator} :
    hasExecutionWithdrawalCredential validator = true ↔
      validator.withdrawalCredentials[0] = 0x01 ∨ validator.withdrawalCredentials[0] = 0x02 := by
  rw [hasExecutionWithdrawalCredential, Bool.or_eq_true, hasEth1WithdrawalCredential_iff,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential_iff]

/-- Two validators with the same credentials agree on whether these name an execution address. -/
theorem hasExecutionWithdrawalCredential_congr {validator other : Validator}
    (same : other.withdrawalCredentials = validator.withdrawalCredentials) :
    hasExecutionWithdrawalCredential other = hasExecutionWithdrawalCredential validator := by
  simp only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, same]

/-- The largest effective balance of a validator, from Electra.

It is the Electra maximum when the first byte of its credentials is `0x02`.

Otherwise it is the activation balance.

The Electra beacon chain specification gives this rule, §Helpers, Misc. -/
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

/-- From Electra, the largest effective balance of a validator is the one its credentials give. -/
theorem maxEffectiveBalanceAtFork_of_electra (preset : Preset) {fork : Fork}
    (validator : Validator) (electra : .pectra ≤ fork) :
    maxEffectiveBalanceAtFork preset fork validator = getMaxEffectiveBalance preset validator := by
  exact ite_eq_left electra

/-- Before Electra, the largest effective balance of every validator is the preset maximum. -/
theorem maxEffectiveBalanceAtFork_of_lt_electra (preset : Preset) {fork : Fork}
    (validator : Validator) (before : fork < .pectra) :
    maxEffectiveBalanceAtFork preset fork validator = preset.MAX_EFFECTIVE_BALANCE := by
  exact ite_eq_right (Nat.not_le.mpr before)

end EthLib.Consensus
