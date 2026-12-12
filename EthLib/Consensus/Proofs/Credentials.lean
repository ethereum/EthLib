module

public import EthLib.Consensus.Credentials

/-!
# Proofs: withdrawal credentials

Credentials are compounding exactly when their first byte is the prefix `0x02`.

The largest effective balance of a validator then follows from that byte alone.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- Credentials are compounding exactly when their first byte is the prefix `0x02`. -/
theorem isCompoundingWithdrawalCredential_iff {credentials : Bytes32} :
    isCompoundingWithdrawalCredential credentials = true ↔ credentials[0] = 0x02 := by
  simp [isCompoundingWithdrawalCredential, COMPOUNDING_WITHDRAWAL_PREFIX]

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

end EthLib.Consensus
