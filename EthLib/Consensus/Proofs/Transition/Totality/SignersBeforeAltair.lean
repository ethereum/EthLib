module

public import EthLib.Consensus.Proofs.Transition.Totality.RewardsBeforeAltair
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Transition.PendingIncluders
import EthLib.Consensus.Proofs.Transition.RewardDeltas

/-!
# Proofs: the signers within the active balance, with pending attestations

Before Altair the signers of the previous epoch are those of the pending attestations.

When those are well formed, the condition on the exits bounds the signers at every fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- At every fork, the signers hold at most the total active balance under two conditions.

It assumes that no unslashed validator active in the previous epoch exits at the current epoch.

It assumes that the pending attestations are well formed, which reads only states before Altair. -/
theorem NoExitAtBoundary.signersWithinActive_of_pendingWellFormed
    (noExit : NoExitAtBoundary state) (wellFormed : PendingWellFormed state) :
    SignersWithinActive state := by
  by_cases altair : .altair ≤ fork
  · exact noExit.signersWithinActive altair
  have before : fork < .altair := Nat.lt_of_not_le altair
  refine .of_attestersActive before fun attestations attesters matching listed index member => ?_
  -- A signer signs a pending attestation of the list, and is not slashed.
  obtain ⟨⟨attestation, pending, signers, signersOk, signed⟩, validator, found, unslashed⟩ :=
    mem_getUnslashedAttestingIndices listed member
  have present := getValidator_eq_ok_iff.mp found
  rw [getMatchingSourceAttestations_eq_ok before (.inl rfl), Except.ok.injEq] at matching
  subst matching
  refine mem_getActiveValidatorIndices_of_isActiveAt ?_
  split at pending
  -- At the genesis epoch the list is that of the current epoch, whose signers are active in it.
  · exact wellFormed.signer_active before (current := true) pending signersOk signed
  -- Otherwise the signer is active in the previous epoch, and it does not exit at the boundary.
  · have was := wellFormed.signer_active before (current := false) pending signersOk signed
    obtain ⟨other, read, wasActive⟩ := isActiveAt_eq_true_iff.mp was
    obtain rfl : other = validator := Option.some.inj (read.symm.trans present)
    exact isActiveAt_eq_true_iff.mpr ⟨other, present,
      noExit.isActiveValidator_currentEpoch (Array.mem_of_getElem? present) unslashed wasActive⟩

end EthLib.Consensus
