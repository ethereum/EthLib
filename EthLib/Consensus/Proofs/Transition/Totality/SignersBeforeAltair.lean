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

It assumes that the pending attestations are well formed.

Every state from Altair meets that premise, since it reads only states before Altair. -/
theorem NoExitAtBoundary.signersWithinActive_of_pendingWellFormed
    (noExit : NoExitAtBoundary state) (wellFormed : PendingWellFormed state) :
    SignersWithinActive config state := by
  by_cases altair : .altair ≤ fork
  · exact noExit.signersWithinActive altair
  have before : fork < .altair := Nat.lt_of_not_le altair
  refine .of_attestersActive before fun attestations attesters matching listed index member => ?_
  -- A signer signs a pending attestation of the list, and is not slashed.
  obtain ⟨⟨attestation, pending, signers, signersOk, signed⟩, validator, found, unslashed⟩ :=
    mem_getUnslashedAttestingIndices listed member
  rw [getMatchingSourceAttestations_eq_ok before (.inl rfl), Except.ok.injEq] at matching
  subst matching
  split at pending
  -- At the genesis epoch the list is that of the current epoch, whose signers are active in it.
  · exact mem_getActiveValidatorIndices_of_isActiveAt
      (wellFormed.signer_active before (current := true) pending signersOk signed)
  -- Otherwise the signer is active in the previous epoch, and it does not exit at the boundary.
  · exact noExit.mem_getActiveValidatorIndices found unslashed
      (wellFormed.signer_active before (current := false) pending signersOk signed)

/-- After the caching of a slot, the signers hold at most the total active balance.

It assumes, in the state before the caching, the condition on the exits.

It assumes that the pending attestations of that state are well formed. -/
theorem NoExitAtBoundary.signersWithinActive_of_processSlot {cached : BeaconState preset fork}
    (noExit : NoExitAtBoundary state) (wellFormed : PendingWellFormed state)
    (cachedOk : processSlot state = .ok cached) : SignersWithinActive config cached := by
  -- The caching of the slot keeps the registry, the slot and the pending attestations.
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  exact noExit.signersWithinActive_of_pendingWellFormed wellFormed

end EthLib.Consensus
