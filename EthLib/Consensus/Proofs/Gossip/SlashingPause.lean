module

public import EthLib.Consensus.Gossip.SlashingPause
import EthLib.Consensus.Proofs.Gossip.Block
import EthLib.Consensus.Proofs.Gossip.Message
import EthLib.Consensus.Proofs.Gossip.Operations

/-!
# Gossip outcomes during the pause on attester slashings

The pause takes precedence over duplicate blocks and malformed slashing evidence.
-/

@[expose] public section

namespace EthLib.Consensus.SlashingPause

open Base Cryptography.Kzg

variable {preset : Preset} {fork : Fork} {policy : SlashingPause} {config : Config}
  {checks : SignatureChecks} {setup : TrustedSetup} {blockHashOf : BlockHashOf preset fork}
  {seen : Seen} {store : Store preset} {statuses : PayloadStatuses} {time : UInt64}
  {signed : SignedBeaconBlock preset fork} {slashing : AttesterSlashing preset fork}

/-- A barred block is rejected without changing any seen key. -/
theorem validateGossipMessage_reject_of_block
    (barred : policy.allowsBlock config signed.message = false) :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.beaconBlock signed) = .ok (.reject "block contains attester slashings", seen) := by
  simp [validateGossipMessage, barred]

/-- The rejection overrides the ordinary duplicate check from Gloas. -/
theorem validateGossipMessage_reject_of_seen
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The pause bars this block.
    (barred : policy.allowsBlock config signed.message = false)
    -- A valid block has already used this slot and proposer.
    (known : (signed.message.slot, signed.message.proposerIndex) ∈ seen.proposerSlots) :
    -- Ordinary validation ignores the duplicate.
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.beaconBlock signed) =
        .ok (.ignore "block is not the first valid block for this slot and proposer", seen) ∧
    -- With the pause the same message is rejected.
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.beaconBlock signed) = .ok (.reject "block contains attester slashings", seen) := by
  refine ⟨validateGossipMessage_of_not_accept ?_ rfl, validateGossipMessage_reject_of_block barred⟩
  simp only [GossipMessage.validate, validateBeaconBlock, dite_eq_left gloas]
  exact validateGloasBeaconBlock_of_seen known

/-- Every block the pause permits gets the ordinary checks and seen keys. -/
theorem validateGossipMessage_eq_of_block
    (allowed : policy.allowsBlock config signed.message = true) :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.beaconBlock signed) =
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.beaconBlock signed) := by
  simp [validateGossipMessage, allowed]

/-- The store epoch alone suffices to ignore a slashing without recording its indices. -/
theorem validateGossipMessage_ignore_of_standalone
    (paused : policy.allowsStandalone config store = .ok false) :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) = .ok (.ignore "attester slashings are disabled", seen) := by
  simp [validateGossipMessage, paused, bind, Except.bind, pure, Except.pure]

/-- Changing the gossip clock alone never changes the outcome for a standalone slashing. -/
theorem validateGossipMessage_attesterSlashing_time {other : UInt64} :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) =
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses other
      (.attesterSlashing slashing) := rfl

/-- The pause ignores even a pair of attestations that ordinary validation rejects. -/
theorem validateGossipMessage_ignore_of_not_slashable
    -- The pause applies to a slashing outside a block.
    (paused : policy.allowsStandalone config store = .ok false)
    -- The two attestations share an index that has yet to appear in a valid slashing.
    (fresh : ∃ i ∈ slashableIndices slashing, i ∉ seen.attesterSlashingIndices)
    -- The pair proves neither a double vote nor a surround vote.
    (invalid : isSlashableAttestationData slashing.attestation1.data
      slashing.attestation2.data = false) :
    -- Ordinary validation rejects the evidence.
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) = .ok (.reject "attestation data is not slashable", seen) ∧
    -- During the pause it is ignored.
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) = .ok (.ignore "attester slashings are disabled", seen) := by
  refine ⟨validateGossipMessage_of_not_accept ?_ rfl,
    validateGossipMessage_ignore_of_standalone paused⟩
  have newIndex : (slashableIndices slashing).any
      (!seen.attesterSlashingIndices.contains ·) = true := by
    simpa [seenKeys_contains_eq_false] using fresh
  simp [GossipMessage.validate, validateAttesterSlashing, newIndex, invalid, pure, Except.pure]

/-- Outside the pause a standalone slashing gets the ordinary checks and seen keys. -/
theorem validateGossipMessage_eq_of_standalone
    (allowed : policy.allowsStandalone config store = .ok true) :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) =
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.attesterSlashing slashing) := by
  simp [validateGossipMessage, allowed, bind, Except.bind]

/-- The pause preserves both validation and recording on the proposer slashing topic. -/
theorem validateGossipMessage_proposerSlashing {proposer : ProposerSlashing fork} :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.proposerSlashing proposer) =
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      (.proposerSlashing proposer) := rfl

/-- Every other topic retains its ordinary outcome and seen keys. -/
theorem validateGossipMessage_eq_of_other {message : GossipMessage preset fork}
    (block : ∀ signed, message ≠ .beaconBlock signed)
    (attester : ∀ slashing, message ≠ .attesterSlashing slashing) :
    policy.validateGossipMessage config checks setup blockHashOf seen store statuses time message =
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      message := by
  cases message with
  | beaconBlock signed => exact (block signed rfl).elim
  | attesterSlashing slashing => exact (attester slashing rfl).elim
  | _ => rfl

/-- Disabling the pause restores ordinary validation of every message, even on a retry. -/
theorem validateGossipMessage_disabled {message : GossipMessage preset fork} :
    validateGossipMessage .disabled config checks setup blockHashOf seen store statuses time
      message =
    Consensus.validateGossipMessage config checks setup blockHashOf seen store statuses time
      message := by
  cases message <;> rfl

end EthLib.Consensus.SlashingPause
