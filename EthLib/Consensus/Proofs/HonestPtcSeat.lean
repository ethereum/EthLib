module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.Gossip.Payload
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Gossip.Payload
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: an honest member of a payload timeliness committee keeps its seat on its chain

A validator finds the slot of its payload timeliness committee in the state of its duty.

The handler of its message checks the seat in the state of the block that the message names.

The two states agree on that committee when chain steps reach both from one state of Gloas.

The epoch of the slot is at most the last epoch of the lookahead of that state.

When all three states are at one fork, the member can sign under the state of its duty.

In a store at one fork, one shuffling dependent root lets the handler and gossip take the message.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- From Gloas: the handler takes the message of a committee member that signs under its block. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment {config : Config}
    -- The fork of the store is Gloas or later.
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    -- The state of the duty is at Gloas or later.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The state `base` is from Gloas, since the upgrade to Gloas draws a new window.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the state of the duty from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the state of the block from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of the block, where the handler reads the seat.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨inEpoch, ⟨assignedPtc, assignedOk, member⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok assignedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have forkLe := (ptcWindowPosition_sound positionOk).1
  -- The block is at the slot, so its window covers the slot as one of the current epoch.
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot := by
    rw [← forSlot, atSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := state) gloas (slot := slot)
    positive blockFits windowFits forkLe (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Both states reach the slot's committee from the common state.
  have same := getPtc_eq_of_chainSteps toDuty toBlock baseGloas (lastGloas := gloas)
    (by rw [inEpoch]; exact lookahead) (getPtcAssignment_fits assigned) blockFits windowFits
    assignedOk ptcOk
  subst same
  rw [← forSlot] at ptcOk
  exact ⟨_, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageSignature known atSlot
    ptcOk member signed found keyed current⟩

/-- From Gloas, in one fork, the handler takes a message signed under the state of its duty. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned {config : Config}
    -- Assume the fork is Gloas or later.
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    {base duty state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- Assume the validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex = .ok (some slot))
    -- Assume the message is for that slot.
    (forSlot : message.data.slot = slot)
    -- Assume the store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- Assume that block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- Assume chain steps reach the state of the duty, at the same fork, from a common state `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, duty⟩)
    -- Assume chain steps reach the state of the block, at the same fork, from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, state⟩)
    -- Assume the epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume the last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- Assume the number of slots of the window fits in 64 bits too.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Assume the validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- Assume the block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Assume the public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- Assume the message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  -- Both states keep the fork versions and the genesis validators root of the common state.
  have dutyContext := SigningContextKept.of_chainSteps toDuty
  have blockContext := SigningContextKept.of_chainSteps toBlock
  -- So both states read one domain, and the signature is the one under the state of the block.
  have underBlock : getPayloadAttestationMessageSignature config state message key =
      .ok signature := by
    unfold getPayloadAttestationMessageSignature at signed ⊢
    rw [signAtEpoch_eq_of_versionAt (state := duty)
      (by rw [blockContext.forkVersions, dutyContext.forkVersions])
      (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
    exact signed
  exact onPayloadAttestationMessage_of_getPtcAssignment (duty := ⟨fork, duty⟩)
    (dutyGloas := gloas) assigned forSlot known atSlot gloas toDuty toBlock lookahead blockFits
    windowFits underBlock found keyed current

/-- Every state of the store keeps the fork versions and genesis validators root of the anchor. -/
private theorem Store.Reachable.signingContextKept_blockState
    {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {held : BeaconState preset fork}
    (stored : store.blockStates[root]? = some held) : SigningContextKept anchorState held :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ held => SigningContextKept anchorState held) (fun _ _ => .refl _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ moved parent =>
      parent.trans (signingContextKept_stateTransition moved)) stored

/-- Empty slots keep the fork versions and the genesis validators root. -/
private theorem SigningContextKept.trans_lookaheadState
    {config : Config} {checks : SignatureChecks}
    {first held state : BeaconState preset fork} {slot : Slot}
    (kept : SigningContextKept first held)
    (run : lookaheadState config checks held slot = .ok state) :
    SigningContextKept first state := by
  rcases lookaheadState_eq_ok_iff.mp run with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · exact kept.trans (signingContextKept_processSlots slotsOk)
  · exact kept

/-- From Gloas, a store takes a seated member's message signed under a state of a second store.

That state follows a block of the second store, perhaps after empty slots.

The second store may be the first one, and both come from one anchor. -/
theorem Store.Reachable.onPayloadAttestationMessage_of_dutyStore
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {dutyStore store : Store preset fork}
    -- The handlers build the store of the duty from the anchor.
    (dutyReached : Store.Reachable config anchorState anchorBlock dutyStore)
    -- The handlers build the receiving store from the same anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {dutyRoot : Root} {dutyHeld duty state : BeaconState preset fork} {dutySlot : Slot}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature} {ptc : PayloadTimelinessCommittee preset} {validator : Validator}
    -- The store of the duty holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : dutyStore.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take `dutyHeld` to `duty` at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The receiving store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The block state gives the slot the committee `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator of the message has a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- There is a store `after` that records the votes at each position of the validator.
    ∃ after : Store preset fork,
      store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
        .ok after ∧
      -- The handler accepts the signed message and returns that store.
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        .ok after := by
  -- The store holds both kinds of votes for the block, so recording them succeeds.
  obtain ⟨after, recorded⟩ :=
    reachable.recordPtcVotes_ok known gloas (ptcPositions ptc message.validatorIndex)
  refine ⟨after, recorded, .trans ?_ recorded⟩
  refine onPayloadAttestationMessage_getPayloadAttestationMessageSignature known
    atSlot seated member ?_ found keyed current
  -- Both states keep the fork versions and the genesis validators root of the anchor.
  have blockContext := reachable.signingContextKept_blockState known
  have dutyContext := (dutyReached.signingContextKept_blockState dutyFound).trans_lookaheadState
    dutyRun
  -- So the signature is the one under the state of the block.
  unfold getPayloadAttestationMessageSignature at signed ⊢
  rw [signAtEpoch_eq_of_versionAt (state := duty)
    (by rw [blockContext.forkVersions, dutyContext.forkVersions])
    (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
  exact signed

/-- From Gloas, within one fork, the handler accepts a member's message for another branch.

The member found its slot after one block, and the message names one perhaps on another branch.

One shuffling dependent root fixes the committee after both blocks.

The call succeeds and records the votes of the message. -/
theorem Store.ForwardReachableWith.onPayloadAttestationMessage_of_getPtcAssignment_of_dependentRoot
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- For the epoch, the chain of the block `dutyRoot` has the dependent root `dependent`.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The chain of the block that the message names has the same dependent root.
    (blockDependent :
      store.getShufflingDependentRoot message.data.beaconBlockRoot epoch = .ok dependent)
    -- The store holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take `dutyHeld` to `duty` at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex =
      .ok (some message.data.slot))
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- There are a payload timeliness committee `ptc` and a store `after`.
    ∃ (ptc : PayloadTimelinessCommittee preset) (after : Store preset fork),
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The store `after` records the votes of the message at each position of the validator.
      store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
        .ok after ∧
      -- The handler accepts the signed message and returns that store.
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        .ok after := by
  obtain ⟨rfl, ⟨ptc, dutyRead, member⟩, -⟩ := getPtcAssignment_sound assigned
  -- The block is at the slot of the message, so no empty slot runs after it.
  have blockRun : lookaheadState config checks state state.slot = .ok state :=
    lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.le_refl _, rfl⟩)
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset message.data.slot := by
    rw [atSlot]
    rfl
  -- The dependent root gives both states one committee for the slot.
  have ptcOk := reached.getPtc_of_dependentRoot anchorSlot dutyDependent blockDependent dutyFound
    known dutyRun blockRun dutyRead (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- The sender's store is the receiving store, so the signature moves to the block state.
  obtain ⟨after, recorded, handled⟩ :=
    reached.reachable.onPayloadAttestationMessage_of_dutyStore reached.reachable dutyFound dutyRun
      known atSlot ptcOk member signed found keyed current
  exact ⟨ptc, after, ptcOk, recorded, handled⟩

/-- From Gloas, gossip checks an honest payload vote under the block that it names.

The chain of that block has the shuffling dependent root of the duty.

It accepts the vote exactly when it is new and on time. -/
theorem Store.ForwardReachableWith.validatePayloadAttestationMessage_eq_accept_of_getPtcAssignment
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork} {seen : Seen}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {validator : Validator} {block : BeaconBlock preset fork}
    {currentTimeMs : UInt64} {current : Bool}
    -- For the epoch, the chain of the block `dutyRoot` has the dependent root `dependent`.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The chain of the block that the message names has the same dependent root.
    (blockDependent :
      store.getShufflingDependentRoot message.data.beaconBlockRoot epoch = .ok dependent)
    -- The store holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take `dutyHeld` to `duty` at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex =
      .ok (some message.data.slot))
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key =
      .ok message.signature)
    -- The store holds the state `state` of the block that the message names.
    (held : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message, which only the anchor block can fail.
    (stateSlot : message.data.slot = state.slot)
    -- The block state holds the validator at the index of the message.
    (found : getValidator state message.validatorIndex = .ok validator)
    -- Its public key is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The store holds the block that the message names.
    (voted : store.blocks[message.data.beaconBlockRoot]? = some block)
    -- That block is at the slot of the message.
    (atSlot : block.slot = message.data.slot)
    -- The clock gives `current`: whether it is in the slot, up to the disparity.
    (clock : store.isCurrentSlot config message.data.slot currentTimeMs = .ok current) :
    -- The topic accepts the message exactly when the checks below pass.
    validatePayloadAttestationMessage config .bls seen store gloas message currentTimeMs =
        .ok .accept ↔
      -- No valid message of the validator at the slot was seen yet.
      (message.data.slot, message.validatorIndex) ∉ seen.payloadAttestationValidators ∧
        -- The clock is in the slot, up to the maximum disparity at both ends.
        current = true := by
  obtain ⟨rfl, ⟨ptc, dutyRead, member⟩, -⟩ := getPtcAssignment_sound assigned
  -- The block state is already at its own slot, so the lookahead runs no empty slot on it.
  have blockRun : lookaheadState config checks state state.slot = .ok state :=
    lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.le_refl _, rfl⟩)
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset message.data.slot := by
    rw [stateSlot]
    rfl
  -- The dependent root gives both states one committee for the slot.
  have seated := reached.getPtc_of_dependentRoot anchorSlot dutyDependent blockDependent dutyFound
    held dutyRun blockRun dutyRead (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Its committee was read, so the slot is at or after the Gloas fork epoch.
  obtain ⟨_, positionOk, -, -⟩ := getPtc_ok dutyRead
  have fromGloas := (ptcWindowPosition_sound positionOk).1
  -- Both states keep the fork versions and the genesis validators root of the anchor.
  have dutyContext :=
    (reached.reachable.signingContextKept_blockState dutyFound).trans_lookaheadState dutyRun
  have blockContext := reached.reachable.signingContextKept_blockState held
  -- So the signature checks against the key that the block state holds.
  have valid : isValidSignatureAtSlot config .bls state DOMAIN_PTC_ATTESTER message.data.slot
      message.data validator.pubkey message.signature = .ok true := by
    rw [keyed]
    exact isValidSignatureAtSlot_getPayloadAttestationMessageSignature
      ((signAtEpoch_eq_of_versionAt
        (by rw [blockContext.forkVersions, dutyContext.forkVersions])
        (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)).trans
          signed)
  rw [validatePayloadAttestationMessage_eq_accept clock voted held
    (getValidator_eq_ok_iff.mp found) seated valid]
  simp only [fromGloas, atSlot, member, true_and, and_true]

end EthLib.Consensus
