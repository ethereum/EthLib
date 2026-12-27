module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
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

In a store at one fork, two blocks with one shuffling dependent root run on from such a state.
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
  -- The store holds both kinds of votes for the block, so recording them succeeds.
  obtain ⟨block, held⟩ := reached.reachable.known_of_blockState known
  have contained : store.blocks.contains message.data.beaconBlockRoot := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, held]
  obtain ⟨timeliness, timelinessFound⟩ :=
    Option.isSome_iff_exists.mp (reached.reachable.payloadTimelinessVote_isSome contained gloas)
  obtain ⟨availability, availabilityFound⟩ := Option.isSome_iff_exists.mp
    (reached.reachable.payloadDataAvailabilityVote_isSome contained gloas)
  obtain ⟨after, recorded⟩ : ∃ after, store.recordPtcVotes gloas message.data
      (ptcPositions ptc message.validatorIndex) = .ok after := by
    simp [Store.recordPtcVotes, ptcVotes, timelinessFound, availabilityFound, bind, Except.bind,
      pure, Except.pure]
  refine ⟨ptc, after, ptcOk, recorded, .trans ?_ recorded⟩
  refine onPayloadAttestationMessage_getPayloadAttestationMessageSignature known
    atSlot ptcOk member ?_ found keyed current
  -- Every state of the store keeps the fork versions and the genesis validators root of the anchor.
  have context : ∀ {root : Root} {held : BeaconState preset fork},
      store.blockStates[root]? = some held → SigningContextKept anchorState held := fun stored =>
    reached.reachable.blockState_induction reached.reachable.blockStatesFromParents
      (fun _ held => SigningContextKept anchorState held) (fun _ _ => .refl _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ moved parent =>
        parent.trans (signingContextKept_stateTransition moved)) stored
  have blockContext := context known
  have dutyContext : SigningContextKept anchorState duty := by
    rcases lookaheadState_eq_ok_iff.mp dutyRun with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
    · exact (context dutyFound).trans (signingContextKept_processSlots slotsOk)
    · exact context dutyFound
  -- So the signature is the one under the state of the block.
  unfold getPayloadAttestationMessageSignature at signed ⊢
  rw [signAtEpoch_eq_of_versionAt (state := duty)
    (by rw [blockContext.forkVersions, dutyContext.forkVersions])
    (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
  exact signed

end EthLib.Consensus
