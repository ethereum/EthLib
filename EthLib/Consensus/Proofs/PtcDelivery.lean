module

public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.HonestPtcSeat
import EthLib.Consensus.Proofs.HonestValidator

/-!
# Proofs: delivery of signed payload votes across honest peers

From Gloas, take a payload vote that an honest member signs under the state of its duty and sends.

The block of the duty and the voted block must share the shuffling dependent root of the epoch.

An up-to-date peer still in the voted slot then records the delivered vote at each seat.

Otherwise the two stores hold different blocks at one root.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- From Gloas, an up-to-date honest peer in the voted slot records an honest member's vote.

It records the vote at each seat of the member.

Otherwise a search over one root finds two different blocks that the two stores hold there. -/
theorem Execution.payloadAttestation_reaches_peer_seats
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
    {genesisTimeMs : UInt64} {honest : Set ValidatorIndex}
    (exec : Execution (honestForkChoice config .bls sources anchorState anchorBlock
      assignment genesisTimeMs) honest)
    {anchor : Store preset fork}
    -- The anchor state and block give the anchor store.
    (initial : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest validator starts from it.
    (start : ∀ w ∈ honest, exec.start w = anchor)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {gst delay sendStep readStep : ℕ}
    -- The network is partially synchronous with stabilization time `gst` and bound `delay`.
    (sync : exec.PartiallySynchronous gst delay)
    {message : PayloadAttestationMessage} {receiver : ValidatorIndex}
    -- The validator of the message is honest.
    (senderHonest : message.validatorIndex ∈ honest)
    -- The receiver is honest.
    (receiverHonest : receiver ∈ honest)
    {senderStore receiverStore : Store preset fork}
    -- The sender's store at `sendStep`.
    (atSend : (exec.world sendStep).state message.validatorIndex = senderStore)
    -- The receiver's store at `readStep`.
    (atRead : (exec.world readStep).state receiver = receiverStore)
    -- The read comes at least `delay` after the later of the send and `gst`.
    (deliveredBy : max (exec.world sendStep).time gst + delay ≤ (exec.world readStep).time)
    -- The receiver's clock shows the read time, and no move with its view changes its store.
    (upToDate : UpToDate config .bls sources (exec.world readStep).time
      ((exec.world readStep).view receiver) receiverStore)
    {dutyRoot dependent : Root} {dutyHeld dutyState votedState : BeaconState preset fork}
    {dutySlot : Slot} {key : Signatures.SecretKey} {signature : BLSSignature}
    {validator : Validator}
    -- For the vote's epoch, the sender's store gives the block `dutyRoot` the root `dependent`.
    (dutyDependent : senderStore.getShufflingDependentRoot dutyRoot
      (computeEpochAtSlot preset message.data.slot) = .ok dependent)
    -- The receiver's store gives the voted block the same root for that epoch.
    (votedDependent : receiverStore.getShufflingDependentRoot message.data.beaconBlockRoot
      (computeEpochAtSlot preset message.data.slot) = .ok dependent)
    -- The sender's store holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : senderStore.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take it to the duty state at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config .bls dutyHeld dutySlot = .ok dutyState)
    -- The receiver's store holds the voted block's state.
    (votedKnown : receiverStore.blockStates[message.data.beaconBlockRoot]? = some votedState)
    -- The vote is for the slot of the voted block's state.
    (sameSlot : message.data.slot = votedState.slot)
    -- The receiver's clock is in the voted slot.
    (currentSlot : receiverStore.getCurrentSlot config = .ok message.data.slot)
    -- The duty state assigns the validator to the payload committee of the voted slot.
    (assigned : getPtcAssignment config dutyState gloas
      (computeEpochAtSlot preset message.data.slot) message.validatorIndex =
        .ok (some message.data.slot))
    -- The validator signs the message under the duty state.
    (signed : getPayloadAttestationMessageSignature config dutyState message key = .ok signature)
    -- The validator sends the signed message at `sendStep`.
    (sent : exec.events sendStep =
      .send message.validatorIndex (.payloadAttestation gloas { message with signature }))
    -- The voted block's state holds the validator as `validator`.
    (registered : getValidator votedState message.validatorIndex = .ok validator)
    -- Its public key is that of the secret key `key`.
    (matchingKey : validator.pubkey = Signatures.skToPk key) :
    -- The voted state gives the committee `ptc` of the slot, with a seat for the validator.
    (∃ (ptc : PayloadTimelinessCommittee preset)
        (timeliness availability : Vector (Option Bool) preset.PTC_SIZE.toNat),
      getPtc config votedState gloas message.data.slot = .ok ptc ∧
      ptcPositions ptc message.validatorIndex ≠ [] ∧
      -- The receiver holds both vote vectors of the voted block.
      (receiverStore.payloadTimelinessVote gloas)[message.data.beaconBlockRoot]? =
        some timeliness ∧
      (receiverStore.payloadDataAvailabilityVote gloas)[message.data.beaconBlockRoot]? =
        some availability ∧
      -- Each seat of the validator holds both bits of the vote.
      ∀ seat ∈ ptcPositions ptc message.validatorIndex,
        timeliness[seat] = some message.data.payloadPresent ∧
        availability[seat] = some message.data.blobDataAvailable) ∨
      -- Or a search over one root names a collision between the two stores.
      ∃ root collision, Store.findBlockCollision senderStore receiverStore [root] =
        some collision := by
  subst atSend atRead
  obtain ⟨-, ⟨ptc, dutyRead, member⟩, -⟩ := getPtcAssignment_sound assigned
  -- The voted state is at its own slot, so the lookahead runs no empty slot on it.
  have votedRun : lookaheadState config .bls votedState votedState.slot = .ok votedState :=
    lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.le_refl _, rfl⟩)
  have votedEpoch : getCurrentEpoch votedState = computeEpochAtSlot preset message.data.slot := by
    rw [sameSlot]
    rfl
  -- The shared dependent root gives the voted state the committee of the duty state.
  obtain ptcOk | collision := exec.getPtc_of_dependentRoot initial start anchorSlot senderHonest
    receiverHonest dutyDependent votedDependent dutyFound votedKnown dutyRun votedRun dutyRead
    (by rw [votedEpoch]; omega) (by rw [votedEpoch]; omega)
  swap
  · exact .inr collision
  refine .inl ?_
  have started : ∀ w ∈ honest,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (exec.start w) :=
    fun w honestW => by
      rw [start w honestW]
      exact Store.ForwardReachableWith.anchor initial
  -- The receiver's handler takes the vote and records it at every seat of the validator.
  have senderReached := exec.forwardReachableWith started sendStep _ senderHonest
  have receiverReached := exec.forwardReachableWith started readStep _ receiverHonest
  obtain ⟨after, recorded, accepted⟩ :=
    senderReached.reachable.onPayloadAttestationMessage_of_dutyStore receiverReached.reachable
      dutyFound dutyRun votedKnown sameSlot ptcOk member signed registered matchingKey currentSlot
  -- The vote is in the receiver's view, so the up-to-date store is already its result.
  have delivered := exec.mem_view_of_send sync sent senderHonest receiverHonest deliveredBy
  have fixed := upToDate.2 after (.payloadAttestation delivered accepted)
  subst after
  exact Store.onPayloadAttestationMessage_votes (message := { message with signature })
    votedKnown sameSlot accepted

end EthLib.Consensus.Models.Network
