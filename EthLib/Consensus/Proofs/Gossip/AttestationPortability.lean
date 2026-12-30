module

public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Proofs: cross-node portability of accepted single attestations

A single attestation that one honest node accepts on a subnet is never rejected by another.

Both nodes read the voted block's state at the target epoch, so differing heads cannot split them.

Forwarding an accepted vote incurs no rejection penalty unless honest nodes hold colliding blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Passing an ignore guard on a reject outcome leaves the continuation rejecting. -/
private theorem andThenM_ignoreUnless_reject {ε : Type} {condition : Bool} {text reason : String}
    {next : Unit → Except ε ValidationResult}
    (h : (ignoreUnless condition text).andThenM next = .ok (.reject reason)) :
    next () = .ok (.reject reason) := by
  cases condition
  · cases h
  · exact h

/-- Passing a true reject guard on a reject outcome leaves the continuation rejecting. -/
private theorem andThenM_rejectUnless_reject {ε : Type} {condition : Bool} {text reason : String}
    {next : Unit → Except ε ValidationResult}
    (h : (rejectUnless condition text).andThenM next = .ok (.reject reason))
    (holds : condition = true) : next () = .ok (.reject reason) := by
  subst holds
  exact h

/-- Stores with the same state for a block compute the same state at any target epoch. -/
private theorem blockStateAtEpoch_congr {first second : Store preset fork} {root : Root}
    (same : first.blockStates[root]? = second.blockStates[root]?) (epoch : Epoch) :
    first.blockStateAtEpoch config checks root epoch =
      second.blockStateAtEpoch config checks root epoch := by
  unfold Store.blockStateAtEpoch Store.blockState
  rw [same]

/-- A single attestation accepted by one store is not rejected by another agreeing on its block. -/
theorem validateSingleAttestation_ne_reject_of_accept (electra : .pectra ≤ fork)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {first second : Store preset fork}
    -- The receiving store is reachable from the anchor.
    (secondReached : Store.Reachable config anchorState anchorBlock second)
    -- Both stores agree on every block they both hold.
    (sameBlocks : ∀ (r : Root) b c, first.blocks[r]? = some b →
      second.blocks[r]? = some c → b = c)
    {vote : SingleAttestation}
    -- Both stores agree on the state of the voted block when both hold it.
    (sameStates : ∀ left right : BeaconState preset fork,
      first.blockStates[vote.data.beaconBlockRoot]? = some left →
      second.blockStates[vote.data.beaconBlockRoot]? = some right → left = right)
    -- The anchor block is not after the start slot of the vote's target epoch.
    (aboveAnchor : ∀ start, computeStartSlotAtEpoch preset vote.data.target.epoch = .ok start →
      anchorBlock.slot ≤ start)
    {firstSeen secondSeen : Seen} {firstStatuses secondStatuses : PayloadStatuses}
    -- From Gloas, the receiver's execution layer has not invalidated the voted block's payload.
    (payload : .glamsterdam ≤ fork →
      secondStatuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED)
    {firstTime secondTime subnetId : UInt64}
    -- The first store accepts the attestation on `subnetId`.
    (accepted : validateSingleAttestation config checks firstSeen first firstStatuses electra vote
      firstTime subnetId = .ok .accept)
    -- Any rejection reason.
    (reason : String) :
    -- The second store does not reject the attestation with `reason`.
    validateSingleAttestation config checks secondSeen second secondStatuses electra vote
      secondTime subnetId ≠ .ok (.reject reason) := by
  intro h
  unfold validateSingleAttestation at accepted h
  -- Extract the checks passed at the first store.
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨indexOk, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨_, -, a⟩ := bind_ok_iff.mp a
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨epochSame, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨state, stateOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨inRange, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨subnet, subnetOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨subnetSame, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨committee, committeeOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨member, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨attester, attesterOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨valid, validOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨signed, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  rw [rejectUnless_eq_accept] at epochSame inRange subnetSame member signed
  unfold voteOutcome at a
  obtain ⟨ancestry, ancestryOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨rfl, payloadOk⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  unfold voteAncestryOutcome at ancestryOk
  obtain ⟨target, targetOk, a⟩ := bind_ok_iff.mp ancestryOk
  obtain ⟨targetSame, -⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  rw [rejectUnless_eq_accept] at targetSame
  -- Replay the checks at the second store.
  replace h := andThenM_ignoreUnless_reject h
  rw [indexOk, ValidationResult.accept_andThenM] at h
  unfold votedBlockOutcome at h
  by_cases known : second.blocks.contains vote.data.beaconBlockRoot = true
  swap
  · simp [known, ignoreUnless, ValidationResult.andThen, ValidationResult.andThenM, pure,
      Except.pure] at h
  obtain ⟨block, blockFound⟩ : ∃ block,
      second.blocks[vote.data.beaconBlockRoot]? = some block := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
    exact Option.isSome_iff_exists.mp known
  obtain ⟨right, rightHeld, -⟩ := secondReached.blockStatesFromParents blockFound
  have kept : second.blockStates.contains vote.data.beaconBlockRoot = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, rightHeld]
    rfl
  simp only [known, kept, ignoreUnless, rejectUnless, ite_true, ValidationResult.andThen] at h
  rw [ValidationResult.accept_andThenM] at h
  obtain ⟨clock, clockOk, h⟩ := bind_ok_iff.mp h
  cases clock with
  | ignore text => cases h
  | reject text => exact voteTimeOutcome_ne_reject clockOk
  | accept =>
  rw [ValidationResult.accept_andThenM] at h
  replace h := andThenM_rejectUnless_reject h epochSame
  -- Both stores hold the same state for the voted block, hence the same state at the target epoch.
  obtain ⟨left, leftHeld⟩ : ∃ left : BeaconState preset fork,
      first.blockStates[vote.data.beaconBlockRoot]? = some left := by
    have read := stateOk
    unfold Store.blockStateAtEpoch Store.blockState at read
    obtain ⟨left, leftOk, -⟩ := bind_ok_iff.mp read
    cases hget : first.blockStates[vote.data.beaconBlockRoot]? with
    | none => simp [hget] at leftOk
    | some st => exact ⟨st, rfl⟩
  obtain rfl := sameStates left right leftHeld rightHeld
  have secondState : second.blockStateAtEpoch config checks vote.data.beaconBlockRoot
      vote.data.target.epoch = .ok state :=
    (blockStateAtEpoch_congr (leftHeld.trans rightHeld.symm) _).symm.trans stateOk
  obtain ⟨_, otherState, h⟩ := bind_ok_iff.mp h
  obtain rfl := Except.ok.inj (secondState.symm.trans otherState)
  replace h := andThenM_rejectUnless_reject h inRange
  obtain ⟨_, otherSubnet, h⟩ := bind_ok_iff.mp h
  obtain rfl := Except.ok.inj (subnetOk.symm.trans otherSubnet)
  replace h := andThenM_rejectUnless_reject h subnetSame
  obtain ⟨_, otherCommittee, h⟩ := bind_ok_iff.mp h
  obtain rfl := Except.ok.inj (committeeOk.symm.trans otherCommittee)
  replace h := andThenM_rejectUnless_reject h member
  obtain ⟨_, otherAttester, h⟩ := bind_ok_iff.mp h
  obtain rfl := Except.ok.inj (attesterOk.symm.trans otherAttester)
  obtain ⟨_, otherValid, h⟩ := bind_ok_iff.mp h
  obtain rfl := Except.ok.inj (validOk.symm.trans otherValid)
  replace h := andThenM_rejectUnless_reject h signed
  -- The target block matches on both stores.
  unfold voteOutcome at h
  obtain ⟨outcome, outcomeOk, h⟩ := bind_ok_iff.mp h
  unfold voteAncestryOutcome at outcomeOk
  obtain ⟨_, otherTarget, rest⟩ := bind_ok_iff.mp outcomeOk
  have targetAgain : second.getCheckpointBlock vote.data.beaconBlockRoot
      vote.data.target.epoch = .ok target := by
    have read := targetOk
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨start, startOk, -⟩ := read
    exact Store.getCheckpointBlock_of_same_blocks secondReached sameBlocks startOk
      (aboveAnchor start startOk) ⟨_, blockFound⟩ targetOk
  obtain rfl := Except.ok.inj (targetAgain.symm.trans otherTarget)
  cases outcome with
  | ignore text => cases h
  | reject text =>
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp (andThenM_rejectUnless_reject rest targetSame)
    simp only [ignoreUnless, pure, Except.pure, Except.ok.injEq] at rest
    split at rest <;> cases rest
  | accept =>
  rw [ValidationResult.accept_andThenM] at h
  unfold attestationPayloadOutcome at h payloadOk
  by_cases gloas : Base.Fork.glamsterdam ≤ fork
  swap
  · simp only [gloas, pure, Except.pure] at h
    cases h
  simp only [gloas] at h payloadOk
  obtain ⟨firstBlock, firstBlockOk, payloadOk⟩ := bind_ok_iff.mp payloadOk
  obtain ⟨sameSlot, -⟩ := ValidationResult.andThenM_eq_ok_accept.mp payloadOk
  rw [rejectUnless_eq_accept] at sameSlot
  obtain ⟨_, secondBlockOk, h⟩ := bind_ok_iff.mp h
  obtain rfl := sameBlocks _ _ _ (Store.block_ok_iff.mp firstBlockOk)
    (Store.block_ok_iff.mp secondBlockOk)
  replace h := andThenM_rejectUnless_reject h sameSlot
  split at h
  · cases h
  replace h := andThenM_ignoreUnless_reject h
  have fine : (secondStatuses.get vote.data.beaconBlockRoot != PAYLOAD_STATUS_INVALIDATED) =
      true := by simpa using payload gloas
  simp only [fine, rejectUnless, ite_true, ignoreUnless, pure, Except.pure, Except.ok.injEq] at h
  split at h <;> cases h

namespace Models.Network

/-- An accepted single attestation is never rejected by another honest node unless roots collide. -/
theorem Execution.validateSingleAttestation_ne_reject_or_collision
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {sources : BlockSources preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Any execution of the honest fork-choice network model.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock
      assignment genesisTimeMs) J)
    -- The anchor store is built from `anchorState` and `anchorBlock`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor store.
    (start : ∀ v ∈ J, e.start v = anchor)
    -- Two honest nodes.
    {sender receiver : ValidatorIndex} (senderHonest : sender ∈ J) (receiverHonest : receiver ∈ J)
    -- Both events occur at or before `last`.
    {n k last : ℕ} (sendTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
    {vote : SingleAttestation}
    -- The anchor block is not after the start slot of the vote's target epoch.
    (aboveAnchor : ∀ first, computeStartSlotAtEpoch preset vote.data.target.epoch =
      .ok first → anchorBlock.slot ≤ first)
    {senderSeen receiverSeen : Seen} {senderStatuses receiverStatuses : PayloadStatuses}
    -- From Gloas, the receiver's execution layer has not invalidated the voted block's payload.
    (payload : .glamsterdam ≤ fork →
      receiverStatuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED)
    {senderClock receiverClock subnetId : UInt64}
    -- The sender accepts the single attestation on `subnetId`.
    (accepted : validateSingleAttestation config checks senderSeen
      ((e.world n).state sender) senderStatuses electra vote senderClock subnetId =
        .ok .accept) :
    -- The receiver never rejects it on `subnetId`, or two honest nodes hold colliding blocks.
    (∀ reason : String, validateSingleAttestation config checks receiverSeen
      ((e.world k).state receiver) receiverStatuses electra vote receiverClock subnetId ≠
        .ok (.reject reason)) ∨
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  have sameBlocks := agree sender senderHonest receiver receiverHonest n k sendTime receiveTime
  have reached := e.forwardReachable
    (fun v honest => (start v honest) ▸ Store.ForwardReachable.anchor anchored)
  exact .inl (validateSingleAttestation_ne_reject_of_accept electra
    (reached k receiver receiverHonest).reachable sameBlocks
    (fun _ _ left right => e.blockStates_eq anchored (start sender senderHonest)
      (start receiver receiverHonest) sameBlocks left right)
    aboveAnchor payload accepted)

end Models.Network

end EthLib.Consensus
