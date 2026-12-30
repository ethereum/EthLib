module

public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.Gossip.Attestation

/-!
# Proofs: forwarding single attestations and signed aggregates from Electra

Both topics read the committee in the voted block's state at the target epoch, not in the head
state.

So, for nodes from one anchor, another node rejects an accepted single attestation or aggregate
only for a payload that its status input marks invalid.

The single-attestation results assume that this does not happen.

Both results assume that the target epoch starts at or after the anchor block.

They also hold unless the two stores hold different blocks at one root.

The other node can still ignore the vote or fail with an error.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

section Shared

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {first second : Store preset fork} {reason : String}

/-- A rejection past the block check uses the same state at the target epoch. -/
private theorem blockStateAtEpoch_of_reject_after_votedBlock
    {root : Root} {epoch : Epoch} {state : BeaconState preset fork}
    {next : Unit → Except ForkChoiceError ValidationResult}
    -- The receiver is reachable, so it holds a state for each block.
    (secondReached : Store.Reachable config anchorState anchorBlock second)
    -- The stores agree on the state at this root when both hold it.
    (sameStates : ∀ left right, first.blockStates[root]? = some left →
      second.blockStates[root]? = some right → left = right)
    -- The sender obtained the state at the target epoch.
    (stateOk : first.blockStateAtEpoch config checks root epoch = .ok state)
    -- The receiver rejects in the chain that starts with the block check.
    (h : (votedBlockOutcome second root).andThenM next = .ok (.reject reason)) :
    -- It must hold the block.
    ∃ block, second.blocks[root]? = some block ∧
      -- It obtains the same state.
      second.blockStateAtEpoch config checks root epoch = .ok state ∧
      -- The rejection comes from a later check.
      next () = .ok (.reject reason) := by
  -- A missing block would have stopped the chain with IGNORE.
  unfold votedBlockOutcome at h
  by_cases known : second.blocks.contains root = true
  swap
  · simp [known, ignoreUnless, ValidationResult.andThen, ValidationResult.andThenM, pure,
      Except.pure] at h
  obtain ⟨block, blockFound⟩ : ∃ block, second.blocks[root]? = some block := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
    exact Option.isSome_iff_exists.mp known
  obtain ⟨right, rightHeld, -⟩ := secondReached.blockStatesFromParents blockFound
  have kept : second.blockStates.contains root = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, rightHeld]
    rfl
  simp only [known, kept, ignoreUnless, rejectUnless, ite_true, ValidationResult.andThen] at h
  rw [ValidationResult.accept_andThenM] at h
  -- Both stores hold the same state for the voted block, hence the same state at the target epoch.
  obtain ⟨left, start, leftHeld, startOk, run⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp stateOk
  obtain rfl := sameStates left right leftHeld rightHeld
  exact ⟨block, blockFound,
    Store.blockStateAtEpoch_eq_ok_iff.mpr ⟨left, start, rightHeld, startOk, run⟩, h⟩

/-- A vote that passes the last checks elsewhere can fail them only on an invalid payload. -/
private theorem invalidated_of_voteOutcome_reject
    {data : AttestationData} {block : BeaconBlock preset fork}
    {firstStatuses secondStatuses : PayloadStatuses}
    -- The receiver is reachable from the anchor.
    (secondReached : Store.Reachable config anchorState anchorBlock second)
    -- Both stores agree on shared blocks.
    (sameBlocks : ∀ (r : Root) b c, first.blocks[r]? = some b →
      second.blocks[r]? = some c → b = c)
    -- The receiver holds the voted block.
    (blockFound : second.blocks[data.beaconBlockRoot]? = some block)
    -- The target epoch starts at or after the anchor block.
    (aboveAnchor : ∀ start, computeStartSlotAtEpoch preset data.target.epoch = .ok start →
      anchorBlock.slot ≤ start)
    -- The sender accepts the target, finalized ancestor and payload.
    (a : voteOutcome first firstStatuses data = .ok .accept)
    -- The receiver rejects in these checks.
    (h : voteOutcome second secondStatuses data = .ok (.reject reason)) :
    -- The fork is Gloas or later.
    ∃ gloas : .glamsterdam ≤ fork,
      -- The vote says that the payload is present.
      data.index = 1 ∧
      -- The receiver has verified it.
      second.isPayloadVerified gloas data.beaconBlockRoot = true ∧
      -- Its status input marks the payload invalid.
      secondStatuses.get data.beaconBlockRoot = PAYLOAD_STATUS_INVALIDATED ∧
      -- The rejection names the invalid payload.
      reason = "attested payload is invalid" := by
  -- The sender's checks give the target root and an accepted payload check.
  obtain ⟨targetOk, payloadOk⟩ := target_payload_of_voteOutcome a
  have targetSame : (data.target.root == data.target.root) = true := beq_self_eq_true _
  -- The target block matches on both stores.
  unfold voteOutcome at h
  obtain ⟨outcome, outcomeOk, h⟩ := bind_ok_iff.mp h
  unfold voteAncestryOutcome at outcomeOk
  obtain ⟨_, otherTarget, rest⟩ := bind_ok_iff.mp outcomeOk
  have targetAgain : second.getCheckpointBlock data.beaconBlockRoot
      data.target.epoch = .ok data.target.root := by
    have read := targetOk
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨start, startOk, -⟩ := read
    exact Store.getCheckpointBlock_of_same_blocks secondReached sameBlocks startOk
      (aboveAnchor start startOk) ⟨_, blockFound⟩ targetOk
  obtain rfl := Except.ok.inj (targetAgain.symm.trans otherTarget)
  -- Disagreement on finality can only cause the receiver to ignore the vote.
  cases outcome with
  | ignore text => cases h
  | reject text =>
    rw [rejectUnless_andThenM, ite_eq_left targetSame] at rest
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
    simp only [ignoreUnless, pure, Except.pure, Except.ok.injEq] at rest
    split at rest <;> cases rest
  | accept =>
  rw [ValidationResult.accept_andThenM] at h
  by_cases gloas : Base.Fork.glamsterdam ≤ fork
  swap
  · rw [attestationPayloadOutcome_of_lt_gloas gloas] at h
    cases h
  -- The sender checked the same block slot, so the same-slot rule cannot reject.
  have read := payloadOk
  simp only [attestationPayloadOutcome, gloas, dite_true] at read
  obtain ⟨_, firstBlockOk, -⟩ := bind_ok_iff.mp read
  obtain rfl := sameBlocks _ _ _ (Store.block_ok_iff.mp firstBlockOk) blockFound
  have slotOk := ((attestationPayloadOutcome_eq_accept gloas firstBlockOk).mp payloadOk).1
  rcases (attestationPayloadOutcome_eq_reject gloas (Store.block_ok_iff.mpr blockFound)).mp h with
    ⟨same, nonzero, _⟩ | ⟨_, invalid⟩
  · exact absurd (slotOk same) nonzero
  · exact ⟨gloas, invalid⟩

end Shared

/-- An accepted single attestation is not rejected by a reachable store agreeing on shared blocks.

The second store may still ignore it, or fail with an error. -/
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
    -- From Gloas, for a vote of index 1, the second store has not invalidated the voted payload.
    (payload : .glamsterdam ≤ fork → vote.data.index = 1 →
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
  -- Replay the checks at the second store.
  rw [ignoreUnless_andThenM] at h
  split at h
  swap
  · simp [pure, Except.pure] at h
  rw [indexOk, ValidationResult.accept_andThenM] at h
  obtain ⟨_, blockFound, secondState, h⟩ :=
    blockStateAtEpoch_of_reject_after_votedBlock secondReached sameStates stateOk h
  obtain ⟨clock, clockOk, h⟩ := bind_ok_iff.mp h
  cases clock with
  | ignore text => cases h
  | reject text => exact voteTimeOutcome_ne_reject clockOk
  | accept =>
  -- The same state gives the same subnet, committee and signature check.
  simp only [ValidationResult.accept_andThenM, epochSame, secondState, bind, Except.bind,
    inRange, subnetOk, subnetSame, committeeOk, member, attesterOk, validOk, signed] at h
  obtain ⟨gloas, one, _, invalid, _⟩ :=
    invalidated_of_voteOutcome_reject secondReached sameBlocks blockFound aboveAnchor a h
  exact payload gloas one invalid

/-- A reachable store agreeing on shared blocks rejects an accepted aggregate only for a payload
that it marks invalid. -/
theorem invalidated_of_validateAggregateAndProof_accept_reject (electra : .pectra ≤ fork)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {first second : Store preset fork}
    -- The receiving store is reachable from the anchor.
    (secondReached : Store.Reachable config anchorState anchorBlock second)
    -- Both stores agree on every block they both hold.
    (sameBlocks : ∀ (root : Root) left right, first.blocks[root]? = some left →
      second.blocks[root]? = some right → left = right)
    {signed : SignedAggregateAndProof preset fork}
    -- Both stores agree on the state of the voted block when both hold it.
    (sameStates : ∀ left right : BeaconState preset fork,
      first.blockStates[signed.message.aggregate.data.beaconBlockRoot]? = some left →
      second.blockStates[signed.message.aggregate.data.beaconBlockRoot]? = some right →
        left = right)
    -- The anchor block is not after the start slot of the vote's target epoch.
    (aboveAnchor : ∀ start, computeStartSlotAtEpoch preset
      signed.message.aggregate.data.target.epoch = .ok start → anchorBlock.slot ≤ start)
    {firstSeen secondSeen : Seen} {firstStatuses secondStatuses : PayloadStatuses}
    {firstTime secondTime : UInt64} {reason : String}
    -- The first store accepts the signed aggregate.
    (accepted : validateAggregateAndProof config checks firstSeen first firstStatuses signed
      firstTime = .ok .accept)
    -- The second store rejects it with `reason`.
    (rejected : validateAggregateAndProof config checks secondSeen second secondStatuses signed
      secondTime = .ok (.reject reason)) :
    -- The fork is Gloas or later.
    ∃ gloas : .glamsterdam ≤ fork,
      -- The vote says that the payload is present.
      signed.message.aggregate.data.index = 1 ∧
      -- The second store has verified the payload.
      second.isPayloadVerified gloas signed.message.aggregate.data.beaconBlockRoot = true ∧
      -- The second store's separate status input marks that payload invalid.
      secondStatuses.get signed.message.aggregate.data.beaconBlockRoot =
        PAYLOAD_STATUS_INVALIDATED ∧
      -- The rejection names the invalid payload.
      reason = "attested payload is invalid" := by
  -- The same data index and committee bits pass at both stores.
  obtain ⟨validIndex, index, one, passed⟩ :=
    (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp accepted
  rw [validateAggregateAndProof_of_electra electra validIndex one] at rejected
  rw [validateAggregateInCommittee_eq_accessors] at passed rejected
  -- Keep the first store's reads and decisions, including selection and all three signatures.
  simp only [bind_ok_iff, ValidationResult.andThenM_eq_ok_accept] at passed
  obtain ⟨_, -, -, -, -, _, -, -, epochOk, _, stateOk, passed⟩ := passed
  obtain ⟨inRange, _, committeeOk, sized, _, participantsOk, nonempty, selected, member,
    _, aggregatorOk, passed⟩ := passed
  obtain ⟨_, selectionOk, selection, _, outerOk, outer, _, indexedOk, _, validOk, valid,
    voteOk⟩ := passed
  -- A covering aggregate or a seen aggregator would stop the second store with IGNORE.
  obtain ⟨_, -, rejected⟩ := bind_ok_iff.mp rejected
  simp only [ignoreUnless_andThenM] at rejected
  split at rejected
  swap
  · cases rejected
  split at rejected
  swap
  · cases rejected
  obtain ⟨_, blockFound, secondState, rejected⟩ :=
    blockStateAtEpoch_of_reject_after_votedBlock secondReached sameStates stateOk rejected
  obtain ⟨clock, clockOk, rejected⟩ := bind_ok_iff.mp rejected
  cases clock with
  | ignore _ => cases rejected
  | reject _ => exact absurd clockOk voteTimeOutcome_ne_reject
  | accept =>
  -- All checks in the shared state agree, leaving only ancestry and payload checks.
  simp only [ValidationResult.accept_andThenM, epochOk, secondState, bind, Except.bind,
    inRange, committeeOk, sized, participantsOk, nonempty, selected, member, aggregatorOk,
    selectionOk, selection, outerOk, outer, indexedOk, validOk, valid] at rejected
  exact invalidated_of_voteOutcome_reject secondReached sameBlocks blockFound aboveAnchor voteOk
    rejected

namespace Models.Network

/-- Another node from the anchor never rejects an accepted single attestation, or stores collide.

The other node may still ignore it, or fail with an error. -/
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
    -- The sender starts from the anchor store.
    {sender receiver : ValidatorIndex} (startSender : e.start sender = anchor)
    -- The receiver starts from it too.
    (startReceiver : e.start receiver = anchor)
    {n k : ℕ} {vote : SingleAttestation}
    -- The anchor block is not after the start slot of the vote's target epoch.
    (aboveAnchor : ∀ first, computeStartSlotAtEpoch preset vote.data.target.epoch =
      .ok first → anchorBlock.slot ≤ first)
    {senderSeen receiverSeen : Seen} {senderStatuses receiverStatuses : PayloadStatuses}
    -- From Gloas, for a vote of index 1, the receiver has not invalidated the voted payload.
    (payload : .glamsterdam ≤ fork → vote.data.index = 1 →
      receiverStatuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED)
    {senderClock receiverClock subnetId : UInt64}
    -- The sender's store after `n` events accepts the single attestation on `subnetId`.
    (accepted : validateSingleAttestation config checks senderSeen
      ((e.world n).state sender) senderStatuses electra vote senderClock subnetId =
        .ok .accept) :
    -- Either the receiver's store after `k` events never rejects it on `subnetId`,
    (∀ reason : String, validateSingleAttestation config checks receiverSeen
      ((e.world k).state receiver) receiverStatuses electra vote receiverClock subnetId ≠
        .ok (.reject reason)) ∨
      -- or a search over one root names two different blocks in those two stores.
      ∃ root collision, Store.findBlockCollision ((e.world n).state sender)
        ((e.world k).state receiver) [root] = some collision := by
  by_cases sameBlocks : ∀ (r : Root) b c, ((e.world n).state sender).blocks[r]? = some b →
      ((e.world k).state receiver).blocks[r]? = some c → b = c
  · have reached := e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) k
    exact .inl (validateSingleAttestation_ne_reject_of_accept electra reached sameBlocks
      (fun _ _ left right => e.blockStates_eq anchored startSender startReceiver sameBlocks
        left right) aboveAnchor payload accepted)
  · -- Otherwise a search over a shared root finds two different blocks.
    push Not at sameBlocks
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := sameBlocks
    exact .inr ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩

/-- Another node from the anchor rejects an accepted aggregate only for a payload that it marks
invalid, or stores collide. -/
theorem Execution.invalidated_of_validateAggregateAndProof_accept_reject_or_collision
    -- The fork-choice model allows any choice of signed statements and send rule.
    {ν κ : Type*} [DecidableEq ν] {sources : BlockSources preset fork}
    {statements : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} {sender receiver : ν} {n k : ℕ}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Any execution of the fork-choice network model.
    (e : Execution (forkChoice config checks sources statements sends) J)
    -- The anchor store is built from `anchorState` and `anchorBlock`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The sender starts from the anchor store.
    (startSender : e.start sender = anchor)
    -- The receiver starts from it too.
    (startReceiver : e.start receiver = anchor)
    {signed : SignedAggregateAndProof preset fork}
    -- The anchor block is not after the start slot of the vote's target epoch.
    (aboveAnchor : ∀ start, computeStartSlotAtEpoch preset
      signed.message.aggregate.data.target.epoch = .ok start → anchorBlock.slot ≤ start)
    {senderSeen receiverSeen : Seen} {senderStatuses receiverStatuses : PayloadStatuses}
    {senderClock receiverClock : UInt64} {reason : String}
    -- The sender's store after `n` events accepts the signed aggregate.
    (accepted : validateAggregateAndProof config checks senderSeen ((e.world n).state sender)
      senderStatuses signed senderClock = .ok .accept)
    -- The receiver's store after `k` events rejects it with `reason`.
    (rejected : validateAggregateAndProof config checks receiverSeen ((e.world k).state receiver)
      receiverStatuses signed receiverClock = .ok (.reject reason)) :
    -- Either the fork is Gloas or later,
    (∃ gloas : .glamsterdam ≤ fork,
      -- the vote says that the payload is present,
      signed.message.aggregate.data.index = 1 ∧
      -- the receiver's store has verified the payload,
      ((e.world k).state receiver).isPayloadVerified gloas
        signed.message.aggregate.data.beaconBlockRoot = true ∧
      -- the receiver's separate status input marks that payload invalid,
      receiverStatuses.get signed.message.aggregate.data.beaconBlockRoot =
        PAYLOAD_STATUS_INVALIDATED ∧
      -- and the rejection names the invalid payload,
      reason = "attested payload is invalid") ∨
      -- or a search over one root names two different blocks in those two stores.
      ∃ root collision, Store.findBlockCollision ((e.world n).state sender)
        ((e.world k).state receiver) [root] = some collision := by
  by_cases sameBlocks : ∀ (root : Root) left right,
      ((e.world n).state sender).blocks[root]? = some left →
      ((e.world k).state receiver).blocks[root]? = some right → left = right
  · have reached := e.reachable_of_start (startReceiver ▸ Store.Reachable.anchor anchored) k
    exact .inl (invalidated_of_validateAggregateAndProof_accept_reject electra reached sameBlocks
      (fun _ _ left right => e.blockStates_eq anchored startSender startReceiver sameBlocks
        left right) aboveAnchor accepted rejected)
  · -- Otherwise a search over a shared root finds two different blocks.
    push Not at sameBlocks
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := sameBlocks
    exact .inr ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩

end Models.Network

end EthLib.Consensus
