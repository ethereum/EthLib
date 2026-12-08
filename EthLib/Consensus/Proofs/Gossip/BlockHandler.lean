module

public import EthLib.Consensus.Gossip.Block
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.Gossip.Block
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Transition.BlockRoots
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Networking.Proofs.Gossip.Validation
import EthLib.Consensus.Proofs.Transition.Execution

/-!
# Proofs: the block topic against the block handler

A block that the topic rejects is invalid, and its sender is penalized.

So a check that rejects a block that the block handler accepts penalizes an honest peer.

The topic rejects a new block that the handler accepts for one of three reasons only.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {store : Store preset fork} {sources : BlockSources preset fork}
  {signed : SignedBeaconBlock preset fork} {blockRoot : Root}

/-- A new block that the block handler accepts passes the block step of the transition.

That step runs on the state of its parent, advanced to the slot of the block. -/
theorem processBlock_of_onBlock {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The handler accepts a block that the store holds, whatever its body.
    --
    -- So the block must be new for the handler to run the block step on it.
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    ∃ pre advanced computed, store.blockStates[signed.message.parentRoot]? = some pre ∧
      processSlots config checks pre signed.message.slot = .ok advanced ∧
      advanced.slot = signed.message.slot ∧
      processBlock config checks sources.engine advanced signed.message = .ok computed := by
  obtain ⟨-, -, pre, _, found, transition, -⟩ := Store.onBlock_new root new added
  obtain ⟨run, -⟩ := stateTransition_steps transition
  exact ⟨pre, run.advanced, _, found, run.advancedOk, run.advanced_slot, run.block.processedOk⟩

/-- From Gloas, a new block that the block handler accepts passes the operation checks of the topic.

So the topic rejects a new block for too many operations or a deposit only if the handler fails. -/
theorem checkBlockBodyLimits_of_onBlock (gloas : .glamsterdam ≤ fork) {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    checkBlockBodyLimits gloas signed.message.body = .accept := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, operatedOk⟩ := processBlock_operations gloas computed
  -- From Gloas the operations step checks each count, and before Heze the absence of deposits.
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operatedOk
  have proposers := run.proposerSlashingsBounded
  have attesters := run.attesterSlashingsBounded
  have attestations := run.attestationsBounded
  have exits := run.voluntaryExitsBounded
  have changes := run.blsToExecutionChangesBounded
  have payloads := run.payloadAttestationsBounded
  unfold checkBlockBodyLimits
  simp only [andThen_eq_accept, rejectUnless_eq_accept, decide_eq_true_eq]
  -- Each limit of the topic is the limit of the handler, so `omega` closes each count.
  refine ⟨by omega, by omega, by omega, ?_, by omega, by omega, by omega⟩
  -- From Heze the deposit check accepts, and before Heze the block holds no deposit.
  split
  · rfl
  · simp [run.noDeposit]

/-- From Gloas, a new block that the block handler accepts passes the request checks of the topic.

They check the lists of requests that the block carries for its parent payload. -/
theorem checkExecutionRequestsLimits_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    checkExecutionRequestsLimits gloas (signed.message.body.parentExecutionRequests gloas) =
      .accept := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, _, _, _, parentOk, -⟩ := processBlock_steps gloas computed
  -- On a full parent the handler checks the counts of the requests.
  --
  -- An empty parent takes no request.
  obtain ⟨withdrawals, consolidations, builderDeposits, exits, registrations⟩ :=
    processParentExecutionPayload_counts parentOk
  exact checkExecutionRequestsLimits_eq_accept.mpr
    ⟨withdrawals, consolidations, builderDeposits, exits, registrations⟩

/-- From Gloas, a new block that the block handler accepts passes the blob check of the topic.

Its bid commits to at most the blobs per block that the epoch of the block allows. -/
theorem blobKzgCommitments_size_le_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    (signed.message.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters
        (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, _, _, _, -, headedOk, withdrawnOk, bid, -⟩ := processBlock_steps gloas computed
  obtain ⟨slot, -⟩ := processBlockHeader_checks headedOk
  -- The bid step of the handler checks the same blob limit, on a state at the slot of the block.
  obtain ⟨-, blobs, -⟩ := checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bid).1
  -- The header step checks the slot of the block, and the header and withdrawal steps keep it.
  rwa [getCurrentEpoch, (payloadInputs_processWithdrawals withdrawnOk).slot,
    (payloadInputs_processBlockHeader headedOk).slot, ← slot] at blobs

/-- Before Gloas, a new block that the block handler accepts passes the blob check of the topic.

From Deneb it commits to at most the blobs that its fork allows, from Fulu at its epoch. -/
theorem blobCountWithinLimit_of_onBlock (before : fork < .glamsterdam) {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    blobCountWithinLimit config before signed.message = true := by
  by_cases deneb : .dencun ≤ fork
  · obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
    obtain ⟨_, _, _, headedOk, withdrawnOk, paidOk⟩ :=
      processBlock_steps_of_lt_gloas (Nat.le_trans (by decide) deneb) before computed
    obtain ⟨slot, -⟩ := processBlockHeader_checks headedOk
    -- From Deneb to Fulu the payload step of the handler checks the same limit.
    --
    -- It runs on a state at the slot of the block.
    have blobs := processExecutionPayload_blobCommitments paidOk
    -- The header step checks the slot of the block, and the header and withdrawal steps keep it.
    rw [maxBlobsPerBlock, getCurrentEpoch, (payloadInputs_processWithdrawals withdrawnOk).slot,
      (payloadInputs_processBlockHeader headedOk).slot, ← slot] at blobs
    -- So the payload step reads the limit of the topic, from Fulu at the epoch of the block.
    simpa [blobCountWithinLimit, deneb, BeaconBlockBody.blobCommitments] using blobs
  · exact blobCountWithinLimit_of_lt_deneb deneb

/-- A new block that the block handler accepts has a parent with a state in the store.

So the handler fails on every new block whose parent has no state.

The topic rejects or ignores such a block. -/
theorem parentState_of_onBlock {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    ∃ parentState, store.blockStates[signed.message.parentRoot]? = some parentState := by
  obtain ⟨pre, -, -, stored, -⟩ := processBlock_of_onBlock root new added
  exact ⟨pre, stored⟩

/-- A new block that the handler accepts names the proposer that the topic expects.

The topic expects the proposer of the state of the parent, advanced to the slot of the block.

From Gloas the topic advances the parent state and reads its proposer in the same way.

From Gloas the parent payload runs before the header step, and keeps that proposer. -/
theorem expectedProposer_of_onBlock {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    {parentState : BeaconState preset fork}
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState) :
    expectedProposer config checks parentState signed.message.slot =
      .ok signed.message.proposerIndex := by
  obtain ⟨pre, advanced, _, stored, slots, -, computed⟩ := processBlock_of_onBlock root new added
  -- The topic and the handler read the same state of the parent.
  obtain rfl : pre = parentState := Option.some.inj (stored.symm.trans parentKnown)
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨_, _, _, _, _, parentOk, headedOk, -⟩ := processBlock_steps gloas computed
    -- The header step checks the same proposer, on the parent state advanced to that slot.
    obtain ⟨-, -, proposer, -⟩ := processBlockHeader_checks headedOk
    rw [getBeaconProposerIndex_processParentExecutionPayload parentOk] at proposer
    simp only [expectedProposer, slots, proposer, bind, Except.bind, Except.mapError]
  · obtain ⟨_, headedOk⟩ := processBlock_header_of_lt_gloas (Nat.lt_of_not_le gloas) computed
    -- The header step checks the same proposer, on the parent state advanced to that slot.
    obtain ⟨-, -, proposer, -⟩ := processBlockHeader_checks headedOk
    -- The topic advances that state as the handler does, then reads the same proposer.
    simp only [expectedProposer, slots, proposer, bind, Except.bind, Except.mapError]

/-- From Gloas, a new block that the handler accepts carries a bid on its own parent.

The bid step reads the root at the slot before the block.

The header step checks the parent root against the root of the latest header.

The slots leave the root of the latest block header at that slot, so the two roots agree. -/
theorem bidParentRoot_of_onBlock (gloas : .glamsterdam ≤ fork) {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockRoot =
      signed.message.parentRoot := by
  obtain ⟨_, advanced, _, -, slots, slot, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨parented, headed, withdrawn, _, _, parentOk, headedOk, withdrawnOk, biddedOk, -⟩ :=
    processBlock_steps gloas computed
  -- The bid step reads the root at the slot before, in the buffer of the state it runs on.
  obtain ⟨-, -, -, -, -, -, rootOk, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok biddedOk).1
  obtain ⟨-, read⟩ := getBlockRootAtSlot_read rootOk
  -- The header step reads the root of the latest block header as the parent root.
  have parentRoot := (processBlockHeader_checks headedOk).2.2.2.1
  -- The parent, header and withdrawal steps keep the slot and the buffer of block roots.
  have parent := payloadInputs_processParentExecutionPayload parentOk
  have header := payloadInputs_processBlockHeader headedOk
  have withdrawal := payloadInputs_processWithdrawals withdrawnOk
  have sameSlot : withdrawn.slot = advanced.slot :=
    withdrawal.slot.trans (header.slot.trans parent.slot)
  have sameRoots : withdrawn.blockRoots = advanced.blockRoots :=
    withdrawal.blockRoots.trans (header.blockRoots.trans parent.blockRoots)
  have sameHeader : parented.latestBlockHeader = advanced.latestBlockHeader :=
    parent.latestBlockHeader
  -- The slots leave the root of the latest block header at the slot before the block.
  obtain ⟨latest, hashed, written⟩ := processSlots_latestBlockRoot slots
  rw [sameRoots, sameSlot, slot, written] at read
  rw [sameHeader, hashed] at parentRoot
  exact (Except.ok.inj read).symm.trans (Except.ok.inj parentRoot)

/-- A new block that the handler accepts comes after its parent block.

The state that the store keeps for the parent comes at or after the slot of the parent block. -/
theorem parentSlot_of_onBlock {after : Store preset fork} {orphanParent : Root}
    (linked : store.Linked orphanParent)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    {parent : BeaconBlock preset fork}
    (parentKnown : store.blocks[signed.message.parentRoot]? = some parent) :
    parent.slot < signed.message.slot := by
  obtain ⟨pre, _, _, stored, slots, -, -⟩ := processBlock_of_onBlock root new added
  obtain ⟨block, blockFound, slotLe⟩ := linked.stateAfter _ _ stored
  -- The store keeps one block for the parent root, and the slots move past the slot of its state.
  obtain rfl : block = parent := Option.some.inj (blockFound.symm.trans parentKnown)
  exact UInt64.lt_of_le_of_lt slotLe (processSlots_slot slots).1

/-- From Capella to Fulu, a new block that the handler accepts carries the time of its slot.

Its payload has the time of the slot of the block.

That time is counted from the genesis time of any kept state.

The topic reads that genesis time from the head state, which the store keeps. -/
theorem payloadTimestamp_of_onBlock (capella : .shapella ≤ fork) (before : fork < .glamsterdam)
    {after : Store preset fork} (oneTime : store.OneGenesisTime)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    {keptRoot : Root} {kept : BeaconState preset fork}
    (keptFound : store.blockStates[keptRoot]? = some kept) :
    computeTimeAtSlot config kept.genesisTime signed.message.slot =
      .ok (signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) capella, before⟩).timestamp := by
  obtain ⟨_, _, _, stored, slots, slot, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, _, headedOk, withdrawnOk, paidOk⟩ :=
    processBlock_steps_of_lt_gloas capella before computed
  have time := (processExecutionPayload_randao_time paidOk).2
  have header := payloadInputs_processBlockHeader headedOk
  have withdrawal := payloadInputs_processWithdrawals withdrawnOk
  -- The header and withdrawal steps keep the slot and the genesis time of the advanced state.
  rw [withdrawal.slot, header.slot, slot, withdrawal.genesisTime, header.genesisTime,
    processSlots_genesisTime slots, oneTime stored keptFound] at time
  exact time

/-- From Gloas, take a new block on an empty parent that the handler accepts.

It bids on the execution head of the parent.

That head is the latest block hash of the parent state, advanced to the slot of the block. -/
theorem bidParentHash_of_onBlock (gloas : .glamsterdam ≤ fork) {after : Store preset fork}
    (bids : store.StatesKeepBids)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    {parent : BeaconBlock preset fork} {parentState advanced : BeaconState preset fork}
    (parentKnown : store.blocks[signed.message.parentRoot]? = some parent)
    (stateKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    (advancedOk : processSlots config checks parentState signed.message.slot = .ok advanced)
    (empty : Store.parentPayloadStatus signed.message parent ≠ .full) :
    (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      advanced.latestBlockHash gloas := by
  obtain ⟨pre, advanced', _, stored, slots, -, computed⟩ := processBlock_of_onBlock root new added
  -- The handler reads the same parent state, and the slots advance it to the same state.
  have samePre : parentState = pre := Option.some.inj (stateKnown.symm.trans stored)
  subst samePre
  have sameAdvanced : advanced = advanced' := Except.ok.inj (advancedOk.symm.trans slots)
  subst sameAdvanced
  -- The parent state has the bid hash of the parent block, or a latest hash equal to its own.
  obtain ⟨block, blockFound, sameBid⟩ := bids stored
  have sameBlock : parent = block := Option.some.inj (parentKnown.symm.trans blockFound)
  subst sameBlock
  -- The slots keep the latest bid of the parent state, which the handler reads.
  have kept := processSlots_latestBid slots
  -- The topic finds the parent empty from the bid of the parent block.
  simp only [Store.parentPayloadStatus, gloas, ↓reduceDIte] at empty
  by_cases emptyHere :
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (advanced.latestExecutionPayloadBid gloas).blockHash
  swap
  -- A handler that finds the parent full needs a latest block hash equal to the hash of its bid.
  · have full := Classical.not_not.mp emptyHere
    rcases sameBid gloas with sameBlockBid | hashEq
    -- That bid may have the block hash of the bid of the parent block.
    · rw [kept.2, sameBlockBid] at full
      simp [full] at empty
    -- Otherwise the latest block hash of that state is the block hash of its bid.
    --
    -- The handler's test of a full parent is then the topic's test of the hash.
    · rw [full, kept.1, kept.2]
      exact hashEq.symm
  -- Otherwise the handler finds the parent empty too.
  --
  -- Its parent payload step then keeps the state, with its latest block hash.
  obtain ⟨parented, _, withdrawn, _, _, parentOk, headedOk, withdrawnOk, biddedOk, -⟩ :=
    processBlock_steps gloas computed
  have sameParented : parented = advanced := by
    cases requests : (signed.message.body.parentExecutionRequests gloas).isEmpty gloas
    · rw [processParentExecutionPayload_of_empty_requests emptyHere requests] at parentOk
      cases parentOk
    · rw [processParentExecutionPayload_of_empty emptyHere requests] at parentOk
      exact (Except.ok.inj parentOk).symm
  subst sameParented
  -- The bid step checks the parent hash against the latest block hash, which the steps keep.
  obtain ⟨-, -, -, -, parentHash, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok biddedOk).1
  rw [parentHash, (payloadInputs_processWithdrawals withdrawnOk).latestBlockHash,
    (payloadInputs_processBlockHeader headedOk).latestBlockHash]

/-- The head state is a state that the store keeps. -/
theorem Store.exists_blockStates_of_headState {state : BeaconState preset fork}
    (head : store.headState config = .ok state) :
    ∃ headRoot : Root, store.blockStates[headRoot]? = some state := by
  unfold Store.headState at head
  obtain ⟨_, -, found⟩ := bind_ok_iff.mp head
  exact ⟨_, Store.blockState_ok_iff.mp found⟩

/-- Before Gloas, take a new block that the handler accepts and a state that the store keeps.

The payload checks of the topic on that state reject the block only at Bellatrix.

The reason is then the time of the payload. -/
theorem payloadOutcome_reject_of_onBlock (before : fork < .glamsterdam)
    {after : Store preset fork} (oneTime : store.OneGenesisTime)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    {keptRoot : Root} {kept : BeaconState preset fork}
    (keptFound : store.blockStates[keptRoot]? = some kept) {status : PayloadValidationStatus}
    {reason : String}
    (rejected : payloadOutcome config kept before signed.message status = .ok (.reject reason)) :
    .bellatrix ≤ fork ∧ fork < .shapella ∧ reason = "incorrect execution payload timestamp" := by
  obtain ⟨bellatrix, timestamp⟩ := payloadOutcome_eq_reject rejected
  -- At Bellatrix the topic checks the time only when the kept state runs payloads.
  --
  -- The handler checks it only when the parent state runs payloads.
  --
  -- The two tests can differ, for example on an empty payload when only the kept state is merged.
  --
  -- So from Capella the payload checks cannot reject, which leaves Bellatrix.
  refine ⟨bellatrix, Nat.lt_of_not_le fun capella => ?_, timestamp⟩
  -- From Capella the topic checks that time on every payload, and the handler accepts it.
  exact payloadOutcome_ne_reject_of_capella capella
    (payloadTimestamp_of_onBlock capella before oneTime root new added keptFound) rejected

/-- Before Gloas, take a new block that the topic rejects and the handler accepts.

The topic then rejects it for its proposer index or its signature.

It checks both on the head state.

At Bellatrix it may also reject it for the time of its payload.

Every other check that rejects also fails in the handler. -/
theorem validateBeaconBlock_reject_of_onBlock_of_lt_gloas (before : fork < .glamsterdam)
    {orphanParent : Root}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    {after : Store preset fork} (linked : store.Linked orphanParent)
    (oneTime : store.OneGenesisTime)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨-, ⟨finalizedSlot, start, -⟩, checkpoint⟩ := Store.onBlock_checks root new added
  obtain ⟨parentState, parentKnown⟩ := parentState_of_onBlock root new added
  have proposerOf := expectedProposer_of_onBlock root new added parentKnown
  have blobs := blobCountWithinLimit_of_onBlock before root new added
  unfold validateBeaconBlock at rejected
  simp only [gloas, dite_false, start, parentKnown, checkpoint, proposerOf, blobs, bind,
    Except.bind, Except.mapError, pure, Except.pure, ignoreUnless_andThenM,
    rejectUnless_andThenM] at rejected
  -- An unknown parent makes the block ignored.
  rcases parentFound : store.blocks[signed.message.parentRoot]? with _ | parent
  · simp only [parentFound] at rejected
    repeat' split at rejected
    all_goals simp at rejected
  have parentSlot := parentSlot_of_onBlock linked root new added parentFound
  simp only [parentFound, parentSlot, decide_true, beq_self_eq_true, ite_true, rejectUnless]
    at rejected
  -- What is left reads the head state and its payload checks.
  --
  -- The topic checks the proposer index and the signature on the head state.
  --
  -- The head state may be on another branch than the parent.
  --
  -- It may then hold other validators or fork versions.
  rcases head : store.headState config with _ | state
  · simp only [head] at rejected
    repeat' split at rejected
    all_goals simp at rejected
  obtain ⟨_, headKept⟩ := Store.exists_blockStates_of_headState head
  rcases outcome : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
    (statuses.get signed.message.parentRoot) with _ | payload
  · simp only [head, outcome] at rejected
    repeat' split at rejected
    all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq] at rejected
    · exact .inl rejected.symm
    · exact .inr (.inl rejected.symm)
  -- A payload check that rejects does so for the time of the payload, at Bellatrix.
  have payloadReject : ∀ other, payload = .reject other →
      .bellatrix ≤ fork ∧ fork < .shapella ∧ other = "incorrect execution payload timestamp" :=
    fun other same => payloadOutcome_reject_of_onBlock before oneTime root new added headKept
      (outcome.trans (congrArg _ same))
  simp only [head, outcome] at rejected
  repeat' split at rejected
  all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq,
    ValidationResult.andThenM, pure, Except.pure] at rejected
  · exact .inl rejected.symm
  · cases payload <;> simp only [reduceCtorEq, Except.ok.injEq,
      ValidationResult.reject.injEq] at rejected
    obtain ⟨bellatrix, notCapella, rfl⟩ := payloadReject _ rfl
    exact .inr (.inr ⟨bellatrix, notCapella, rejected.symm⟩)
  · exact .inr (.inl rejected.symm)

/-- From Gloas, take a new block that the topic rejects and the handler accepts.

The topic then rejects it for its proposer index or its signature.

It checks both on the head state.

Every other check that rejects also fails in the handler. -/
theorem validateGloasBeaconBlock_reject_of_onBlock (gloas : .glamsterdam ≤ fork)
    {orphanParent : Root}
    {seen : Seen} {currentTimeMs : UInt64} {reason : String} {after : Store preset fork}
    (linked : store.Linked orphanParent) (bids : store.StatesKeepBids)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (rejected : validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" := by
  obtain ⟨-, ⟨finalizedSlot, start, -⟩, checkpoint⟩ := Store.onBlock_checks root new added
  obtain ⟨parentState, advanced, _, parentKnown, slots, -, -⟩ :=
    processBlock_of_onBlock root new added
  have proposerOf := expectedProposer_of_onBlock root new added parentKnown
  have proposerOk : getBeaconProposerIndex advanced = .ok signed.message.proposerIndex := by
    simp only [expectedProposer, slots, bind, Except.bind, Except.mapError] at proposerOf
    cases found : getBeaconProposerIndex advanced <;>
      simp only [found, Except.ok.injEq, reduceCtorEq] at proposerOf ⊢
    exact proposerOf
  have bodyLimits := checkBlockBodyLimits_of_onBlock gloas root new added
  have requestLimits := checkExecutionRequestsLimits_of_onBlock gloas root new added
  have blobs := blobKzgCommitments_size_le_of_onBlock gloas root new added
  have bidParent := bidParentRoot_of_onBlock gloas root new added
  unfold validateGloasBeaconBlock at rejected
  rcases parentFound : store.blocks[signed.message.parentRoot]? with _ | parent
  · simp only [parentFound, bodyLimits, requestLimits, bind, Except.bind, pure, Except.pure,
      ignoreUnless_andThenM, ValidationResult.accept_andThenM] at rejected
    repeat' split at rejected
    all_goals simp at rejected
  have parentSlot := parentSlot_of_onBlock linked root new added parentFound
  have bidHash := bidParentHash_of_onBlock gloas bids root new added parentFound parentKnown slots
  simp only [start, parentKnown, parentFound, checkpoint, slots, proposerOk, bodyLimits,
    requestLimits, blobs, bidParent, parentSlot, decide_true, beq_self_eq_true, ite_true,
    rejectUnless, bind, Except.bind, Except.mapError, pure, Except.pure, ignoreUnless_andThenM,
    ValidationResult.accept_andThenM] at rejected
  have onHead : (Store.parentPayloadStatus signed.message parent == .full ||
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ==
        advanced.latestBlockHash gloas) = true := by
    by_cases full : Store.parentPayloadStatus signed.message parent = .full
    · simp [full]
    · simp [bidHash full]
  simp only [onHead, ite_true] at rejected
  repeat' split at rejected
  all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq,
    ValidationResult.andThenM, pure, Except.pure] at rejected
  all_goals subst rejected; first | exact .inl rfl | exact .inr rfl

/-- Take a new block that the topic rejects and the handler accepts, at any fork.

The topic then rejects it for one of three reasons, and the handler fails on every other reason.

Two read the head state: the range of the proposer index and the signature of the proposer.

The third is the time of the payload at Bellatrix.

Each kept state comes at or after the slot of its block, and all have one genesis time.

Each block of the store is at a higher slot than a known parent, and orphans share one parent.

From Gloas each kept state also keeps the bid of its block, or builds on the hash of its own bid. -/
theorem validateBeaconBlock_reject_of_onBlock {orphanParent : Root} {seen : Seen}
    {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    -- The topic reads the slot of the parent from the parent block.
    --
    -- It reads the genesis time for the time of the payload from the head state.
    --
    -- From Gloas it reads the parent hash from the bid of the parent block.
    --
    -- The handler reads all three from the state that the store keeps for the parent.
    {after : Store preset fork} (linked : store.Linked orphanParent)
    (oneTime : store.OneGenesisTime) (bids : store.StatesKeepBids)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") := by
  by_cases gloas : .glamsterdam ≤ fork
  · rw [validateBeaconBlock_of_gloas gloas] at rejected
    exact (validateGloasBeaconBlock_reject_of_onBlock gloas linked bids root new added
      rejected).imp_right .inl
  · exact validateBeaconBlock_reject_of_onBlock_of_lt_gloas (Nat.lt_of_not_le gloas) linked
      oneTime root new added rejected

/-- The same three reasons hold for a store that the handlers build from an anchor.

The anchor block comes at or before the slot of the anchor state, and its parent is not a block.

From Gloas the anchor state keeps the bid of the anchor block, or builds on the hash of its own bid.
-/
theorem Store.Reachable.validateBeaconBlock_reject
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    {after : Store preset fork} (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (anchorBid : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") := by
  have linked : store.Linked anchorBlock.parentRoot := by
    rcases reachable.linked anchorSlot with linked | known
    · exact linked
    · rw [Std.TreeMap.contains_eq_isSome_getElem?, unknown] at known
      cases known
  exact validateBeaconBlock_reject_of_onBlock linked reachable.oneGenesisTime
    (reachable.statesKeepBids anchorBid) root new added rejected

end EthLib.Consensus
