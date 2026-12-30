module

public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.ForkChoice.ForwardClock

/-!
# Proofs: where each latest vote of a store comes from

Each latest vote of a store with a forward clock is the vote of an attestation.

The facts behind that vote hold in the store, and they outlive the attestation.

Whatever its clock, a reachable store holds the block of each latest vote.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store after : Store preset fork}

/-- The facts behind a latest vote of a validator, from the attestation that cast it.

The handler checks more, such as the signature, and those checks are left out here.

The facts on the committees of the voter do not depend on them. -/
structure VoteOrigin (config : Config) (store : Store preset fork) (validator : ValidatorIndex)
    (attestation : Attestation preset fork) : Prop where
  /-- The vote is for a known block, from the slot of that block or later. -/
  voted : ∃ block, store.blocks[attestation.data.beaconBlockRoot]? = some block ∧
    block.slot ≤ attestation.data.slot
  /-- The target is in the epoch of the slot. -/
  targetEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot
  /-- The root of the target is the checkpoint block of the chain of the vote. -/
  targetRoot : store.getCheckpointBlock attestation.data.beaconBlockRoot
    attestation.data.target.epoch = .ok attestation.data.target.root
  /-- The store keeps the state of the target, and the validator attests in it.

  In that state the committees of the attestation pass the check of block processing. -/
  committees : ∃ targetState indexed,
    store.checkpointStates[attestation.data.target]? = some targetState ∧
      checkAttestationCommittees targetState attestation = .ok () ∧
      getIndexedAttestation targetState attestation = .ok indexed ∧
      validator ∈ indexed.attestingIndices.data.toList
  /-- The slot is before the current slot of the store. -/
  past : ∃ current, store.getCurrentSlot config = .ok current ∧ attestation.data.slot < current

/-- Each latest vote of the store is the vote of an attestation, with the facts behind it. -/
def VotesHaveOrigins (config : Config) (store : Store preset fork) : Prop :=
  ∀ ⦃validator : ValidatorIndex⦄ ⦃message : LatestMessage fork⦄,
    store.latestMessages[validator]? = some message →
      ∃ attestation, message = LatestMessage.ofAttestation attestation ∧
        store.VoteOrigin config validator attestation

/-! ## The facts outlive the step that set them

Blocks and checkpoint states are only ever added. -/

/-- The facts behind a vote hold in a later store that keeps every block and checkpoint state. -/
theorem VoteOrigin.mono {validator : ValidatorIndex} {attestation : Attestation preset fork}
    -- The facts behind the vote of the validator from the attestation hold in the store.
    (origin : store.VoteOrigin config validator attestation)
    -- Every block of the store is in the later store, under the same root.
    (blocks : ∀ {root : Root} {block : BeaconBlock preset fork},
      store.blocks[root]? = some block → after.blocks[root]? = some block)
    -- Every checkpoint state of the store is in the later store, under the same checkpoint.
    (states : ∀ {checkpoint : Checkpoint} {state : BeaconState preset fork},
      store.checkpointStates[checkpoint]? = some state →
        after.checkpointStates[checkpoint]? = some state)
    -- When the store has a current slot, the later store has one at least as late.
    (clock : ∀ {current : Slot}, store.getCurrentSlot config = .ok current →
      ∃ later, after.getCurrentSlot config = .ok later ∧ current ≤ later) :
    -- The same facts hold in the later store.
    after.VoteOrigin config validator attestation := by
  obtain ⟨⟨block, found, le⟩, epoch, root, ⟨targetState, indexed, state, committees, indexedOk,
    voter⟩, ⟨current, slotOk, lt⟩⟩ := origin
  obtain ⟨later, laterOk, laterLe⟩ := clock slotOk
  exact ⟨⟨block, blocks found, le⟩, epoch, getCheckpointBlock_of_blocks blocks root,
    ⟨targetState, indexed, states state, committees, indexedOk, voter⟩,
    ⟨later, laterOk, UInt64.lt_of_lt_of_le lt laterLe⟩⟩

/-- The voter of a vote sits in a committee of the slot of its attestation, in its target state. -/
theorem VoteOrigin.exists_mem_committee {validator : ValidatorIndex}
    {attestation : Attestation preset fork}
    -- The facts behind the vote of the validator from the attestation hold in the store.
    (origin : store.VoteOrigin config validator attestation) :
    -- There are a target state, a committee index and a committee.
    ∃ targetState index committee,
      -- The store keeps that state for the target of the attestation.
      store.checkpointStates[attestation.data.target]? = some targetState ∧
      -- The index is less than the count of committees per slot of the epoch of the slot.
      index < getCommitteeCountPerSlot targetState
        (computeEpochAtSlot preset attestation.data.slot) ∧
      -- In that state the committee of the slot at that index is `committee`.
      getBeaconCommittee targetState attestation.data.slot index = .ok committee ∧
      -- The validator is a member of that committee.
      validator ∈ committee := by
  obtain ⟨targetState, indexed, state, checked, indexedOk, voter⟩ := origin.committees
  obtain ⟨index, committee, below, committeeOk, member⟩ :=
    exists_mem_getBeaconCommittee_of_checkAttestationCommittees checked indexedOk voter
  rw [origin.targetEpoch] at below
  exact ⟨targetState, index, committee, state, below, committeeOk, member⟩

/-- A counted vote for a known node comes from an attestation at or after the slot of its block.

The latest votes of the store must come from attestations, with the facts behind them. -/
theorem VotesHaveOrigins.exists_attestation_of_voteCountsFor (holds : store.VotesHaveOrigins config)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork} {v : ValidatorIndex}
    (found : store.blocks[node.root]? = some block)
    (counts : store.voteCountsFor node v = true) :
    ∃ attestation, store.latestMessages[v]? = some (LatestMessage.ofAttestation attestation) ∧
      store.VoteOrigin config v attestation ∧ block.slot ≤ attestation.data.slot := by
  obtain ⟨message, supported, latest, -, supportedOk, descends⟩ :=
    store.exists_of_voteCountsFor counts
  obtain ⟨attestation, rfl, origin⟩ := holds latest
  obtain ⟨supportedBlock, supportedFound, slotLe⟩ := slot_le_of_isAncestor found descends
  rw [getSupportedNode_root supportedOk] at supportedFound
  obtain ⟨voted, votedFound, votedLe⟩ := origin.voted
  have same : supportedBlock = voted := by
    simp only [LatestMessage.ofAttestation] at supportedFound
    rw [votedFound] at supportedFound
    exact (Option.some.inj supportedFound).symm
  subst same
  exact ⟨attestation, latest, origin, UInt64.le_trans slotLe votedLe⟩

/-- A known node that a counted vote supports has its block before the current slot.

The latest votes of the store must come from attestations, with the facts behind them. -/
theorem VotesHaveOrigins.slot_lt_of_voteCountsFor (holds : store.VotesHaveOrigins config)
    {current : Slot} {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (slotOk : store.getCurrentSlot config = .ok current)
    (found : store.blocks[node.root]? = some block) {v : ValidatorIndex}
    (counts : store.voteCountsFor node v = true) :
    block.slot < current := by
  obtain ⟨attestation, -, origin, le⟩ := holds.exists_attestation_of_voteCountsFor found counts
  obtain ⟨current', currentOk, past⟩ := origin.past
  rw [slotOk, Except.ok.injEq] at currentOk
  subst current'
  exact UInt64.lt_of_le_of_lt le past

/-- The latest votes keep their facts in a store with the same votes, blocks, states and clock. -/
private theorem VotesHaveOrigins.of_same (holds : store.VotesHaveOrigins config)
    (messages : after.latestMessages = store.latestMessages)
    (blocks : after.blocks = store.blocks)
    (states : after.checkpointStates = store.checkpointStates)
    (clock : SameClock store after) : after.VotesHaveOrigins config := by
  intro validator message found
  rw [messages] at found
  obtain ⟨attestation, rfl, origin⟩ := holds found
  refine ⟨attestation, rfl, origin.mono (fun known => ?_) (fun known => ?_)
    (fun slotOk => ⟨_, slotOk ▸ clock.getCurrentSlot, UInt64.le_refl _⟩)⟩
  · rw [blocks]
    exact known
  · rw [states]
    exact known

/-! ## The attestation handler -/

/-- Storing the state of a target keeps the latest votes and the states already stored. -/
theorem storeTargetCheckpointState_kept {checks : SignatureChecks} {target : Checkpoint}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    after.latestMessages = store.latestMessages ∧
      ∀ {checkpoint : Checkpoint} {state : BeaconState preset fork},
        store.checkpointStates[checkpoint]? = some state →
          after.checkpointStates[checkpoint]? = some state := by
  rcases storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨state, absent, -, rfl⟩
  · exact ⟨rfl, fun found => found⟩
  · refine ⟨rfl, fun {checkpoint _} found => ?_⟩
    rw [Std.TreeMap.getElem?_insert]
    split
    · rename_i same
      exact absurd (Std.TreeMap.contains_iff_mem.mpr
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by
          rw [Std.TreeMap.getElem?_congr same, found]
          rfl))) (Bool.eq_false_iff.mp absent)
    · exact found

/-- A newly recorded vote has its origin and the same successful indexed signature read. -/
theorem onAttestation_latestMessages_read_cases {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    {validator : ValidatorIndex} {latest : LatestMessage fork}
    -- The handler accepts the attestation and gives the store `after`.
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after)
    -- The validator has the latest vote `latest` in `after`.
    (found : after.latestMessages[validator]? = some latest) :
    -- First case: the store already held that vote for the validator.
    store.latestMessages[validator]? = some latest ∨
      -- Second case: the vote is the vote of the attestation.
      (latest = LatestMessage.ofAttestation attestation ∧
        -- The facts behind that vote hold in `after`.
        after.VoteOrigin config validator attestation ∧
        -- There are a store `stored`, a target state and an indexed attestation.
        ∃ stored targetState indexed,
          -- Storing the state of the target gives `stored`.
          store.storeTargetCheckpointState config checks attestation.data.target = .ok stored ∧
          -- The state of the target in `stored` is the target state.
          stored.checkpointState attestation.data.target = .ok targetState ∧
          -- In that state the attestation has that indexed form.
          getIndexedAttestation targetState attestation = .ok indexed ∧
          -- In that state the indexed attestation is valid, under the given signature checks.
          isValidIndexedAttestation config checks targetState indexed = .ok true ∧
          -- The validator is one of its attesting indices.
          validator ∈ indexed.attestingIndices.data.toList) := by
  have frame := onAttestation_frame attested
  have clock := (onAttestation_sameClock attested).getCurrentSlot (config := config)
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨passed, valid, stored, storing, targetState, stateFound, checked, committeesOk,
    indexed, indexedOk, isValid, validIndexed, attested⟩ := attested
  cases passed
  cases checked
  split at attested
  · rename_i validTrue
    simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    obtain ⟨keptMessages, -⟩ := storeTargetCheckpointState_kept storing
    rcases foldl_recordVote_cases _ _ found with old | ⟨voter, rfl⟩
    · exact .inl (keptMessages ▸ old)
    obtain ⟨voted, epoch, root, past⟩ := validateOnAttestation_ok valid
    have blocks : ∀ {root : Root} {block : BeaconBlock preset fork},
        store.blocks[root]? = some block → (stored.updateLatestMessages
          indexed.attestingIndices.data.toList attestation).blocks[root]? = some block := by
      intro root block known
      rw [frame.2.1]
      exact known
    refine .inr ⟨rfl, ⟨?_, epoch, getCheckpointBlock_of_blocks blocks root, ?_, ?_⟩,
      stored, targetState, indexed, storing, stateFound, mapError_ok_iff.mp indexedOk,
      ?_, voter⟩
    · obtain ⟨block, known, le⟩ := voted
      exact ⟨block, blocks known, le⟩
    · exact ⟨targetState, indexed, checkpointState_ok_iff.mp stateFound,
        mapError_ok_iff.mp committeesOk, mapError_ok_iff.mp indexedOk, voter⟩
    · rw [clock]
      exact past
    · simpa [validTrue] using mapError_ok_iff.mp validIndexed
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- After an attestation, a latest vote is one from before or the vote of the attestation. -/
theorem onAttestation_latestMessages_cases {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    {validator : ValidatorIndex} {latest : LatestMessage fork}
    -- The handler accepts the attestation and gives the store `after`.
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after)
    -- The validator has the latest vote `latest` in `after`.
    (found : after.latestMessages[validator]? = some latest) :
    -- First case: the store already held that vote for the validator.
    store.latestMessages[validator]? = some latest ∨
      -- Second case: the vote is the vote of the attestation.
      (latest = LatestMessage.ofAttestation attestation ∧
        -- The vote of the attestation then has the facts behind it, in `after`.
        after.VoteOrigin config validator attestation) := by
  rcases onAttestation_latestMessages_read_cases attested found with old | ⟨same, origin, _⟩
  · exact .inl old
  · exact .inr ⟨same, origin⟩

/-- An attestation keeps the state of each checkpoint of the store. -/
theorem onAttestation_checkpointStates_of_found {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool} {checkpoint : Checkpoint}
    {state : BeaconState preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after)
    (found : store.checkpointStates[checkpoint]? = some state) :
    after.checkpointStates[checkpoint]? = some state := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, _, _, attested⟩ := attested
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact (storeTargetCheckpointState_kept storing).2 found
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}

/-- A reachable store holds the block named by each latest vote, even if its clock went back. -/
theorem Store.Reachable.votes_held
    (reached : Store.Reachable config anchorState anchorBlock store)
    {validator : ValidatorIndex} {message : LatestMessage fork}
    (found : store.latestMessages[validator]? = some message) :
    ∃ block, store.blocks[message.root]? = some block := by
  induction reached with
  | anchor made =>
    obtain ⟨_, _, empty, _⟩ := getForkchoiceStore_fields made
    simp [empty] at found
  | tick _ ticked ih =>
    -- A tick keeps both maps, even when it sets the time back.
    rw [(Store.onTick_checkpointStates_latestMessages ticked).2] at found
    rw [(Store.onTick_frame ticked).2.2.1]
    exact ih found
  | block _ added ih =>
    rw [(Store.onBlock_checkpointStates_latestMessages added).2] at found
    obtain ⟨block, held⟩ := ih found
    exact ⟨block, Store.onBlock_blocks_of_found added held⟩
  | attestation _ attested ih =>
    -- An old vote keeps its block, and the handler checked the block of a new vote.
    rcases Store.onAttestation_latestMessages_cases attested found with old | ⟨rfl, origin⟩
    · rw [(Store.onAttestation_frame attested).2.1]
      exact ih old
    · obtain ⟨block, held, -⟩ := origin.voted
      exact ⟨block, held⟩
  | attesterSlashing _ slashed ih =>
    rw [(Store.onAttesterSlashing_checkpointStates_latestMessages slashed).2] at found
    rw [(Store.onAttesterSlashing_frame slashed).2.1]
    exact ih found
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih found

/-- Each latest vote of a store with a forward clock is the vote of some attestation.

The store records a latest vote only in the handler of an attestation.

The facts behind that vote hold in the store. -/
theorem Store.ForwardReachable.votesHaveOrigins
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    store.VotesHaveOrigins config := by
  induction forward with
  | anchor made =>
    obtain ⟨_, _, empty, _⟩ := getForkchoiceStore_fields made
    intro validator message found
    rw [empty] at found
    simp at found
  | tick _ forward ticked ih =>
    intro validator message found
    rw [(Store.onTick_checkpointStates_latestMessages ticked).2] at found
    obtain ⟨attestation, rfl, origin⟩ := ih found
    -- A forward tick never sets the clock back, so the vote stays before the current slot.
    refine ⟨attestation, rfl, origin.mono (fun known => ?_) (fun known => ?_)
      (Store.exists_getCurrentSlot_onTick_ge forward ticked)⟩
    · rw [(Store.onTick_frame ticked).2.2.1]
      exact known
    · rw [(Store.onTick_checkpointStates_latestMessages ticked).1]
      exact known
  | block _ added ih =>
    intro validator message found
    rw [(Store.onBlock_checkpointStates_latestMessages added).2] at found
    obtain ⟨attestation, rfl, origin⟩ := ih found
    -- A new block takes a new root, so the ancestors of the known blocks stay the same.
    refine ⟨attestation, rfl, origin.mono (Store.onBlock_blocks_of_found added)
      (fun known => ?_) (fun slotOk =>
        ⟨_, slotOk ▸ (Store.onBlock_sameClock added).getCurrentSlot, UInt64.le_refl _⟩)⟩
    rw [(Store.onBlock_checkpointStates_latestMessages added).1]
    exact known
  | attestation _ attested ih =>
    intro validator message found
    rcases Store.onAttestation_latestMessages_cases attested found with old | ⟨rfl, origin⟩
    · obtain ⟨attestation, rfl, origin⟩ := ih old
      refine ⟨attestation, rfl, origin.mono (fun known => ?_)
        (Store.onAttestation_checkpointStates_of_found attested)
        (fun slotOk => ⟨_, slotOk ▸ (Store.onAttestation_sameClock attested).getCurrentSlot,
          UInt64.le_refl _⟩)⟩
      rw [(Store.onAttestation_frame attested).2.1]
      exact known
    · exact ⟨_, rfl, origin⟩
  | attesterSlashing _ slashed ih =>
    exact ih.of_same (Store.onAttesterSlashing_checkpointStates_latestMessages slashed).2
      (Store.onAttesterSlashing_frame slashed).2.1
      (Store.onAttesterSlashing_checkpointStates_latestMessages slashed).1
      (Store.onAttesterSlashing_sameClock slashed)
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih.of_same rfl rfl rfl ⟨rfl, rfl⟩
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih.of_same rfl rfl rfl ⟨rfl, rfl⟩

end EthLib.Consensus
