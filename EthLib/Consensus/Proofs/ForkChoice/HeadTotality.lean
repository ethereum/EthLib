module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.ProposerHead
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Ghost
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: the head of the fork choice can be computed

The head of a store that the handlers build can be computed, before and from Gloas.

Before Gloas, it also states exactly when the head of any store is computed.

The viable nodes of such a store can be computed too.

This is part of [#2060][issue].

[issue]: https://github.com/ethereum/EthLib/issues/2060
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- From Gloas, the head reads that fit 64 bits for active stakes up to a cap.

A slot longer than one millisecond leaves room to name the slot after a held block.

The reorg threshold, a share of the stake up to the cap, fits too. -/
structure Config.HeadWeightsFit (config : Config) (preset : Preset) (cap : ℕ) : Prop where
  /-- A slot lasts more than one millisecond. -/
  slots : 1 < config.SLOT_DURATION_MS
  /-- The reorg threshold of a stake up to the cap fits in 64 bits. -/
  reorg : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat cap *
    config.REORG_HEAD_WEIGHT_THRESHOLD.toNat < 2 ^ 64

/-- The mainnet head reads fit for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.headWeightsFit_mainnet :
    Config.mainnet.HeadWeightsFit Preset.mainnet (2 * 10 ^ 17) := by
  constructor <;> decide

/-- The minimal head reads fit for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.headWeightsFit_minimal :
    Config.minimal.HeadWeightsFit Preset.minimal (2 * 10 ^ 17) := by
  constructor <;> decide

/-- Every equivocator of a store has a place in a state, when it is active in a held block's state.

It is active there at the epoch of that block's slot.

The weak-head test reads the justified state's balance of each equivocator in a held committee. -/
def ActiveEquivocatorsRegistered (store : Store preset) (state : BeaconState preset fork) :
    Prop :=
  ∀ (root : Root) (block : ForkedBeaconBlock preset) (held : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some ⟨fork, held⟩ →
    ∀ i ∈ store.equivocatingIndices, ∀ validator : Validator,
      held.validators.data[i.toNat]? = some validator →
      isActiveValidator validator (computeEpochAtSlot preset block.slot) →
      i.toNat < state.validators.data.size

namespace Store

variable {config : Config} {store : Store preset}

/-- The votes for a held node can be read from any state of small enough stake.

The store must have its chains well formed, and each latest vote must name a held block. -/
private theorem getAttestationScore_exists_of_held
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow) {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block)
    -- Each held block with an unknown parent sits at or below that block.
    (orphansLe : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ block.slot)
    -- Each latest vote names a held block.
    (votes : ∀ (validator : ValidatorIndex) (message : ForkedLatestMessage),
      store.latestMessages[validator]? = some message →
      ∃ voted, store.blocks[message.root]? = some voted)
    {state : BeaconState preset fork}
    -- The registry of the state is within its limit.
    (within : state.RegistryWithinLimit)
    -- The active stake of the state is less than `2^64`.
    (small : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset < 2 ^ 64) :
    -- The score of the node from the state is computed as `score`.
    ∃ score, store.getAttestationScore fork node state = .ok score ∧
      -- The score is at most the active stake of the state.
      score.toNat ≤ stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
      score.toNat =
        -- The score is the stake of the supporters of the node.
        stake (fun v => balanceAt state v.toNat) (store.supportersOf fork state node) := by
  -- Each counted vote names a held block, so its check can be computed.
  have checked : ∀ entry ∈ unslashedActiveBalances state, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ d, (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) = .ok d := by
    intro entry _ message latest _
    obtain ⟨voted, votedFound⟩ := votes _ _ latest
    obtain ⟨supported, supportedOk⟩ := getSupportedNode_exists (fork := fork) votedFound
    obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le lower found orphansLe
      (start := supported) (by rw [getSupportedNode_root supportedOk]; exact votedFound)
    exact ⟨d, by rw [supportedOk]; exact dOk⟩
  -- The counted balances are the stake of the supporters, all of them active.
  have bound : ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum ≤
      stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    rw [← stake_supportersOf_eq_sum within.indexable]
    exact stake_mono fun v member => List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_isActiveAt
        (isActiveAt_of_mem_supportersOf within.indexable member))
  rw [store.getAttestationScore_eq_of_checked checked]
  dsimp only
  have fits : ¬ 2 ^ 64 ≤ ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum := by omega
  simp only [fits, ↓reduceIte]
  have scoreEq := UInt64.toNat_ofNat_of_lt' (n := ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum)
    (by simp only [UInt64.size]; omega)
  exact ⟨_, rfl, by rw [scoreEq]; exact bound,
    by rw [scoreEq, stake_supportersOf_eq_sum within.indexable]⟩

/-- Each latest vote of a store that the handlers build names a held block. -/
theorem ForwardReachable.votes_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    (validator : ValidatorIndex) (message : ForkedLatestMessage)
    -- The latest vote of the validator is `message`.
    (latest : store.latestMessages[validator]? = some message) :
    -- The store holds the block that the vote names.
    ∃ voted, store.blocks[message.root]? = some voted := by
  obtain ⟨attestation, rfl, origin⟩ := forward.votesHaveOrigins latest
  obtain ⟨voted, votedFound, -⟩ := origin.voted
  exact ⟨voted, votedFound⟩

/-- The votes for a held node of a store that the handlers build can be read. -/
private theorem getAttestationScore_exists
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block) {state : BeaconState preset fork}
    -- The registry of the state is within its limit.
    (within : state.RegistryWithinLimit)
    -- The active stake of the state is less than `2^64`.
    (small : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset < 2 ^ 64) :
    -- The score of the node from the state is computed as `score`.
    ∃ score, store.getAttestationScore fork node state = .ok score ∧
      -- The score is at most the active stake of the state.
      score.toNat ≤ stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
      -- The score is the stake of the supporters of the node.
      score.toNat =
        stake (fun v => balanceAt state v.toNat) (store.supportersOf fork state node) :=
  getAttestationScore_exists_of_held (forward.reachable.parentsBelow anchorSlot unknown) found
    (fun _ _ f orphan => forward.reachable.orphans_le anchorSlot f orphan found)
    forward.votes_held within small

/-- The walk from a held node can be computed when every held node weighs and has a tiebreaker. -/
private theorem getHeadFrom_exists
    -- Each known block whose parent is known sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    -- The weight of every held node can be computed.
    (weighs : ∀ (n : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[n.root]? = some block → ∃ w, store.getWeight config fork tally n = .ok w)
    -- The tiebreaker of every held node can be computed.
    (breaks : ∀ (n : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[n.root]? = some block → ∃ t, store.tiebreaker config fork n = .ok t) :
    -- Take a node `head` whose block the store holds.
    ∀ (head : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[head.root]? = some block →
      -- The walk from that node succeeds.
      ∃ result, store.getHeadFrom config fork tally nodes head = .ok result := by
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro block found
  obtain ⟨children, childrenOk, held⟩ := getNodeChildren_held (fork := fork) lower found
  -- Every child among the nodes weighs.
  obtain ⟨weighted, weightedOk⟩ :
      ∃ weighted, (children.filter (· ∈ nodes)).mapM (store.weighNode config fork tally) =
        .ok weighted := by
    refine mapM_exists_ok fun c mem => ?_
    obtain ⟨cBlock, cFound, -⟩ := held c (List.mem_filter.mp mem).1
    obtain ⟨weight, weightOk⟩ := weighs c cBlock cFound
    obtain ⟨tiebreaker, tiebreakerOk⟩ := breaks c cBlock cFound
    exact ⟨{ node := c, weight, tiebreaker },
      weighNode_ok_iff.mpr ⟨rfl, weightOk, tiebreakerOk⟩⟩
  have heaviest : store.heaviestChild config fork tally nodes head =
      .ok (chooseHeaviest weighted) := by
    simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]
  rw [getHeadFrom, heaviest]
  cases choice : chooseHeaviest weighted with
  | none => exact ⟨head, by simp [bind, Except.bind, pure, Except.pure]⟩
  | some child =>
    obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ mem
    obtain ⟨rfl, -, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cBlock, cFound, lowerRank⟩ := held _ (List.mem_filter.mp cMem).1
    simp only [bind, Except.bind, lowerRank, ↓reduceDIte]
    exact ih _ lowerRank cBlock cFound

/-- Every proposer score is at most `(2^64 - 1) / 100`.

It is a 64-bit product divided by 100. -/
private theorem computeProposerScore_le {config : Config} {state : BeaconState preset fork}
    {score : Gwei}
    (computed : computeProposerScore config state = .ok score) :
    score.toNat ≤ (2 ^ 64 - 1) / 100 := by
  unfold computeProposerScore calculateCommitteeFraction at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, product, -, rfl⟩ := computed
  rw [UInt64.toNat_div]
  have := product.toNat_lt
  exact Nat.div_le_div_right (by omega)

/-! ## The boosted root is zero or a held block -/

/-- Updating the checkpoints keeps the boost. -/
theorem updateCheckpoints_boost (j f : Checkpoint) :
    (store.updateCheckpoints j f).proposerBoostRoot = store.proposerBoostRoot := by
  rw [updateCheckpoints_eq]

private theorem updateUnrealizedCheckpoints_boost (j f : Checkpoint) :
    (store.updateUnrealizedCheckpoints j f).proposerBoostRoot = store.proposerBoostRoot := by
  rw [updateUnrealizedCheckpoints_eq]

private theorem onTickPerSlot_boost {timeMs : UInt64} {after : Store preset}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨
      after.proposerBoostRoot = Vector.replicate 32 0 := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;>
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        simp [updateCheckpoints_boost]

private theorem storeTargetCheckpointState_boost {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  rcases storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;> rfl

/-- An attestation keeps the boost. -/
theorem onAttestation_boost {checks : SignatureChecks}
    {attestation : Attestation preset fork}
    {source : AttestationSource fork} {after : Store preset}
    (attested : store.onAttestation config checks attestation source = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  have kept := storeTargetCheckpointState_boost storing
  exact kept

/-- An attester slashing keeps the boost. -/
theorem onAttesterSlashing_boost {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  rfl

/-- Recording the timeliness of a block keeps the boost. -/
theorem recordBlockTimeliness_boost {root : Root} {after : Store preset}
    (recorded : store.recordBlockTimeliness config fork root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  obtain ⟨_, _, _, _, -, -, -, -, _, -, -, rfl⟩ := recordBlockTimeliness_eq_ok_iff.mp recorded
  rfl

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset}
    (updated : store.updateProposerBoostRoot config fork head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Pulling up the checkpoints of a block keeps the boost. -/
theorem computePulledUpTip_boost {root : Root} {after : Store preset}
    (pulled : store.computePulledUpTip config fork root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, found, counted, countedOk, block, -, epoch, -, pulled⟩ := pulled
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled <;>
    simp [updateCheckpoints_boost, updateUnrealizedCheckpoints_boost]

/-- The boosted root of a reachable store is zero, or a held block whose parent is held.

The anchor store has none, a new slot drops it, and a block can only boost itself.

A new block's parent is held, since the store holds its state.

The other handlers keep the boost and the blocks. -/
theorem ReachableAt.boostHeld {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : ReachableAt config anchorState anchorBlock store) :
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset}, s'.proposerBoostRoot = s.proposerBoostRoot →
      s'.blocks = s.blocks →
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent) →
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s'.blocks[s'.proposerBoostRoot]? = some block ∧
          s'.blocks[block.parentRoot]? = some parent) := by
    intro s s' boost blocks holds
    rw [boost, blocks]; exact holds
  induction reachable with
  | anchor made =>
    left
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    rfl
  | tick _ ticked ih =>
    obtain ⟨tickSlot, caught, -, caughtUp, last⟩ := onTick_ok ticked
    have caughtHolds := tickToSlot_preserves (P := fun s : Store preset =>
        s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
          s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent)
      (fun holds tick => by
        rcases onTickPerSlot_boost tick with same | zero
        · exact keep same (onTickPerSlot_frame tick).2.2.2.1 holds
        · exact .inl zero) ih caughtUp
    rcases onTickPerSlot_boost last with same | zero
    · exact keep same (onTickPerSlot_frame last).2.2.2.1 caughtHolds
    · exact .inl zero
  | @block s a c src sg prior added ih =>
    rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
    · exact ih
    obtain ⟨pre, preFound, -⟩ := run.parentState
    obtain ⟨parent, parentFound⟩ := prior.known_of_blockState preFound
    obtain ⟨_, -, -, -, _, -, _, -, _, _, rfl, _, timedOk, _, boostedOk, pulledOk⟩ := run
    have tBoost := recordBlockTimeliness_boost timedOk
    have tBlocks := (recordBlockTimeliness_frame timedOk).2.1
    have bBoost := updateProposerBoostRoot_boost boostedOk
    have bBlocks := (updateProposerBoostRoot_frame boostedOk).2.1
    have pBoost := computePulledUpTip_boost pulledOk
    have pBlocks := (computePulledUpTip_frame pulledOk).2.1
    rw [pBoost, pBlocks, updateCheckpoints_boost, updateCheckpoints_blocks, bBlocks, tBlocks]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : ForkedBeaconBlock preset}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot ⟨fork, sg.message⟩)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨⟨fork, sg.message⟩, by simp [eq]⟩
      · exact ⟨b, by simp [Std.TreeMap.getElem?_insert, eq, found]⟩
    rcases bBoost with same | inserted
    · rw [same, tBoost]
      rcases ih with zero | ⟨b, p, held, parentHeld⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ s.proposerBoostRoot := fun eq =>
          known (Std.TreeMap.contains_iff_mem.mpr
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [eq, held]; rfl)))
        obtain ⟨p', parentHeld'⟩ := kept parentHeld
        exact ⟨b, p', by simp [Std.TreeMap.getElem?_insert, fresh, held], parentHeld'⟩
    · right
      obtain ⟨p', parentHeld'⟩ := kept parentFound
      exact ⟨⟨fork, sg.message⟩, p', by simp [inserted], parentHeld'⟩
  | attestation _ attested ih =>
    exact keep (onAttestation_boost attested) (onAttestation_frame attested).2.1 ih
  | attesterSlashing _ slashed ih =>
    exact keep (onAttesterSlashing_boost slashed) (onAttesterSlashing_frame slashed).2.1 ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- Before Gloas, a held node's weight can be computed from the tally of the justified state.

The store must have its chains well formed, and its votes must name held blocks.

Its boosted root must be zero or a held block. -/
private theorem getWeight_exists_of_held
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow)
    -- Each held block with an unknown parent sits at or below every held block.
    (orphansLe : ∀ (root other : Root) (orphan otherBlock : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → orphan.slot ≤ otherBlock.slot)
    -- Each latest vote names a held block.
    (votes : ∀ (validator : ValidatorIndex) (message : ForkedLatestMessage),
      store.latestMessages[validator]? = some message →
      ∃ voted, store.blocks[message.root]? = some voted)
    -- The boosted root is zero or a held block.
    (boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ boosted, store.blocks[store.proposerBoostRoot]? = some boosted)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config fork (store.justifiedTally fork) node = .ok weight := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- The votes for a held block can be read.
  --
  -- Each latest vote names a held block, whose walk succeeds.
  --
  -- Their sum is at most the active stake, so it stays below `2^64`.
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists_of_held lower found
    (fun _ _ f orphan => orphansLe _ _ _ _ f orphan found) votes
    (BeaconState.registryWithinLimit_of_lt before state) (by omega)
  have scoreOk : store.scoreFromTally fork (store.tallyVotes fork state) node = .ok votes := votesOk
  rw [justifiedTally_of_state fork stateOk]
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨votes, by simp [getWeight, notGloas, zero, scoreOk, bind, Except.bind, pure,
      Except.pure]⟩
  -- The boosted root is a held block, so its walk succeeds too.
  obtain ⟨boostBlock, boostFound⟩ := boost.resolve_left zero
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le (fork := fork) lower found
    (fun _ _ f orphan => orphansLe _ _ _ _ f orphan found) (start := ⟨_, .pending⟩) boostFound
  obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists fits positive
    (BeaconState.registryWithinLimit_of_lt before state) bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  cases d
  · refine ⟨votes + 0, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]
  · refine ⟨votes + proposer, ?_⟩
    simp [getWeight, notGloas, zero, scoreOk, dOk, getOk, bind, Except.bind, pure, Except.pure,
      Except.mapError, addChecked_of_lt sumLt]

/-- Before Gloas, a held node's weight can be computed from the tally of the justified state. -/
theorem getWeight_exists
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config fork (store.justifiedTally fork) node = .ok weight :=
  getWeight_exists_of_held before (forward.reachable.parentsBelow anchorSlot unknown)
    (fun _ _ _ _ f orphan g => forward.reachable.orphans_le anchorSlot f orphan g)
    forward.votes_held (forward.reachable.boostHeld.imp_right fun ⟨b, _, held, _⟩ => ⟨b, held⟩)
    positive fits stateOk bounded found

/-- Before Gloas, the head of a store can be computed once its viable nodes are.

The store must have its chains well formed, and its votes must name held blocks.

Its boosted root must be zero or a held block. -/
theorem getHead_exists_of_held
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow)
    -- Each held block with an unknown parent sits at or below every held block.
    (orphansLe : ∀ (root other : Root) (orphan otherBlock : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → orphan.slot ≤ otherBlock.slot)
    -- Each latest vote names a held block.
    (votes : ∀ (validator : ValidatorIndex) (message : ForkedLatestMessage),
      store.latestMessages[validator]? = some message →
      ∃ voted, store.blocks[message.root]? = some voted)
    -- The boosted root is zero or a held block.
    (boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ boosted, store.blocks[store.proposerBoostRoot]? = some boosted)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config fork = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config fork = .ok head := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- An empty tree of viable nodes gives the empty node of the justified block.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  -- The walk weighs only children among the viable nodes, and each of them is a held block.
  --
  -- A held child sits at a later slot than its held parent, so the walk descends and ends.
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := nodes) lower
    (fun _ _ f => getWeight_exists_of_held before lower orphansLe votes boost positive fits
      stateOk bounded f)
    (fun n _ _ => ⟨0, by simp [tiebreaker, notGloas, pure, Except.pure]⟩) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, notGloas, headOk, bind, Except.bind]⟩

/-- Before Gloas, the head of a store that the handlers build can be computed. -/
theorem getHead_exists
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config fork = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config fork = .ok head :=
  getHead_exists_of_held before (forward.reachable.parentsBelow anchorSlot unknown)
    (fun _ _ _ _ f orphan g => forward.reachable.orphans_le anchorSlot f orphan g)
    forward.votes_held (forward.reachable.boostHeld.imp_right fun ⟨b, _, held, _⟩ => ⟨b, held⟩)
    positive fits tree stateOk bounded

/-! ## The viable nodes can be computed -/

/-- A monadic flat map succeeds when it succeeds on each element. -/
private theorem flatMapM_exists_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      flatMapM_exists_ok (xs := xs) fun y member => each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- The voting source of a held block reads, at an epoch no later than the current one. -/
theorem ForwardReachable.getVotingSource_le {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- The store reads its current epoch `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    {block : ForkedBeaconBlock preset}
    -- The store holds a block at `root`.
    (found : store.blocks[root]? = some block) :
    -- The voting source of that block reads, and its epoch is no later than `epoch`.
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold fork := (reachable.ordered sound).2
  -- A held state's justification, pulled up or not, is no later than its epoch.
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some ⟨fork, state⟩ →
        processJustificationAndFinalization config state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := block_ok_iff.mpr found
  unfold getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨same, anchorHeld⟩ |
      ⟨state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨_, atFork⟩ := reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents (atFork ▸ found)
    simp only [forkedBlockState_ok_iff.mpr stateFound, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

/-- The viable nodes of a store can be computed when its justified block is held.

Its chains must be well formed, and its orphans must sit at or below the finalized epoch start.

The voting source of each held block must be no later than the current epoch. -/
theorem getFilteredNodeTree_exists_of_bounds
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow) {epoch : Epoch} {boundary : Slot}
    -- The store reads its current epoch `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- The current epoch leaves room for the voting source's two epochs of grace.
    (room : epoch.toNat + 2 < 2 ^ 64)
    -- The first slot of the finalized epoch is `boundary`.
    (boundaryOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary)
    -- Each held block with an unknown parent sits at or below that slot.
    (orphansLow : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ boundary)
    -- The voting source of each held block reads, and is no later than the current epoch.
    (sources : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block →
      ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch)
    -- The store holds its justified block.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- The filtered tree of the store can be computed.
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  -- Each held node computes its viable nodes, by descent on the rank.
  suffices held : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config fork node = .ok nodes by
    obtain ⟨block, found⟩ := justifiedHeld
    exact held _ block found
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ := getNodeChildren_held lower found
  rw [filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · -- A leaf reads its checkpoint block at the finalized epoch and its voting source.
    obtain ⟨ancestor, walk⟩ := getAncestor_ok_of_orphans_le (fork := fork) lower orphansLow
      (node := ⟨node.root, .pending⟩) found
    obtain ⟨source, sourceOk, sourceLe⟩ := sources _ _ found
    have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
      have := UInt64.le_iff_toNat_le.mp sourceLe
      simp only [UInt64.reduceToNat]
      omega)
    have checkpointOk : store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch =
        .ok ancestor.root := by
      simp [getCheckpointBlock, boundaryOk, walk, Except.mapError, bind, Except.bind, pure,
        Except.pure]
    have viable : ∃ viable, store.isViableLeaf config fork node = .ok viable := by
      unfold isViableLeaf
      simp only [epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨viable, viableOk⟩ := viable
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held, above its parent, so it ranks lower and recurses.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config fork child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

/-- A store that the handlers build reads its current epoch and its finalized epoch start.

The current epoch leaves room for two more, and each orphan sits at or below that start. -/
theorem ForwardReachable.orphans_le_finalizedStart {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The slot of the anchor block is the first slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The epoch of the latest 64-bit time plus two fits in 64 bits.
    (epochRoom : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) + 2 <
      2 ^ 64) :
    -- The store reads its current epoch `epoch`, which leaves room for two more.
    ∃ epoch boundary, store.getCurrentStoreEpoch config = .ok epoch ∧
      epoch.toNat + 2 < 2 ^ 64 ∧
      -- The first slot of the finalized epoch is `boundary`.
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary ∧
      -- Each held block with an unknown parent sits at or below that slot.
      ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
        store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
        orphan.slot ≤ boundary := by
  have reachable := forward.reachable
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The current epoch leaves room for two more epochs, as the latest time fits in 64 bits.
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  -- The finalized epoch is between the anchor's epoch and the current one.
  have finalLe : store.finalizedCheckpoint.epoch ≤ computeEpochAtSlot preset current :=
    UInt64.le_trans (reachable.finalized_le_justified sound)
      (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1
  have anchorLe : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
    rcases UInt64.le_total store.finalizedCheckpoint.epoch (getCurrentEpoch anchorState) with
      le | le
    · exact UInt64.le_of_eq (reachable.finalized_eq_anchor_of_epoch_le le).1.symm
    · exact le
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have fits : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      have le := UInt64.le_iff_toNat_le.mp finalLe
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      have := current.toNat_lt
      calc _ ≤ (computeEpochAtSlot preset current).toNat * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ le
        _ < 2 ^ 64 := by rw [epochNat]; omega
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt fits⟩
  -- The anchor block, the lowest held block, sits at an epoch start at or below that boundary.
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp anchorLe)
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  exact ⟨_, boundary, epochOk, by omega, boundaryOk, fun _ _ found orphan =>
    UInt64.le_trans (reachable.orphans_le anchorSlot found orphan anchorFound) aboveAnchor⟩

/-- The viable nodes of a store that the handlers build can be computed. -/
theorem ForwardReachable.getFilteredNodeTree_exists {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The slot of the anchor block is the first slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The epoch of the latest 64-bit time plus two fits in 64 bits.
    (epochRoom : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) + 2 <
      2 ^ 64)
    -- The store holds its justified block.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- The filtered tree of the store can be computed.
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  obtain ⟨epoch, boundary, epochOk, room, boundaryOk, orphansLow⟩ :=
    forward.orphans_le_finalizedStart sound slots anchorSlot anchorBoundary epochRoom
  exact getFilteredNodeTree_exists_of_bounds (forward.reachable.parentsBelow anchorSlot unknown)
    epochOk room boundaryOk orphansLow
    (fun _ _ found => forward.getVotingSource_le sound slots anchorSlot epochOk found)
    justifiedHeld

/-! ## Before Gloas: exactly when the head is computed -/

/-- A walk that ends at a slot also ends at any higher slot. -/
private theorem getAncestor_ok_of_le {node reached : ForkChoiceNode} {low high : Slot}
    (le : low ≤ high) (walk : store.getAncestor fork node low = .ok reached) :
    ∃ above, store.getAncestor fork node high = .ok above := by
  induction walk using getAncestor_ok_induction with
  | stop node block found atMost =>
    exact ⟨node, getAncestor_of_le found (UInt64.le_trans atMost le)⟩
  | step node ancestor block parent found above parentFound lower walk ih =>
    by_cases stop : block.slot ≤ high
    · exact ⟨node, getAncestor_of_le found stop⟩
    · rw [getAncestor_step found stop parentFound lower]
      exact ih

/-- Before Gloas, an ancestry test that returns at a parent block returns at its child. -/
private theorem isAncestor_child_of_ok
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {node : ForkChoiceNode}
    {root : Root} {block parent : ForkedBeaconBlock preset}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) {up : Bool}
    -- The ancestry check succeeds at the parent block.
    (check : store.isAncestor fork node { root := block.parentRoot } = .ok up) :
    -- The ancestry test returns at the child.
    ∃ down, store.isAncestor fork node { root } = .ok down ∧
      -- A node that descends from the child descends from the parent.
      (down = true → up = true) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have saved := check
  simp only [isAncestor, block_ok_iff.mpr parentFound, bind, Except.bind] at check
  cases walk : store.getAncestor fork node parent.slot with
  | error e => simp [walk] at check
  | ok reached =>
    obtain ⟨above, walked⟩ := getAncestor_ok_of_le (UInt64.le_of_lt lower) walk
    have value : store.isAncestor fork node { root } = .ok (above == { root }) := by
      simp [isAncestor, block_ok_iff.mpr found, walked, later, bind, Except.bind, pure,
        Except.pure]
    refine ⟨_, value, fun yes => ?_⟩
    rw [yes] at value
    have both := isAncestor_trans found parentFound value
      (isAncestor_pending_parent_of_slot_lt (node := { root }) found parentFound lower)
    rw [saved] at both
    exact Except.ok.inj both

/-- Before Gloas, the vote sum of a child succeeds when its parent's does, and is no larger. -/
private theorem foldlM_score_child
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {root : Root}
    {block parent : ForkedBeaconBlock preset}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) :
    -- The sum at the parent succeeds, from a start at least the child's.
    ∀ (groups : List (ForkChoiceNode × Nat)) (small large total : Nat), small ≤ large →
      groups.foldlM (init := large) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor fork supported { root := block.parentRoot } then
          return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok total →
      -- The sum at the child succeeds, and it is no larger.
      ∃ below, groups.foldlM (init := small) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor fork supported { root } then return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok below ∧
        below ≤ total
  | [], small, large, total, le, run => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run ⊢
    exact ⟨small, rfl, run ▸ le⟩
  | (supported, weight) :: rest, small, large, total, le, run => by
    rw [List.foldlM_cons] at run
    cases up : store.isAncestor fork supported { root := block.parentRoot } with
    | error e => simp [up, bind, Except.bind] at run
    | ok u =>
      obtain ⟨d, down, only⟩ := isAncestor_child_of_ok before found parentFound lower up
      rw [List.foldlM_cons]
      cases d with
      | false =>
        cases u <;> simp only [up, down, bind, Except.bind, pure, Except.pure, ↓reduceIte,
          Bool.false_eq_true] at run ⊢
        · exact foldlM_score_child before found parentFound lower rest small large total le run
        · exact foldlM_score_child before found parentFound lower rest small _ total (by omega) run
      | true =>
        obtain rfl := only rfl
        simp only [up, down, bind, Except.bind, pure, Except.pure, ↓reduceIte] at run ⊢
        exact foldlM_score_child before found parentFound lower rest _ _ total (by omega) run

/-- A tally gives its votes exactly when its sum returns, it holds no failure and the sum fits. -/
private theorem scoreFromTally_ok_iff {tally : VoteTally} {node : ForkChoiceNode} {votes : Gwei} :
    store.scoreFromTally fork tally node = .ok votes ↔
      ∃ total, tally.groups.foldlM (init := 0) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor fork supported node then return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok total ∧
        tally.failure = none ∧ total < 2 ^ 64 ∧ votes = total.toUInt64 := by
  unfold scoreFromTally
  rw [bind_ok_iff]
  refine exists_congr fun total => and_congr_right fun _ => ?_
  cases tally.failure with
  | some e => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | none =>
    by_cases big : 2 ^ 64 ≤ total
    · have bigNat : (18446744073709551616 : Nat) ≤ total := big
      have notLt : ¬ total < 18446744073709551616 := Nat.not_lt.mpr bigNat
      simp [bigNat, notLt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · have bigNat : ¬ (18446744073709551616 : Nat) ≤ total := big
      have small : total < 18446744073709551616 := Nat.lt_of_not_le bigNat
      simp [bigNat, small, pure, Except.pure, eq_comm]

/-- Before Gloas, the votes of a child are read when its parent's are, and are no more. -/
private theorem scoreFromTally_child_of_ok (before : fork < .glamsterdam) {root : Root}
    {tally : VoteTally} {block parent : ForkedBeaconBlock preset}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) {votes : Gwei}
    (score : store.scoreFromTally fork tally { root := block.parentRoot } = .ok votes) :
    ∃ fewer, store.scoreFromTally fork tally { root } = .ok fewer ∧ fewer ≤ votes := by
  obtain ⟨total, run, clean, fits, rfl⟩ := scoreFromTally_ok_iff.mp score
  obtain ⟨below, ran, le⟩ :=
    foldlM_score_child before found parentFound lower tally.groups 0 0 total (Nat.le_refl _) run
  refine ⟨below.toUInt64, scoreFromTally_ok_iff.mpr ⟨below, ran, clean, by omega, rfl⟩, ?_⟩
  rw [UInt64.le_iff_toNat_le]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt fits]
  exact le

/-- Before Gloas, a node has a weight exactly when its votes are read and any boost fits. -/
theorem getWeight_ok_iff_of_lt_gloas
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode} :
    -- The node has a weight exactly when the tally is computed as some `t`, and:
    (∃ w, store.getWeight config fork tally node = .ok w) ↔
      ∃ t votes, tally = .ok t ∧
        -- The votes for the node are read from `t`.
        store.scoreFromTally fork t node = .ok votes ∧
        -- With a boosted block, the test of whether that block descends from the node returns.
        (store.proposerBoostRoot ≠ Vector.replicate 32 0 →
          ∃ d, store.isAncestor fork { root := store.proposerBoostRoot } node = .ok d ∧
            -- When it does, the boost is read and its sum with the votes fits 64 bits.
            (d = true → ∃ s, store.getProposerScore config = .ok s ∧
              votes.toNat + s.toNat < 2 ^ 64)) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold getWeight
  simp only [later, ↓reduceIte, bind, Except.bind, pure, Except.pure, Bool.false_eq_true]
  cases tally with
  | error e => simp
  | ok t =>
  cases score : store.scoreFromTally fork t node with
  | error e => simp [score]
  | ok votes =>
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · simp [score, zero]
  cases check : store.isAncestor fork { root := store.proposerBoostRoot } node with
  | error e => simp [score, zero]
  | ok d =>
  cases d with
  | false =>
    have small : votes.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
      have := votes.toNat_lt
      simpa using this
    simp [score, zero, Uint64.addChecked_of_lt small, Except.mapError]
  | true =>
    cases boost : store.getProposerScore config with
    | error e => simp [score, zero]
    | ok s =>
      by_cases fits : votes.toNat + s.toNat < 2 ^ 64
      · have fitsNat : votes.toNat + s.toNat < 18446744073709551616 := fits
        simp [score, zero, Uint64.addChecked_of_lt fits, Except.mapError, fitsNat]
      · have fitsNat : ¬ votes.toNat + s.toNat < 18446744073709551616 := fits
        have wraps : Uint64.addChecked votes s = .error .overflow :=
          Uint64.addChecked_error_iff.mpr ⟨rfl, Nat.le_of_not_lt fits⟩
        simp [score, zero, wraps, Except.mapError, fitsNat]

/-- Before Gloas, a child has a weight when its parent has one. -/
private theorem getWeight_child_of_ok (before : fork < .glamsterdam) {root : Root}
    {tally : Except ForkChoiceError VoteTally} {block parent : ForkedBeaconBlock preset}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot)
    (weighs : ∃ w, store.getWeight config fork tally { root := block.parentRoot } = .ok w) :
    ∃ w, store.getWeight config fork tally { root } = .ok w := by
  rw [getWeight_ok_iff_of_lt_gloas before] at weighs ⊢
  obtain ⟨t, votes, tallied, score, boosted⟩ := weighs
  obtain ⟨fewer, scored, le⟩ := scoreFromTally_child_of_ok before found parentFound lower score
  refine ⟨t, fewer, tallied, scored, fun ne => ?_⟩
  obtain ⟨u, up, enough⟩ := boosted ne
  obtain ⟨d, down, only⟩ := isAncestor_child_of_ok before found parentFound lower up
  refine ⟨d, down, fun yes => ?_⟩
  obtain ⟨s, boost, fits⟩ := enough (only yes)
  have := UInt64.le_iff_toNat_le.mp le
  exact ⟨s, boost, by omega⟩

/-- A child that ranks below its parent sits at a later slot. -/
private theorem slot_lt_of_nodeRank_lt {root : Root} {block parent : ForkedBeaconBlock preset}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (rank : store.nodeRank { root } < store.nodeRank { root := block.parentRoot }) :
    parent.slot < block.slot := by
  simp only [nodeRank, found, parentFound, ↓reduceIte] at rank
  rw [UInt64.lt_iff_toNat_lt]
  have := block.slot.toNat_lt
  have := parent.slot.toNat_lt
  omega

/-- Before Gloas, the walk from a viable pending node that has a weight returns. -/
private theorem getHeadFrom_ok_of_weight (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {start : ForkChoiceNode}
    {nodes : List ForkChoiceNode} (tree : store.filterNodeTree config fork start = .ok nodes) :
    ∀ (head : ForkChoiceNode), head ∈ nodes → head.payloadStatus = .pending →
      (∃ w, store.getWeight config fork tally head = .ok w) →
      ∃ result, store.getHeadFrom config fork tally nodes head = .ok result := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro mem pending weighs
  obtain ⟨root, status⟩ := head
  simp only at pending
  subst pending
  obtain ⟨-, ⟨parent, parentFound⟩, -⟩ := filterNodeTree_mem tree _ mem
  obtain ⟨children, childrenOk⟩ :
      ∃ children, store.getNodeChildren fork { root } = .ok children := by
    simp [getNodeChildren, later, pure, Except.pure]
  have each : ∀ c ∈ children, c.payloadStatus = .pending ∧
      ∃ w, store.getWeight config fork tally c = .ok w := by
    intro c cMem
    obtain ⟨cPending, block, found, up⟩ := (mem_getNodeChildren before childrenOk).mp cMem
    have rank := filterNodeTree_child_rank tree _ mem childrenOk c cMem
    obtain ⟨cRoot, cStatus⟩ := c
    simp only at cPending found up
    subst cPending up
    exact ⟨rfl, getWeight_child_of_ok before found parentFound
      (slot_lt_of_nodeRank_lt found parentFound rank) weighs⟩
  obtain ⟨weighted, weightedOk⟩ : ∃ weighted,
      (children.filter (· ∈ nodes)).mapM (store.weighNode config fork tally) = .ok weighted := by
    refine mapM_exists_ok fun c cMem => ?_
    obtain ⟨w, wOk⟩ := (each c (List.mem_filter.mp cMem).1).2
    exact ⟨{ node := c, weight := w, tiebreaker := 0 }, weighNode_ok_iff.mpr
      ⟨rfl, wOk, by simp [tiebreaker, later, pure, Except.pure]⟩⟩
  have heaviest : store.heaviestChild config fork tally nodes { root } =
      .ok (chooseHeaviest weighted) := by
    simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]
  rw [getHeadFrom, heaviest]
  cases choice : chooseHeaviest weighted with
  | none => exact ⟨{ root }, by simp [bind, Except.bind, pure, Except.pure]⟩
  | some child =>
    obtain ⟨w, tb, kMem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ kMem
    obtain ⟨rfl, -, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
    have rank := filterNodeTree_child_rank tree _ mem childrenOk _ cIn
    simp only [bind, Except.bind, rank, ↓reduceDIte]
    exact ih _ rank (by simpa using cViable) (each _ cIn).1 (each _ cIn).2

/-- Before Gloas, the walk from the start of the tree fails exactly as its first comparison does. -/
private theorem getHeadFrom_error_iff (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {root : Root} {nodes : List ForkChoiceNode}
    (tree : store.filterNodeTree config fork { root } = .ok nodes) {e : ForkChoiceError} :
    store.getHeadFrom config fork tally nodes { root } = .error e ↔
      store.heaviestChild config fork tally nodes { root } = .error e := by
  rw [getHeadFrom]
  cases first : store.heaviestChild config fork tally nodes { root } with
  | error f => simp [bind, Except.bind]
  | ok choice =>
  cases choice with
  | none => simp [bind, Except.bind, pure, Except.pure]
  | some child =>
    have got := first
    simp only [heaviestChild, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at got
    obtain ⟨children, childrenOk, weighted, weightedOk, choice⟩ := got
    obtain ⟨w, tb, kMem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ kMem
    obtain ⟨rfl, weight, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
    have viable : child ∈ nodes := by simpa using cViable
    have rank := filterNodeTree_child_rank tree _ (filterNodeTree_self tree
      (List.ne_nil_of_mem viable)) childrenOk _ cIn
    obtain ⟨result, done⟩ := getHeadFrom_ok_of_weight before tree child viable
      ((mem_getNodeChildren before childrenOk).mp cIn).1 ⟨_, weight⟩
    simp [bind, Except.bind, rank, done]

/-- Before Gloas, the first comparison returns exactly when each viable child weighs. -/
private theorem heaviestChild_ok_iff (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {root : Root} {nodes : List ForkChoiceNode}
    (tree : store.filterNodeTree config fork { root } = .ok nodes) :
    (∃ c, store.heaviestChild config fork tally nodes { root } = .ok c) ↔
      ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
        block.parentRoot = root → ∃ w, store.getWeight config fork tally child = .ok w := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨children, childrenOk⟩ :
      ∃ children, store.getNodeChildren fork { root } = .ok children := by
    simp [getNodeChildren, later, pure, Except.pure]
  constructor
  · rintro ⟨c, run⟩ child viable block found up
    simp only [heaviestChild, bind_ok_iff] at run
    obtain ⟨same, sameOk, weighted, weightedOk, -⟩ := run
    rw [childrenOk, Except.ok.injEq] at sameOk
    subst sameOk
    have pending : child.payloadStatus = .pending := by
      rcases (filterNodeTree_parent before rfl tree child viable).2 with rfl | ⟨pending, -⟩
      · rfl
      · exact pending
    have isChild := (mem_getNodeChildren before childrenOk).mpr ⟨pending, block, found, up⟩
    obtain ⟨weighed, weighedOk⟩ :=
      mapM_ok_of_mem weightedOk child (List.mem_filter.mpr ⟨isChild, by simpa using viable⟩)
    exact ⟨_, (weighNode_ok_iff.mp weighedOk).2.1⟩
  · intro each
    obtain ⟨weighted, weightedOk⟩ : ∃ weighted,
        (children.filter (· ∈ nodes)).mapM (store.weighNode config fork tally) = .ok weighted := by
      refine mapM_exists_ok fun c cMem => ?_
      obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
      obtain ⟨-, block, found, up⟩ := (mem_getNodeChildren before childrenOk).mp cIn
      obtain ⟨w, wOk⟩ := each c (by simpa using cViable) block found up
      exact ⟨{ node := c, weight := w, tiebreaker := 0 }, weighNode_ok_iff.mpr
        ⟨rfl, wOk, by simp [tiebreaker, later, pure, Except.pure]⟩⟩
    exact ⟨chooseHeaviest weighted, by
      simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]⟩

/-- Before Gloas, the head fails exactly when the viable tree or the first comparison fails. -/
theorem getHead_eq_error_iff_of_lt_gloas
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {e : ForkChoiceError} :
    -- The head fails with `e` exactly when the viable tree fails with `e`,
    store.getHead config fork = .error e ↔
      store.getFilteredNodeTree config fork = .error e ∨
      -- Or the tree is built and the first comparison, at the justified block, fails with `e`.
      ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes ∧
        store.heaviestChild config fork (store.justifiedTally fork) nodes
          { root := store.justifiedCheckpoint.root } = .error e := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases tree : store.getFilteredNodeTree config fork with
  | error f =>
    have head : store.getHead config fork = .error f := by
      simp [getHead, tree, bind, Except.bind]
    simp [head]
  | ok nodes =>
    have head : store.getHead config fork =
        store.getHeadFrom config fork (store.justifiedTally fork) nodes
          { root := store.justifiedCheckpoint.root } := by
      simp [getHead, tree, later, bind, Except.bind]
    rw [head, getHeadFrom_error_iff before tree]
    constructor
    · exact fun h => .inr ⟨nodes, rfl, h⟩
    · rintro (h | ⟨same, sameOk, h⟩)
      · cases h
      · cases sameOk
        exact h

/-- Before Gloas, the head is computed exactly when the viable tree and the first weights are. -/
theorem getHead_ok_iff_of_lt_gloas
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) :
    -- The head is computed exactly when the viable tree is computed as some `nodes`,
    (∃ head, store.getHead config fork = .ok head) ↔
      ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes ∧
        -- And each node of `nodes` whose block's parent is the justified block has a weight.
        ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
          block.parentRoot = store.justifiedCheckpoint.root →
          ∃ weight, store.getWeight config fork (store.justifiedTally fork) child = .ok weight := by
  cases tree : store.getFilteredNodeTree config fork with
  | error f =>
    have head : store.getHead config fork = .error f :=
      (getHead_eq_error_iff_of_lt_gloas before).mpr (.inl tree)
    simp [head]
  | ok nodes =>
    simp only [Except.ok.injEq, exists_eq_left']
    rw [← heaviestChild_ok_iff before tree]
    -- The head fails with each error exactly when the first comparison does.
    have fails : ∀ e, store.getHead config fork = .error e ↔ store.heaviestChild config fork
        (store.justifiedTally fork) nodes { root := store.justifiedCheckpoint.root } = .error e :=
      fun e => (getHead_eq_error_iff_of_lt_gloas before).trans (by simp [tree])
    constructor
    · rintro ⟨head, done⟩
      cases first : store.heaviestChild config fork (store.justifiedTally fork) nodes
          { root := store.justifiedCheckpoint.root } with
      | ok c => exact ⟨c, rfl⟩
      | error e => cases done.symm.trans ((fails e).mpr first)
    · rintro ⟨c, first⟩
      cases done : store.getHead config fork with
      | ok head => exact ⟨head, rfl⟩
      | error e => cases first.symm.trans ((fails e).mp done)

/-! ## From Gloas: the payload decisions and the tiebreaker -/

/-- A held block of a forward store sits at or before its current slot, whose next slot fits.

A slot must last more than one millisecond. -/
private theorem nextSlot_of_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    {root : Root} {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ current, store.getCurrentSlot config = .ok current ∧ block.slot ≤ current ∧
      addChecked block.slot 1 = .ok (block.slot + 1) := by
  have long := UInt64.lt_iff_toNat_lt.mp slots
  obtain ⟨current, currentOk, blocksLe, -⟩ :=
    forward.slots_le_current (UInt64.lt_trans (by decide) slots) anchorSlot
  have below := blocksLe root block found
  -- Slots of at least 2 ms leave room for one more slot after the latest one.
  have fits : block.slot.toNat + (1 : UInt64).toNat < 2 ^ 64 :=
    slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp currentOk)
      (UInt64.le_iff_toNat_le.mp below) (two_pow_64_sub_one_div_add_lt long (by decide))
  exact ⟨current, currentOk, below, addChecked_of_lt fits⟩

/-- The decision on the payload of a held node can be computed. -/
private theorem isPreviousSlotPayloadDecision_ok {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot lasts more than one millisecond.
    (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The current slot of the store is computed as `current`.
    ∃ current, store.getCurrentSlot config = .ok current ∧
      -- The checked slot after the slot of the block succeeds.
      addChecked block.slot 1 = .ok (block.slot + 1) ∧
      -- The decision says whether that next slot is `current` and the node is empty or full.
      store.isPreviousSlotPayloadDecision config node = .ok
        ((block.slot + 1 == current) &&
          (node.payloadStatus == .empty || node.payloadStatus == .full)) := by
  obtain ⟨current, currentOk, -, nextOk⟩ := nextSlot_of_held forward anchorSlot slots found
  refine ⟨current, currentOk, nextOk, ?_⟩
  simp [isPreviousSlotPayloadDecision, block_ok_iff.mpr found, nextOk, currentOk, bind,
    Except.bind, pure, Except.pure, Except.mapError]

/-- From Gloas, whether to extend the payload of a held block of the previous slot can be computed.

The votes of the payload committee, the boosted block and its parent are held. -/
private theorem shouldExtendPayload_ok {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) {current : Slot}
    (currentOk : store.getCurrentSlot config = .ok current)
    (previous : addChecked block.slot 1 = .ok current) :
    ∃ extend, store.shouldExtendPayload config fork root = .ok extend := by
  have contains : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]; rfl
  obtain ⟨timely, timelyFound⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadTimelinessVote_isSome contains gloas)
  obtain ⟨available, availableFound⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadDataAvailabilityVote_isSome contains gloas)
  have timelyRead : ptcVotes store.payloadTimelinessVote root = .ok timely := by
    simp [ptcVotes, timelyFound, pure, Except.pure]
  have availableRead :
      ptcVotes store.payloadDataAvailabilityVote root = .ok available := by
    simp [ptcVotes, availableFound, pure, Except.pure]
  have timelyOk : ∀ b, ∃ v, store.payloadTimeliness root b = .ok v := by
    intro b
    unfold payloadTimeliness
    rw [timelyRead]
    by_cases verified : store.isPayloadVerified root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  have availableOk : ∀ b, ∃ v, store.payloadDataAvailability root b = .ok v := by
    intro b
    unfold payloadDataAvailability
    rw [availableRead]
    by_cases verified : store.isPayloadVerified root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  obtain ⟨t, tOk⟩ := timelyOk true
  obtain ⟨a, aOk⟩ := availableOk true
  -- The boosted block and its parent are held.
  have boosted : store.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ boostBlock,
      store.block store.proposerBoostRoot = .ok boostBlock ∧
        ∃ parent, store.block boostBlock.parentRoot = .ok parent := by
    rcases reachable.boostHeld with zero | ⟨boostBlock, parent, held, parentHeld⟩
    · exact .inl zero
    · exact .inr ⟨boostBlock, block_ok_iff.mpr held, parent, block_ok_iff.mpr parentHeld⟩
  unfold shouldExtendPayload
  simp only [block_ok_iff.mpr found, previous, currentOk, Except.mapError, bind, Except.bind,
    ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases verified : store.isPayloadVerified root = true
  · simp only [verified, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have tail : ∃ extend, (do
        let payloadIsTimely ← store.payloadTimeliness root true
        let payloadDataIsAvailable ← store.payloadDataAvailability root true
        if payloadIsTimely && payloadDataIsAvailable then return true
        if store.proposerBoostRoot = Vector.replicate 32 0 then return true
        let proposerBlock ← store.block store.proposerBoostRoot
        if proposerBlock.parentRoot ≠ root then return true
        store.isParentNodeFull fork proposerBlock : Except ForkChoiceError Bool) = .ok extend := by
      simp only [tOk, aOk, bind, Except.bind]
      split
      · exact ⟨_, rfl⟩
      rcases boosted with zero | ⟨boostBlock, boostOk, parent, parentOk⟩
      · simp [zero, pure, Except.pure]
      split
      · exact ⟨_, rfl⟩
      simp only [boostOk]
      split
      · exact ⟨_, rfl⟩
      exact ⟨parentPayloadStatus fork boostBlock parent == .full, by
        simp [isParentNodeFull, getParentPayloadStatus, parentOk, bind, Except.bind, pure,
          Except.pure]⟩
    exact tail
  · simp [verified, pure, Except.pure]

/-- From Gloas, the payload-status tiebreaker of a held node can be computed. -/
private theorem tiebreaker_exists_of_gloas {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : ForkedBeaconBlock preset}
    (found : store.blocks[node.root]? = some block) :
    ∃ t, store.tiebreaker config fork node = .ok t := by
  obtain ⟨current, currentOk, nextOk, decided⟩ :=
    isPreviousSlotPayloadDecision_ok forward anchorSlot slots found
  simp only [tiebreaker, gloas, ↓reduceIte, getPayloadStatusTiebreaker, decided, bind,
    Except.bind]
  split
  · rename_i decision
    split
    · exact ⟨_, rfl⟩
    have same : block.slot + 1 = current := by
      simp only [Bool.and_eq_true, beq_iff_eq] at decision
      exact decision.1
    obtain ⟨extend, extendOk⟩ := shouldExtendPayload_ok gloas forward.reachable found currentOk
      (same ▸ nextOk)
    simp only [extendOk]
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## The weak-head test -/

variable (store) in
/-- Every set of validators active in a state or known to equivocate weighs at most a cap there.

The store says which validators are known to equivocate.

The weak-head test adds such weights: the votes for a block and the equivocators of its committees.
-/
def HeadWeightAtMost (cap : ℕ) (state : BeaconState preset fork) : Prop :=
  ∀ T : Finset ValidatorIndex, (∀ v ∈ T,
      v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∨
        v ∈ store.equivocatingIndices) →
    stake (fun v => balanceAt state v.toNat) T ≤ cap

variable (store) in
/-- A cap on the effective balances of a whole registry caps each weight of the weak-head test.

Any set of validators weighs at most the sum of the registry's effective balances. -/
theorem headWeightAtMost_of_effectiveBalanceSum_le {cap : ℕ} {state : BeaconState preset fork}
    (supply : effectiveBalanceSum state ≤ cap) : store.HeadWeightAtMost cap state := by
  intro T _
  refine le_trans ?_ supply
  have whole : stake (balanceAt state) (Finset.range state.validators.data.size) =
      effectiveBalanceSum state := by
    rw [effectiveBalanceSum_eq_sum_range, stake, ← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext
    simp
  rw [← whole]
  unfold stake
  rw [← Finset.sum_image (f := balanceAt state) (g := UInt64.toNat)
    (fun a _ b _ same => UInt64.toNat_inj.mp same)]
  -- A position outside the registry weighs nothing.
  refine Finset.sum_le_sum_of_ne_zero fun n _ nonzero => Finset.mem_range.mpr ?_
  refine Nat.lt_of_not_le fun outside => nonzero ?_
  simp [balanceAt, Array.getElem?_eq_none outside]

/-- The equivocator weight of distinct validators is the stake of the equivocators among them. -/
theorem equivocatorWeight_eq_stake (equivocators : List ValidatorIndex)
    (state : BeaconState preset fork) {validators : List ValidatorIndex}
    (distinct : validators.Nodup) :
    equivocatorWeight equivocators state validators = stake (fun v => balanceAt state v.toNat)
      (validators.filter equivocators.contains).toFinset := by
  rw [stake, List.sum_toFinset _ (distinct.filter _)]
  unfold equivocatorWeight
  generalize validators.filter equivocators.contains = members
  induction members with
  | nil => rfl
  | cons v rest ih =>
    cases found : state.validators.data[v.toNat]? <;>
      simp_all [balanceAt]

/-- The weak-head test of a held block can be computed. -/
private theorem isHeadWeak_exists {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The head reads must fit.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store fork)
    -- The active stake of that state must be at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that too.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state, at its epoch, is in the justified registry.
    (registered : ActiveEquivocatorsRegistered store state) {root : Root}
    {block : ForkedBeaconBlock preset}
    -- The store holds the block `block` at the root `root`.
    (found : store.blocks[root]? = some block) :
    -- The weak-head test of that block can be computed.
    ∃ weak, store.isHeadWeak config fork root = .ok weak := by
  have justifiedFound := checkpointState_ok_iff.mp stateOk
  obtain ⟨value, atFork⟩ := forward.reachable.block_of_fork found
  obtain ⟨headState, headFound, -, -⟩ :=
    forward.reachable.blockStatesFromParents (atFork ▸ found)
  have headWithin := held root headState headFound
  -- The reorg threshold is the proposer score of a config whose boost is that threshold.
  obtain ⟨threshold, thresholdOk⟩ := computeProposerScore_exists
    (config := { config with PROPOSER_SCORE_BOOST := config.REORG_HEAD_WEIGHT_THRESHOLD })
    ⟨by decide, weights.reorg⟩ fit.positive within bounded
  obtain ⟨votes, votesOk, -, votesEq⟩ := getAttestationScore_exists (config := config) forward
    anchorSlot unknown (node := ⟨root, .pending⟩) found within (by omega)
  -- The committees of the block's slot read from its state, whose epoch is not past the clock.
  obtain ⟨current, currentOk, slotLe, -⟩ := nextSlot_of_held forward anchorSlot weights.slots found
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have seedRoom : (computeEpochAtSlot preset block.slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    have slotNat := UInt64.le_iff_toNat_le.mp slotLe
    have epochLe : (computeEpochAtSlot preset block.slot).toNat ≤
        (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
      rw [computeEpochAtSlot, UInt64.toNat_div, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    have := fit.seeds
    omega
  have committeeRoom := fit.committeeRoom (fork := fork) headWithin
  obtain ⟨committees, mapped⟩ := mapM_exists_ok (xs := List.range
      (getCommitteeCountPerSlot config headState (computeEpochAtSlot preset block.slot)).toNat)
    (f := fun index => getBeaconCommittee config headState block.slot index.toUInt64)
      fun i mem => by
      have lt := List.mem_range.mp mem
      refine getBeaconCommittee_exists fit.valid seedRoom fit.lookahead
        (Nat.le_trans headWithin fit.registry) fit.rounds committeeRoom fit.positive
          (Base.Uint64.toUInt64_lt_of_lt lt)
  -- Each equivocating member is active in the block's state, so the justified state holds it.
  have known : ∀ v ∈ committees.flatMap Array.toList,
      store.equivocatingIndices.contains v = true → state.validators.data[v.toNat]?.isSome := by
    intro v mem equivocates
    obtain ⟨c, cMem, vIn⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, -, cOk⟩ := mapM_ok_mem mapped c cMem
    obtain ⟨validator, vFound, active⟩ := (mem_getActiveValidatorIndices headWithin).mp
      (mem_getActiveValidatorIndices_of_getBeaconCommittee cOk (Array.mem_toList_iff.mp vIn))
    have lt := registered root block headState found headFound v (List.elem_iff.mp equivocates)
      validator vFound active
    simp [lt]
  -- The votes leave out the equivocators, and the members are distinct, so the sum is a stake.
  have distinct := getBeaconCommittees_nodup headWithin
    (committeeCount_fits fit.valid (computeEpochAtSlot preset block.slot) committeeRoom).2 mapped
  set members := (committees.flatMap Array.toList).filter store.equivocatingIndices.contains
  have weightEq : equivocatorWeight store.equivocatingIndices state
      (committees.flatMap Array.toList) =
        stake (fun v => balanceAt state v.toNat) members.toFinset :=
    equivocatorWeight_eq_stake _ _ distinct
  have apart : Disjoint (store.supportersOf fork state ⟨root, .pending⟩) members.toFinset := by
    rw [Finset.disjoint_left]
    intro v supporter equivocator
    simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at supporter
    obtain ⟨⟨index, gwei⟩, ⟨-, counts⟩, rfl⟩ := supporter
    have contained := (List.mem_filter.mp (List.mem_toFinset.mp equivocator)).2
    simp only [voteCountsFor] at counts
    split at counts <;> simp_all
  have sumLe : votes.toNat + equivocatorWeight store.equivocatingIndices state
      (committees.flatMap Array.toList) ≤ 2 * 10 ^ 17 := by
    rw [votesEq, weightEq, stake, stake, ← Finset.sum_union apart]
    -- Each supporter is active, and each counted member is a known equivocator.
    refine heads _ fun v member => ?_
    rcases Finset.mem_union.mp member with supporter | equivocator
    · left
      obtain ⟨validator, atIndex, active⟩ := isActiveAt_eq_true_iff.mp
        (isActiveAt_of_mem_supportersOf within.indexable supporter)
      exact List.mem_toFinset.mpr ((mem_getActiveValidatorIndices within).mpr
        ⟨validator, atIndex, active⟩)
    · exact .inr (List.elem_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp equivocator)).2)
  exact ⟨_, isHeadWeak_ok_iff.mpr ⟨⟨fork, state⟩, threshold, ⟨fork, headState⟩, block, votes,
    committees,
    justifiedFound, thresholdOk, headFound, found, votesOk, mapped, known,
        by dsimp only; omega, rfl⟩⟩

/-! ## From Gloas: the weight of a held node -/

/-- From Gloas, whether the boost applies can be computed, under the premises of the weak-head test.
-/
private theorem shouldApplyProposerBoost_exists {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- Slots last over 1 ms, and the reorg threshold of a stake up to `2 * 10^17` Gwei fits 64 bits.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state has its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held block state has its registry within the limit.
    (held : HeldRegistriesWithinLimit store fork)
    -- The active stake of that state is at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of validators active in that state or known to equivocate weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- Each equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- Whether the boost applies is computed without error.
    ∃ apply, store.shouldApplyProposerBoost config fork = .ok apply := by
  rcases forward.reachable.boostHeld with zero | ⟨block, parent, found, parentFound⟩
  · exact ⟨false, shouldApplyProposerBoost_of_zero zero⟩
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨false, shouldApplyProposerBoost_of_zero zero⟩
  -- The slot after each held block fits in 64 bits.
  have nextFits : ∀ (root : Root) (other : ForkedBeaconBlock preset),
      store.blocks[root]? = some other → other.slot.toNat + 1 < 2 ^ 64 := by
    intro root other otherFound
    obtain ⟨-, -, -, nextOk⟩ := nextSlot_of_held forward anchorSlot weights.slots otherFound
    exact (Uint64.addChecked_ok_iff.mp nextOk).1
  have fits := nextFits _ parent parentFound
  -- The boost asks whether the parent of the boosted block is weak.
  --
  -- It asks only when that parent is from the slot just before the boosted block.
  by_cases old : parent.slot.toNat + 1 < block.slot.toNat
  · exact ⟨true, shouldApplyProposerBoost_of_old_parent zero found parentFound old⟩
  -- That test adds the equivocators of the parent's committees to its votes.
  --
  -- So the justified state must cap each set of validators active or known to equivocate.
  --
  -- It must also hold each equivocator active in a held block's state, at that block's epoch.
  --
  -- Each held state must have its registry within the limit, so that its committees can be read.
  obtain ⟨weak, weakOk⟩ := isHeadWeak_exists forward anchorSlot unknown fit weights stateOk within
    held bounded heads registered parentFound
  cases weak
  · exact ⟨true, shouldApplyProposerBoost_of_not_weak zero found parentFound
      (by omega) fits weakOk⟩
  -- After a weak parent, every held block has its timeliness for the payload committee.
  classical
  refine ⟨decide (∀ (root : Root) (other : ForkedBeaconBlock preset),
      store.blocks[root]? = some other → store.ptcTimeliness[root]? = some true →
      other.proposerIndex = parent.proposerIndex →
      other.slot.toNat + 1 = block.slot.toNat → root = block.parentRoot),
    shouldApplyProposerBoost_eq_ok_iff.mpr (.inr ⟨zero, block, parent, found,
      parentFound, fits, .inr ⟨by omega, .inr ⟨weakOk, fun root other otherFound => ?_,
        decide_eq_true_iff⟩⟩⟩)⟩
  have contains : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, otherFound]
    rfl
  obtain ⟨timely, timelyFound⟩ :=
    Option.isSome_iff_exists.mp (forward.reachable.ptcTimeliness_isSome contains gloas)
  exact ⟨timely, timelyFound, fun _ _ => nextFits root other otherFound⟩

/-- From Gloas, under the premises of the weak-head test, a held node's weight can be computed. -/
theorem getWeight_exists_of_gloas {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store fork)
    -- Each set of active or known equivocating validators of that state weighs at most the cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) {node : ForkChoiceNode}
    {block : ForkedBeaconBlock preset}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config fork (store.justifiedTally fork) node = .ok weight := by
  -- The active stake is one of the weights that the head bounds.
  have bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17 :=
    heads _ fun _ active => .inl active
  obtain ⟨_, _, _, decided⟩ :=
    isPreviousSlotPayloadDecision_ok forward anchorSlot weights.slots found
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists (config := config) forward
    anchorSlot unknown found within (by omega)
  have scoreOk : store.scoreFromTally fork (store.tallyVotes fork state) node = .ok votes := votesOk
  obtain ⟨apply, applyOk⟩ := shouldApplyProposerBoost_exists gloas forward anchorSlot unknown fit
    weights stateOk within held bounded heads registered
  obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists fits fit.positive within bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  rw [justifiedTally_of_state fork stateOk]
  simp only [getWeight, gloas, ↓reduceIte, decided, scoreOk, applyOk, bind,
    Except.bind]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  -- The boost applies only to a boosted block, which the store holds.
  rcases forward.reachable.boostHeld with zero | ⟨boostBlock, -, boostFound, -⟩
  · rw [shouldApplyProposerBoost_of_zero zero, Except.ok.injEq] at applyOk
    subst applyOk
    simp_all
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le (fork := fork)
    (forward.reachable.parentsBelow anchorSlot unknown) found
    (fun _ _ f orphan => forward.reachable.orphans_le anchorSlot f orphan found)
    (start := ⟨_, .pending⟩) boostFound
  cases d
  · exact ⟨votes + 0, by simp [dOk, pure, Except.pure, Except.mapError,
      addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]⟩
  · exact ⟨votes + proposer, by simp [dOk, getOk, Except.mapError, addChecked_of_lt sumLt]⟩

/-- From Gloas, the head of a store that the handlers build can be computed. -/
theorem getHead_exists_of_gloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the store from the anchor, and no tick sets the time back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block must name no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config fork = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- That state must have its registry within the limit.
    -- Each held state must have its registry within the limit too.
    (within : state.RegistryWithinLimit) (held : HeldRegistriesWithinLimit store fork)
    -- Any set of that state's active or known equivocators weighs at most the cap, its actives too.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state, at its epoch, is in the justified registry.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config fork = .ok head := by
  cases nodes with
  | nil => exact ⟨_, getHead_of_empty gloas tree⟩
  | cons first rest =>
  -- A tree that is not empty is walked from the justified node, with every weight and tiebreaker.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := first :: rest)
    (forward.reachable.parentsBelow anchorSlot unknown)
    (fun _ _ f => getWeight_exists_of_gloas gloas forward anchorSlot unknown fit fits weights
      stateOk within held heads registered f)
    (fun _ _ f => tiebreaker_exists_of_gloas gloas forward anchorSlot weights.slots f) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, headOk, bind, Except.bind]⟩

end Store

end EthLib.Consensus
