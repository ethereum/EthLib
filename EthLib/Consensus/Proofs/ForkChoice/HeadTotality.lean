module

public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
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
import EthLib.Consensus.Proofs.ForkChoice.HeadFailure
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: the head of the fork choice can be computed

The head of a store that the handlers build can be computed, before and from Gloas.

Before Gloas, it also states exactly when the head of any store is computed.

From Gloas, it also states exactly when the head is computed after invalid payload removals.

Those removals start from a store that the handlers build, with no other handler between them.

Before Gloas, it also states exactly when the head is computed on runs with invalid payload removals.

Those removals may fall between any handler steps, and no tick needs to move the clock forward.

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
def ActiveEquivocatorsRegistered (store : Store preset fork) (state : BeaconState preset fork) :
    Prop :=
  ∀ (root : Root) (block : BeaconBlock preset fork) (held : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some held →
    ∀ i ∈ store.equivocatingIndices, ∀ validator : Validator,
      held.validators.data[i.toNat]? = some validator →
      isActiveValidator validator (computeEpochAtSlot preset block.slot) →
      i.toNat < state.validators.data.size

namespace Store

variable {config : Config} {store : Store preset fork}

/-- The block and vote facts needed to weigh a node. -/
private structure VoteReads (store : Store preset fork) : Prop where
  /-- Each held block's parent, if held, is at a lower slot. -/
  lower : store.ParentsBelow
  /-- A held block without a held parent is at or below every held block. -/
  orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot
  /-- Each latest vote names a held block. -/
  votes : ∀ {v : ValidatorIndex} {message : LatestMessage fork},
    store.latestMessages[v]? = some message → ∃ block, store.blocks[message.root]? = some block

/-- A forward store has the block and vote facts needed to weigh a node. -/
private theorem ForwardReachable.voteReads
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) : VoteReads store := by
  refine ⟨forward.reachable.parentsBelow anchorSlot unknown,
    fun _ _ _ _ f orphan other => forward.reachable.orphans_le anchorSlot f orphan other, ?_⟩
  intro v message latest
  obtain ⟨attestation, rfl, origin⟩ := forward.votesHaveOrigins latest
  obtain ⟨block, found, -⟩ := origin.voted
  exact ⟨block, found⟩

/-- The votes for a held node can be read from any state of small enough stake. -/
private theorem getAttestationScore_exists (reads : VoteReads store)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block) {state : BeaconState preset fork}
    -- The registry of the state is within its limit.
    (within : state.RegistryWithinLimit)
    -- The active stake of the state is less than `2^64`.
    (small : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset < 2 ^ 64) :
    -- The score of the node from the state is computed as `score`.
    ∃ score, store.getAttestationScore node state = .ok score ∧
      -- The score is at most the active stake of the state.
      score.toNat ≤ stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∧
      -- The score is the stake of the supporters of the node.
      score.toNat = stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) := by
  -- Each counted vote names a held block, so its check can be computed.
  have checked : ∀ entry ∈ unslashedActiveBalances state, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ d, (store.getSupportedNode message >>= (store.isAncestor · node)) = .ok d := by
    intro entry _ message latest _
    obtain ⟨voted, votedFound⟩ := reads.votes latest
    obtain ⟨supported, supportedOk⟩ := getSupportedNode_exists (store := store)
      (message := message) votedFound
    obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le reads.lower found
      (fun _ _ f orphan => reads.orphansLe _ _ _ _ f orphan found)
      (start := supported) (by rw [getSupportedNode_root supportedOk]; exact votedFound)
    exact ⟨d, by rw [supportedOk]; exact dOk⟩
  -- The counted balances are the stake of the supporters, all of them active.
  have bound : ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum ≤
      stake (fun v => balanceAt state v.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
    rw [← stake_supportersOf_eq_sum within.indexable]
    exact stake_mono fun v member => List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_isActiveAt
        (isActiveAt_of_mem_supportersOf within.indexable member))
  rw [store.getAttestationScore_eq_of_checked checked]
  dsimp only
  have fits : ¬ 2 ^ 64 ≤ ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by omega
  simp only [fits, ↓reduceIte]
  have scoreEq := UInt64.toNat_ofNat_of_lt' (n := ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum)
    (by simp only [UInt64.size]; omega)
  exact ⟨_, rfl, by rw [scoreEq]; exact bound,
    by rw [scoreEq, stake_supportersOf_eq_sum within.indexable]⟩

/-- The walk from a held node can be computed when every held node weighs and has a tiebreaker. -/
private theorem getHeadFrom_exists
    -- Each known block whose parent is known sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    -- The weight of every held node can be computed.
    (weighs : ∀ (n : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[n.root]? = some block → ∃ w, store.getWeight config tally n = .ok w)
    -- The tiebreaker of every held node can be computed.
    (breaks : ∀ (n : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[n.root]? = some block → ∃ t, store.tiebreaker config n = .ok t) :
    -- Take a node `head` whose block the store holds.
    ∀ (head : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[head.root]? = some block →
      -- The walk from that node succeeds.
      ∃ result, store.getHeadFrom config tally nodes head = .ok result := by
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro block found
  obtain ⟨children, childrenOk, held⟩ := getNodeChildren_held lower found
  -- Every child among the nodes weighs.
  obtain ⟨weighted, weightedOk⟩ :
      ∃ weighted, (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) =
        .ok weighted := by
    refine mapM_exists_ok fun c mem => ?_
    obtain ⟨cBlock, cFound, -⟩ := held c (List.mem_filter.mp mem).1
    obtain ⟨weight, weightOk⟩ := weighs c cBlock cFound
    obtain ⟨tiebreaker, tiebreakerOk⟩ := breaks c cBlock cFound
    exact ⟨{ node := c, weight, tiebreaker },
      weighNode_ok_iff.mpr ⟨rfl, weightOk, tiebreakerOk⟩⟩
  have heaviest : store.heaviestChild config tally nodes head =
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

private theorem onTickPerSlot_boost {timeMs : UInt64} {after : Store preset fork}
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
    {after : Store preset fork}
    (stored : store.storeTargetCheckpointState config checks target = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  rcases storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;> rfl

/-- An attestation keeps the boost. -/
theorem onAttestation_boost {checks : SignatureChecks}
    {attestation : Attestation preset fork}
    {isFromBlock : Bool} {after : Store preset fork}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  have := storeTargetCheckpointState_boost storing
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact this
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- An attester slashing keeps the boost. -/
theorem onAttesterSlashing_boost {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  rfl

/-- Recording the timeliness of a block keeps the boost. -/
theorem recordBlockTimeliness_boost {root : Root} {after : Store preset fork}
    (recorded : store.recordBlockTimeliness config root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  obtain ⟨_, _, _, _, -, -, -, -, _, -, rfl⟩ := recordBlockTimeliness_eq_ok_iff.mp recorded
  rfl

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Pulling up the checkpoints of a block keeps the boost. -/
theorem computePulledUpTip_boost {root : Root} {after : Store preset fork}
    (pulled : store.computePulledUpTip config root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, found, counted, countedOk, block, -, epoch, -, pulled⟩ := pulled
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled <;>
    simp [updateCheckpoints_boost, updateUnrealizedCheckpoints_boost]

/-- The boosted root of a reachable store is zero, or a held block whose parent is held. -/
theorem Reachable.proposerBoostRoot_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    -- The store is reachable from the anchor.
    (reachable : Reachable config anchorState anchorBlock store) :
    -- The boosted root is zero.
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      -- Or the store holds its block and the parent of that block.
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset fork}, s'.proposerBoostRoot = s.proposerBoostRoot →
      s'.blocks = s.blocks →
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent) →
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s'.blocks[s'.proposerBoostRoot]? = some block ∧
          s'.blocks[block.parentRoot]? = some parent) := by
    intro s s' boost blocks holds
    rw [boost, blocks]; exact holds
  induction reachable with
  -- The anchor store boosts no block.
  | anchor made =>
    left
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    rfl
  -- A new slot keeps the boost or drops it.
  | tick _ ticked ih =>
    obtain ⟨tickSlot, caught, -, caughtUp, last⟩ := onTick_ok ticked
    have caughtHolds := tickToSlot_preserves (P := fun s : Store preset fork =>
        s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
          s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent)
      (fun holds tick => by
        rcases onTickPerSlot_boost tick with same | zero
        · exact keep same (onTickPerSlot_frame tick).2.2.2.1 holds
        · exact .inl zero) ih caughtUp
    rcases onTickPerSlot_boost last with same | zero
    · exact keep same (onTickPerSlot_frame last).2.2.2.1 caughtHolds
    · exact .inl zero
  -- A block can only boost itself, and its parent is held since the store holds its state.
  | @block s a c src sg prior added ih =>
    rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
    · exact ih
    obtain ⟨pre, preFound, -⟩ := run.parentState
    obtain ⟨parent, parentFound⟩ := prior.known_of_blockState preFound
    obtain ⟨_, -, _, -, _, -, _, _, rfl, _, timedOk, _, boostedOk, pulledOk⟩ := run
    have tBoost := recordBlockTimeliness_boost timedOk
    have tBlocks := (recordBlockTimeliness_frame timedOk).2.1
    have bBoost := updateProposerBoostRoot_boost boostedOk
    have bBlocks := (updateProposerBoostRoot_frame boostedOk).2.1
    have pBoost := computePulledUpTip_boost pulledOk
    have pBlocks := (computePulledUpTip_frame pulledOk).2.1
    rw [pBoost, pBlocks, updateCheckpoints_boost, updateCheckpoints_blocks, bBlocks, tBlocks]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : BeaconBlock preset fork}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot sg.message)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨sg.message, by simp [eq]⟩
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
      exact ⟨sg.message, p', by simp [inserted], parentHeld'⟩
  -- The other handlers keep the boost and the blocks.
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

/-- Before Gloas, a held node weighs when the votes and the boosted root name held blocks. -/
private theorem VoteReads.getWeight_exists
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The blocks are linked and each latest vote names a held block.
    (reads : VoteReads store)
    -- The boosted root is zero or a held block.
    (boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block, store.blocks[store.proposerBoostRoot]? = some block)
    -- An epoch must have a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config store.justifiedTally node = .ok weight := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- The votes for a held block can be read.
  --
  -- Each latest vote names a held block, whose walk succeeds.
  --
  -- Their sum is at most the active stake, so it stays below `2^64`.
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists reads found
    (BeaconState.registryWithinLimit_of_lt before state) (by omega)
  have scoreOk : store.scoreFromTally (store.tallyVotes state) node = .ok votes := votesOk
  rw [justifiedTally_of_state stateOk]
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨votes, by simp [getWeight, notGloas, zero, scoreOk, bind, Except.bind, pure,
      Except.pure]⟩
  -- The boosted root is a held block, so its walk succeeds too.
  obtain ⟨boostBlock, boostFound⟩ := boost.resolve_left zero
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le reads.lower found
    (fun _ _ f orphan => reads.orphansLe _ _ _ _ f orphan found)
    (start := ⟨_, .pending⟩) boostFound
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
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config store.justifiedTally node = .ok weight :=
  (forward.voteReads anchorSlot unknown).getWeight_exists before
    (forward.reachable.proposerBoostRoot_held.imp id fun ⟨b, _, f, _⟩ => ⟨b, f⟩) positive fits
    stateOk bounded found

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
    (tree : store.getFilteredNodeTree config = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have active stake at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config = .ok head := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- An empty tree of viable nodes gives the empty node of the justified block.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  -- The walk weighs only children among the viable nodes, and each of them is a held block.
  --
  -- A held child sits at a later slot than its held parent, so the walk descends and ends.
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := nodes)
    (forward.reachable.parentsBelow anchorSlot unknown)
    (fun n b f => getWeight_exists before forward anchorSlot unknown positive fits
      stateOk bounded f)
    (fun n _ _ => ⟨0, by simp [tiebreaker, notGloas, pure, Except.pure]⟩) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, notGloas, headOk, bind, Except.bind]⟩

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

section ViableNodes

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A held block has a voting source no later than the current epoch. -/
private theorem getVotingSource_le
    -- The handlers build the store without setting the clock back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state satisfies the state invariant.
    (sound : Invariant anchorState)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- The store reads the current epoch.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    -- The block is held.
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    -- Its voting source reads and is no later than the current epoch.
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold := (reachable.ordered sound).2
  -- A held state's justification, pulled up or not, is no later than its epoch.
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some state → processJustificationAndFinalization state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := Store.block_ok_iff.mpr found
  unfold Store.getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨-, same, anchorHeld⟩ |
      ⟨-, state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents found
    simp only [stateFound]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

/-- The clock, finalized boundary and voting sources needed to test every possible leaf. -/
private def TreeBounds (config : Config) (store : Store preset fork) : Prop :=
  -- The store reads its current epoch.
  ∃ epoch boundary, store.getCurrentStoreEpoch config = .ok epoch ∧
    -- The finalized epoch has a start slot.
    computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary ∧
    -- Each held block without a held parent is at or before that slot.
    (∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      block.slot ≤ boundary) ∧
    -- Each held block's voting source reads, at least two epochs below the 64-bit limit.
    ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch.toNat + 2 < 2 ^ 64

/-- A forward store has the clock, finalized boundary and voting-source bounds of leaf tests. -/
private theorem ForwardReachable.treeBounds
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The slot of the anchor block is the first slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The latest possible epoch leaves room for the two epochs of grace of a voting source.
    (epochRoom : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      2 < 2 ^ 64) :
    -- Every held block has the bounds needed to test it as a leaf.
    TreeBounds config store := by
  have reachable := forward.reachable
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The current epoch is at most the epoch of the latest possible clock reading.
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have room : (computeEpochAtSlot preset current).toNat + 2 < 2 ^ 64 := by omega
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
  have orphansLe : ∀ (root : Root) (orphan : BeaconBlock preset fork),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ boundary := fun _ _ found orphan =>
    UInt64.le_trans (reachable.orphans_le anchorSlot found orphan anchorFound)
      aboveAnchor
  refine ⟨_, _, epochOk, boundaryOk, orphansLe, fun _ _ found => ?_⟩
  obtain ⟨source, sourceOk, sourceLe⟩ :=
    getVotingSource_le forward sound slots anchorSlot epochOk found
  exact ⟨source, sourceOk, by have := UInt64.le_iff_toNat_le.mp sourceLe; omega⟩

/-- A held justified block suffices to build the tree when all leaf tests are defined. -/
private theorem TreeBounds.getFilteredNodeTree_exists (bounds : TreeBounds config store)
    (lower : store.ParentsBelow)
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    ∃ nodes, store.getFilteredNodeTree config = .ok nodes := by
  obtain ⟨epoch, boundary, epochOk, boundaryOk, orphansLe, sources⟩ := bounds
  -- The rank decreases along every path, including the move from pending to empty or full.
  suffices held : ∀ (node : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config node = .ok nodes by
    obtain ⟨block, found⟩ := justifiedHeld
    exact held _ block found
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ := Store.getNodeChildren_held lower found
  rw [Store.filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le lower orphansLe
      (node := ⟨node.root, .pending⟩) found
    -- Removing children can expose a new leaf at any held block.
    obtain ⟨source, sourceOk, room⟩ := sources _ _ found
    have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
      simp only [UInt64.reduceToNat]
      omega)
    have checkpointOk : store.getCheckpointBlock node.root store.finalizedCheckpoint.epoch =
        .ok ancestor.root := by
      simp [getCheckpointBlock, boundaryOk, walk, Except.mapError, bind, Except.bind, pure,
        Except.pure]
    have viable : ∃ viable, store.isViableLeaf config node = .ok viable := by
      unfold isViableLeaf
      simp only [epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, viableOk⟩ := viable
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held and ranks below its parent, even in the same slot.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

/-- A forward store computes its viable tree when it holds the justified block. -/
theorem ForwardReachable.getFilteredNodeTree_exists
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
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
    -- The latest possible epoch leaves room for the two epochs of grace of a voting source.
    (epochRoom : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      2 < 2 ^ 64)
    -- The store holds its justified block.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- The viable tree can be computed, even if it has no nodes.
    ∃ nodes, store.getFilteredNodeTree config = .ok nodes :=
  TreeBounds.getFilteredNodeTree_exists
    (forward.treeBounds sound slots anchorSlot anchorBoundary epochRoom)
    (forward.reachable.parentsBelow anchorSlot unknown) justifiedHeld

end ViableNodes

/-! ## Before Gloas: exactly when the head is computed -/

/-- A walk that ends at a slot also ends at any higher slot. -/
private theorem getAncestor_ok_of_le {node reached : ForkChoiceNode} {low high : Slot}
    (le : low ≤ high) (walk : store.getAncestor node low = .ok reached) :
    ∃ above, store.getAncestor node high = .ok above := by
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
    {root : Root} {block parent : BeaconBlock preset fork}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) {up : Bool}
    -- The ancestry check succeeds at the parent block.
    (check : store.isAncestor node { root := block.parentRoot } = .ok up) :
    -- The ancestry test returns at the child.
    ∃ down, store.isAncestor node { root } = .ok down ∧
      -- A node that descends from the child descends from the parent.
      (down = true → up = true) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have saved := check
  simp only [isAncestor, block_ok_iff.mpr parentFound, bind, Except.bind] at check
  cases walk : store.getAncestor node parent.slot with
  | error e => simp [walk] at check
  | ok reached =>
    obtain ⟨above, walked⟩ := getAncestor_ok_of_le (UInt64.le_of_lt lower) walk
    have value : store.isAncestor node { root } = .ok (above == { root }) := by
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
    {block parent : BeaconBlock preset fork}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) :
    -- The sum at the parent succeeds, from a start at least the child's.
    ∀ (groups : List (ForkChoiceNode × Nat)) (small large total : Nat), small ≤ large →
      groups.foldlM (init := large) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported { root := block.parentRoot } then
          return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok total →
      -- The sum at the child succeeds, and it is no larger.
      ∃ below, groups.foldlM (init := small) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported { root } then return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok below ∧
        below ≤ total
  | [], small, large, total, le, run => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run ⊢
    exact ⟨small, rfl, run ▸ le⟩
  | (supported, weight) :: rest, small, large, total, le, run => by
    rw [List.foldlM_cons] at run
    cases up : store.isAncestor supported { root := block.parentRoot } with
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
    store.scoreFromTally tally node = .ok votes ↔
      ∃ total, tally.groups.foldlM (init := 0) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported node then return total + weight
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
    {tally : VoteTally} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) {votes : Gwei}
    (score : store.scoreFromTally tally { root := block.parentRoot } = .ok votes) :
    ∃ fewer, store.scoreFromTally tally { root } = .ok fewer ∧ fewer ≤ votes := by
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
    (∃ w, store.getWeight config tally node = .ok w) ↔
      ∃ t votes, tally = .ok t ∧
        -- The votes for the node are read from `t`.
        store.scoreFromTally t node = .ok votes ∧
        -- With a boosted block, the test of whether that block descends from the node returns.
        (store.proposerBoostRoot ≠ Vector.replicate 32 0 →
          ∃ d, store.isAncestor { root := store.proposerBoostRoot } node = .ok d ∧
            -- When it does, the boost is read and its sum with the votes fits 64 bits.
            (d = true → ∃ s, store.getProposerScore config = .ok s ∧
              votes.toNat + s.toNat < 2 ^ 64)) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold getWeight
  simp only [later, ↓reduceIte, bind, Except.bind, pure, Except.pure, Bool.false_eq_true]
  cases tally with
  | error e => simp
  | ok t =>
  cases score : store.scoreFromTally t node with
  | error e => simp [score]
  | ok votes =>
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · simp [score, zero]
  cases check : store.isAncestor { root := store.proposerBoostRoot } node with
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
    {tally : Except ForkChoiceError VoteTally} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot)
    (weighs : ∃ w, store.getWeight config tally { root := block.parentRoot } = .ok w) :
    ∃ w, store.getWeight config tally { root } = .ok w := by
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
private theorem slot_lt_of_nodeRank_lt {root : Root} {block parent : BeaconBlock preset fork}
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
    {nodes : List ForkChoiceNode} (tree : store.filterNodeTree config start = .ok nodes) :
    ∀ (head : ForkChoiceNode), head ∈ nodes → head.payloadStatus = .pending →
      (∃ w, store.getWeight config tally head = .ok w) →
      ∃ result, store.getHeadFrom config tally nodes head = .ok result := by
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
      ∃ children, store.getNodeChildren { root } = .ok children := by
    simp [getNodeChildren, later, pure, Except.pure]
  have each : ∀ c ∈ children, c.payloadStatus = .pending ∧
      ∃ w, store.getWeight config tally c = .ok w := by
    intro c cMem
    obtain ⟨cPending, block, found, up⟩ := (mem_getNodeChildren before childrenOk).mp cMem
    have rank := filterNodeTree_child_rank tree _ mem childrenOk c cMem
    obtain ⟨cRoot, cStatus⟩ := c
    simp only at cPending found up
    subst cPending up
    exact ⟨rfl, getWeight_child_of_ok before found parentFound
      (slot_lt_of_nodeRank_lt found parentFound rank) weighs⟩
  obtain ⟨weighted, weightedOk⟩ : ∃ weighted,
      (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) = .ok weighted := by
    refine mapM_exists_ok fun c cMem => ?_
    obtain ⟨w, wOk⟩ := (each c (List.mem_filter.mp cMem).1).2
    exact ⟨{ node := c, weight := w, tiebreaker := 0 }, weighNode_ok_iff.mpr
      ⟨rfl, wOk, by simp [tiebreaker, later, pure, Except.pure]⟩⟩
  have heaviest : store.heaviestChild config tally nodes { root } =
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
    (tree : store.filterNodeTree config { root } = .ok nodes) {e : ForkChoiceError} :
    store.getHeadFrom config tally nodes { root } = .error e ↔
      store.heaviestChild config tally nodes { root } = .error e := by
  rw [getHeadFrom]
  cases first : store.heaviestChild config tally nodes { root } with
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
    (tree : store.filterNodeTree config { root } = .ok nodes) :
    (∃ c, store.heaviestChild config tally nodes { root } = .ok c) ↔
      ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
        block.parentRoot = root → ∃ w, store.getWeight config tally child = .ok w := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨children, childrenOk⟩ :
      ∃ children, store.getNodeChildren { root } = .ok children := by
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
        (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) = .ok weighted := by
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
    store.getHead config = .error e ↔
      store.getFilteredNodeTree config = .error e ∨
      -- Or the tree is built and the first comparison, at the justified block, fails with `e`.
      ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧
        store.heaviestChild config store.justifiedTally nodes
          { root := store.justifiedCheckpoint.root } = .error e := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases tree : store.getFilteredNodeTree config with
  | error f =>
    have head : store.getHead config = .error f := by
      simp [getHead, tree, bind, Except.bind]
    simp [head]
  | ok nodes =>
    have head : store.getHead config =
        store.getHeadFrom config store.justifiedTally nodes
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
    (∃ head, store.getHead config = .ok head) ↔
      ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧
        -- And each node of `nodes` whose block's parent is the justified block has a weight.
        ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
          block.parentRoot = store.justifiedCheckpoint.root →
          ∃ weight, store.getWeight config store.justifiedTally child = .ok weight := by
  cases tree : store.getFilteredNodeTree config with
  | error f =>
    have head : store.getHead config = .error f :=
      (getHead_eq_error_iff_of_lt_gloas before).mpr (.inl tree)
    simp [head]
  | ok nodes =>
    simp only [Except.ok.injEq, exists_eq_left']
    rw [← heaviestChild_ok_iff before tree]
    -- The head fails with each error exactly when the first comparison does.
    have fails : ∀ e, store.getHead config = .error e ↔ store.heaviestChild config
        store.justifiedTally nodes { root := store.justifiedCheckpoint.root } = .error e :=
      fun e => (getHead_eq_error_iff_of_lt_gloas before).trans (by simp [tree])
    constructor
    · rintro ⟨head, done⟩
      cases first : store.heaviestChild config store.justifiedTally nodes
          { root := store.justifiedCheckpoint.root } with
      | ok c => exact ⟨c, rfl⟩
      | error e => cases done.symm.trans ((fails e).mpr first)
    · rintro ⟨c, first⟩
      cases done : store.getHead config with
      | ok head => exact ⟨head, rfl⟩
      | error e => cases first.symm.trans ((fails e).mp done)

/-! ## From Gloas: a failure on missing payload votes -/

/-- From Gloas the head fails at a reached block of the previous slot without timeliness votes. -/
theorem getHead_eq_error_of_missing_payload_votes
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {nodes : List ForkChoiceNode}
    {root : Root} {block : BeaconBlock preset fork} {next : Slot}
    -- The store computes the viable tree.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The full node of this block is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The walk reaches its pending node, possibly after earlier successful comparisons.
    (path : store.HeadPath config store.justifiedTally nodes
      { root := store.justifiedCheckpoint.root } { root })
    -- The store holds the block.
    (found : store.blocks[root]? = some block)
    -- Its next slot fits.
    (nextOk : addChecked block.slot 1 = .ok next)
    -- That slot is the current slot.
    (current : store.getCurrentSlot config = .ok next)
    -- The store lacks the entry for the block's timeliness votes.
    (missing : (store.payloadTimelinessVote gloas)[root]? = none) :
    -- The full node weighs zero but its tiebreaker gives the head error.
    store.getHead config = .error (.unknownPayloadVotes root) := by
  have verified := isPayloadVerified_of_mem_getFilteredNodeTree gloas tree fullIn
  have extend := shouldExtendPayload_of_unknown_timeliness found nextOk current verified missing
  have emptyDecision := isPreviousSlotPayloadDecision_of_previous (status := .empty) found nextOk
    current (by decide)
  have fullDecision := isPreviousSlotPayloadDecision_of_previous (status := .full) found nextOk
    current (by decide)
  -- The empty node, if viable, comes first and needs no votes.
  have first : store.weighNode config store.justifiedTally { root, payloadStatus := .empty } =
      .ok { node := { root, payloadStatus := .empty }, weight := 0, tiebreaker := 1 } :=
    weighNode_ok_iff.mpr ⟨rfl, getWeight_of_payloadDecision gloas emptyDecision, by
      simp [tiebreaker, gloas, getPayloadStatusTiebreaker, emptyDecision, bind, Except.bind,
        pure, Except.pure]⟩
  have full : store.weighNode config store.justifiedTally { root, payloadStatus := .full } =
      .error (.unknownPayloadVotes root) := by
    simp [weighNode, getWeight_of_payloadDecision gloas fullDecision, tiebreaker, gloas,
      getPayloadStatusTiebreaker, fullDecision, extend, bind, Except.bind]
  refine getHead_eq_error_iff.mpr (.inr ⟨nodes, tree, List.ne_nil_of_mem fullIn,
    _, path, _, getNodeChildren_of_pending gloas rfl, mapM_weighNode_eq_error_iff.mp ?_⟩)
  by_cases emptyIn : ({ root, payloadStatus := .empty } : ForkChoiceNode) ∈ nodes <;>
    simp [verified, emptyIn, fullIn, first, full, bind, Except.bind]

/-! ## From Gloas: the payload decisions and the tiebreaker -/

/-- The records needed to compute the Gloas weight and tiebreaker of a held node. -/
private structure HeadReads (config : Config) (store : Store preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop extends VoteReads store where
  /-- The current slot reads, and every held block is at or before it. -/
  clock : ∃ current, store.getCurrentSlot config = .ok current ∧
    ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some block → block.slot ≤ current
  /-- The boost is zero, or names a held block whose parent is held. -/
  boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
    ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
      store.blocks[block.parentRoot]? = some parent
  /-- Each held block has a state and payload committee records. -/
  entries : ∀ {root : Root} {block : BeaconBlock preset fork},
    store.blocks[root]? = some block →
      (store.blockStates[root]?).isSome ∧ ((store.ptcTimeliness gloas)[root]?).isSome ∧
      ((store.payloadTimelinessVote gloas)[root]?).isSome ∧
      ((store.payloadDataAvailabilityVote gloas)[root]?).isSome

/-- From Gloas, a forward store has the records needed to compute weights and tiebreakers. -/
private theorem ForwardReachable.headReads {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (forward : ForwardReachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (slots : 1 < config.SLOT_DURATION_MS) : HeadReads config store gloas := by
  obtain ⟨current, ok, le, -⟩ :=
    forward.slots_le_current (UInt64.lt_trans (by decide) slots) anchorSlot
  have reach := forward.reachable
  refine ⟨forward.voteReads anchorSlot unknown, ⟨current, ok, le⟩, reach.proposerBoostRoot_held,
    ?_⟩
  intro root block found
  have known : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl
  obtain ⟨state, held, -⟩ := reach.blockStatesFromParents found
  exact ⟨Option.isSome_iff_exists.mpr ⟨state, held⟩, reach.ptcTimeliness_isSome known gloas,
    reach.payloadTimelinessVote_isSome known gloas,
    reach.payloadDataAvailabilityVote_isSome known gloas⟩

/-- A held block sits at or before the current slot and its next slot fits. -/
private theorem nextSlot_of_held {gloas : .glamsterdam ≤ fork}
    (reads : HeadReads config store gloas) (slots : 1 < config.SLOT_DURATION_MS)
    {root : Root} {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ current, store.getCurrentSlot config = .ok current ∧ block.slot ≤ current ∧
      addChecked block.slot 1 = .ok (block.slot + 1) := by
  have long := UInt64.lt_iff_toNat_lt.mp slots
  obtain ⟨current, currentOk, blocksLe⟩ := reads.clock
  have below := blocksLe root block found
  -- Slots of at least 2 ms leave room for one more slot after the latest one.
  have fits : block.slot.toNat + (1 : UInt64).toNat < 2 ^ 64 :=
    slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp currentOk)
      (UInt64.le_iff_toNat_le.mp below) (two_pow_64_sub_one_div_add_lt long (by decide))
  exact ⟨current, currentOk, below, addChecked_of_lt fits⟩

/-- The decision on the payload of a held node can be computed. -/
private theorem isPreviousSlotPayloadDecision_ok {gloas : .glamsterdam ≤ fork}
    (reads : HeadReads config store gloas)
    -- A slot lasts more than one millisecond.
    (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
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
  obtain ⟨current, currentOk, -, nextOk⟩ := nextSlot_of_held reads slots found
  refine ⟨current, currentOk, nextOk, ?_⟩
  simp [isPreviousSlotPayloadDecision, block_ok_iff.mpr found, nextOk, currentOk, bind,
    Except.bind, pure, Except.pure, Except.mapError]

/-- From Gloas, whether to extend the payload of a held block of the previous slot can be computed.

The votes of the payload committee, the boosted block and its parent are held. -/
private theorem shouldExtendPayload_ok (gloas : .glamsterdam ≤ fork)
    (reads : HeadReads config store gloas) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) {current : Slot}
    (currentOk : store.getCurrentSlot config = .ok current)
    (previous : addChecked block.slot 1 = .ok current) :
    ∃ extend, store.shouldExtendPayload config gloas root = .ok extend := by
  obtain ⟨-, -, timeliness, availability⟩ := reads.entries found
  obtain ⟨timely, timelyFound⟩ := Option.isSome_iff_exists.mp timeliness
  obtain ⟨available, availableFound⟩ := Option.isSome_iff_exists.mp availability
  have timelyRead : ptcVotes (store.payloadTimelinessVote gloas) root = .ok timely := by
    simp [ptcVotes, timelyFound, pure, Except.pure]
  have availableRead :
      ptcVotes (store.payloadDataAvailabilityVote gloas) root = .ok available := by
    simp [ptcVotes, availableFound, pure, Except.pure]
  have timelyOk : ∀ b, ∃ v, store.payloadTimeliness gloas root b = .ok v := by
    intro b
    unfold payloadTimeliness
    rw [timelyRead]
    by_cases verified : store.isPayloadVerified gloas root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  have availableOk : ∀ b, ∃ v, store.payloadDataAvailability gloas root b = .ok v := by
    intro b
    unfold payloadDataAvailability
    rw [availableRead]
    by_cases verified : store.isPayloadVerified gloas root <;>
      simp [verified, bind, Except.bind, pure, Except.pure]
  obtain ⟨t, tOk⟩ := timelyOk true
  obtain ⟨a, aOk⟩ := availableOk true
  -- The boosted block and its parent are held.
  have boosted : store.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ boostBlock,
      store.block store.proposerBoostRoot = .ok boostBlock ∧
        ∃ parent, store.block boostBlock.parentRoot = .ok parent := by
    rcases reads.boost with zero | ⟨boostBlock, parent, held, parentHeld⟩
    · exact .inl zero
    · exact .inr ⟨boostBlock, block_ok_iff.mpr held, parent, block_ok_iff.mpr parentHeld⟩
  unfold shouldExtendPayload
  simp only [block_ok_iff.mpr found, previous, currentOk, Except.mapError, bind, Except.bind,
    ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases verified : store.isPayloadVerified gloas root = true
  · simp only [verified, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have tail : ∃ extend, (do
        let payloadIsTimely ← store.payloadTimeliness gloas root true
        let payloadDataIsAvailable ← store.payloadDataAvailability gloas root true
        if payloadIsTimely && payloadDataIsAvailable then return true
        if store.proposerBoostRoot = Vector.replicate 32 0 then return true
        let proposerBlock ← store.block store.proposerBoostRoot
        if proposerBlock.parentRoot ≠ root then return true
        store.isParentNodeFull proposerBlock : Except ForkChoiceError Bool) = .ok extend := by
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
      exact ⟨parentPayloadStatus boostBlock parent == .full, by
        simp [isParentNodeFull, getParentPayloadStatus, parentOk, bind, Except.bind, pure,
          Except.pure]⟩
    exact tail
  · simp [verified, pure, Except.pure]

/-- From Gloas, the payload-status tiebreaker of a held node can be computed. -/
private theorem tiebreaker_exists_of_gloas (gloas : .glamsterdam ≤ fork)
    (reads : HeadReads config store gloas) (slots : 1 < config.SLOT_DURATION_MS)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) :
    ∃ t, store.tiebreaker config node = .ok t := by
  obtain ⟨current, currentOk, nextOk, decided⟩ :=
    isPreviousSlotPayloadDecision_ok reads slots found
  simp only [tiebreaker, gloas, ↓reduceDIte, getPayloadStatusTiebreaker, decided, bind,
    Except.bind]
  split
  · rename_i decision
    split
    · exact ⟨_, rfl⟩
    have same : block.slot + 1 = current := by
      simp only [Bool.and_eq_true, beq_iff_eq] at decision
      exact decision.1
    obtain ⟨extend, extendOk⟩ := shouldExtendPayload_ok gloas reads found currentOk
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

/-- The equivocator weight of some validators sums the stake of each equivocator among them. -/
private theorem equivocatorWeight_eq (equivocators : List ValidatorIndex)
    (state : BeaconState preset fork) (validators : List ValidatorIndex) :
    equivocatorWeight equivocators state validators =
      ((validators.filter equivocators.contains).map fun v => balanceAt state v.toNat).sum := by
  unfold equivocatorWeight
  generalize validators.filter equivocators.contains = members
  induction members with
  | nil => rfl
  | cons v rest ih =>
    cases found : state.validators.data[v.toNat]? <;>
      simp_all [balanceAt]

/-- The weak-head test of a held block can be computed. -/
private theorem isHeadWeak_exists {gloas : .glamsterdam ≤ fork}
    (reads : HeadReads config store gloas)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The head reads must fit.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store)
    -- The active stake of that state must be at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of active or known equivocating validators of that state weighs at most that too.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state, at its epoch, is in the justified registry.
    (registered : ActiveEquivocatorsRegistered store state) {root : Root}
    {block : BeaconBlock preset fork}
    -- The store holds the block `block` at the root `root`.
    (found : store.blocks[root]? = some block) :
    -- The weak-head test of that block can be computed.
    ∃ weak, store.isHeadWeak config root = .ok weak := by
  have justifiedFound := checkpointState_ok_iff.mp stateOk
  obtain ⟨headState, headFound⟩ := Option.isSome_iff_exists.mp (reads.entries found).1
  have headWithin := held root headState headFound
  -- The reorg threshold is the proposer score of a config whose boost is that threshold.
  obtain ⟨threshold, thresholdOk⟩ := computeProposerScore_exists
    (config := { config with PROPOSER_SCORE_BOOST := config.REORG_HEAD_WEIGHT_THRESHOLD })
    ⟨by decide, weights.reorg⟩ fit.positive within bounded
  obtain ⟨votes, votesOk, -, votesEq⟩ := getAttestationScore_exists
    reads.toVoteReads (node := ⟨root, .pending⟩) found within (by omega)
  -- The committees of the block's slot read from its state, whose epoch is not past the clock.
  obtain ⟨current, currentOk, slotLe, -⟩ := nextSlot_of_held reads weights.slots found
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
  have committeeRoom : headState.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ headWithin))
      fit.committees
  obtain ⟨committees, mapped⟩ := mapM_exists_ok (xs := List.range
      (getCommitteeCountPerSlot headState (computeEpochAtSlot preset block.slot)).toNat)
    (f := fun index => getBeaconCommittee headState block.slot index.toUInt64) fun i mem => by
      have lt := List.mem_range.mp mem
      refine getBeaconCommittee_exists seedRoom fit.lookahead (Nat.le_trans headWithin fit.registry)
        fit.rounds committeeRoom fit.positive (Base.Uint64.toUInt64_lt_of_lt lt)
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
  have distinct := getBeaconCommittees_nodup
    (committeeCount_fits (computeEpochAtSlot preset block.slot) committeeRoom).2 mapped
  set members := (committees.flatMap Array.toList).filter store.equivocatingIndices.contains
  have weightEq : equivocatorWeight store.equivocatingIndices state
      (committees.flatMap Array.toList) =
        stake (fun v => balanceAt state v.toNat) members.toFinset := by
    rw [equivocatorWeight_eq, stake, List.sum_toFinset _ (distinct.filter _)]
  have apart : Disjoint (store.supportersOf state ⟨root, .pending⟩) members.toFinset := by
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
  exact ⟨_, isHeadWeak_ok_iff.mpr ⟨state, threshold, headState, block, votes, committees,
    justifiedFound, thresholdOk, headFound, found, votesOk, mapped, known, by omega, rfl⟩⟩

/-! ## From Gloas: the weight of a held node -/

/-- From Gloas, whether the boost applies can be computed, under the premises of the weak-head test.
-/
private theorem shouldApplyProposerBoost_exists (gloas : .glamsterdam ≤ fork)
    (reads : HeadReads config store gloas)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- Slots last over 1 ms, and the reorg threshold of a stake up to `2 * 10^17` Gwei fits 64 bits.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state has its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held block state has its registry within the limit.
    (held : HeldRegistriesWithinLimit store)
    -- The active stake of that state is at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17)
    -- Each set of validators active in that state or known to equivocate weighs at most that cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- Each equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- Whether the boost applies is computed without error.
    ∃ apply, store.shouldApplyProposerBoost config gloas = .ok apply := by
  rcases reads.boost with zero | ⟨block, parent, found, parentFound⟩
  · exact ⟨false, shouldApplyProposerBoost_of_zero gloas zero⟩
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · exact ⟨false, shouldApplyProposerBoost_of_zero gloas zero⟩
  -- The slot after each held block fits in 64 bits.
  have nextFits : ∀ (root : Root) (other : BeaconBlock preset fork),
      store.blocks[root]? = some other → other.slot.toNat + 1 < 2 ^ 64 := by
    intro root other otherFound
    obtain ⟨-, -, -, nextOk⟩ := nextSlot_of_held reads weights.slots otherFound
    exact (Uint64.addChecked_ok_iff.mp nextOk).1
  have fits := nextFits _ parent parentFound
  -- The boost asks whether the parent of the boosted block is weak.
  --
  -- It asks only when that parent is from the slot just before the boosted block.
  by_cases old : parent.slot.toNat + 1 < block.slot.toNat
  · exact ⟨true, shouldApplyProposerBoost_of_old_parent gloas zero found parentFound old⟩
  -- That test adds the equivocators of the parent's committees to its votes.
  --
  -- So the justified state must cap each set of validators active or known to equivocate.
  --
  -- It must also hold each equivocator active in a held block's state, at that block's epoch.
  --
  -- Each held state must have its registry within the limit, so that its committees can be read.
  obtain ⟨weak, weakOk⟩ := isHeadWeak_exists reads fit weights stateOk within
    held bounded heads registered parentFound
  cases weak
  · exact ⟨true, shouldApplyProposerBoost_of_not_weak gloas zero found parentFound
      (by omega) fits weakOk⟩
  -- After a weak parent, every held block has its timeliness for the payload committee.
  classical
  refine ⟨decide (store.NoEarlyEquivocation gloas block parent),
    (shouldApplyProposerBoost_eq_ok_iff gloas).mpr (.inr ⟨zero, block, parent, found,
      parentFound, fits, .inr ⟨by omega, .inr ⟨weakOk, fun root other otherFound => ?_,
        decide_eq_true_iff⟩⟩⟩)⟩
  obtain ⟨timely, timelyFound⟩ := Option.isSome_iff_exists.mp (reads.entries otherFound).2.1
  exact ⟨timely, timelyFound, fun _ _ => nextFits root other otherFound⟩

/-- From Gloas, under the premises of the weak-head test, a held node's weight can be computed. -/
private theorem HeadReads.getWeight_exists (gloas : .glamsterdam ≤ fork)
    (reads : HeadReads config store gloas)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store)
    -- Each set of active or known equivocating validators of that state weighs at most the cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config store.justifiedTally node = .ok weight := by
  -- The active stake is one of the weights that the head bounds.
  have bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17 :=
    heads _ fun _ active => .inl active
  obtain ⟨_, _, _, decided⟩ :=
    isPreviousSlotPayloadDecision_ok reads weights.slots found
  obtain ⟨votes, votesOk, votesLe, -⟩ := getAttestationScore_exists
    reads.toVoteReads found within (by omega)
  have scoreOk : store.scoreFromTally (store.tallyVotes state) node = .ok votes := votesOk
  obtain ⟨apply, applyOk⟩ := shouldApplyProposerBoost_exists gloas reads fit weights
    stateOk within held bounded heads registered
  obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists fits fit.positive within bounded
  have proposerLe := computeProposerScore_le proposerOk
  have getOk : store.getProposerScore config = .ok proposer := by
    simp [getProposerScore, stateOk, proposerOk, bind, Except.bind]
  have sumLt : votes.toNat + proposer.toNat < 2 ^ 64 := by omega
  rw [justifiedTally_of_state stateOk]
  simp only [getWeight, gloas, ↓reduceIte, ↓reduceDIte, decided, scoreOk, applyOk, bind,
    Except.bind]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  -- The boost applies only to a boosted block, which the store holds.
  rcases reads.boost with zero | ⟨boostBlock, -, boostFound, -⟩
  · rw [shouldApplyProposerBoost_of_zero gloas zero, Except.ok.injEq] at applyOk
    subst applyOk
    simp_all
  obtain ⟨d, dOk⟩ := isAncestor_ok_of_orphans_le
    reads.lower found
    (fun _ _ f orphan => reads.orphansLe _ _ _ _ f orphan found)
    (start := ⟨_, .pending⟩) boostFound
  cases d
  · exact ⟨votes + 0, by simp [dOk, pure, Except.pure, Except.mapError,
      addChecked_of_lt (a := votes) (b := 0) (by simp; omega)]⟩
  · exact ⟨votes + proposer, by simp [dOk, getOk, Except.mapError, addChecked_of_lt sumLt]⟩

/-- From Gloas, the head can be computed from the viable tree and the records of held blocks. -/
private theorem HeadReads.getHead_exists (gloas : .glamsterdam ≤ fork)
    (reads : HeadReads config store gloas)
    -- The committee windows must fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost must fit the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The head reads must fit that cap too.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {nodes : List ForkChoiceNode}
    -- The viable nodes must be computed.
    (tree : store.getFilteredNodeTree config = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store)
    -- Any set of that state's active or known equivocators weighs at most the cap, its actives too.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state, at its epoch, is in the justified registry.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config = .ok head := by
  cases nodes with
  | nil => exact ⟨_, getHead_of_empty gloas tree⟩
  | cons first rest =>
  -- A tree that is not empty is walked from the justified node, with every weight and tiebreaker.
  obtain ⟨justified, justifiedFound⟩ := filterNodeTree_known tree
  obtain ⟨head, headOk⟩ := getHeadFrom_exists (config := config) (nodes := first :: rest)
    reads.lower
    (fun _ _ f => reads.getWeight_exists gloas fit fits weights stateOk within held heads
      registered f)
    (fun _ _ f => tiebreaker_exists_of_gloas gloas reads weights.slots f) _ justified
    justifiedFound
  exact ⟨head, by simp [getHead, tree, headOk, bind, Except.bind]⟩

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
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store)
    -- Each set of active or known equivocating validators of that state weighs at most the cap.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store state) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork}
    -- The store holds the block of the node.
    (found : store.blocks[node.root]? = some block) :
    -- The weight of the node, from the tally of the justified state, can be computed.
    ∃ weight, store.getWeight config store.justifiedTally node = .ok weight :=
  (forward.headReads gloas anchorSlot unknown weights.slots).getWeight_exists gloas fit fits
    weights stateOk within held heads registered found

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
    (tree : store.getFilteredNodeTree config = .ok nodes) {state : BeaconState preset fork}
    -- The store must hold the state of the justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- That state must have its registry within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held state must have its registry within the limit too.
    (held : HeldRegistriesWithinLimit store)
    -- Any set of that state's active or known equivocators weighs at most the cap, its actives too.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- An equivocator active in a held block's state, at its epoch, is in the justified registry.
    (registered : ActiveEquivocatorsRegistered store state) :
    -- The head of the store can be computed.
    ∃ head, store.getHead config = .ok head :=
  (forward.headReads gloas anchorSlot unknown weights.slots).getHead_exists gloas fit fits
    weights tree stateOk within held heads registered

/-! ## The head after Gloas payload removals -/

/-- The facts a removal must keep, even if it drops the justified block. -/
private structure RemovalBounds (config : Config) (store : Store preset fork)
    (gloas : .glamsterdam ≤ fork) (state : BeaconState preset fork) : Prop
    extends HeadReads config store gloas where
  /-- Every held block can be tested as a leaf. -/
  tree : TreeBounds config store
  /-- The store holds the justified state `state`. -/
  checkpoint : store.checkpointState store.justifiedCheckpoint = .ok state
  /-- Each held block state has a registry within the limit. -/
  held : HeldRegistriesWithinLimit store
  /-- Each set of active or known equivocating validators weighs at most the cap in `state`. -/
  heads : store.HeadWeightAtMost (2 * 10 ^ 17) state
  /-- `state` registers each equivocator active in a held state at its block epoch. -/
  registered : ActiveEquivocatorsRegistered store state

variable {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}

/-- A removal keeps the justified checkpoint and the records of each surviving block. -/
private theorem RemovalBounds.remove {first : Root} {after : Store preset fork}
    (bounds : RemovalBounds config store gloas state)
    (removed : store.removeFullDescendants gloas first = .ok after) :
    after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      RemovalBounds config after gloas state := by
  -- A surviving block with no parent already lacked that parent before the removal.
  have orphan : ∀ {r : Root} {b : BeaconBlock preset fork}, after.blocks[r]? = some b →
      after.blocks[b.parentRoot]? = none → store.blocks[b.parentRoot]? = none := by
    intro r b found missing
    cases before : store.blocks[b.parentRoot]? with
    | none => rfl
    | some parent =>
      exact absurd (parent_of_removeFullDescendants bounds.lower removed found before)
        (by simp [missing])
  have kept {r : Root} {b : BeaconBlock preset fork} (h : after.blocks[r]? = some b) :=
    blocks_of_removeFullDescendants removed h
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · exact ⟨rfl, bounds⟩
  -- A surviving block is not among the removed roots, so it keeps its state and records.
  have stays : ∀ {r : Root} {b : BeaconBlock preset fork},
      (store.removeBlocks roots).blocks[r]? = some b → roots.contains r = false := by
    intro r b found
    rw [removeBlocks_blocks] at found
    split at found
    · cases found
    · exact Bool.eq_false_iff.mpr (by assumption)
  have oldState : ∀ {r : Root} {s : BeaconState preset fork},
      (store.removeBlocks roots).blockStates[r]? = some s → store.blockStates[r]? = some s := by
    intro r s found
    rw [removeBlocks_blockStates] at found
    split at found
    · cases found
    · exact found
  -- The checkpoint states and the list of equivocators stay unchanged.
  refine ⟨rfl, {
    lower := bounds.lower.removeBlocks
    orphansLe := ?_
    votes := ?_
    clock := ?_
    boost := ?_
    entries := ?_
    tree := ?_
    checkpoint := bounds.checkpoint
    held := fun _ _ found => bounds.held _ _ (oldState found)
    heads := bounds.heads
    registered := fun _ _ _ f h => bounds.registered _ _ _ (kept f) (oldState h) }⟩
  · intro r o b other found missing known
    exact bounds.orphansLe r o b other (kept found) (orphan found missing) (kept known)
  · -- Both filters only drop votes, and the first drops every vote for a removed block.
    intro v message latest
    simp only [Std.TreeMap.getElem?_filter', removeBlocks_latestMessages,
      Option.filter_eq_some_iff, Bool.not_eq_true'] at latest
    obtain ⟨block, found⟩ := bounds.votes latest.1.1
    refine ⟨block, ?_⟩
    change (store.removeBlocks roots).blocks[message.root]? = some block
    rw [removeBlocks_blocks, latest.1.2]
    exact found
  · obtain ⟨current, ok, le⟩ := bounds.clock
    exact ⟨current, ok, fun _ _ found => le _ _ (kept found)⟩
  · -- Losing a boosted descendant clears the boost, and a surviving boost keeps its parent.
    change (store.removeBlocks roots).proposerBoostRoot = _ ∨
      ∃ b p, (store.removeBlocks roots).blocks[(store.removeBlocks roots).proposerBoostRoot]? =
        some b ∧ (store.removeBlocks roots).blocks[b.parentRoot]? = some p
    rw [removeBlocks_proposerBoostRoot]
    split
    · exact .inl rfl
    · rename_i survives
      rcases bounds.boost with zero | ⟨b, p, f, h⟩
      · exact .inl zero
      have found : (store.removeBlocks roots).blocks[store.proposerBoostRoot]? = some b := by
        rwa [removeBlocks_blocks, ite_eq_right survives]
      exact .inr ⟨b, p, found, parent_of_removeFullDescendants bounds.lower removed found h⟩
  · intro r b found
    simp only [removeBlocks_blockStates, removeBlocks_ptcTimeliness,
      removeBlocks_payloadTimelinessVote, removeBlocks_payloadDataAvailabilityVote, stays found,
      Bool.false_eq_true, ↓reduceIte]
    exact bounds.entries (kept found)
  · obtain ⟨epoch, boundary, epochOk, boundaryOk, low, sources⟩ := bounds.tree
    refine ⟨epoch, boundary, epochOk, boundaryOk,
      fun _ _ f h => low _ _ (kept f) (orphan f h), ?_⟩
    intro r b found
    obtain ⟨source, ok, le⟩ := sources _ _ (kept found)
    refine ⟨source, ?_, le⟩
    -- A voting source reads either the pulled-up justification or the block state.
    change (store.removeBlocks roots).getVotingSource config r = .ok source
    simpa only [getVotingSource, Store.block, removeBlocks_blocks, removeBlocks_blockStates,
      removeBlocks_unrealizedJustifications, stays found, Bool.false_eq_true, ↓reduceIte,
      getCurrentStoreEpoch, getCurrentSlot, removeBlocks_timeMs, removeBlocks_genesisTimeMs]
      using ok

/-- From Gloas, payload removals succeed and leave a head exactly when the justified block stays. -/
theorem ForwardReachable.getHead_ok_iff_of_foldlM_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The handlers build the initial store without setting the clock back.
    (forward : ForwardReachable config anchorState anchorBlock store)
    -- The anchor state satisfies the state invariant.
    (sound : Invariant anchorState)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block is at the start of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The committee windows fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The proposer boost fits the cap of `2 * 10^17` Gwei.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Slots last over one millisecond and the reorg threshold fits at that cap.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- Its validator registry is within the limit.
    (within : state.RegistryWithinLimit)
    -- Each held block state has a registry within the limit.
    (held : HeldRegistriesWithinLimit store)
    -- Each set of active or known equivocating validators weighs at most the cap in that state.
    (heads : store.HeadWeightAtMost (2 * 10 ^ 17) state)
    -- The justified state registers each equivocator active in a held state at its block epoch.
    (registered : ActiveEquivocatorsRegistered store state)
    -- Each root starts one removal, with no intervening handler.
    (firsts : List Root) :
    -- The removals succeed.
    ∃ after, firsts.foldlM (fun s first => s.removeFullDescendants gloas first) store = .ok after ∧
      -- The justified checkpoint does not change.
      after.justifiedCheckpoint = store.justifiedCheckpoint ∧
      -- The head computes exactly when the store still holds the justified block.
      ((∃ head, after.getHead config = .ok head) ↔
        after.blocks.contains store.justifiedCheckpoint.root = true) := by
  -- At two milliseconds or more per slot, even the latest epoch leaves room for two more.
  have duration : 2 ≤ config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.le_trans (UInt64.lt_iff_toNat_lt.mp weights.slots)
      (Nat.le_mul_of_pos_right _ fit.positive)
  have tree := forward.treeBounds sound (UInt64.lt_trans (by decide) weights.slots)
    anchorSlot anchorBoundary (two_pow_64_sub_one_div_add_lt duration (by decide))
  have initial : RemovalBounds config store gloas state :=
    ⟨forward.headReads gloas anchorSlot unknown weights.slots, tree, stateOk, held, heads,
      registered⟩
  -- Each removal succeeds and keeps the justified checkpoint and the bounds for the next one.
  let Kept : Store preset fork → Prop := fun s =>
    s.justifiedCheckpoint = store.justifiedCheckpoint ∧ RemovalBounds config s gloas state
  have keeps : ∀ (s : Store preset fork) (first : Root) (next : Store preset fork), Kept s →
      s.removeFullDescendants gloas first = .ok next → Kept next := by
    intro s first next ⟨same, bounds⟩ removed
    obtain ⟨stays, nextBounds⟩ := bounds.remove removed
    exact ⟨stays.trans same, nextBounds⟩
  obtain ⟨after, run⟩ := foldlM_exists_ok_of_invariant Kept (xs := firsts)
    (fun s first _ kept => by
      obtain ⟨next, removed⟩ := removeFullDescendants_ok gloas kept.2.lower kept.2.orphansLe first
      exact ⟨next, removed, keeps s first next kept removed⟩) store ⟨rfl, initial⟩
  obtain ⟨same, bounds⟩ := foldlM_ok_invariant Kept keeps ⟨rfl, initial⟩ run
  refine ⟨after, run, same, ?_⟩
  rw [← same, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  constructor
  · -- Even an empty viable tree requires a block at its starting root.
    intro success
    obtain ⟨nodes, built, -⟩ := getHead_ok_iff.mp success
    exact filterNodeTree_known built
  · intro known
    obtain ⟨nodes, built⟩ := bounds.tree.getFilteredNodeTree_exists bounds.lower known
    exact bounds.getHead_exists gloas fit fits weights built bounds.checkpoint within bounds.held
      bounds.heads bounds.registered


/-! ## Before Gloas: the head with interleaved invalid payload removals -/

section InvalidPayloadRuns

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {after : Store preset fork}

/-- The largest epoch whose first slot fits 64 bits. -/
private def lastStartEpoch (preset : Preset) : ℕ := (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat

/-- The epoch of any state is at most the last start epoch. -/
private theorem epoch_le_lastStartEpoch (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat ≤ lastStartEpoch preset := by
  have := state.slot.toNat_lt
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div, lastStartEpoch]
  exact Nat.div_le_div_right (by omega)

/-- A state of the invariant has its justified and finalized epochs within the last start epoch. -/
private theorem checkpoints_le_lastStartEpoch {state : BeaconState preset fork}
    (holds : Invariant state) :
    state.currentJustifiedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      state.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset := by
  have j := UInt64.le_iff_toNat_le.mp
    (UInt64.le_trans holds.settled (getPreviousEpoch_le state))
  have f := UInt64.le_iff_toNat_le.mp (finalized_le_currentJustified holds.ordered)
  have := epoch_le_lastStartEpoch state
  omega

/-- So do both checkpoints after justification and finalization on such a state. -/
private theorem pulled_le_lastStartEpoch {state pulled : BeaconState preset fork}
    (holds : Invariant state)
    (pulledOk : processJustificationAndFinalization state = .ok pulled) :
    pulled.currentJustifiedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      pulled.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset := by
  obtain ⟨ordered, -, le, -⟩ :=
    processJustificationAndFinalization_invariant holds.ordered holds.settled pulledOk
  have j := UInt64.le_iff_toNat_le.mp le
  have f := UInt64.le_iff_toNat_le.mp (finalized_le_currentJustified ordered)
  have := epoch_le_lastStartEpoch state
  omega

/-- What each store of a run with removals keeps, so that its head can be computed. -/
private structure HeadRunBounds (config : Config) (anchorState : BeaconState preset fork)
    (store : Store preset fork) : Prop where
  /-- Each latest vote names a held block. -/
  votes : ∀ {v : ValidatorIndex} {message : LatestMessage fork},
    store.latestMessages[v]? = some message → ∃ block, store.blocks[message.root]? = some block
  /-- The boosted root is zero or a held block. -/
  boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
    ∃ block, store.blocks[store.proposerBoostRoot]? = some block
  /-- Each held state keeps the invariant of the state transition. -/
  holds : store.StatesHold
  /-- Each held block has an unrealized justification within the last start epoch. -/
  unrealized : ∀ (root : Root) (block : BeaconBlock preset fork),
    store.blocks[root]? = some block →
    ∃ c, store.unrealizedJustifications[root]? = some c ∧ c.epoch.toNat ≤ lastStartEpoch preset
  /-- The finalized epoch is within the last start epoch. -/
  finalized : store.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset
  /-- So is the unrealized finalized epoch. -/
  unrealizedFinalized : store.unrealizedFinalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset
  /-- The finalized epoch is at or after the epoch of the anchor state. -/
  anchorFinalized : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch
  /-- The clock reads a slot. -/
  clock : ∃ slot, store.getCurrentSlot config = .ok slot

/-- The store built from the anchor keeps the bounds. -/
private theorem headRunBounds_anchor (sound : Invariant anchorState)
    (positive : 0 < config.SLOT_DURATION_MS)
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    HeadRunBounds config anchorState store := by
  have clock := getCurrentSlot_getForkchoiceStore positive made
  obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
  simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
    pure, Except.pure] at made
  subst made
  have small := epoch_le_lastStartEpoch anchorState
  refine ⟨fun found => ?_, .inl rfl, fun {r s} found => ?_, fun r b found => ?_, small, small,
    UInt64.le_refl _, ⟨_, clock⟩⟩
  · simp at found
  · rw [getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      exact found ▸ sound
    · simp [same] at found
  · rw [getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · exact ⟨{ epoch := getCurrentEpoch anchorState, root := r }, by simp [same], small⟩
    · simp [same] at found

/-- Before Gloas, an invalid payload removal keeps the bounds. -/
private theorem HeadRunBounds.removal (before : fork < .glamsterdam)
    (bounds : HeadRunBounds config anchorState store) {block : BeaconBlock preset fork}
    {latest : Option Hash32} (invalidated : store.onInvalidPayload block latest = .ok after) :
    HeadRunBounds config anchorState after := by
  rcases onInvalidPayload_eq invalidated with rfl | ⟨-, first, removed⟩ | ⟨gloas, -⟩
  · exact bounds
  · rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
    · exact bounds
    -- A surviving block is not among the removed roots.
    have out : ∀ {r : Root} {b : BeaconBlock preset fork},
        (store.removeBlocks roots).blocks[r]? = some b → roots.contains r = false := by
      intro r b found
      cases hit : roots.contains r
      · rfl
      · rw [removeBlocks_blocks, hit] at found
        cases found
    have keep : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
        roots.contains r = false → (store.removeBlocks roots).blocks[r]? = some b := by
      intro r b found stays
      rw [removeBlocks_blocks, stays]
      simpa using found
    refine ⟨fun f => ?_, ?_, fun {r s} f => ?_, fun r b f => ?_, bounds.finalized,
      bounds.unrealizedFinalized, bounds.anchorFinalized, bounds.clock⟩
    · rw [removeBlocks_latestMessages] at f
      obtain ⟨found, kept⟩ := Option.filter_eq_some_iff.mp f
      obtain ⟨b, held⟩ := bounds.votes found
      exact ⟨b, keep held (by simpa using kept)⟩
    · rw [removeBlocks_proposerBoostRoot]
      cases hit : roots.contains store.proposerBoostRoot
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases bounds.boost with zero | ⟨b, held⟩
        · exact .inl zero
        · exact .inr ⟨b, keep held hit⟩
      · simp
    · rw [removeBlocks_blockStates] at f
      split at f
      · cases f
      · exact bounds.holds f
    · obtain ⟨c, found, small⟩ := bounds.unrealized r b (blocks_of_removeBlocks f)
      refine ⟨c, ?_, small⟩
      rw [removeBlocks_unrealizedJustifications, out f]
      simpa using found
  · exact absurd gloas (Nat.not_le_of_lt before)

/-- One per-slot tick keeps the maps, the epoch bounds and a held or zero boosted root. -/
private theorem onTickPerSlot_keeps {blocks : Std.TreeMap Root (BeaconBlock preset fork)}
    {justifications : Std.TreeMap Root Checkpoint} {s s' : Store preset fork} {timeMs : UInt64}
    -- The store holds the given maps, bounded finalized epochs, and a zero or held boosted root.
    (holds : s.blocks = blocks ∧ s.unrealizedJustifications = justifications ∧
      s.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      s.unrealizedFinalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ b, s.blocks[s.proposerBoostRoot]? = some b))
    -- One per-slot tick succeeds on the store.
    (ticked : s.onTickPerSlot config timeMs = .ok s') :
    -- The maps, epoch bounds, and boosted root property all hold after the tick.
    s'.blocks = blocks ∧ s'.unrealizedJustifications = justifications ∧
      s'.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      s'.unrealizedFinalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨
        ∃ b, s'.blocks[s'.proposerBoostRoot]? = some b) := by
  obtain ⟨b0, u0, f0, uf0, boost0⟩ := holds
  obtain ⟨-, -, -, bEq, -, moved, movedEq, same, uEq⟩ := onTickPerSlot_frame ticked
  have fin : s'.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      s'.unrealizedFinalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset := by
    rw [same.finalized, same.unrealizedFinalized]
    rcases movedEq with rfl | rfl
    · exact ⟨f0, uf0⟩
    · simp only [updateCheckpoints_eq, Checkpoint.toNat_epoch_ite]
      omega
  refine ⟨bEq.trans b0, uEq.trans u0, fin.1, fin.2, ?_⟩
  rcases onTickPerSlot_boost ticked with keep | zero
  · rw [keep, bEq]
    exact boost0
  · exact .inl zero

/-- A tick keeps the bounds. -/
private theorem HeadRunBounds.tick (bounds : HeadRunBounds config anchorState store)
    {timeMs : UInt64} (ticked : store.onTick config timeMs = .ok after) :
    HeadRunBounds config anchorState after := by
  obtain ⟨tickSlot, caught, slotOk, caughtUp, last⟩ := onTick_ok ticked
  obtain ⟨-, advance, blocks, states⟩ := onTick_frame ticked
  obtain ⟨-, uEq, fin, ufin, boost⟩ := onTickPerSlot_keeps
    (tickToSlot_preserves (fun holds step => onTickPerSlot_keeps holds step)
      ⟨rfl, rfl, bounds.finalized, bounds.unrealizedFinalized, bounds.boost⟩ caughtUp) last
  have messages := (onTick_checkpointStates_latestMessages ticked).2
  refine ⟨fun f => ?_, boost, StatesHold.of_eq bounds.holds states, fun r b f => ?_, fin, ufin,
    UInt64.le_trans bounds.anchorFinalized advance.2.epoch_le, ⟨tickSlot, ?_⟩⟩
  · rw [messages] at f
    rw [blocks]
    exact bounds.votes f
  · rw [uEq]
    exact bounds.unrealized r b (blocks ▸ f)
  · rw [getCurrentSlot_onTick ticked]
    exact slotOk

/-- An attestation keeps the bounds. -/
private theorem HeadRunBounds.attestation (bounds : HeadRunBounds config anchorState store)
    {checks : SignatureChecks} {attestation : Attestation preset fork} {isFromBlock : Bool}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    HeadRunBounds config anchorState after := by
  obtain ⟨advance, blocks, states, same, uEq⟩ := onAttestation_frame attested
  obtain ⟨slot, slotOk⟩ := bounds.clock
  refine ⟨fun f => ?_, ?_, StatesHold.of_eq bounds.holds states, fun r b f => ?_, ?_, ?_,
    UInt64.le_trans bounds.anchorFinalized advance.2.epoch_le,
    ⟨slot, (onAttestation_sameClock attested).getCurrentSlot ▸ slotOk⟩⟩
  · rcases onAttestation_latestMessages_cases attested f with old | ⟨rfl, origin⟩
    · rw [blocks]
      exact bounds.votes old
    · obtain ⟨b, found, -⟩ := origin.voted
      exact ⟨b, found⟩
  · rw [onAttestation_boost attested, blocks]
    exact bounds.boost
  · rw [uEq]
    exact bounds.unrealized r b (blocks ▸ f)
  · rw [same.finalized]
    exact bounds.finalized
  · rw [same.unrealizedFinalized]
    exact bounds.unrealizedFinalized

/-- An attester slashing keeps the bounds. -/
private theorem HeadRunBounds.attesterSlashing (bounds : HeadRunBounds config anchorState store)
    {checks : SignatureChecks} {slashing : AttesterSlashing preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    HeadRunBounds config anchorState after := by
  obtain ⟨advance, blocks, states, same, uEq⟩ := onAttesterSlashing_frame slashed
  have messages := (onAttesterSlashing_checkpointStates_latestMessages slashed).2
  obtain ⟨slot, slotOk⟩ := bounds.clock
  refine ⟨fun f => ?_, ?_, StatesHold.of_eq bounds.holds states, fun r b f => ?_, ?_, ?_,
    UInt64.le_trans bounds.anchorFinalized advance.2.epoch_le,
    ⟨slot, (onAttesterSlashing_sameClock slashed).getCurrentSlot ▸ slotOk⟩⟩
  · rw [messages] at f
    rw [blocks]
    exact bounds.votes f
  · rw [onAttesterSlashing_boost slashed, blocks]
    exact bounds.boost
  · rw [uEq]
    exact bounds.unrealized r b (blocks ▸ f)
  · rw [same.finalized]
    exact bounds.finalized
  · rw [same.unrealizedFinalized]
    exact bounds.unrealizedFinalized

/-- A block keeps the bounds. -/
private theorem HeadRunBounds.block (bounds : HeadRunBounds config anchorState store)
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    HeadRunBounds config anchorState after := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
  · exact bounds
  have new : store.blocks[blockRoot]? = none :=
    Std.TreeMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.mpr known)
  have blocks := run.blocks
  have holds : after.StatesHold := onBlock_statesHold bounds.holds added
  -- The tip pulled up to the end of its epoch.
  obtain ⟨-, -, pStates, -, st, counted, stFound, countedOk, moved, movedEq, same, uEq⟩ :=
    computePulledUpTip_frame run.pulledOk
  have countedSmall := pulled_le_lastStartEpoch (holds (by rw [pStates]; exact stFound)) countedOk
  -- The state after the new block, and so its finalized epoch, keeps the bounds.
  have stateSmall := checkpoints_le_lastStartEpoch (state := run.state)
    (holds (root := blockRoot) (by rw [run.blockStates, getElem?_insert_root]; simp))
  have boostedSame := run.boosted_sameCheckpoints
  have fin : after.finalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset ∧
      after.unrealizedFinalizedCheckpoint.epoch.toNat ≤ lastStartEpoch preset := by
    rw [same.finalized, same.unrealizedFinalized]
    have f0 := bounds.finalized
    have u0 := bounds.unrealizedFinalized
    rw [← boostedSame.finalized] at f0
    rw [← boostedSame.unrealizedFinalized] at u0
    rcases movedEq with rfl | rfl <;>
      simp only [updateCheckpoints_eq, updateUnrealizedCheckpoints_eq,
        Checkpoint.toNat_epoch_ite] <;> omega
  refine ⟨fun f => ?_, ?_, holds, fun r b f => ?_, fin.1, fin.2,
    UInt64.le_trans bounds.anchorFinalized (onBlock_checkpointsAdvance added).2.epoch_le, ?_⟩
  · rw [(onBlock_checkpointStates_latestMessages added).2] at f
    obtain ⟨b, found⟩ := bounds.votes f
    exact ⟨b, onBlock_blocks_of_found added found⟩
  · rw [computePulledUpTip_boost run.pulledOk, updateCheckpoints_boost, blocks]
    rcases updateProposerBoostRoot_boost run.boostedOk with keep | inserted
    · rw [keep, recordBlockTimeliness_boost run.recordedOk, run.votedEq]
      rcases bounds.boost with zero | ⟨b, held⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ store.proposerBoostRoot := fun eq => by
          rw [eq, held] at new
          cases new
        exact ⟨b, by rw [getElem?_insert_root]; simp only [fresh, ↓reduceIte]; exact held⟩
    · right
      exact ⟨signed.message, by rw [inserted, getElem?_insert_root]; simp⟩
  · rw [blocks, getElem?_insert_root] at f
    rw [uEq, getElem?_insert_root, updateCheckpoints_unrealizedJustifications,
      run.boosted_unrealizedJustifications]
    split at f
    · rename_i hit
      exact ⟨counted.currentJustifiedCheckpoint, by simp only [hit, ↓reduceIte], countedSmall.1⟩
    · rename_i miss
      simp only [miss, ↓reduceIte]
      exact bounds.unrealized r b f
  · obtain ⟨slot, slotOk⟩ := bounds.clock
    exact ⟨slot, (onBlock_sameClock added).getCurrentSlot ▸ slotOk⟩

/-- Before Gloas, every store of a run with removals keeps the bounds. -/
private theorem ReachableWithInvalidPayloads.headRunBounds (before : fork < .glamsterdam)
    (sound : Invariant anchorState) (positive : 0 < config.SLOT_DURATION_MS)
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store) :
    HeadRunBounds config anchorState store := by
  induction reach with
  | anchor made => exact headRunBounds_anchor sound positive made
  | tick _ ticked ih => exact ih.tick ticked
  | block _ added ih => exact ih.block added
  | attestation _ attested ih => exact ih.attestation attested
  | attesterSlashing _ slashed ih => exact ih.attesterSlashing slashed
  | @payloadAttestation _ _ _ gloas _ _ _ _ _ => exact absurd gloas (Nat.not_le_of_lt before)
  | @envelope _ _ _ _ gloas _ _ _ _ => exact absurd gloas (Nat.not_le_of_lt before)
  | invalidPayload _ invalidated ih => exact ih.removal before invalidated

/-- Before Gloas, a store with interleaved removals has a head iff it holds its justified block. -/
theorem ReachableWithInvalidPayloads.getHead_ok_iff_of_lt_gloas
    -- The fork precedes Gloas.
    (before : fork < .glamsterdam)
    -- The handlers build the store from the anchor, with invalid payloads removed at any point.
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The parent root of the anchor block names no held block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Each slot has positive duration.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The proposer boost score fits in 64 bits under the active stake cap.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- Active stake in that state is at most `2 * 10^17` Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The store has a head exactly when it holds its justified block.
    (∃ head, store.getHead config = .ok head) ↔
      store.blocks.contains store.justifiedCheckpoint.root = true := by
  have bounds := reach.headRunBounds before sound positive
  have lower := reach.parentsBelow anchorSlot unknown
  -- The current epoch and the first slot of the finalized epoch.
  obtain ⟨slot, slotOk⟩ := bounds.clock
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    unfold Store.getCurrentStoreEpoch
    rw [slotOk]
    rfl
  have lastMul : lastStartEpoch preset * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 - 1 :=
    Nat.div_mul_le_self _ _
  have lastTwo : lastStartEpoch preset * 2 ≤ lastStartEpoch preset * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_left _ twoSlots
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have small : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ bounds.finalized) lastMul)
        (by omega)
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt small⟩
  -- The anchor block, the lowest held block, sits at an epoch start at or below that boundary.
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp bounds.anchorFinalized)
  -- Each held block has a voting source two epochs below the top of 64 bits.
  have tree : TreeBounds config store := by
    refine ⟨_, boundary, epochOk, boundaryOk, fun r b found orphan => ?_, fun r b found => ?_⟩
    · obtain ⟨-, _, -, anchorFound⟩ := reach.anchor_of_known anchorSlot found
      exact UInt64.le_trans (reach.orphans_le anchorSlot found orphan anchorFound) aboveAnchor
    have blockOk : store.block r = .ok b := Store.block_ok_iff.mpr found
    unfold Store.getVotingSource
    rw [blockOk, epochOk]
    dsimp only [bind, Except.bind]
    by_cases early : computeEpochAtSlot preset b.slot < computeEpochAtSlot preset slot
    · obtain ⟨c, entry, small⟩ := bounds.unrealized r b found
      rw [ite_eq_left_of_eq_true _ _ (eq_true early), entry]
      exact ⟨c, rfl, by omega⟩
    · obtain ⟨st, stFound, -⟩ := reach.exists_blockState found
      rw [ite_eq_right_of_eq_false _ _ (eq_false early), stFound]
      have := (checkpoints_le_lastStartEpoch (bounds.holds stFound)).1
      exact ⟨st.currentJustifiedCheckpoint, rfl, by omega⟩
  have reads : VoteReads store :=
    ⟨lower, fun _ _ _ _ f orphan other => reach.orphans_le anchorSlot f orphan other, bounds.votes⟩
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  constructor
  · -- Even an empty viable tree requires a block at its starting root.
    intro computed
    obtain ⟨nodes, built, -⟩ := (Store.getHead_ok_iff_of_lt_gloas before).mp computed
    exact filterNodeTree_known built
  · intro known
    obtain ⟨nodes, built⟩ := tree.getFilteredNodeTree_exists lower known
    exact (Store.getHead_ok_iff_of_lt_gloas before).mpr ⟨nodes, built, fun _ _ _ found _ =>
      reads.getWeight_exists before bounds.boost (by omega) fits stateOk bounded found⟩

end InvalidPayloadRuns

end Store

end EthLib.Consensus
