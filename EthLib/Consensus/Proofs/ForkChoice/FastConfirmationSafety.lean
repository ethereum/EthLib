module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep

/-!
# Proofs: the root of each call of the fast confirmation rule lies on later honest heads

The root that an honest call of the rule stores is an ancestor of later up-to-date honest heads.

This holds at every fork before PQ, under the run premises and the obligations of each call.

From Gloas it also takes the head weights, the weak-head bound and room in the registry.

That room is at the anchor, or at genesis in a second form.

That root is on those heads from the start of the following slot through the inclusive time limit.

Otherwise two honest stores collide, or accountable-safety evidence holds.
-/

@[expose] public section
namespace EthLib.Consensus.Models.Network
open Base Uint64 Models Serialization.Ssz SszType ConfirmedCalls

variable {preset : Preset} {fork : Fork} {config : Config}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore preset fork}

section
set_option hygiene false
local notation "S" i:arg x:arg => ((e.world i).state x)
local notation "T" i:arg => ((e.world i).time)
local notation "Ready" i:arg x:arg =>
  UpToDate config .bls sources (T i) ((e.world i).view x) (S i x)

/-- At every fork, an honest call's root is on later up-to-date honest heads, or evidence holds. -/
theorem Execution.confirmedWalk_end_on_honest_heads [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store preset} {g : ForkedBeaconState preset}
    -- Every fork before PQ, Phase 0 included: the drift bound reads the pending deposits and keys.
    (beforePq : fork < .pq)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The first state of the run is a genesis state built from deposits.
    (genesis : Genesis config .bls g)
    -- The genesis time of the anchor state, in milliseconds, is the one of the execution.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The anchor store is the fork-choice store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the start slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header has the anchor block's slot, proposer, parent root and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor's latest header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The execution is synchronous with the delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Blocks delivered with the delay `Δ` pass the remaining block-handler checks by the limit.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- Honest receivers process messages just before and at each slot start up to the limit.
    (prompt : Prompt e limit)
    -- Honest assignment duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- `MIN_SEED_LOOKAHEAD` is at least one.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- `MIN_SEED_LOOKAHEAD + 3` is less than `EPOCHS_PER_HISTORICAL_VECTOR`.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, an assumption on the anchor: its registry leaves room for the deposits.
    -- The room covers a full deposit pass in each epoch through the one after the horizon.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        -- The sum is at most the registry limit, which from Gloas the type alone does not enforce.
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, an assumption on the run: honest justified states bound each weak-head weight.
    -- The bound is 2·10^17 Gwei, over each set of validators active or known to equivocate.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets the conditions of the direct safety proof on slots, roots and mixes.
    (parameters : DirectSafety.Parameters preset)
    -- The Byzantine threshold of the confirmation rule is at most 50 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The effective-balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- By the limit, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- By the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- By the limit, no honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- By the limit, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Each honest checkpoint state read by the limit has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Every run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Eligible held terminal states have more than three halves of one increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run before Altair: the justification of each call's epoch is pinned.
    (pinned : fork < .altair → JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and the preset facts.
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .altair ≤ fork →
      JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        -- Or the guard holds; with the preset facts and other premises, the pin may follow from it.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- A target with an honest quorum at a call is included by the start of the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- For a head with an old block, a voter for the current target is in the read committees.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call.
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call at index `i` of the list, at event `n`, takes the store `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    (obligations : ∀ j m input out,
      -- The call at index `j`, at event `m`, takes `input` to `out`; the list may end at call `i`.
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) 0 limit u optimistic m input out)
    {slot next : Slot} {following : UInt64}
    -- The caller's store is at the slot `slot` at the call.
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    -- That slot has a checked successor `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The start time of `next`, in milliseconds, is representable as `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    -- Take an honest store, up to date at a time from `following` through the limit.
    (∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      -- Its head is `hd`.
      (S k w).getHead config fork = .ok hd →
      -- The confirmed root of the call is an ancestor of that head.
      (S k w).isAncestor fork ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) limit ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores have two runs from the anchor that give direct-safety evidence.
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        -- Or an honest finality conflicts with a held state's justification, with evidence.
        HeldStateFinalityEvidence (e := e) pre limit := by
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl fun _ _ _ _ low high _ _ => absurd (low.trans high) (Nat.not_le_of_lt late)
  -- Otherwise the following slot starts by the limit.
  have followingLe : following.toNat ≤ limit := Nat.le_of_not_lt late
  obtain ⟨atSlot, begin, atSlotOk, -, beginOk, timeEq⟩ := atSlots i n calls.1
  rw [slotOk] at atSlotOk
  cases atSlotOk
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  have le : slot ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
  rw [beginOk] at startOk
  cases startOk
  -- The call is at the start of its slot, so it is no later than the following slot.
  have bound : T n ≤ limit := by
    rw [timeEq]
    exact (UInt64.le_iff_toNat_le.mp startLe).trans followingLe
  rcases e.callInvariant_of_run pre rfl anchorGenesis sync slots minLookahead exitWindow ring
      room weights supply admitted half long maxAligned votes fits prompt windows
      fit anchored anchorSlot anchorBoundary initial rfl increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent
      (fun window => pinned (Nat.lt_of_not_le window)) pinOrGuard
      anchorHeader anchorZero delay byzantine beforePq band
      withdrawDelay caps activation forkWindow included stale reference
      caller confirmationEpoch anchorEpochBefore upToDate atSlots obligations calls bound with
      holds | bad
  · -- The first clause of the call invariant covers the heads, whose ancestry reads their roots.
    refine .inl fun w member k hd low high ready headOk => ?_
    rw [← Store.isAncestor_getHead_root headOk]
    exact holds.1 slot next following slotOk nextOk followingOk (T k) low
      (Nat.lt_succ_of_le high) w member k hd rfl ready headOk
  · exact .inr bad

/-- The confirmed root lies on the heads, or evidence holds, with the room of genesis from Gloas. -/
theorem Execution.confirmedWalk_end_on_honest_heads_of_genesisRoom [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store preset} {g : ForkedBeaconState preset}
    -- Every fork before PQ, as in the anchor form.
    (beforePq : fork < .pq)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The first state of the run is a genesis state built from deposits.
    (genesis : Genesis config .bls g)
    -- The genesis time of the anchor state, in milliseconds, is the one of the execution.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The anchor store is the fork-choice store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the start slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header has the anchor block's slot, proposer, parent root and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor's latest header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The execution is synchronous with the delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Blocks delivered with the delay `Δ` pass the remaining block-handler checks by the limit.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- Honest receivers process messages just before and at each slot start up to the limit.
    (prompt : Prompt e limit)
    -- Honest assignment duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- `MIN_SEED_LOOKAHEAD` is at least one.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- `MIN_SEED_LOOKAHEAD + 3` is less than `EPOCHS_PER_HISTORICAL_VECTOR`.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, the anchor's epoch is at most the epoch after the horizon.
    (anchorInHorizon : .glamsterdam ≤ fork →
      (getCurrentEpoch anchorState).toNat ≤ horizon.toNat + 1)
    -- From Gloas, an assumption on genesis: its registry leaves room for the deposits.
    -- The room covers each epoch and slot through the epoch after the horizon.
    (genesisRoom : .glamsterdam ≤ fork → GenesisRegistryRoom preset g.state (horizon.toNat + 1))
    -- From Gloas the head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, an assumption on the run: honest justified states bound each weak-head weight.
    -- The bound is 2·10^17 Gwei, over each set of validators active or known to equivocate.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets the conditions of the direct safety proof on slots, roots and mixes.
    (parameters : DirectSafety.Parameters preset)
    -- The Byzantine threshold of the confirmation rule is at most 50 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The effective-balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- By the limit, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- By the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- By the limit, no honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- By the limit, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Each honest checkpoint state read by the limit has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Every run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Eligible held terminal states have more than three halves of one increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run before Altair: the justification of each call's epoch is pinned.
    (pinned : fork < .altair → JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and the preset facts.
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .altair ≤ fork →
      JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        -- Or the guard holds; with the preset facts and other premises, the pin may follow from it.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- A target with an honest quorum at a call is included by the start of the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- For a head with an old block, a voter for the current target is in the read committees.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call.
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call at index `i` of the list, at event `n`, takes the store `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    (obligations : ∀ j m input out,
      -- The call at index `j`, at event `m`, takes `input` to `out`; the list may end at call `i`.
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) 0 limit u optimistic m input out)
    {slot next : Slot} {following : UInt64}
    -- The caller's store is at the slot `slot` at the call.
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    -- That slot has a checked successor `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The start time of `next`, in milliseconds, is representable as `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    -- Take an honest store, up to date at a time from `following` through the limit.
    (∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      -- Its head is `hd`.
      (S k w).getHead config fork = .ok hd →
      -- The confirmed root of the call is an ancestor of that head.
      (S k w).isAncestor fork ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) limit ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores have two runs from the anchor that give direct-safety evidence.
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        -- Or an honest finality conflicts with a held state's justification, with evidence.
        HeldStateFinalityEvidence (e := e) pre limit :=
  -- The run from genesis to the anchor carries the room of genesis to the anchor.
  e.confirmedWalk_end_on_honest_heads
    (room := fun gloas => anchorRegistryRoom_of_run pre
      (by have := UInt64.lt_iff_toNat_lt.mp long; simp only [UInt64.toNat_one] at this; omega)
      (anchorInHorizon gloas) (genesisRoom gloas))
    beforePq pre genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync slots fits admitted votes prompt windows fit minLookahead exitWindow ring
    weights supply long parameters half maxAligned increment band delay withdrawDelay caps
    activation forkWindow
    bounded roots absent unslashed ceiling scoreFits enough terminal pinned pinOrGuard byzantine
    included stale reference caller confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

end

end EthLib.Consensus.Models.Network
