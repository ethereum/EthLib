module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.FfgJustification

/-!
# The voters of a call pin the justification

The pin reserve bounds quorum drift even when another store counts the votes on a different branch.

With enough stake left after that drift, the call's voters intersect the justified quorum.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety PinDrift

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
section PinReader

open Serialization.Ssz

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The call target's finalized checkpoint is on the justified chain of another store. -/
private theorem pin_finRead {A B : Store preset}
    -- The caller's store is reachable from the anchor.
    (reachedA : Store.ReachableAt config anchorState anchorBlock A)
    -- The other store is reachable from the anchor.
    (reachedB : Store.ReachableAt config anchorState anchorBlock B)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The caller's store does not hold the parent of the anchor block.
    (unknownParent : A.blocks[anchorBlock.parentRoot]? = none)
    -- A root that both stores hold names the same block in each.
    (same : ∀ (r : Root) (b c : ForkedBeaconBlock preset),
      A.blocks[r]? = some b → B.blocks[r]? = some c → b = c)
    -- The caller's justified chain reads its finalized block at the finalized epoch.
    (chain : A.getCheckpointBlock fork A.justifiedCheckpoint.root A.finalizedCheckpoint.epoch =
      .ok A.finalizedCheckpoint.root)
    -- Per the finality fact, the other store's justified chain reads the caller's finalized block.
    (justifiedRead : B.getCheckpointBlock fork B.justifiedCheckpoint.root
      A.finalizedCheckpoint.epoch =
      .ok A.finalizedCheckpoint.root)
    -- The caller's fork-choice head is `head`.
    {head : ForkChoiceNode} (headOk : A.getHead config fork = .ok head)
    {epoch : Epoch} {target : Checkpoint}
    -- The caller's current epoch is `epoch`.
    (epochOk : A.getCurrentStoreEpoch config = .ok epoch)
    -- The target of the current epoch in the chain of the caller's head is `target`.
    (targetOk : A.getCurrentTarget config fork head.root = .ok target)
    {anc : BeaconState preset fork}
    -- The finalized epoch of `anc` is at most the caller's finalized epoch.
    (ancLe : anc.finalizedCheckpoint.epoch ≤ A.finalizedCheckpoint.epoch)
    -- The target's chain in the caller's store reads the finalized block of `anc` at its epoch.
    (ancRead : A.getCheckpointBlock fork target.root anc.finalizedCheckpoint.epoch =
      .ok anc.finalizedCheckpoint.root)
    -- The caller's finalized epoch is at most its current epoch.
    (finalizedLe : A.finalizedCheckpoint.epoch ≤ epoch) :
    -- The other store's justified chain reads the finalized block of `anc` at its epoch.
    B.getCheckpointBlock fork B.justifiedCheckpoint.root anc.finalizedCheckpoint.epoch =
      .ok anc.finalizedCheckpoint.root := by
  obtain ⟨epoch', block, epochOk', targetRead, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  obtain rfl : epoch' = epoch := Except.ok.inj (epochOk'.symm.trans epochOk)
  -- The head reads the finalized block, as a viable leaf or as the justified block.
  have headRead : A.getCheckpointBlock fork head.root A.finalizedCheckpoint.epoch =
      .ok A.finalizedCheckpoint.root := by
    rcases Store.getHead_viable headOk with viable | ⟨-, same⟩
    · exact reachedA.isViableLeaf_finalized (UInt64.le_of_eq anchorSlot) unknownParent viable
    · rw [congrArg ForkChoiceNode.root same]
      exact chain
  -- The target block reads it too, and so it reads the finalized block of the target state.
  have targetFinalized : A.getCheckpointBlock fork block A.finalizedCheckpoint.epoch =
      .ok A.finalizedCheckpoint.root :=
    (Store.getCheckpointBlock_trans targetRead finalizedLe) ▸ headRead
  -- The block of the target state reads the finalized block of that state.
  have middle : A.getCheckpointBlock fork A.finalizedCheckpoint.root anc.finalizedCheckpoint.epoch =
      .ok anc.finalizedCheckpoint.root := by
    rw [← Store.getCheckpointBlock_trans targetFinalized ancLe]
    exact ancRead
  -- The other store's justified chain reads the caller's finalized block, which it holds.
  obtain ⟨-, finalizedBlock, -, finalizedHeld, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock justifiedRead
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointHeld, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock ancRead
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (reachedA.anchorSlot_le (UInt64.le_of_eq anchorSlot) checkpointHeld)
      checkpointLe
  -- The two stores agree on their blocks, so the earlier read passes to the other store.
  have received := Store.getCheckpointBlock_of_same_blocks reachedB same boundaryOk aboveAnchor
    ⟨finalizedBlock, finalizedHeld⟩ middle
  rw [Store.getCheckpointBlock_trans justifiedRead ancLe]
  exact received

/-- The pin's guard holds at the finalized state for the head selected by each honest store.

Before Electra it also bounds twice the ceiling and previous-only stake by three times the floor.

The guard uses the epoch of the pulled-up head state.

It is asked only within the withdrawal delay from the finalized state, where the proof reads it.

Until the target state's finality advances past the anchor, its finalized state is the anchor. -/
def PinGuarded (last : ℕ) : Prop :=
  ∀ u ∈ J, ∀ n (node : ForkChoiceNode) (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config fork = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok ⟨fork, pulled⟩ →
    ((e.world n).state u).getCurrentTarget config fork node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some ⟨fork, anc⟩ →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some ⟨fork, fin⟩) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    pinGuardAt config ⟨fork, fin⟩ (getCurrentEpoch pulled).toNat

/-- Past the withdrawal delay the reserve covers three times the stake of any active voters. -/
private theorem voterStake_le_deepReserve {pulled anc fin : BeaconState preset fork}
    {voters : Finset ValidatorIndex} (indexable : pulled.RegistryIndexable)
    (active : voters ⊆ activeVoters pulled)
    (deep : ¬ (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    3 * stake (fun v => balanceAt pulled v.toNat) voters ≤ pinReserve config pulled anc fin := by
  let t := pinTerms config pulled anc fin
  have fall (i : ℕ) : t.fall i = balanceAt pulled i := by
    change (if _ then balanceAt pulled i - t.floorC i else balanceAt pulled i) = _
    exact ite_eq_right deep
  have sumLe := voters_sum_le (voters := voters) (positions := t.positions.filter
    fun i => t.current i = true) (balanceAt pulled) fun v hv => by
      obtain ⟨w, found, enabled⟩ :=
        (mem_getActiveValidatorIndices_of_indexable indexable).mp
          (List.mem_toFinset.mp (active hv))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
        isActiveAt_eq_true_iff.mpr ⟨w, found, enabled⟩⟩
  have charge (s : PinTerms preset) :
      3 * (∑ i ∈ s.positions with s.current i = true, s.fall i) ≤ s.total := by
    unfold PinTerms.total
    omega
  have bound := charge t
  simp only [fall] at bound
  change 3 * (∑ v ∈ voters, balanceAt pulled v.toNat) ≤ t.total
  omega

/-- The voters of a call pin the justified checkpoints of the call's epoch. -/
theorem justifiedPinned_of_setting [DecidablePred (· ∈ J)] {anchor : Store preset}
    {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch} {margin first last : ℕ}
    -- Honest stores check signatures with BLS.
    (bls : checks = .bls)
    -- The store of the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts as the store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- The anchor header matches the anchor block in its slot, proposer, parent and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- Genesis reaches the anchor state by the run `pre`.
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores do not hold the parent of the anchor.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, honest stores have current epochs within the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Through `last`, every run to an honest held state meets the stake floor at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, honest held states of epochs 2 to `horizon + 1` stake over 3/2 increments.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Through `last`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) last)
    -- Through `last`, honest justified chains read each honest finalized checkpoint they reach.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The pin's guard holds at the selected head's finalized state, within the withdrawal delay.
    (guarded : PinGuarded (e := e) last)
    -- The theorem covers every fork from Altair before PQ.
    -- The pin reads BLS keys and sync committees, which PQ rewrites and removes.
    (altair : .altair ≤ fork)
    (beforePq : fork < .pq)
    -- From Gloas, the anchor's registry has room for each epoch's deposits through `horizon + 1`.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The horizon is before the epoch of the next fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The increment is positive and at most the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The seed lookahead is at least three epochs, so activity is fixed three epochs ahead.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets each preset fact that the pin and its drift bound read.
    (facts : PinPresetFacts preset) :
    -- Voters over a third of total, margin and reserve sign later checkpoints, or stores collide.
    JustifiedPinned (e := e) anchorEpoch margin first last := by
  subst bls
  have keys := pre.not_legacyKeyCollision_of_lt_pq beforePq
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  intro u caller n head pulled total epoch voters callTime headRead pulledOk totalOk epochOk
    target anc fin targetOk ancOk finHeld finAnchor votersOk quorum w receiver k slot _ high
    _ slotOk justifiedEpoch afterAnchorEpoch
  have slots := Store.slotDuration_pos slotOk
  have heldEarly := Execution.heldStatesBeforeUpgrade_of_bounded (e := e) anchored start
    anchorSlot slots positive forkWindow bounded
  obtain agree | collision := Execution.blocksAgree_or_collision (e := e) last
  swap
  · exact .inr collision
  left
  obtain ⟨node, nodeOk, rfl⟩ := headRead
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  have anchorEpochEq : getCurrentEpoch anchorState = anchorEpoch := by
    rw [← anchorEpochOk, anchorRun.justifiedCheckpointOk]
  have later : getCurrentEpoch anchorState <
      ((e.world k).state w).justifiedCheckpoint.epoch := by
    rw [anchorEpochEq, justifiedEpoch]
    exact afterAnchorEpoch
  have reachedA := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have reachedB := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  have nonzeroA := roots u caller n callTime
  have targetEpoch : target.epoch = epoch := Store.epoch_eq_of_getCurrentTarget epochOk targetOk
  -- The caller's finalized epoch is at most its store's epoch, which is the receiver's justified.
  have finalizedLe : ((e.world n).state u).finalizedCheckpoint.epoch ≤ epoch :=
    UInt64.le_trans (reachedA.reachable.finalized_le_justified sound)
      (reachedA.forwardReachable.justified_epoch_le_current sound slots
        (UInt64.le_of_eq anchorSlot) epochOk).1
  have justifiedLe : ((e.world n).state u).finalizedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch := justifiedEpoch ▸ finalizedLe
  have ancLe : anc.finalizedCheckpoint.epoch ≤ ((e.world n).state u).finalizedCheckpoint.epoch :=
    ((reachedA.reachable.ordered_finalized sound).2) ancOk
  obtain ⟨-, -, -, ancReads⟩ :=
    Store.ReachableAt.finalizedState_of_blockState reachedA.reachable sound anchorSlot parameters
      nonzeroA ancOk
  have signed := Execution.justifiedSigned_at (epoch := getCurrentEpoch anchorState) anchored
    start anchorSlot anchorHeader anchorZero slots parameters delay genesis pre keys roots
    absent
    heldEarly bounded enough terminal (UInt64.le_refl _) receiver high slotOk later
    (· ∈ voters)
    fun root base state totalC held shape rootRead _ justifiedLe' near inside totalOkC => by
    -- The receiver's chain at the counting root passes the finalized block of the target state.
    have finReadRoot : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world k).state w).getCheckpointBlock fork root anc.finalizedCheckpoint.epoch =
          .ok anc.finalizedCheckpoint.root := by
      intro laterAnc
      have justifiedRead := pin_finRead reachedA.reachable reachedB.reachable anchorSlot
        (absent u caller n callTime) (agree u caller w receiver n k callTime high)
        (finality u caller u caller n n callTime callTime
          (reachedA.reachable.finalized_le_justified sound))
        (finality u caller w receiver n k callTime high justifiedLe) nodeOk epochOk targetOk ancLe
        (ancReads laterAnc) finalizedLe
      rw [Store.getCheckpointBlock_trans rootRead (UInt64.le_trans ancLe justifiedLe)]
      exact justifiedRead
    have counts : CountedState ((e.world k).state w) config state :=
      ⟨root, base, held, shape.imp id fun ⟨slot', childRoot, child, found, parent, le, ok⟩ =>
        ⟨.bls, slot', childRoot, child, found, parent, le, ok⟩⟩
    obtain ⟨pulledEpoch, ⟨anchorToFin⟩, split, ⟨toFin⟩, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩,
        finalizedS, laterS⟩ :=
      setting_runs_of_call anchored start anchorSlot positive genesis pre
        forkWindow bounded caller callTime pulledOk targetOk
        ancOk finHeld finAnchor ancReads receiver high (agree u caller w receiver n k callTime high)
        held
        (shape.imp id fun ⟨slot', _, _, _, _, _, ok⟩ => ⟨slot', ok⟩) finReadRoot
        (by rw [targetEpoch, ← justifiedEpoch]; exact justifiedLe')
        (UInt64.le_iff_toNat_le.mpr inside)
    have nearPulled : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
      rw [pulledEpoch, targetEpoch]
      rw [justifiedEpoch] at near
      exact near
    -- A call deeper than the withdrawal delay has a reserve above its voters' stake.
    by_cases lag : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
    swap
    · have pulledRun := (toFin.append fromFin).append toPulled
      have bound := voterStake_le_deepReserve (pulled := pulled) (anc := anc)
        (run_justified_separated pulledRun genesis).1.registryIndexable
        (fun {_} hv => (votersOk _ hv).2) lag
      omega
    have guard := guarded u caller n node pulled anc fin target callTime nodeOk pulledOk targetOk
      ancOk finHeld finAnchor lag
    -- From Gloas the anchor's room covers the finalized registry through the epoch after the call.
    have finRoom : .glamsterdam ≤ fork → fin.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          ((getCurrentEpoch pulled).toNat + 1 - (getCurrentEpoch fin).toNat) ≤ 2 ^ 40 := by
      intro gloas
      obtain ⟨anchorFin, size⟩ := run_validators_size_le_of_gloas (x := ⟨fork, anchorState⟩)
        gloas anchorToFin (Nat.le_refl _)
      have finPulled := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps (fromFin.append toPulled).chainSteps)
      have pulledHorizon : (getCurrentEpoch pulled).toNat ≤ horizon.toNat := by
        rw [pulledEpoch, targetEpoch]
        exact UInt64.le_iff_toNat_le.mp (bounded u caller n epoch callTime epochOk)
      have joined : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            ((getCurrentEpoch fin).toNat - (getCurrentEpoch anchorState).toNat) +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            ((getCurrentEpoch pulled).toNat + 1 - (getCurrentEpoch fin).toNat) ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by simp only at anchorFin finPulled; omega)
      have limit := facts.registryLimit
      have anchored := room gloas
      simp only at size
      omega
    have setting : Setting config .bls g split fin pulled anc state voters :=
      ⟨genesis, ⟨toFin⟩, ⟨fromFin⟩, ⟨toPulled⟩, ⟨toCounted⟩,
        altair, beforePq, finRoom, bands, caps, exitWindow,
        parameters, maxAligned, twoSlots,
        lag, ⟨total, totalOk⟩, facts, guard, finalizedS, laterS,
        nearPulled,
        fun v member => ⟨(votersOk v member).2,
          unslashed w receiver k state high counts v (votersOk v member).1⟩⟩
    have pin := PinDrift.le_pinReserve setting totalOkC totalOk
    have splitStake := Finset.sum_filter_add_sum_filter_not (quorumVoters state) (· ∈ voters)
      (fun v => balanceAt state v.toNat)
    unfold Models.stake at pin quorum ⊢
    beta_reduce at pin quorum ⊢
    omega
  obtain ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩ := signed
  exact ⟨v, voter, i, before, m, sent, data, member, target', slotLt⟩

section Deployed

variable [DecidablePred (· ∈ J)] {anchor : Store preset} {g : ForkedBeaconState preset}
  {horizon anchorEpoch : Epoch} {margin first last : ℕ}
  (bls : checks = .bls)
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
  (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
    anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
    anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
    SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
  (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
  (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
  (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
  (bounded : HonestStoreEpochsBounded (e := e) horizon last)
  (enough : HeldRunStakeFloor (e := e) pre horizon last)
  (terminal : HeldTerminalStakeFloor (e := e) horizon last)
  (unslashed : HonestCountedStatesUnslashed (e := e) last)
  (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
    ((e.world i).state a).finalizedCheckpoint.epoch ≤
      ((e.world j).state b).justifiedCheckpoint.epoch →
    ((e.world j).state b).getCheckpointBlock fork ((e.world j).state b).justifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
        .ok ((e.world i).state a).finalizedCheckpoint.root)
  (guarded : PinGuarded (e := e) last)
  (altair : .altair ≤ fork)
  -- Before PQ: the pin reads BLS keys and sync committees.
  (beforePq : fork < .pq)
  -- From Gloas, an assumption on the anchor: its registry has room past the horizon.
  (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
  (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)

include bls anchored start anchorSlot anchorEpochOk anchorHeader anchorZero genesis pre roots
  absent bounded enough terminal unslashed finality guarded altair beforePq room forkWindow

/-- On the mainnet preset, the voters of a call pin the justified checkpoints of its epoch.

From Altair before PQ this assumes cross-store finality and the guard for the selected head.

From Gloas it also assumes the anchor's registry room. -/
theorem justifiedPinned_of_setting.mainnet (mainnet : preset = Preset.mainnet) :
    JustifiedPinned (e := e) anchorEpoch margin first last := by
  subst mainnet
  exact justifiedPinned_of_setting bls anchored start anchorSlot anchorEpochOk anchorHeader
    anchorZero ⟨by decide, by decide, by decide⟩ Preset.inclusionDelayPositive_mainnet
    genesis pre roots absent bounded enough terminal unslashed finality guarded altair beforePq
    room forkWindow Preset.incrementWithinUpwardBand_mainnet CapOrder.mainnet
    Preset.seedLookaheadAtLeastThree_mainnet maxEffectiveBalancesAligned_mainnet (by decide)
      PinPresetFacts.mainnet

/-- On the minimal preset, the voters of a call pin the justified checkpoints of its epoch.

From Altair before PQ this assumes cross-store finality and the guard for the selected head.

From Gloas it also assumes the anchor's registry room. -/
theorem justifiedPinned_of_setting.minimal (minimal : preset = Preset.minimal) :
    JustifiedPinned (e := e) anchorEpoch margin first last := by
  subst minimal
  exact justifiedPinned_of_setting bls anchored start anchorSlot anchorEpochOk anchorHeader
    anchorZero ⟨by decide, by decide, by decide⟩ Preset.inclusionDelayPositive_minimal
    genesis pre roots absent bounded enough terminal unslashed finality guarded altair beforePq
    room forkWindow Preset.incrementWithinUpwardBand_minimal CapOrder.minimal
    Preset.seedLookaheadAtLeastThree_minimal maxEffectiveBalancesAligned_minimal (by decide)
      PinPresetFacts.minimal

end Deployed

section

variable {Δ time : ℕ} {anchor : Store preset} {horizon : Epoch} {margin : ℕ}
  {g : ForkedBeaconState preset}
  -- The anchor and its store: every honest store starts there, at an epoch boundary.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (start : ∀ a ∈ J, e.start a = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
  -- The delay fits a slot, and honest stores agree on duty windows.
  (fits : DelayFits fork config genesisTimeMs Δ)
  (windows : AssignmentWindowAgreement (e := e) time) (params : DirectSafety.Parameters preset)
  -- Through the limit, honest stores hold only blocks with nonzero state roots.
  (roots : HeldBlockStateRootsNonzero (e := e) time)
  -- Through the limit, no honest store holds the anchor's parent.
  (absent : AnchorParentAbsent (e := e) time)
  -- The anchor state comes from genesis by a run.
  (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
  -- Honest store epochs are within the horizon, with the run and terminal stake floors.
  (storeBound : HonestStoreEpochsBounded (e := e) horizon time)
  (enough : HeldRunStakeFloor (e := e) pre horizon time)
  (terminal : HeldTerminalStakeFloor (e := e) horizon time)
  {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
  {head : ForkChoiceNode} {origin : Root} {target : Checkpoint}
  -- The caller's head passes the no-conflict test for its current target.
  (headOk : ((e.world n).state u).getHead config fork = .ok head)
  (check : ((e.world n).state u).willNoConflictingCheckpointBeJustified config fork head.root =
    .ok true)
  (targetOk : ((e.world n).state u).getCurrentTarget config fork head.root = .ok target)
  -- The call's count is reserved, and the target is after the anchor's justified epoch.
  (reserved : ReservedTargetVotes (e := e) margin u n head.root)
  (afterAnchor : anchor.justifiedCheckpoint.epoch < target.epoch)
  -- The call is at the start of its slot.
  {callSlot : Slot} {callBegin : UInt64}
  (callOk : ((e.world n).state u).getCurrentSlot config = .ok callSlot)
  (callBeginOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callBegin)
  (atCall : (e.world n).time = callBegin.toNat)
  -- The origin is a block of the target epoch on the caller's head chain.
  (originEpochOk : ((e.world n).state u).getBlockEpoch origin = .ok target.epoch)
  (descends : ((e.world n).state u).isAncestor fork ⟨head.root, .pending⟩ ⟨origin, .pending⟩ =
    .ok true)
  -- Up-to-date honest heads descend from the origin from the call through the next epoch's start.
  {nextEpoch : Epoch} {first : Slot} {begin : UInt64}
  (nextOk : addChecked target.epoch 1 = .ok nextEpoch)
  (firstOk : computeStartSlotAtEpoch preset nextEpoch = .ok first)
  (beginOk : computeTimeAtSlotMs config genesisTimeMs first = .ok begin)
  (covers : HonestHeadsCover (e := e) origin (e.world n).time (begin.toNat + 1))
  -- The caller and receiver events are both by the limit, in either order.
  (callBound : (e.world n).time ≤ time) (byTime : (e.world k).time ≤ time)
  -- The receiver is up to date, and its justified checkpoint is of the target epoch.
  (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
    ((e.world k).state w))
  (sameEpoch : ((e.world k).state w).justifiedCheckpoint.epoch = target.epoch)
include anchored start anchorSlot anchorBoundary fits windows params roots absent genesis pre
  storeBound enough terminal caller receiver headOk check targetOk reserved afterAnchor callOk
  callBeginOk atCall originEpochOk descends nextOk firstOk beginOk covers callBound byTime
  ready sameEpoch

/-- From Altair, the setting gives the main theorem's pin and held-state fork bound. -/
theorem Execution.justified_eq_currentTarget_of_noConflictingCheckpoint_of_setting
    [DecidablePred (· ∈ J)]
    -- Honest stores check signatures with BLS.
    (bls : checks = .bls)
    -- The anchor header matches the anchor block except for its zero state root.
    (header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor header is zero.
    (zero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- Through the limit, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- Each honest justified chain reads each honest finalized checkpoint whose epoch it reaches.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ time → (e.world j).time ≤ time →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock fork ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The pin guard holds through the limit.
    (guarded : PinGuarded (e := e) time)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- Before PQ: the pin reads BLS keys and sync committees.
    (beforePq : fork < .pq)
    -- From Gloas, an assumption on the anchor: its registry has room past the horizon.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The horizon is before the epoch of the next fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The increment is positive and at most the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The seed lookahead is at least three epochs, so activity is fixed three epochs ahead.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets each preset fact that the pin and its drift bound read.
    (facts : PinPresetFacts preset) :
    -- With the main theorem's other premises, the receiver's justified checkpoint is the target.
    ((e.world k).state w).justifiedCheckpoint = target ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) time ∨
      -- Or two honest stores hold different (unrealized) justified checkpoints of one epoch.
      CrossStoreJustifiedEvidence (e := e) pre time := by
  -- The call reads a slot, so the slot duration is positive.
  have slots := Store.slotDuration_pos callOk
  -- The fork window bounds the held states before the next fork.
  have early := Execution.heldStatesBeforeUpgrade_of_bounded (e := e) anchored start anchorSlot
    slots params.slots forkWindow storeBound
  -- The setting pins the justified checkpoints of each epoch past the anchor's justified one.
  have pins := justifiedPinned_of_setting (margin := margin) (first := 0) bls anchored start
    anchorSlot rfl header zero params delay genesis pre roots absent storeBound enough
    terminal unslashed finality guarded altair beforePq room forkWindow bands caps exitWindow
    maxAligned long facts
  exact Execution.justified_eq_currentTarget_of_noConflictingCheckpoint (keys :=
    pre.not_legacyKeyCollision_of_lt_pq beforePq)
    anchored start anchorSlot anchorBoundary slots fits windows params roots absent
    genesis pre storeBound enough terminal caller receiver headOk check targetOk reserved
    afterAnchor callOk callBeginOk atCall
    originEpochOk descends nextOk firstOk beginOk covers callBound byTime ready sameEpoch early
    pins forkWindow

end

end PinReader

end EthLib.Consensus.Models.Network
