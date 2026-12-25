module

public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.LivenessWindow
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.TargetSlots

/-!
# Proofs: the sources of the votes of an honest run with votes of the previous epoch

From PQ a block may carry votes of the previous epoch, from the previous justified checkpoint.

The votes of an honest run then keep fresh sources, in the order of their target epochs.

Each validator has at most one vote data for each target epoch among the votes of the run.

That needs a run in one fork, and a selector that skips the first two epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {signing : XmssSigning}

/-! ## Honest runs with recent votes -/

/-- A run whose steps are all honest steps with votes of the current epoch or of `late` slots. -/
abbrev Run.HonestRecent (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (signing : XmssSigning) {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  run.Meets (·.HonestRecent config honest payloadVote late key vrfSeed signing)

/-- An honest run is an honest run with recent votes, for any selector. -/
theorem Run.Honest.toRecent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first last : ForkedBeaconState preset}
    {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing) :
    run.HonestRecent config honest payloadVote late key vrfSeed signing :=
  fun step member => (honestRun step member).toRecent

/-- An honest run with recent votes followed by such a step is such a run. -/
theorem Run.HonestRecent.snoc {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first middle last : ForkedBeaconState preset}
    {run : Run config checks first middle} {step : Step config checks middle last}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (honestStep : step.HonestRecent config honest payloadVote late key vrfSeed signing) :
    (run.snoc step).HonestRecent config honest payloadVote late key vrfSeed signing :=
  Run.Meets.snoc honestRun honestStep

/-- Two honest runs with recent votes in sequence form one. -/
theorem Run.HonestRecent.append {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first middle last : ForkedBeaconState preset}
    {pre : Run config checks first middle} {tail : Run config checks middle last}
    (honestPre : pre.HonestRecent config honest payloadVote late key vrfSeed signing)
    (honestTail : tail.HonestRecent config honest payloadVote late key vrfSeed signing) :
    (pre.append tail).HonestRecent config honest payloadVote late key vrfSeed signing :=
  Run.Meets.append honestPre honestTail

/-- A vote of an honest run with recent votes is such a vote on the state before its block. -/
private theorem Run.HonestRecent.honestRecentVote {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    {vote : ValidatorIndex × AttestationData} (member : vote ∈ run.votes) :
    ∃ (fork : Fork) (before : BeaconState preset fork) (after : ForkedBeaconState preset)
      (step : Step config checks ⟨fork, before⟩ after), run.Contains step ∧
        HonestRecentVote config honest payloadVote late before vote := by
  obtain ⟨before, after, step, contained, voted⟩ := member
  have honestStep := honestRun step contained
  cases step with
  | slot _ => exact absurd voted (Set.notMem_empty _)
  | block engine signed due ok =>
    exact ⟨_, _, _, _, contained, honestStep.2.2.1 vote voted⟩

/-- A recent vote is for the current epoch with the current justified source.

Or it is for the epoch before, at a slot of the selector, from the previous justified one. -/
private theorem HonestRecentVote.cases {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {late : Slot → Prop} {fork : Fork}
    {state : BeaconState preset fork} {vote : ValidatorIndex × AttestationData}
    (recentVote : HonestRecentVote config honest payloadVote late state vote) :
    (vote.2.target.epoch = getCurrentEpoch state ∧
        vote.2.source = state.currentJustifiedCheckpoint) ∨
      (vote.2.target.epoch.toNat + 1 = (getCurrentEpoch state).toNat ∧ late vote.2.slot ∧
        vote.2.source = state.previousJustifiedCheckpoint) := by
  have source := recentVote.source
  by_cases current : vote.2.target.epoch = getCurrentEpoch state
  · rw [ite_eq_left current] at source
    exact .inl ⟨current, source⟩
  · rw [ite_eq_right current] at source
    obtain ⟨previous, isLate⟩ := recentVote.recent.resolve_left current
    -- The previous epoch differs from the current one, so it is the one just before.
    have previousNat := getPreviousEpoch_toNat state
    rw [← previous] at previousNat
    have differ : vote.2.target.epoch.toNat ≠ (getCurrentEpoch state).toNat :=
      fun same => current (UInt64.toNat_inj.mp same)
    exact .inr ⟨by omega, isLate, source⟩

/-! ## The frame of a chain across one epoch boundary -/

/-- One slot keeps both justified checkpoints inside an epoch.

Leaving an epoch past the first two, it makes the old current justified checkpoint previous. -/
private theorem advanceSlot_justified_frame {fork : Fork} {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    (getCurrentEpoch after = getCurrentEpoch state →
        after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
          after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint) ∧
      (getCurrentEpoch state < getCurrentEpoch after → GENESIS_EPOCH + 1 < getCurrentEpoch state →
        after.previousJustifiedCheckpoint = state.currentJustifiedCheckpoint) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  have cachedEpoch := getCurrentEpoch_toNat run.cached
  rw [cachedFrame.slot] at cachedEpoch
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    have moved : getCurrentEpoch state ≠ getCurrentEpoch run.result := by
      intro equal
      have := congrArg UInt64.toNat equal
      omega
    refine ⟨fun equal => absurd equal.symm moved, fun _ started => ?_⟩
    rw [frame.previousJustified]
    rcases processJustificationAndFinalization_reads justifiedOk with ⟨early, -⟩ |
      ⟨-, _, _, _, _, _, -, -, -, -, -, weighed⟩
    · -- The first two epochs are early, and this one is past them.
      have earlyNat := UInt64.le_iff_toNat_le.mp early
      rw [getCurrentEpoch_toNat, cachedFrame.slot, toNat_genesisEpoch_add_one] at earlyNat
      have startedNat := UInt64.lt_iff_toNat_lt.mp started
      rw [toNat_genesisEpoch_add_one] at startedNat
      omega
    · exact (weighJustificationAndFinalization_checkpoints weighed).1.trans
        cachedFrame.currentJustified
  · have epochs := nextSlot_epoch_of_inside run.next_toNat inside
    rw [AdvanceSlotRun.result, same]
    refine ⟨fun _ => ⟨cachedFrame.currentJustified, cachedFrame.previousJustified⟩,
      fun later => ?_⟩
    have laterNat := UInt64.lt_iff_toNat_lt.mp later
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at laterNat
    dsimp only at laterNat
    omega

/-- One step of a chain acts on the justified checkpoints as one slot does.

It does not lower the slot.

A root that the last state reads below the first slot, the first state reads too. -/
private theorem ChainStep.boundaryFrame {a b : ForkedBeaconState preset}
    (step : ChainStep config checks a b) :
    (getCurrentEpoch b.state = getCurrentEpoch a.state →
        b.state.currentJustifiedCheckpoint = a.state.currentJustifiedCheckpoint ∧
          b.state.previousJustifiedCheckpoint = a.state.previousJustifiedCheckpoint) ∧
      (getCurrentEpoch a.state < getCurrentEpoch b.state →
        GENESIS_EPOCH + 1 < getCurrentEpoch a.state →
          b.state.previousJustifiedCheckpoint = a.state.currentJustifiedCheckpoint) ∧
      a.state.slot ≤ b.state.slot ∧
      ∀ slot root, slot < a.state.slot → getBlockRootAtSlot b.state slot = .ok root →
        getBlockRootAtSlot a.state slot = .ok root := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain ⟨succ, -, reads, -⟩ := advanceSlotAcross_cases computed
    -- The upgrades keep the slot and the justified checkpoints.
    have kept := processUpgrades_induction (property := fun z =>
        z.state.slot = advanced.slot ∧
          z.state.previousJustifiedCheckpoint = advanced.previousJustifiedCheckpoint ∧
          z.state.currentJustifiedCheckpoint = advanced.currentJustifiedCheckpoint)
      (fun held ok => ⟨(upgradeFrame_upgradeNext ok).slot.trans held.1,
        (upgradeFrame_upgradeNext ok).previousJustified.trans held.2.1,
        (upgradeFrame_upgradeNext ok).currentJustified.trans held.2.2⟩) ⟨rfl, rfl, rfl⟩ upgraded
    have epochEq : getCurrentEpoch b.state = getCurrentEpoch advanced := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, kept.1]
    obtain ⟨inside, crossing⟩ := advanceSlot_justified_frame advancedOk
    rw [epochEq, kept.2.1, kept.2.2]
    refine ⟨inside, crossing, UInt64.le_iff_toNat_le.mpr (by omega), fun slot root below read => ?_⟩
    rcases reads read with ⟨-, old⟩ | ⟨atSlot, -⟩
    · exact old
    · exact absurd (atSlot ▸ below) (UInt64.lt_irrefl _)
  | @block fork state after engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have processed := run.processedOk
    have frame := frame_processBlock processed
    have epochEq : getCurrentEpoch run.processed = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, frame.slot]
    dsimp only
    rw [epochEq, frame.previousJustified, frame.currentJustified]
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun later => absurd later (UInt64.lt_irrefl _),
      frame.slot ▸ UInt64.le_refl _, fun slot root _ read => ?_⟩
    rwa [getBlockRootAtSlot_congr (processBlock_slot processed)
      (processBlock_blockRoots processed)] at read

/-- Steps of a chain read each root below the first slot as the first state does. -/
theorem blockRoot_of_chainSteps {a b : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) a b) {slot : Slot} {root : Root}
    (below : slot < a.state.slot) (read : getBlockRootAtSlot b.state slot = .ok root) :
    getBlockRootAtSlot a.state slot = .ok root := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact read
  | head step _ ih =>
    obtain ⟨-, -, slotLe, roots⟩ := step.boundaryFrame
    exact roots slot root below (ih (UInt64.lt_of_lt_of_le below slotLe))

/-- Steps of a chain that end in the epoch where they start keep both justified checkpoints.

Steps into the next epoch, from one past the first two, make the current one the previous one. -/
theorem justified_frame_of_chainSteps {a b : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) a b) :
    (getCurrentEpoch b.state = getCurrentEpoch a.state →
        b.state.currentJustifiedCheckpoint = a.state.currentJustifiedCheckpoint ∧
          b.state.previousJustifiedCheckpoint = a.state.previousJustifiedCheckpoint) ∧
      ((getCurrentEpoch b.state).toNat = (getCurrentEpoch a.state).toNat + 1 →
        GENESIS_EPOCH + 1 < getCurrentEpoch a.state →
          b.state.previousJustifiedCheckpoint = a.state.currentJustifiedCheckpoint) := by
  induction steps with
  | refl =>
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun next => absurd next (by omega)⟩
  | @tail m last before step ih =>
    obtain ⟨keptIh, crossedIh⟩ := ih
    obtain ⟨keptStep, crossedStep, -, -⟩ := step.boundaryFrame
    have firstLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps before)
    have stepLe := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
    refine ⟨fun equal => ?_, fun next started => ?_⟩
    · -- The middle state sits between the two, so it is in the epoch too.
      have equalNat := congrArg UInt64.toNat equal
      have middle : getCurrentEpoch m.state = getCurrentEpoch a.state :=
        UInt64.toNat_inj.mp (by omega)
      obtain ⟨current, previous⟩ := keptStep (equal.trans middle.symm)
      obtain ⟨current', previous'⟩ := keptIh middle
      exact ⟨current.trans current', previous.trans previous'⟩
    · by_cases moved : (getCurrentEpoch m.state).toNat = (getCurrentEpoch a.state).toNat
      · -- The last step crosses the boundary from the epoch of the first state.
        have middle : getCurrentEpoch m.state = getCurrentEpoch a.state := UInt64.toNat_inj.mp moved
        rw [crossedStep (UInt64.lt_iff_toNat_lt.mpr (by omega)) (middle ▸ started)]
        exact (keptIh middle).1
      · -- The boundary is behind the middle state, and the last step stays in its epoch.
        have same : getCurrentEpoch last.state = getCurrentEpoch m.state :=
          UInt64.toNat_inj.mp (by omega)
        rw [(keptStep same).2]
        exact crossedIh (by omega) started

/-! ## The previous justified checkpoint along a chain -/

/-- One slot does not lower the previous justified epoch.

When it starts an epoch, the previous justified epoch is at least the old current justified one.

The justified checkpoints must be in order, and the current one at most the previous epoch. -/
private theorem advanceSlot_previousJustified_epoch {fork : Fork}
    {state after : BeaconState preset fork} (ordered : CheckpointsOrdered state)
    (settled : JustifiedSettled state)
    (computed : advanceSlot config checks state = .ok after) :
    state.previousJustifiedCheckpoint.epoch ≤ after.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch state < getCurrentEpoch after →
        state.currentJustifiedCheckpoint.epoch ≤ after.previousJustifiedCheckpoint.epoch) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  have cachedEpoch := getCurrentEpoch_toNat run.cached
  rw [cachedFrame.slot] at cachedEpoch
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have epochs := nextSlot_epoch_of_boundary run.next_toNat boundary
    obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
    rw [frame.previousJustified]
    have moved : getCurrentEpoch state ≠ getCurrentEpoch run.result := by
      intro equal
      have := congrArg UInt64.toNat equal
      omega
    rcases processJustificationAndFinalization_reads justifiedOk with ⟨early, same⟩ |
      ⟨-, _, _, _, _, _, -, -, -, -, -, weighed⟩
    · -- In the first two epochs the current justified epoch is the genesis epoch.
      rw [same, cachedFrame.previousJustified]
      refine ⟨UInt64.le_refl _, fun _ => ?_⟩
      have earlyNat := UInt64.le_iff_toNat_le.mp early
      rw [getCurrentEpoch_toNat, cachedFrame.slot, toNat_genesisEpoch_add_one] at earlyNat
      have settledNat := UInt64.le_iff_toNat_le.mp settled
      rw [getPreviousEpoch_toNat] at settledNat
      have orderedNat := UInt64.le_iff_toNat_le.mp ordered.2
      apply UInt64.le_iff_toNat_le.mpr
      omega
    · -- Justification makes the old current justified checkpoint the previous one.
      rw [(weighJustificationAndFinalization_checkpoints weighed).1.trans
        cachedFrame.currentJustified]
      exact ⟨ordered.2, fun _ => UInt64.le_refl _⟩
  · rw [AdvanceSlotRun.result, same, cachedFrame.previousJustified]
    refine ⟨UInt64.le_refl _, fun later => ?_⟩
    have epochs := nextSlot_epoch_of_inside run.next_toNat inside
    have laterNat := UInt64.lt_iff_toNat_lt.mp later
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at laterNat
    dsimp only at laterNat
    omega

/-- One step of a chain acts on the previous justified checkpoint as one slot does.

A block or an upgrade does not lower it.

The first state keeps the invariant of the state transition. -/
private theorem ChainStep.previousJustified_epoch {a b : ForkedBeaconState preset}
    (holds : Invariant a.state) (step : ChainStep config checks a b) :
    a.state.previousJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch a.state < getCurrentEpoch b.state →
        a.state.currentJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot and the previous justified checkpoint.
    have kept := processUpgrades_induction (property := fun z =>
        z.state.slot = advanced.slot ∧
          z.state.previousJustifiedCheckpoint = advanced.previousJustifiedCheckpoint)
      (fun held ok => ⟨(upgradeFrame_upgradeNext ok).slot.trans held.1,
        (upgradeFrame_upgradeNext ok).previousJustified.trans held.2⟩) ⟨rfl, rfl⟩ upgraded
    have epochEq : getCurrentEpoch b.state = getCurrentEpoch advanced := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, kept.1]
    rw [epochEq, kept.2]
    exact advanceSlot_previousJustified_epoch holds.ordered holds.settled advancedOk
  | @block fork state after engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have frame := frame_processBlock run.processedOk
    have epochEq : getCurrentEpoch run.processed = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, frame.slot]
    dsimp only
    rw [epochEq, frame.previousJustified]
    exact ⟨UInt64.le_refl _, fun later => absurd later (UInt64.lt_irrefl _)⟩

/-- Steps of a chain do not lower the previous justified epoch.

Into a later epoch they lift it to at least the current justified epoch of the first state.

Inside one epoch they keep the previous justified checkpoint.

The first state keeps the invariant of the state transition. -/
theorem previousJustified_of_chainSteps {a b : ForkedBeaconState preset}
    (holds : Invariant a.state) (steps : Relation.ReflTransGen (ChainStep config checks) a b) :
    a.state.previousJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch a.state < getCurrentEpoch b.state →
        a.state.currentJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch) ∧
      (getCurrentEpoch b.state = getCurrentEpoch a.state →
        b.state.previousJustifiedCheckpoint = a.state.previousJustifiedCheckpoint) := by
  -- Inside one epoch the frame of the chain keeps the previous justified checkpoint.
  suffices lifted : a.state.previousJustifiedCheckpoint.epoch ≤
        b.state.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch a.state < getCurrentEpoch b.state →
        a.state.currentJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch) from
    ⟨lifted.1, lifted.2, fun equal => ((justified_frame_of_chainSteps steps).1 equal).2⟩
  induction steps with
  | refl => exact ⟨UInt64.le_refl _, fun later => absurd later (UInt64.lt_irrefl _)⟩
  | @tail m _ before step ih =>
    obtain ⟨prevLe, crossed⟩ := ih
    have middle := justified_le_of_chainSteps holds before
    obtain ⟨stepPrev, stepCrossed⟩ := step.previousJustified_epoch middle.1
    have firstLe := currentEpoch_le_of_chainSteps before
    refine ⟨UInt64.le_trans prevLe stepPrev, fun later => ?_⟩
    by_cases moved : getCurrentEpoch a.state < getCurrentEpoch m.state
    · exact UInt64.le_trans (crossed moved) stepPrev
    · -- The middle state is still in the epoch of the first.
      have sameEpoch := UInt64.le_antisymm (UInt64.not_lt.mp moved) firstLe
      rw [← sameEpoch] at later
      exact UInt64.le_trans middle.2 (stepCrossed later)

/-! ## The votes of an honest run with recent votes -/

/-- Each vote of an honest run with recent votes has a source at least the current justified one.

That is the current justified checkpoint at `x`, the start of the run.

Its validator is honest, and its target epoch is at least the current epoch there.

The run starts from a state that keeps the invariant of the state transition.

The selector takes no slot before the epoch of that state. -/
theorem Run.HonestRecent.vote_fresh {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (invariant : Invariant x.state)
    (lateFrom : ∀ slot, late slot → getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {vote : ValidatorIndex × AttestationData} (member : vote ∈ run.votes) :
    vote.1 ∈ honest ∧
      x.state.currentJustifiedCheckpoint.epoch ≤ vote.2.source.epoch ∧
      getCurrentEpoch x.state ≤ vote.2.target.epoch := by
  obtain ⟨_, before, _, step, contained, voted⟩ := honestRun.honestRecentVote member
  have reach := Run.reach_of_contains contained
  refine ⟨voted.honest, ?_⟩
  rcases voted.cases with ⟨target, source⟩ | ⟨target, isLate, source⟩
  · rw [source, target]
    exact ⟨(justified_le_of_chainSteps invariant reach).2, currentEpoch_le_of_chainSteps reach⟩
  · -- A late vote is for an epoch from that of the start on, and the state is one epoch later.
    have after : getCurrentEpoch x.state ≤ vote.2.target.epoch := by
      rw [← voted.slot]
      exact lateFrom _ isLate
    refine ⟨?_, after⟩
    rw [source]
    apply (previousJustified_of_chainSteps invariant reach).2.1
    show getCurrentEpoch x.state < getCurrentEpoch before
    have afterNat := UInt64.le_iff_toNat_le.mp after
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- Along an honest run with recent votes, a vote for a later target never has an earlier source.

The run starts from a state that keeps the invariant of the state transition. -/
theorem Run.HonestRecent.source_le {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (invariant : Invariant x.state)
    {validator1 validator2 : ValidatorIndex} {data1 data2 : AttestationData}
    (member1 : (validator1, data1) ∈ run.votes) (member2 : (validator2, data2) ∈ run.votes)
    (later : data1.target.epoch < data2.target.epoch) :
    data1.source.epoch ≤ data2.source.epoch := by
  obtain ⟨_, s₁, _, one, first, vote₁⟩ := honestRun.honestRecentVote member1
  obtain ⟨_, s₂, _, two, second, vote₂⟩ := honestRun.honestRecentVote member2
  have holds₁ := (justified_le_of_chainSteps invariant (Run.reach_of_contains first)).1
  have holds₂ := (justified_le_of_chainSteps invariant (Run.reach_of_contains second)).1
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  have cases₁ := vote₁.cases
  have cases₂ := vote₂.cases
  dsimp only at cases₁ cases₂
  rcases Run.steps_ordered first second with forward | backward
  · -- The first vote's block comes first.
    have curLe : (getCurrentEpoch s₁).toNat ≤ (getCurrentEpoch s₂).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps forward)
    obtain ⟨prevLe, crossed, -⟩ := previousJustified_of_chainSteps holds₁ forward
    have currentLe := (justified_le_of_chainSteps holds₁ forward).2
    rcases cases₁ with ⟨t₁, src₁⟩ | ⟨t₁, -, src₁⟩ <;>
      rcases cases₂ with ⟨t₂, src₂⟩ | ⟨t₂, -, src₂⟩ <;> rw [src₁, src₂]
    · exact currentLe
    · apply crossed
      show getCurrentEpoch s₁ < getCurrentEpoch s₂
      have := congrArg UInt64.toNat t₁
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    · exact UInt64.le_trans holds₁.ordered.2 currentLe
    · exact prevLe
  · -- The second vote's block comes first, so its epoch is not later.
    have reach : Relation.ReflTransGen (ChainStep config checks) ⟨_, s₂⟩ ⟨_, s₁⟩ :=
      .head two.chainStep backward
    have curLe : (getCurrentEpoch s₂).toNat ≤ (getCurrentEpoch s₁).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps reach)
    rcases cases₁ with ⟨t₁, src₁⟩ | ⟨t₁, -, src₁⟩ <;>
      rcases cases₂ with ⟨t₂, src₂⟩ | ⟨t₂, -, src₂⟩
    · have := congrArg UInt64.toNat t₁
      have := congrArg UInt64.toNat t₂
      omega
    · have := congrArg UInt64.toNat t₁
      omega
    · -- Both blocks are in one epoch, which keeps the previous justified checkpoint.
      have := congrArg UInt64.toNat t₂
      have sameEpoch : getCurrentEpoch s₁ = getCurrentEpoch s₂ :=
        UInt64.toNat_inj.mp (by omega)
      rw [src₁, src₂, (previousJustified_of_chainSteps holds₂ reach).2.2 sameEpoch]
      exact holds₂.ordered.2
    · omega

/-! ## Runs and committees along a chain -/

/-- Steps of a chain inside one fork are a run of slots and blocks of that fork. -/
theorem runKept_of_chainSteps {fork : Fork} {a b : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, a⟩ ⟨fork, b⟩) :
    RunKept a b := by
  suffices kept : ∀ z, Relation.ReflTransGen (ChainStep config checks) ⟨fork, a⟩ z →
      ∀ last : BeaconState preset fork, z = ⟨fork, last⟩ → RunKept a last from
    kept _ steps b rfl
  intro z reach
  induction reach with
  | refl =>
    intro last same
    obtain ⟨-, same⟩ := ForkedBeaconState.mk.inj same
    exact eq_of_heq same ▸ RunKept.refl a
  | @tail m _ before step ih =>
    intro last same
    subst same
    obtain ⟨middle, rfl⟩ := fork_eq_of_chainSteps before step
    refine (ih middle rfl).trans ?_
    rcases step.slot_or_block with advanced | ⟨_, _, processed⟩
    · exact runKept_advanceSlot advanced
    · exact runKept_processBlock processed

/-- The previous epoch of a state in the epoch after another state is the epoch of that state. -/
theorem getPreviousEpoch_eq_of_next {fork fork' : Fork} {u : BeaconState preset fork}
    {w : BeaconState preset fork'}
    (next : (getCurrentEpoch w).toNat = (getCurrentEpoch u).toNat + 1) :
    getPreviousEpoch w = getCurrentEpoch u := by
  apply UInt64.toNat_inj.mp
  rw [getPreviousEpoch_toNat]
  omega

/-- Steps of a chain into the next epoch, inside one fork, keep the committees of the first epoch.

The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.

They also keep the count of those committees per slot, and the active validators of that epoch. -/
theorem committeesKept_of_chainSteps
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {u w : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, u⟩ ⟨fork, w⟩)
    (next : (getCurrentEpoch w).toNat = (getCurrentEpoch u).toNat + 1) :
    CommitteesKept config (getCurrentEpoch u) u w ∧
      getCommitteeCountPerSlot config w (getCurrentEpoch u) =
        getCommitteeCountPerSlot config u (getCurrentEpoch u) ∧
      getActiveValidatorIndices w (getCurrentEpoch u) =
        getActiveValidatorIndices u (getCurrentEpoch u) := by
  have run := runKept_of_chainSteps steps
  have fixed := getCurrentEpoch_le_activityFixedEpoch u
  obtain ⟨kept, count⟩ := run.committees_count (config := config) (epoch := getCurrentEpoch u)
    (by omega) fixed (by omega)
  exact ⟨kept, count, run.active.getActiveValidatorIndices_eq fixed⟩

/-- Steps of a chain into the next epoch, inside one fork, carry the room and the committee sizes.

The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.

Assume the room in 64 bits and the committee sizes of the epoch of the first state, at that state.

They then hold at the last state for its previous epoch. -/
theorem previousCommittees_of_chainSteps
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {u w : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, u⟩ ⟨fork, w⟩)
    (next : (getCurrentEpoch w).toNat = (getCurrentEpoch u).toNat + 1)
    (shuffleRoom : (getActiveValidatorIndices u (getCurrentEpoch u)).length *
      ((getCommitteeCountPerSlot config u (getCurrentEpoch u)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    (committeeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
      computeEpochAtSlot preset slot = getCurrentEpoch u →
      index < getCommitteeCountPerSlot config u (getCurrentEpoch u) →
      getBeaconCommittee config u slot index = .ok committee →
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) :
    (getActiveValidatorIndices w (getPreviousEpoch w)).length *
          ((getCommitteeCountPerSlot config w (getPreviousEpoch w)).toNat *
            preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 ∧
      ∀ (slot : Slot) (index : CommitteeIndex) committee,
        computeEpochAtSlot preset slot = getPreviousEpoch w →
        index < getCommitteeCountPerSlot config w (getPreviousEpoch w) →
        getBeaconCommittee config w slot index = .ok committee →
          committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  obtain ⟨kept, count, active⟩ := committeesKept_of_chainSteps apart steps next
  rw [getPreviousEpoch_eq_of_next next, count, active]
  refine ⟨shuffleRoom, fun slot index committee inside below read => ?_⟩
  rw [kept slot index inside] at read
  exact committeeSizes slot index committee inside below read

/-! ## One recent vote for each validator and epoch -/

/-- Two honest recent votes of one validator for one target epoch are the same data.

The second state follows the first by steps of a chain, inside one fork.

A late vote is for an epoch past the first two.

At the first state the active validators of the target epoch times its committees fit in 64 bits. -/
private theorem recentVote_eq_of_chainSteps {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {late : Slot → Prop}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lateStarted : ∀ slot, late slot → 2 ≤ (computeEpochAtSlot preset slot).toNat)
    {fork : Fork} {s₁ s₂ : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, s₁⟩ ⟨fork, s₂⟩)
    {validator : ValidatorIndex} {data₁ data₂ : AttestationData}
    (vote₁ : HonestRecentVote config honest payloadVote late s₁ (validator, data₁))
    (vote₂ : HonestRecentVote config honest payloadVote late s₂ (validator, data₂))
    (room : (getActiveValidatorIndices s₁ data₁.target.epoch).length *
      ((getCommitteeCountPerSlot config s₁ data₁.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    (same : data₁.target.epoch = data₂.target.epoch) : data₁ = data₂ := by
  have curLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  have cases₁ := vote₁.cases
  have cases₂ := vote₂.cases
  dsimp only at cases₁ cases₂
  rw [← same] at cases₂
  obtain ⟨keptFrame, crossedFrame⟩ := justified_frame_of_chainSteps steps
  dsimp only at keptFrame crossedFrame curLe
  -- Both target epochs are at most the current epoch at the first state, and at least one less.
  have bounds : data₁.target.epoch.toNat ≤ (getCurrentEpoch s₁).toNat ∧
      (getCurrentEpoch s₂).toNat ≤ data₁.target.epoch.toNat + 1 := by
    rcases cases₁ with ⟨t₁, -⟩ | ⟨t₁, -⟩ <;> rcases cases₂ with ⟨t₂, -⟩ | ⟨t₂, -⟩ <;>
      first
      | (have := congrArg UInt64.toNat t₁; have := congrArg UInt64.toNat t₂; omega)
      | (have := congrArg UInt64.toNat t₁; omega)
      | (have := congrArg UInt64.toNat t₂; omega)
      | omega
  -- The two sources are the same checkpoint.
  have source : data₁.source = data₂.source := by
    rcases cases₁ with ⟨t₁, src₁⟩ | ⟨t₁, -, src₁⟩ <;>
      rcases cases₂ with ⟨t₂, src₂⟩ | ⟨t₂, isLate, src₂⟩ <;> rw [src₁, src₂]
    · exact ((keptFrame (t₂.symm.trans t₁)).1).symm
    · -- The second vote is late, so its epoch is past the first two.
      have started := lateStarted _ isLate
      rw [vote₂.slot, ← same] at started
      have := congrArg UInt64.toNat t₁
      refine (crossedFrame (by omega) ?_).symm
      rw [UInt64.lt_iff_toNat_lt, toNat_genesisEpoch_add_one]
      omega
    · have := congrArg UInt64.toNat t₂
      omega
    · exact ((keptFrame (UInt64.toNat_inj.mp (by omega))).2).symm
  -- The run keeps the committees of the target epoch and their count.
  obtain ⟨kept, count⟩ := (runKept_of_chainSteps steps).committees_count
    (epoch := data₁.target.epoch) (by omega)
    (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr bounds.1)
      (getCurrentEpoch_le_activityFixedEpoch s₁)) (by omega)
  -- The validator sits in one committee of the epoch, so the two slots and indices agree.
  obtain ⟨index₁, members₁, below₁, committee₁, in₁, named₁⟩ := vote₁.committee
  obtain ⟨index₂, members₂, below₂, committee₂, in₂, named₂⟩ := vote₂.committee
  have slot₁ := vote₁.slot
  have slot₂ : computeEpochAtSlot preset data₂.slot = data₁.target.epoch :=
    vote₂.slot.trans same.symm
  rw [kept data₂.slot index₂ slot₂] at committee₂
  rw [← same, count] at below₂
  rw [← slot₁] at below₁ room
  rw [← slot₂] at below₂
  obtain ⟨sameSlot, sameIndex⟩ := eq_of_mem_beaconCommittees (slot₁.trans slot₂.symm) below₁ below₂
    room committee₁ committee₂ in₁ in₂
  -- The head and the target root are roots of slots before the first state.
  have head₁ := vote₁.head
  have head₂ := vote₂.head
  rw [← sameSlot] at head₂
  have head := head₁.symm.trans
    (blockRoot_of_chainSteps steps (getBlockRootAtSlot_read head₁).1 head₂)
  have target₁ := vote₁.targetRoot
  have target₂ := vote₂.targetRoot
  rw [← same] at target₂
  simp only [getBlockRoot, bind_ok_iff] at target₁ target₂
  obtain ⟨start₁, startOk₁, read₁⟩ := target₁
  obtain ⟨start₂, startOk₂, read₂⟩ := target₂
  rw [startOk₁, Except.ok.injEq] at startOk₂
  subst startOk₂
  have targetRoot := read₁.symm.trans
    (blockRoot_of_chainSteps steps (getBlockRootAtSlot_read read₁).1 read₂)
  have index : data₁.index = data₂.index := by rw [named₁, named₂, sameIndex, sameSlot]
  obtain ⟨_, _, _, _, ⟨_, _⟩⟩ := data₁
  obtain ⟨_, _, _, _, ⟨_, _⟩⟩ := data₂
  simp only [Except.ok.injEq] at head targetRoot
  simp_all

/-- Two votes of one validator for one target epoch in an honest run with recent votes agree.

The run stays in the fork of its first state.

The ring of RANDAO mixes spans more than the seed lookahead plus two epochs.

The selector takes slots only of epochs past the first two.

Before each step, the active validators times the committees fit in 64 bits.

That holds for the current epoch, and for the previous one when the selector takes a slot of it. -/
theorem Run.HonestRecent.vote_eq {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (oneFork : y.fork = x.fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lateStarted : ∀ slot, late slot → 2 ≤ (computeEpochAtSlot preset slot).toNat)
    (shuffleRoom : ∀ (before after : ForkedBeaconState preset)
      (step : Step config checks before after), run.Contains step → ∀ epoch : Epoch,
      epoch = getCurrentEpoch before.state ∨ (epoch = getPreviousEpoch before.state ∧
        ∃ slot, late slot ∧ computeEpochAtSlot preset slot = epoch) →
      (getActiveValidatorIndices before.state epoch).length *
        ((getCommitteeCountPerSlot config before.state epoch).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {validator : ValidatorIndex} {data1 data2 : AttestationData}
    (member1 : (validator, data1) ∈ run.votes) (member2 : (validator, data2) ∈ run.votes)
    (same : data1.target.epoch = data2.target.epoch) : data1 = data2 := by
  obtain ⟨fork₁, s₁, _, one, first, vote₁⟩ := honestRun.honestRecentVote member1
  obtain ⟨fork₂, s₂, _, two, second, vote₂⟩ := honestRun.honestRecentVote member2
  -- Each step of the run lies between its two ends, so its state is in the fork of the run.
  have inFork : ∀ {fork : Fork} {s : BeaconState preset fork} {after : ForkedBeaconState preset}
      {step : Step config checks ⟨fork, s⟩ after}, run.Contains step → fork = x.fork := by
    intro _ _ _ step contained
    obtain ⟨pre, post, -⟩ := run.contains_split step contained
    have low := fork_le_of_chainSteps pre.chainSteps
    have high := fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps
    rw [oneFork] at high
    exact Fork.ctorIdx_injective (Nat.le_antisymm high low)
  obtain rfl := inFork first
  obtain rfl := inFork second
  have room₁ := shuffleRoom _ _ one first _
    (vote₁.recent.imp id fun previous => ⟨previous.1, _, previous.2, vote₁.slot⟩)
  have room₂ := shuffleRoom _ _ two second _
    (vote₂.recent.imp id fun previous => ⟨previous.1, _, previous.2, vote₂.slot⟩)
  rcases Run.steps_ordered first second with forward | backward
  · exact recentVote_eq_of_chainSteps apart lateStarted forward vote₁ vote₂ room₁ same
  · -- The second vote comes first: its step leads on to the state of the first vote.
    have reach : Relation.ReflTransGen (ChainStep config checks) ⟨x.fork, s₂⟩ ⟨x.fork, s₁⟩ :=
      .head two.chainStep backward
    exact (recentVote_eq_of_chainSteps apart lateStarted reach vote₂ vote₁ room₂
      same.symm).symm

/-- An honest proposer may build each block of an honest run with recent votes. -/
theorem Run.HonestRecent.built {x y : ForkedBeaconState preset} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing) :
    run.Meets (·.HonestlyBuilt config) := by
  intro _ _ step member
  have honestStep := honestRun step member
  cases step with
  | slot _ => trivial
  | block _ signed _ _ => exact ⟨_, _, honestStep.2.1⟩

/-- An honest run with recent votes slashes no validator.

A validator slashed at its end was already slashed at its start. -/
theorem Run.HonestRecent.slashed_of_slashed {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (position : Nat)
    (slashed : (y.state.validators.data[position]?).map (·.slashed) = some true) :
    (x.state.validators.data[position]?).map (·.slashed) = some true := by
  -- An honest block, as modelled, carries no slashing.
  exact Run.slashed_of_slashed_of_built honestRun.built position slashed
