module

public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.LivenessWindow
import EthLib.Consensus.Proofs.Transition.TargetSlots

/-!
# Proofs: the sources of the votes of an honest run with votes of the previous epoch

From PQ a block may carry votes of the previous epoch, from the previous justified checkpoint.

The votes of an honest run then keep fresh sources, in the order of their target epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Honest runs with recent votes -/

/-- A run whose steps are all honest steps with votes of the current epoch or of `late` slots. -/
def Run.HonestRecent (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.HonestRecent config honest payloadVote late key vrfSeed

/-- An honest run is an honest run with recent votes, for any selector. -/
theorem Run.Honest.toRecent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first last : ForkedBeaconState preset}
    {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed) :
    run.HonestRecent config honest payloadVote late key vrfSeed :=
  fun step member => (honestRun step member).toRecent

/-- An honest run with recent votes followed by such a step is such a run. -/
theorem Run.HonestRecent.snoc {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first middle last : ForkedBeaconState preset}
    {run : Run config checks first middle} {step : Step config checks middle last}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed)
    (honestStep : step.HonestRecent config honest payloadVote late key vrfSeed) :
    (run.snoc step).HonestRecent config honest payloadVote late key vrfSeed := by
  intro _ _ other member
  cases member with
  | last => exact honestStep
  | earlier member => exact honestRun other member

/-- Two honest runs with recent votes in sequence form one. -/
theorem Run.HonestRecent.append {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {first middle last : ForkedBeaconState preset}
    {pre : Run config checks first middle} {tail : Run config checks middle last}
    (honestPre : pre.HonestRecent config honest payloadVote late key vrfSeed)
    (honestTail : tail.HonestRecent config honest payloadVote late key vrfSeed) :
    (pre.append tail).HonestRecent config honest payloadVote late key vrfSeed := by
  intro _ _ step member
  rcases (Run.contains_append pre tail step).mp member with member | member
  · exact honestPre step member
  · exact honestTail step member

/-- A vote of an honest run with recent votes is such a vote on the state before its block. -/
private theorem Run.HonestRecent.honestRecentVote {x y : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64} {late : Slot → Prop}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x y}
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed)
    {vote : ValidatorIndex × AttestationData} (member : vote ∈ run.votes) :
    ∃ (fork : Fork) (before : BeaconState preset fork) (after : ForkedBeaconState preset)
      (step : Step config checks ⟨fork, before⟩ after), run.Contains step ∧
        HonestRecentVote config honest payloadVote late before vote := by
  obtain ⟨before, after, step, contained, voted⟩ := member
  have honestStep := honestRun step contained
  cases step with
  | slot _ => exact absurd voted (Set.notMem_empty _)
  | block engine signed due ok =>
    exact ⟨_, _, _, _, contained, honestStep.2.2 vote voted⟩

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

/-! ## The previous justified checkpoint along a chain -/

/-- One slot does not lower the previous justified epoch.

When it starts an epoch, the previous justified epoch is at least the old current justified one.

Inside an epoch it keeps the previous justified checkpoint.

The justified checkpoints must be in order, and the current one at most the previous epoch. -/
private theorem advanceSlot_previousJustified_epoch {fork : Fork}
    {state after : BeaconState preset fork} (ordered : CheckpointsOrdered state)
    (settled : JustifiedSettled state)
    (computed : advanceSlot config checks state = .ok after) :
    state.previousJustifiedCheckpoint.epoch ≤ after.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch state < getCurrentEpoch after →
        state.currentJustifiedCheckpoint.epoch ≤ after.previousJustifiedCheckpoint.epoch) ∧
      (getCurrentEpoch after = getCurrentEpoch state →
        after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedFrame := frame_processSlot run.cachedOk
  have cachedEpoch := getCurrentEpoch_toNat run.cached
  rw [cachedFrame.slot] at cachedEpoch
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases run.epochedOk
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
      refine ⟨UInt64.le_refl _, fun _ => ?_, fun equal => absurd equal.symm moved⟩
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
      exact ⟨ordered.2, fun _ => UInt64.le_refl _, fun equal => absurd equal.symm moved⟩
  · rw [AdvanceSlotRun.result, same, cachedFrame.previousJustified]
    refine ⟨UInt64.le_refl _, fun later => ?_, fun _ => rfl⟩
    have epochs := nextSlot_epoch_of_inside run.next_toNat inside
    have laterNat := UInt64.lt_iff_toNat_lt.mp later
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at laterNat
    dsimp only at laterNat
    omega

/-- One step of a chain acts on the previous justified checkpoint as one slot does.

A block keeps it, and so does an upgrade.

The first state keeps the invariant of the state transition. -/
private theorem ChainStep.previousJustified_epoch {a b : ForkedBeaconState preset}
    (holds : Invariant a.state) (step : ChainStep config checks a b) :
    a.state.previousJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch ∧
      (getCurrentEpoch a.state < getCurrentEpoch b.state →
        a.state.currentJustifiedCheckpoint.epoch ≤ b.state.previousJustifiedCheckpoint.epoch) ∧
      (getCurrentEpoch b.state = getCurrentEpoch a.state →
        b.state.previousJustifiedCheckpoint = a.state.previousJustifiedCheckpoint) := by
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
    exact ⟨UInt64.le_refl _, fun later => absurd later (UInt64.lt_irrefl _), fun _ => rfl⟩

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
  induction steps with
  | refl => exact ⟨UInt64.le_refl _, fun later => absurd later (UInt64.lt_irrefl _), fun _ => rfl⟩
  | @tail m _ before step ih =>
    obtain ⟨prevLe, crossed, kept⟩ := ih
    have middle := justified_le_of_chainSteps holds before
    obtain ⟨stepPrev, stepCrossed, stepKept⟩ := step.previousJustified_epoch middle.1
    have firstLe := currentEpoch_le_of_chainSteps before
    have stepLe := step.currentEpoch_le
    refine ⟨UInt64.le_trans prevLe stepPrev, fun later => ?_, fun equal => ?_⟩
    · by_cases moved : getCurrentEpoch a.state < getCurrentEpoch m.state
      · exact UInt64.le_trans (crossed moved) stepPrev
      · -- The middle state is still in the epoch of the first.
        have sameEpoch := UInt64.le_antisymm (UInt64.not_lt.mp moved) firstLe
        rw [← sameEpoch] at later
        exact UInt64.le_trans middle.2 (stepCrossed later)
    · have sameEpoch := UInt64.le_antisymm (equal ▸ stepLe) firstLe
      exact (stepKept (equal.trans sameEpoch.symm)).trans (kept sameEpoch)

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
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed)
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
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed)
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
