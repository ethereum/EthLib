module

public import EthLib.Consensus.Proofs.LivenessBlock
public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.SlotCommitteeStake
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the steps of plausible liveness on the beacon chain

Plausible liveness joins runs of slot steps and honest continuations through two epochs.

These are the facts that the joins need.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {signing : XmssSigning}

/-! ## The latest block header -/

/-- The latest block header of a state reached from a genesis state is at its slot or before.

Each slot step keeps the header and moves the slot on, and each block puts the header at it. -/
theorem headerSlot_le_of_run {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : x.state.latestBlockHeader.slot ≤ x.state.slot := by
  induction run with
  | nil =>
    rw [(genesis_header genesis).1]
    exact UInt64.zero_le
  | snoc _ step ih =>
    cases step with
    | slot ok =>
      obtain ⟨header, moved⟩ := headerSlot_of_advanceSlotAcross ok
      rw [header, UInt64.le_iff_toNat_le, moved]
      have := UInt64.le_iff_toNat_le.mp ih
      omega
    | block engine signed due ok =>
      rw [headerSlot_of_applySignedBlock ok]
      exact UInt64.le_refl _

/-! ## No upgrade due -/

/-- After a step, a state with a slot after its latest block header has no upgrade due. -/
theorem Step.notDue_of_fresh {before after : ForkedBeaconState preset}
    (step : Step config checks before after)
    (fresh : after.state.latestBlockHeader.slot < after.state.slot) :
    upgradeDue config after = false := by
  cases step with
  -- A slot step runs the upgrades.
  | slot ok =>
    obtain ⟨_, _, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_upgradeDue upgraded
  -- A block would have put the header at the slot.
  --
  -- So the step is a slot step.
  | block engine signed due ok =>
    rw [headerSlot_of_applySignedBlock ok] at fresh
    exact absurd fresh (UInt64.lt_irrefl _)

/-- At the end of a run, a state with a slot after its latest block header has no upgrade due.

The first state must have no upgrade due, in case the run is empty. -/
theorem Run.notDue_of_fresh {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : upgradeDue config first = false)
    (fresh : last.state.latestBlockHeader.slot < last.state.slot) :
    upgradeDue config last = false := by
  cases run with
  | nil => exact start
  | snoc _ step => exact step.notDue_of_fresh fresh

/-- A run that changes the epoch has no upgrade due at its end.

Its last state must have a slot after its latest block header. -/
theorem Run.notDue_of_moved {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (moved : getCurrentEpoch first.state ≠ getCurrentEpoch last.state)
    (fresh : last.state.latestBlockHeader.slot < last.state.slot) :
    upgradeDue config last = false := by
  cases run with
  | nil => exact absurd rfl moved
  | snoc _ step => exact step.notDue_of_fresh fresh

/-! ## Joining runs -/

/-- Each step of a run without blocks is a slot step, so it has each property of slot steps. -/
theorem Run.slotStep_of_blockCount {first last : ForkedBeaconState preset}
    (property : ∀ {before after : ForkedBeaconState preset}, Step config checks before after → Prop)
    (slot : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), property (.slot ok))
    (run : Run config checks first last) (none : run.blockCount = 0)
    {before after : ForkedBeaconState preset} {step : Step config checks before after}
    (member : run.Contains step) : property step := by
  induction run with
  | nil => cases member
  | snoc pre next ih =>
    cases next with
    | slot ok =>
      cases member with
      | last => exact slot ok
      | earlier member => exact ih none member
    | block => simp [Run.blockCount] at none

/-- A run without blocks is honest. -/
theorem Run.honest_of_blockCount {first last : ForkedBeaconState preset}
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    (run : Run config checks first last) (none : run.blockCount = 0) :
    run.Honest config honest payloadVote key vrfSeed signing :=
  fun _ member =>
    run.slotStep_of_blockCount (fun step => step.Honest config honest payloadVote key vrfSeed
        signing)
      (fun _ => by simp only [Step.Honest]) none member

/-- A run without blocks applies blocks only at the proposals. -/
theorem Run.blocksAt_of_blockCount {first last : ForkedBeaconState preset} {proposals : Set Slot}
    (run : Run config checks first last) (none : run.blockCount = 0) :
    run.BlocksAt proposals :=
  fun _ member => run.slotStep_of_blockCount (fun step => step.BlockAt proposals)
    (fun _ => by simp only [Step.BlockAt]) none member

/-- A vote of a run followed by a slot step is a vote of the run. -/
theorem Run.mem_votes_of_snocSlot {first middle last : ForkedBeaconState preset}
    {run : Run config checks first middle} {ok : advanceSlotAcross config checks middle = .ok last}
    {vote : ValidatorIndex × AttestationData} (member : vote ∈ (run.snoc (.slot ok)).votes) :
    vote ∈ run.votes := by
  obtain ⟨before, after, step, contained, voted⟩ := member
  cases contained with
  | last => exact absurd voted (Set.notMem_empty _)
  | earlier contained => exact ⟨before, after, step, contained, voted⟩

/-- A vote of a run without blocks followed by a run is a vote of the second run. -/
theorem Run.mem_votes_of_append {first middle last : ForkedBeaconState preset}
    {pre : Run config checks first middle} {tail : Run config checks middle last}
    (none : pre.blockCount = 0) {vote : ValidatorIndex × AttestationData}
    (member : vote ∈ (pre.append tail).votes) : vote ∈ tail.votes := by
  obtain ⟨before, after, step, contained, voted⟩ := member
  rcases (Run.contains_append pre tail step).mp contained with inPre | inTail
  -- A run without blocks casts no vote, so joining it in front keeps the votes of the rest.
  · rw [pre.slotStep_of_blockCount (fun step => step.votes = ∅) (fun _ => rfl) none inPre]
      at voted
    exact absurd voted (Set.notMem_empty _)
  · exact ⟨before, after, step, inTail, voted⟩

/-! ## Activity and slashing along a run -/

/-- Along a run from `x`, the epochs up to a horizon after that of `x` keep their activity.

Take an honest validator active at `x` in each epoch from that of `x` to that of a later state.

It is active at the later state in each of them.

The epoch of the later state is at most the horizon after that of `x`.

The seed lookahead must reach the horizon.

The run must not cross into PQ, whose upgrade exits each unregistered validator at the fork epoch.
-/
theorem active_of_runWith {x w : ForkedBeaconState preset} {honest : Finset ValidatorIndex}
    {horizon : Nat} (lookahead : horizon ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (run : Run config checks x w) (within : PqUncrossed x.fork w.fork)
    (high : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + horizon)
    (active : ∀ i ∈ honest, ∀ epoch : Epoch, epoch ≤ getCurrentEpoch w.state →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch) :
    getCurrentEpoch w.state ≤ activityFixedEpoch x.state ∧
      ∀ i ∈ honest, ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        epoch ≤ getCurrentEpoch w.state → i ∈ getActiveValidatorIndices w.state epoch := by
  have fixed : getCurrentEpoch w.state ≤ activityFixedEpoch x.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (getCurrentEpoch w.state).toNat_lt
    omega
  refine ⟨fixed, fun i member epoch low below => ?_⟩
  rw [(activeKept_of_chainSteps run.chainSteps within).getActiveValidatorIndices_eq
    (UInt64.le_trans below fixed)]
  exact active i member epoch below low

/-- Along a run from `x`, the epochs up to two after that of `x` keep their activity. -/
theorem active_of_run {x w : ForkedBeaconState preset} {honest : Finset ValidatorIndex}
    -- `MAX_SEED_LOOKAHEAD` is at least two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run leads from `x` to `w`.
    (run : Run config checks x w)
    (within : PqUncrossed x.fork w.fork)
    -- The epoch of `w` is at most two after that of `x`.
    (high : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    -- At `x`, each honest validator is active in each epoch from that of `x` to two after it.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch) :
    -- The epoch of `w` is at most the fixed epoch of `x`, up to which the activity stays.
    getCurrentEpoch w.state ≤ activityFixedEpoch x.state ∧
      -- Each honest validator is active in the epoch of `w`.
      ∀ i ∈ honest, i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state) := by
  obtain ⟨fixed, each⟩ := active_of_runWith lookahead run within high
    fun i member epoch below low =>
      active i member epoch (by have := UInt64.le_iff_toNat_le.mp below; omega) low
  exact ⟨fixed, fun i member => each i member _
    (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)) (UInt64.le_refl _)⟩

/-- The seed lookahead of mainnet reaches four epochs. -/
theorem Preset.seedLookaheadAtLeastFour_mainnet :
    4 ≤ Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- The seed lookahead of minimal reaches four epochs. -/
theorem Preset.seedLookaheadAtLeastFour_minimal :
    4 ≤ Preset.minimal.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- A run whose blocks an honest proposer may build slashes no validator active at its end. -/
theorem unslashed_of_builtRun {x w : ForkedBeaconState preset} {run : Run config checks x w}
    (built : run.Meets (·.HonestlyBuilt config))
    {i : ValidatorIndex} {epoch : Epoch}
    (active : i ∈ getActiveValidatorIndices w.state epoch)
    (unslashed : (x.state.validators.data[i.toNat]?).map (·.slashed) = some false) :
    (w.state.validators.data[i.toNat]?).map (·.slashed) = some false := by
  have inside := lt_size_of_mem_getActiveValidatorIndices active
  rw [Array.getElem?_eq_getElem inside]
  cases flag : w.state.validators.data[i.toNat].slashed with
  | false => simp [flag]
  | true =>
    have back := Run.slashed_of_slashed_of_built built i.toNat
      (by rw [Array.getElem?_eq_getElem inside]; simp [flag])
    rw [unslashed] at back
    cases back

/-- After an honest run, a validator active at its end and unslashed at its start is unslashed. -/
theorem unslashed_of_honestRun {x w : ForkedBeaconState preset} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {run : Run config checks x w}
    (honestRun : run.Honest config honest payloadVote key vrfSeed signing)
    {i : ValidatorIndex} {epoch : Epoch}
    (active : i ∈ getActiveValidatorIndices w.state epoch)
    (unslashed : (x.state.validators.data[i.toNat]?).map (·.slashed) = some false) :
    (w.state.validators.data[i.toNat]?).map (·.slashed) = some false :=
  unslashed_of_builtRun honestRun.built active unslashed

/-! ## The justification test at the end of an epoch -/

/-- At the last slot of a later epoch, the honest validators outside that slot count. -/
theorem exists_counted_quorumWith (valid : config.CommitteeCountsValid preset)
    {g x z : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- A run `tail` leads from `x` to `z`.
    (tail : Run config checks x z)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has two slots at least, and the buffer of roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- `MAX_SEED_LOOKAHEAD` is at least two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The Gloas flag selects whether the guard and the margin take the churns of Gloas.
    (gloas : Bool)
    -- With the Gloas flag off, the state `z` is before Gloas.
    (flag : gloas = false → z.fork < .glamsterdam)
    -- The state is before PQ.
    (beforePq : z.fork < .pq)
    -- Assume that from Gloas the registry of `z` has at most `2^40` validators.
    (room : .glamsterdam ≤ z.fork → z.state.validators.data.size ≤ 2 ^ 40)
    -- The a priori guard, with the Gloas flag, holds on the branch from `x` through two epochs.
    (guard : aprioriGuardAtWith config gloas x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The run from `x` to `z` is honest.
    (honestTail : tail.Honest config honest payloadVote key vrfSeed signing)
    -- At `x`, each honest validator is active in each epoch from that of `x` to two after it.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- At `x`, no honest validator is slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- At `x`, for each of the next two epochs, the honest stake without one slot has the margin.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMarginWith config gloas x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    -- The fork of `z` is Altair or later.
    (altair : .altair ≤ z.fork)
    -- The epoch of `z` is after that of `x`.
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch z.state).toNat)
    -- The epoch of `z` is at most two epochs after that of `x`.
    (high : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    -- The state `z` is at the last slot of its epoch.
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The active validators times the committees of its epoch fit in 64 bits.
    (shuffleRoom : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).length *
      ((getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The committees of its slot have values.
    (committees : ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat).mapM
      (fun position => getBeaconCommittee config z.state z.state.slot position.toUInt64) =
        .ok committees)
    -- The votes of the other slots of its epoch are gathered.
    (gathered : VotesGathered config honest z.state) :
    -- Some set `counted` of validators has the two properties below.
    ∃ counted : Finset ValidatorIndex,
      -- The target test of the epoch of `z` counts every validator of `counted`.
      (∀ indices, targetIndices config z.state (getCurrentEpoch z.state) = .ok indices →
        counted ⊆ indices.toFinset) ∧
      -- The set `counted` holds at least two thirds of the active stake of that epoch.
      2 * stake (fun index => balanceAt z.state index.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun index => balanceAt z.state index.toNat) counted := by
  obtain ⟨list, listOk⟩ := committees
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  obtain ⟨fixed, activeZ⟩ := active_of_run lookahead tail (.inl beforePq) high active
  have unslashedZ : ∀ i ∈ honest,
      (z.state.validators.data[i.toNat]?).map (·.slashed) = some false :=
    fun i member => unslashed_of_honestRun honestTail (activeZ i member) (unslashed i member)
  refine ⟨honest \ (list.flatMap Array.toList).toFinset,
    targetIndices_of_votesGathered valid altair last shuffleRoom gathered activeZ unslashedZ
      listOk, ?_⟩
  have xEarly : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq
  exact quorum_without_slot_of_stakeMarginWith shared tail genesis parameters caps aligned
    roots.twoSlots gloas flag (.of_lt_pq beforePq) (shared.not_legacyKeyCollision_of_lt_pq xEarly)
    (fun late => absurd xEarly (Nat.not_lt_of_le late))
    (fun late => absurd xEarly (Nat.not_lt_of_le late)) room (by omega) guard activeZ unslashedZ
    (fun i member => active i member _ (by omega) (Nat.le_refl _))
    (fun i _ slashed => honestTail.slashed_of_slashed i.toNat slashed) fixed listOk
    (margin _ low high)

/-- At the last slot of a later epoch, the honest validators outside that slot count. -/
theorem exists_counted_quorum (valid : config.CommitteeCountsValid preset)
    {g x z : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- A run `tail` leads from `x` to `z`.
    (tail : Run config checks x z)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has two slots at least, and the buffer of roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- `MAX_SEED_LOOKAHEAD` is at least two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The a priori guard, without Gloas, holds on the branch from `x` through two epochs after it.
    (guard : aprioriGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The run from `x` to `z` is honest.
    (honestTail : tail.Honest config honest payloadVote key vrfSeed signing)
    -- At `x`, each honest validator is active in each epoch from that of `x` to two after it.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- At `x`, no honest validator is slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- At `x`, for each of the next two epochs, the honest stake without one slot has the margin.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    -- The fork of `z` is Altair or later.
    (altair : .altair ≤ z.fork)
    -- The fork of `z` is before Gloas.
    (beforeGloas : z.fork < .glamsterdam)
    -- The epoch of `z` is after that of `x`.
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch z.state).toNat)
    -- The epoch of `z` is at most two epochs after that of `x`.
    (high : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    -- The state `z` is at the last slot of its epoch.
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- At `z`, the active count times the committee count of the epoch fits in 64 bits.
    (shuffleRoom : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).length *
      ((getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The committees of the slot of `z` have values.
    (committees : ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat).mapM
      (fun position => getBeaconCommittee config z.state z.state.slot position.toUInt64) =
        .ok committees)
    -- The votes of the other slots of the epoch of `z` are gathered.
    (gathered : VotesGathered config honest z.state) :
    -- Some set `counted` of validators has the two properties below.
    ∃ counted : Finset ValidatorIndex,
      -- The target test of the epoch of `z` counts every validator of `counted`.
      (∀ indices, targetIndices config z.state (getCurrentEpoch z.state) = .ok indices →
        counted ⊆ indices.toFinset) ∧
      -- The set `counted` holds at least two thirds of the active stake of that epoch.
      2 * stake (fun index => balanceAt z.state index.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun index => balanceAt z.state index.toNat) counted :=
  exists_counted_quorumWith valid shared tail genesis parameters caps aligned roots lookahead false
    (fun _ => beforeGloas) (Nat.lt_trans beforeGloas (by decide))
    (fun gloas => absurd gloas (Nat.not_le_of_lt beforeGloas)) guard honestTail active unslashed
    margin altair low high last shuffleRoom committees gathered

/-- At every fork, at the last slot of a later epoch, honest validators outside that slot count. -/
theorem exists_counted_quorum_fork (valid : config.CommitteeCountsValid preset)
    {g x z : ForkedBeaconState preset}
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- A run `tail` leads from `x` to `z`.
    (tail : Run config checks x z)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has two slots at least, and the buffer of roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- `MAX_SEED_LOOKAHEAD` is at least two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The state is before PQ.
    (beforePq : z.fork < .pq)
    -- Assume that from Gloas the registry of `z` has at most `2^40` validators.
    (room : .glamsterdam ≤ z.fork → z.state.validators.data.size ≤ 2 ^ 40)
    -- The a priori guard holds on the branch from `x` through two epochs after it.
    (guard : forkGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The run from `x` to `z` is honest.
    (honestTail : tail.Honest config honest payloadVote key vrfSeed signing)
    -- At `x`, each honest validator is active in each epoch from that of `x` to two after it.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- At `x`, no honest validator is slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- At `x`, for each of the next two epochs, the honest stake without one slot has the margin.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          -- The margin takes the Gloas flag that the window through two epochs after `x` sets.
          forkStakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    -- The fork of `z` is Altair or later.
    (altair : .altair ≤ z.fork)
    -- The epoch of `z` is after that of `x`.
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch z.state).toNat)
    -- The epoch of `z` is at most two epochs after that of `x`.
    (high : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    -- The state `z` is at the last slot of its epoch.
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The active validators times the committees of its epoch fit in 64 bits.
    (shuffleRoom : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).length *
      ((getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The committees of its slot have values.
    (committees : ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat).mapM
      (fun position => getBeaconCommittee config z.state z.state.slot position.toUInt64) =
        .ok committees)
    -- The votes of the other slots of its epoch are gathered.
    (gathered : VotesGathered config honest z.state) :
    -- Some set `counted` of validators has the two properties below.
    ∃ counted : Finset ValidatorIndex,
      -- The target test of the epoch of `z` counts every validator of `counted`.
      (∀ indices, targetIndices config z.state (getCurrentEpoch z.state) = .ok indices →
        counted ⊆ indices.toFinset) ∧
      -- The set `counted` holds at least two thirds of the active stake of that epoch.
      2 * stake (fun index => balanceAt z.state index.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun index => balanceAt z.state index.toNat) counted :=
  exists_counted_quorumWith valid shared tail genesis parameters caps aligned roots lookahead _
    (fork_lt_glamsterdam_of_not_reachesGloas tail high) beforePq room guard honestTail active
    unslashed margin altair low high last shuffleRoom committees gathered

end EthLib.Consensus
