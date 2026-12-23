module

public import EthLib.Consensus.Proofs.LivenessPqLate
public import EthLib.Consensus.Proofs.PlausibleLiveness
public import EthLib.Consensus.Proofs.StakeMovement
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: plausible liveness of the beacon chain from PQ, with late votes

From PQ a block carries a vote at least `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot.

Here the blocks of an epoch also carry the votes of the last slots of the epoch before.

So the test of the previous epoch at the end of each epoch counts every honest validator.

Honest validators with two thirds of the stake and the margin then suffice, with no room for slots.

They extend the chain from a state at PQ through four epochs, and finalize a later epoch.

This is Theorem 2 of Casper FFG on the beacon chain.

The paper is [arXiv 1710.09437v4](https://arxiv.org/abs/1710.09437v4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {signing : XmssSigning}

/-! ## The previous epoch along a run -/

/-- From PQ, a state of a run from `x` reads its previous epoch as a state of that epoch did. -/
private theorem previousEpoch_of_run
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run starts at `x`, at PQ or later.
    {x w : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    -- The honest validators, their votes on payloads, keys and seeds, and the late and block slots.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {proposals : Set Slot}
    {gap : Nat}
    -- Each state of such a run up to four epochs on meets the conditions of the continuation.
    (continuation : ∀ (u : ForkedBeaconState preset) (run : Run config checks x u),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
        PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing late
          proposals gap u)
    -- A run leads from `x` to `w`.
    (run : Run config checks x w)
    -- Its steps are honest, with votes of the current epoch or of `late` slots.
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    -- The run applies blocks only at the slots of the proposals.
    (blocksRun : run.BlocksAt proposals)
    -- The state `w` is at most four epochs after `x`.
    (high : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4)
    -- The previous epoch of `w` is that of `x` or later.
    (low : (getCurrentEpoch x.state).toNat ≤ (getPreviousEpoch w.state).toNat)
    -- The previous epoch of `w` is not its current one.
    (started : getPreviousEpoch w.state ≠ getCurrentEpoch w.state) :
    -- The previous epoch fits the shuffle in 64 bits.
    (getActiveValidatorIndices w.state (getPreviousEpoch w.state)).length *
        ((getCommitteeCountPerSlot config w.state (getPreviousEpoch w.state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 ∧
      -- One of its slots is the last of the epoch.
      ∃ slot : Slot, computeEpochAtSlot preset slot = getPreviousEpoch w.state ∧
        (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        -- The committees of that slot have values.
        ∃ committees : List (Array ValidatorIndex), (List.range
            (getCommitteeCountPerSlot config w.state (getPreviousEpoch w.state)).toNat).mapM
          (fun position => getBeaconCommittee config w.state slot position.toUInt64) =
            .ok committees := by
  have previousNat := getPreviousEpoch_toNat w.state
  have startedNat : (getPreviousEpoch w.state).toNat + 1 = (getCurrentEpoch w.state).toNat := by
    have : (getPreviousEpoch w.state).toNat ≠ (getCurrentEpoch w.state).toNat :=
      fun equal => started (UInt64.toNat_inj.mp equal)
    omega
  -- The run enters the current epoch of `w` by a step from a state of the previous epoch.
  obtain ⟨m, n, pre, step, post, split, before, entered⟩ := run.split_at_flip
    (fun u => (getPreviousEpoch w.state).toNat < (getCurrentEpoch u.state).toNat)
    (Nat.not_lt.mpr (by omega)) (by omega)
  have below : (getCurrentEpoch m.state).toNat ≤ (getPreviousEpoch w.state).toNat :=
    Nat.le_of_not_lt before
  have above : (getPreviousEpoch w.state).toNat < (getCurrentEpoch n.state).toNat := entered
  have stepNat := step.chainStep.epoch_le_succ
  -- The step that enters the epoch is a slot step from the last slot of the epoch before.
  have lastM : (m.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    have crossing : getCurrentEpoch m.state < getCurrentEpoch n.state :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨ok, -⟩ := step.eq_slot_of_crossing crossing
    obtain ⟨-, moved⟩ := headerSlot_of_advanceSlotAcross ok
    have epochM := getCurrentEpoch_toNat m.state
    have epochN := getCurrentEpoch_toNat n.state
    rw [moved] at epochN
    rw [Nat.succ_div] at epochN
    split at epochN
    · rename_i divides
      exact Nat.mod_eq_zero_of_dvd divides
    · omega
  have later := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
  have epochM : (getCurrentEpoch w.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
    omega
  have inside : ∀ {u v : ForkedBeaconState preset} {other : Step config checks u v},
      pre.Contains other → run.Contains other := by
    intro _ _ other contained
    rw [split]
    exact (Run.contains_append _ post other).mpr (.inl (.earlier contained step))
  have conditions := continuation m pre (fun other contained => honestRun other (inside contained))
    (fun other contained => blocksRun other (inside contained)) (by omega)
  have steps : Relation.ReflTransGen (ChainStep config checks) m w :=
    ((Run.nil.snoc step).append post).chainSteps
  -- The states from `x` on stay in its fork.
  have forkM := fork_eq_of_chainSteps_of_pq pre.chainSteps pq
  have forkW := fork_eq_of_chainSteps_of_pq steps (forkM ▸ pq)
  obtain ⟨mFork, u⟩ := m
  obtain ⟨wFork, v⟩ := w
  dsimp only at forkW epochM conditions steps previousNat startedNat lastM ⊢
  subst forkW
  obtain ⟨room, -⟩ := previousCommittees_of_chainSteps apart steps epochM conditions.shuffleRoom
    conditions.committeeSizes
  obtain ⟨kept, count, -⟩ := committeesKept_of_chainSteps apart steps epochM
  have previousEq := getPreviousEpoch_eq_of_next epochM
  obtain ⟨committees, committeesOk⟩ := conditions.committees u.slot rfl
  refine ⟨room, u.slot, previousEq.symm, lastM, committees, ?_⟩
  rw [previousEq, count, ← committeesOk]
  congr 1
  funext position
  exact kept _ _ rfl

/-! ## One epoch with late votes -/

/-- From PQ, an honest continuation from the end of an epoch reaches the end of the next one.

An honest run from `x` reaches the end of an epoch after that of `x`, at most three after it.

The votes of that epoch but its last slots are gathered there, and the slot step out of it runs.

The continuation through the next epoch also gathers the late votes of the last slots.

At its end the votes of every slot of the epoch before are gathered.

It keeps the justified checkpoints and the bits that the slot step left. -/
private theorem exists_epochStagePqLate
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {fork : Fork} {x : ForkedBeaconState preset} {z n : BeaconState preset fork}
    (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {proposals : Set Slot}
    {gap : Nat}
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    (coveredLate : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 3 →
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat % preset.SLOTS_PER_EPOCH.toNat +
        preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat →
      late slot ∧ ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        (computeEpochAtSlot preset proposal).toNat = (computeEpochAtSlot preset slot).toNat + 1 ∧
        proposal.toNat ≤ slot.toNat + gap)
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
        PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing late
          proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : signing.Room honest)
    (pre : Run config checks x ⟨fork, z⟩)
    (honestPre : pre.HonestRecent config honest payloadVote late key vrfSeed signing)
    (blocksPre : pre.BlocksAt proposals)
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch z).toNat)
    (high : (getCurrentEpoch z).toNat + 1 ≤ (getCurrentEpoch x.state).toNat + 4)
    (last : (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (behind : z.latestBlockHeader.slot ≤ z.slot)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok ⟨fork, n⟩)
    (gathered : VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat z) :
    ∃ (z' : BeaconState preset fork) (run : Run config checks ⟨fork, n⟩ ⟨fork, z'⟩),
      run.HonestRecent config honest payloadVote late key vrfSeed signing ∧ run.BlocksAt proposals ∧
      (getCurrentEpoch z').toNat = (getCurrentEpoch z).toNat + 1 ∧
      (z'.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      z'.latestBlockHeader.slot ≤ z'.slot ∧
      z'.currentJustifiedCheckpoint = n.currentJustifiedCheckpoint ∧
      z'.previousJustifiedCheckpoint = n.previousJustifiedCheckpoint ∧
      z'.justificationBits = n.justificationBits ∧
      VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat z' ∧
      PreviousVotesGathered config honest z' := by
  have conditionsZ := continuation ⟨fork, z⟩ pre honestPre blocksPre (by dsimp only; omega)
  -- The slot step starts the next epoch, at its first slot, after the latest block header.
  obtain ⟨header, moved⟩ := headerSlot_of_advanceSlotAcross ok
  dsimp only at header moved
  have fresh : n.latestBlockHeader.slot < n.slot := by
    rw [header, UInt64.lt_iff_toNat_lt, moved]
    have := UInt64.le_iff_toNat_le.mp behind
    omega
  have first : n.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    rw [moved]
    exact last
  have nextEpoch : (getCurrentEpoch n).toNat = (getCurrentEpoch z).toNat + 1 := by
    rw [getCurrentEpoch_toNat, moved, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last),
      ← getCurrentEpoch_toNat]
  -- The committees of the epoch of `z` serve the previous epoch of the next one.
  have stepZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, z⟩ ⟨fork, n⟩ :=
    .single (.slot ok)
  obtain ⟨previousRoom, previousSizes⟩ := previousCommittees_of_chainSteps apart stepZ nextEpoch
    conditionsZ.shuffleRoom conditionsZ.committeeSizes
  have honestPre' : (pre.snoc (.slot ok)).HonestRecent config honest payloadVote late key vrfSeed
      signing :=
    honestPre.snoc (step := .slot ok) trivial
  have blocksPre' : (pre.snoc (.slot ok)).BlocksAt proposals :=
    blocksPre.snoc (step := .slot ok) trivial
  obtain ⟨v, run, honestRun, blocksRun, same, lastV, behindV, justified, bits, gatheredV, kept,
      lateGathered⟩ :=
    exists_epochContinuationPqLate (s := ⟨fork, n⟩) valid apart periodFits roots gloasRoots
      increment scaled incrementLe committeesPositive pq first fresh
      (fun slot epoch early => by
        have epochNat := congrArg UInt64.toNat epoch
        dsimp only at epochNat
        obtain ⟨proposal, member, after, delayed, sameEpoch, within⟩ :=
          covered slot (by omega) (by omega) early
        exact ⟨proposal, member, after, delayed, sameEpoch.trans epoch, within⟩)
      (fun _ => previousRoom)
      (fun slot index committee _ epoch _ below read =>
        previousSizes slot index committee epoch below read)
      (fun w run honestRun blocksRun same =>
        continuation w (pre.snoc (.slot ok) |>.append run) (honestPre'.append honestRun)
          (blocksPre'.append blocksRun) (by rw [same]; dsimp only; omega)) signersRoom
  dsimp only at same justified bits kept lateGathered
  refine ⟨v, run, honestRun, blocksRun, by rw [same, nextEpoch], lastV, behindV, justified,
    ((justified_frame_of_chainSteps run.chainSteps).1 same).2, bits, gatheredV, ?_⟩
  -- The flags of the early slots rotate to the previous epoch, and the late ones are gathered.
  exact previousVotesGathered_of_rotation pq apart ok last gathered run.chainSteps same kept
    lateGathered fun slot epoch lastSlot => by
      have epochNat := congrArg UInt64.toNat epoch
      exact coveredLate slot (by omega) (by omega) lastSlot

/-! ## The justification test at the end of an epoch -/

/-- From PQ, at the end of a later epoch, honest validators justify the previous epoch.

An honest run from `x` with recent votes reaches the state, at most four epochs after `x`.

The epoch of the state is at least two after that of `x`.

The votes of every slot of the previous epoch are gathered there.

The test of the previous epoch counts every honest validator, with two thirds of the stake. -/
private theorem counted_quorumPqLate (valid : config.CommitteeCountsValid preset)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x z : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (pq : .pq ≤ x.fork)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (delays : config.WithdrawalDelaysOrdered)
    (backlog : shared.ConsolidationBacklogsBounded)
    (guard : aprioriGuardAtWith config true x ((getCurrentEpoch x.state).toNat + 3))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {proposals : Set Slot}
    {gap : Nat}
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config true x ((getCurrentEpoch x.state).toNat + 3) ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest)
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
        PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing late
          proposals gap w)
    (run : Run config checks x z)
    (honestRun : run.HonestRecent config honest payloadVote late key vrfSeed signing)
    (blocksRun : run.BlocksAt proposals)
    (low : (getCurrentEpoch x.state).toNat + 2 ≤ (getCurrentEpoch z.state).toNat)
    (high : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4)
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (gathered : PreviousVotesGathered config honest z.state) :
    (∀ indices, targetIndices config z.state (getPreviousEpoch z.state) = .ok indices →
      honest ⊆ indices.toFinset) ∧
      2 * stake (fun index => balanceAt z.state index.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun index => balanceAt z.state index.toNat) honest := by
  obtain ⟨-, activeZ⟩ := active_of_runWith lookahead run (.inr pq) high
    fun i member epoch below atLeast =>
      active i member epoch (by have := UInt64.le_iff_toNat_le.mp below; omega) atLeast
  have unslashedZ : ∀ i ∈ honest,
      (z.state.validators.data[i.toNat]?).map (·.slashed) = some false :=
    fun i member => unslashed_of_builtRun honestRun.built
      (activeZ i member _ (by omega) (UInt64.le_refl _)) (unslashed i member)
  have previousNat := getPreviousEpoch_toNat z.state
  have started : getPreviousEpoch z.state ≠ getCurrentEpoch z.state := fun equal => by
    have := congrArg UInt64.toNat equal
    omega
  obtain ⟨room, slot, slotEpoch, lastSlot, committees, committeesOk⟩ :=
    previousEpoch_of_run parameters.lookahead pq continuation run honestRun blocksRun high
      (by omega) started
  have altair : .altair ≤ z.fork :=
    Nat.le_trans (by decide) (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps))
  refine ⟨targetIndices_previous_of_gathered valid altair last started room gathered
    (fun i member => activeZ i member _ (by omega) (getPreviousEpoch_le _)) unslashedZ slotEpoch
    lastSlot committeesOk, ?_⟩
  -- The a priori drift of the run carries two thirds from `x` to `z`.
  exact quorum_of_stakeMarginWith shared run genesis parameters caps aligned twoSlots true
    (fun flag => absurd flag Bool.noConfusion) (.of_pq_le pq) keys (fun _ => delays)
    (fun _ => backlog) (fun _ => (continuation z run honestRun blocksRun high).room) (by omega)
    guard (fun i member => activeZ i member _ (by omega) (UInt64.le_refl _))
    unslashedZ (fun i member => active i member _ (by omega) (Nat.le_refl _))
    (fun i _ slashed => honestRun.slashed_of_slashed i.toNat slashed) margin

/-! ## Plausible liveness from PQ with late votes -/

/-- Plausible liveness of the beacon chain from PQ, with the late votes of the epoch before.

The blocks of each epoch carry the votes of the last slots of the epoch before.

So at the end of each of three epochs, the test of the previous epoch counts every honest validator.

The honest stake must cover two thirds of the active stake and the margin, with no other room.

The a priori drift bounds each branch of the continuation, under its assumptions at PQ.

No two keys of the run may derive one legacy key at the upgrade to PQ.

The withdrawal delays are ordered.

Before PQ each consolidation backlog of the run to `x` fits the delay for unregistered validators.

The committee counts of the configuration must be valid. -/
theorem plausible_liveness_beacon_pq_late
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety and the bounds of the honest block.
    --
    -- It orders its caps, and its largest effective balances are whole numbers of increments.
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (roots : preset.RootsReachPreviousEpoch)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    -- A seed lookahead of four epochs fixes the activity of `e + 1` to `e + 4` at `x`.
    --
    -- Mainnet and minimal meet it.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The fork of `x` is PQ or later, in an epoch `e` past the first.
    (pq : .pq ≤ x.fork) (started : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- Assume that no two keys of the run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that before PQ each consolidation backlog of the run to `x` fits that delay.
    --
    -- The states of the run from PQ on meet it vacuously.
    (backlog : shared.ConsolidationBacklogsBounded)
    -- The guard of the a priori drift, with the churns of Gloas, holds at `x` through `e + 4`.
    (guard : aprioriGuardAtWith config true x ((getCurrentEpoch x.state).toNat + 3))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e` to `e + 4`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- At `x`, three times the honest stake covers twice the active stake and the margin.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config true x ((getCurrentEpoch x.state).toNat + 3) ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest)
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    --
    -- Each old vote has a source at most the justified epoch at `x`, a target at most `e`.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x.state)
    {late : Slot → Prop} {proposals : Set Slot}
    {gap : Nat}
    -- Each slot that `late` takes is in an epoch after `e`.
    (lateFrom : ∀ slot : Slot, late slot →
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat)
    -- Take a slot of `e + 1` to `e + 4`, but not one of its last few.
    --
    -- It has a proposal at least the delay after it, in its epoch and within the gap.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Take one of the last few slots of `e + 1` to `e + 3`: `late` takes it.
    --
    -- It has a proposal at least the delay after it, in the next epoch and within the gap.
    (coveredLate : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 3 →
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat % preset.SLOTS_PER_EPOCH.toNat +
        preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat →
      late slot ∧ ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        (computeEpochAtSlot preset proposal).toNat = (computeEpochAtSlot preset slot).toNat + 1 ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` with recent votes, up to `e + 4`, meets the conditions.
    --
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
        PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing late
          proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : signing.Room honest) :
    -- Then a run from `x` by honest steps finalizes `e + 1` or later, above the justified epoch.
    --
    -- It ends in `e + 5` or before.
    --
    -- Its votes are votes of honest validators, and no honest validator becomes slashable.
    ∃ (y : ForkedBeaconState preset) (run : Run config checks x y),
      run.HonestRecent config honest payloadVote late key vrfSeed signing ∧
      (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      (getCurrentEpoch x.state).toNat + 1 ≤ y.state.finalizedCheckpoint.epoch.toNat ∧
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 5 ∧
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i := by
  have twoSlots := roots.twoSlots
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have apart := parameters.lookahead
  have fourRoots := parameters.roots
  have gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    omega
  have invariantX := Run.invariant (Genesis.invariant genesis) shared
  -- The slot step out of each state of the continuation stays in the fork of `x`.
  have nextOf : ∀ {z : BeaconState preset x.fork} (run : Run config checks x ⟨x.fork, z⟩),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch z).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      ∃ n : BeaconState preset x.fork,
        advanceSlotAcross config checks ⟨x.fork, z⟩ = .ok ⟨x.fork, n⟩ := by
    intro z run honestRun blocksRun high
    obtain ⟨⟨nextFork, n⟩, ok⟩ := (continuation _ run honestRun blocksRun high).slot
    obtain rfl : nextFork = x.fork := (ChainStep.slot ok).fork_eq_of_pq pq
    exact ⟨n, ok⟩
  -- Empty slots lead from `x` to the first slot of the next epoch.
  obtain ⟨s1, r1, honest1, none1, epoch1, first1, fresh1⟩ :=
    exists_slotsContinuation (honest := honest) (payloadVote := payloadVote) (key := key)
      (vrfSeed := vrfSeed) positive (headerSlot_le_of_run genesis shared)
      fun w run none same =>
        (continuation w run (Run.Honest.toRecent (run.honest_of_blockCount (honest := honest)
            (payloadVote := payloadVote) (key := key) (vrfSeed := vrfSeed) none))
          (run.blocksAt_of_blockCount none) (by rw [same]; omega)).slot
  have honestR1 : r1.HonestRecent config honest payloadVote late key vrfSeed signing :=
      honest1.toRecent
  have blocks1 : r1.BlocksAt proposals := r1.blocksAt_of_blockCount none1
  obtain ⟨fork1, s1⟩ := s1
  obtain rfl : fork1 = x.fork := fork_eq_of_chainSteps_of_pq r1.chainSteps pq
  dsimp only at epoch1 first1 fresh1
  -- The first epoch gathers its early votes; no slot of `e` is late.
  obtain ⟨z1, q1, honestQ1, blocksQ1, same1, lastZ1, behindZ1, -, -, gatheredZ1, -, -⟩ :=
    exists_epochContinuationPqLate (s := ⟨x.fork, s1⟩) valid apart periodFits roots gloasRoots
      increment scaled incrementLe committeesPositive pq first1 fresh1
      (fun slot epoch early => by
        have epochNat := congrArg UInt64.toNat epoch
        dsimp only at epochNat
        obtain ⟨proposal, member, after, delayed, sameEpoch, within⟩ :=
          covered slot (by omega) (by omega) early
        exact ⟨proposal, member, after, delayed, sameEpoch.trans epoch, within⟩)
      (fun ⟨slot, lateSlot, epoch, _⟩ => by
        have := lateFrom slot lateSlot
        have previousNat := getPreviousEpoch_toNat s1
        rw [epoch] at this
        dsimp only at this
        omega)
      (fun slot _ _ lateSlot epoch _ _ _ => by
        have := lateFrom slot lateSlot
        have previousNat := getPreviousEpoch_toNat s1
        rw [epoch] at this
        dsimp only at this
        omega)
      (fun w run honestRun blocksRun same =>
        continuation w (r1.append run) (honestR1.append honestRun) (blocks1.append blocksRun)
          (by rw [same]; dsimp only; omega)) signersRoom
  dsimp only at same1
  have honestP1 : (r1.append q1).HonestRecent config honest payloadVote late key vrfSeed signing :=
    honestR1.append honestQ1
  have blocksP1 : (r1.append q1).BlocksAt proposals := blocks1.append blocksQ1
  obtain ⟨n1, ok1⟩ := nextOf (r1.append q1) honestP1 blocksP1 (by rw [same1]; omega)
  -- Three more epochs each gather all their votes and those of the epoch before.
  obtain ⟨z2, q2, honestQ2, blocksQ2, epochZ2, lastZ2, behindZ2, justifiedZ2, previousZ2, bitsZ2,
      gatheredZ2, previousGatheredZ2⟩ :=
    exists_epochStagePqLate valid apart periodFits roots gloasRoots increment scaled incrementLe
      committeesPositive pq covered coveredLate continuation signersRoom (r1.append q1) honestP1
      blocksP1
      (by rw [same1]; omega) (by rw [same1]; omega) lastZ1 behindZ1 ok1 gatheredZ1
  let t2 := (q1.snoc (.slot ok1)).append q2
  have honestT2 : t2.HonestRecent config honest payloadVote late key vrfSeed signing :=
    Run.HonestRecent.append (honestQ1.snoc (step := .slot ok1) trivial) honestQ2
  have blocksT2 : t2.BlocksAt proposals :=
    Run.BlocksAt.append (blocksQ1.snoc (step := .slot ok1) trivial) blocksQ2
  have epochZ2Nat : (getCurrentEpoch z2).toNat = (getCurrentEpoch x.state).toNat + 2 := by
    rw [epochZ2, same1, epoch1]
  obtain ⟨n2, ok2⟩ := nextOf (r1.append t2) (honestR1.append honestT2) (blocks1.append blocksT2)
    (by omega)
  obtain ⟨z3, q3, honestQ3, blocksQ3, epochZ3, lastZ3, behindZ3, justifiedZ3, previousZ3, bitsZ3,
      gatheredZ3, previousGatheredZ3⟩ :=
    exists_epochStagePqLate valid apart periodFits roots gloasRoots increment scaled incrementLe
      committeesPositive pq covered coveredLate continuation signersRoom (r1.append t2)
      (honestR1.append honestT2) (blocks1.append blocksT2) (by omega) (by omega) lastZ2 behindZ2
      ok2 gatheredZ2
  let t3 := (t2.snoc (.slot ok2)).append q3
  have honestT3 : t3.HonestRecent config honest payloadVote late key vrfSeed signing :=
    Run.HonestRecent.append (honestT2.snoc (step := .slot ok2) trivial) honestQ3
  have blocksT3 : t3.BlocksAt proposals :=
    Run.BlocksAt.append (blocksT2.snoc (step := .slot ok2) trivial) blocksQ3
  have epochZ3Nat : (getCurrentEpoch z3).toNat = (getCurrentEpoch x.state).toNat + 3 := by
    rw [epochZ3, epochZ2Nat]
  obtain ⟨n3, ok3⟩ := nextOf (r1.append t3) (honestR1.append honestT3) (blocks1.append blocksT3)
    (by omega)
  obtain ⟨z4, q4, honestQ4, blocksQ4, epochZ4, lastZ4, -, justifiedZ4, previousZ4, bitsZ4, -,
      previousGatheredZ4⟩ :=
    exists_epochStagePqLate valid apart periodFits roots gloasRoots increment scaled incrementLe
      committeesPositive pq covered coveredLate continuation signersRoom (r1.append t3)
      (honestR1.append honestT3) (blocks1.append blocksT3) (by omega) (by omega) lastZ3 behindZ3
      ok3 gatheredZ3
  let t4 := (t3.snoc (.slot ok3)).append q4
  have honestT4 : t4.HonestRecent config honest payloadVote late key vrfSeed signing :=
    Run.HonestRecent.append (honestT3.snoc (step := .slot ok3) trivial) honestQ4
  have blocksT4 : t4.BlocksAt proposals :=
    Run.BlocksAt.append (blocksT3.snoc (step := .slot ok3) trivial) blocksQ4
  have epochZ4Nat : (getCurrentEpoch z4).toNat = (getCurrentEpoch x.state).toNat + 4 := by
    rw [epochZ4, epochZ3Nat]
  have honestR4 : (r1.append t4).HonestRecent config honest payloadVote late key vrfSeed signing :=
    honestR1.append honestT4
  have blocksR4 : (r1.append t4).BlocksAt proposals := blocks1.append blocksT4
  obtain ⟨n4, ok4⟩ := nextOf (r1.append t4) honestR4 blocksR4 (by omega)
  -- At the ends of `e + 2`, `e + 3` and `e + 4` honest validators justify the previous epoch.
  obtain ⟨counted2, quorum2⟩ := counted_quorumPqLate valid parameters caps aligned twoSlots
    lookahead shared genesis pq keys delays backlog guard active unslashed margin continuation
    (r1.append t2) (honestR1.append honestT2)
    (blocks1.append blocksT2) (by dsimp only; omega) (by dsimp only; omega) lastZ2
    previousGatheredZ2
  obtain ⟨counted3, quorum3⟩ := counted_quorumPqLate valid parameters caps aligned twoSlots
    lookahead shared genesis pq keys delays backlog guard active unslashed margin continuation
    (r1.append t3) (honestR1.append honestT3)
    (blocks1.append blocksT3) (by dsimp only; omega) (by dsimp only; omega) lastZ3
    previousGatheredZ3
  obtain ⟨counted4, quorum4⟩ := counted_quorumPqLate valid parameters caps aligned twoSlots
    lookahead shared genesis pq keys delays backlog guard active unslashed margin continuation
    (r1.append t4) honestR4 blocksR4
    (by dsimp only; omega) (by dsimp only; omega) lastZ4 previousGatheredZ4
  have pastGenesis : GENESIS_EPOCH + 1 < getCurrentEpoch z2 := by
    rw [UInt64.lt_iff_toNat_lt, epochZ2Nat]
    have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
    omega
  -- So the epoch before the first of them, `e + 1`, or a later one is finalized.
  obtain ⟨finalizedNat, -⟩ := advanceSlotAcross_finalizesPreviousPq pq ok2 lastZ2 pastGenesis
    counted2 quorum2 justifiedZ3 bitsZ3 (by rw [epochZ3]) ok3 lastZ3 counted3 quorum3 justifiedZ4
    previousZ4 bitsZ4 (by rw [epochZ4]) ok4 lastZ4 counted4 quorum4
  -- The votes of the run are those of its honest blocks, all after the empty slots.
  have votesOf : ∀ {vote}, vote ∈ ((r1.append t4).snoc (.slot ok4)).votes →
      vote ∈ (r1.append t4).votes ∧ vote ∈ t4.votes := fun member =>
    ⟨Run.mem_votes_of_snocSlot member,
      Run.mem_votes_of_append none1 (Run.mem_votes_of_snocSlot member)⟩
  have invariant1 := Run.invariant invariantX r1
  have lateFromX : ∀ slot, late slot → getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot :=
    fun slot lateSlot => UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (lateFrom slot lateSlot))
  have lateFrom1 : ∀ slot, late slot → getCurrentEpoch s1 ≤ computeEpochAtSlot preset slot :=
    fun slot lateSlot => UInt64.le_iff_toNat_le.mpr (by have := lateFrom slot lateSlot; omega)
  -- Before each step of the run the current epoch, and a previous one with a late slot, fit.
  have room : ∀ (before after : ForkedBeaconState preset)
      (step : Step config checks before after), (r1.append t4).Contains step →
      ∀ epoch : Epoch, epoch = getCurrentEpoch before.state ∨
        (epoch = getPreviousEpoch before.state ∧
          ∃ slot, late slot ∧ computeEpochAtSlot preset slot = epoch) →
      (getActiveValidatorIndices before.state epoch).length *
        ((getCommitteeCountPerSlot config before.state epoch).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    intro before after step member epoch which
    obtain ⟨pre, post, split⟩ := (r1.append t4).contains_split step member
    have inside : ∀ {u v : ForkedBeaconState preset} {other : Step config checks u v},
        pre.Contains other → (r1.append t4).Contains other := by
      intro _ _ other contained
      rw [split]
      exact (Run.contains_append _ post other).mpr (.inl (.earlier contained step))
    have honestPre : pre.HonestRecent config honest payloadVote late key vrfSeed signing :=
      fun other contained => honestR4 other (inside contained)
    have blocksPre : pre.BlocksAt proposals :=
      fun other contained => blocksR4 other (inside contained)
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
    dsimp only at later
    rcases which with rfl | ⟨rfl, slot, lateSlot, slotEpoch⟩
    · exact (continuation before pre honestPre blocksPre (by omega)).shuffleRoom
    · have lateNat := lateFrom slot lateSlot
      rw [slotEpoch] at lateNat
      have previousNat := getPreviousEpoch_toNat before.state
      exact (previousEpoch_of_run apart pq continuation pre honestPre blocksPre (by omega)
        (by omega) fun equal => by have := congrArg UInt64.toNat equal; omega).1
  refine ⟨⟨x.fork, n4⟩, (r1.append t4).snoc (.slot ok4),
    honestR4.snoc (step := .slot ok4) trivial,
    fun vote member => (honestR4.vote_fresh invariantX lateFromX (votesOf member).1).1, ?_, ?_, ?_,
    ?_⟩
  · -- The finalized epoch is `e + 1` or later.
    dsimp only
    omega
  · -- The finalized epoch is past the justified one at `x`.
    have settled := invariantX.settled
    unfold JustifiedSettled at settled
    have previous := getPreviousEpoch_le x.state
    dsimp only
    rw [UInt64.lt_iff_toNat_lt]
    have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans settled previous)
    omega
  · -- The run ends at the first slot of `e + 5`.
    obtain ⟨-, moved⟩ := headerSlot_of_advanceSlotAcross ok4
    dsimp only at moved ⊢
    rw [getCurrentEpoch_toNat, moved, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastZ4),
      ← getCurrentEpoch_toNat]
    omega
  · -- The honest validators vote once in each epoch, from the justified source of that epoch.
    --
    -- New votes have a fresh source and a target from the first epoch of the continuation on.
    --
    -- So none of them becomes slashable.
    intro i member
    refine not_slashableIn_union_of_fresh (source := x.state.currentJustifiedCheckpoint.epoch)
      (target := getCurrentEpoch s1) (safe i member) (fun data old => ?_)
      (fun data new => ?_) (fun data1 data2 one two same => ?_)
      (fun data1 data2 one two before => ?_)
    · obtain ⟨source, target⟩ := fresh i member data old
      refine ⟨source, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, epoch1]
      have := UInt64.le_iff_toNat_le.mp target
      omega
    · exact ⟨(honestR4.vote_fresh invariantX lateFromX (votesOf new).1).2.1,
        (honestT4.vote_fresh invariant1 lateFrom1 (votesOf new).2).2.2⟩
    · exact honestR4.vote_eq rfl apart
        (fun slot lateSlot => by have := lateFrom slot lateSlot; omega) room
        (votesOf one).1 (votesOf two).1 same
    · exact honestR4.source_le invariantX (votesOf one).1 (votesOf two).1 before

/-- The conditions on a PQ state of the continuation other than its shuffle room and committees.

From PQ, the preset bounds derive both from the registry cap on the state. -/
structure PqLateContinuationSteps (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (signing : XmssSigning)
    (late : Slot → Prop) (proposals : Set Slot) (gap : Nat) (w : ForkedBeaconState preset) :
    Prop where
  /-- The state is at PQ or later. -/
  pq : .pq ≤ w.fork
  /-- Assume that the registry has at most `2^40` keys.

  Then no index carries the flag of a builder index. -/
  room : w.state.validators.data.size ≤ 2 ^ 40
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config checks w = .ok next
  /-- Each committee of the current epoch has at most the largest size of a committee.

  It serves the next epoch, which reads it for the previous epoch. -/
  committeeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch w.state →
    index < getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state) →
    getBeaconCommittee config w.state slot index = .ok committee →
      committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget.

  It also meets the PQ conditions, for a window with the late slots of the previous epoch.

  The payload votes of those late slots meet the clause of the conditions, as at their own slot.

  That is a choice of the model, as the payload votes are: the theorems hold for each such choice.
  -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config checks honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer ∧
        PqProposalConditions config checks honest key vrfSeed signing late gap w.state
          proposer ∧
        ∀ slot : Slot, IncludableSlot late gap w.state slot →
          computeEpochAtSlot preset slot = getPreviousEpoch w.state →
            payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
              getBlockRootAtSlot w.state slot = .ok data.beaconBlockRoot →
              isAttestationSameSlot w.state data = .ok true → payloadVote slot = 0

/-- The preset bounds derive the shuffle room and committee existence of a PQ continuation state. -/
theorem PqLateContinuationSteps.toConditions (valid : config.CommitteeCountsValid preset)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {proposals : Set Slot} {gap : Nat} {w : ForkedBeaconState preset}
    -- Assume the preset meets the parameters of accountable safety and the PQ committee bounds.
    (parameters : DirectSafety.Parameters preset) (fit : preset.PqContinuationCommitteesFit)
    -- Assume the state meets the remaining conditions of the PQ continuation.
    (steps : PqLateContinuationSteps config checks honest payloadVote key vrfSeed signing late
      proposals gap w) :
    -- Then the state meets the full conditions of the PQ continuation.
    PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing late
      proposals gap w :=
  { pq := steps.pq, room := steps.room, slot := steps.slot,
    shuffleRoom := shuffleRoom_of_size_le_of_pq valid w.state fit steps.pq steps.room,
    committees := committees_of_size_le_of_pq valid w.state parameters fit steps.pq steps.room,
    committeeSizes := steps.committeeSizes, propose := steps.propose }

/-- Plausible liveness from PQ with late votes, with shuffle room and committees from the key cap.

The preset bounds and the cap of `2^40` keys on each state give both. -/
theorem plausible_liveness_beacon_pq_late_of_steps
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety and the bounds of the honest block.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The slots of an eth1 voting period fit in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The increment of an effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest cap on an effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The largest count of PQ committees of a slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    -- A seed lookahead of four epochs fixes the activity of `e + 1` to `e + 4` at `x`.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The fork of `x` is PQ or later, in an epoch `e` past the first.
    (pq : .pq ≤ x.fork) (started : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- Assume that no two keys of the run derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that before PQ each consolidation backlog of the run to `x` fits that delay.
    (backlog : shared.ConsolidationBacklogsBounded)
    -- The guard of the a priori drift, with the churns of Gloas, holds at `x` through `e + 4`.
    (guard : aprioriGuardAtWith config true x ((getCurrentEpoch x.state).toNat + 3))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e` to `e + 4`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- At `x`, three times the honest stake covers twice the active stake and the margin.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config true x ((getCurrentEpoch x.state).toNat + 3) ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest)
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote has a source at most the justified epoch at `x`, a target at most `e`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x.state)
    {late : Slot → Prop} {proposals : Set Slot}
    {gap : Nat}
    -- Each slot that `late` takes is in an epoch after `e`.
    (lateFrom : ∀ slot : Slot, late slot →
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat)
    -- Every early slot of `e + 1` to `e + 4` has a proposal after the PQ delay in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Every late slot of `e + 1` to `e + 3` is taken by `late` and covered in the next epoch.
    (lateCovered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 3 →
      preset.SLOTS_PER_EPOCH.toNat ≤
        slot.toNat % preset.SLOTS_PER_EPOCH.toNat +
          preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat →
      late slot ∧ ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        (computeEpochAtSlot preset proposal).toNat = (computeEpochAtSlot preset slot).toNat + 1 ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Assume the preset meets the PQ committee bounds.
    (fit : preset.PqContinuationCommitteesFit)
    -- Assume each state of an honest run from `x` up to `e + 4` meets the remaining conditions.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4 →
        PqLateContinuationSteps config checks honest payloadVote key vrfSeed signing late
          proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : signing.Room honest) :
    -- Then a run from `x` by honest steps finalizes `e + 1` or later, above the justified epoch.
    ∃ (y : ForkedBeaconState preset) (run : Run config checks x y),
      -- The run is honest with recent votes.
      run.HonestRecent config honest payloadVote late key vrfSeed signing ∧
      -- Its votes are votes of honest validators.
      (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      -- The finalized epoch at `y` is at least `e + 1`.
      (getCurrentEpoch x.state).toNat + 1 ≤ y.state.finalizedCheckpoint.epoch.toNat ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- The run ends in `e + 5` or before.
      (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 5 ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beacon_pq_late valid parameters caps aligned roots periodFits increment scaled
    incrementLe committeesPositive lookahead shared genesis pq started keys delays backlog guard
    active unslashed margin safe fresh lateFrom covered lateCovered
    (fun w run honestRun blocksRun high =>
      (continuation w run honestRun blocksRun high).toConditions valid parameters fit)
    signersRoom

end EthLib.Consensus
