module

public import EthLib.Consensus.Proofs.LivenessPqQuorum
public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.StakeMovement
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.FfgSlotSteps

/-!
# Proofs: plausible liveness of the beacon chain from PQ, with the votes of the current epoch

From PQ a block carries a vote at least `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot.

Here the blocks carry votes of the current epoch only, so each epoch misses its last slots.

Honest validators with two thirds of the stake, the margin, and room for the missed slots suffice.

They can then extend the chain from a state at PQ, and finalize the next epoch.

This is Theorem 2 of Casper FFG on the beacon chain.

The paper is [arXiv 1710.09437v4](https://arxiv.org/abs/1710.09437v4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## One epoch of the continuation -/

/-- From PQ, an honest continuation through a later epoch, from its first state, reaches its end.

An honest run from `x` reaches the first state, at the first slot of an epoch after that of `x`.

That epoch is at most two after that of `x`, and the first state has no upgrade due.

Its slot is after its latest block header.

The run gathers the votes of all slots of the epoch but the last few.

Those are the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots. -/
private theorem exists_epochStagePq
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
    {x s : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {counter : ValidatorIndex → Cryptography.Xmss.XMSSLeafCounter}
    {duties : ValidatorIndex → List XmssDuty} {proposals : Set Slot} {gap : Nat}
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        PqContinuationConditions config checks honest payloadVote key vrfSeed counter
          duties proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : XmssSignersRoom honest counter duties)
    (pre : Run config checks x s) (honestPre : pre.Honest config honest payloadVote key vrfSeed)
    (blocksPre : pre.BlocksAt proposals)
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch s.state).toNat)
    (high : (getCurrentEpoch s.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    (first : s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    (fresh : s.state.latestBlockHeader.slot < s.state.slot)
    (notDue : upgradeDue config s = false) :
    ∃ (z : ForkedBeaconState preset) (run : Run config checks s z),
      run.Honest config honest payloadVote key vrfSeed ∧ run.BlocksAt proposals ∧ z.fork = s.fork ∧
      getCurrentEpoch z.state = getCurrentEpoch s.state ∧
      (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      z.state.latestBlockHeader.slot ≤ z.state.slot ∧
      z.state.currentJustifiedCheckpoint = s.state.currentJustifiedCheckpoint ∧
      z.state.justificationBits = s.state.justificationBits ∧
      VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat z.state := by
  refine exists_epochContinuationPq (gap := gap) valid apart periodFits roots gloasRoots increment
    scaled incrementLe committeesPositive (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
    first fresh notDue ?_ ?_ signersRoom
  · intro slot epoch fits
    have epochNat := congrArg UInt64.toNat epoch
    obtain ⟨proposal, member, after, delayed, sameEpoch, within⟩ :=
      covered slot (by omega) (by omega) fits
    exact ⟨proposal, member, after, delayed, sameEpoch.trans epoch, within⟩
  · -- Each state of the epoch is a state of a continuation from `x`.
    intro w run honestRun blocksRun same
    exact continuation w (pre.append run) (honestPre.append honestRun)
      (blocksPre.append blocksRun) (by rw [same]; exact high)

/-! ## The justification test at the end of an epoch -/

/-- From PQ, at the last slot of a later epoch, the honest validators outside its last slots count.

They also hold two thirds of the active stake.

An honest run from `x` at PQ reaches the state, at most two epochs after that of `x`.

The quorum premise carries two thirds from `x` to the state, for each part of the honest set.

The margin holds at `x` without the committees of the last slots of the epoch of the state.

The votes of the other slots of that epoch are gathered. -/
theorem exists_counted_quorumPq (valid : config.CommitteeCountsValid preset)
    {x z : ForkedBeaconState preset} (tail : Run config checks x z) (pq : .pq ≤ x.fork)
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    (honestTail : tail.Honest config honest payloadVote key vrfSeed)
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`, and not slashed.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    {extra : Nat}
    -- For each part of the honest set, two thirds and the extra term at `x` give two thirds here.
    (quorum : ∀ part ⊆ honest,
      2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
        3 * stake (fun i => balanceAt x.state i.toNat) part →
      2 * stake (fun i => balanceAt z.state i.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun i => balanceAt z.state i.toNat) part)
    -- In `e + 1` and `e + 2`, take any small set of active validators.
    --
    -- It holds at most the missed slots' share of them, plus one each.
    --
    -- Without it, three times the honest stake at `x` covers twice the active stake and the term.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat *
          ((getActiveValidatorIndices x.state epoch).length / preset.SLOTS_PER_EPOCH.toNat + 1) →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch z.state).toNat)
    (high : (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The active validators times the committees of its epoch fit in 64 bits.
    (shuffleRoom : (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).length *
      ((getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The committees of each slot of its epoch have values.
    (committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch z.state →
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config z.state (getCurrentEpoch z.state)).toNat).mapM
        (fun position => getBeaconCommittee config z.state slot position.toUInt64) =
          .ok committees)
    -- The votes of the other slots of its epoch are gathered.
    (gathered : VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat
      z.state) :
    ∃ counted : Finset ValidatorIndex,
      (∀ indices, targetIndices config z.state (getCurrentEpoch z.state) = .ok indices →
        counted ⊆ indices.toFinset) ∧
      2 * stake (fun index => balanceAt z.state index.toNat)
          (getActiveValidatorIndices z.state (getCurrentEpoch z.state)).toFinset ≤
        3 * stake (fun index => balanceAt z.state index.toNat) counted := by
  obtain ⟨fixed, activeZ⟩ := active_of_run lookahead tail (.inr pq) high active
  have unslashedZ : ∀ i ∈ honest,
      (z.state.validators.data[i.toNat]?).map (·.slashed) = some false :=
    fun i member => unslashed_of_honestRun honestTail (activeZ i member) (unslashed i member)
  obtain ⟨list, listOk⟩ := committees z.state.slot rfl
  have altair : .altair ≤ z.fork :=
    Nat.le_trans (by decide) (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mod_zero] at last
      omega
    · exact positive
  -- The test counts every honest validator outside the committees of the last slots.
  refine ⟨honest \ lastSlotsMembers config preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat z.state,
    targetIndices_of_votesGatheredWith valid altair last shuffleRoom gathered activeZ unslashedZ
      listOk (fun _ _ _ epoch lastSlot below computed => mem_lastSlotsMembers epoch lastSlot below
        computed), ?_⟩
  exact quorum_without_lastSlots tail (.inr pq) fixed positive committees quorum
    (margin _ low high)

/-! ## The continuation through two epochs -/

/-- Plausible liveness of the beacon chain from PQ, given the step that carries two thirds.

The blocks carry votes of the current epoch only, so each epoch misses its last slots.

The quorum premise holds for each part of the honest set.

It holds at each state of the continuation at the end of an epoch.

There it turns two thirds and an extra term at `x` into two thirds.

The committee counts of the configuration must be valid. -/
theorem plausible_liveness_beacon_pq_of_quorum
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the bounds of the honest block.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    -- A seed lookahead of two epochs fixes the activity of `e + 1` and `e + 2` at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`, at PQ, in an epoch `e` past the first.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (pq : .pq ≤ x.fork) (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`, and not slashed.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    {extra : Nat}
    -- In `e + 1` and `e + 2`, take any small set of active validators.
    --
    -- It holds at most the missed slots' share of them, plus one each.
    --
    -- Without it, three times the honest stake at `x` covers twice the active stake and the term.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat *
          ((getActiveValidatorIndices x.state epoch).length / preset.SLOTS_PER_EPOCH.toNat + 1) →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    --
    -- Each old vote has a source at most the justified epoch at `x`, a target at most `e`.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x.state)
    {counter : ValidatorIndex → Cryptography.Xmss.XMSSLeafCounter}
    {duties : ValidatorIndex → List XmssDuty} {proposals : Set Slot} {gap : Nat}
    -- Take a slot of `e + 1` or `e + 2`, but not one of its last few.
    --
    -- It has a proposal at least the delay after it, in its epoch and within the gap.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the PQ conditions.
    --
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        PqContinuationConditions config checks honest payloadVote key vrfSeed counter
          duties proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : XmssSignersRoom honest counter duties)
    -- At each state of such a run up to `e + 2` and at the end of an epoch, the quorum step holds.
    --
    -- It holds for each honest part.
    (quorum : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (w.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ part ⊆ honest,
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset + extra ≤
          3 * stake (fun i => balanceAt x.state i.toNat) part →
        2 * stake (fun i => balanceAt w.state i.toNat)
            (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
          3 * stake (fun i => balanceAt w.state i.toNat) part) :
    -- Then a run from `x` by honest steps finalizes `e + 1`, above the justified epoch at `x`.
    --
    -- Its votes are votes of honest validators, and no honest validator becomes slashable.
    ∃ (y : ForkedBeaconState preset) (run : Run config checks x y),
      run.Honest config honest payloadVote key vrfSeed ∧ (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have invariantX := Run.invariant (Genesis.invariant genesis) shared
  have altair : .altair ≤ x.fork := Nat.le_trans (by decide) pq
  -- The extension runs to the end of the epoch, then through two more epochs.
  --
  -- Empty slots lead from `x` to the first slot of the next epoch.
  obtain ⟨s1, r1, honest1, none1, epoch1, first1, fresh1⟩ :=
    exists_slotsContinuation (honest := honest) (key := key) (vrfSeed := vrfSeed) positive
      (headerSlot_le_of_run genesis shared) fun w run none same =>
        (continuation w run (run.honest_of_blockCount none) (run.blocksAt_of_blockCount none)
          (by rw [same]; omega)).slot
  have blocks1 : r1.BlocksAt proposals := r1.blocksAt_of_blockCount none1
  have notDue1 : upgradeDue config s1 = false := by
    refine r1.notDue_of_moved (fun same => ?_) fresh1
    have := congrArg UInt64.toNat same
    omega
  -- In each of the two epochs, honest proposers carry the honest votes of its early slots.
  --
  -- The first epoch of the continuation gathers its votes.
  obtain ⟨z1, q1, honestQ1, blocksQ1, forkZ1, epochZ1, lastZ1, behindZ1, justifiedZ1, bitsZ1,
      gatheredZ1⟩ :=
    exists_epochStagePq valid apart periodFits roots gloasRoots increment scaled incrementLe
      committeesPositive pq covered continuation signersRoom r1 honest1 blocks1 (by omega)
      (by omega) first1 fresh1 notDue1
  have epochZ1Nat : (getCurrentEpoch z1.state).toNat = (getCurrentEpoch x.state).toNat + 1 := by
    rw [epochZ1, epoch1]
  have conditions1 := continuation z1 (r1.append q1) (honest1.append honestQ1)
    (blocks1.append blocksQ1) (by omega)
  -- The slot step out of its last slot starts the second epoch.
  obtain ⟨s2, ok1⟩ := conditions1.slot
  obtain ⟨header2, moved2⟩ := headerSlot_of_advanceSlotAcross ok1
  have fresh2 : s2.state.latestBlockHeader.slot < s2.state.slot := by
    rw [header2, UInt64.lt_iff_toNat_lt, moved2]
    have := UInt64.le_iff_toNat_le.mp behindZ1
    omega
  have first2 : s2.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    rw [moved2]
    exact lastZ1
  have epoch2 : (getCurrentEpoch s2.state).toNat = (getCurrentEpoch x.state).toNat + 2 := by
    rw [getCurrentEpoch_toNat, moved2, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastZ1),
      ← getCurrentEpoch_toNat, epochZ1Nat]
  have honest2 : (r1.append (q1.snoc (.slot ok1))).Honest config honest payloadVote key vrfSeed :=
    honest1.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial)
  have blocks2 : (r1.append (q1.snoc (.slot ok1))).BlocksAt proposals :=
    blocks1.append (blocksQ1.snoc (step := .slot ok1) trivial)
  -- The second epoch of the continuation gathers its votes.
  obtain ⟨z2, q2, honestQ2, blocksQ2, forkZ2, epochZ2, lastZ2, behindZ2, justifiedZ2, bitsZ2,
      gatheredZ2⟩ :=
    exists_epochStagePq valid apart periodFits roots gloasRoots increment scaled incrementLe
      committeesPositive pq covered continuation signersRoom (r1.append (q1.snoc (.slot ok1)))
      honest2 blocks2 (by omega) (by omega) first2 fresh2 ((Step.slot ok1).notDue_of_fresh fresh2)
  have epochZ2Nat : (getCurrentEpoch z2.state).toNat = (getCurrentEpoch x.state).toNat + 2 := by
    rw [epochZ2, epoch2]
  let tail := (q1.snoc (.slot ok1)).append q2
  have honestTail : tail.Honest config honest payloadVote key vrfSeed :=
    Run.Honest.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial) honestQ2
  have honest3 : (r1.append tail).Honest config honest payloadVote key vrfSeed :=
    honest1.append honestTail
  have blocks3 : (r1.append tail).BlocksAt proposals :=
    blocks1.append (Run.BlocksAt.append (blocksQ1.snoc (step := .slot ok1) trivial) blocksQ2)
  have conditions2 := continuation z2 (r1.append tail) honest3 blocks3 (by omega)
  obtain ⟨y, ok2⟩ := conditions2.slot
  -- The tests at the ends of the two epochs count the honest validators outside the last slots.
  have altairZ1 : .altair ≤ z1.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps (r1.append q1).chainSteps)
  have altairZ2 : .altair ≤ z2.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps (r1.append tail).chainSteps)
  -- The quorum step keeps their stake at two thirds of the active stake at both ends.
  obtain ⟨counted1, counted1Ok, quorum1⟩ :=
    exists_counted_quorumPq valid (r1.append q1) pq lookahead (honest1.append honestQ1) active
      unslashed (quorum z1 (r1.append q1) (honest1.append honestQ1) (blocks1.append blocksQ1)
        (by omega) lastZ1) margin (by omega) (by omega) lastZ1 conditions1.shuffleRoom
      conditions1.committees gatheredZ1
  obtain ⟨counted2, counted2Ok, quorum2⟩ :=
    exists_counted_quorumPq valid (r1.append tail) pq lookahead honest3 active unslashed
      (quorum z2 (r1.append tail) honest3 blocks3 (by omega) lastZ2) margin (by omega)
      (by omega) lastZ2 conditions2.shuffleRoom conditions2.committees gatheredZ2
  have lateZ1 : GENESIS_EPOCH + 1 < getCurrentEpoch z1.state := by
    rw [UInt64.lt_iff_toNat_lt, epochZ1Nat]
    have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
    omega
  -- So the two epochs are justified, and the first is finalized.
  obtain ⟨-, finalizedEpoch, -⟩ := advanceSlotAcross_finalizesTwoEpochs altairZ1 altairZ2 ok1
    lastZ1 lateZ1 counted1Ok quorum1
    justifiedZ2 bitsZ2 (by omega) ok2 lastZ2 counted2Ok quorum2
  -- The votes of the run are those of its honest blocks, all after the empty slots.
  have votesOf : ∀ {vote}, vote ∈ ((r1.append tail).snoc (.slot ok2)).votes →
      vote ∈ (r1.append tail).votes ∧ vote ∈ tail.votes := fun member =>
    ⟨Run.mem_votes_of_snocSlot member,
      Run.mem_votes_of_append none1 (Run.mem_votes_of_snocSlot member)⟩
  have invariant1 := Run.invariant invariantX r1
  -- Before each step of the run the active validators times the committees fit in 64 bits.
  have room : ∀ (before after : ForkedBeaconState preset)
      (step : Step config checks before after), (r1.append tail).Contains step →
      (getActiveValidatorIndices before.state (getCurrentEpoch before.state)).length *
        ((getCommitteeCountPerSlot config before.state (getCurrentEpoch before.state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    intro before after step member
    obtain ⟨pre, post, split⟩ := (r1.append tail).contains_split step member
    have inside : ∀ {u v : ForkedBeaconState preset} {other : Step config checks u v},
        pre.Contains other → (r1.append tail).Contains other := by
      intro _ _ other contained
      rw [split]
      exact (Run.contains_append _ post other).mpr (.inl (.earlier contained step))
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
    exact (continuation before pre (fun other contained => honest3 other (inside contained))
      (fun other contained => blocks3 other (inside contained)) (by omega)).shuffleRoom
  refine ⟨y, (r1.append tail).snoc (.slot ok2), honest3.snoc (step := .slot ok2) trivial,
    fun vote member => (honest3.vote_fresh invariantX (votesOf member).1).1, ?_, ?_, ?_⟩
  · -- The finalized epoch is the first epoch of the continuation.
    rw [finalizedEpoch, epochZ1Nat]
  · -- The finalized epoch is the first epoch of the continuation, past the justified one at `x`.
    have settled := invariantX.settled
    unfold JustifiedSettled at settled
    have previous := getPreviousEpoch_le x.state
    rw [finalizedEpoch, UInt64.lt_iff_toNat_lt, epochZ1Nat]
    have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans settled previous)
    omega
  · -- The honest validators vote once in each epoch, from the justified source of that epoch.
    --
    -- New votes have a fresh source and a target from the first epoch of the continuation on.
    --
    -- So none of them becomes slashable.
    intro i member
    refine not_slashableIn_union_of_fresh (source := x.state.currentJustifiedCheckpoint.epoch)
      (target := getCurrentEpoch s1.state) (safe i member) (fun data old => ?_)
      (fun data new => ?_) (fun data1 data2 one two same => ?_)
      (fun data1 data2 one two before => ?_)
    · obtain ⟨source, target⟩ := fresh i member data old
      refine ⟨source, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, epoch1]
      have := UInt64.le_iff_toNat_le.mp target
      omega
    · exact ⟨(honest3.vote_fresh invariantX (votesOf new).1).2.1,
        (honestTail.vote_fresh invariant1 (votesOf new).2).2.2⟩
    · exact honest3.vote_eq apart room (votesOf one).1 (votesOf two).1 same
    · exact honest3.source_le invariantX (votesOf one).1 (votesOf two).1 before

/-! ## Plausible liveness from PQ -/

/-- Plausible liveness of the beacon chain from PQ, with the votes of the current epoch.

The blocks carry votes of the current epoch only, so each epoch misses its last slots.

Those are the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots.

The honest stake without any small set must cover two thirds and the margin.

The set holds at most the missed slots' share of the active validators, plus one each.

The a priori drift bounds each branch of the continuation, under its assumptions at PQ.

No two keys of the run may derive one legacy key at the upgrade to PQ.

The withdrawal delays are ordered.

Before PQ each consolidation backlog of the run to `x` fits the delay for unregistered validators.

The committee counts of the configuration must be valid. -/
theorem plausible_liveness_beacon_pq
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
    -- A seed lookahead of two epochs fixes the activity of `e + 1` and `e + 2` at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`, at PQ, in an epoch `e` past the first.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (pq : .pq ≤ x.fork) (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- Assume that no two keys of the run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of Keccak-256.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that before PQ each consolidation backlog of the run to `x` fits that delay.
    --
    -- The states of the run from PQ on meet it vacuously.
    (backlog : shared.ConsolidationBacklogsBounded)
    -- The guard of the a priori drift, with the churns of Gloas, holds at `x` through `e + 2`.
    (guard : aprioriGuardAtWith config true x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`, and not slashed.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` and `e + 2`, take any small set of active validators.
    --
    -- It holds at most the missed slots' share of them, plus one each.
    --
    -- Without it, three times the honest stake at `x` covers twice the active stake and the margin.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat *
          ((getActiveValidatorIndices x.state epoch).length / preset.SLOTS_PER_EPOCH.toNat + 1) →
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMarginWith config true x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    --
    -- Each old vote has a source at most the justified epoch at `x`, a target at most `e`.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x.state)
    {counter : ValidatorIndex → Cryptography.Xmss.XMSSLeafCounter}
    {duties : ValidatorIndex → List XmssDuty} {proposals : Set Slot} {gap : Nat}
    -- Take a slot of `e + 1` or `e + 2`, but not one of its last few.
    --
    -- It has a proposal at least the delay after it, in its epoch and within the gap.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the PQ conditions.
    --
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        PqContinuationConditions config checks honest payloadVote key vrfSeed counter
          duties proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : XmssSignersRoom honest counter duties) :
    -- Then a run from `x` by honest steps finalizes `e + 1`, above the justified epoch at `x`.
    --
    -- Its votes are votes of honest validators, and no honest validator becomes slashable.
    ∃ (y : ForkedBeaconState preset) (run : Run config checks x y),
      run.Honest config honest payloadVote key vrfSeed ∧ (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i := by
  have twoSlots := roots.twoSlots
  have fourRoots := parameters.roots
  refine plausible_liveness_beacon_pq_of_quorum valid parameters.lookahead periodFits roots
    (by omega) increment scaled incrementLe committeesPositive lookahead shared genesis pq late
    active unslashed margin safe fresh covered continuation signersRoom ?_
  -- The a priori drift of the run carries two thirds from `x` to each state of the continuation.
  intro w run honestRun blocksRun within _ part inside enough
  obtain ⟨-, activeW⟩ := active_of_run lookahead run (.inr pq) within active
  exact quorum_of_stakeMarginWith shared run genesis parameters caps aligned twoSlots true
    (fun flag => absurd flag Bool.noConfusion) (.of_pq_le pq) keys (fun _ => delays)
    (fun _ => backlog) (fun _ => (continuation w run honestRun blocksRun within).room) (by omega)
    guard (fun i member => activeW i (inside member))
    (fun i member => unslashed_of_honestRun honestRun (activeW i (inside member))
      (unslashed i (inside member)))
    (fun i member => active i (inside member) _ (by omega) (Nat.le_refl _))
    (fun i _ slashed => honestRun.slashed_of_slashed i.toNat slashed) enough

/-- Plausible liveness of the beacon chain from PQ, from the honest share.

It is `plausible_liveness_beacon_pq` with the margin given by room in the honest stake.

The active validators of `e + 1` and `e + 2` at `x` have balances at most a cap.

The honest stake covers two thirds, the margin, and the committees of the missed slots at the cap.

Take equal balances at the cap, the same active set over the window, and the margin set aside.

Then that room is the honest share threshold, plus two validators for the rounding.

It is `35 / 48` on mainnet and `11 / 12` on minimal (`enough_of_honestShare`). -/
theorem plausible_liveness_beacon_pq_of_share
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
    -- A seed lookahead of two epochs fixes the activity of `e + 1` and `e + 2` at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`, at PQ, in an epoch `e` past the first.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (pq : .pq ≤ x.fork) (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- Assume that no two keys of the run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of Keccak-256.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that before PQ each consolidation backlog of the run to `x` fits that delay.
    --
    -- The states of the run from PQ on meet it vacuously.
    (backlog : shared.ConsolidationBacklogsBounded)
    -- The guard of the a priori drift, with the churns of Gloas, holds at `x` through `e + 2`.
    (guard : aprioriGuardAtWith config true x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`, and not slashed.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    {cap : Nat}
    -- The active validators of `e + 1` and `e + 2` have stakes at most the cap at `x`.
    (capped : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ i ∈ (getActiveValidatorIndices x.state epoch).toFinset, balanceAt x.state i.toNat ≤ cap)
    -- The honest share holds for `e + 1` and `e + 2`.
    --
    -- Three times the honest stake at `x` covers twice the active stake and the margin.
    --
    -- It also covers the missed slots' share of the active validators, plus one each, at the cap.
    (share : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config true x ((getCurrentEpoch x.state).toNat + 1) +
        3 * (preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat *
          ((getActiveValidatorIndices x.state epoch).length / preset.SLOTS_PER_EPOCH.toNat + 1) *
            cap) ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest)
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    --
    -- Each old vote has a source at most the justified epoch at `x`, a target at most `e`.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x.state)
    {counter : ValidatorIndex → Cryptography.Xmss.XMSSLeafCounter}
    {duties : ValidatorIndex → List XmssDuty} {proposals : Set Slot} {gap : Nat}
    -- Take a slot of `e + 1` or `e + 2`, but not one of its last few.
    --
    -- It has a proposal at least the delay after it, in its epoch and within the gap.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the PQ conditions.
    --
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        PqContinuationConditions config checks honest payloadVote key vrfSeed counter
          duties proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : XmssSignersRoom honest counter duties) :
    -- Then a run from `x` by honest steps finalizes `e + 1`, above the justified epoch at `x`.
    --
    -- Its votes are votes of honest validators, and no honest validator becomes slashable.
    ∃ (y : ForkedBeaconState preset) (run : Run config checks x y),
      run.Honest config honest payloadVote key vrfSeed ∧ (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beacon_pq valid parameters caps aligned roots periodFits increment scaled
    incrementLe committeesPositive lookahead shared genesis pq late keys delays backlog guard active
    unslashed (fun epoch low high => margin_without_of_honestStake (capped epoch low high)
      (share epoch low high))
    safe fresh covered continuation signersRoom

end EthLib.Consensus
