module

public import EthLib.Consensus.Proposers
public import EthLib.Consensus.HonestProposer
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the proposers of the slots of an epoch, and the Eth1 voting period

Each slot of an epoch draws its proposer with a seed of its own.

That seed hashes the seed of the epoch with the slot.

Before Heze a proposer votes for Eth1 data from the start of the voting period of its slot.

An Eth1 block is a candidate when it is between one and two follow distances old at that start.

[EIP-7917][eip-7917] specifies the seeds of the slots.

[eip-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The proposers of an epoch are computed exactly when each slot of the epoch draws its own. -/
theorem computeProposerIndices_eq_ok_iff {state : BeaconState preset fork} {epoch : Epoch}
    {seed : Bytes32} {indices : Array ValidatorIndex}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat} :
    -- The proposers of the epoch are `proposers`.
    computeProposerIndices state epoch seed indices = .ok proposers ↔
      -- The first slot `start` of the epoch is computed.
      ∃ start, computeStartSlotAtEpoch preset epoch = .ok start ∧
        -- For each `j` below the slots of an epoch, slot `start + j` fits in 64 bits.
        ∀ j (inside : j < preset.SLOTS_PER_EPOCH.toNat), start.toNat + j < 2 ^ 64 ∧
          -- Proposer `j` is drawn from the candidates with the seed of slot `start + j`.
          computeSlotProposer state indices (proposerSlotSeed seed (start + j.toUInt64)) =
            .ok proposers[j] := by
  unfold computeProposerIndices
  simp only [liftArith, bind_ok_iff, mapError_ok_iff, vector_mapM_eq_ok_iff,
    Vector.getElem_range]
  refine exists_congr fun start => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun inside => ?_
  have small : j < 2 ^ 64 := Nat.lt_trans inside preset.SLOTS_PER_EPOCH.toNat_lt
  by_cases room : start.toNat + j < 2 ^ 64 <;>
    simp [Uint64.addChecked, Uint64.toNat_toUInt64 small, room]

/-- The start of the Eth1 voting period of the slot `s` of a state.

A period lasts `P = EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH` slots.

`P` must fit in 64 bits and be positive.

The start is then the time of slot `s - (s mod P)`. -/
theorem votingPeriodStartTime_eq_ok_iff {config : Config} {state : BeaconState preset fork}
    {start : UInt64} :
    votingPeriodStartTime config state = .ok start ↔
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        computeTimeAtSlot config state.genesisTime (state.slot - state.slot %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH)) = .ok start := by
  unfold votingPeriodStartTime
  by_cases fits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  · have product : (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH).toNat =
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt fits
    by_cases zero : preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH = 0
    · have : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat = 0 := by
        rw [← product, zero]
        rfl
      simp [Uint64.mulChecked, zero, this, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, Except.mapError]
    · have : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ≠ 0 := by
        rw [← product]
        exact fun h => zero (UInt64.toNat_inj.mp (by simpa using h))
      rw [Uint64.mulChecked_of_lt fits]
      cases time : computeTimeAtSlot config state.genesisTime (state.slot - state.slot %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH)) <;>
        simp [time, fits, zero, Nat.pos_of_ne_zero this, bind, Except.bind, Except.mapError]
  · simp [Uint64.mulChecked, fits, bind, Except.bind, Except.mapError]

/-- The test of an Eth1 block with a timestamp `t`, for a period that starts at `p`. -/
theorem isCandidateBlock_eq_ok_iff {config : Config} {timestamp periodStart : UInt64}
    {candidate : Bool} :
    -- The test gives `candidate`.
    isCandidateBlock config timestamp periodStart = .ok candidate ↔
      -- The follow distance `d = SECONDS_PER_ETH1_BLOCK * ETH1_FOLLOW_DISTANCE` fits in 64 bits.
      config.SECONDS_PER_ETH1_BLOCK.toNat * config.ETH1_FOLLOW_DISTANCE.toNat < 2 ^ 64 ∧
        -- The sum `t + d` fits in 64 bits.
        timestamp.toNat + config.SECONDS_PER_ETH1_BLOCK.toNat * config.ETH1_FOLLOW_DISTANCE.toNat <
          2 ^ 64 ∧
        -- The rest asks whether `t + d ≤ p`.
        if timestamp.toNat + config.SECONDS_PER_ETH1_BLOCK.toNat *
            config.ETH1_FOLLOW_DISTANCE.toNat ≤ periodStart.toNat then
          -- If so, the sum `t + 2 * d` fits in 64 bits.
          timestamp.toNat + 2 * (config.SECONDS_PER_ETH1_BLOCK.toNat *
            config.ETH1_FOLLOW_DISTANCE.toNat) < 2 ^ 64 ∧
          -- The block is then a candidate exactly when `p ≤ t + 2 * d`.
          candidate = decide (periodStart.toNat ≤ timestamp.toNat +
            2 * (config.SECONDS_PER_ETH1_BLOCK.toNat * config.ETH1_FOLLOW_DISTANCE.toNat))
        -- Otherwise the block is not a candidate.
        else candidate = false := by
  unfold isCandidateBlock
  by_cases fits :
      config.SECONDS_PER_ETH1_BLOCK.toNat * config.ETH1_FOLLOW_DISTANCE.toNat < 2 ^ 64
  rotate_left
  · simp [Uint64.mulChecked, fits, bind, Except.bind, Except.mapError]
  have distance : (config.SECONDS_PER_ETH1_BLOCK * config.ETH1_FOLLOW_DISTANCE).toNat =
      config.SECONDS_PER_ETH1_BLOCK.toNat * config.ETH1_FOLLOW_DISTANCE.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt fits
  rw [Uint64.mulChecked_of_lt fits, ← distance]
  generalize config.SECONDS_PER_ETH1_BLOCK * config.ETH1_FOLLOW_DISTANCE = d
  simp only [Except.mapError, bind, Except.bind]
  by_cases sum : timestamp.toNat + d.toNat < 2 ^ 64
  rotate_left
  · simp [Uint64.addChecked, sum]
  rw [Uint64.addChecked_of_lt sum]
  simp only [UInt64.le_iff_toNat_le, Uint64.toNat_add_of_lt sum, sum, true_and]
  by_cases early : timestamp.toNat + d.toNat ≤ periodStart.toNat
  rotate_left
  · simp [early, pure, Except.pure, d.toNat_lt]
  simp only [early, ite_true, d.toNat_lt, true_and]
  by_cases fitsTwice : d.toNat * 2 < 2 ^ 64
  rotate_left
  · simp [Uint64.mulChecked, fitsTwice]
    omega
  have two : d.toNat * (2 : UInt64).toNat < 2 ^ 64 := fitsTwice
  have double : (d * 2).toNat = 2 * d.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt two]
    exact Nat.mul_comm _ _
  rw [Uint64.mulChecked_of_lt two]
  by_cases room : timestamp.toNat + (d * 2).toNat < 2 ^ 64
  rotate_left
  · rw [double] at room
    simp [Uint64.addChecked, double, room]
  simp [Uint64.addChecked_of_lt room, pure, Except.pure,
    Uint64.toNat_add_of_lt room, double, eq_comm]
  omega

end EthLib.Consensus
