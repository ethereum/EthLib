module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalBounds
public import EthLib.Consensus.Proofs.DirectSafety.Safety

/-!
# Accountable safety with the drift bounded by its sources

Direct accountable safety holds with the larger source envelope of the two runs as its drift.

Twice the envelope over three weighs exits at four thirds and activations at two thirds.

Those are the weights of [EIP-8061].

[EIP-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#weak-subjectivity-period
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Accountable safety with the drift of each run bounded by its flagged source envelope. -/
theorem source_safetyWith {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The flag selects whether the envelopes use the churns of Gloas.
    (gloas : Bool)
    -- Without the flag, the left run ends before Gloas.
    (flagA : gloas = false → a.fork < .glamsterdam)
    -- Without the flag, the right run ends before Gloas.
    (flagB : gloas = false → b.fork < .glamsterdam)
    -- Each run ends before PQ.
    (beforePqA : a.fork < .pq) (beforePqB : b.fork < .pq)
    -- If a run crosses from before Electra into Gloas, the churn constants are assumed ordered.
    (order : x.fork < .pectra → .glamsterdam ≤ a.fork ∨ .glamsterdam ≤ b.fork →
      GloasChurnOrder config)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the right run's finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past its finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    -- The theorem returns the balance replays that the envelopes read.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the right finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past its finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- The unslashed active stake at `x` is at most three times the accountable stake, plus drift.
      ((Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The drift is twice the larger envelope, read from `x`, a replay and an exit cohort.
          2 * max
            (sourceDriftWith (config := config) gloas x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
            (sourceDriftWith (config := config) gloas x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) := by
  obtain ⟨eventsA, replayedA, driftA⟩ := derivedDrift_le_sourcesWith shared left genesis delay
    parameters twoSlots caps aligned gloas flagA beforePqA
    (fun before late => order before (.inl late)) _ startEpoch
  obtain ⟨eventsB, replayedB, driftB⟩ := derivedDrift_le_sourcesWith shared right genesis delay
    parameters twoSlots caps aligned gloas flagB beforePqB
    (fun before late => order before (.inr late)) _ startEpoch
  refine ⟨eventsA, eventsB, replayedA, replayedB, ?_⟩
  rcases accountable_safety_of_lt_pq shared left right parameters genesis beforePqA beforePqB
    enoughA enoughB ordered conflict with bound | hashes
  · exact .inl (bound.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (max_le_max driftA driftB)) _))
  · exact .inr hashes

/-- Accountable safety with the drift of each run bounded by its source envelope. -/
theorem source_safety {g x a b : ForkedBeaconState preset}
    -- A shared run reaches the reference state `x`, and two runs leave it.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The reference state is at most one epoch past the finalized epoch of the right run.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left run has enough active stake through one epoch past the right run's finalized epoch.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has enough active stake through one epoch past its finalized epoch.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized epoch of the left run is at most that of the right run.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The runs finalize conflicting checkpoints.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    -- The theorem returns the balance replays that the envelopes read.
    ∃ eventsA eventsB,
      -- The left run's steps that start by one past the right finalized epoch give `eventsA`.
      left.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsA ∧
      -- The right run's steps that start by one past its finalized epoch give `eventsB`.
      right.balanceEvents b.state.finalizedCheckpoint.epoch.toNat = .ok eventsB ∧
      -- The unslashed active stake at `x` is at most three times the accountable stake, plus drift.
      ((Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The drift is twice the larger envelope, read from `x`, a replay and an exit cohort.
          2 * max
            (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat left) eventsA)
            (sourceDrift (config := config) x b.state.finalizedCheckpoint.epoch.toNat
              (boundaryWindow b.state.finalizedCheckpoint.epoch.toNat right) eventsB)) ∨
        -- Otherwise the hashes of the runs show evidence.
        HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) :=
  source_safetyWith shared left right parameters genesis delay twoSlots caps aligned false
    (fun _ => earlyA) (fun _ => earlyB) (Nat.lt_trans earlyA (by decide))
    (Nat.lt_trans earlyB (by decide))
    (fun _ late => late.elim (fun late => absurd late (Nat.not_le_of_lt earlyA))
      (fun late => absurd late (Nat.not_le_of_lt earlyB)))
    startEpoch enoughA enoughB ordered conflict

end EthLib.Consensus.DirectSafety
