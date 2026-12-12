module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork

import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold

/-!
# Accountable safety with an a priori drift bound

Two runs extend a common run from genesis to a shared state and finalize conflicting checkpoints.

Then the unslashed active effective stake at the shared state is bounded by the accountable stake.

The bound is three times the accountable stake plus twice a drift.

Otherwise the runs contain hash evidence.

The definitions are in the bound module, and the proof in the modules beside it.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Accountable safety with an a priori drift bound, before Glamsterdam.

Two runs extend a common run from genesis to `x` and finalize conflicting checkpoints.

Assume the preset's parameters, genesis, enough stake and the other hypotheses of the bound.

Then the unslashed stake at `x` is at most three times the accountable stake plus twice the drift.

Or the runs contain hash evidence.

A guarded form also counts the keys that exit before two calls. -/
theorem accountable_safety_apriori :
    -- The drift depends only on observables at `x` and on the later finalized epoch.
    --
    -- The drift reads only the shared state and that epoch, with no replay of the runs.
    --
    -- When the guard fails at `x`, the drift is the unslashed stake at `x`.
    --
    -- The bound is then trivial.
    AccountableDriftBound (preset := preset) (config := config) (checks := checks) ∧
      -- The guarded form takes the guard at `x` and two calls drawn from the runs.
      --
      -- It adds three times the stake of a set of keys.
      --
      -- That set holds the keys active at `x` that exit before the earlier target epoch.
      --
      -- Those keys are absent from both calls.
      AccountableWindowBound (preset := preset) (config := config) (checks := checks) :=
  headline_of_block_deposits blockReplay_proved

/-- The drift of one branch is at most the a priori drift of its window, before Gloas.

The drift from `x` to `y` is at most the a priori drift, read at `x` with `high`. -/
theorem stateDrift_le_drift {g x y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- It has at least two slots per epoch.
    --
    -- Its largest effective balances are whole numbers of increments.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (early : y.fork < .glamsterdam) {high : Nat}
    -- The epoch of `y` is at most `high + 1`, and the guard of the bound holds at `x` and `high`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (guard : aprioriGuardAt config x high) :
    -- The drift of the branch charges twice the stake lost by the keys active and unslashed at `x`.
    --
    -- It charges the stake gained by the keys unslashed at `y`, active in its epoch or the last.
    --
    -- It charges twice the unslashed stake active at `y` in the last epoch but not in its own.
    stateDrift x y ≤ drift (config := config) x high :=
  stateProducer_proved g x y shared tail high
    ⟨genesis, parameters, caps, aligned, early, window, guard⟩ twoSlots

/-- The observed drift of a branch is at most the a priori drift of its window, before Gloas.

It bounds the drift at every state of the branch through epoch `high + 1`.

The a priori drift is read at `x` with `high`. -/
theorem derivedDrift_le_drift {g x y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (early : y.fork < .glamsterdam) {high : Nat}
    -- The epoch of `x` is at most `high + 1`, and the guard of the bound holds at `x` and `high`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (guard : aprioriGuardAt config x high) :
    derivedDrift high tail ≤ drift (config := config) x high :=
  derivedProducer_of_state (fun {u} => stateProducer_proved g x u) shared tail genesis parameters
    caps aligned twoSlots early high startEpoch guard

open Classical in
/-- Direct-safety evidence from `x` gives the bound with the a priori drift, before Gloas.

The drift is read at `x` with `high`, and bounds the drift of each tail through epoch `high + 1`.

When the guard fails, the drift is the unslashed stake at `x`, and the bound is trivial.

Otherwise the runs contain hash evidence. -/
theorem AccountableOrHashEvidence.apriori {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Both runs end before Gloas, and the epoch of `x` is at most `high + 1`.
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake.
    --
    -- The bound adds twice the a priori drift.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * drift (config := config) x high ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  by_cases guard : aprioriGuardAt config x high
  · rcases evidence with bound | hashes
    · -- Each observed drift is at most the a priori drift of the window.
      have driftA := derivedDrift_le_drift shared left genesis parameters caps aligned twoSlots
        earlyA startEpoch guard
      have driftB := derivedDrift_le_drift shared right genesis parameters caps aligned twoSlots
        earlyB startEpoch guard
      exact .inl (bound.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (max_le driftA driftB)) _))
    · exact .inr hashes
  · -- The drift is then the unslashed stake itself.
    have small := stake_eq_drift_of_not_guard x high guard
    exact .inl (by omega)

open Classical in
/-- Direct-safety evidence from `x` gives the bound for any epoch of `x`, with the Gloas flag.

The drift is read at the later of `high` and the epoch before that of `x`, zero at epoch zero.

That is `high` itself when the epoch of `x` is at most `high + 1`.

With the flag off both runs must end before Gloas.

Neither run crosses into PQ.

It assumes no collision of legacy keys and, from PQ, the delays and backlogs of the upgrade.

Either way, the bound holds or the runs contain hash evidence. -/
theorem AccountableOrHashEvidence.aprioriWith_of_any {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- With the Gloas flag off, both runs end before Gloas.
    (gloas : Bool) (flagA : gloas = false → a.fork < .glamsterdam)
    (flagB : gloas = false → b.fork < .glamsterdam)
    -- Assume that from Gloas the registry at the end of each run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Neither run crosses into PQ, whose upgrade rewrites the key of every validator.
    (withinA : PqUncrossed x.fork a.fork) (withinB : PqUncrossed x.fork b.fork)
    -- Assume that no two keys of the shared run derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the shared run fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) :
    -- The unslashed stake at `x` is at most three times the accountable stake.
    --
    -- The bound adds twice the a priori drift with the flag, read at the later epoch.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * driftWith (config := config) gloas x
            (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  (evidence.mono (le_max_left _ _)).aprioriWith genesis parameters caps aligned twoSlots gloas
    flagA flagB roomA roomB withinA withinB keys delays backlog (by omega)

/-- Direct-safety evidence from `x` gives the bound for any epoch of `x`, before Gloas.

The drift is read at the later of `high` and the epoch before that of `x`, zero at epoch zero.

That is `high` itself when the epoch of `x` is at most `high + 1`.

Either way, the bound holds or the runs contain hash evidence. -/
theorem AccountableOrHashEvidence.apriori_of_any {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Both runs end before Gloas.
    (earlyA : a.fork < .glamsterdam) (earlyB : b.fork < .glamsterdam) :
    -- The unslashed stake at `x` is at most three times the accountable stake.
    --
    -- The bound adds twice the a priori drift, read at the later epoch.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * drift (config := config) x (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  -- Without the flag the drift is the drift before Gloas, and the room says nothing.
  --
  -- The runs stay before PQ, so the premises of the upgrade to PQ hold or say nothing.
  have early : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps)
      (Nat.lt_trans earlyA (by decide))
  evidence.aprioriWith_of_any genesis parameters caps aligned twoSlots false (fun _ => earlyA)
    (fun _ => earlyB) (fun gloas => absurd earlyA (Nat.not_lt_of_le gloas))
    (fun gloas => absurd earlyB (Nat.not_lt_of_le gloas))
    (.inl (Nat.lt_trans earlyA (by decide))) (.inl (Nat.lt_trans earlyB (by decide)))
    (shared.not_legacyKeyCollision_of_lt_pq early)
    (fun late => absurd early (Nat.not_lt_of_le late))
    (fun late => absurd early (Nat.not_lt_of_le late))

end EthLib.Consensus.DirectSafety
