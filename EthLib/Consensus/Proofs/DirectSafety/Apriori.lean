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
    -- The drift reads only observables at `x` and the later finalized epoch, with no replay.
    AccountableDriftBound (preset := preset) (config := config) (checks := checks) ∧
      -- The guarded form takes the guard at `x` and two calls drawn from the runs.
      AccountableWindowBound (preset := preset) (config := config) (checks := checks) :=
  -- When the guard fails at `x`, the drift is the unslashed stake at `x`, so the bound is trivial.
  --
  -- The guarded form adds three times the stake of a set of keys.
  --
  -- That set holds the keys active at `x` that exit before the earlier target epoch.
  --
  -- Those keys are absent from both calls.
  headline_of_block_deposits blockReplay_proved

/-- The drift of one branch is at most the a priori drift of its window, before Gloas. -/
theorem stateDrift_le_drift {g x y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Its largest effective balances are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam) {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the bound holds at `x` and `high`.
    (guard : aprioriGuardAt config x high) :
    -- The drift from `x` to `y` is at most the a priori drift, read at `x` with `high`.
    stateDrift x y ≤ drift (config := config) x high :=
  -- The drift charges twice the stake lost by the keys active and unslashed at `x`.
  --
  -- It charges the stake gained by the keys unslashed at `y`, active in its epoch or the last.
  --
  -- It charges twice the unslashed stake active at `y` in the last epoch but not in its own.
  stateProducer_proved g x y shared tail high
    ⟨genesis, parameters, caps, aligned, early, window, guard⟩ twoSlots

/-- The observed drift of a branch is at most the a priori drift of its window, before Gloas. -/
theorem derivedDrift_le_drift {g x y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Its largest effective balances are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam) {high : Nat}
    -- The epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the bound holds at `x` and `high`.
    (guard : aprioriGuardAt config x high) :
    -- The drift at every state of the branch through epoch `high + 1` is at most the a priori one.
    derivedDrift high tail ≤ drift (config := config) x high :=
  -- The a priori drift is read at `x` with `high`.
  derivedProducer_of_state (fun {u} => stateProducer_proved g x u) shared tail genesis parameters
    caps aligned twoSlots early high startEpoch guard

open Classical in
/-- Direct-safety evidence from `x` gives the bound with the a priori drift, before Gloas. -/
theorem AccountableOrHashEvidence.apriori {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Its largest effective balances are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam)
    -- The epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake, plus the term below.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The bound adds twice the a priori drift, read at `x` with `high`.
          2 * drift (config := config) x high ∨
      -- Otherwise the runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  -- The drift bounds the drift of each tail through epoch `high + 1`.
  --
  -- When the guard fails, the drift is the unslashed stake at `x`, and the bound is trivial.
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
/-- Direct-safety evidence from `x` gives the bound for any epoch of `x`, with the Gloas flag. -/
theorem AccountableOrHashEvidence.aprioriWith_of_any {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Its largest effective balances are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The flag `gloas` says whether the churns of Gloas apply to the drift.
    (gloas : Bool)
    -- With the Gloas flag off, the left run ends before Gloas.
    (flagA : gloas = false → a.fork < .glamsterdam)
    -- With the Gloas flag off, the right run ends before Gloas.
    (flagB : gloas = false → b.fork < .glamsterdam)
    -- Assume that from Gloas the registry at the end of the left run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    -- Assume that from Gloas the registry at the end of the right run has at most `2^40` keys.
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40) :
    -- The unslashed stake at `x` is at most three times the accountable stake, plus the term below.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The bound adds twice the a priori drift with the flag, read at the later epoch.
          2 * driftWith (config := config) gloas x
            -- The later epoch is the later of `high` and the epoch before that of `x`.
            (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      -- Otherwise the runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  -- The epoch before that of `x` is zero at epoch zero.
  --
  -- The later epoch is `high` itself when the epoch of `x` is at most `high + 1`.
  (evidence.mono (le_max_left _ _)).aprioriWith genesis parameters caps aligned twoSlots gloas
    flagA flagB roomA roomB (by omega)

/-- Direct-safety evidence from `x` gives the bound for any epoch of `x`, before Gloas. -/
theorem AccountableOrHashEvidence.apriori_of_any {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {high : Nat}
    -- Two runs from `x` give the direct-safety bound up to `high`, or hash evidence.
    (evidence : AccountableOrHashEvidence shared left right high)
    -- The shared run starts at a genesis state `g`.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- Its largest effective balances are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The left run ends before Gloas.
    (earlyA : a.fork < .glamsterdam)
    -- The right run ends before Gloas.
    (earlyB : b.fork < .glamsterdam) :
    -- The unslashed stake at `x` is at most three times the accountable stake, plus the term below.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- It adds twice the a priori drift, read at the later of `high` and the last epoch.
          2 * drift (config := config) x (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      -- Otherwise the runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  -- The last epoch is the one before that of `x`, zero at epoch zero.
  --
  -- It gives `high` itself when the epoch of `x` is at most `high + 1`.
  --
  -- Without the flag the drift is the drift before Gloas, and the room says nothing.
  evidence.aprioriWith_of_any genesis parameters caps aligned twoSlots false (fun _ => earlyA)
    (fun _ => earlyB) (fun gloas => absurd earlyA (Nat.not_lt_of_le gloas))
    (fun gloas => absurd earlyB (Nat.not_lt_of_le gloas))

end EthLib.Consensus.DirectSafety
