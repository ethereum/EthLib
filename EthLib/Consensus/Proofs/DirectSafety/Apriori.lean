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
      -- Under the guard at `x`, the guarded form counts keys of `x` exiting before both calls.
      AccountableWindowBound (preset := preset) (config := config) (checks := checks) :=
  -- When the guard fails at `x`, the drift is the unslashed stake at `x`, so the bound is trivial.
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
  -- The drift charges twice the stake lost, the stake gained, and twice the stake that left.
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
  -- With the guard, the drift bounds that of each tail; without it, the bound is trivial.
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
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- The left run does not cross into PQ, whose upgrade rewrites the key of every validator.
    (withinA : PqUncrossed x.fork a.fork)
    -- The right run does not cross into PQ either.
    (withinB : PqUncrossed x.fork b.fork)
    -- Assume that no two keys of the shared run derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the shared run fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) :
    -- The unslashed stake at `x` is at most three times the accountable stake, plus the term below.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The bound adds twice the a priori drift with the flag, read at the later epoch.
          2 * driftWith (config := config) gloas x
            -- The later epoch is the later of `high` and the epoch before that of `x`.
            (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      -- Otherwise the runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  -- With the epoch of `x` at most `high + 1`, the later epoch is `high` itself.
  (evidence.mono (le_max_left _ _)).aprioriWith genesis parameters caps aligned twoSlots gloas
    flagA flagB roomA roomB withinA withinB keys delays backlog (by omega)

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
          -- The bound adds twice the a priori drift, read at the later epoch.
          2 * drift (config := config) x
            -- It is the later of `high` and the epoch before that of `x`, zero at epoch zero.
            (max high ((getCurrentEpoch x.state).toNat - 1)) ∨
      -- Otherwise the runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  -- Without the flag the drift is the drift before Gloas, and the room says nothing.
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
