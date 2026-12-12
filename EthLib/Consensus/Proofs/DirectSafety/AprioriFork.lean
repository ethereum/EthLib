module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound

import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold

/-!
# The a priori drift bound at every fork, without crossing into PQ

The drift of a branch is at most the a priori drift with the Gloas flag, also past Gloas and at PQ.

With the window's own flag, the fork premises are the registry room and the guard of PQ.

The PQ guard asks that the branch not cross into PQ, with no collision of legacy keys.

From PQ it also asks for ordered withdrawal delays and consolidation backlogs that fit.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The drift of one branch is at most the a priori drift of its window with the Gloas flag.

With the flag off the branch must end before Gloas. -/
theorem stateDrift_le_driftWith {g x y : ForkedBeaconState preset}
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
    -- With the Gloas flag off, the branch ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- Assume that from Gloas the registry at `y` has at most `2^40` keys.
    --
    -- Then no index carries the flag of a builder index.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The epoch of `y` is at most `high + 1`, and the guard with the flag holds at `x` and `high`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (guard : aprioriGuardAtWith config gloas x high) :
    stateDrift x y ≤ driftWith (config := config) gloas x high :=
  stateProducer_provedWith gloas g x y shared tail high
    ⟨genesis, parameters, caps, aligned, flag, window, guard, room,
      .of_start within keys delays backlog⟩ twoSlots

/-- The drift of one branch is at most the a priori drift of its window, at every fork.

The branch does not cross into PQ.

The window sets the Gloas flag itself. -/
theorem stateDrift_le_forkDrift {g x y : ForkedBeaconState preset}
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
    -- Assume that from Gloas the registry at `y` has at most `2^40` keys.
    --
    -- Then no index carries the flag of a builder index.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The epoch of `y` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    stateDrift x y ≤ forkDrift (config := config) x high :=
  stateDrift_le_driftWith shared tail genesis parameters caps aligned twoSlots _
    (fork_lt_glamsterdam_of_not_reachesGloas tail window) room within keys delays backlog window
    guard

/-- The observed drift of a branch is at most the a priori drift of its window with the flag.

With the flag off the branch must end before Gloas. -/
theorem derivedDrift_le_driftWith {g x y : ForkedBeaconState preset}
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
    -- With the Gloas flag off, the branch ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- Assume that from Gloas the registry at `y` has at most `2^40` keys.
    --
    -- Then no index carries the flag of a builder index.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The epoch of `x` is at most `high + 1`, and the guard with the flag holds at `x` and `high`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (guard : aprioriGuardAtWith config gloas x high) :
    derivedDrift high tail ≤ driftWith (config := config) gloas x high :=
  derivedProducer_of_stateWith (fun {u} => stateProducer_provedWith gloas g x u) shared tail
    genesis parameters caps aligned twoSlots flag room (.of_start within keys delays backlog) high
    startEpoch guard

/-- The observed drift of a branch is at most its a priori drift, at every fork.

The branch does not cross into PQ.

The window sets the Gloas flag itself. -/
theorem derivedDrift_le_forkDrift {g x y : ForkedBeaconState preset}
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
    -- Assume that from Gloas the registry at `y` has at most `2^40` keys.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The epoch of `x` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    derivedDrift high tail ≤ forkDrift (config := config) x high :=
  -- Each state of the window has the registry room, since the registry only grows.
  derivedDrift_le_of_prefixes high startEpoch (fun _ => forkDrift (config := config) x high)
    (fun _ _ _ => Nat.le_refl _)
    (fun pre post inside => stateDrift_le_forkDrift shared pre genesis parameters caps aligned
      twoSlots (fun later => (registryGrows_of_chainSteps post.chainSteps).trans
        (room (Nat.le_trans later (fork_le_of_chainSteps post.chainSteps))))
      (post.pqUncrossed_prefix within) keys delays backlog inside guard)
    tail

open Classical in
/-- Direct-safety evidence from `x` gives the bound with the a priori drift with the flag.

With the flag off both runs must end before Gloas.

When the guard fails, the drift is the unslashed stake at `x`, and the bound is trivial.

Otherwise the runs contain hash evidence. -/
theorem AccountableOrHashEvidence.aprioriWith {g x a b : ForkedBeaconState preset}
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
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake.
    --
    -- The bound adds twice the a priori drift with the flag.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * driftWith (config := config) gloas x high ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  by_cases guard : aprioriGuardAtWith config gloas x high
  · rcases evidence with bound | hashes
    · -- Each observed drift is at most the a priori drift of the window.
      have driftA := derivedDrift_le_driftWith shared left genesis parameters caps aligned
        twoSlots gloas flagA roomA withinA keys delays backlog startEpoch guard
      have driftB := derivedDrift_le_driftWith shared right genesis parameters caps aligned
        twoSlots gloas flagB roomB withinB keys delays backlog startEpoch guard
      exact .inl (bound.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (max_le driftA driftB)) _))
    · exact .inr hashes
  · -- The drift is then the unslashed stake itself.
    have small := stake_eq_driftWith_of_not_guard gloas x high guard
    exact .inl (by omega)

open Classical in
/-- Direct-safety evidence from `x` gives the a priori bound, at every fork.

Neither run crosses into PQ.

The window sets the Gloas flag itself.

When the guard fails, the drift is the unslashed stake at `x`, and the bound is trivial.

Otherwise the runs contain hash evidence. -/
theorem AccountableOrHashEvidence.aprioriFork {g x a b : ForkedBeaconState preset}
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
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake.
    --
    -- The bound adds twice the a priori drift of the window.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * forkDrift (config := config) x high ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  by_cases guard : forkGuardAt config x high
  · rcases evidence with bound | hashes
    · -- Each observed drift is at most the a priori drift of the window.
      have driftA := derivedDrift_le_forkDrift shared left genesis parameters caps aligned
        twoSlots roomA withinA keys delays backlog startEpoch guard
      have driftB := derivedDrift_le_forkDrift shared right genesis parameters caps aligned
        twoSlots roomB withinB keys delays backlog startEpoch guard
      exact .inl (bound.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (max_le driftA driftB)) _))
    · exact .inr hashes
  · -- The drift is then the unslashed stake itself.
    have small := stake_eq_driftWith_of_not_guard (reachesGloas config x high) x high guard
    exact .inl (by unfold forkDrift; omega)

end EthLib.Consensus.DirectSafety
