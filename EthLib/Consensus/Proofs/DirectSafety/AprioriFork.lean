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

/-- The drift of one branch is at most the a priori drift of its window with the Gloas flag. -/
theorem stateDrift_le_driftWith {g x y : ForkedBeaconState preset}
    -- A run from `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The flag `gloas` says whether the bound takes the churns of Gloas.
    (gloas : Bool)
    -- With the flag off, the branch ends before Gloas.
    (flag : gloas = false → y.fork < .glamsterdam)
    -- From Gloas, the registry at `y` has at most `2^40` keys, so no index has the builder flag.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The current epoch of `y` is at most `high + 1`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard with the flag holds at `x` and `high`.
    (guard : aprioriGuardAtWith config gloas x high) :
    -- The drift from `x` to `y` is at most the a priori drift of the window with the flag.
    stateDrift x y ≤ driftWith (config := config) gloas x high :=
  stateProducer_provedWith gloas g x y shared tail high
    ⟨genesis, parameters, caps, aligned, flag, window, guard, room,
      .of_start within keys delays backlog⟩ twoSlots

/-- The drift of one branch is at most the a priori drift of its window, at every fork. -/
theorem stateDrift_le_forkDrift {g x y : ForkedBeaconState preset}
    -- A run from `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, the registry at `y` has at most `2^40` keys, so no index has the builder flag.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The current epoch of `y` is at most `high + 1`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    -- The drift from `x` to `y` is at most the a priori drift, with the flag the window sets.
    stateDrift x y ≤ forkDrift (config := config) x high :=
  stateDrift_le_driftWith shared tail genesis parameters caps aligned twoSlots _
    (fork_lt_glamsterdam_of_not_reachesGloas tail window) room within keys delays backlog window
    guard

/-- The observed drift of a branch is at most the a priori drift of its window with the flag. -/
theorem derivedDrift_le_driftWith {g x y : ForkedBeaconState preset}
    -- A run from `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The flag `gloas` says whether the bound takes the churns of Gloas.
    (gloas : Bool)
    -- With the flag off, the branch ends before Gloas.
    (flag : gloas = false → y.fork < .glamsterdam)
    -- From Gloas, the registry at `y` has at most `2^40` keys, so no index has the builder flag.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The current epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard with the flag holds at `x` and `high`.
    (guard : aprioriGuardAtWith config gloas x high) :
    -- The drift observed through epoch `high + 1` is at most the a priori drift with the flag.
    derivedDrift high tail ≤ driftWith (config := config) gloas x high :=
  derivedProducer_of_stateWith (fun {u} => stateProducer_provedWith gloas g x u) shared tail
    genesis parameters caps aligned twoSlots flag room (.of_start within keys delays backlog) high
    startEpoch guard

/-- The observed drift of a branch is at most the a priori drift of its window, at every fork. -/
theorem derivedDrift_le_forkDrift {g x y : ForkedBeaconState preset}
    -- A run from `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound.
    (parameters : Parameters preset)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, the registry at `y` has at most `2^40` keys.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ, whose upgrade rewrites the key of every validator.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The current epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    -- The drift observed through epoch `high + 1` is at most the a priori drift of the window.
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
/-- Direct-safety evidence from `x` gives the bound with the a priori drift with the flag. -/
theorem AccountableOrHashEvidence.aprioriWith {g x a b : ForkedBeaconState preset}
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
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The flag `gloas` says whether the bound takes the churns of Gloas.
    (gloas : Bool)
    -- With the flag off, the left run ends before Gloas.
    (flagA : gloas = false → a.fork < .glamsterdam)
    -- With the flag off, the right run ends before Gloas.
    (flagB : gloas = false → b.fork < .glamsterdam)
    -- From Gloas, the registry at the end `a` of the left run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry at the end `b` of the right run has at most `2^40` keys.
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Neither run crosses into PQ, whose upgrade rewrites the key of every validator.
    (withinA : PqUncrossed x.fork a.fork) (withinB : PqUncrossed x.fork b.fork)
    -- Assume that no two keys of the shared run derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the shared run fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded)
    -- The current epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake plus twice the drift.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The drift is the a priori drift of the window with the flag.
          2 * driftWith (config := config) gloas x high ∨
      -- Or the two runs from `g` together contain hash evidence.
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
/-- Direct-safety evidence from `x` gives the bound with the a priori drift, at every fork. -/
theorem AccountableOrHashEvidence.aprioriFork {g x a b : ForkedBeaconState preset}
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
    -- The largest effective balances of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- From Gloas, the registry at the end `a` of the left run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry at the end `b` of the right run has at most `2^40` keys.
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Neither run crosses into PQ, whose upgrade rewrites the key of every validator.
    (withinA : PqUncrossed x.fork a.fork) (withinB : PqUncrossed x.fork b.fork)
    -- Assume that no two keys of the shared run derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of SHAKE256 at 40 bytes.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the shared run fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded)
    -- The current epoch of `x` is at most `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The unslashed stake at `x` is at most three times the accountable stake plus twice the drift.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          -- The drift is that of the window, with the Gloas flag that the window sets.
          2 * forkDrift (config := config) x high ∨
      -- Or the two runs from `g` together contain hash evidence.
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
