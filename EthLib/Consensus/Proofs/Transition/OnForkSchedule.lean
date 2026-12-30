module

public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the fork of a state follows the fork schedule

A state is on the fork schedule when its fork is the fork at the epoch of its slot.

The transition upgrades one fork at a time, only at the first epoch of the next fork.

When the forks of the configuration start in order, it still reaches the fork of every epoch.

So a run that starts on the fork schedule stays on it.

When the forks start in order, a genesis state reaches it through the upgrades due at its slot.

A run from genesis, after those upgrades, then stays on it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The fork of a state is the fork at the epoch of its slot. -/
def OnForkSchedule (config : Config) (forked : ForkedBeaconState preset) : Prop :=
  forked.fork = config.consensusForkAtEpoch (computeEpochAtSlot preset forked.state.slot)

/-- The upgrades at the first slot of an epoch reach the fork at that epoch. -/
private theorem processUpgrades_onForkSchedule
    -- The consensus forks of the config start in the order of the timeline.
    (ordered : config.ForkEpochsOrdered)
    {forked after : ForkedBeaconState preset} {start : Epoch}
    -- The upgrades take `forked` to `after`.
    (computed : processUpgrades config checks forked = .ok after)
    -- The slot of the state is the first of an epoch.
    (first : forked.state.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The fork of the state starts at the epoch `start`.
    (current : config.activationEpoch forked.fork = some start)
    -- The fork of the state is at or before the consensus fork at the epoch of its slot.
    (below : forked.fork ≤ config.consensusForkAtEpoch
      (computeEpochAtSlot preset forked.state.slot))
    -- Every later consensus fork starts at the epoch of the slot or after it.
    (pending : ∀ fork begin, config.activationEpoch fork = some begin → forked.fork < fork →
      computeEpochAtSlot preset forked.state.slot ≤ begin) :
    -- The fork of `after` is the fork at the epoch of its slot.
    OnForkSchedule config after := by
  -- Each due upgrade keeps the slot, and reaches a consensus fork at or before the scheduled one.
  obtain ⟨slot, atMost, begin, consensus⟩ := processUpgrades_induction_due
    (property := fun s => s.state.slot = forked.state.slot ∧
      s.fork ≤ config.consensusForkAtEpoch (computeEpochAtSlot preset forked.state.slot) ∧
      ∃ begin, config.activationEpoch s.fork = some begin)
    (fun {pre post} due ⟨same, _, _⟩ ok => by
      have reached := upgradeNext_fork ok
      cases scheduled : config.nextConsensusFork pre.fork with
      | none => simp [upgradeDue, scheduled] at due
      | some next =>
        obtain ⟨fork, epoch⟩ := next
        simp only [upgradeDue, scheduled, Option.any_some, Bool.and_eq_true, beq_iff_eq,
          same] at due
        simp only [scheduled, Option.map_some, Option.some.injEq] at reached
        obtain ⟨-, starts⟩ := Config.nextConsensusFork_activationEpoch scheduled
        refine ⟨(upgradeFrame_upgradeNext ok).slot.trans same, ?_, epoch, reached ▸ starts⟩
        exact reached ▸ Config.le_consensusForkAtEpoch starts (due.2 ▸ UInt64.le_refl _))
    ⟨rfl, below, start, current⟩ computed
  unfold OnForkSchedule
  rw [slot]
  -- A fork below the scheduled one would have its next fork start at this very epoch.
  rcases Nat.lt_or_eq_of_le atMost with early | same
  · exfalso
    obtain ⟨last, lastStarts, lastStarted⟩ :=
      Config.activationEpoch_consensusForkAtEpoch (config := config)
        (computeEpochAtSlot preset forked.state.slot)
    obtain ⟨next, epoch, scheduled, notAfter⟩ :=
      Config.exists_nextConsensusFork_le consensus lastStarts early
    obtain ⟨later, starts⟩ := Config.nextConsensusFork_activationEpoch scheduled
    have upper := UInt64.le_trans (Config.activationEpoch_le_of_le ordered starts lastStarts
      notAfter) lastStarted
    have lower := pending next epoch starts
      (Nat.lt_of_le_of_lt (processUpgrades_fork_le computed) later)
    exact processUpgrades_nextConsensusFork_ne computed scheduled first
      (UInt64.le_antisymm lower upper)
  · exact Fork.ctorIdx_injective same

/-- When the forks start in order, one slot and its upgrades keep a state on the fork schedule. -/
theorem advanceSlotAcross_onForkSchedule (ordered : config.ForkEpochsOrdered)
    {forked after : ForkedBeaconState preset} (on : OnForkSchedule config forked)
    (computed : advanceSlotAcross config checks forked = .ok after) :
    OnForkSchedule config after := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  have next := advanceSlot_slot slotOk
  have epochOf : ∀ slot : Slot,
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    intro slot
    simp [computeEpochAtSlot, UInt64.toNat_div]
  by_cases first : advanced.slot % preset.SLOTS_PER_EPOCH = 0
  · -- At the first slot of an epoch, the epoch moves on by one.
    have divides : preset.SLOTS_PER_EPOCH.toNat ∣ advanced.slot.toNat := by
      have := congrArg UInt64.toNat first
      simp only [UInt64.toNat_mod, UInt64.toNat_zero] at this
      exact Nat.dvd_of_mod_eq_zero this
    have moved : (computeEpochAtSlot preset advanced.slot).toNat =
        (computeEpochAtSlot preset forked.state.slot).toNat + 1 := by
      have divides' : preset.SLOTS_PER_EPOCH.toNat ∣ forked.state.slot.toNat + 1 := next ▸ divides
      rw [epochOf, epochOf, next, Nat.succ_div]
      simp [divides']
    obtain ⟨start, current, started⟩ := Config.activationEpoch_consensusForkAtEpoch
      (config := config)
      (computeEpochAtSlot preset forked.state.slot)
    refine processUpgrades_onForkSchedule ordered upgrades first (by rw [on]; exact current) ?_ ?_
    · exact Nat.le_trans (Nat.le_of_eq (congrArg Fork.ctorIdx on))
        (Config.consensusForkAtEpoch_mono (show computeEpochAtSlot preset forked.state.slot ≤
          computeEpochAtSlot preset advanced.slot from UInt64.le_iff_toNat_le.mpr (by omega)))
    · -- A later consensus fork has not started at the epoch of the state, so starts after it.
      intro fork begin starts later
      change computeEpochAtSlot preset advanced.slot ≤ begin
      have notStarted : ¬begin ≤ computeEpochAtSlot preset forked.state.slot := fun started =>
        Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le later (on ▸ Config.le_consensusForkAtEpoch starts started))
      rw [UInt64.le_iff_toNat_le] at notStarted ⊢
      omega
  · -- Elsewhere no upgrade is due, and the epoch stays.
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first first)] at upgrades
    cases upgrades
    have kept : computeEpochAtSlot preset advanced.slot =
        computeEpochAtSlot preset forked.state.slot := by
      have notDivides : ¬preset.SLOTS_PER_EPOCH.toNat ∣ forked.state.slot.toNat + 1 := by
        intro divides
        apply first
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_mod, UInt64.toNat_zero, next]
        exact Nat.mod_eq_zero_of_dvd divides
      apply UInt64.toNat_inj.mp
      rw [epochOf, epochOf, next, Nat.succ_div]
      simp [notDivides]
    show forked.fork = _
    rw [kept]
    exact on

/-- When the forks start in order, slots and their upgrades keep a state on the fork schedule. -/
theorem advanceSlotsAcross_onForkSchedule (ordered : config.ForkEpochsOrdered) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, OnForkSchedule config forked →
      advanceSlotsAcross config checks count forked = .ok after → OnForkSchedule config after :=
  fun on computed => invariant_of_advanceSlotsAcross (OnForkSchedule config)
    (fun on ok => advanceSlotAcross_onForkSchedule ordered on ok) on computed

/-- When the forks start in order, advancing to a later slot keeps a state on the fork schedule. -/
theorem processSlotsAcross_onForkSchedule (ordered : config.ForkEpochsOrdered)
    {forked after : ForkedBeaconState preset} {slot : Slot} (on : OnForkSchedule config forked)
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    OnForkSchedule config after :=
  advanceSlotsAcross_onForkSchedule ordered on (processSlotsAcross_ok_iff.mp computed).2

/-- When the forks start in order, each step of a chain keeps a state on the fork schedule. -/
theorem ChainStep.onForkSchedule (ordered : config.ForkEpochsOrdered)
    {before after : ForkedBeaconState preset}
    (step : ChainStep config checks before after) (on : OnForkSchedule config before) :
    OnForkSchedule config after := by
  cases step with
  | slot ok => exact advanceSlotAcross_onForkSchedule ordered on ok
  | block engine signed _ ok =>
    unfold OnForkSchedule
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    rw [(frame_processBlock blockRun.processedOk).slot]
    exact on

/-- When the forks start in order, chain steps from a state on the fork schedule stay on it. -/
theorem onForkSchedule_of_chainSteps (ordered : config.ForkEpochsOrdered)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (on : OnForkSchedule config first) :
    OnForkSchedule config last := by
  induction steps with
  | refl => exact on
  | tail _ step ih => exact step.onForkSchedule ordered ih

/-- When the forks start in order, each step of a run keeps a state on the fork schedule. -/
theorem Step.onForkSchedule (ordered : config.ForkEpochsOrdered)
    {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (on : OnForkSchedule config before) :
    OnForkSchedule config after :=
  step.chainStep.onForkSchedule ordered on

/-- When the forks start in order, a run that starts on the fork schedule stays on it. -/
theorem Run.onForkSchedule (ordered : config.ForkEpochsOrdered)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (on : OnForkSchedule config first) :
    OnForkSchedule config last := by
  induction run with
  | nil => exact on
  | snoc _ step ih => exact step.onForkSchedule ordered ih

/-- When the forks start in order, the upgrades due at slot zero bring a Phase 0 state onto it. -/
theorem processUpgrades_onForkSchedule_of_phase0 (ordered : config.ForkEpochsOrdered)
    {forked after : ForkedBeaconState preset} (phase0 : forked.fork = .phase0)
    (zero : forked.state.slot = 0)
    (computed : processUpgrades config checks forked = .ok after) :
    OnForkSchedule config after := by
  refine processUpgrades_onForkSchedule ordered computed (by simp [zero]) (by rw [phase0]; rfl)
    ?_ ?_
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Fork.ctorIdx phase0))
      (Config.le_consensusForkAtEpoch (fork := .phase0) rfl UInt64.zero_le)
  · intro fork begin _ _
    simp [zero, computeEpochAtSlot, UInt64.zero_le]

/-- When the forks start in order, a Phase 0 state at slot zero is on the fork schedule.

That holds exactly when Altair does not start at epoch zero. -/
theorem onForkSchedule_iff_of_phase0 (ordered : config.ForkEpochsOrdered)
    {forked : ForkedBeaconState preset} (phase0 : forked.fork = .phase0)
    (zero : forked.state.slot = 0) :
    OnForkSchedule config forked ↔ 0 < config.ALTAIR_FORK_EPOCH := by
  obtain ⟨fork, state⟩ := forked
  subst phase0
  unfold OnForkSchedule
  dsimp only at zero ⊢
  rw [zero, computeEpochAtSlot_zero]
  constructor
  · -- Were Altair to start at epoch zero, the fork there would be Altair or later.
    intro same
    apply UInt64.not_le.mp
    intro altair
    have := Config.le_consensusForkAtEpoch (config := config) (fork := .altair) rfl altair
    rw [← same] at this
    exact absurd this (by decide)
  · -- A consensus fork after Phase 0 starts no earlier than Altair, so not at epoch zero.
    intro altair
    obtain ⟨first, starts, started⟩ := Config.activationEpoch_consensusForkAtEpoch
      (config := config) 0
    revert starts
    generalize config.consensusForkAtEpoch 0 = fork
    intro starts
    cases fork
    case phase0 => rfl
    all_goals
      first
        | exact absurd altair (UInt64.not_lt.mpr (UInt64.le_trans
            (Config.activationEpoch_le_of_le ordered (earlier := .altair) rfl starts
              (by decide)) started))
        | simp [Config.activationEpoch] at starts

/-- When the forks start in order, a run from genesis stays on the fork schedule.

The run starts after the upgrades due at the slot of genesis. -/
theorem Run.onForkSchedule_of_genesis (ordered : config.ForkEpochsOrdered)
    {g launched x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (upgraded : processUpgrades config checks g = .ok launched)
    (run : Run config checks launched x) : OnForkSchedule config x := by
  obtain ⟨_, _, _, phase0, initialized⟩ := genesis
  have zero := (initializeBeaconStateFromEth1_checkpoints initialized).1
  exact run.onForkSchedule ordered
    (processUpgrades_onForkSchedule_of_phase0 ordered phase0 zero upgraded)

/-- A state's fork epoch is at least the first epoch of a fork exactly from that fork on.

The forks start in order, and a run leads to the state after the upgrades due at genesis. -/
theorem Run.activationEpoch_le_forkEpoch_iff
    -- The consensus forks of the config start in the order of the timeline.
    (ordered : config.ForkEpochsOrdered)
    {g launched x : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The upgrades due at the slot of genesis take it to `launched`.
    (upgraded : processUpgrades config checks g = .ok launched)
    -- A run leads from `launched` to `x`.
    (run : Run config checks launched x)
    {fork : Fork} {start : Epoch}
    -- The fork `fork` starts at the epoch `start` in the config.
    (starts : config.activationEpoch fork = some start) :
    -- The epoch that `x` records for its fork is `start` or later exactly from `fork` on.
    start ≤ x.state.forkVersions.epoch ↔ fork ≤ x.fork := by
  have on := run.onForkSchedule_of_genesis ordered genesis upgraded
  -- The fork of `x` has started by the epoch of its slot, and `x` records its first epoch.
  obtain ⟨first, current, started⟩ := Config.activationEpoch_consensusForkAtEpoch
    (config := config) (computeEpochAtSlot preset x.state.slot)
  rw [← on] at current
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have recorded := activationEpoch_of_launched_chainSteps initialized upgraded run.chainSteps
  rw [Option.some.inj (recorded.symm.trans current)]
  constructor
  · -- A fork that starts by then has started by the epoch of the slot too.
    intro le
    have reached := Config.le_consensusForkAtEpoch starts (UInt64.le_trans le started)
    rwa [← on] at reached
  · exact Config.activationEpoch_le_of_le ordered starts current

end EthLib.Consensus
