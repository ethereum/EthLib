module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Proofs.LivenessContinuation
public import EthLib.Consensus.Proofs.PlausibleLivenessSteps
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule

/-!
# Proofs: a window of empty slots that stays before Gloas does not reach Gloas

The liveness bound past Gloas takes a flag for a window that may reach Gloas.

Empty slots through two epochs reach the first slot of every epoch on the way.

When the forks start in order, the state there is at the fork of its epoch.

So if those slots stay before Gloas, the Gloas fork epoch is not in the window.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls DirectSafety.Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A state on the fork schedule at the Gloas fork epoch is at Gloas or later. -/
private theorem glamsterdam_le_of_onForkSchedule {z : ForkedBeaconState preset}
    (on : OnForkSchedule config z)
    (reached : (getCurrentEpoch z.state).toNat = config.GLOAS_FORK_EPOCH.toNat) :
    .glamsterdam ≤ z.fork := by
  have same : getCurrentEpoch z.state = config.GLOAS_FORK_EPOCH := UInt64.toNat_inj.mp reached
  unfold OnForkSchedule at on
  rw [on]
  exact Config.le_consensusForkAtEpoch (fork := .glamsterdam) rfl (UInt64.le_of_eq same.symm)

/-- Empty slots from a state reach the first slot of the next epoch. -/
private theorem exists_emptyContinuation {s : ForkedBeaconState preset}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The latest block header of `s` is at its slot or before.
    (behind : s.state.latestBlockHeader.slot ≤ s.state.slot)
    -- Each slot step succeeds from a state that empty slots reach in the same epoch.
    (slots : ∀ (w : ForkedBeaconState preset) (run : Run config checks s w),
      run.blockCount = 0 → getCurrentEpoch w.state = getCurrentEpoch s.state →
        ∃ next, advanceSlotAcross config checks w = .ok next) :
    -- A run from `s` reaches a state `z` and holds no block.
    ∃ (z : ForkedBeaconState preset) (run : Run config checks s z), run.blockCount = 0 ∧
      -- The state `z` is in the epoch after the epoch of `s`.
      (getCurrentEpoch z.state).toNat = (getCurrentEpoch s.state).toNat + 1 ∧
      -- The latest block header of `z` is before its slot.
      z.state.latestBlockHeader.slot < z.state.slot := by
  -- The continuation is honest for some set of keys, which plays no part here.
  obtain ⟨z, run, -, none, epoch, -, fresh⟩ :=
    exists_slotsContinuation (honest := ∅) (payloadVote := fun _ => 0)
      (key := fun _ => ⟨1, by decide⟩) (vrfSeed := fun _ => default)
      (signing := default) positive behind slots
  exact ⟨z, run, none, epoch, fresh⟩

/-- A window of empty slots through two epochs that stays before Gloas does not reach Gloas. -/
theorem reachesGloas_eq_false_of_slots
    -- The forks of the configuration start in order.
    (ordered : config.ForkEpochsOrdered)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {x : ForkedBeaconState preset}
    -- The state is at the fork of its epoch.
    (scheduled : x.fork = config.consensusForkAtEpoch (getCurrentEpoch x.state))
    -- Its latest block header is at its slot or before.
    (behind : x.state.latestBlockHeader.slot ≤ x.state.slot)
    -- Each state that empty slots reach from `x` through two more epochs meets two conditions.
    (slots : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      -- The run from `x` to the state holds no block.
      run.blockCount = 0 →
      -- The epoch of the state is at most two more than the epoch of `x`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state is before Gloas.
        w.fork < .glamsterdam ∧
        -- Its slot step succeeds.
        ∃ next, advanceSlotAcross config checks w = .ok next) :
    -- The window from `x` through two more epochs is not flagged as reaching Gloas.
    reachesGloas config x ((getCurrentEpoch x.state).toNat + 1) = false := by
  have on : OnForkSchedule config x := scheduled
  -- The state itself is before Gloas.
  have early := (slots x .nil rfl (by omega)).1
  simp only [reachesGloas, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_false_iff]
  refine ⟨Nat.not_le_of_lt early, ?_⟩
  by_contra! window
  obtain ⟨after, notLate⟩ := window
  -- Empty slots reach the first slot of the next epoch.
  obtain ⟨z₁, run₁, none₁, epoch₁, fresh₁⟩ := exists_emptyContinuation positive behind
    fun w run none same => (slots w run none (by rw [same]; omega)).2
  have late₁ : ¬(getCurrentEpoch z₁.state).toNat = config.GLOAS_FORK_EPOCH.toNat := fun reached =>
    Nat.not_le_of_lt (slots z₁ run₁ none₁ (by omega)).1
      (glamsterdam_le_of_onForkSchedule (run₁.onForkSchedule ordered on) reached)
  -- The Gloas fork epoch is then two epochs ahead: empty slots reach its first slot too.
  obtain ⟨z₂, run₂, none₂, epoch₂, -⟩ := exists_emptyContinuation positive
    (UInt64.le_of_lt fresh₁) fun w run none same =>
      (slots w (run₁.append run) (by rw [Run.blockCount_append, none₁, none]) (by
        rw [same]; omega)).2
  have none : (run₁.append run₂).blockCount = 0 := by rw [Run.blockCount_append, none₁, none₂]
  exact Nat.not_le_of_lt (slots z₂ (run₁.append run₂) none (by omega)).1
    (glamsterdam_le_of_onForkSchedule ((run₁.append run₂).onForkSchedule ordered on)
      (by omega))

/-- From genesis, a window of empty slots through two epochs before Gloas does not reach Gloas. -/
theorem reachesGloas_eq_false_of_genesis
    -- The forks of the configuration start in order.
    (ordered : config.ForkEpochsOrdered)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Altair does not start at genesis: its fork epoch is after epoch zero.
    (altairLater : 0 < config.ALTAIR_FORK_EPOCH)
    -- The state `g` is a genesis state built from deposits.
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- A run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- Each state that empty slots reach from `x` through two more epochs meets two conditions.
    (slots : ∀ (w : ForkedBeaconState preset) (run : Run config checks x w),
      -- The run from `x` to the state holds no block.
      run.blockCount = 0 →
      -- The epoch of the state is at most two more than the epoch of `x`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state is before Gloas.
        w.fork < .glamsterdam ∧
        -- Its slot step succeeds.
        ∃ next, advanceSlotAcross config checks w = .ok next) :
    -- The window from `x` through two more epochs is not flagged as reaching Gloas.
    reachesGloas config x ((getCurrentEpoch x.state).toNat + 1) = false := by
  -- A genesis state is at Phase 0 and slot zero, so on the fork schedule.
  have start : OnForkSchedule config g := by
    obtain ⟨_, _, _, phase0, initialized⟩ := genesis
    exact (onForkSchedule_iff_of_phase0 ordered phase0
      (initializeBeaconStateFromEth1_checkpoints initialized).1).mpr altairLater
  exact reachesGloas_eq_false_of_slots ordered positive (shared.onForkSchedule ordered start)
    (headerSlot_le_of_run genesis shared) slots

end EthLib.Consensus
