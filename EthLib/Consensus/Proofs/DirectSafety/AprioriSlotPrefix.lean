module

public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.WithoutPq

import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# The a priori drift bound at the Heze state inside the slot that enters PQ

The a priori drift and its guard read no PQ fork epoch.

Without PQ, a run before PQ and the slot that enters PQ form a run to the Heze state of that slot.

So that Heze state, which the upgrade to PQ reads, has a drift within the a priori drift.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The bound reads no PQ fork epoch -/

/-- The path of active counts reads no PQ fork epoch. -/
theorem activeCountPath_withoutPq (start : Nat) :
    ∀ t, activeCountPath config.withoutPq start t = activeCountPath config start t
  | 0 => rfl
  | t + 1 => by simp only [activeCountPath, activeCountPath_withoutPq start t]; rfl

/-- The stake ceiling reads no PQ fork epoch. -/
theorem stakeCeilingWith_withoutPq (gloas : Bool)
    (count scheduled pending carry inactive funded horizon forkEpochs : Nat) :
    ∀ t, stakeCeilingWith preset config.withoutPq gloas count scheduled pending carry inactive
        funded horizon forkEpochs t =
      stakeCeilingWith preset config gloas count scheduled pending carry inactive funded horizon
        forkEpochs t
  | 0 => by
    simp only [stakeCeilingWith, whistleblowerAllowanceWith, windowActivationsWith,
      activeCountPath_withoutPq]
    rfl
  | t + 1 => by
    simp only [stakeCeilingWith, activeCountPath_withoutPq,
      stakeCeilingWith_withoutPq gloas count scheduled pending carry inactive funded horizon
        forkEpochs t]
    rfl

/-- The floor path reads no PQ fork epoch. -/
theorem stakeFloorPath_withoutPq (score : Nat) (weight outflow : Nat → Nat) (start : Nat) :
    ∀ t, stakeFloorPath preset config.withoutPq score weight outflow start t =
      stakeFloorPath preset config score weight outflow start t
  | 0 => rfl
  | t + 1 => by
    simp only [stakeFloorPath, stakeFloorPath_withoutPq score weight outflow start t]
    rfl

/-- The functions of the bound that are not recursive read no PQ fork epoch. -/
private theorem plain_withoutPq :
    (@reachesGloas preset config.withoutPq = reachesGloas config) ∧
      (@preElectraEpochs preset config.withoutPq = preElectraEpochs config) ∧
      (@startInactivityScore preset config.withoutPq = startInactivityScore config) ∧
      (cohortCap config.withoutPq = cohortCap config) ∧
      (consolidationChurnFor preset config.withoutPq = consolidationChurnFor preset config) ∧
      (epochPenalty preset config.withoutPq = epochPenalty preset config) ∧
      (exitCapFor preset config.withoutPq = exitCapFor preset config) ∧
      (inactivityPenaltyDivisor preset config.withoutPq = inactivityPenaltyDivisor preset config) ∧
      (consolidationFlowWith preset config.withoutPq = consolidationFlowWith preset config) ∧
      (@dueConsolidationCarry preset config.withoutPq = dueConsolidationCarry (config := config)) ∧
      (@partialSweepBudget preset config.withoutPq = partialSweepBudget (config := config)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The recursive functions of the bound read no PQ fork epoch. -/
private theorem paths_withoutPq :
    (activeCountPath config.withoutPq = activeCountPath config) ∧
      (stakeCeilingWith preset config.withoutPq = stakeCeilingWith preset config) ∧
      (stakeFloorPath preset config.withoutPq = stakeFloorPath preset config) ∧
      (whistleblowerAllowanceWith preset config.withoutPq =
        whistleblowerAllowanceWith preset config) ∧
      (exitFlowWith preset config.withoutPq = exitFlowWith preset config) := by
  refine ⟨funext fun start => funext (activeCountPath_withoutPq start), ?_, ?_, ?_, ?_⟩
  · funext gloas count scheduled pending carry inactive funded horizon forkEpochs t
    exact stakeCeilingWith_withoutPq gloas count scheduled pending carry inactive funded horizon
      forkEpochs t
  · funext score weight outflow start t
    exact stakeFloorPath_withoutPq score weight outflow start t
  · funext gloas count scheduled pending carry inactive horizon forkEpochs
    simp only [whistleblowerAllowanceWith, windowActivationsWith, activeCountPath_withoutPq]
    rfl
  · funext gloas count scheduled horizon forkEpochs ceiling t
    simp only [exitFlowWith, activeCountPath_withoutPq]
    rfl

/-- The a priori drift reads no PQ fork epoch. -/
theorem forkDrift_withoutPq (x : ForkedBeaconState preset) (high : Nat) :
    forkDrift (config := config.withoutPq) x high = forkDrift (config := config) x high := by
  obtain ⟨r, p, i, c, cc, e, ec, d, cf, dc, ps⟩ :=
    plain_withoutPq (preset := preset) (config := config)
  obtain ⟨a, sc, sf, w, ef⟩ := paths_withoutPq (preset := preset) (config := config)
  have delay : config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY := rfl
  simp only [forkDrift, driftWith, aprioriGuardAtWith, aprioriGuardWith, departureBudgetAtWith,
    departureBudgetWith, windowPenaltiesWith, roundingBudgetWith, withdrawalBudgetWith,
    gainBudgetWith, activationBudgetWith, creditBudgetWith, windowIssuanceWith,
    consolidationTransfersWith, whistleblowerAllowanceAtWith, windowEdgeLoadWith, exitFlowAtWith,
    consolidationFlowAtWith, stakeCeilingAtWith, stakeFloorAtWith, stakeFloorWith,
    r, p, i, c, cc, e, ec, d, cf, dc, ps, a, sc, sf, w, ef, delay]
  simp only [Config.withoutPq]
  congr

/-- The guard of the a priori drift reads no PQ fork epoch. -/
theorem forkGuardAt_withoutPq (x : ForkedBeaconState preset) (high : Nat) :
    forkGuardAt config.withoutPq x high = forkGuardAt config x high := by
  obtain ⟨r, p, i, c, cc, -, ec, d, -, -, -⟩ :=
    plain_withoutPq (preset := preset) (config := config)
  obtain ⟨a, sc, sf, -, -⟩ := paths_withoutPq (preset := preset) (config := config)
  have delay : config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY := rfl
  simp only [forkGuardAt, aprioriGuardAtWith, aprioriGuardWith, departureBudgetWith,
    stakeFloorWith, r, p, i, c, cc, ec, d, a, sc, sf, delay]
  simp only [Config.withoutPq]

/-! ## The Heze state inside the slot that enters PQ -/

/-- The Heze state that the upgrade to PQ reads has a drift within the a priori drift. -/
theorem stateDrift_le_forkDrift_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    -- Without PQ, the slot ends at the Heze state that the upgrade to PQ reads.
    --
    -- That upgrade gives `t`.
    --
    -- That state is reached from the processed slot by the upgrades of the configuration.
    --
    -- Its drift is within the a priori drift.
    ∃ pre : BeaconState preset .hegota, ∃ post : BeaconState preset .pq,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ ∧
        upgradeToPq config pre = .ok post ∧ t = ⟨.pq, post⟩ ∧
        (∃ advanced, advanceSlot config checks s.state = .ok advanced ∧
          Relation.ReflTransGen (fun u v => ∃ h, upgradeNext config checks u = .ok ⟨v, h⟩)
            ⟨s.fork, advanced⟩ ⟨.hegota, pre⟩) ∧
        stateDrift x ⟨.hegota, pre⟩ ≤ forkDrift (config := config) x high := by
  -- Without PQ, the same slot ends at the Heze state.
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  refine ⟨pre, post, slot, upgraded, rfl, ?_, ?_⟩
  · -- Its upgrades are those of the configuration, one fork after another.
    obtain ⟨advanced, slotted, upgrades⟩ := bind_ok_iff.mp slot
    refine ⟨advanced, by rw [← advanceSlot_withoutPq]; exact slotted, ?_⟩
    exact processUpgrades_induction (config := config.withoutPq) (checks := checks)
      (property := Relation.ReflTransGen
        (fun u v => ∃ h, upgradeNext config checks u = .ok ⟨v, h⟩) ⟨s.fork, advanced⟩)
      (fun {_} {post} path computed => by
        rw [upgradeNext_withoutPq] at computed
        exact path.tail ⟨post.property, computed⟩)
      .refl upgrades
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the run to `x` and the branch through the slot stay before PQ.
  have bounded := stateDrift_le_forkDrift (config := config.withoutPq)
    (shared.withoutPq twoSlots before) ((tail.withoutPq twoSlots early).snoc (.slot slot))
    genesis.withoutPq parameters caps aligned twoSlots
    (fun _ => (upgradeToPq_validators_size upgraded).symm.trans_le room)
    (.of_lt_pq (show Fork.hegota < .pq by decide))
    (by
      rw [Run.legacyKeys_eq_nil _ before]
      simp [LegacyKeyCollision])
    (fun late => absurd late (Nat.not_le_of_lt before))
    (fun late => absurd late (Nat.not_le_of_lt before))
    (by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window)
    (by rw [forkGuardAt_withoutPq]; exact guard)
  rwa [forkDrift_withoutPq] at bounded

end EthLib.Consensus.DirectSafety
