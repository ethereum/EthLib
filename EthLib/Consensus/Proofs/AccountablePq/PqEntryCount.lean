module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
public import EthLib.Consensus.Proofs.Transition.WithoutPq
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The active count along a run from Electra

A validator active at the end of a run had not exited at its start, and it has an activation epoch.

From Electra, the funding of the window bounds the validators given an activation epoch in a run.

So the active count at the end is at most the active keys at the start plus the activations.

This holds along a run that does not cross the upgrade to PQ.

The upgrade to PQ adds no active validator.

So the bound also holds for the active keys at the PQ entry state, with the churns of Gloas.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Electra, the active count at the end of a run is at most the keys plus the activations.

The keys are those active at the start, and the activations are those of the window from it.

The run does not cross the upgrade to PQ, and it ends by epoch `high + 1`.

It assumes that no two keys of the run to the start derive one legacy key at the upgrade to PQ.

It also assumes that at PQ the withdrawal delay is positive. -/
theorem activeCount_le_windowActivations {g x u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The start is from Electra, and the flag is set when the end is from Gloas.
    (electra : .pectra ≤ x.fork) (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    -- Assume that no two keys of the run to `x` derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- Assume that at PQ the withdrawal delay is positive; the largest effective balance is too.
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The run does not cross PQ, and it ends by epoch `high + 1`.
    (within : PqUncrossed x.fork u.fork) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1) :
    activeCount u.state ≤ referenceCount x +
      windowActivationsWith preset config gloas (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  have indexable := (run_justified_separated (shared.append head) genesis).1.registryIndexable
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  have life := head.registryLifecycle within
  have budget := windowAssignments_le_budget shared genesis head caps aligned electra gloas flag
    keys delay positive
  -- The epochs of the run fit the window of the bound.
  have epochs : (getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1 ≤
      driftHorizon x high + 2 := by
    unfold driftHorizon
    omega
  have funding := Nat.div_le_div_right (c := preset.MAX_EFFECTIVE_BALANCE.toNat)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (depositCapFor config gloas) epochs)
      (unassignedPreStake x + fundingCarry x))
  refine Nat.le_trans ?_ (Nat.le_trans budget ?_)
  · -- Each validator active at `u` is given an activation epoch in the window.
    have nodup : (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).Nodup :=
      (getActiveValidatorIndices_sorted_of_indexable indexable _).imp
        fun {a b} less (same : a = b) => by
          subst same
          exact UInt64.lt_irrefl _ less
    rw [activeCount, ← List.toFinset_card_of_nodup nodup,
      ← Finset.card_image_of_injective _ (fun a b same => UInt64.toNat_inj.mp same)]
    refine Finset.card_le_card fun i member => ?_
    obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices_of_indexable indexable).mp
      (List.mem_toFinset.mp chosen)
    have activated := Consensus.Internal.assigned_of_active active
    have bounded := v.exitEpoch.toNat_lt_size
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active
    simp only [Finset.mem_filter, Finset.mem_range, found, Option.any_some, bne_iff_ne, ne_eq,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
    refine ⟨(Array.getElem?_eq_some_iff.mp found).1, ⟨activated, .inl (by omega)⟩, ?_⟩
    -- A validator that had exited at `x` keeps its exit epoch, so it is not active at `u`.
    cases old : x.state.validators.data[j.toNat]? with
    | none => rfl
    | some w =>
      obtain ⟨v', found', kept⟩ := life.validators _ w old
      obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
      simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      right
      by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
      · rw [UInt64.lt_iff_toNat_lt, assigned, far]
        have size : UInt64.size = 2 ^ 64 := rfl
        omega
      · rw [UInt64.lt_iff_toNat_lt, ← kept.exitEpoch assigned]
        omega
  · -- From Electra, the activations of the window read the funding of the window.
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    omega

/-- From Electra, the active keys at the PQ entry state are at most the keys plus the activations.

The keys are those active at `x`, and the activations are those of the window from `x`.

The window takes the churns of Gloas, since the run to the PQ entry state reaches Gloas. -/
theorem referenceCount_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    referenceCount t ≤ referenceCount x +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  have counted := activeCount_le_windowActivations (config := config.withoutPq)
    (shared.withoutPq twoSlots before) genesis.withoutPq
    ((tail.withoutPq twoSlots early).snoc (.slot slot)) caps aligned electra true
    (fun off => absurd off (by decide))
    (by
      rw [Run.legacyKeys_eq_nil _ before]
      simp [LegacyKeyCollision])
    (fun late => absurd late (show ¬ Fork.pq ≤ Fork.hegota by decide)) positive
    (.of_lt_pq (show Fork.hegota < .pq by decide)) (high := high)
    (by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window)
  -- The windows read the same deposit cap with and without PQ.
  have same : windowActivationsWith preset config.withoutPq true (referenceCount x)
      (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 =
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    rfl
  rw [same] at counted
  exact (referenceCount_le_activeCount _).trans
    ((activeCount_upgradeToPq_le upgraded).trans counted)

end EthLib.Consensus.DirectSafety
