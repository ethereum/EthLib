module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
public import EthLib.Consensus.Proofs.Transition.WithoutPq
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The active count along a run from Electra

A validator active at the end of a run had not exited at its start, and it has an activation epoch.

From Electra, the funding of the window bounds the validators given an activation epoch in a run.

So the active count at the end is at most the active keys at the start plus the activations.

This holds along a run that does not cross the upgrade to PQ.

The upgrade to PQ adds no active validator.

So the bound also holds for the active keys at the PQ entry state, with the churns of Gloas.

Before PQ, the validators scheduled to activate count with the active ones in the same bound.

The PQ entry state is at the first slot of an epoch.

So its effective balances are within the bands of hysteresis around its balances.

So its slack is at most one downward band per key of that bound.

Its capped excess is at most one upward band per key of that bound.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The window assignments: assigned keys at `u` that activate no later than they exit.

Each had no entry at `x`, was not assigned at `x`, or had not exited at `x`.

A slashed key counts too. -/
private def windowAssignmentSet (x u : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range u.state.validators.data.size).filter fun i =>
    (u.state.validators.data[i]?).any (fun v => v.activationEpoch != FAR_FUTURE_EPOCH &&
        (decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed)) &&
      (x.state.validators.data[i]?).all fun w => w.activationEpoch == FAR_FUTURE_EPOCH ||
        decide (getCurrentEpoch x.state < w.exitEpoch)

/-- A count over a list is a count over the positions of the list. -/
private theorem countP_eq_card_positions {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = ((Finset.range l.length).filter fun i => (l[i]?).any p).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have same : ((Finset.range l.length).filter fun i => ((l ++ [a])[i]?).any p) =
        (Finset.range l.length).filter fun i => (l[i]?).any p :=
      Finset.filter_congr fun i member => by
        rw [List.getElem?_append_left (Finset.mem_range.mp member)]
    rw [List.countP_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert, same]
    cases pa : p a <;> simp [pa, Finset.card_insert_of_notMem]

/-- An assigned key at `u` that activates no later than it exits, and exits after `u`, counts.

A key that had exited at `x` keeps its exit epoch, so it has exited at `u` too. -/
private theorem mem_windowAssignmentSet {x u : ForkedBeaconState preset}
    (life : RegistryLifecycle x.state u.state)
    (later : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch u.state).toNat)
    {i : Nat} {v : Validator} (found : u.state.validators.data[i]? = some v)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (ordered : v.activationEpoch ≤ v.exitEpoch)
    (alive : getCurrentEpoch u.state < v.exitEpoch) : i ∈ windowAssignmentSet x u := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have bounded := v.exitEpoch.toNat_lt_size
  have after := UInt64.lt_iff_toNat_lt.mp alive
  simp only [windowAssignmentSet, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
    bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, ⟨assigned, .inl ordered⟩, ?_⟩
  -- A validator that had exited at `x` keeps its exit epoch.
  cases old : x.state.validators.data[i]? with
  | none => rfl
  | some w =>
    obtain ⟨v', found', kept⟩ := life.validators _ w old
    obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
    simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    right
    by_cases exiting : w.exitEpoch = FAR_FUTURE_EPOCH
    · rw [UInt64.lt_iff_toNat_lt, exiting, far]
      have size : UInt64.size = 2 ^ 64 := rfl
      omega
    · rw [UInt64.lt_iff_toNat_lt, ← kept.exitEpoch exiting]
      omega

/-- The positions of the active validators, counted by the active count. -/
private theorem activeCount_eq_card_positions {s : ForkedBeaconState preset}
    (indexable : s.state.RegistryIndexable) :
    activeCount s.state =
      ((getActiveValidatorIndices s.state (getCurrentEpoch s.state)).toFinset.image
        UInt64.toNat).card := by
  have nodup : (getActiveValidatorIndices s.state (getCurrentEpoch s.state)).Nodup :=
    (getActiveValidatorIndices_sorted_of_indexable indexable _).imp
      fun {a b} less (same : a = b) => by
        subst same
        exact UInt64.lt_irrefl _ less
  rw [activeCount, ← List.toFinset_card_of_nodup nodup,
    Finset.card_image_of_injective _ (fun a b same => UInt64.toNat_inj.mp same)]

/-- A position of an active validator holds a validator active at the current epoch. -/
private theorem active_of_mem_positions {s : ForkedBeaconState preset}
    (indexable : s.state.RegistryIndexable) {i : Nat}
    (member : i ∈ (getActiveValidatorIndices s.state (getCurrentEpoch s.state)).toFinset.image
      UInt64.toNat) :
    ∃ v, s.state.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch s.state) = true := by
  obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp member
  exact (mem_getActiveValidatorIndices_of_indexable indexable).mp (List.mem_toFinset.mp chosen)

/-- The window assignments of a run from Electra fit the keys plus the activations of the window.

It assumes a positive withdrawal delay if the run reaches PQ.

The run ends by epoch `high + 1`. -/
private theorem windowAssignmentSet_card_le {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delay : .pq ≤ u.fork → config.WithdrawalDelayPositive)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1) :
    (windowAssignmentSet x u).card ≤ referenceCount x +
      windowActivationsWith preset config gloas (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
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
  refine Nat.le_trans budget ?_
  -- From Electra, the activations of the window read the funding of the window.
  simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
  omega

/-- From Electra, the active and scheduled counts at the end of a run fit the window.

Their sum is at most the keys active at the start plus the activations of the window from it.

The run ends before the upgrade to PQ, and by epoch `high + 1`. -/
theorem activeCount_add_scheduled_le_windowActivations {g x u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The start is from Electra, and the flag is set when the end is from Gloas.
    (electra : .pectra ≤ x.fork) (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    -- The largest effective balance is positive.
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The run ends before PQ, and it ends by epoch `high + 1`.
    (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1) :
    activeCount u.state + scheduledActivationCount u ≤ referenceCount x +
      windowActivationsWith preset config gloas (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  have indexable := (run_justified_separated (shared.append head) genesis).1.registryIndexable
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  have life := head.registryLifecycle (.inl early)
  -- Before PQ, the run to `x` derives no legacy keys, so no two of them collide.
  have keys : ¬ LegacyKeyCollision shared.legacyKeys := by
    rw [Run.legacyKeys_eq_nil _ (Nat.lt_of_le_of_lt (fork_le_of_chainSteps head.chainSteps) early)]
    simp [LegacyKeyCollision]
  refine Nat.le_trans ?_ (windowAssignmentSet_card_le shared genesis head caps aligned electra
    gloas flag keys (fun late => absurd late (Nat.not_le_of_lt early)) positive endEpoch)
  -- Before PQ, every validator at `u` activates no later than it exits.
  have order := (shared.append head).activationExitOrder genesis early
  rw [activeCount_eq_card_positions indexable, scheduledActivationCount,
    countP_eq_card_positions, Array.length_toList, ← Finset.card_union_of_disjoint ?_]
  · refine Finset.card_le_card fun i member => ?_
    rcases Finset.mem_union.mp member with activeMember | scheduledMember
    · -- Each validator active at `u` is a window assignment.
      obtain ⟨v, found, active⟩ := active_of_mem_positions indexable activeMember
      have assigned := Consensus.Internal.assigned_of_active active
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact mem_windowAssignmentSet life later found assigned
        (UInt64.le_of_lt (UInt64.lt_of_le_of_lt active.1 active.2)) active.2
    · -- Each validator scheduled at `u` exits after its activation, so after `u`.
      obtain ⟨inside, chosen⟩ := Finset.mem_filter.mp scheduledMember
      obtain ⟨v, found⟩ : ∃ v, u.state.validators.data[i]? = some v :=
        ⟨_, Array.getElem?_eq_getElem (by simpa using inside)⟩
      simp only [Array.getElem?_toList, found, Option.any_some, Bool.and_eq_true,
        decide_eq_true_eq, bne_iff_ne, ne_eq] at chosen
      have ordered := order v (Array.mem_of_getElem? found)
      exact mem_windowAssignmentSet life later found chosen.2 ordered
        (UInt64.lt_of_lt_of_le chosen.1 ordered)
  · -- A validator active at `u` has activated by then, so it is not scheduled.
    refine Finset.disjoint_left.mpr fun i activeMember scheduledMember => ?_
    obtain ⟨v, found, active⟩ := active_of_mem_positions indexable activeMember
    obtain ⟨-, chosen⟩ := Finset.mem_filter.mp scheduledMember
    simp only [Array.getElem?_toList, found, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq] at chosen
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact absurd chosen.1 (UInt64.not_lt.mpr active.1)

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
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  have life := head.registryLifecycle within
  refine Nat.le_trans ?_ (windowAssignmentSet_card_le shared genesis head caps aligned electra
    gloas flag keys delay positive endEpoch)
  -- Each validator active at `u` is a window assignment.
  rw [activeCount_eq_card_positions indexable]
  refine Finset.card_le_card fun i member => ?_
  obtain ⟨v, found, active⟩ := active_of_mem_positions indexable member
  have assigned := Consensus.Internal.assigned_of_active active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact mem_windowAssignmentSet life later found assigned
    (UInt64.le_of_lt (UInt64.lt_of_le_of_lt active.1 active.2)) active.2

/-- From Electra, the active and scheduled counts at the PQ entry state fit the window from `x`.

Their sum is at most the keys active at `x` plus the activations of the window from `x`.

The window takes the churns of Gloas, since the run to the PQ entry state reaches Gloas. -/
theorem activeCount_add_scheduled_le_of_enterPq {g x s t : ForkedBeaconState preset}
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
    activeCount t.state + scheduledActivationCount t ≤ referenceCount x +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  have counted := activeCount_add_scheduled_le_windowActivations (config := config.withoutPq)
    (shared.withoutPq twoSlots before) genesis.withoutPq
    ((tail.withoutPq twoSlots early).snoc (.slot slot)) caps aligned electra true
    (fun off => absurd off (by decide))
    positive (show Fork.hegota < .pq by decide) (high := high)
    (by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window)
  -- The windows read the same deposit cap with and without PQ.
  have same : windowActivationsWith preset config.withoutPq true (referenceCount x)
      (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 =
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    rfl
  rw [same] at counted
  -- The upgrade to PQ adds no active validator and keeps the scheduled activations.
  rw [scheduledActivationCount_upgradeToPq upgraded]
  exact (Nat.add_le_add_right (activeCount_upgradeToPq_le upgraded) _).trans counted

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
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 :=
  (referenceCount_le_activeCount _).trans ((Nat.le_add_right _ _).trans
    (activeCount_add_scheduled_le_of_enterPq shared tail genesis caps aligned twoSlots positive
      electra crossing early entered window))

/-- From Electra, the validators scheduled to activate at the end of a run fit the window.

Each was scheduled at the start, or the run gave it its activation epoch.

The run ends before the upgrade to PQ, and by epoch `high + 1`. -/
private theorem scheduledActivationCount_le_windowActivations {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (electra : .pectra ≤ x.fork) (gloas : Bool) (flag : gloas = false → u.fork < .glamsterdam)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1) :
    scheduledActivationCount u ≤
      windowActivationsWith preset config gloas (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  have laterEpoch := currentEpoch_le_of_chainSteps head.chainSteps
  have later := UInt64.le_iff_toNat_le.mp laterEpoch
  have new := unassigned_assignment_count shared genesis head caps aligned electra gloas flag
    (fun late => absurd late (Nat.not_le_of_lt early)) positive
  -- Before PQ, every validator at `u` activates no later than it exits.
  have order := (shared.append head).activationExitOrder genesis early
  have kept := head.activationKept
  -- Each key scheduled at `u` was scheduled at `x`, or the run assigned it.
  have split : scheduledActivationCount u ≤ scheduledActivationCount x +
      ((Finset.range u.state.validators.data.size).filter fun i =>
        (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH ∧
          (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
            FAR_FUTURE_EPOCH ∧
          ((u.state.validators.data[i]?).all fun v =>
            decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true).card := by
    rw [scheduledActivationCount, scheduledActivationCount, countP_eq_card_positions,
      countP_eq_card_positions, Array.length_toList, Array.length_toList]
    refine (Finset.card_le_card fun i member => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨inside, chosen⟩ := Finset.mem_filter.mp member
    obtain ⟨v, found⟩ : ∃ v, u.state.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (by simpa using inside)⟩
    simp only [Array.getElem?_toList, found, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at chosen
    have assignedNew : (x.state.validators.data[i]?.map (·.activationEpoch)).getD
        FAR_FUTURE_EPOCH = FAR_FUTURE_EPOCH →
        i ∈ ((Finset.range u.state.validators.data.size).filter fun i =>
          (x.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH =
            FAR_FUTURE_EPOCH ∧
          (u.state.validators.data[i]?.map (·.activationEpoch)).getD FAR_FUTURE_EPOCH ≠
            FAR_FUTURE_EPOCH ∧
          ((u.state.validators.data[i]?).all fun v =>
            decide (v.activationEpoch ≤ v.exitEpoch) || v.slashed) = true) := fun unassigned =>
      Finset.mem_filter.mpr ⟨inside, unassigned, by simpa [found] using chosen.2,
        by simp [found, order v (Array.mem_of_getElem? found)]⟩
    cases old : x.state.validators.data[i]? with
    | none => exact Finset.mem_union_right _ (assignedNew (by simp [old]))
    | some w =>
      by_cases pending : w.activationEpoch = FAR_FUTURE_EPOCH
      · exact Finset.mem_union_right _ (assignedNew (by simp [old, pending]))
      · -- An assigned key keeps its activation epoch, so it was scheduled at `x` too.
        obtain ⟨v', found', same⟩ := kept.validators i w old
        obtain rfl : v' = v := Option.some.inj (found'.symm.trans found)
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by simpa using (Array.getElem?_eq_some_iff.mp old).1), ?_⟩)
        simp only [Array.getElem?_toList, old, Option.any_some, Bool.and_eq_true,
          decide_eq_true_eq, bne_iff_ne, ne_eq]
        rw [← same pending]
        exact ⟨UInt64.lt_of_le_of_lt laterEpoch chosen.1, chosen.2⟩
  -- The epochs of the run fit the window of the bound.
  have epochs : (getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat + 1 ≤
      driftHorizon x high + 2 := by
    unfold driftHorizon
    omega
  have funding := Nat.div_le_div_right (c := preset.MAX_EFFECTIVE_BALANCE.toNat)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (depositCapFor config gloas) epochs)
      (unassignedPreStake x + fundingCarry x))
  refine split.trans ?_
  -- From Electra, the activations of the window read the funding of the window.
  simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
  omega

/-- From Electra, the validators scheduled to activate at the PQ entry state fit the window.

Each was scheduled at `x`, or the window gave it its activation epoch.

So their number is at most the activations of the window from `x`. -/
theorem scheduledActivationCount_le_of_enterPq {g x s t : ForkedBeaconState preset}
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
    scheduledActivationCount t ≤
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  have counted := scheduledActivationCount_le_windowActivations (config := config.withoutPq)
    (shared.withoutPq twoSlots before) genesis.withoutPq
    ((tail.withoutPq twoSlots early).snoc (.slot slot)) caps aligned electra true
    (fun off => absurd off (by decide))
    positive (show Fork.hegota < .pq by decide) (high := high)
    (by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window)
  -- The windows read the same deposit cap with and without PQ.
  have same : windowActivationsWith preset config.withoutPq true (referenceCount x)
      (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 =
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 := by
    simp only [windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    rfl
  -- The upgrade to PQ keeps the scheduled activations.
  rw [scheduledActivationCount_upgradeToPq upgraded]
  exact counted.trans (le_of_eq same)

/-- Within the bands of hysteresis, the slack is at most the downward band per active validator.

The registry and the balances must have the same length. -/
theorem startSlack_le_of_hysteresis (x : ForkedBeaconState preset)
    -- The effective balances at `x` are within the bands of hysteresis.
    (bands : Hysteresis x.state)
    -- The registry and the balances have the same length.
    (matched : x.state.balances.data.size = x.state.validators.data.size) :
    startSlack x ≤ activeCount x.state * preset.downwardBand := by
  -- Each active validator has a balance, so its term is at most the downward band.
  have each : ∀ term ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      (fun i => effectiveAt x i.toNat - actualBalanceAt x i.toNat), term ≤ preset.downwardBand := by
    intro term member
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
    cases found : x.state.validators.data[i.toNat]? with
    | none => simp [effectiveAt, found]
    | some v =>
      obtain ⟨b, read⟩ : ∃ b, x.state.balances.data[i.toNat]? = some b :=
        ⟨_, Array.getElem?_eq_getElem
          (by rw [matched]; exact (Array.getElem?_eq_some_iff.mp found).1)⟩
      have down := bands.down _ v b found read
      simp only [effectiveAt, actualBalanceAt, found, read, Option.map_some, Option.getD_some]
      omega
  simpa [startSlack, activeCount] using List.sum_le_length_nsmul _ _ each

/-- Within the bands of hysteresis, the capped excess is at most the upward band per active key. -/
theorem initialCappedExcess_le_of_hysteresis (x : ForkedBeaconState preset)
    -- The effective balances at `x` are within the bands of hysteresis.
    (bands : Hysteresis x.state) :
    initialCappedExcess x ≤ activeCount x.state * preset.upwardBand := by
  -- Below its cap a key has its balance within the upward band, and at its cap no excess.
  have each : ∀ term ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      (fun i => Internal.potential x i.toNat - effectiveAt x i.toNat),
      term ≤ preset.upwardBand := by
    intro term member
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
    cases found : x.state.validators.data[i.toNat]? with
    | none => simp [Internal.potential, found]
    | some v =>
      cases read : x.state.balances.data[i.toNat]? with
      | none =>
        -- With no balance the capped value is the effective balance.
        simp [Internal.potential, effectiveAt, actualBalanceAt, found, read]
      | some b =>
      simp only [Internal.potential, effectiveAt, actualBalanceAt, found, read, Option.map_some,
        Option.getD_some]
      by_cases below : v.effectiveBalance < withdrawalMaxEffectiveBalance preset x.fork v
      · have up := bands.up _ v b found read below
        omega
      · have atCap := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp below)
        omega
  simpa [initialCappedExcess, activeCount] using List.sum_le_length_nsmul _ _ each

/-- The PQ entry state is within the bands of hysteresis, with as many balances as keys.

It is at the first slot of an epoch, since the upgrade to PQ is due there. -/
private theorem hysteresis_of_enterPq {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (activation : ActivationWithinMaxEffective preset)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) :
    Hysteresis t.state ∧ t.state.balances.data.size = t.state.validators.data.size := by
  -- The slot that enters PQ ends at the first slot of an epoch, since an upgrade is due there.
  have first : t.state.slot % preset.SLOTS_PER_EPOCH = 0 := by
    obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp crossing
    rw [processUpgrades_slot upgraded]
    by_contra inside
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first inside)] at upgraded
    obtain rfl := Except.ok.inj upgraded
    exact absurd entered (Nat.not_le_of_lt early)
  exact ⟨hysteresis_of_run_slot genesis bands caps activation run crossing first,
    (run_justified_separated (run.snoc (.slot crossing)) genesis).1.balancesMatch⟩

/-- From Electra, the slack at the PQ entry state is at most a downward band per key of a bound.

The PQ entry state is at the first slot of an epoch, so its effective balances are within the bands.

The bound is the keys active at `x` plus the activations of the window from `x`.

The window takes the churns of Gloas.

The preset has one increment within the upward band.

Its activation balance is within its largest effective balance before Electra. -/
theorem startSlack_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    startSlack t ≤ (referenceCount x +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0) *
      preset.downwardBand := by
  obtain ⟨bands, matched⟩ := hysteresis_of_enterPq (shared.append tail) genesis caps bands
    activation crossing early entered
  -- The active count at `t` is at most the active count plus the scheduled activations.
  have count := (Nat.le_add_right _ _).trans (activeCount_add_scheduled_le_of_enterPq shared tail
    genesis caps aligned twoSlots positive electra crossing early entered window)
  exact (startSlack_le_of_hysteresis t bands matched).trans (Nat.mul_le_mul_right _ count)

/-- From Electra, the capped excess at the PQ entry state is at most an upward band per key.

The keys are those active at `x` or activated in the window through `high + 1`. -/
theorem initialCappedExcess_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    initialCappedExcess t ≤ (referenceCount x +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
        (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0) *
      preset.upwardBand := by
  obtain ⟨bands, -⟩ := hysteresis_of_enterPq (shared.append tail) genesis caps bands
    activation crossing early entered
  -- The active count at `t` is at most the active count plus the scheduled activations.
  have count := (Nat.le_add_right _ _).trans (activeCount_add_scheduled_le_of_enterPq shared tail
    genesis caps aligned twoSlots positive electra crossing early entered window)
  exact (initialCappedExcess_le_of_hysteresis t bands).trans
    (Nat.mul_le_mul_right _ count)

/-- A count over a list of validators is a sum over its positions. -/
private theorem countP_eq_sum_range (vs : List Validator) (p : Validator → Bool) :
    vs.countP p = ∑ i ∈ Finset.range vs.length,
      (vs[i]?.map (fun v => if p v then 1 else 0)).getD 0 := by
  rw [← funding_sum_zipIdx vs (fun v _ => if p v then 1 else 0)]
  have same : vs.zipIdx.map (fun (v, _) => if p v then 1 else 0) =
      (vs.zipIdx.map Prod.fst).map (fun v => if p v then 1 else 0) := by
    rw [List.map_map]
    rfl
  rw [same, List.zipIdx_map_fst, List.countP_eq_length_filter]
  clear same
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    by_cases h : p v
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]
      omega
    · simp [h, ih]

/-- The stake of the validators neither active nor exited is at most two parts.

The first is the stake with no activation epoch.

The second is the largest cap for each validator scheduled to activate.

The state is reached from genesis, so each effective balance is within its cap. -/
theorem preActiveStake_le_of_run {g u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `u`, and the preset orders its caps.
    (shared : Run config checks g u) (genesis : Genesis config checks g) (caps : CapOrder preset) :
    preActiveStake u ≤
      unassignedPreStake u + preset.largestEffectiveBalance * scheduledActivationCount u := by
  let value := fun (v : Validator) (i : Nat) => max (effectiveAt u i)
    (min (actualBalanceAt u i) (withdrawalMaxEffectiveBalance preset u.fork v).toNat)
  unfold preActiveStake unassignedPreStake scheduledActivationCount
  rw [funding_sum_zipIdx _ (fun v i => if !isActiveValidator v (getCurrentEpoch u.state) &&
      decide (getCurrentEpoch u.state < v.exitEpoch) then value v i else 0),
    funding_sum_zipIdx _ (fun v i => if v.activationEpoch == FAR_FUTURE_EPOCH then value v i
      else 0),
    countP_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases found : u.state.validators.data.toList[i]? with
  | none => simp
  | some v =>
    have inArray : u.state.validators.data[i]? = some v := by simpa using found
    -- Each counted value is within the cap of its validator, so within the largest cap.
    have capped := UInt64.le_iff_toNat_le.mp
      (shared.effectiveBalance_capped genesis caps v (Array.mem_of_getElem? inArray))
    have effective : effectiveAt u i = v.effectiveBalance.toNat := by simp [effectiveAt, inArray]
    have largest := withdrawalMaxEffectiveBalance_le_largestEffectiveBalance preset u.fork v
    have bound : value v i ≤ preset.largestEffectiveBalance := by
      simp only [value]
      omega
    simp only [Option.map_some, Option.getD_some]
    -- A validator neither active nor exited has its activation ahead.
    by_cases waiting : (!isActiveValidator v (getCurrentEpoch u.state) &&
        decide (getCurrentEpoch u.state < v.exitEpoch)) = true
    · have ahead : getCurrentEpoch u.state < v.activationEpoch := by
        simp only [isActiveValidator, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, decide_eq_true_eq] at waiting
        rcases waiting with ⟨inactive | live, later⟩
        · exact UInt64.lt_iff_toNat_lt.mpr
            (Nat.lt_of_not_le fun h => inactive (UInt64.le_iff_toNat_le.mpr h))
        · exact absurd later live
      simp only [waiting, ↓reduceIte]
      by_cases unset : v.activationEpoch = FAR_FUTURE_EPOCH
      · simp only [unset, beq_self_eq_true, ↓reduceIte]
        omega
      · have counted : (decide (getCurrentEpoch u.state < v.activationEpoch) &&
            v.activationEpoch != FAR_FUTURE_EPOCH) = true := by
          simp [ahead, unset]
        simp only [counted, ↓reduceIte]
        omega
    · simp only [Bool.not_eq_true] at waiting
      simp only [waiting, Bool.false_eq_true, ↓reduceIte]
      omega

end EthLib.Consensus.DirectSafety
