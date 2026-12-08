module

public import EthLib.Consensus.Proofs.AccountablePq.IndexDrift
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.UpgradePq

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Drift by index across the upgrade to PQ

The upgrade keeps every effective balance, every slashed flag and the epoch.

A validator without a PQ registration exits by the fork epoch, and leaves the current active set.

From any state, the drift by index then grows by at most twice the stake of those exits.

The growth can be smaller: a validator activated at the fork epoch leaves the recent set.

It then counts less if it lies outside the reference set or weighs less at the start.

The stake of the exits is at most their stake at the start, plus the drift to the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An index is active in an epoch exactly when some position active in that epoch names it. -/
theorem mem_getActiveValidatorIndices_iff_isActiveAt {fork : Fork} {s : BeaconState preset fork}
    {epoch : Epoch} {i : ValidatorIndex} :
    i ∈ getActiveValidatorIndices s epoch ↔
      ∃ position, isActiveAt s epoch position = true ∧ position.toUInt64 = i := by
  constructor
  · intro member
    simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists] at member
    obtain ⟨v, position, found, active, named⟩ := member
    exact ⟨position, isActiveAt_eq_true_iff.mpr ⟨v, by simpa using found, active⟩, named⟩
  · rintro ⟨position, active, rfl⟩
    obtain ⟨v, found, isActive⟩ := isActiveAt_eq_true_iff.mp active
    simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists]
    exact ⟨v, position, by simpa using found, isActive, rfl⟩

open Classical in
/-- A drift by index grows by at most twice the stake of a set `E` from a state `p` to a state `a`.

Both states give every index the same weight and the same slashed flag.

Each index recent at `a` is recent at `p`, and each recent index that `a` drops lies in `E`.

Each boundary index of `a` that is active at the current epoch of `p` lies in `E`. -/
theorem indexDriftOn_le_of_shrink (reference : Finset ValidatorIndex)
    (x : ForkedBeaconState preset) {p a : ForkedBeaconState preset} (E : Finset ValidatorIndex)
    (weight : indexWeight a.state = indexWeight p.state)
    (slashed : SlashedIndex a.state = SlashedIndex p.state)
    (recent : recentIndices a.state ⊆ recentIndices p.state)
    (dropped : recentIndices p.state \ recentIndices a.state ⊆ E)
    (boundary : ∀ i ∈ recentIndices a.state, i ∉ getActiveValidatorIndices a.state
      (getCurrentEpoch a.state) → i ∈ getActiveValidatorIndices p.state (getCurrentEpoch p.state) →
        i ∈ E) :
    indexDriftOn reference x a ≤
      indexDriftOn reference x p + 2 * Models.stake (indexWeight p.state) E := by
  unfold indexDriftOn indexBoundaryStake
  rw [weight, slashed]
  set w := indexWeight p.state
  set wx := indexWeight x.state
  set Ra := recentIndices a.state
  set Rp := recentIndices p.state
  set Ca := (getActiveValidatorIndices a.state (getCurrentEpoch a.state)).toFinset
  set Cp := (getActiveValidatorIndices p.state (getCurrentEpoch p.state)).toFinset
  -- An index of `E` that `a` keeps recent counts in the boundary, one that it drops in the loss.
  have pointLoss : ∀ i ∈ reference.filter (¬ SlashedIndex p.state ·),
      wx i - Models.supported Ra w i ≤ (wx i - Models.supported Rp w i) +
        Models.supported (E \ Ra) w i := by
    intro i _
    unfold Models.supported
    by_cases inA : i ∈ Ra
    · simp only [inA, recent inA, ite_true, Finset.mem_sdiff, not_true, and_false, ite_false]
      omega
    · by_cases inP : i ∈ Rp
      · have inE : i ∈ E \ Ra :=
          Finset.mem_sdiff.mpr ⟨dropped (Finset.mem_sdiff.mpr ⟨inP, inA⟩), inA⟩
        simp only [inA, inP, inE, ite_true, ite_false]
        omega
      · simp only [inA, inP, ite_false]
        omega
  have loss : (∑ i ∈ reference.filter (¬ SlashedIndex p.state ·), (wx i - Models.supported Ra w i))
      ≤ (∑ i ∈ reference.filter (¬ SlashedIndex p.state ·), (wx i - Models.supported Rp w i)) +
        Models.stake w (E \ Ra) := by
    refine le_trans (Finset.sum_le_sum pointLoss) ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add_left ?_ _
    unfold Models.supported Models.stake
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ => Nat.zero_le _
  have gain : (∑ i ∈ Ra, (w i - Models.supported reference wx i)) ≤
      ∑ i ∈ Rp, (w i - Models.supported reference wx i) :=
    Finset.sum_le_sum_of_subset_of_nonneg recent fun _ _ _ => Nat.zero_le _
  -- The boundary of `a` lies in that of `p` and in the indices of `E` that `a` keeps recent.
  have bound : Models.stake w (Ra \ Ca) ≤ Models.stake w (Rp \ Cp) + Models.stake w (E ∩ Ra) := by
    have inside : Ra \ Ca ⊆ (Rp \ Cp) ∪ (E ∩ Ra) := by
      intro i member
      obtain ⟨inA, notCurrent⟩ := Finset.mem_sdiff.mp member
      by_cases current : i ∈ Cp
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨boundary i inA
          (fun c => notCurrent (List.mem_toFinset.mpr c)) (List.mem_toFinset.mp current), inA⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨recent inA, current⟩)
    refine (Models.stake_mono inside).trans ?_
    unfold Models.stake
    have := Finset.sum_union_inter (s₁ := Rp \ Cp) (s₂ := E ∩ Ra) (f := w)
    omega
  have split : Models.stake w (E ∩ Ra) + Models.stake w (E \ Ra) = Models.stake w E :=
    Finset.sum_inter_add_sum_sdiff _ _ _
  omega

/-- A PQ registration of a Heze state names the index.

A registration of a legacy key is dropped, so it does not count. -/
def PqRegistered (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  (getValidatorPqRegistrations pre).any (·.validatorIndex == i) = true

open Classical in
/-- The unslashed stake of a Heze state that the upgrade to PQ makes exit at once.

It is the stake of the unslashed validators active at the current epoch without a PQ registration.
-/
noncomputable def upgradeExitStake (pre : BeaconState preset .hegota) : Nat :=
  Models.stake (indexWeight pre) ((unslashedIndices pre).filter (¬ PqRegistered pre ·))

/-- After the upgrade to PQ, an index is active in an epoch exactly as the rule below says.

It was active before, and the epoch is before the fork epoch or a PQ registration names it. -/
private theorem upgradeToPq_mem_active {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    (epoch : Epoch) (i : ValidatorIndex) :
    i ∈ getActiveValidatorIndices after epoch ↔ i ∈ getActiveValidatorIndices pre epoch ∧
      (epoch < getCurrentEpoch pre ∨ PqRegistered pre i) := by
  simp only [mem_getActiveValidatorIndices_iff_isActiveAt, upgradeToPq_isActiveAt computed,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨position, ⟨active, cond⟩, rfl⟩
    exact ⟨⟨position, active, rfl⟩, cond⟩
  · rintro ⟨⟨position, active, rfl⟩, cond⟩
    exact ⟨position, ⟨active, cond⟩, rfl⟩

/-- The upgrade to PQ keeps the validator at each index up to its keys and exit epochs.

So it keeps the weight and the slashed flag of every index. -/
private theorem upgradeToPq_weight_slashed {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    indexWeight after = indexWeight pre ∧ SlashedIndex after = SlashedIndex pre := by
  have size := upgradeToPq_validators_size computed
  -- Each position holds a validator after it exactly when it held one before.
  have read : ∀ n : Nat, (after.validators.data[n]?).map (fun v => (v.effectiveBalance, v.slashed))
      = (pre.validators.data[n]?).map (fun v => (v.effectiveBalance, v.slashed)) := by
    intro n
    cases found : pre.validators.data[n]? with
    | none =>
      rw [Array.getElem?_eq_none (by have := Array.getElem?_eq_none_iff.mp found; omega)]
    | some v =>
      obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator computed found
      obtain ⟨sameSlashed, sameBalance, -⟩ := holds.kept
      simp [found', sameSlashed, sameBalance]
  refine ⟨funext fun i => ?_, funext fun i => propext ?_⟩
  · unfold indexWeight
    have key := congrArg (fun o => (o.map fun b => b.1.toNat).getD 0) (read i.toNat)
    simpa only [Option.map_map, Function.comp_def] using key
  · unfold SlashedIndex
    have key := read i.toNat
    constructor
    · rintro ⟨v, found, flag⟩
      rw [found] at key
      cases found' : pre.validators.data[i.toNat]? with
      | none => rw [found'] at key; cases key
      | some u =>
        rw [found'] at key
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at key
        exact ⟨u, rfl, key.2 ▸ flag⟩
    · rintro ⟨u, found, flag⟩
      rw [found] at key
      cases found' : after.validators.data[i.toNat]? with
      | none => rw [found'] at key; cases key
      | some v =>
        rw [found'] at key
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at key
        exact ⟨v, rfl, key.2.symm ▸ flag⟩

open Classical in
/-- From any state `x`, the upgrade to PQ grows the drift by index by at most twice its exits.

The exits are the unslashed active validators of the Heze state without a PQ registration.

Each one stays recent and joins the boundary, or leaves the recent set for the loss.

Outside the reference set, leaving only removes its gain. -/
theorem indexDriftOn_upgradeToPq_le {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    (reference : Finset ValidatorIndex) (x : ForkedBeaconState preset) :
    indexDriftOn reference x ⟨.pq, after⟩ ≤
      indexDriftOn reference x ⟨.hegota, pre⟩ + 2 * upgradeExitStake pre := by
  obtain ⟨weight, slashed⟩ := upgradeToPq_weight_slashed computed
  have epoch : getCurrentEpoch after = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeToPq computed).slot]
  have previous : getPreviousEpoch after = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, epoch]
  have active := upgradeToPq_mem_active computed
  -- An index active at the current epoch before and not after has no PQ registration.
  have exits : ∀ i, i ∈ getActiveValidatorIndices pre (getCurrentEpoch pre) →
      i ∉ getActiveValidatorIndices after (getCurrentEpoch after) → ¬ SlashedIndex pre i →
        i ∈ (unslashedIndices pre).filter (¬ PqRegistered pre ·) := by
    intro i current gone fresh
    have unregistered : ¬ PqRegistered pre i := fun registered =>
      gone (epoch ▸ (active _ i).mpr ⟨current, .inr registered⟩)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr current, ?_⟩, unregistered⟩
    have small := lt_size_of_mem_getActiveValidatorIndices current
    refine ⟨_, Array.getElem?_eq_getElem small, ?_⟩
    cases flag : (pre.validators.data[i.toNat]'small).slashed
    · rfl
    · exact absurd ⟨_, Array.getElem?_eq_getElem small, flag⟩ fresh
  -- An index active after the upgrade was active before it.
  have shrinks : ∀ e i, i ∈ getActiveValidatorIndices after e →
      i ∈ getActiveValidatorIndices pre e := fun e i member => ((active e i).mp member).1
  have recent : recentIndices after ⊆ recentIndices pre := by
    intro i member
    obtain ⟨either, fresh⟩ := Finset.mem_filter.mp member
    refine Finset.mem_filter.mpr ⟨?_, by rwa [slashed] at fresh⟩
    rcases Finset.mem_union.mp either with current | prev
    · exact Finset.mem_union_left _
        (List.mem_toFinset.mpr (epoch ▸ shrinks _ _ (List.mem_toFinset.mp current)))
    · exact Finset.mem_union_right _
        (List.mem_toFinset.mpr (previous ▸ shrinks _ _ (List.mem_toFinset.mp prev)))
  refine indexDriftOn_le_of_shrink reference x _ weight slashed recent ?_ ?_
  · -- A recent index that the upgrade drops was active at the current epoch.
    intro i member
    obtain ⟨before, notAfter⟩ := Finset.mem_sdiff.mp member
    obtain ⟨either, fresh⟩ := Finset.mem_filter.mp before
    have freshAfter : ¬ SlashedIndex after i := by rwa [slashed]
    have notCurrent : i ∉ getActiveValidatorIndices after (getCurrentEpoch after) :=
      fun current => notAfter (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr current), freshAfter⟩)
    have notPrevious : i ∉ (getActiveValidatorIndices after (getPreviousEpoch after)).toFinset :=
      fun prev => notAfter (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ prev, freshAfter⟩)
    refine exits i (List.mem_toFinset.mp ?_) notCurrent fresh
    rcases Finset.mem_union.mp either with current | prev
    · exact current
    · -- Active at the previous epoch, it stays active there unless that epoch is the current one.
      by_cases early : getPreviousEpoch pre < getCurrentEpoch pre
      · exact absurd (List.mem_toFinset.mpr (previous ▸ (active _ i).mpr
          ⟨List.mem_toFinset.mp prev, .inl early⟩)) notPrevious
      · have same : getPreviousEpoch pre = getCurrentEpoch pre := by
          unfold getPreviousEpoch Uint64.saturatingSub at early ⊢
          split at early
          · rename_i big
            exact absurd (by
              rw [UInt64.lt_iff_toNat_lt] at big ⊢
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt big)]
              simp only [UInt64.toNat_one]
              omega) early
          · rename_i small
            rw [ite_eq_right_iff.mpr fun big => absurd big small]
            rw [UInt64.lt_iff_toNat_lt] at small early
            apply UInt64.toNat_inj.mp
            simp only [UInt64.toNat_zero, UInt64.toNat_one] at small early ⊢
            omega
        rw [same] at prev
        exact prev
  · -- A boundary index after the upgrade that was active before it exits now.
    intro i recentAfter notCurrent current
    exact exits i current notCurrent
      (by simpa only [slashed] using (Finset.mem_filter.mp recentAfter).2)

open Classical in
/-- The stake at `y` of recent indices is at most their stake at `x` inside the reference set.

The drift from `x` to `y` is added, since its gain counts every weight gained since `x`. -/
theorem stake_le_indexDriftOn (reference : Finset ValidatorIndex) (x y : ForkedBeaconState preset)
    {S : Finset ValidatorIndex} (recent : S ⊆ recentIndices y.state) :
    Models.stake (indexWeight y.state) S ≤
      Models.stake (indexWeight x.state) (S ∩ reference) + indexDriftOn reference x y := by
  have split : Models.stake (indexWeight y.state) S ≤
      (∑ i ∈ S, Models.supported reference (indexWeight x.state) i) +
        ∑ i ∈ S, (indexWeight y.state i -
          Models.supported reference (indexWeight x.state) i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  have inside : (∑ i ∈ S, Models.supported reference (indexWeight x.state) i) =
      Models.stake (indexWeight x.state) (S ∩ reference) := by
    unfold Models.supported Models.stake
    rw [Finset.sum_ite_mem]
  have gain : (∑ i ∈ S, (indexWeight y.state i -
      Models.supported reference (indexWeight x.state) i)) ≤
      ∑ i ∈ recentIndices y.state, (indexWeight y.state i -
        Models.supported reference (indexWeight x.state) i) :=
    Finset.sum_le_sum_of_subset_of_nonneg recent fun _ _ _ => Nat.zero_le _
  unfold indexDriftOn
  omega

open Classical in
/-- The exits of the upgrade weigh at most their stake at `x` inside the reference set, plus drift.

The drift is from `x` to the Heze state that the upgrade reads. -/
theorem upgradeExitStake_le (pre : BeaconState preset .hegota) (reference : Finset ValidatorIndex)
    (x : ForkedBeaconState preset) :
    upgradeExitStake pre ≤
      Models.stake (indexWeight x.state)
          (((unslashedIndices pre).filter (¬ PqRegistered pre ·)) ∩ reference) +
        indexDriftOn reference x ⟨.hegota, pre⟩ :=
  stake_le_indexDriftOn reference x ⟨.hegota, pre⟩
    ((Finset.filter_subset _ _).trans (unslashedIndices_subset_recentIndices pre))

/-- A slot that enters PQ ends with the upgrade to PQ of a Heze state.

The upgrades due before PQ lead to that state from the state after the slot, one after another.
-/
theorem advanceSlotAcross_upgradeToPq {s t : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks s = .ok t) (before : s.fork < .pq)
    (entered : .pq ≤ t.fork) :
    ∃ advanced, advanceSlot config checks s.state = .ok advanced ∧
      ∃ pre : BeaconState preset .hegota, ∃ post : BeaconState preset .pq,
        Relation.ReflTransGen (fun u v => ∃ h, upgradeNext config checks u = .ok ⟨v, h⟩)
            ⟨s.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
          upgradeToPq config pre = .ok post ∧ t = ⟨.pq, post⟩ := by
  obtain ⟨advanced, slotted, upgrades⟩ := bind_ok_iff.mp ok
  refine ⟨advanced, slotted, ?_⟩
  -- Each state of the upgrades is before PQ and reached by them, or the upgrade to PQ of one.
  have reached := processUpgrades_induction (config := config) (checks := checks)
    (forked := ⟨s.fork, advanced⟩)
    (property := fun u => (u.fork < .pq ∧ Relation.ReflTransGen
        (fun u v => ∃ h, upgradeNext config checks u = .ok ⟨v, h⟩) ⟨s.fork, advanced⟩ u) ∨
      ∃ pre : BeaconState preset .hegota, ∃ post : BeaconState preset .pq,
        Relation.ReflTransGen (fun u v => ∃ h, upgradeNext config checks u = .ok ⟨v, h⟩)
            ⟨s.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
          upgradeToPq config pre = .ok post ∧ u = ⟨.pq, post⟩)
    (fun {pre} {post} holds computed => by
      rcases holds with ⟨early, path⟩ | ⟨_, _, _, _, rfl⟩
      · by_cases later : post.val.fork < .pq
        · exact .inl ⟨later, path.tail ⟨post.property, computed⟩⟩
        obtain ⟨fork, state⟩ := pre
        cases fork
        case hegota =>
          simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
          obtain ⟨_, upgraded, rfl⟩ := computed
          exact .inr ⟨state, _, path, upgraded, rfl⟩
        all_goals
          simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
            throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
        all_goals
          obtain ⟨_, _, rfl⟩ := computed
          exact (later (by dsimp only; decide)).elim
      · simp only [upgradeNext, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at computed)
    (.inl ⟨before, .refl⟩) upgrades
  rcases reached with ⟨early, -⟩ | crossed
  · exact absurd entered (Nat.not_le_of_lt early)
  · exact crossed

end EthLib.Consensus.DirectSafety
