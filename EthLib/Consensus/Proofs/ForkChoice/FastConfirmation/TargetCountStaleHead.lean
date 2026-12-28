module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: exact fast-confirmation margins for stale heads

A pulled-up head state may activate validators whose activation epoch was unassigned at the head.

Adding that activation deficit to the active suffix committees yields the exact stake conditions.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Models.ForkChoice

set_option autoImplicit false

section
variable {p : Preset} {f : Fork} {c : Config} {s : Store p f} {h : Root}
  {H S : BeaconState p f} {t l k r : Slot}
  {Y Z : Std.TreeSet ValidatorIndex}

/-- Pulling up a held block state to the store epoch preserves registry lifecycle monotonicity. -/
private theorem registryLifecycle_of_pull {E : Epoch} (held : s.blockState h = .ok H)
    (pull : s.getPulledUpHeadState c h = .ok S)
    (epoch : s.getCurrentStoreEpoch c = .ok E) : RegistryLifecycle H S := by
  simp only [Store.getPulledUpHeadState, held, epoch, bind, Except.bind] at pull
  split at pull
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp pull
    exact relation_of_advanceSlots RegistryLifecycle RegistryLifecycle.refl
      RegistryLifecycle.trans (fun ok => registryLifecycle_advanceSlot ok)
      (processSlots_ok_iff.mp (mapError_ok_iff.mp step)).2
  · cases pull
    exact RegistryLifecycle.refl _

/-- Active validators with unassigned head activation are those missing from the head state. -/
private theorem activationDeficit_eq_sdiff (life : RegistryLifecycle H S)
    (small : S.RegistryWithinLimit) (E : Epoch) :
    let A := (getActiveValidatorIndices S E).toFinset
    A.filter (fun v => (activationEpochAt H v).toOption.getD FAR_FUTURE_EPOCH =
      FAR_FUTURE_EPOCH) = A \ (getActiveValidatorIndices H E).toFinset := by
  have hSmall : H.RegistryWithinLimit := Nat.le_trans life.size_le small
  have far (e : Epoch) : e ≤ FAR_FUTURE_EPOCH := by
    apply UInt64.le_iff_toNat_le.mpr
    have := e.toNat_lt
    change _ ≤ 2 ^ 64 - 1
    omega
  intro A
  ext v
  rw [Finset.mem_filter, Finset.mem_sdiff]
  refine and_congr_right fun mem => ?_
  rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable hSmall.indexable]
  obtain ⟨w, sw, active⟩ := (mem_getActiveValidatorIndices_of_indexable small.indexable).mp
    (List.mem_toFinset.mp mem)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  cases vh : H.validators.data[v.toNat]? with
  | none => simp [activationEpochAt, getValidator, vh, Except.map, Except.toOption]
  | some a =>
    obtain ⟨b, sb, keep⟩ := life.validators _ _ vh
    have eq := Option.some.inj (sw.symm.trans sb)
    subst b
    have bound : w.exitEpoch ≤ a.exitEpoch := by
      by_cases unset : a.exitEpoch = FAR_FUTURE_EPOCH
      · rw [unset]
        exact far _
      rw [keep.exitEpoch unset]
      exact UInt64.le_refl _
    have exit := UInt64.lt_of_lt_of_le active.2 bound
    by_cases un : a.activationEpoch = FAR_FUTURE_EPOCH
    · have neg := UInt64.not_le.mpr (UInt64.lt_of_lt_of_le exit (far _))
      simp [activationEpochAt, getValidator, vh, Except.map, Except.toOption,
        isActiveValidator, un, neg]
    · have live : a.activationEpoch ≤ E := (keep.activationEpoch un) ▸ active.1
      simp [activationEpochAt, getValidator, vh, Except.map, Except.toOption,
        isActiveValidator, un, live, exit]

/-- Every validator in a committee window inside one epoch is active in that epoch. -/
private theorem active_of_window {a b : Slot} {E : Epoch}
    (small : H.RegistryWithinLimit) (held : s.blockState h = .ok H)
    (read : s.getCommitteesBetweenSlots h a b = .ok Y)
    (lo : l ≤ a) (hi : b ≤ r)
    (left : computeEpochAtSlot p l = E) (right : computeEpochAtSlot p r = E) :
    ∀ v ∈ Y, v ∈ getActiveValidatorIndices H E := by
  intro v member
  obtain ⟨i, low, high, live⟩ :=
    active_at_slot_of_committeeWindow small.indexable held read v member
  have lower := epoch_le_of_slot_le (preset := p) l i
    (UInt64.le_iff_toNat_le.mp (UInt64.le_trans lo low))
  have upper := epoch_le_of_slot_le (preset := p) i r
    (UInt64.le_iff_toNat_le.mp (UInt64.le_trans high hi))
  rw [left] at lower
  rw [right] at upper
  have same : computeEpochAtSlot p i = E := UInt64.toNat_inj.mp (Nat.le_antisymm upper lower)
  rw [same] at live
  exact mem_getActiveValidatorIndices_of_isActiveAt live

/-- Prefix and suffix committee windows partition the active validators of the head state. -/
private theorem epochWindows
    -- The head registry fits its index limit.
    (small : H.RegistryWithinLimit)
    -- The store holds the head state.
    (held : s.blockState h = .ok H)
    -- The committee parameters fit.
    (fit : c.CommitteeWindowsFit p)
    -- The store clock supplies the current slot.
    (slot : s.getCurrentSlot c = .ok t)
    -- The prefix starts at the epoch boundary.
    (start : computeStartSlotAtEpoch p (computeEpochAtSlot p t) = .ok l)
    -- The predecessor of the current slot fits.
    (prev : subChecked t 1 = .ok k)
    -- The last slot of the epoch is `r`.
    (endNat : r.toNat + 1 = l.toNat + p.SLOTS_PER_EPOCH.toNat)
    -- The slot just past the epoch fits in 64 bits.
    (room : l.toNat + p.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- Prefix and suffix committee reads succeed, partition active indices, and are disjoint.
    ∃ Y Z, s.getCommitteesBetweenSlots h l k = .ok Y ∧
      s.getCommitteesBetweenSlots h t r = .ok Z ∧
      (getActiveValidatorIndices H (computeEpochAtSlot p t)).toFinset =
        (Y.toList ++ Z.toList).toFinset ∧ (∀ v ∈ Z, v ∉ Y) := by
  have pos : 0 < p.SLOTS_PER_EPOCH := UInt64.lt_iff_toNat_lt.mpr fit.positive
  have left := computeEpochAtSlot_computeStartSlotAtEpoch pos start
  have right := computeEpochAtSlot_of_add_one_eq start endNat
  have bounds := computeStartSlotAtEpoch_le_lt pos start
  have back := subChecked_ok_iff.mp prev
  simp only [UInt64.toNat_one] at back
  obtain ⟨Y, hy⟩ := Store.getCommitteesBetweenSlots_exists (first := l) (last := k)
    fit held small slot (UInt64.lt_iff_toNat_lt.mpr (by omega))
  obtain ⟨Z, hz⟩ := Store.getCommitteesBetweenSlots_exists_of_epoch_le
    (first := t) (last := r) fit held small slot (by omega) (by rw [right])
  have inY := active_of_window (r := r) small held hy (UInt64.le_refl l)
    (UInt64.le_iff_toNat_le.mpr (by omega)) left right
  have inZ := active_of_window (l := l) small held hz (UInt64.le_iff_toNat_le.mpr bounds.1)
    (UInt64.le_refl r) left right
  have committeeRoom : H.validators.data.size *
      (p.MAX_COMMITTEES_PER_SLOT.toNat + 1) * p.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)) fit.committees
  have part := fun {v} => Store.not_mem_iff_mem_getCommitteesBetweenSlots_of_active (v := v)
    held committeeRoom start prev endNat hy hz
  refine ⟨Y, Z, hy, hz, ?_, fun v member => (part (inZ v member)).mpr member⟩
  ext v
  simp only [List.mem_toFinset, List.mem_append, Std.TreeSet.mem_toList]
  constructor
  · intro live
    exact or_iff_not_imp_left.mpr (part live).mp
  · exact Or.rec (inY v) (inZ v)

/-- The active prefix and the suffix plus deficit partition the pulled state's active set. -/
private theorem activePartition {E : Epoch} {D : Finset ValidatorIndex}
    -- The pulled registry fits its index limit.
    (small : S.RegistryWithinLimit)
    -- The pulled state is at epoch `E`.
    (epoch : getCurrentEpoch S = E)
    -- The deficit holds active validators outside both windows.
    (missing : D = (getActiveValidatorIndices S E).toFinset \ (Y.toList ++ Z.toList).toFinset)
    -- The prefix and suffix windows are disjoint.
    (sep : ∀ v ∈ Z, v ∉ Y) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)] :
    -- Restrict both windows to the validators active in the pulled state.
    let A := (getActiveValidatorIndices S E).toFinset
    let U := ((unslashedActiveBalances S).map Prod.fst).toFinset
    let R := (A ∩ Z.toList.toFinset) ∪ D
    -- Both stake tests use the same partition restricted to their own eligible indices.
    A \ R = Store.activeMembers S Y ∧
    {v ∈ U | v ∉ Y ∧ v ∈ J} = (R ∩ U).filter (· ∈ J) := by
  intro A U R
  have outside (v : ValidatorIndex) : v ∈ R ↔ v ∈ A ∧ v ∉ Y := by
    simp only [R, missing, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_append, Std.TreeSet.mem_toList, A]
    by_cases later : v ∈ Z
    · simp [later, sep v later]
    · simp [later]
  constructor
  · ext v
    rw [Finset.mem_sdiff, outside, Store.mem_activeMembers, epoch,
      ← mem_getActiveValidatorIndices_of_indexable small.indexable]
    simp only [A, List.mem_toFinset]
    tauto
  · ext v
    simp only [Finset.mem_filter, Finset.mem_inter, outside]
    have subset : v ∈ U → v ∈ A := fun m => List.mem_toFinset.mpr (epoch ▸
      mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances (List.mem_toFinset.mp m))
    tauto

/-- Filtering a committee set by activity in the pulled state yields its active members. -/
private theorem filter_activeMembers (inside : ∀ v ∈ Y, ∃ a, validatorAt S v = .ok a) :
    ∃ xs, Y.toList.filterM (fun v => do
      return isActiveValidator (← validatorAt S v) (getCurrentEpoch S)) = .ok xs ∧
      xs.toFinset = Store.activeMembers S Y := by
  obtain ⟨xs, filt⟩ := filterM_exists_ok (list := Y.toList) (test := fun v => do
    return isActiveValidator (← validatorAt S v) (getCurrentEpoch S)) (fun v mem => by
      obtain ⟨a, found⟩ := inside v (Std.TreeSet.mem_toList.mp mem)
      exact ⟨isActiveValidator a (getCurrentEpoch S), by simp [found]⟩)
  refine ⟨xs, filt, ?_⟩
  ext v
  rw [List.mem_toFinset, Store.mem_activeMembers]
  constructor
  · intro mem
    have live := passes_of_mem_filterM_ok filt mem
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at live
    obtain ⟨a, found, active⟩ := live
    exact ⟨Std.TreeSet.mem_toList.mp (mem_of_filterM_ok filt mem), a,
      validatorAt_ok_iff.mp found, active⟩
  · rintro ⟨mem, a, found, active⟩
    refine mem_filterM_ok_of_test filt (Std.TreeSet.mem_toList.mpr mem) ?_
    simp [validatorAt_ok_iff.mpr found, active]

/-- Prefix committee weight is zero at epoch start and otherwise floored by one increment. -/
private theorem prefixWeight {total : Gwei}
    -- The total active balance reads from `S`.
    (read : getTotalActiveBalance S = .ok total)
    -- The head supplies the prefix committee set `Y`.
    (hy : s.getCommitteesBetweenSlots h l k = .ok Y)
    -- Every prefix participant has a validator record in `S`.
    (inside : ∀ v ∈ Y, ∃ a, validatorAt S v = .ok a)
    -- The current slot lies in the epoch starting at `l`.
    (bounds : l.toNat ≤ t.toNat ∧ t.toNat < l.toNat + p.SLOTS_PER_EPOCH.toNat)
    -- The predecessor of the current slot fits.
    (prev : subChecked t 1 = .ok k)
    -- The next epoch start fits in 64 bits.
    (room : l.toNat + p.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The prefix weight succeeds and equals zero at epoch start or the floored stake otherwise.
    ∃ q, s.computeCommitteeWeightBetweenSlots h S l k = .ok q ∧
      q.toNat = if t = l then 0 else max p.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stake (fun v => balanceAt S v.toNat) (Store.activeMembers S Y)) := by
  have back := subChecked_ok_iff.mp prev
  simp only [UInt64.toNat_one] at back
  by_cases eq : t = l
  · have aligned := congrArg UInt64.toNat eq
    have empty : k < l := UInt64.lt_iff_toNat_lt.mpr (by omega)
    exact ⟨0, Store.computeCommitteeWeightBetweenSlots_of_gt empty, by simp [eq]⟩
  have different : t.toNat ≠ l.toNat := fun same => eq (UInt64.toNat_inj.mp same)
  have ordered : ¬ k < l := by
    rw [UInt64.lt_iff_toNat_lt]
    omega
  have cov : isFullValidatorSetCovered p l k = .ok false := by
    refine isFullValidatorSetCovered_eq_ok_false_iff.mpr ⟨room, by omega, ?_⟩
    rintro ⟨a, lo, hi⟩
    rw [Nat.succ_mul] at hi
    omega
  obtain ⟨xs, filt, same⟩ := filter_activeMembers inside
  obtain ⟨q, ok⟩ := getTotalBalance_exists_of_subset (indices := xs)
    (getTotalActiveBalance_ok read) (fun v mem => by
      have pass := List.mem_toFinset.mpr mem
      rw [same, Store.mem_activeMembers] at pass
      exact mem_getActiveValidatorIndices_of_isActiveAt (isActiveAt_eq_true_iff.mpr pass.2))
  refine ⟨q, ?_, by
    rw [ite_eq_right eq, ← same]
    exact (getTotalBalance_ok_iff_stake.mp ok).2.2⟩
  simp only [bind, Except.bind, pure, Except.pure] at filt
  simp only [Store.computeCommitteeWeightBetweenSlots, Store.computeCommitteeWeightAndMembers,
    ordered, ↓reduceIte, cov, bind, Except.bind, Bool.false_eq_true, hy, filt, ok,
    Except.mapError, pure, Except.pure]

/-- One tuple of successful reads makes the target-count margin test necessary and sufficient. -/
private theorem targetCountBounds_iff_of_reads {z : SignatureChecks} {a : BlockSources p f}
    {x : BeaconState p f} {b : BeaconBlock p f} {d : Assignment p} {τ : UInt64}
    {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    (e : Execution (honestForkChoice c z a x b d τ) J) {u : ValidatorIndex} {n : ℕ}
    {total q : Gwei}
    -- The head state pulls up to `S`.
    (pulled : ((e.world n).state u).getPulledUpHeadState c h = .ok S)
    -- The total active balance reads from `S`.
    (read : getTotalActiveBalance S = .ok total)
    -- The store clock supplies the current slot.
    (slot : ((e.world n).state u).getCurrentSlot c = .ok t)
    -- The prefix starts at the epoch boundary.
    (start : computeStartSlotAtEpoch p (computeEpochAtSlot p t) = .ok l)
    -- The prefix ends just before the current slot.
    (prev : subChecked t 1 = .ok k)
    -- The prefix weight reads from `S`.
    (qOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots h S l k = .ok q)
    -- The head supplies the prefix participants.
    (hy : ((e.world n).state u).getCommitteesBetweenSlots h l k = .ok Y) (m : Nat) :
    -- Use the effective balances in the pulled state.
    let w := fun v : ValidatorIndex => balanceAt S v.toNat
    let β := c.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
    -- Determinism makes checking this tuple necessary and sufficient.
    TargetCountBounds (e := e) m u n h ↔
      ByzantineStakeAtMost w (Store.activeMembers S Y) J β 100 ∧
      3 * ((total.toNat - q.toNat) / 100 * (100 - β)) + m ≤ 3 * stake w
        {v ∈ ((unslashedActiveBalances S).map Prod.fst).toFinset | v ∉ Y ∧ v ∈ J} := by
  intro w β
  constructor
  · exact fun hB => hB _ _ _ _ _ _ _ pulled read slot start prev qOk hy
  intro ok S' total' q' t' l' k' Y' pull' read' slot' start' prev' qOk' hy'
  cases Except.ok.inj (pulled.symm.trans pull')
  cases Except.ok.inj (read.symm.trans read')
  cases Except.ok.inj (slot.symm.trans slot')
  cases Except.ok.inj (start.symm.trans start')
  cases Except.ok.inj (prev.symm.trans prev')
  cases Except.ok.inj (qOk.symm.trans qOk')
  cases Except.ok.inj (hy.symm.trans hy')
  exact ok

end

/-- The activation deficit equals the active validators absent from the head state. -/
theorem activationDeficit_eq_sdiff_of_pulledUpHeadState
    {p : Preset} {f : Fork} {c : Config} {s : Store p f} {h : Root}
    {H S : BeaconState p f} {E : Epoch}
    -- The store holds the head state `H`.
    (held : s.blockState h = .ok H)
    -- Pulling up the head state yields `S`.
    (pull : s.getPulledUpHeadState c h = .ok S)
    -- The store clock is at epoch `E`.
    (epoch : s.getCurrentStoreEpoch c = .ok E)
    -- The pulled registry fits its index limit.
    (small : S.RegistryWithinLimit) :
    -- Active validators in `S` with unassigned activation in `H` are exactly `A \ active(H, E)`.
    let A := (getActiveValidatorIndices S E).toFinset
    A.filter (fun v => (activationEpochAt H v).toOption.getD FAR_FUTURE_EPOCH =
      FAR_FUTURE_EPOCH) = A \ (getActiveValidatorIndices H E).toFinset :=
  activationDeficit_eq_sdiff (registryLifecycle_of_pull held pull epoch) small E

/-- Adding the activation deficit to the active suffix gives the exact stale-head margin test. -/
theorem TargetCountBounds.iff_of_pulledUpHeadState
    {p : Preset} {f : Fork} {c : Config} {z : SignatureChecks} {a : BlockSources p f}
    {x : BeaconState p f} {b : BeaconBlock p f} {d : Assignment p} {τ : UInt64}
    {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]
    (e : Execution (honestForkChoice c z a x b d τ) J) {u : ValidatorIndex} {n : ℕ}
    {h : Root} {H S : BeaconState p f} {t : Slot} :
    -- Take the store of the caller at event `n`.
    let s := (e.world n).state u
    -- The store is forward-reachable and its committee parameters fit.
    Store.ForwardReachable c x b s → c.CommitteeWindowsFit p →
    -- The store holds the head state and pulls it up to `S`.
    s.blockState h = .ok H → s.getPulledUpHeadState c h = .ok S →
    -- The current slot has a predecessor and the pulled registry fits its limit.
    s.getCurrentSlot c = .ok t → 0 < t → S.RegistryWithinLimit →
    -- Compute the epoch start, active set, balances, and thresholds.
    let E := computeEpochAtSlot p t
    let P := p.SLOTS_PER_EPOCH.toNat
    let L := E.toNat * P
    let A := (getActiveValidatorIndices S E).toFinset
    let w := fun v : ValidatorIndex => balanceAt S v.toNat
    let W := stake w
    let cap : ℕ := 2 ^ 64
    -- The next epoch boundary and total active stake fit in 64 bits.
    L + P < cap → W A < cap →
    let l := L.toUInt64
    let k := t - 1
    let C := s.getCommitteesBetweenSlots h
    let D := A.filter fun v => (activationEpochAt H v).toOption.getD FAR_FUTURE_EPOCH =
      FAR_FUTURE_EPOCH
    let U := ((unslashedActiveBalances S).map Prod.fst).toFinset
    let I := p.EFFECTIVE_BALANCE_INCREMENT.toNat
    let β := c.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
    let T := max I (W A)
    -- Prefix and suffix committee reads succeed and determine the exact margin test.
    ∃ Y Z, C l k = .ok Y ∧ C t (L + P - 1).toUInt64 = .ok Z ∧
      let R := (A ∩ Z.toList.toFinset) ∪ D
      let B := A \ R
      let Q := if t = l then 0 else max I (W B)
      ∀ m, TargetCountBounds (e := e) m u n h ↔
        ByzantineStakeAtMost w B J β 100 ∧
        3 * ((T - Q) / 100 * (100 - β)) + m ≤ 3 * W ((R ∩ U).filter (· ∈ J)) := by
  intro s forward fit held pull slot pos small E P L A w W cap room bounded l k C D U I β T
  have storeEpoch : s.getCurrentStoreEpoch c = .ok E := by
    simp [Store.getCurrentStoreEpoch, slot, E, bind, Except.bind, pure, Except.pure]
  have epoch : getCurrentEpoch S = E := forward.pulledUpHeadState_epoch fit.positive storeEpoch pull
  have life := registryLifecycle_of_pull held pull storeEpoch
  have hSmall : H.RegistryWithinLimit := Nat.le_trans life.size_le small
  have dH : D = A \ (getActiveValidatorIndices H E).toFinset :=
    activationDeficit_eq_sdiff life small E
  have plus : 0 < P := fit.positive
  have lNat : l.toNat = L := UInt64.toNat_ofNat_of_lt' (show L < cap by omega)
  have start : computeStartSlotAtEpoch p (computeEpochAtSlot p t) = .ok l :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨show L < cap by omega, lNat⟩
  have prev : subChecked t 1 = .ok k := by
    have one : (1 : UInt64).toNat ≤ t.toNat := by
      have low := UInt64.lt_iff_toNat_lt.mp pos
      simp only [UInt64.toNat_zero] at low
      rw [UInt64.toNat_one]
      omega
    exact subChecked_ok_iff.mpr ⟨one, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr one)⟩
  let r := (L + P - 1).toUInt64
  have endNat : r.toNat + 1 = l.toNat + P := by
    have hr : r.toNat = L + P - 1 := UInt64.toNat_ofNat_of_lt' (show L + P - 1 < cap by omega)
    omega
  have space : l.toNat + P < cap := by rwa [lNat]
  obtain ⟨Y, Z, hy, hz, unionEq, sep⟩ :=
    epochWindows hSmall held fit slot start prev endNat space
  have missed : D = A \ (Y.toList ++ Z.toList).toFinset := by
    rw [← unionEq]
    exact dH
  refine ⟨Y, Z, hy, hz, ?_⟩
  intro R B Q
  obtain ⟨members, honest⟩ := activePartition small epoch missed sep J
  have inside : ∀ v ∈ Y, ∃ a, validatorAt S v = .ok a := by
    intro v mem
    have active : v ∈ (getActiveValidatorIndices H E).toFinset := by
      rw [show (getActiveValidatorIndices H E).toFinset = _ from unionEq]
      exact List.mem_toFinset.mpr (List.mem_append.mpr (.inl (Std.TreeSet.mem_toList.mpr mem)))
    obtain ⟨a, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable hSmall.indexable).mp
      (List.mem_toFinset.mp active)
    obtain ⟨a', after, _⟩ := life.validators _ _ found
    exact ⟨a', validatorAt_ok_iff.mpr after⟩
  obtain ⟨total, read⟩ := getTotalActiveBalance_exists small (by
    rw [epoch]
    exact bounded)
  have totalNat : total.toNat = T := by
    have eq := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok read)).2.2
    rw [epoch] at eq
    exact eq
  have bounds := computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr fit.positive) start
  obtain ⟨q, qOk, qNat⟩ := prefixWeight read hy inside bounds prev space
  rw [← members] at qNat
  have qEq : q.toNat = Q := qNat
  intro m
  have iff := targetCountBounds_iff_of_reads e pull read slot start prev qOk hy m
  dsimp only at iff
  rw [← members, honest, totalNat, qEq] at iff
  exact iff

end EthLib.Consensus.Models.Network
