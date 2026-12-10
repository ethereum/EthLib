module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCohortFloor
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryCohortQueue
import EthLib.Serialization.Proofs.Ssz.Merkle.MultiproofPositions

/-!
# The growth room of the exit cohorts, through the PQ entry

A key already exiting at `x` keeps its growth room at `x`, plus twice its fall.

The falls of the window fit the loss budget.

A key whose exit the window sets has at least the floor of the exiting keys.

Per exit epoch, those keys number at most two plus the two churns over the floor.

Each adds at most the largest effective balance less twice the floor.

Take about 34 million ETH staked and a floor of 14.6 ETH.

On mainnet that is about 218,000 ETH per exit epoch.

The window enters only through the stake ceiling and the floor.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A left fold of `max` stays within a bound that its start and every entry meet. -/
private theorem foldl_max_le {l : List Nat} {start c : Nat} (first : start ≤ c)
    (each : ∀ a ∈ l, a ≤ c) : l.foldl max start ≤ c := by
  induction l generalizing start with
  | nil => exact first
  | cons a l ih =>
    exact ih (max_le first (each a List.mem_cons_self)) fun b member =>
      each b (List.mem_cons_of_mem _ member)

/-- A run without PQ charges the same departures, since a charge reads only the states. -/
theorem Run.departureCharges_withoutPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (early : y.fork < .pq) :
    (run.withoutPq twoSlots early).departureCharges = run.departureCharges := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [Run.withoutPq, Run.departureCharges, ih]
    rfl

/-- Whether the validator of a charge is unslashed and eligible at `t`. -/
private def selectedAt (t : ForkedBeaconState preset) (c : DepartureCharge) : Bool :=
  match t.state.validators.data[c.index]? with
  | none => false
  | some v => !v.slashed && decide (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)

/-- From genesis, a validator active at a state is eligible there. -/
private theorem eligible_of_active {g t : ForkedBeaconState preset} (run : Run config checks g t)
    (genesis : Genesis config checks g)
    (far : (getCurrentEpoch t.state).toNat < FAR_FUTURE_EPOCH.toNat)
    {i : Nat} {w : Validator} (found : t.state.validators.data[i]? = some w)
    (active : isActiveValidator w (getCurrentEpoch t.state) = true) :
    w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
  have valid := (run_justified_separated run genesis).1
  -- The finalized epoch is at most the current epoch.
  have finalized : t.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch t.state :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le _)))
  have eligible := run.eligibility_le_finalized genesis i w found
    (Consensus.Internal.assigned_of_active active)
  intro unset
  rw [unset] at eligible
  have bound := UInt64.le_iff_toNat_le.mp (UInt64.le_trans eligible finalized)
  omega

/-- Each selected charge of the branch to the Heze state is at least the floor.

The floor holds for the selected charges of the branch through the slot that enters PQ. -/
private theorem large_of_enterPq {x s t : ForkedBeaconState preset}
    (tail : Run config checks x s) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩)
    (upgraded : upgradeToPq config pre = .ok post) (same : t = ⟨.pq, post⟩) {floor : Nat}
    (charged : ∀ c ∈ (tail.snoc (.slot crossing)).departureCharges, ∀ v,
        t.state.validators.data[c.index]? = some v → v.slashed = false →
        v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH → floor ≤ c.amount) :
    ∀ c ∈ ((tail.withoutPq twoSlots early).snoc (.slot slot)).departureCharges,
      selectedAt t c = true → floor ≤ c.amount := by
  intro c member chosen
  obtain ⟨v, read, unslashed, eligible⟩ : ∃ v, t.state.validators.data[c.index]? = some v ∧
      v.slashed = false ∧ v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
    unfold selectedAt at chosen
    split at chosen
    · cases chosen
    · rename_i v found
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at chosen
      exact ⟨v, found, chosen⟩
  simp only [Run.departureCharges, Run.departureCharges_withoutPq, List.mem_append] at member
  rcases member with earlier | here
  · exact charged c (List.mem_append_left _ earlier) v read unslashed eligible
  · -- A charge of the slot without PQ is a charge of the slot that enters PQ, at its amount.
    unfold Step.departureCharges at here
    obtain ⟨⟨old, i⟩, mem, produced⟩ := List.mem_filterMap.mp here
    dsimp only at produced
    split at produced
    · cases produced
    · rename_i next located
      split at produced
      · rename_i flags
        simp only [Option.some.injEq] at produced
        subst produced
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at flags
        subst same
        obtain ⟨w, migrated, holds⟩ := upgradeToPq_validator upgraded located
        -- The upgrade only lowers the exit, so it stays assigned.
        have lowered := UInt64.le_iff_toNat_le.mp (migrated_facts holds).2.2.2.2.1
        have set : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
          intro unset
          have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
          have bound := next.exitEpoch.toNat_lt
          rw [unset, far] at lowered
          exact flags.2 (UInt64.toNat_inj.mp (by rw [far]; omega))
        refine charged ⟨i, w.exitEpoch.toNat, old.effectiveBalance.toNat⟩
          (List.mem_append_right _ ?_) v read unslashed eligible
        apply List.mem_filterMap.mpr
        refine ⟨(old, i), mem, ?_⟩
        simp [migrated, flags.1, set]
      · cases produced

/-- One exit cohort at the PQ entry state is bounded through the Heze state before it.

A key already exiting at `x` adds its growth room there and twice its fall, within its loss.

Any other key has a selected charge at that epoch, and adds at most the cap less twice the floor. -/
private theorem row_le {g x : ForkedBeaconState preset} {config' : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (shared : Run config checks g x) (head : Run config checks x ⟨.hegota, pre⟩)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (electra : .pectra ≤ x.fork) {high : Nat}
    (endEpoch : (getCurrentEpoch pre).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    (upgraded : upgradeToPq config' pre = .ok post)
    (selected : DepartureCharge → Bool) {floor : Nat}
    (large : ∀ (i : Nat) (w : Validator), post.validators.data[i]? = some w → w.slashed = false →
        isActiveValidator w (getCurrentEpoch post) = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH →
        (∀ u : Validator, x.state.validators.data[i]? = some u → u.exitEpoch = FAR_FUTURE_EPOCH) →
        floor ≤ w.effectiveBalance.toNat)
    (chosen : ∀ (i : Nat) (w : Validator), post.validators.data[i]? = some w →
        w.slashed = false → isActiveValidator w (getCurrentEpoch post) = true →
        ∀ c : DepartureCharge, c.index = i → selected c = true)
    (epoch : Nat) (within : epoch ≤ high + 3) :
    (post.validators.data.toList.map fun v =>
      if isActiveValidator v (getCurrentEpoch post) && !v.slashed &&
          decide (v.exitEpoch.toNat = epoch) then
        (withdrawalMaxEffectiveBalance preset .pq v).toNat - 2 * v.effectiveBalance.toNat
      else 0).sum ≤
      exitCohortGrowth x high + 2 * lossCorrection x events +
        (head.departureCharges.filter fun c => decide (c.epoch = epoch) && selected c).length *
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * floor) := by
  classical
  have indexable := (run_justified_separated shared genesis).1.registryIndexable
  have size := upgradeToPq_validators_size upgraded
  have epochPost := getCurrentEpoch_upgradeToPq upgraded
  have epochX := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  have earlyX : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps head.chainSteps) (show Fork.hegota < .pq by decide)
  have grows : x.state.validators.data.size ≤ pre.validators.data.size := head.validators_size_le
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  let bound := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * floor
  let charges := head.departureCharges.filter fun c => decide (c.epoch = epoch) && selected c
  let B := (charges.map (·.index)).toFinset
  let xTerm (v : Validator) : Nat :=
    if isActiveValidator v (getCurrentEpoch x.state) && !v.slashed &&
        decide (v.exitEpoch.toNat = epoch) then
      (withdrawalMaxEffectiveBalance preset x.fork v).toNat - 2 * v.effectiveBalance.toNat
    else 0
  let tTerm (v : Validator) : Nat :=
    if isActiveValidator v (getCurrentEpoch post) && !v.slashed &&
        decide (v.exitEpoch.toNat = epoch) then
      (withdrawalMaxEffectiveBalance preset .pq v).toNat - 2 * v.effectiveBalance.toNat
    else 0
  have termwise : ∀ i ∈ Finset.range post.validators.data.toList.length,
      (post.validators.data.toList[i]?.map tTerm).getD 0 ≤
        (x.state.validators.data.toList[i]?.map xTerm).getD 0 + 2 * lossAt x events i +
          if i ∈ B then bound else 0 := by
    intro i _
    cases read : post.validators.data.toList[i]? with
    | none => simp
    | some w =>
      have found : post.validators.data[i]? = some w := by
        simpa only [Array.getElem?_toList] using read
      simp only [Option.map_some, Option.getD_some, tTerm]
      split
      · rename_i picked
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at picked
        obtain ⟨⟨active, unslashed⟩, exitEq⟩ := picked
        have insidePre : i < pre.validators.data.size :=
          size ▸ (Array.getElem?_eq_some_iff.mp found).1
        have preFound := Array.getElem?_eq_getElem insidePre
        obtain ⟨m, mFound, holds⟩ := upgradeToPq_validator upgraded preFound
        obtain rfl : m = w := Option.some.inj (mFound.symm.trans found)
        obtain ⟨balance, flag, activation, credentials, -, -, kept⟩ := migrated_facts holds
        have activePre : isActiveValidator m (getCurrentEpoch pre) = true := epochPost ▸ active
        have exitSame := (kept activePre).1
        -- The upgrade keeps the cap, which reads the credentials.
        have capSame : (withdrawalMaxEffectiveBalance preset .pq m).toNat =
            (getMaxEffectiveBalance preset pre.validators.data[i]).toNat := by
          simp only [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .pq by decide,
            ↓reduceIte, getMaxEffectiveBalance, hasCompoundingWithdrawalCredential, credentials]
          rfl
        have activeV : isActiveValidator pre.validators.data[i] (getCurrentEpoch pre) = true := by
          unfold isActiveValidator at activePre ⊢
          rwa [activation, exitSame] at activePre
        have activeNat := activePre
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
          UInt64.lt_iff_toNat_lt] at activeNat
        generalize pre.validators.data[i] = v at *
        by_cases setX : ∃ u, x.state.validators.data[i]? = some u ∧ u.exitEpoch ≠ FAR_FUTURE_EPOCH
        · -- A key already exiting at `x` keeps its exit, and was active and unslashed there.
          obtain ⟨u, xFound, uSet⟩ := setX
          obtain ⟨later, laterFound, life⟩ :=
            (head.registryLifecycle (.of_lt_pq (show Fork.hegota < .pq by decide))).validators
              i u xFound
          obtain rfl : later = v := Option.some.inj (laterFound.symm.trans preFound)
          have exitU := life.exitEpoch uSet
          have activatedU := UInt64.le_iff_toNat_le.mp
            (shared.exit_activated genesis earlyX i u xFound uSet)
          have activeU : isActiveValidator u (getCurrentEpoch x.state) = true := by
            simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
              UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
            rw [← exitU, ← exitSame]
            have later : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch pre).toNat := epochX
            exact ⟨activatedU, by omega⟩
          have unslashedU : u.slashed = false := by
            cases slashedU : u.slashed with
            | false => rfl
            | true =>
              obtain ⟨w', found', slashed'⟩ := head.slashedPersistence i u xFound slashedU
              rw [Option.some.inj (found'.symm.trans preFound), ← flag, unslashed] at slashed'
              cases slashed'
          -- The key never gains compounding credentials, so its cap does not rise.
          obtain ⟨v', found', compounding⟩ := head.compounding_of_exit_assigned caps i u xFound uSet
          obtain rfl : v' = later := Option.some.inj (found'.symm.trans preFound)
          have capLe : (getMaxEffectiveBalance preset v').toNat ≤
              (withdrawalMaxEffectiveBalance preset x.fork u).toNat := by
            simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte, getMaxEffectiveBalance]
            by_cases compound : hasCompoundingWithdrawalCredential v' = true
            · simp only [compound, compounding compound, ↓reduceIte, Nat.le_refl]
            · simp only [compound, Bool.false_eq_true, ↓reduceIte]
              split
              · exact UInt64.le_iff_toNat_le.mp caps.compounding
              · exact Nat.le_refl _
          -- Its fall over the run is within its loss.
          have numeric := toNat_toUInt64_of_indexable indexable
            (Array.getElem?_eq_some_iff.mp xFound).1
          have fall := effectiveFall_le_keyLoss_any_fork shared head genesis caps aligned
            (.of_lt_pq (show Fork.hegota < .pq by decide)) high endEpoch replayed i.toUInt64 u v'
            (by rw [numeric]; exact xFound) (by rw [numeric]; exact preFound) activeU activeV
            (flag ▸ unslashed)
          rw [numeric] at fall
          have effX : effectiveAt x i = u.effectiveBalance.toNat := by simp [effectiveAt, xFound]
          have effPre : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState preset) i =
              v'.effectiveBalance.toNat := by simp [effectiveAt, preFound]
          have xAt : (x.state.validators.data.toList[i]?.map xTerm).getD 0 =
              (withdrawalMaxEffectiveBalance preset x.fork u).toNat -
                2 * u.effectiveBalance.toNat := by
            simp only [Array.getElem?_toList, xFound, Option.map_some, Option.getD_some, xTerm,
              activeU, unslashedU, Bool.not_false, Bool.true_and, ← exitU, ← exitSame, exitEq,
              decide_true, ↓reduceIte]
          have lossEq : lossAt x events i = keyLoss x i events := by
            simp [lossAt, xFound, activeU, unslashedU]
          rw [xAt, lossEq, capSame, balance]
          omega
        · -- Any other key is at least the floor, and its exit was charged at this epoch.
          have unsetX : ∀ u : Validator, x.state.validators.data[i]? = some u →
              u.exitEpoch = FAR_FUTURE_EPOCH := fun u xFound => by
            by_contra uSet
            exact setX ⟨u, xFound, uSet⟩
          have exitSet : m.exitEpoch ≠ FAR_FUTURE_EPOCH := by
            intro unset
            rw [unset, far] at exitEq
            omega
          have floorLe := large i m found unslashed active exitSet unsetX
          have capLe : (getMaxEffectiveBalance preset v).toNat ≤
              preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
            simp only [getMaxEffectiveBalance]
            split
            · exact Nat.le_refl _
            · exact UInt64.le_iff_toNat_le.mp caps.compounding
          have member : i ∈ B := by
            rcases exit_origin head (show Fork.hegota < .pq by decide) i v preFound
                (exitSame ▸ exitSet) with ⟨old, xFound, oldExit⟩ | ⟨c, cMember, index, cEpoch⟩
            · have same := oldExit.trans exitSame.symm
              rw [unsetX old xFound] at same
              exact absurd same.symm exitSet
            · refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr
                ⟨cMember, ?_⟩, index⟩)
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by rw [cEpoch, ← exitSame, exitEq],
                chosen i m found unslashed active c index⟩
          simp only [member, ↓reduceIte]
          rw [capSame, balance]
          rw [balance] at floorLe
          omega
      · exact Nat.zero_le _
  have xSum : ∑ i ∈ Finset.range post.validators.data.toList.length,
      (x.state.validators.data.toList[i]?.map xTerm).getD 0 ≤ exitCohortGrowth x high := by
    have zero : ∀ i ∈ Finset.range post.validators.data.toList.length,
        i ∉ Finset.range x.state.validators.data.toList.length →
          (x.state.validators.data.toList[i]?.map xTerm).getD 0 = 0 := by
      intro i _ outside
      rw [List.getElem?_eq_none (by simpa using outside)]
      rfl
    have shorter : x.state.validators.data.toList.length ≤
        post.validators.data.toList.length := by
      simp only [Array.length_toList, size]
      exact grows
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr shorter) zero, ← sum_map_eq_sum_range]
    unfold exitCohortGrowth
    apply Serialization.Ssz.member_le_foldl_max
    refine List.mem_map.mpr ⟨epoch, List.mem_range.mpr ?_, rfl⟩
    simp only [horizonEnd, driftHorizon]
    omega
  have bSum : ∑ i ∈ Finset.range post.validators.data.toList.length,
      (if i ∈ B then bound else 0) ≤ charges.length * bound := by
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans
      ((List.toFinset_card_le _).trans (List.length_map _).le))
  have lSum := lossAt_sum_le indexable events (Finset.range post.validators.data.toList.length)
  rw [sum_map_eq_sum_range]
  refine (Finset.sum_le_sum termwise).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have named : charges.length * bound =
      (head.departureCharges.filter fun c => decide (c.epoch = epoch) && selected c).length *
        (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * floor) := rfl
  omega

/-- From Electra, the growth room of the exit cohorts at the PQ entry state is bounded at `x`.

It is the growth room at `x`, twice the loss budget, and the keys whose exit the window sets.

Those keys number at most two plus both per-epoch queue bounds over the floor, per exit epoch. -/
theorem exitCohortGrowth_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and one increment is within the upward band.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high)
    -- The floor of the exiting keys is positive, within the two sync periods read at `x`.
    (positive : CohortFloorPositive config x high) :
    exitCohortGrowth t high ≤ exitCohortGrowth x high +
      2 * lossBudgetWith (config := config) true x high +
      (2 + (max (exitBalanceCarry x) (exitCapFor preset config true
              (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
            max (consolidationBalanceCarry x) (consolidationChurnFor preset config true
              (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))) /
          cohortFloor config x high) *
        (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * cohortFloor config x high) := by
  obtain ⟨charged, keys⟩ := cohortFloor_le_of_enterPq shared tail genesis parameters caps aligned
    twoSlots bands electra crossing early entered room window below guard
  have far : (getCurrentEpoch t.state).toNat < FAR_FUTURE_EPOCH.toNat := by omega
  have run := (shared.append tail).snoc (.slot crossing)
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  have large := large_of_enterPq tail twoSlots crossing early slot upgraded same charged
  subst same
  -- The branch to the Heze state, without PQ, is supported and replays its events.
  let sharedW := shared.withoutPq twoSlots
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)
  let head := (tail.withoutPq twoSlots early).snoc (.slot slot)
  obtain ⟨events, replayed⟩ := head.balanceEvents_ok_any_fork high
  have loss := lossCorrection_le_lossBudgetWith sharedW head supported twoSlots bands replayed
  rw [lossBudgetWith_withoutPq] at loss
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  have epochPost := getCurrentEpoch_upgradeToPq upgraded
  change (getCurrentEpoch post).toNat ≤ high + 1 at window
  have endEpoch : (getCurrentEpoch pre).toNat ≤ high + 1 := by rwa [epochPost] at window
  -- Each exit cohort at the PQ entry state meets the bound.
  generalize growth : exitCohortGrowth x high = G
  unfold exitCohortGrowth
  refine foldl_max_le (Nat.zero_le _) fun a member => ?_
  obtain ⟨epoch, inRange, rfl⟩ := List.mem_map.mp member
  have within : epoch ≤ high + 3 := by
    have bound := List.mem_range.mp inRange
    simp only [horizonEnd, driftHorizon] at bound
    omega
  have row := row_le sharedW head supported.1 caps aligned electra endEpoch below replayed upgraded
    (selectedAt ⟨.pq, post⟩) (floor := cohortFloor config x high) keys
    (fun i w found unslashed active c index => by
      have eligibleW := eligible_of_active run genesis far found active
      simp only [selectedAt, index]
      change (match post.validators.data[i]? with
        | none => false
        | some v => !v.slashed && decide (v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)) = true
      simp [found, unslashed, eligibleW])
    epoch within
  have count : (head.departureCharges.filter fun c =>
      decide (c.epoch = epoch) && selectedAt ⟨.pq, post⟩ c).length ≤
      2 + (max (exitBalanceCarry x) (exitCapFor preset config true
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
          max (consolidationBalanceCarry x) (consolidationChurnFor preset config true
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))) /
        cohortFloor config x high := by
    have bound := departureCharges_count_at_epoch_le sharedW head supported twoSlots electra
      (selectedAt ⟨.pq, post⟩) positive.2 large epoch
    rw [ceiling] at bound
    exact bound
  rw [growth] at row
  refine row.trans ?_
  have scaled := Nat.mul_le_mul_right
    (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2 * cohortFloor config x high) count
  omega

end EthLib.Consensus.DirectSafety
