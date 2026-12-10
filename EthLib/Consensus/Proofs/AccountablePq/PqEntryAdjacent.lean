module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed
public import EthLib.Consensus.Proofs.AccountablePq.UpgradeDrift

import all EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade

/-!
# The previous-only and adjacent exits at the PQ entry state

The PQ entry state is at the first slot of an epoch, after the slot that crosses into it.

A branch runs from a split state to the state before that slot.

A validator active only at the previous epoch there exits at its epoch.

Before the upgrade, its exit was set at the split state or charged by the branch.

The upgrade moves the exits of the validators that did not register to its epoch.

So the stake active only at the previous epoch is at most the bound of the scheduled exits.

It adds the slashed stake not yet withdrawable at the PQ entry state, and the moved stake.

The exits of two adjacent epochs of a window are those of the first epoch and those after it.

Those of the first epoch were active only at the previous epoch, or moved by the upgrade.

A moved validator active at the previous epoch is active only at that epoch after the upgrade.

So the bound adds only the fresh moved stake, of the moved validators not active at that epoch.

A validator that exits later is active there, so a scheduled exit, or neither active nor exited.

The moved stake is at most the unslashed active stake that did not register, plus two terms.

They are the slashed stake not yet withdrawable and the stake neither active nor exited.

All three are read before the upgrade, and they also bound the fresh moved stake.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The exits of the validators active only at the previous epoch -/

/-- The effective stake of the unslashed validators of `u` active only at its previous epoch. -/
private def previousOnlyUnslashedStake (u : ForkedBeaconState preset) : Nat :=
  (u.state.validators.data.toList.map fun w =>
    if isActiveValidator w (getPreviousEpoch u.state) &&
        !isActiveValidator w (getCurrentEpoch u.state) && !w.slashed then
      w.effectiveBalance.toNat else 0).sum

/-- The unslashed stake active only at the previous epoch at the end of a run is bounded.

The bound is the scheduled exits at the start, a rise, and the charges with an exit by `high + 3`.

The run starts at a state reached from genesis, and ends before PQ by epoch `high + 1`.

It ends in a later epoch than its start, and the window ends before the far future. -/
private theorem previousOnlyUnslashedStake_le_of_run {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    (later : (getCurrentEpoch x.state).toNat < (getCurrentEpoch u.state).toNat)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat) :
    previousOnlyUnslashedStake u ≤
      scheduledExitStake x (driftHorizon x high) +
        exitRiseAt head (getPreviousEpoch u.state) (high + 3) +
        ((head.departureCharges.filter fun c => c.epoch ≤ high + 3).map (·.amount)).sum := by
  classical
  have xEnd : (getCurrentEpoch x.state).toNat + driftHorizon x high + 1 = high + 3 := by
    unfold driftHorizon
    omega
  let charges := head.departureCharges.filter fun c =>
    decide (c.epoch ≤ high + 3) && unslashedActiveAt u (getPreviousEpoch u.state) c.index
  let indices := (charges.map (·.index)).toFinset
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices head).sublist (List.filter_sublist.map _)
  -- The effective balance at `u` of each position active at `x` with an exit in the window.
  let counted (i : Nat) : Nat :=
    (x.state.validators.data.toList[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ high + 3) &&
        unslashedActiveAt u (getPreviousEpoch u.state) i
      then effectiveAt u i else 0).getD 0
  -- The scheduled exits at `x` and their rise cover the positions counted at `x`.
  have start : ∑ i ∈ Finset.range x.state.validators.data.toList.length, counted i ≤
      scheduledExitStake x (driftHorizon x high) +
        (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
          if isActiveValidator v (getCurrentEpoch x.state) &&
              decide (v.exitEpoch.toNat ≤ high + 3) &&
              unslashedActiveAt u (getPreviousEpoch u.state) i then
            effectiveAt u i - v.effectiveBalance.toNat
          else 0).sum := by
    unfold scheduledExitStake
    rw [xEnd, sum_map_eq_sum_range, funding_sum_zipIdx _ fun v i =>
      if isActiveValidator v (getCurrentEpoch x.state) &&
          decide (v.exitEpoch.toNat ≤ high + 3) &&
          unslashedActiveAt u (getPreviousEpoch u.state) i then
        effectiveAt u i - v.effectiveBalance.toNat
      else 0, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [counted]
    cases x.state.validators.data.toList[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      cases unslashedActiveAt u (getPreviousEpoch u.state) i <;>
        simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
        split <;> omega
  -- The positions past the registry at `x` count nothing.
  have extend : ∑ i ∈ Finset.range x.state.validators.data.toList.length, counted i =
      ∑ i ∈ Finset.range u.state.validators.data.toList.length, counted i := by
    have grown := registryGrows_of_chainSteps head.chainSteps
    apply Finset.sum_subset fun i inside => by
      simp only [Finset.mem_range, Array.length_toList] at inside ⊢
      omega
    intro i _ outside
    have missing : x.state.validators.data.toList[i]? = none :=
      List.getElem?_eq_none (by simpa using outside)
    simp only [counted, missing, Option.map_none, Option.getD_none]
  -- Each charged effective balance is its charge plus its rise.
  have charged : ∑ i ∈ indices, effectiveAt u i ≤ (charges.map (·.amount)).sum +
      (charges.map fun c => effectiveAt u c.index - c.amount).sum := by
    rw [List.sum_toFinset _ unique, List.map_map, ← List.sum_map_add]
    apply List.sum_le_sum
    intro c _
    simp only [Function.comp_apply]
    omega
  -- Each validator counted at `u` exits at the epoch of `u`, set at `x` or charged by the run.
  have stake : previousOnlyUnslashedStake u ≤
      ∑ i ∈ Finset.range u.state.validators.data.toList.length, counted i +
        ∑ i ∈ indices, effectiveAt u i := by
    unfold previousOnlyUnslashedStake
    rw [sum_map_eq_sum_range]
    refine (Finset.sum_le_sum (g := fun i => counted i +
      (if i ∈ indices then effectiveAt u i else 0)) ?_).trans ?_
    · intro i _
      cases read : u.state.validators.data.toList[i]? with
      | none => exact Nat.zero_le _
      | some v =>
        have found : u.state.validators.data[i]? = some v := by
          simpa only [Array.getElem?_toList] using read
        simp only [Option.map_some, Option.getD_some]
        split
        · rename_i chosen
          have previousFlag : isActiveValidator v (getPreviousEpoch u.state) = true := by
            simp only [Bool.and_eq_true] at chosen
            exact chosen.1.1
          have unslashed : v.slashed = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at chosen
            exact chosen.2
          simp only [isActiveValidator, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
            UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at chosen
          -- The exit is the epoch of `u`.
          have exitAt : v.exitEpoch.toNat = (getCurrentEpoch u.state).toNat := by omega
          have chosenU : unslashedActiveAt u (getPreviousEpoch u.state) i = true := by
            simp only [unslashedActiveAt, found, previousFlag, unslashed, Bool.not_false,
              Bool.and_self]
          have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
            intro far
            rw [far] at exitAt
            omega
          rcases exit_origin head early i v found assigned with
            ⟨old, oldFound, exit⟩ | ⟨c, member, index, epoch⟩
          · -- An exit assigned at `x` after its epoch belongs to a validator active at `x`.
            rcases shared.exit_activated_or_passed genesis i old oldFound (exit ▸ assigned) with
              reached | passed
            · have oldRead : x.state.validators.data.toList[i]? = some old := by
                simpa only [Array.getElem?_toList] using oldFound
              have chosenX : (isActiveValidator old (getCurrentEpoch x.state) &&
                  decide (old.exitEpoch.toNat ≤ high + 3) &&
                  unslashedActiveAt u (getPreviousEpoch u.state) i) = true := by
                simp only [isActiveValidator, chosenU, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq]
                rw [exit]
                exact ⟨⟨reached, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩, by omega⟩
              have own : effectiveAt u i = v.effectiveBalance.toNat := by
                simp [effectiveAt, found]
              have same : counted i = effectiveAt u i := by
                simp only [counted, oldRead, Option.map_some, Option.getD_some, chosenX,
                  ↓reduceIte]
              omega
            · rw [exit] at passed
              have := UInt64.le_iff_toNat_le.mp passed
              omega
          · -- An exit set by the run is charged at its position, within the window.
            have inside : i ∈ indices := by
              refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, ?_, index⟩)
              refine List.mem_filter.mpr ⟨member, ?_⟩
              simp only [index, chosenU, Bool.and_true, decide_eq_true_eq]
              omega
            have own : effectiveAt u i = v.effectiveBalance.toNat := by
              simp [effectiveAt, found]
            simp only [inside, ↓reduceIte]
            omega
        · exact Nat.zero_le _
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
      have within := Finset.sum_le_sum_of_subset (f := fun i => effectiveAt u i)
        (Finset.inter_subset_right (s₁ := Finset.range u.state.validators.data.toList.length)
          (s₂ := indices))
      omega
  -- The charges kept are among those with an exit in the window.
  have kept : (charges.map (·.amount)).sum ≤
      ((head.departureCharges.filter fun c => c.epoch ≤ high + 3).map (·.amount)).sum := by
    refine (List.Sublist.map _ ?_).sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [charges, ← List.filter_filter]
    exact List.filter_sublist.filter _
  have rise : exitRiseAt head (getPreviousEpoch u.state) (high + 3) =
      (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
        if isActiveValidator v (getCurrentEpoch x.state) &&
            decide (v.exitEpoch.toNat ≤ high + 3) &&
            unslashedActiveAt u (getPreviousEpoch u.state) i then
          effectiveAt u i - v.effectiveBalance.toNat
        else 0).sum +
      (charges.map fun c => effectiveAt u c.index - c.amount).sum := rfl
  rw [rise]
  omega

/-- The slot that enters PQ moves to a later epoch, since an upgrade is due only at its start. -/
private theorem epoch_lt_of_crossing {s t : ForkedBeaconState preset}
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) :
    (getCurrentEpoch s.state).toNat < (getCurrentEpoch t.state).toNat := by
  obtain ⟨advanced, advanceOk, upgraded⟩ := bind_ok_iff.mp crossing
  -- The slot ends at the first slot of an epoch, where the upgrade is due.
  have first : t.state.slot % preset.SLOTS_PER_EPOCH = 0 := by
    rw [processUpgrades_slot upgraded]
    by_contra inside
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first inside)] at upgraded
    obtain rfl := Except.ok.inj upgraded
    exact absurd entered (Nat.not_le_of_lt early)
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have slotEq : t.state.slot = run.next := by rw [processUpgrades_slot upgraded, advancedEq]
  rw [slotEq] at first
  have epochs := nextSlot_epoch_of_boundary run.next_toNat first
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotEq]
  omega

/-- A migrated slashed validator keeps its withdrawable epoch. -/
private theorem migrated_withdrawable_of_slashed {pre : BeaconState preset .hegota} {i : Nat}
    {v w : Validator} (holds : PqMigrated config pre i.toUInt64 v w) (slashed : v.slashed = true) :
    w.withdrawableEpoch = v.withdrawableEpoch := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    rfl
  · obtain ⟨-, rfl⟩ := holds
    simp [slashed]

/-- The upgrade to PQ splits the stake active only at the previous epoch into three parts.

The first is the unslashed part before it.

The others are the slashed stake not yet withdrawable after it, and the moved stake.

Each assigned exit of the Heze state waits at least one epoch before its validator can withdraw.

Its epoch is before the far future. -/
private theorem previousOnlyStake_upgradeToPq_le_split {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (delay : ∀ v ∈ pre.validators.data, v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch.toNat + 1 ≤ v.withdrawableEpoch.toNat)
    (far : (getCurrentEpoch pre).toNat < FAR_FUTURE_EPOCH.toNat) :
    previousOnlyStake (⟨.pq, post⟩ : ForkedBeaconState preset) ≤
      previousOnlyUnslashedStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        slashedLockedStake (⟨.pq, post⟩ : ForkedBeaconState preset) +
        upgradeMovedStake pre := by
  have size := upgradeToPq_validators_size upgraded
  have epoch := getCurrentEpoch_upgradeToPq upgraded
  have previous : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, epoch]
  unfold previousOnlyStake previousOnlyUnslashedStake slashedLockedStake upgradeMovedStake
  dsimp only
  rw [sum_map_eq_sum_range, sum_map_eq_sum_range, sum_map_eq_sum_range, funding_sum_zipIdx _
    fun v i => if upgradeMovesExit pre i v then v.effectiveBalance.toNat else 0]
  simp only [Array.length_toList, size, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i inside => ?_
  have inside := Finset.mem_range.mp inside
  have inside' : i < post.validators.data.size := size ▸ inside
  have holds := migrated_getElem upgraded i inside inside'
  have member : pre.validators.data[i] ∈ pre.validators.data := Array.getElem_mem inside
  simp only [Array.getElem?_toList, Array.getElem?_eq_getElem inside,
    Array.getElem?_eq_getElem inside', Option.map_some, Option.getD_some, epoch, previous]
  have delayV := delay _ member
  generalize pre.validators.data[i] = v at holds delayV ⊢
  generalize post.validators.data[i] = w at holds ⊢
  obtain ⟨balance, flag, activation, -, -, -, -⟩ := migrated_facts holds
  by_cases moves : upgradeMovesExit pre i v = true
  · -- A moved exit counts in the moved stake.
    simp only [moves, ↓reduceIte, balance]
    split <;> omega
  · -- An unmoved exit keeps the activity at every epoch.
    have exit := migrated_exit holds (Bool.eq_false_iff.mpr moves)
    simp only [moves, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have same : ∀ e, isActiveValidator w e = isActiveValidator v e := fun e => by
      simp only [isActiveValidator, activation, exit]
    simp only [same, flag, balance]
    by_cases chosen : (isActiveValidator v (getPreviousEpoch pre) &&
        !isActiveValidator v (getCurrentEpoch pre)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true chosen)]
      cases slashed : v.slashed
      · simp only [chosen, Bool.not_false, Bool.and_self, ↓reduceIte]
        omega
      · -- A slashed one exits at the epoch and withdraws later.
        simp only [isActiveValidator, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
          UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at chosen
        have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
          intro isFar
          rw [isFar] at chosen
          omega
        have due : getCurrentEpoch pre < w.withdrawableEpoch := by
          rw [migrated_withdrawable_of_slashed holds slashed, UInt64.lt_iff_toNat_lt]
          have := delayV assigned
          omega
        simp only [↓reduceIte, due, decide_true, Bool.and_self]
        omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false chosen)]
      exact Nat.zero_le _

/-- From Electra, the stake active only at the previous epoch of the PQ entry state is bounded.

The bound is that of the scheduled exits, read at `x`.

It adds the slashed stake not yet withdrawable at the PQ entry state.

It also adds the stake whose exit the upgrade moves.

That stake is read at the Heze state that the upgrade reads. -/
theorem previousOnlyStake_le_moved_of_enterPq {g x s t : ForkedBeaconState preset}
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
    -- The slot after `s`, without the upgrade to PQ, reaches the Heze state `pre`.
    {pre : BeaconState preset .hegota}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩) :
    previousOnlyStake t ≤
      scheduledExitStake x (driftHorizon x high) + gainBudgetWith (config := config) true x high +
        lossBudgetWith (config := config) true x high +
        queueChargeBound config true x high + slashedLockedStake t +
        upgradeMovedStake pre := by
  obtain ⟨pre', slot', post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  rw [slot] at slot'
  cases slot'
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  -- The guard of the window asks for a withdrawal delay of at least two epochs.
  have delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
    supported.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have crossed := epoch_lt_of_crossing crossing early entered
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  let sharedW := shared.withoutPq twoSlots before
  let head := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have epoch := getCurrentEpoch_upgradeToPq upgraded
  have epochS := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  simp only [epoch] at crossed window
  have endEpoch : (getCurrentEpoch pre).toNat ≤ high + 1 := window
  have later : (getCurrentEpoch x.state).toNat < (getCurrentEpoch pre).toNat := by omega
  have farU : (getCurrentEpoch pre).toNat < FAR_FUTURE_EPOCH.toNat := by omega
  -- The unslashed part before the upgrade meets the bound of the scheduled exits.
  obtain ⟨events, replayed⟩ := head.balanceEvents_ok_any_fork high
  have stake := previousOnlyUnslashedStake_le_of_run sharedW genesis.withoutPq head
    (show Fork.hegota < .pq by decide) endEpoch later below
  have rise := exitRiseAt_le sharedW genesis.withoutPq head caps aligned
    (show Fork.hegota < .pq by decide) endEpoch (.inr ⟨rfl, later, farU⟩) replayed (high + 3) below
  have gain := Apriori.Internal.gainWithoutPreviousOnly_le_gainBudgetWith sharedW head high
    supported twoSlots
  have loss := lossCorrection_le_lossBudgetWith sharedW head supported twoSlots bands replayed
  have charges := departureCharges_le_of_supported sharedW head supported twoSlots electra
  -- The budgets, the ceiling and both churns read no PQ fork epoch.
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  rw [gainBudgetWith_withoutPq] at gain
  rw [lossBudgetWith_withoutPq] at loss
  unfold queueChargeBound at charges
  rw [ceiling] at charges
  change _ ≤ queueChargeBound config true x high at charges
  -- The upgrade splits the previous-only stake.
  have delay : ∀ v ∈ pre.validators.data, v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch.toNat + 1 ≤ v.withdrawableEpoch.toNat := by
    intro v member assigned
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    have waits := (sharedW.append head).exit_withdrawable_delay genesis.withoutPq
      (fun late => absurd late (show ¬ Fork.pq ≤ Fork.hegota by decide)) i _
      (Array.getElem?_eq_getElem inside) assigned
    have same : config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY := rfl
    rw [same] at waits
    omega
  have split := previousOnlyStake_upgradeToPq_le_split upgraded delay farU
  omega

/-- A migrated validator whose exit the upgrade moves exits at the current epoch. -/
private theorem migrated_exit_of_moves {pre : BeaconState preset .hegota} {i : Nat}
    {v w : Validator} (holds : PqMigrated config pre i.toUInt64 v w)
    (moves : upgradeMovesExit pre i v = true) : w.exitEpoch = getCurrentEpoch pre := by
  simp only [upgradeMovesExit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    at moves
  obtain ⟨missing, late⟩ := moves
  unfold PqMigrated at holds
  simp only [missing] at holds
  obtain ⟨-, rfl⟩ := holds
  have := UInt64.lt_iff_toNat_lt.mp late
  exact UInt64.toNat_inj.mp (by simp [UInt64.toNat_min]; omega)

/-- The exits of two adjacent epochs of a window at the PQ entry state are bounded there.

The bound is the scheduled exits and the stake active only at the previous epoch.

It also counts the stake neither active nor exited, all at the PQ entry state.

It adds the stake whose exit the upgrade moves and that is not active at the previous epoch.

That stake is read at the Heze state that the upgrade reads.

The stake moved from the previous epoch is already active only at that epoch after the upgrade. -/
theorem adjacentExitStake_le_of_enterPq {g s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `s`.
    (run : Run config checks g s) (genesis : Genesis config checks g)
    -- The preset has at least two slots per epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Without the upgrade to PQ, that slot reaches the Heze state `pre`.
    {pre : BeaconState preset .hegota}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩) (horizon : Nat) :
    adjacentExitStake t horizon ≤
      scheduledExitStake t horizon + previousOnlyStake t + preActiveStake t +
        upgradeMovedFreshStake pre := by
  classical
  obtain ⟨pre', slot', post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  rw [slot] at slot'
  cases slot'
  have crossed := epoch_lt_of_crossing crossing early entered
  subst same
  -- Without PQ, the run reaches the Heze state, so each assigned exit follows its activation.
  have gap := ((run.withoutPq twoSlots early).snoc (.slot slot)).exit_activation_gap
    genesis.withoutPq (show Fork.hegota < .pq by decide)
  have size := upgradeToPq_validators_size upgraded
  have epoch := getCurrentEpoch_upgradeToPq upgraded
  -- With two slots per epoch, the epoch is before the far future.
  have far : (getCurrentEpoch pre).toNat < FAR_FUTURE_EPOCH.toNat := by
    have spe := twoSlots
    have bound := pre.slot.toNat_lt
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [farValue]
    have := Nat.div_le_div_left (a := pre.slot.toNat) spe (by omega)
    have : pre.slot.toNat / 2 < 2 ^ 64 - 1 := by omega
    omega
  unfold adjacentExitStake
  refine List.max_le_of_forall_le _ _ fun n member => ?_
  obtain ⟨j, inRange, rfl⟩ := List.mem_map.mp member
  have small : j ≤ horizon := by
    have := List.mem_range.mp inRange
    omega
  unfold scheduledExitStake previousOnlyStake preActiveStake upgradeMovedFreshStake
  dsimp only
  rw [sum_map_eq_sum_range, sum_map_eq_sum_range, sum_map_eq_sum_range, funding_sum_zipIdx _
    fun v i =>
      if !isActiveValidator v (getCurrentEpoch post) && decide (getCurrentEpoch post < v.exitEpoch)
      then
        max (effectiveAt (⟨.pq, post⟩ : ForkedBeaconState preset) i)
          (min (actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState preset) i)
            (withdrawalMaxEffectiveBalance preset .pq v).toNat)
      else 0,
    funding_sum_zipIdx _ fun v i =>
      if upgradeMovesExit pre i v && !isActiveValidator v (getPreviousEpoch pre) then
        v.effectiveBalance.toNat else 0]
  simp only [Array.length_toList, size, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i inside => ?_
  have inside := Finset.mem_range.mp inside
  have inside' : i < post.validators.data.size := size ▸ inside
  have holds := migrated_getElem upgraded i inside inside'
  have foundPre := Array.getElem?_eq_getElem inside
  have foundPost := Array.getElem?_eq_getElem inside'
  have own : effectiveAt (⟨.pq, post⟩ : ForkedBeaconState preset) i =
      post.validators.data[i].effectiveBalance.toNat := by
    simp [effectiveAt, foundPost]
  have gapV := gap i _ foundPre
  have previous : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, epoch]
  simp only [Array.getElem?_toList, foundPre, foundPost, Option.map_some, Option.getD_some, own,
    epoch, previous]
  generalize pre.validators.data[i] = v at holds gapV ⊢
  generalize post.validators.data[i] = w at holds ⊢
  have facts := migrated_facts holds
  obtain ⟨balance, -, activation, -, -, -, -⟩ := facts
  by_cases inWindow : w.exitEpoch.toNat = (getCurrentEpoch pre).toNat + j ∨
      w.exitEpoch.toNat = (getCurrentEpoch pre).toNat + j + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true inWindow)]
    have prevNat := getPreviousEpoch_toNat pre
    rcases Nat.lt_or_ge (getCurrentEpoch pre).toNat w.exitEpoch.toNat with later | atMost
    · by_cases active : isActiveValidator w (getCurrentEpoch pre) = true
      · -- An active validator with a later exit in the window is a scheduled exit.
        have chosen : (isActiveValidator w (getCurrentEpoch pre) &&
            decide (w.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat + horizon + 1)) = true := by
          simp only [active, Bool.true_and, decide_eq_true_eq]
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true chosen)]
        omega
      · -- Another one is neither active nor exited.
        have chosen : (!isActiveValidator w (getCurrentEpoch pre) &&
            decide (getCurrentEpoch pre < w.exitEpoch)) = true := by
          simp only [Bool.not_eq_true] at active
          simp only [active, Bool.not_false, Bool.true_and, decide_eq_true_eq,
            UInt64.lt_iff_toNat_lt]
          exact later
        rw [ite_eq_left_of_eq_true _ _ (eq_true chosen)]
        have := le_max_left w.effectiveBalance.toNat
          (min (actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState preset) i)
            (withdrawalMaxEffectiveBalance preset .pq w).toNat)
        omega
    · by_cases moves : upgradeMovesExit pre i v = true
      · by_cases fresh : isActiveValidator v (getPreviousEpoch pre) = true
        · -- A moved exit from the previous epoch is active only at that epoch after the upgrade.
          have exit := migrated_exit_of_moves holds moves
          rw [epoch] at crossed
          have chosen : (isActiveValidator w (getPreviousEpoch pre) &&
              !isActiveValidator w (getCurrentEpoch pre)) = true := by
            simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
              UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, prevNat] at fresh
            simp only [isActiveValidator, Bool.and_eq_true, Bool.not_eq_true',
              Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
              UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, prevNat, activation, exit]
            omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true chosen)]
          omega
        · -- Any other moved exit counts in the fresh moved stake.
          have chosen : (upgradeMovesExit pre i v && !isActiveValidator v (getPreviousEpoch pre)) =
              true := by
            simp only [moves, Bool.true_and, Bool.not_eq_true']
            simpa using fresh
          rw [ite_eq_left_of_eq_true _ _ (eq_true chosen), balance]
          omega
      · -- An unmoved exit at the epoch was assigned before, after the activation.
        have exit := migrated_exit holds (Bool.eq_false_iff.mpr moves)
        have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
          intro isFar
          rw [exit, isFar] at atMost
          omega
        have after := gapV assigned
        rw [exit] at atMost inWindow
        have chosen : (isActiveValidator w (getPreviousEpoch pre) &&
            !isActiveValidator w (getCurrentEpoch pre)) = true := by
          simp only [isActiveValidator, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
            UInt64.lt_iff_toNat_lt, prevNat, activation, exit]
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true chosen)]
        omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false inWindow)]
    exact Nat.zero_le _

/-- The moved stake of a Heze state is at most three terms read there.

The first is the unslashed active stake without a PQ registration.

The others are the slashed stake not yet withdrawable and the stake neither active nor exited. -/
theorem upgradeMovedStake_le (pre : BeaconState preset .hegota)
    -- Each position fits 64 bits, and each validator withdraws no earlier than it exits.
    (indexable : pre.RegistryIndexable) (ordered : ExitsOrdered pre) :
    upgradeMovedStake pre ≤
      upgradeExitStake pre +
        slashedLockedStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        preActiveStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  classical
  let S := (unslashedIndices pre).filter (¬ PqRegistered pre ·)
  let vs := pre.validators.data.toList
  -- The weight of a position whose index the upgrade makes exit at once.
  let exitTerm (i : Nat) : Nat := if i.toUInt64 ∈ S then indexWeight pre i.toUInt64 else 0
  have exits : ∑ i ∈ Finset.range vs.length, exitTerm i ≤ upgradeExitStake pre := by
    rw [← Finset.sum_filter]
    have inj : Set.InjOn (fun i : Nat => i.toUInt64)
        ((Finset.range vs.length).filter (fun i => i.toUInt64 ∈ S) : Set Nat) := by
      intro i hi j hj same
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      simp only [vs, Array.length_toList] at hi' hj'
      have a := toNat_toUInt64_of_indexable indexable hi'
      have b := toNat_toUInt64_of_indexable indexable hj'
      simp only at same
      rw [← a, ← b, same]
    rw [← Finset.sum_image (g := fun i : Nat => i.toUInt64) (f := indexWeight pre) inj]
    unfold upgradeExitStake Models.stake
    refine Finset.sum_le_sum_of_subset fun j member => ?_
    obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.mem_filter.mp inside).2
  have slashedSum := sum_map_eq_sum_range vs fun v =>
    if v.slashed && decide (getCurrentEpoch pre < v.withdrawableEpoch) then
      v.effectiveBalance.toNat else 0
  have preSum := funding_sum_zipIdx vs fun v i =>
    if !isActiveValidator v (getCurrentEpoch pre) && decide (getCurrentEpoch pre < v.exitEpoch) then
      max (effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState preset) i)
        (min (actualBalanceAt (⟨.hegota, pre⟩ : ForkedBeaconState preset) i)
          (withdrawalMaxEffectiveBalance preset .hegota v).toNat)
    else 0
  have movedSum := funding_sum_zipIdx vs fun v i =>
    if upgradeMovesExit pre i v then v.effectiveBalance.toNat else 0
  unfold slashedLockedStake preActiveStake upgradeMovedStake
  dsimp only
  rw [movedSum, slashedSum, preSum]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right exits _) _)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i inside => ?_
  have inside : i < pre.validators.data.size := by simpa [vs] using Finset.mem_range.mp inside
  have read : vs[i]? = some pre.validators.data[i] := by simp [vs, inside]
  simp only [read, Option.map_some, Option.getD_some]
  generalize hv : pre.validators.data[i] = v
  have found : pre.validators.data[i]? = some v := by rw [Array.getElem?_eq_getElem inside, hv]
  have member : v ∈ pre.validators.data := hv ▸ Array.getElem_mem inside
  have numeric := toNat_toUInt64_of_indexable indexable inside
  have own : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState preset) i = v.effectiveBalance.toNat :=
    by simp [effectiveAt, found]
  by_cases moves : upgradeMovesExit pre i v = true
  · simp only [upgradeMovesExit, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
      at moves
    obtain ⟨missing, late⟩ := moves
    simp only [upgradeMovesExit, missing, Option.isNone_none, late, decide_true, Bool.and_self,
      ↓reduceIte]
    by_cases active : isActiveValidator v (getCurrentEpoch pre) = true
    · cases flag : v.slashed
      · -- An unslashed active validator without PQ data is an exit of the upgrade.
        have inS : i.toUInt64 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
            ((mem_getActiveValidatorIndices_of_indexable indexable).mpr
              ⟨v, by rw [numeric]; exact found, active⟩), v, by rw [numeric]; exact found, flag⟩,
            fun registered => ?_⟩
          obtain ⟨r, rMember, named⟩ := Array.any_eq_true'.mp registered
          exact validatorPqData_getElem?_eq_none.mp missing r rMember (by simpa using named)
        have weight : indexWeight pre i.toUInt64 = v.effectiveBalance.toNat := by
          simp [indexWeight, numeric, found]
        simp only [exitTerm, inS, ↓reduceIte, weight]
        omega
      · -- A slashed one exits after the current epoch, so it is not yet withdrawable.
        have due : getCurrentEpoch pre < v.withdrawableEpoch :=
          UInt64.lt_of_lt_of_le late (ordered v member)
        simp only [Bool.true_and, due, decide_true, ↓reduceIte]
        omega
    · -- An inactive one is neither active nor exited.
      simp only [Bool.not_eq_true] at active
      simp only [active, Bool.not_false, Bool.and_self, ↓reduceIte, own]
      omega
  · simp only [moves, Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_le _

/-- The fresh moved stake of a Heze state is at most three terms read there.

The first is the unslashed active stake without a PQ registration.

The others are the stake neither active nor exited and the slashed stake not yet withdrawable.

The slashed term stays, since a slashed validator activated at the current epoch can move. -/
theorem upgradeMovedFreshStake_le (pre : BeaconState preset .hegota)
    -- Each position fits 64 bits, and each validator withdraws no earlier than it exits.
    (indexable : pre.RegistryIndexable) (ordered : ExitsOrdered pre) :
    upgradeMovedFreshStake pre ≤
      upgradeExitStake pre + preActiveStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        slashedLockedStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have whole := upgradeMovedStake_le pre indexable ordered
  -- Each fresh moved validator is a moved validator.
  have fresh : upgradeMovedFreshStake pre ≤ upgradeMovedStake pre := by
    unfold upgradeMovedFreshStake upgradeMovedStake
    refine List.sum_le_sum fun p _ => ?_
    obtain ⟨v, i⟩ := p
    by_cases moves : upgradeMovesExit pre i v = true
    · simp only [moves, Bool.true_and, ↓reduceIte]
      split <;> omega
    · simp only [moves, Bool.false_and, Bool.false_eq_true, ↓reduceIte, le_refl]
  omega

end EthLib.Consensus.DirectSafety
