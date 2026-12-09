module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryQueues
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns

/-!
# The scheduled exits along a run before PQ

A validator active at the end of a run whose exit falls in the window had its exit set before.

Either its exit was already set at the start, or a step of the run set it and charged a queue.

So the scheduled exits at the end are at most those at the start, the charges and a rise.

The rise is how far the effective balance at the end exceeds the one that each part counted.

The windows of a branch from `x` through `high + 1` all end at epoch `high + 3`.

So the charges counted reach that epoch, two epochs past those of the departure budget.

On a supported branch from Electra, the queues admit those charges from their carries and churns.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The rise of the effective balances of the exits set at `x` or charged by the run, by `last`.

The validators active at `x` with an exit by `last` count their rise over their value at `x`.

The validators that the run charges for an exit by `last` count their rise over their charge.

Each rise is read at the end `u`, and is zero for a balance that fell. -/
def scheduledExitRise {x u : ForkedBeaconState preset} (head : Run config checks x u)
    (last : Nat) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) then
      effectiveAt u i - v.effectiveBalance.toNat
    else 0).sum +
  ((head.departureCharges.filter fun c => c.epoch ≤ last).map fun c =>
    effectiveAt u c.index - c.amount).sum

/-- A sum over a list of validators is a sum over its positions. -/
private theorem sum_map_eq_sum_range (vs : List Validator) (f : Validator → Nat) :
    (vs.map f).sum = ∑ i ∈ Finset.range vs.length, (vs[i]?.map f).getD 0 := by
  rw [← funding_sum_zipIdx vs (fun v _ => f v)]
  conv_lhs => rw [← List.zipIdx_map_fst 0 vs, List.map_map]
  rfl

/-- Before PQ, an assigned exit at the end of a run was assigned at its start or charged by it.

A validator that the run appends enters with no exit, so its exit is charged too. -/
private theorem exit_origin {x u : ForkedBeaconState preset} (head : Run config checks x u)
    (early : u.fork < .pq) (i : Nat) (v : Validator)
    (found : u.state.validators.data[i]? = some v) (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (∃ old, x.state.validators.data[i]? = some old ∧ old.exitEpoch = v.exitEpoch) ∨
      ∃ c ∈ head.departureCharges, c.index = i ∧ c.epoch = v.exitEpoch.toNat := by
  cases initial : x.state.validators.data[i]? with
  | some old =>
    by_cases unset : old.exitEpoch = FAR_FUTURE_EPOCH
    · exact .inr (head.departure_charge_of_assigned i old v initial found unset assigned
        (.of_lt_pq early))
    · -- An exit assigned at the start is kept along the run.
      obtain ⟨later, laterFound, kept⟩ :=
        (head.registryLifecycle (.of_lt_pq early)).validators i old initial
      have same : later = v := Option.some.inj (laterFound.symm.trans found)
      exact .inl ⟨old, rfl, by rw [← same, kept.exitEpoch unset]⟩
  | none =>
    -- A validator appended by the run enters with no exit, so a later step charges it.
    obtain ⟨m, n, pre, step, post, rfl, absent, arrived⟩ := Run.split_at_flip head
      (fun z => i < z.state.validators.data.size)
      (Nat.not_lt.mpr (Array.getElem?_eq_none_iff.mp initial))
      (Array.getElem?_eq_some_iff.mp found).1
    have earlyN : n.fork < .pq :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early
    have read := Array.getElem?_eq_getElem arrived
    have pending :=
      (step.new_validators_unassigned_any_fork earlyN i _ (Nat.le_of_not_lt absent) read).2
    obtain ⟨c, member, index, epoch⟩ :=
      post.departure_charge_of_assigned i _ v read found pending assigned (.of_lt_pq early)
    refine .inr ⟨c, ?_, index, epoch⟩
    rw [Run.departureCharges_append]
    exact List.mem_append_right _ member

/-- The scheduled exits at the end of a run are at most those at the start, a rise and the charges.

Both windows end at epoch `high + 3`, and the charges counted are those with an exit by then.

The run starts at a state reached from genesis.

It ends before the upgrade to PQ, and by epoch `high + 1`.

The window must end before the far future epoch, so each exit it counts is assigned. -/
theorem scheduledExitStake_le_of_run {g x u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    -- The run ends before PQ and by epoch `high + 1`, and the window ends before the far future.
    (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat) :
    scheduledExitStake u (driftHorizon u high) ≤
      scheduledExitStake x (driftHorizon x high) + scheduledExitRise head (high + 3) +
        ((head.departureCharges.filter fun c => c.epoch ≤ high + 3).map (·.amount)).sum := by
  classical
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  have grown := registryGrows_of_chainSteps head.chainSteps
  -- Both windows end at epoch `high + 3`.
  have uEnd : (getCurrentEpoch u.state).toNat + driftHorizon u high + 1 = high + 3 := by
    unfold driftHorizon
    omega
  have xEnd : (getCurrentEpoch x.state).toNat + driftHorizon x high + 1 = high + 3 := by
    unfold driftHorizon
    omega
  let charges := head.departureCharges.filter fun c => c.epoch ≤ high + 3
  let indices := (charges.map (·.index)).toFinset
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices head).sublist (List.filter_sublist.map _)
  -- The effective balance at `u` of each position active at `x` with an exit in the window.
  let counted (i : Nat) : Nat :=
    (x.state.validators.data.toList[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ high + 3)
      then effectiveAt u i else 0).getD 0
  -- The scheduled exits at `x` and their rise cover the positions counted at `x`.
  have start : ∑ i ∈ Finset.range x.state.validators.data.toList.length, counted i ≤
      scheduledExitStake x (driftHorizon x high) +
        (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
          if isActiveValidator v (getCurrentEpoch x.state) &&
              decide (v.exitEpoch.toNat ≤ high + 3) then
            effectiveAt u i - v.effectiveBalance.toNat
          else 0).sum := by
    unfold scheduledExitStake
    rw [xEnd, sum_map_eq_sum_range, funding_sum_zipIdx _ fun v i =>
      if isActiveValidator v (getCurrentEpoch x.state) &&
          decide (v.exitEpoch.toNat ≤ high + 3) then
        effectiveAt u i - v.effectiveBalance.toNat
      else 0, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [counted]
    cases x.state.validators.data.toList[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      split <;> omega
  -- The positions past the registry at `x` count nothing.
  have extend : ∑ i ∈ Finset.range x.state.validators.data.toList.length, counted i =
      ∑ i ∈ Finset.range u.state.validators.data.toList.length, counted i := by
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
  -- Each exit counted at `u` was counted at `x` or charged at its position.
  have stake : scheduledExitStake u (driftHorizon u high) ≤
      ∑ i ∈ Finset.range u.state.validators.data.toList.length, counted i +
        ∑ i ∈ indices, effectiveAt u i := by
    unfold scheduledExitStake
    rw [uEnd, sum_map_eq_sum_range]
    refine (Finset.sum_le_sum (g := fun i => counted i +
      if i ∈ indices then effectiveAt u i else 0) ?_).trans ?_
    · intro i _
      cases read : u.state.validators.data.toList[i]? with
      | none => exact Nat.zero_le _
      | some v =>
        have found : u.state.validators.data[i]? = some v := by
          simpa only [Array.getElem?_toList] using read
        simp only [Option.map_some, Option.getD_some]
        split
        · rename_i chosen
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at chosen
          obtain ⟨⟨activated, live⟩, inWindow⟩ := chosen
          have live := UInt64.lt_iff_toNat_lt.mp live
          -- The window ends before the far future, so the exit is assigned.
          have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
            intro far
            rw [far] at inWindow
            omega
          have own : effectiveAt u i = v.effectiveBalance.toNat := by
            simp [effectiveAt, found]
          rcases exit_origin head early i v found assigned with
            ⟨old, oldFound, exit⟩ | ⟨c, member, index, epoch⟩
          · -- An exit assigned at `x` is past at `u` unless its validator was active at `x`.
            rcases shared.exit_activated_or_passed genesis i old oldFound (exit ▸ assigned) with
              reached | passed
            · have oldRead : x.state.validators.data.toList[i]? = some old := by
                simpa only [Array.getElem?_toList] using oldFound
              have chosenX : (isActiveValidator old (getCurrentEpoch x.state) &&
                  decide (old.exitEpoch.toNat ≤ high + 3)) = true := by
                simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
                rw [exit]
                exact ⟨⟨reached, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩, inWindow⟩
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
              simp only [decide_eq_true_eq]
              omega
            simp only [inside, ↓reduceIte]
            omega
        · exact Nat.zero_le _
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
      have within := Finset.sum_le_sum_of_subset (f := fun i => effectiveAt u i)
        (Finset.inter_subset_right (s₁ := Finset.range u.state.validators.data.toList.length)
          (s₂ := indices))
      omega
  have rise : scheduledExitRise head (high + 3) =
      (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
        if isActiveValidator v (getCurrentEpoch x.state) &&
            decide (v.exitEpoch.toNat ≤ high + 3) then
          effectiveAt u i - v.effectiveBalance.toNat
        else 0).sum +
      (charges.map fun c => effectiveAt u c.index - c.amount).sum := rfl
  rw [rise]
  change _ ≤ _ + _ + (charges.map (·.amount)).sum
  omega

/-- On a supported branch from Electra, the charges with an exit by `high + 3` fit the queues.

The branch has at least two slots per epoch.

The bound is the carries of both queues at `x`, plus their churn bounds at the last ceiling.

Those are the exit cap and the consolidation churn.

Each churn counts once per epoch through `high + 3`.

Those epochs start at the later of the epoch of `x` and the start of its queue at `x`. -/
theorem departureCharges_le_of_supported {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork) :
    ((tail.departureCharges.filter fun c => c.epoch ≤ high + 3).map (·.amount)).sum ≤
      exitBalanceCarry x + consolidationBalanceCarry x +
        (driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
          exitCapFor preset config gloas
            (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) +
        (driftHorizon x high + 2 -
            (consolidationQueueStart x - (getCurrentEpoch x.state).toNat)) *
          consolidationChurnFor preset config gloas
            (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) := by
  obtain ⟨exitRates, rates⟩ := churnRates_le_of_supported shared tail supported twoSlots electra
  have genesis := supported.1
  -- Each step starts at a reachable state, whose registry positions fit 64 bits.
  have indexable {u w : ForkedBeaconState preset} (step : Step config checks u w)
      (contained : tail.Contains step) : u.state.RegistryIndexable := by
    obtain ⟨pre, _, _⟩ := tail.contains_split step contained
    exact (run_justified_separated (shared.append pre) genesis).1.registryIndexable
  -- No step starts before Electra.
  have counted : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.fork < .pectra → activeCount u.state ≤ 0 :=
    fun step contained before => by
      obtain ⟨pre, -, -⟩ := tail.contains_split step contained
      exact absurd (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps))
        (Nat.not_le_of_lt before)
  have charges := departure_charges_le_window_from_cap shared tail genesis supported.within
    supported.2.2.1 (high + 2) 0 _ _ indexable counted
    (fun step contained _ rate computed => exitRates step contained rate computed)
    (fun step contained _ rate computed => rates step contained rate computed)
    (fun before => absurd electra (Nat.not_le_of_lt before))
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  simp only [electra, notBefore, ↓reduceDIte, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
    show high + 2 + 1 = high + 3 by omega, show high + 2 + 2 = high + 4 by omega] at charges
  -- A later start leaves fewer epochs to each queue.
  have exitEpochs := Nat.mul_le_mul_right (exitCapFor preset config gloas
      (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
    (show high + 4 - max (getCurrentEpoch x.state).toNat
      (max (exitQueueStart x) config.ELECTRA_FORK_EPOCH.toNat) ≤
        driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)
      by unfold driftHorizon; omega)
  have consolidationEpochs := Nat.mul_le_mul_right (consolidationChurnFor preset config gloas
      (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)))
    (show high + 4 - max (getCurrentEpoch x.state).toNat
      (max (consolidationQueueStart x) config.ELECTRA_FORK_EPOCH.toNat) ≤
        driftHorizon x high + 2 -
          (consolidationQueueStart x - (getCurrentEpoch x.state).toNat) by
      unfold driftHorizon; omega)
  -- Each carry counted is at most the whole carry of its queue.
  simp only [exitBalanceCarry, consolidationBalanceCarry, electra, ↓reduceDIte]
  split at charges <;> split at charges <;> omega

end EthLib.Consensus.DirectSafety
