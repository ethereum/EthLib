module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryQueues
public import EthLib.Consensus.Proofs.DirectSafety.LossBudgetFork
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns

/-!
# The scheduled exits along a run before PQ

A validator active at the end of a run whose exit falls in the window had its exit set before.

Either its exit was already set at the start, or a step of the run set it and charged a queue.

So the scheduled exits at the end are at most those at the start, the charges and a rise.

They also add the slashed exits at the end as they are, so the bound is on the unslashed part.

The rise counts only the validators active and unslashed at the end.

It is how far the effective balance at the end exceeds the one that each part counted.

It is at most a gain and a loss, which the gain and loss budgets bound on a supported branch.

The windows of a branch from `x` through `high + 1` all end at epoch `high + 3`.

So the charges counted reach that epoch, two epochs past those of the departure budget.

On a supported branch from Electra, the queues admit those charges from their carries and churns.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Whether the validator at position `i` of `u` is active at `epoch` and not slashed. -/
def activeUnslashedAtEpoch (u : ForkedBeaconState preset) (epoch : Epoch) (i : Nat) : Bool :=
  match u.state.validators.data[i]? with
  | none => false
  | some w => isActiveValidator w epoch && !w.slashed

/-- Whether the validator at position `i` of `u` is active and not slashed there. -/
abbrev activeUnslashedAt (u : ForkedBeaconState preset) (i : Nat) : Bool :=
  activeUnslashedAtEpoch u (getCurrentEpoch u.state) i

/-- The rise of the effective balances of the exits set at `x` or charged by the run, by `last`.

Only the validators active at `epoch` and not slashed at the end `u` count.

The validators active at `x` with an exit by `last` count their rise over their value at `x`.

The validators that the run charges for an exit by `last` count their rise over their charge.

Each rise is read at `u`, and is zero for a balance that fell. -/
def exitRiseAt {x u : ForkedBeaconState preset} (head : Run config checks x u) (epoch : Epoch)
    (last : Nat) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) &&
        activeUnslashedAtEpoch u epoch i then
      effectiveAt u i - v.effectiveBalance.toNat
    else 0).sum +
  ((head.departureCharges.filter fun c =>
      decide (c.epoch ≤ last) && activeUnslashedAtEpoch u epoch c.index).map fun c =>
    effectiveAt u c.index - c.amount).sum

/-- The rise of the effective balances of the exits set at `x` or charged by the run, by `last`.

Only the validators active and not slashed at the end `u` count. -/
abbrev scheduledExitRise {x u : ForkedBeaconState preset} (head : Run config checks x u)
    (last : Nat) : Nat :=
  exitRiseAt head (getCurrentEpoch u.state) last

/-- The effective stake of the validators active and slashed at `u`, with an exit by `last`. -/
def slashedExitStake (u : ForkedBeaconState preset) (last : Nat) : Nat :=
  (u.state.validators.data.toList.map fun w =>
    if isActiveValidator w (getCurrentEpoch u.state) && w.slashed &&
        decide (w.exitEpoch.toNat ≤ last) then
      w.effectiveBalance.toNat
    else 0).sum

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

/-- The scheduled exits at the end of a run are at most four terms.

They are those at the start, a rise, the charges and the slashed exits at the end.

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
        ((head.departureCharges.filter fun c => c.epoch ≤ high + 3).map (·.amount)).sum +
        slashedExitStake u (high + 3) := by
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
  let charges := head.departureCharges.filter fun c =>
    decide (c.epoch ≤ high + 3) && activeUnslashedAt u c.index
  let indices := (charges.map (·.index)).toFinset
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices head).sublist (List.filter_sublist.map _)
  -- The effective balance at `u` of each position active at `x` with an exit in the window.
  let counted (i : Nat) : Nat :=
    (x.state.validators.data.toList[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ high + 3) &&
        activeUnslashedAt u i
      then effectiveAt u i else 0).getD 0
  -- The scheduled exits at `x` and their rise cover the positions counted at `x`.
  have start : ∑ i ∈ Finset.range x.state.validators.data.toList.length, counted i ≤
      scheduledExitStake x (driftHorizon x high) +
        (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
          if isActiveValidator v (getCurrentEpoch x.state) &&
              decide (v.exitEpoch.toNat ≤ high + 3) && activeUnslashedAt u i then
            effectiveAt u i - v.effectiveBalance.toNat
          else 0).sum := by
    unfold scheduledExitStake
    rw [xEnd, sum_map_eq_sum_range, funding_sum_zipIdx _ fun v i =>
      if isActiveValidator v (getCurrentEpoch x.state) &&
          decide (v.exitEpoch.toNat ≤ high + 3) && activeUnslashedAt u i then
        effectiveAt u i - v.effectiveBalance.toNat
      else 0, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [counted]
    cases x.state.validators.data.toList[i]? with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      cases activeUnslashedAt u i <;>
        simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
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
  -- The effective balance of a validator active and slashed with an exit in the window.
  let slashedTerm : Validator → Nat := fun w =>
    if isActiveValidator w (getCurrentEpoch u.state) && w.slashed &&
        decide (w.exitEpoch.toNat ≤ high + 3) then
      w.effectiveBalance.toNat
    else 0
  have slashedSum : slashedExitStake u (high + 3) =
      ∑ i ∈ Finset.range u.state.validators.data.toList.length,
        (u.state.validators.data.toList[i]?.map slashedTerm).getD 0 :=
    sum_map_eq_sum_range _ _
  -- Each exit counted at `u` was slashed there, counted at `x` or charged at its position.
  have stake : scheduledExitStake u (driftHorizon u high) ≤
      ∑ i ∈ Finset.range u.state.validators.data.toList.length, counted i +
        ∑ i ∈ indices, effectiveAt u i + slashedExitStake u (high + 3) := by
    unfold scheduledExitStake
    rw [uEnd, sum_map_eq_sum_range, slashedSum]
    refine (Finset.sum_le_sum (g := fun i => counted i +
      (if i ∈ indices then effectiveAt u i else 0) +
        (u.state.validators.data.toList[i]?.map slashedTerm).getD 0) ?_).trans ?_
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
          obtain ⟨⟨activated, liveU⟩, inWindow⟩ := chosen
          have live := UInt64.lt_iff_toNat_lt.mp liveU
          by_cases slashed : v.slashed = true
          · -- A slashed validator is paid by its own slashed term.
            have paid : slashedTerm v = v.effectiveBalance.toNat := by
              simp only [slashedTerm, isActiveValidator, activated, liveU, slashed,
                decide_true, Bool.and_self, show v.exitEpoch.toNat ≤ high + 3 by omega,
                ↓reduceIte]
            omega
          have unslashed : activeUnslashedAt u i = true := by
            simp only [activeUnslashedAt, activeUnslashedAtEpoch, found, isActiveValidator,
              activated, liveU, slashed, decide_true, Bool.and_self, Bool.not_false]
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
                  decide (old.exitEpoch.toNat ≤ high + 3) && activeUnslashedAt u i) = true := by
                simp only [isActiveValidator, unslashed, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq]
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
              simp only [index, unslashed, Bool.and_true, decide_eq_true_eq]
              omega
            simp only [inside, ↓reduceIte]
            omega
        · exact Nat.zero_le _
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem]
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
  have rise : scheduledExitRise head (high + 3) =
      (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
        if isActiveValidator v (getCurrentEpoch x.state) &&
            decide (v.exitEpoch.toNat ≤ high + 3) && activeUnslashedAt u i then
          effectiveAt u i - v.effectiveBalance.toNat
        else 0).sum +
      (charges.map fun c => effectiveAt u c.index - c.amount).sum := rfl
  rw [rise]
  omega

/-- The bound of both queues on the departures charged with an exit by `high + 3`.

It is the carries of both queues at `x`, plus their churn bounds at the last ceiling of the window.

Each churn counts once per epoch through `high + 3`, from the start of its queue at `x`.

The flag says whether the churns of Gloas apply. -/
noncomputable def queueChargeBound (config : Config) (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) : Nat :=
  exitBalanceCarry x + consolidationBalanceCarry x +
    (driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
      exitCapFor preset config gloas
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) +
    (driftHorizon x high + 2 - (consolidationQueueStart x - (getCurrentEpoch x.state).toNat)) *
      consolidationChurnFor preset config gloas
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))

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
      queueChargeBound config gloas x high := by
  unfold queueChargeBound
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


/-- A key of `u` that some position of `x` holds is held by `x` at the same position. -/
private theorem found_of_key {x u : ForkedBeaconState preset}
    (prefixed : validatorKeys x.state <+: validatorKeys u.state)
    (uniqueU : PubkeysDistinct u.state) {i j : Nat} {v w : Validator}
    (found : x.state.validators.data[j]? = some v) (located : u.state.validators.data[i]? = some w)
    (key : v.pubkey = w.pubkey) : x.state.validators.data[i]? = some v := by
  obtain ⟨later, laterFound, laterKey⟩ := validators_getElem?_of_validatorKeys_prefix prefixed found
  obtain rfl := uniqueU.index_eq laterFound located (laterKey.trans key)
  exact found

/-- The weight that the unslashed keys of `x` give to an unslashed key active there. -/
private theorem supported_of_active {x : ForkedBeaconState preset}
    (indexable : x.state.RegistryIndexable) (unique : PubkeysDistinct x.state) {i : Nat}
    {v : Validator} (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (unslashed : v.slashed = false) :
    Models.supported (unslashedKeys x.state) (effectiveWeight x.state) v.pubkey =
      v.effectiveBalance.toNat := by
  have member : v ∈ x.state.validators.data.toList := by simpa using Array.mem_of_getElem? found
  have inside : v.pubkey ∈ unslashedKeys x.state := by
    simp only [unslashedKeys, Finset.mem_filter]
    exact ⟨(mem_keysAt_epoch_of_indexable indexable _ _).mpr ⟨i, v, found, rfl, active⟩,
      not_slashedAt unique member unslashed⟩
  simp only [Models.supported, inside, ↓reduceIte, effectiveWeight_of_member unique member]

/-- The unslashed keys of `x` give no weight to the key of a position not active at `x`. -/
private theorem supported_of_inactive {x u : ForkedBeaconState preset}
    (indexable : x.state.RegistryIndexable)
    (prefixed : validatorKeys x.state <+: validatorKeys u.state)
    (uniqueU : PubkeysDistinct u.state) {i : Nat} {w : Validator}
    (located : u.state.validators.data[i]? = some w)
    (inactive : ∀ v, x.state.validators.data[i]? = some v →
      isActiveValidator v (getCurrentEpoch x.state) = false) :
    Models.supported (unslashedKeys x.state) (effectiveWeight x.state) w.pubkey = 0 := by
  have outside : w.pubkey ∉ unslashedKeys x.state := by
    intro inside
    simp only [unslashedKeys, Finset.mem_filter] at inside
    obtain ⟨j, v, found, key, active⟩ :=
      (mem_keysAt_epoch_of_indexable indexable _ _).mp inside.1
    have here := found_of_key prefixed uniqueU found located key
    rw [inactive v here] at active
    cases active
  simp only [Models.supported, outside, ↓reduceIte]

/-- A position active at `epoch` and unslashed at `u` holds such a validator there. -/
private theorem activeUnslashedAtEpoch_spec {u : ForkedBeaconState preset} {epoch : Epoch} {i : Nat}
    (chosen : activeUnslashedAtEpoch u epoch i = true) :
    ∃ w, u.state.validators.data[i]? = some w ∧
      isActiveValidator w epoch = true ∧ w.slashed = false := by
  unfold activeUnslashedAtEpoch at chosen
  split at chosen
  · cases chosen
  · rename_i w located
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at chosen
    exact ⟨w, located, chosen⟩

/-- The key of a position active and unslashed at `u` is recent there and not previous-only at `x`.

The activity is read at the current or the previous epoch of `u`, not before the epoch of `x`.

The run from `x` to `u` must end before PQ. -/
private theorem key_mem_gain {x u : ForkedBeaconState preset} (head : Run config checks x u)
    (early : u.fork < .pq) (indexableX : x.state.RegistryIndexable)
    (indexableU : u.state.RegistryIndexable) (uniqueU : PubkeysDistinct u.state) {epoch : Epoch}
    (recent : epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state)
    (since : (getCurrentEpoch x.state).toNat ≤ epoch.toNat)
    {i : Nat} {w : Validator} (located : u.state.validators.data[i]? = some w)
    (active : isActiveValidator w epoch = true)
    (unslashed : w.slashed = false) :
    w.pubkey ∈ recentKeys u.state \ Apriori.Internal.previousOnly x := by
  have prefixed := (validatorKeys_prefix_and_distinct_of_chainSteps head.chainSteps (.inl early)).1
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · simp only [recentKeys, Finset.mem_filter, Finset.mem_union]
    refine ⟨?_, not_slashedAt uniqueU (by simpa using Array.mem_of_getElem? located) unslashed⟩
    rcases recent with rfl | rfl
    · exact .inl ((mem_keysAt_epoch_of_indexable indexableU _ _).mpr ⟨i, w, located, rfl, active⟩)
    · exact .inr ((mem_keysAt_epoch_of_indexable indexableU _ _).mpr ⟨i, w, located, rfl, active⟩)
  · intro member
    unfold Apriori.Internal.previousOnly at member
    obtain ⟨previous, current⟩ := Finset.mem_sdiff.mp member
    obtain ⟨j, v, found, key, activePrevious⟩ :=
      (mem_keysAt_epoch_of_indexable indexableX _ _).mp previous
    have here := found_of_key prefixed uniqueU found located key
    -- The validator is not active at the current epoch of `x`, or its key would be active there.
    have notCurrent : isActiveValidator v (getCurrentEpoch x.state) = false := by
      cases flag : isActiveValidator v (getCurrentEpoch x.state)
      · rfl
      · exact absurd ((mem_keysAt_epoch_of_indexable indexableX _ _).mpr
          ⟨i, v, here, key, flag⟩) current
    obtain ⟨w', located', life⟩ := (head.registryLifecycle (.of_lt_pq early)).validators i v here
    have same : w' = w := Option.some.inj (located'.symm.trans located)
    subst same
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
    have bound := w'.exitEpoch.toNat_lt
    simp only [isActiveValidator, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      getPreviousEpoch_toNat] at activePrevious notCurrent active
    -- Its exit is at most the epoch of `x`, so it is not active at `epoch`.
    by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
    · rw [assigned, far] at activePrevious notCurrent
      omega
    · rw [life.exitEpoch assigned] at active
      omega

/-- The loss of a position active and unslashed at `x`, and zero for any other position. -/
private noncomputable def lossAt (x : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) (i : Nat) : Nat :=
  match x.state.validators.data[i]? with
  | none => 0
  | some v =>
    if isActiveValidator v (getCurrentEpoch x.state) && !v.slashed then keyLoss x i events
    else 0

/-- The losses of any set of positions are at most the loss correction. -/
private theorem lossAt_sum_le {x : ForkedBeaconState preset}
    (indexable : x.state.RegistryIndexable) (events : List (BalanceEvent preset))
    (positions : Finset Nat) :
    ∑ i ∈ positions, lossAt x events i ≤ lossCorrection x events := by
  classical
  let lossOf (n : Nat) : Nat :=
    match x.state.validators.data[n]? with
    | none => 0
    | some v => if v.slashed then 0 else keyLoss x n events
  have distinct : (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).Nodup := by
    simpa [List.Nodup] using
      (getActiveValidatorIndices_sorted_of_indexable indexable _).imp UInt64.ne_of_lt
  have natDistinct := distinct.map (fun _ _ same => UInt64.toNat_inj.mp same)
  let active := ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
    UInt64.toNat).toFinset
  have whole : lossCorrection x events = ∑ n ∈ active, lossOf n := by
    rw [List.sum_toFinset _ natDistinct, List.map_map]
    rfl
  -- A position counted is active at `x`, so it is among the active indices.
  have restricted : ∑ i ∈ positions, lossAt x events i =
      ∑ i ∈ positions.filter (· ∈ active), lossAt x events i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with inside
    · rfl
    · unfold lossAt
      cases found : x.state.validators.data[i]? with
      | none => rfl
      | some v =>
        simp only
        split_ifs with chosen
        · simp only [Bool.and_eq_true] at chosen
          have numeric := toNat_toUInt64_of_indexable indexable
            (Array.getElem?_eq_some_iff.mp found).1
          refine absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i.toUInt64,
            (mem_getActiveValidatorIndices_of_indexable indexable).mpr
              ⟨v, by rw [numeric]; exact found, chosen.1⟩, numeric⟩)) inside
        · rfl
  rw [whole, restricted]
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset fun i member => (Finset.mem_filter.mp member).2)
  unfold lossAt
  simp only [lossOf]
  cases x.state.validators.data[i]? with
  | none => exact Nat.le_refl _
  | some v =>
    simp only
    cases v.slashed <;> split_ifs <;> simp_all

/-- A position that the run charges had no exit at `x`.

The run must end before PQ. -/
private theorem charged_unset {x u : ForkedBeaconState preset} (head : Run config checks x u)
    (early : u.fork < .pq) {c : DepartureCharge} (member : c ∈ head.departureCharges)
    {v : Validator} (found : x.state.validators.data[c.index]? = some v) :
    v.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨a, b, pre, step, post, -, va, -, before, -, unset, -⟩ :=
    head.departure_charge_site c member
  have earlyA : a.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps) early
  obtain ⟨va', at', life⟩ := (pre.registryLifecycle (.of_lt_pq earlyA)).validators c.index v found
  have same := Option.some.inj (at'.symm.trans before)
  subst same
  by_contra assigned
  exact assigned ((life.exitEpoch assigned).symm.trans unset)

/-- A position active at `x` and charged by the run loses at most its charge, down to its amount.

The charged validator must be unslashed at the site of its charge, where it has no exit.

The run starts at a state reached from genesis, and ends before PQ and by epoch `high + 1`. -/
private theorem charge_fall_le_keyLoss_of_site {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    (indexable : x.state.RegistryIndexable) {c : DepartureCharge}
    (member : c ∈ head.departureCharges) {v : Validator}
    (found : x.state.validators.data[c.index]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (farU : (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat)
    (siteUnslashed : ∀ {a : ForkedBeaconState preset} (_ : Run config checks x a)
      (_ : Run config checks a u) (va : Validator), a.state.validators.data[c.index]? = some va →
        va.exitEpoch = FAR_FUTURE_EPOCH → va.slashed = false) :
    effectiveAt x c.index - c.amount ≤ keyLoss x c.index events := by
  obtain ⟨a, b, pre, step, post, equal, va, -, before, -, unset, -, amount, -⟩ :=
    head.departure_charge_site c member
  let rest := (Run.nil.snoc step).append post
  have decomposed : pre.append rest = head := (pre.snoc_append_eq step post).symm.trans equal
  have earlyA : a.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
  have epochA := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have epochX := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  obtain ⟨va', at', life⟩ := (pre.registryLifecycle (.of_lt_pq earlyA)).validators c.index v found
  have same := Option.some.inj (at'.symm.trans before)
  subst same
  -- The validator has no exit at `a` and was activated by `x`, so it is active at `a`.
  have activeA : isActiveValidator va' (getCurrentEpoch a.state) = true := by
    have activation := life.activationEpoch (Consensus.Internal.assigned_of_active active)
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at active ⊢
    rw [activation, unset, far]
    rw [far] at farU
    omega
  have unslashedA : va'.slashed = false := siteUnslashed pre rest va' before unset
  rw [← decomposed] at replayed
  obtain ⟨prior, priorOk, rest', rfl⟩ := pre.balanceEvents_prefix rest high events replayed
  have numeric := toNat_toUInt64_of_indexable indexable (Array.getElem?_eq_some_iff.mp found).1
  have fall := effectiveFall_le_keyLoss_any_fork shared pre genesis caps aligned
    (.of_lt_pq earlyA) high (epochA.trans endEpoch) priorOk c.index.toUInt64 v va'
    (by rw [numeric]; exact found) (by rw [numeric]; exact before) active activeA unslashedA
  rw [numeric] at fall
  have baseline : effectiveAt a c.index = c.amount := by simp [effectiveAt, before, amount]
  rw [baseline] at fall
  exact fall.trans (keyLoss_le_append x c.index prior rest')

/-- A position active at `x` and charged by the run loses at most its charge, down to its amount.

The position must be unslashed at `u`, whose epoch is before the far future.

The run starts at a state reached from genesis, and ends before PQ and by epoch `high + 1`. -/
private theorem charge_fall_le_keyLoss {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    (indexable : x.state.RegistryIndexable) {c : DepartureCharge}
    (member : c ∈ head.departureCharges) {v w : Validator}
    (found : x.state.validators.data[c.index]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (farU : (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat)
    (located : u.state.validators.data[c.index]? = some w)
    (unslashed : w.slashed = false) :
    effectiveAt x c.index - c.amount ≤ keyLoss x c.index events :=
  charge_fall_le_keyLoss_of_site shared genesis head caps aligned early endEpoch replayed
    indexable member found active farU fun _ rest va before _ => by
      -- A slashed validator at the site would stay slashed at `u`.
      cases flag : va.slashed with
      | false => rfl
      | true =>
        obtain ⟨final, finalFound, slashed⟩ := rest.slashedPersistence c.index va before flag
        have same := Option.some.inj (finalFound.symm.trans located)
        subst same
        simp [unslashed] at slashed

/-- A position active at `x` and charged by the run loses at most its charge, down to its amount.

A charged position had no exit before its step, so it was not slashed there.

The run starts at a state reached from genesis, and ends before PQ and by epoch `high + 1`. -/
private theorem charge_fall_le_keyLoss_of_unset {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (early : u.fork < .pq)
    {high : Nat} (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    (indexable : x.state.RegistryIndexable) {c : DepartureCharge}
    (member : c ∈ head.departureCharges) {v : Validator}
    (found : x.state.validators.data[c.index]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (farU : (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat) :
    effectiveAt x c.index - c.amount ≤ keyLoss x c.index events :=
  charge_fall_le_keyLoss_of_site shared genesis head caps aligned early endEpoch replayed
    indexable member found active farU fun pre _ va before unset => by
      -- A slashed validator has an exit, and this one has none at the site.
      cases flag : va.slashed with
      | false => rfl
      | true =>
        exact absurd unset (run_slashed_exit_assigned (shared.append pre) genesis caps delay
          c.index va before flag)

open Apriori.Internal in
/-- The rise of the exits read at an epoch of the end of a run is at most a gain and a loss.

The gain is that of the keys at the end outside the previous-only keys of `x`.

The loss is the one charged to the unslashed keys active at `x`, over the events of the run. -/
theorem exitRiseAt_le {g x u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before PQ and by epoch `high + 1`.
    (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1) {epoch : Epoch}
    -- The epoch read is the current epoch of `u`, or its previous epoch.
    --
    -- In the second case, `u` is in a later epoch than `x`, and before the far future.
    (recent : epoch = getCurrentEpoch u.state ∨
      epoch = getPreviousEpoch u.state ∧
        (getCurrentEpoch x.state).toNat < (getCurrentEpoch u.state).toNat ∧
        (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat)
    -- The events replay the run through epoch `high`.
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    -- The last exit epoch counted is before the far future.
    (last : Nat) (below : last < FAR_FUTURE_EPOCH.toNat) :
    exitRiseAt head epoch last ≤ gainWithoutPreviousOnly x u + lossCorrection x events := by
  classical
  have ⟨_, _, _, _, initialized⟩ := genesis
  have earlyX : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps head.chainSteps) early
  have uniqueX := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    shared.chainSteps earlyX).2
  have uniqueU := (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized
    (shared.append head).chainSteps early).2
  have prefixed := (validatorKeys_prefix_and_distinct_of_chainSteps head.chainSteps (.inl early)).1
  have indexableX := (run_justified_separated shared genesis).1.registryIndexable
  have indexableU := (run_justified_separated (shared.append head) genesis).1.registryIndexable
  have recentEpoch : epoch = getCurrentEpoch u.state ∨ epoch = getPreviousEpoch u.state :=
    recent.imp id (·.1)
  -- The epoch read is not before the epoch of `x`.
  have since : (getCurrentEpoch x.state).toNat ≤ epoch.toNat := by
    rcases recent with rfl | ⟨rfl, later, -⟩
    · exact UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
    · rw [getPreviousEpoch_toNat]
      omega
  -- A position of `x` keeps its key at `u`, and is unslashed at `x` when unslashed at `u`.
  have keyOf {i : Nat} {v w : Validator} (found : x.state.validators.data[i]? = some v)
      (located : u.state.validators.data[i]? = some w) : w.pubkey = v.pubkey := by
    obtain ⟨w', located', key⟩ := validators_getElem?_of_validatorKeys_prefix prefixed found
    rw [← Option.some.inj (located'.symm.trans located), key]
  have unslashedOf {i : Nat} {v w : Validator} (found : x.state.validators.data[i]? = some v)
      (located : u.state.validators.data[i]? = some w) (unslashed : w.slashed = false) :
      v.slashed = false := by
    cases flag : v.slashed with
    | false => rfl
    | true =>
      obtain ⟨w', located', slashed⟩ := head.slashedPersistence i v found flag
      rw [Option.some.inj (located'.symm.trans located), unslashed] at slashed
      cases slashed
  -- The gain of the key at a position active and unslashed at `u`, and zero elsewhere.
  let gainAt (i : Nat) : Nat :=
    match u.state.validators.data[i]? with
    | none => 0
    | some w =>
      if activeUnslashedAtEpoch u epoch i then effectiveWeight u.state w.pubkey -
        Models.supported (unslashedKeys x.state) (effectiveWeight x.state) w.pubkey
      else 0
  -- The keys counted are distinct, so the gains of any positions fit the whole gain.
  have gainSum (positions : Finset Nat) :
      ∑ i ∈ positions, gainAt i ≤ gainWithoutPreviousOnly x u := by
    let key (i : Nat) : Cryptography.Bls.BLSPubkey :=
      ((u.state.validators.data[i]?).map (·.pubkey)).getD default
    let gainOf (k : Cryptography.Bls.BLSPubkey) : Nat := effectiveWeight u.state k -
      Models.supported (unslashedKeys x.state) (effectiveWeight x.state) k
    let chosen := positions.filter fun i => activeUnslashedAtEpoch u epoch i = true
    have rewrite : ∑ i ∈ positions, gainAt i = ∑ i ∈ chosen, gainOf (key i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases located : u.state.validators.data[i]? with
      | none => simp [gainAt, activeUnslashedAtEpoch, located]
      | some w =>
        by_cases flag : activeUnslashedAtEpoch u epoch i = true <;>
          simp [gainAt, key, gainOf, located, flag]
    rw [rewrite, ← Finset.sum_image (g := key) fun i inside j inside' same => by
      obtain ⟨w, located, -⟩ := activeUnslashedAtEpoch_spec (Finset.mem_filter.mp inside).2
      obtain ⟨w', located', -⟩ := activeUnslashedAtEpoch_spec (Finset.mem_filter.mp inside').2
      simp only [key, located, located', Option.map_some, Option.getD_some] at same
      exact uniqueU.index_eq located located' same]
    unfold gainWithoutPreviousOnly
    refine Finset.sum_le_sum_of_subset fun k member => ?_
    obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨w, located, active, unslashed⟩ :=
      activeUnslashedAtEpoch_spec (Finset.mem_filter.mp inside).2
    simp only [key, located, Option.map_some, Option.getD_some]
    exact key_mem_gain head early indexableX indexableU uniqueU recentEpoch since located active
      unslashed
  let charges := head.departureCharges.filter fun c =>
    decide (c.epoch ≤ last) && activeUnslashedAtEpoch u epoch c.index
  let indices := (charges.map (·.index)).toFinset
  have unique : (charges.map (·.index)).Nodup :=
    (departureCharges_run_indices head).sublist (List.filter_sublist.map _)
  -- Each charge rises over its amount by at most the gain and the loss at its position.
  have charged : ∀ c ∈ charges,
      effectiveAt u c.index - c.amount ≤ gainAt c.index + lossAt x events c.index := by
    intro c member
    obtain ⟨member, chosen⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
    obtain ⟨w, located, activeU, unslashedU⟩ := activeUnslashedAtEpoch_spec chosen.2
    have own : effectiveAt u c.index = w.effectiveBalance.toNat := by
      simp [effectiveAt, located]
    have weightU : effectiveWeight u.state w.pubkey = w.effectiveBalance.toNat :=
      effectiveWeight_of_member uniqueU (by simpa using Array.mem_of_getElem? located)
    have gain : gainAt c.index = effectiveWeight u.state w.pubkey -
        Models.supported (unslashedKeys x.state) (effectiveWeight x.state) w.pubkey := by
      simp only [gainAt, located, chosen.2, ↓reduceIte]
    by_cases activeX : ∃ v, x.state.validators.data[c.index]? = some v ∧
        isActiveValidator v (getCurrentEpoch x.state) = true
    · -- An active position at `x` gains its rise over `x` and loses down to its charge.
      obtain ⟨v, found, active⟩ := activeX
      have unslashedX := unslashedOf found located unslashedU
      have key := keyOf found located
      have loss : lossAt x events c.index = keyLoss x c.index events := by
        simp [lossAt, found, active, unslashedX]
      -- The end is before the far future, read from the activity there or assumed.
      have farU : (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat := by
        rcases recent with rfl | ⟨-, -, far⟩
        · have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
          have bound := w.exitEpoch.toNat_lt
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
            UInt64.lt_iff_toNat_lt] at activeU
          omega
        · exact far
      have fall := charge_fall_le_keyLoss shared genesis head caps aligned early endEpoch
        replayed indexableX member found active farU located unslashedU
      have before : effectiveAt x c.index = v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      rw [gain, weightU, key, supported_of_active indexableX uniqueX found active unslashedX,
        loss]
      omega
    · -- Any other position gains its whole effective balance at `u`.
      have zero := supported_of_inactive indexableX prefixed uniqueU located fun v found => by
        cases flag : isActiveValidator v (getCurrentEpoch x.state)
        · rfl
        · exact absurd ⟨v, found, flag⟩ activeX
      rw [gain, zero, weightU]
      omega
  -- A position counted at `x` has an assigned exit, so it is never charged.
  have initial : ∀ i ∈ Finset.range x.state.validators.data.toList.length,
      (x.state.validators.data.toList[i]?.map fun v =>
        if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) &&
            activeUnslashedAtEpoch u epoch i then
          effectiveAt u i - v.effectiveBalance.toNat
        else 0).getD 0 ≤ if i ∉ indices then gainAt i else 0 := by
    intro i _
    cases read : x.state.validators.data.toList[i]? with
    | none => exact Nat.zero_le _
    | some v =>
      have found : x.state.validators.data[i]? = some v := by
        simpa only [Array.getElem?_toList] using read
      simp only [Option.map_some, Option.getD_some]
      by_cases counted : (isActiveValidator v (getCurrentEpoch x.state) &&
          decide (v.exitEpoch.toNat ≤ last) && activeUnslashedAtEpoch u epoch i) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at counted
        obtain ⟨⟨active, window⟩, chosen⟩ := counted
        have fresh : i ∉ indices := by
          intro inside
          obtain ⟨c, member, index⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
          have unset := charged_unset head early (List.mem_filter.mp member).1
            (index ▸ found)
          rw [unset] at window
          omega
        obtain ⟨w, located, -, unslashedU⟩ := activeUnslashedAtEpoch_spec chosen
        have own : effectiveAt u i = w.effectiveBalance.toNat := by
          simp [effectiveAt, located]
        have weightU : effectiveWeight u.state w.pubkey = w.effectiveBalance.toNat :=
          effectiveWeight_of_member uniqueU (by simpa using Array.mem_of_getElem? located)
        simp only [active, window, chosen, decide_true, Bool.and_self, ↓reduceIte, fresh,
          not_false_eq_true, gainAt, located]
        rw [weightU, keyOf found located,
          supported_of_active indexableX uniqueX found active
            (unslashedOf found located unslashedU),
          own]
      · simp only [counted, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
  have firstSum : (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
      if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) &&
          activeUnslashedAtEpoch u epoch i then
        effectiveAt u i - v.effectiveBalance.toNat
      else 0).sum ≤
      ∑ i ∈ (Finset.range x.state.validators.data.toList.length).filter (· ∉ indices),
        gainAt i := by
    rw [funding_sum_zipIdx _ fun v i =>
      if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) &&
          activeUnslashedAtEpoch u epoch i then
        effectiveAt u i - v.effectiveBalance.toNat
      else 0, Finset.sum_filter]
    exact Finset.sum_le_sum initial
  have secondSum : (charges.map fun c => effectiveAt u c.index - c.amount).sum ≤
      ∑ i ∈ indices, gainAt i + ∑ i ∈ indices, lossAt x events i := by
    rw [← Finset.sum_add_distrib, List.sum_toFinset _ unique, List.map_map]
    exact List.sum_le_sum fun c member => charged c member
  have disjoint : Disjoint
      ((Finset.range x.state.validators.data.toList.length).filter (· ∉ indices)) indices :=
    Finset.disjoint_left.mpr fun i inside => (Finset.mem_filter.mp inside).2
  have gains := gainSum
    ((Finset.range x.state.validators.data.toList.length).filter (· ∉ indices) ∪ indices)
  rw [Finset.sum_union disjoint] at gains
  have losses := lossAt_sum_le indexableX events indices
  have rise : exitRiseAt head epoch last =
      (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
        if isActiveValidator v (getCurrentEpoch x.state) && decide (v.exitEpoch.toNat ≤ last) &&
            activeUnslashedAtEpoch u epoch i then
          effectiveAt u i - v.effectiveBalance.toNat
        else 0).sum +
      (charges.map fun c => effectiveAt u c.index - c.amount).sum := rfl
  rw [rise]
  omega

open Apriori.Internal in
/-- The rise of the exits at the end of a run before PQ is at most a gain and a loss.

The gain is that of the keys at the end outside the previous-only keys of `x`.

The loss is the one charged to the unslashed keys active at `x`, over the events of the run.

The run starts at a state reached from genesis and ends by epoch `high + 1`.

The last exit epoch counted is before the far future, so each exit counted at `x` is assigned. -/
theorem scheduledExitRise_le {g x u : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a run from `x` reaches `u`.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (head : Run config checks x u)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before PQ and by epoch `high + 1`.
    (early : u.fork < .pq) {high : Nat}
    (endEpoch : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : head.balanceEvents high = .ok events)
    -- The last exit epoch counted is before the far future.
    (last : Nat) (below : last < FAR_FUTURE_EPOCH.toNat) :
    scheduledExitRise head last ≤ gainWithoutPreviousOnly x u + lossCorrection x events :=
  exitRiseAt_le shared genesis head caps aligned early endEpoch (.inl rfl) replayed last below

/-- On a supported branch from Electra before PQ, the scheduled exits at its end are bounded.

The bound is four terms read at `x`, and the slashed exits at the end.

Those are part of the scheduled exits at the end, so only the unslashed part is bounded from `x`.

The terms at `x` are the scheduled exits, the gain budget, the loss budget and the queue bound.

The queue bound is the carries of both queues and their churns through `high + 3`.

The branch has at least two slots per epoch, and the preset keeps one increment in the upward band.

The window must end before the far future epoch. -/
theorem scheduledExitStake_le_of_supported {gloas : Bool} {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (head : Run config checks x u) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared head high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork) (early : u.fork < .pq)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat) :
    scheduledExitStake u (driftHorizon u high) ≤
      scheduledExitStake x (driftHorizon x high) + gainBudgetWith (config := config) gloas x high +
        lossBudgetWith (config := config) gloas x high +
        (exitBalanceCarry x + consolidationBalanceCarry x +
          (driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
            exitCapFor preset config gloas
              (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) +
          (driftHorizon x high + 2 -
              (consolidationQueueStart x - (getCurrentEpoch x.state).toNat)) *
            consolidationChurnFor preset config gloas
              (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))) +
        slashedExitStake u (high + 3) := by
  obtain ⟨genesis, -, caps, aligned, -, endEpoch, -, -, -⟩ := id supported
  obtain ⟨events, replayed⟩ := head.balanceEvents_ok_any_fork high
  have stake := scheduledExitStake_le_of_run shared genesis head early endEpoch below
  have rise := scheduledExitRise_le shared genesis head caps aligned early endEpoch
    replayed (high + 3) below
  have gain := Apriori.Internal.gainWithoutPreviousOnly_le_gainBudgetWith shared head high
    supported twoSlots
  have loss := lossCorrection_le_lossBudgetWith shared head supported twoSlots bands replayed
  have charges := departureCharges_le_of_supported shared head supported twoSlots electra
  unfold queueChargeBound at charges
  omega


/-! ## The slot that enters PQ -/

/-- The upgrade to PQ grows the scheduled exits of a window by at most its slashed exits.

The window ends at epoch `last`. -/
private theorem scheduledExitStake_upgradeToPq_add_le {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post)
    (horizon last : Nat) (ends : (getCurrentEpoch pre).toNat + horizon + 1 = last) :
    scheduledExitStake (⟨.pq, post⟩ : ForkedBeaconState preset) horizon +
        slashedExitStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) last ≤
      scheduledExitStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) horizon +
        slashedExitStake (⟨.pq, post⟩ : ForkedBeaconState preset) last := by
  have size := upgradeToPq_validators_size upgraded
  unfold scheduledExitStake slashedExitStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq upgraded, sum_map_eq_sum_range, sum_map_eq_sum_range,
    sum_map_eq_sum_range, sum_map_eq_sum_range]
  simp only [Array.length_toList, size]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i inside => ?_
  have inside := Finset.mem_range.mp inside
  obtain ⟨w, found, holds⟩ := upgradeToPq_validator upgraded (Array.getElem?_eq_getElem inside)
  simp only [Array.getElem?_toList, Array.getElem?_eq_getElem inside, found, Option.map_some,
    Option.getD_some]
  obtain ⟨balance, flag, activation, -, -, -, kept⟩ := migrated_facts holds
  have exit := fun active => (kept active).1
  rw [balance, flag]
  rw [← ends]
  by_cases active : isActiveValidator w (getCurrentEpoch pre) = true
  · -- An active validator was active before, with the same exit.
    have before : isActiveValidator pre.validators.data[i] (getCurrentEpoch pre) = true := by
      have same := exit active
      unfold isActiveValidator at active ⊢
      rwa [activation, same] at active
    rw [exit active]
    simp only [active, before]
    split_ifs <;> omega
  · -- An inactive validator counts nothing after, and its slashed exit was scheduled before.
    simp only [Bool.not_eq_true] at active
    simp only [active, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    split_ifs <;> simp_all

/-- The gain budget reads no PQ fork epoch. -/
private theorem gainBudgetWith_withoutPq (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) :
    gainBudgetWith (config := config.withoutPq) gloas x high =
      gainBudgetWith (config := config) gloas x high := by
  obtain ⟨r, p, i, c, cc, e, ec, d, cf, dc, ps⟩ :=
    plain_withoutPq (preset := preset) (config := config)
  obtain ⟨a, sc, sf, w, ef⟩ := paths_withoutPq (preset := preset) (config := config)
  have delay : config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY := rfl
  simp only [departureBudgetWith, windowPenaltiesWith, roundingBudgetWith, withdrawalBudgetWith,
    gainBudgetWith, activationBudgetWith, creditBudgetWith, windowIssuanceWith,
    consolidationTransfersWith, whistleblowerAllowanceAtWith, exitFlowAtWith,
    consolidationFlowAtWith, stakeCeilingAtWith, stakeFloorAtWith, stakeFloorWith,
    p, i, c, cc, e, ec, cf, dc, ps, a, sc, sf, w, ef, delay]

/-- The loss budget reads no PQ fork epoch. -/
private theorem lossBudgetWith_withoutPq (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) :
    lossBudgetWith (config := config.withoutPq) gloas x high =
      lossBudgetWith (config := config) gloas x high := by
  obtain ⟨r, p, i, c, cc, e, ec, d, cf, dc, ps⟩ :=
    plain_withoutPq (preset := preset) (config := config)
  obtain ⟨a, sc, sf, w, ef⟩ := paths_withoutPq (preset := preset) (config := config)
  have delay : config.withoutPq.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY := rfl
  simp only [lossBudgetWith, departureBudgetWith, windowPenaltiesWith, withdrawalBudgetWith,
    exitFlowAtWith, stakeCeilingAtWith, stakeFloorAtWith, stakeFloorWith,
    p, i, c, cc, e, ec, a, sc, sf, ef, delay]

/-- From Electra, the scheduled exits at the PQ entry state are at most a bound read at `x`.

The bound adds the slashed exits at the PQ entry state. -/
theorem scheduledExitStake_le_of_enterPq {g x s t : ForkedBeaconState preset}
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
    (guard : forkGuardAt config x high) :
    scheduledExitStake t (driftHorizon t high) ≤
      scheduledExitStake x (driftHorizon x high) + gainBudgetWith (config := config) true x high +
        lossBudgetWith (config := config) true x high +
        (exitBalanceCarry x + consolidationBalanceCarry x +
          (driftHorizon x high + 2 - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
            exitCapFor preset config true
              (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) +
          (driftHorizon x high + 2 -
              (consolidationQueueStart x - (getCurrentEpoch x.state).toNat)) *
            consolidationChurnFor preset config true
              (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
        slashedExitStake t (high + 3) := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  -- The Heze state meets the bound under the configuration without PQ.
  have bound := scheduledExitStake_le_of_supported (config := config.withoutPq) _ _
    supported twoSlots bands electra (show Fork.hegota < .pq by decide) below
  -- The budgets, the ceiling and both churns read no PQ fork epoch.
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  rw [gainBudgetWith_withoutPq, lossBudgetWith_withoutPq, ceiling] at bound
  change _ ≤ _ + _ + _ + (_ + _ + _ * exitCapFor preset config true _ +
    _ * consolidationChurnFor preset config true _) + _ at bound
  -- The upgrade grows the scheduled exits by at most the slashed exits at `t`.
  have epoch := getCurrentEpoch_upgradeToPq upgraded
  have upgrade := scheduledExitStake_upgradeToPq_add_le upgraded
    (driftHorizon (⟨.pq, post⟩ : ForkedBeaconState preset) high) (high + 3) (by
      simp only [driftHorizon, epoch] at window ⊢
      omega)
  rw [driftHorizon_upgradeToPq upgraded] at upgrade ⊢
  omega

end EthLib.Consensus.DirectSafety
