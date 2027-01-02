module

public import EthLib.Consensus.Proofs.EpochAccounting
public import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Totality.Supply

/-!
# Proposer rewards for a current-epoch attestation

Each newly earned flag adds the signer's base reward times the flag weight to the numerator.

Bound all the signers’ base rewards together by their share of the active balance.

On the mainnet and minimal presets this leaves room for every addition to the numerator.

The later change to the balance of the proposer has its own check.
-/

open EthLib.Consensus
open EthLib.Base
open EthLib.Base.Uint64

namespace EthLib.Consensus

variable {preset : Preset} {fork : EthLib.Base.Fork} {state : BeaconState preset fork}
variable {total per : Gwei} {indices : List ValidatorIndex}

/-! ## The effective balance of a selection -/

/-- The sum over distinct indices equals the registry sum with those positions marked. -/
private theorem marked_sum (validators : Array Validator) (distinct : indices.Nodup)
    (inside : ∀ i ∈ indices, i.toNat < validators.size) :
    (indices.map fun i => (validators[i.toNat]?.map (·.effectiveBalance.toNat)).getD 0).sum =
      sumMarked validators (markIndices validators.size indices) := by
  let marks := markIndices validators.size indices
  let term (j : Nat) := if (marks[j]?).getD false then
    (validators[j]?.map (·.effectiveBalance.toNat)).getD 0 else 0
  have on (i : ValidatorIndex) (mem : i ∈ indices) : marks[i.toNat]? = some true := by
    rw [getElem?_markIndices, ite_eq_left (inside i mem)]
    exact congrArg some (List.any_eq_true.mpr ⟨i, mem, by simp⟩)
  rw [sumMarked_eq_sum]
  -- Both lists contain every position whose marked balance is positive.
  refine Eq.trans (b := ((indices.map UInt64.toNat).map term).sum) ?_ ?_
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i mem
    simp only [Function.comp_def, term, on i mem, Option.getD_some, ↓reduceIte]
  · have unique : (indices.map UInt64.toNat).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (UInt64.toNat_inj.mp eq)) distinct
    apply sum_map_eq_of_nodup (f := term) unique List.nodup_range
    · intro j nonzero
      unfold term marks at nonzero
      rw [getElem?_markIndices] at nonzero
      by_cases bound : j < validators.size
      · by_cases test : (indices.any (·.toNat == j)) = true
        · obtain ⟨i, mem, equal⟩ := List.any_eq_true.mp test
          exact List.mem_map.mpr ⟨i, mem, beq_iff_eq.mp equal⟩
        · simp [bound, test] at nonzero
      · simp [bound] at nonzero
    · intro j nonzero
      by_cases below : j < validators.size
      · exact List.mem_range.mpr below
      · simp [term, marks, getElem?_markIndices, below] at nonzero

/-- All selected balances together fit within the total active balance. -/
private theorem selection_le_total
    (ok : getTotalActiveBalance state = .ok total) (distinct : indices.Nodup)
    (active : indices ⊆ getActiveValidatorIndices state (getCurrentEpoch state)) :
    (indices.map fun i =>
      (state.validators.data[i.toNat]?.map (·.effectiveBalance.toNat)).getD 0).sum ≤
      total.toNat := by
  obtain ⟨_, fits, value⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok ok)
  have maxNat (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
    simp only [UInt64.max_def, UInt64.le_iff_toNat_le]
    split <;> omega
  rw [marked_sum _ distinct (fun _ mem => lt_size_of_mem_getActiveValidatorIndices (active mem)),
    value, maxNat, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  rw [sumMarked_eq_sum, sumMarked_eq_sum]
  apply sum_map_le_sum_map
  intro j member
  simp only [getElem?_markIndices, ite_eq_left (List.mem_range.mp member), Option.getD_some]
  split
  · rename_i test
    obtain ⟨i, mem, equal⟩ := List.any_eq_true.mp test
    exact Nat.le_of_eq (ite_eq_left (List.any_eq_true.mpr ⟨i, active mem, equal⟩)).symm
  · exact Nat.zero_le _

/-! ## The checked reward budget -/

/-- The square root of a 64-bit total fits in 32 bits. -/
private theorem active_root_lt (total : Gwei) :
    (integerSquareroot total).toNat < 2 ^ 32 := by
  obtain ⟨square, _⟩ := integerSquareroot_spec total
  by_contra exceeds
  have limit := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_not_lt exceeds) 2) square
  exact Nat.not_le_of_gt total.toNat_lt limit

/-- The reward per increment exists and even the pooled product fits in 64 bits. -/
private theorem pooled_budget
    -- Dividing the total into whole increments needs a positive unit.
    (pos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rate calculation multiplies the increment by the factor before dividing.
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- This bound on the factor keeps its product with the adjusted root below 2^64.
    (small : preset.BASE_REWARD_FACTOR.toNat < 2 ^ 32)
    -- The library applies a floor of one increment to the total.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat) :
    -- The checked per-increment amount is defined.
    ∃ rate, getBaseRewardPerIncrement preset total = .ok rate ∧
      -- Pooling all increments still respects the square root bound.
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * rate.toNat ≤
        ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat ∧
      -- The bound itself fits.
      ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 := by
  have lowTotal := Nat.lt_of_lt_of_le pos low
  have rootSmall := active_root_lt total
  have positive : 0 < (integerSquareroot total).toNat := by
    obtain ⟨_, hi⟩ := integerSquareroot_spec total
    by_contra h
    rw [show (integerSquareroot total).toNat = 0 by omega] at hi
    omega
  let d := preset.EFFECTIVE_BALANCE_INCREMENT
  let factor := preset.BASE_REWARD_FACTOR
  let r := integerSquareroot total
  have nz : integerSquareroot total ≠ 0 := fun eq => by
    rw [eq, UInt64.toNat_zero] at positive; omega
  refine ⟨d * factor / r, ?_, ?_, ?_⟩
  · simp [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nz, Except.mapError, d, factor, r]
  · rw [UInt64.toNat_div, (mulChecked_ok_iff.mp (mulChecked_of_lt fits)).2,
      toNat_integerSquareroot, Nat.mul_comm (Nat.sqrt total.toNat + 2) _]
    exact div_mul_div_sqrt_le lowTotal factor.toNat
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
      (show (integerSquareroot total).toNat + 2 ≤ 2 ^ 32 + 1 by omega)
      (show preset.BASE_REWARD_FACTOR.toNat ≤ 2 ^ 32 - 1 by omega)) (by omega)

/-! ## Reading the rewards -/

/-- The number of increments lost is the number of whole increments in all the remainders. -/
private theorem pooled_increments (d : Nat) (positive : 0 < d) (amounts : List Nat) :
    (amounts.map (· / d)).sum + (amounts.map (· % d)).sum / d = amounts.sum / d := by
  have split : d * (amounts.map (· / d)).sum + (amounts.map (· % d)).sum = amounts.sum := by
    rw [← sum_map_mul_left, ← sum_map_add]
    simp only [Nat.div_add_mod]
    change (amounts.map id).sum = amounts.sum
    rw [List.map_id]
  rw [← split, Nat.mul_add_div positive]

/-- If the sum fits, every checked product in the list succeeds. -/
private theorem reward_list
    -- From Altair each whole increment earns a common rate.
    (altair : .altair ≤ fork)
    -- The checked division by the increment must succeed.
    (nonzero : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Supply the common rate returned for this total.
    (rate : getBaseRewardPerIncrement preset total = .ok per)
    -- Each selected index names a record.
    (inside : ∀ i ∈ indices, i.toNat < state.validators.data.size) :
    -- Compute the number of whole increments separately for each validator.
    let units := fun i : ValidatorIndex =>
      (state.validators.data[i.toNat]?.map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The sum of the products fits in 64 bits.
    (indices.map units).sum * per.toNat < 2 ^ 64 →
    -- The calls succeed and give that sum.
    ∃ rewards, indices.mapM (getBaseReward state total) = .ok rewards ∧
      (rewards.map UInt64.toNat).sum = (indices.map units).sum * per.toNat := by
  intro units
  induction indices with
  | nil => exact fun _ => ⟨[], rfl, by simp⟩
  | cons i rest ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mul]
    intro bound
    obtain ⟨rewards, success, value⟩ := ih (fun j mem => inside j (by simp [mem])) (by omega)
    have below := inside i (by simp)
    let v := state.validators.data[i.toNat]
    let count := v.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT
    have counted : count.toNat = units i := by
      simp [count, units, Array.getElem?_eq_getElem below, UInt64.toNat_div, v]
    have product := mulChecked_of_lt (a := count) (b := per) (by rw [counted]; omega)
    have one : getBaseReward state total i = .ok (count * per) := by
      have found : getValidator state i = .ok v := by
        simp [getValidator, Array.getElem?_eq_getElem below, v]
      have division : divChecked v.effectiveBalance preset.EFFECTIVE_BALANCE_INCREMENT =
          .ok count := by simp [divChecked, nonzero, count]
      unfold count at division product ⊢
      simp only [getBaseReward, *, ↓reduceIte, bind, Except.bind, liftArith, Except.mapError]
    refine ⟨count * per :: rewards, ?_, ?_⟩
    · rw [List.mapM_cons, one, success]
      rfl
    · rw [List.map_cons, List.sum_cons, value, (mulChecked_ok_iff.mp product).2, counted]

/-- The sum of active base rewards fits, with an exact correction for pooling remainders. -/
theorem getBaseReward_sum_of_active
    -- The calculation in whole increments applies from Altair.
    (altair : .altair ≤ fork)
    -- The increment is the divisor used to round each balance.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rate calculation multiplies the increment by the factor before dividing.
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- This bound on the factor keeps its product with the adjusted root below 2^64.
    (small : preset.BASE_REWARD_FACTOR.toNat < 2 ^ 32)
    -- The state gives the total active balance.
    (ok : getTotalActiveBalance state = .ok total)
    -- Each selected balance can count toward the total only once.
    (distinct : indices.Nodup)
    -- Only active validators contribute to the total in this state.
    (active : indices ⊆ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- Look up each effective balance before rounding it to whole increments.
    let amounts := indices.map fun i =>
      (state.validators.data[i.toNat]?.map (·.effectiveBalance.toNat)).getD 0
    let d := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- The common rate and every base reward compute.
    ∃ rate rewards, getBaseRewardPerIncrement preset total = .ok rate ∧
      indices.mapM (getBaseReward state total) = .ok rewards ∧
      -- Pooling balances adds a reward for each whole increment in their remainders.
      let paid := (rewards.map UInt64.toNat).sum
      let pooled := amounts.sum / d * rate.toNat
      let remainders := (amounts.map (· % d)).sum
      paid + remainders / d * rate.toNat = pooled ∧
      -- This identifies exactly when pooling leaves the reward unchanged.
      (paid = pooled ↔ rate.toNat = 0 ∨ remainders < d) ∧
      -- Even the pooled product fits, with a bound depending only on total and factor.
      pooled ≤ ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat ∧
      ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 := by
  intro amounts d
  have low := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok ok))
  obtain ⟨rate, computed, ceiling, fits64⟩ := pooled_budget positive fits small low
  have selected : amounts.sum ≤ total.toNat := selection_le_total ok distinct active
  have bound := Nat.le_trans (Nat.mul_le_mul_right rate.toNat
    (Nat.div_le_div_right (c := d) selected)) ceiling
  have split := congrArg (· * rate.toNat) (pooled_increments d positive amounts)
  simp only [Nat.add_mul] at split
  have room : (amounts.map (· / d)).sum * rate.toNat < 2 ^ 64 := by omega
  have nz : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
    intro zero
    rw [zero, UInt64.toNat_zero] at positive
    omega
  -- The total bound covers every partial sum, so it also covers each checked product.
  have all := reward_list (state := state) (indices := indices) altair nz computed
    (fun _ mem => lt_size_of_mem_getActiveValidatorIndices (active mem))
  unfold amounts at room
  rw [List.map_map] at room
  obtain ⟨rewards, reads, value⟩ := all room
  have paid : (rewards.map UInt64.toNat).sum = (amounts.map (· / d)).sum * rate.toNat := by
    rw [List.map_map]
    exact value
  refine ⟨rate, rewards, computed, reads, ?_⟩
  dsimp only
  rw [paid]
  refine ⟨split, ?_, bound, fits64⟩
  rw [← split, Nat.left_eq_add, Nat.mul_eq_zero, Nat.div_eq_zero_iff]
  omega

/-! ## The flags of one attestation -/

variable {earned : List UInt64}

/-- Add fixed nonnegative amounts in a checked fold over distinct inputs.

Each step preserves the readiness of all other inputs. -/
private theorem fold_amounts {α σ : Type} {xs : List α}
    {step : σ × Gwei → α → Except TransitionError (σ × Gwei)}
    -- Per-item readiness predicate and nonnegative reward increment.
    (ready : σ → α → Prop) (amount : α → Nat)
    -- Each step succeeds within 64 bits and preserves readiness for all other items.
    (advance : ∀ old n i, ready old i → n.toNat + amount i < 2 ^ 64 →
      ∃ new m, step (old, n) i = .ok (new, m) ∧ m.toNat = n.toNat + amount i ∧
        ∀ j, j ≠ i → ready old j → ready new j)
    -- Distinct items, all initially ready.
    (distinct : xs.Nodup) {start : σ} (holds : ∀ i ∈ xs, ready start i)
    -- The total accumulated amount fits in UInt64.
    {initial : Gwei} (fits : initial.toNat + (xs.map amount).sum < 2 ^ 64) :
    -- The fold succeeds and adds the exact sum of increments.
    ∃ final n, xs.foldlM step (start, initial) = .ok (final, n) ∧
      n.toNat = initial.toNat + (xs.map amount).sum := by
  induction xs generalizing start initial with
  | nil => exact ⟨start, initial, rfl, by simp⟩
  | cons i rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons] at fits ⊢
    obtain ⟨new, m, first, value, kept⟩ :=
      advance start initial i (holds i List.mem_cons_self) (by omega)
    obtain ⟨final, n, folded, sum⟩ := ih (start := new) (initial := m) unique
      (fun j mem => kept j (fun eq => absent (eq ▸ mem)) (holds j (List.mem_cons_of_mem i mem)))
      (by omega)
    refine ⟨final, n, ?_, by omega⟩
    rw [List.foldlM_cons, first]
    exact folded

/-- The charge for a byte uses its original bits, even though the fold sets them in order. -/
private theorem set_earned_flags {i : ValidatorIndex} {base : Gwei}
    (based : getBaseReward state total i = .ok base) (flags : ParticipationFlags) (n : Gwei)
    (fits : n.toNat + newFlagsNumerator earned flags base < 2 ^ 64) :
    ∃ new m, (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
        (addFlagReward state total earned i) (flags, n) = .ok (new, m) ∧
      m.toNat = n.toNat + newFlagsNumerator earned flags base := by
  let amount (f : Fin PARTICIPATION_FLAG_WEIGHTS.length) :=
    if f.val.toUInt64 ∈ earned ∧ hasFlag flags f.val.toUInt64 = false then
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[f].toNat else 0
  refine fold_amounts (start := flags) (initial := n) (step := addFlagReward state total earned i)
    (fun old f => hasFlag old f.val.toUInt64 = hasFlag flags f.val.toUInt64)
    amount ?_ (List.nodup_finRange _) (fun _ _ => rfl) fits
  intro old start flag same room
  unfold amount at room ⊢
  by_cases add : flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false
  · rw [ite_eq_left add] at room ⊢
    have product := (mulChecked_ok_iff.mp (mulChecked_of_lt (a := base)
      (b := PARTICIPATION_FLAG_WEIGHTS[flag]) (by omega))).2
    refine ⟨addFlag old flag.val.toUInt64, start + base * PARTICIPATION_FLAG_WEIGHTS[flag],
      addFlagReward_eq_ok_iff.mpr ?_, ?_, ?_⟩
    · rw [same, ite_eq_left add]
      exact ⟨base, based, room, rfl⟩
    · rw [toNat_add_of_lt (by rw [product]; exact room), product]
    · intro other different unchanged
      exact (hasFlag_addFlag_of_ne old different).trans unchanged
  · rw [ite_eq_right add]
    refine ⟨old, start, addFlagReward_eq_ok_iff.mpr ?_, by simp, fun _ _ h => h⟩
    rw [same, ite_eq_right add]

variable {base : ValidatorIndex → Gwei} {participation : EpochParticipation preset fork}
    {initial : Gwei}

/-- The full fold succeeds when the array covers the attesters and the exact numerator fits. -/
private theorem set_attesters
    -- The attester indices are distinct.
    (distinct : indices.Nodup)
    -- Every attester has a base reward.
    (based : ∀ i ∈ indices, getBaseReward state total i = .ok (base i))
    -- Every attester index lies in the participation array.
    (covered : ∀ i ∈ indices, i.toNat < participation.data.size)
    -- The accumulated numerator fits in UInt64.
    (fits : initial.toNat + (indices.map fun i =>
      newFlagsNumerator earned (participation.data[i.toNat]?.getD 0) (base i)).sum < 2 ^ 64) :
    -- The fold succeeds and adds the exact new-flags numerator.
    ∃ updated n, indices.foldlM (addAttesterFlags state total earned) (participation, initial) =
        .ok (updated, n) ∧
      n.toNat = initial.toNat + (indices.map fun i =>
        newFlagsNumerator earned (participation.data[i.toNat]?.getD 0) (base i)).sum := by
  let old (i : ValidatorIndex) := participation.data[i.toNat]?.getD 0
  refine fold_amounts (start := participation) (initial := initial)
    (step := addAttesterFlags state total earned)
    (fun p i => p.data[i.toNat]? = some (old i) ∧ getBaseReward state total i = .ok (base i))
    (fun i => newFlagsNumerator earned (old i) (base i)) ?_ distinct ?_ fits
  · intro p n i ready room
    obtain ⟨inside, eq⟩ := Array.getElem?_eq_some_iff.mp ready.1
    obtain ⟨new, m, folded, value⟩ := set_earned_flags ready.2 (old i) n room
    let next : EpochParticipation preset fork :=
      ⟨p.data.set i.toNat new inside, by simpa using p.bound⟩
    refine ⟨next, m, ?_, value, ?_⟩
    · simp only [addAttesterFlags, inside, ↓reduceDIte, eq, folded, bind, Except.bind,
        pure, Except.pure, next]
    · intro j different kept
      have apart : i.toNat ≠ j.toNat := fun h => different (UInt64.toNat_inj.mp h.symm)
      exact ⟨(Array.getElem?_set_ne inside apart).trans kept.1, kept.2⟩
  · intro i mem
    exact ⟨by simp [old, Array.getElem?_eq_getElem (covered i mem)], based i mem⟩

/-- Given the base rewards, two conditions characterize success for any starting numerator.

Every attester needs an entry, and the earned sum must fit alongside the starting numerator. -/
theorem foldlM_addAttesterFlags_ok_iff_of_baseRewards
    -- The attester indices are distinct.
    (distinct : indices.Nodup)
    -- Every attester has a base reward.
    (based : ∀ i ∈ indices, getBaseReward state total i = .ok (base i)) :
    -- Total newly earned numerator read from the initial participation array.
    let amount := (indices.map fun i =>
      newFlagsNumerator earned (participation.data[i.toNat]?.getD 0) (base i)).sum
    -- Fold over the attester list.
    let run := indices.foldlM (addAttesterFlags state total earned) (participation, initial)
    -- The fold succeeds iff every attester is in range and the sum fits in UInt64.
    ((∃ result, run = .ok result) ↔
      (∀ i ∈ indices, i.toNat < participation.data.size) ∧ initial.toNat + amount < 2 ^ 64) ∧
    -- Any successful fold outputs the exact incremented numerator.
    (∀ result, run = .ok result → result.2.toNat = initial.toNat + amount) := by
  intro amount run
  have read {result} (ok : run = .ok result) :
      (∀ i ∈ indices, i.toNat < participation.data.size) ∧
      result.2.toNat = initial.toNat + amount := by
    have unique : (indices.map UInt64.toNat).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (UInt64.toNat_inj.mp eq)) distinct
    obtain ⟨_, shares, named, facts, sum⟩ := foldlM_addAttesterFlags unique ok
    constructor
    · rw [← named, List.forall_mem_map]
      exact fun share mem => (Array.getElem?_eq_some_iff.mp (facts share mem).1).1
    · rw [sum]
      unfold amount
      rw [← named, List.map_map]
      congr 2
      apply List.map_congr_left
      intro share mem
      obtain ⟨found, used⟩ := facts share mem
      have inList : share.1 ∈ indices := named ▸ List.mem_map_of_mem mem
      simp only [Function.comp_apply, found, Option.getD_some, newFlagsNumerator]
      congr 1
      apply List.map_congr_left
      intro flag _
      split
      · rename_i add
        rw [Except.ok.inj ((used flag add.1 add.2).symm.trans (based share.1 inList))]
      · rfl
  refine ⟨⟨?_, ?_⟩, fun _ ok => (read ok).2⟩
  · rintro ⟨result, ok⟩
    exact ⟨(read ok).1, by rw [← (read ok).2]; exact result.2.toNat_lt⟩
  · rintro ⟨inside, fits⟩
    obtain ⟨updated, n, ok, _⟩ := set_attesters (initial := initial) (earned := earned)
      distinct based inside fits
    exact ⟨(updated, n), ok⟩

/-- The three weights sum to 54. Each weight can contribute at most once. -/
private theorem newFlagsNumerator_le (flags : ParticipationFlags) (reward : Gwei) :
    newFlagsNumerator earned flags reward ≤ reward.toNat * 54 := by
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map
      (fun f => PARTICIPATION_FLAG_WEIGHTS[f].toNat)).sum = 54 := by rfl
  unfold newFlagsNumerator
  rw [← weights, ← sum_map_mul_left]
  refine sum_map_le_sum_map fun f _ => ?_
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- For a current-epoch attestation the flag fold needs no individual balance cap.

The total and attester reads must succeed, and participation must cover the attesters.

The bound uses only their base rewards. -/
theorem foldlM_addAttesterFlags_of_current
    {attestation : Attestation preset fork}
    -- The state is at Altair or later.
    (altair : .altair ≤ fork)
    -- Use the mainnet or minimal preset.
    (named : preset = Preset.mainnet ∨ preset = Preset.minimal)
    -- The attestation belongs to the current epoch.
    (current : computeEpochAtSlot preset attestation.data.slot = getCurrentEpoch state)
    -- The attesting indices read successfully.
    (listed : getAttestingIndices state attestation = .ok indices)
    -- The total active balance reads successfully.
    (ok : getTotalActiveBalance state = .ok total)
    -- The participation array holds every signer.
    (covered : ∀ i ∈ indices, i.toNat < (state.currentEpochParticipation altair).data.size)
    -- The flag indices earned by the attestation.
    (earned : List UInt64) :
    -- Current epoch participation before the fold.
    let p := state.currentEpochParticipation altair
    ∃ (base : ValidatorIndex → Gwei) (updated : EpochParticipation preset fork) (n : Gwei),
      -- All the base reward reads and both nested folds succeed.
      (∀ i ∈ indices, getBaseReward state total i = .ok (base i)) ∧
      indices.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (updated, n) ∧
      -- Read the exact numerator from the original flags.
      n.toNat = (indices.map fun i =>
        newFlagsNumerator earned (p.data[i.toNat]?.getD 0) (base i)).sum ∧
      -- The weights sum to 54. The active total bounds the sum of the base rewards.
      let sum := (indices.map fun i => (base i).toNat).sum
      n.toNat ≤ sum * 54 ∧
      sum * 54 ≤ ((integerSquareroot total).toNat + 2) * (64 * 54) ∧
      ((integerSquareroot total).toNat + 2) * (64 * 54) < 2 ^ 64 := by
  intro p
  have constants : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 ∧
      preset.BASE_REWARD_FACTOR.toNat = 64 := by
    rcases named with rfl | rfl <;>
      change 0 < 1000000000 ∧ 1000000000 * 64 < 2 ^ 64 ∧ 64 = (64 : Nat) <;> omega
  obtain ⟨positive, fits, factor⟩ := constants
  -- The signer list is strictly increasing and belongs to the epoch of the vote's slot.
  have distinct : indices.Nodup := (getAttestingIndices_sorted listed).imp UInt64.ne_of_lt
  have active : indices ⊆ getActiveValidatorIndices state (getCurrentEpoch state) := by
    rw [← current]
    exact fun {_} mem => mem_getActiveValidatorIndices_of_getAttestingIndices listed mem
  obtain ⟨_, rewards, _, reads, split, _, bound, _⟩ :=
    getBaseReward_sum_of_active altair positive fits (by omega) ok distinct active
  -- Every lookup succeeds, so the fallback is never read on a selected index.
  let base (i : ValidatorIndex) := (getBaseReward state total i).toOption.getD 0
  have based (i : ValidatorIndex) (mem : i ∈ indices) :
      getBaseReward state total i = .ok (base i) := by
    obtain ⟨reward, read⟩ := mapM_ok_of_mem reads i mem
    simp [base, read, Except.toOption]
  have same : rewards = indices.map base := Except.ok.inj (reads.symm.trans (mapM_eq_ok_map based))
  let sum := (indices.map fun i => (base i).toNat).sum
  have paid : sum ≤ ((integerSquareroot total).toNat + 2) * 64 := by
    rw [factor] at bound
    rw [same, List.map_map] at split
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq split) bound)
  have root := active_root_lt total
  have room : ((integerSquareroot total).toNat + 2) * (64 * 54) < 2 ^ 64 := by omega
  let amount := (indices.map fun i => newFlagsNumerator earned (p.data[i.toNat]?.getD 0)
    (base i)).sum
  have weighted : amount ≤ sum * 54 := by
    unfold sum
    rw [← sum_map_mul_right]
    exact sum_map_le_sum_map fun _ _ => newFlagsNumerator_le _ _
  obtain ⟨succeeds, exactSum⟩ := foldlM_addAttesterFlags_ok_iff_of_baseRewards
    (earned := earned) (participation := p) (initial := 0) distinct based
  obtain ⟨⟨updated, n⟩, folded⟩ := succeeds.mpr ⟨covered, by
    change (0 : UInt64).toNat + amount < 2 ^ 64
    rw [UInt64.toNat_zero]
    omega⟩
  have value : n.toNat = amount := by
    simpa only [UInt64.toNat_zero, Nat.zero_add] using exactSum _ folded
  have upper : sum * 54 ≤ ((integerSquareroot total).toNat + 2) * (64 * 54) := by omega
  exact ⟨base, updated, n, based, folded, value, value ▸ weighted, upper, room⟩

end EthLib.Consensus
