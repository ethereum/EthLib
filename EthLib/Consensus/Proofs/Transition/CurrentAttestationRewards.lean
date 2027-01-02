module

public import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.EpochAccounting
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.Totality.Supply

/-!
# The proposer reward numerator of a current-epoch attestation

Each newly earned flag adds the signer's base reward times the flag weight to the numerator.

The base rewards of distinct active validators sum to at most the factor times (root + 2).

The root is of the total active balance, so under preset bounds a current-epoch numerator fits.
-/

@[expose] public section

open EthLib.Base
open EthLib.Base.Uint64
open EthLib.Consensus.Models

namespace EthLib.Consensus

variable {preset : Preset} {fork : EthLib.Base.Fork} {state : BeaconState preset fork}
variable {total : Gwei} {indices : List ValidatorIndex} {earned : List UInt64}

/-! ## The base rewards of distinct active validators -/

/-- The effective balances of distinct active validators sum to at most the total active balance. -/
private theorem sum_balanceAt_le_total
    (ok : getTotalActiveBalance state = .ok total) (distinct : indices.Nodup)
    (active : ∀ i ∈ indices, i ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    (indices.map fun i => balanceAt state i.toNat).sum ≤ total.toNat := by
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok ok)
  rw [← List.sum_toFinset _ distinct, value]
  exact le_max_of_le_right (stake_mono fun i mem =>
    List.mem_toFinset.mpr (active _ (List.mem_toFinset.mp mem)))

/-- From Altair, the base rewards of distinct active validators sum to at most a root bound.

The bound is the reward factor times (root + 2), for the root of the total active balance.

The preset bounds are assumptions, which mainnet and minimal satisfy. -/
theorem getBaseReward_sum_le_of_active
    -- The fork is Altair or later, where each whole increment earns a common rate.
    (altair : .altair ≤ fork)
    -- The increment divides each balance, so it must be positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rate multiplies the increment by the factor before dividing by the root.
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The factor times the root plus 2 then fits in 64 bits, since the root is below `2^32`.
    (small : preset.BASE_REWARD_FACTOR.toNat < 2 ^ 32)
    -- The state gives the total active balance.
    (ok : getTotalActiveBalance state = .ok total)
    -- Each validator counts once.
    (distinct : indices.Nodup)
    -- Each validator is active in the current epoch.
    (active : ∀ i ∈ indices, i ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- Each base reward succeeds.
    ∃ base : ValidatorIndex → Gwei, (∀ i ∈ indices, getBaseReward state total i = .ok (base i)) ∧
      -- Together they are at most the root bound.
      (indices.map fun i => (base i).toNat).sum ≤
        ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat := by
  have low := le_getTotalBalance (getTotalActiveBalance_ok ok)
  obtain ⟨per, perOk, perValue⟩ := getBaseRewardPerIncrement_eq positive fits low
  have totalPositive : 0 < total.toNat :=
    Nat.lt_of_lt_of_le positive (UInt64.le_iff_toNat_le.mp low)
  have nonzero : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at positive
    omega
  -- Rounding each balance down pays at most the reward of the rounded total.
  have pooled : (indices.map fun i =>
      balanceAt state i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat).sum ≤
      ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat := by
    rw [sum_map_mul_right, toNat_integerSquareroot, Nat.mul_comm _ preset.BASE_REWARD_FACTOR.toNat]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (sum_map_div_le _ _ indices)) ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.div_le_div_right (sum_balanceAt_le_total ok distinct active))) ?_
    rw [perValue]
    exact div_mul_div_sqrt_le totalPositive _
  have root : (integerSquareroot total).toNat < 2 ^ 32 := by
    rw [toNat_integerSquareroot]
    exact Nat.sqrt_lt'.mpr total.toNat_lt
  have room : ((integerSquareroot total).toNat + 2) * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.add_lt_add_right root 2))
      (Nat.le_pred_of_lt small)) (by decide)
  let base (i : ValidatorIndex) : Gwei :=
    (state.validators.data[i.toNat]?.map (·.effectiveBalance)).getD 0 /
      preset.EFFECTIVE_BALANCE_INCREMENT * per
  -- Each product is part of the sum, so it fits and the checked calls succeed.
  have each (i : ValidatorIndex) (mem : i ∈ indices) :
      getBaseReward state total i = .ok (base i) ∧
        (base i).toNat =
          balanceAt state i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat := by
    have inside := lt_size_of_mem_getActiveValidatorIndices (active i mem)
    have found := Array.getElem?_eq_getElem inside
    have balance :
        balanceAt state i.toNat = state.validators.data[i.toNat].effectiveBalance.toNat := by
      simp only [balanceAt, found, Option.map_some, Option.getD_some]
    have term := List.le_sum_of_mem (List.mem_map_of_mem (f := fun i =>
      balanceAt state i.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat) mem)
    have lt : (state.validators.data[i.toNat].effectiveBalance /
        preset.EFFECTIVE_BALANCE_INCREMENT).toNat * per.toNat < 2 ^ 64 := by
      rw [UInt64.toNat_div, ← balance]
      omega
    refine ⟨?_, ?_⟩
    · simp only [base, found, Option.map_some, Option.getD_some, getBaseReward, getValidator,
        altair, ↓reduceIte, perOk, liftArith, divChecked, nonzero, mulChecked_of_lt lt, bind,
        Except.bind, Except.mapError]
    · simp only [base, found, Option.map_some, Option.getD_some]
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt lt, UInt64.toNat_div, balance]
  refine ⟨base, fun i mem => (each i mem).1, ?_⟩
  rw [List.map_congr_left fun i mem => (each i mem).2]
  exact pooled

/-! ## The flags of one attestation -/

/-- A checked fold over distinct keys adds the amount of each input when the sum fits.

Each step from a ready input adds its amount and keeps ready the inputs of other keys. -/
private theorem foldlM_exists_ok_of_distinct_sum {α σ : Type}
    {step : σ × Gwei → α → Except TransitionError (σ × Gwei)}
    (key : α → Nat) (Ready : σ → α → Prop) (amount : α → Nat)
    -- Each step from a ready input succeeds within 64 bits and keeps the other keys ready.
    (advance : ∀ last counter x, Ready last x → counter.toNat + amount x < 2 ^ 64 →
      ∃ next counter', step (last, counter) x = .ok (next, counter') ∧
        counter'.toNat = counter.toNat + amount x ∧
        ∀ y, key y ≠ key x → Ready last y → Ready next y) :
    -- The keys are distinct and every input starts ready.
    ∀ (xs : List α) (start : σ) (counter : Gwei), (xs.map key).Nodup →
      (∀ x ∈ xs, Ready start x) →
      -- The counter plus all the amounts fits in 64 bits.
      counter.toNat + (xs.map amount).sum < 2 ^ 64 →
      -- The fold succeeds and adds the sum of the amounts.
      ∃ out counter', xs.foldlM step (start, counter) = .ok (out, counter') ∧
        counter'.toNat = counter.toNat + (xs.map amount).sum
  | [], start, counter, _, _, _ => ⟨start, counter, rfl, by simp⟩
  | x :: rest, start, counter, distinct, ready, fits => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.map_cons, List.sum_cons] at fits ⊢
    obtain ⟨next, middle, stepped, value, keeps⟩ :=
      advance start counter x (ready x List.mem_cons_self) (by omega)
    obtain ⟨out, counter', folded, sum⟩ :=
      foldlM_exists_ok_of_distinct_sum key Ready amount advance rest next middle distinct.2
        (fun y mem => keeps y (fun same => distinct.1 (same ▸ List.mem_map_of_mem mem))
          (ready y (List.mem_cons_of_mem _ mem))) (by omega)
    refine ⟨out, counter', ?_, by omega⟩
    rw [List.foldlM_cons, stepped]
    exact folded

/-- The numerator of one attester reads its original flags, even though the fold sets them. -/
private theorem foldlM_addFlagReward_exact {i : ValidatorIndex} {base : Gwei}
    (based : getBaseReward state total i = .ok base) (flags : ParticipationFlags) (n : Gwei)
    (fits : n.toNat + newFlagsNumerator earned flags base < 2 ^ 64) :
    ∃ new m, (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
        (addFlagReward state total earned i) (flags, n) = .ok (new, m) ∧
      m.toNat = n.toNat + newFlagsNumerator earned flags base := by
  refine foldlM_exists_ok_of_distinct_sum (step := addFlagReward state total earned i) Fin.val
    (fun old f => hasFlag old f.val.toUInt64 = hasFlag flags f.val.toUInt64)
    (fun f => if f.val.toUInt64 ∈ earned ∧ hasFlag flags f.val.toUInt64 = false then
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[f].toNat else 0) ?_ _ flags n
    ((List.nodup_finRange _).map Fin.val_injective) (fun _ _ => rfl) fits
  intro old start flag same room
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
      exact (hasFlag_addFlag_of_ne old (Fin.ne_of_val_ne different)).trans unchanged
  · rw [ite_eq_right add]
    refine ⟨old, start, addFlagReward_eq_ok_iff.mpr ?_, by simp, fun _ _ h => h⟩
    rw [same, ite_eq_right add]

variable {base : ValidatorIndex → Gwei} {participation : EpochParticipation preset fork}
    {initial : Gwei}

/-- A successful fold reaches every attester and adds the numerator read from its old flags. -/
private theorem foldlM_addAttesterFlags_toNat_of_baseRewards
    -- Each attester is named once.
    (distinct : (indices.map UInt64.toNat).Nodup)
    -- Every attester has a base reward.
    (based : ∀ i ∈ indices, getBaseReward state total i = .ok (base i))
    {result : EpochParticipation preset fork × Gwei}
    -- The fold over the attesters succeeds with `result`.
    (ok : indices.foldlM (addAttesterFlags state total earned) (participation, initial) =
      .ok result) :
    -- Every attester is in the array.
    (∀ i ∈ indices, i.toNat < participation.data.size) ∧
      -- The numerator gains the weights newly earned, read from the old flags.
      result.2.toNat = initial.toNat + (indices.map fun i =>
        newFlagsNumerator earned (participation.data[i.toNat]?.getD 0) (base i)).sum := by
  obtain ⟨_, shares, named, facts, sum⟩ := foldlM_addAttesterFlags distinct ok
  constructor
  · rw [← named, List.forall_mem_map]
    exact fun share mem => (Array.getElem?_eq_some_iff.mp (facts share mem).1).1
  · rw [sum, ← named, List.map_map]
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

/-- Given the base rewards, the flag fold succeeds exactly when two conditions hold.

Every attester has an entry, and the numerator plus the newly earned weights fits in 64 bits. -/
theorem foldlM_addAttesterFlags_ok_iff_of_baseRewards
    -- Each attester is named once.
    (distinct : (indices.map UInt64.toNat).Nodup)
    -- Every attester has a base reward.
    (based : ∀ i ∈ indices, getBaseReward state total i = .ok (base i)) :
    -- The fold over the attesters succeeds exactly when two conditions hold.
    (∃ result, indices.foldlM (addAttesterFlags state total earned) (participation, initial) =
        .ok result) ↔
      -- Every attester is in the array.
      (∀ i ∈ indices, i.toNat < participation.data.size) ∧
        -- The numerator plus the weights newly earned, read from the old flags, fits in 64 bits.
        initial.toNat + (indices.map fun i =>
          newFlagsNumerator earned (participation.data[i.toNat]?.getD 0) (base i)).sum <
            2 ^ 64 := by
  constructor
  · rintro ⟨result, ok⟩
    obtain ⟨inside, value⟩ := foldlM_addAttesterFlags_toNat_of_baseRewards distinct based ok
    exact ⟨inside, value ▸ result.2.toNat_lt⟩
  · rintro ⟨inside, fits⟩
    -- An attester is ready while its entry is untouched and its base reward reads.
    let Ready (p : EpochParticipation preset fork) (i : ValidatorIndex) : Prop :=
      p.data[i.toNat]? = participation.data[i.toNat]? ∧ i.toNat < participation.data.size ∧
        getBaseReward state total i = .ok (base i)
    have advance : ∀ p n i, Ready p i → n.toNat + newFlagsNumerator earned
        (participation.data[i.toNat]?.getD 0) (base i) < 2 ^ 64 →
        ∃ next m, addAttesterFlags state total earned (p, n) i = .ok (next, m) ∧
          m.toNat = n.toNat + newFlagsNumerator earned (participation.data[i.toNat]?.getD 0)
            (base i) ∧
          ∀ j, j.toNat ≠ i.toNat → Ready p j → Ready next j := by
      intro p n i ready room
      obtain ⟨same, below, read⟩ := ready
      have present : participation.data[i.toNat]? = some participation.data[i.toNat] :=
        Array.getElem?_eq_getElem below
      obtain ⟨here, eq⟩ := Array.getElem?_eq_some_iff.mp (same.trans present)
      rw [present, Option.getD_some] at room ⊢
      obtain ⟨new, m, folded, value⟩ := foldlM_addFlagReward_exact read _ n room
      refine ⟨⟨p.data.set i.toNat new here, by simpa using p.bound⟩, m, ?_, value, ?_⟩
      · simp only [addAttesterFlags, here, ↓reduceDIte, eq, folded, bind, Except.bind, pure,
          Except.pure]
      · intro j different kept
        exact ⟨(Array.getElem?_set_ne here (Ne.symm different)).trans kept.1, kept.2⟩
    obtain ⟨updated, n, ok, -⟩ := foldlM_exists_ok_of_distinct_sum UInt64.toNat Ready _ advance
      indices participation initial distinct (fun i mem => ⟨rfl, inside i mem, based i mem⟩) fits
    exact ⟨(updated, n), ok⟩

/-- Each of the three flag weights counts at most once, and together they sum to 54.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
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

/-- The flag fold of a current-epoch attestation succeeds with no bound on any single balance.

Its numerator is at most 54 times the root bound on the signers' base rewards.

The preset bounds are assumptions, which mainnet and minimal satisfy. -/
theorem foldlM_addAttesterFlags_ok_of_currentEpoch
    {attestation : Attestation preset fork}
    -- The state is at Altair or later.
    (altair : .altair ≤ fork)
    -- The increment divides each balance, so it must be positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rate multiplies the increment by the factor before dividing by the root.
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The root plus 2 is at most `2^32 + 1`, and that times 54 times the factor fits in 64 bits.
    (room : (2 ^ 32 + 1) * (preset.BASE_REWARD_FACTOR.toNat * 54) < 2 ^ 64)
    -- The attestation belongs to the current epoch.
    (current : computeEpochAtSlot preset attestation.data.slot = getCurrentEpoch state)
    -- The attesting indices read successfully.
    (listed : getAttestingIndices state attestation = .ok indices)
    -- The total active balance reads successfully.
    (ok : getTotalActiveBalance state = .ok total)
    -- The current participation array holds every signer.
    (covered : ∀ i ∈ indices, i.toNat < (state.currentEpochParticipation altair).data.size) :
    -- The current participation before the fold.
    let p := state.currentEpochParticipation altair
    -- Some base rewards, participation and numerator describe the fold.
    ∃ (base : ValidatorIndex → Gwei) (updated : EpochParticipation preset fork) (n : Gwei),
      -- Every base reward of a signer succeeds.
      (∀ i ∈ indices, getBaseReward state total i = .ok (base i)) ∧
      -- The flag fold from a zero numerator succeeds.
      indices.foldlM (addAttesterFlags state total earned) (p, 0) = .ok (updated, n) ∧
      -- The numerator is exact, read from the flags before the fold.
      n.toNat = (indices.map fun i =>
        newFlagsNumerator earned (p.data[i.toNat]?.getD 0) (base i)).sum ∧
      -- The flag weights sum to 54, so the numerator is at most 54 times the root bound.
      n.toNat ≤ ((integerSquareroot total).toNat + 2) * (preset.BASE_REWARD_FACTOR.toNat * 54) := by
  intro p
  have small : preset.BASE_REWARD_FACTOR.toNat < 2 ^ 32 := by omega
  -- The signers are strictly increasing and active in the epoch of the vote's slot.
  have distinct := getAttestingIndices_nodup listed
  have active : ∀ i ∈ indices, i ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
    rw [← current]
    exact fun _ mem => mem_getActiveValidatorIndices_of_getAttestingIndices listed mem
  obtain ⟨base, based, sum⟩ := getBaseReward_sum_le_of_active altair positive fits small ok
    (distinct.of_map _) active
  have root : (integerSquareroot total).toNat < 2 ^ 32 := by
    rw [toNat_integerSquareroot]
    exact Nat.sqrt_lt'.mpr total.toNat_lt
  let amount := (indices.map fun i => newFlagsNumerator earned (p.data[i.toNat]?.getD 0)
    (base i)).sum
  have weighted : amount ≤ ((integerSquareroot total).toNat + 2) *
      (preset.BASE_REWARD_FACTOR.toNat * 54) := by
    rw [← Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right 54 sum)
    rw [← sum_map_mul_right]
    exact sum_map_le_sum_map fun _ _ => newFlagsNumerator_le _ _
  have bounded : amount < 2 ^ 64 := Nat.lt_of_le_of_lt weighted (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show (integerSquareroot total).toNat + 2 ≤ 2 ^ 32 + 1 by omega)) room)
  obtain ⟨⟨updated, n⟩, folded⟩ :=
    (foldlM_addAttesterFlags_ok_iff_of_baseRewards (earned := earned) (participation := p)
      (initial := 0) distinct based).mpr
      ⟨covered, by rw [UInt64.toNat_zero, Nat.zero_add]; exact bounded⟩
  have value : n.toNat = amount := by
    simpa only [UInt64.toNat_zero, Nat.zero_add] using
      (foldlM_addAttesterFlags_toNat_of_baseRewards distinct based folded).2
  exact ⟨base, updated, n, based, folded, value, value ▸ weighted⟩

end EthLib.Consensus
