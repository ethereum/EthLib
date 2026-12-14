module

public import EthLib.Base.Proofs.List
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.EpochRewards
import Batteries.Data.UInt

/-!
# Proofs: rewards and penalties

These proofs state what the deltas of rewards and penalties hold, and how the step applies them.

From Altair the deltas of the flags and of inactivity follow these rules:

- A validator that did not set a flag earns no reward for it.
- A validator that set it pays no penalty for it, and nobody pays one for the head flag.
- An unslashed validator that set a flag in the previous epoch earns nothing for it in a leak.
- Otherwise it earns the weight of the flag in its base reward, scaled by the share that set it.
- The inactivity deltas hold no reward.
- A validator with a timely target pays no inactivity penalty.

Each set of deltas in turn adds the reward of each validator, then subtracts its penalty.

Each subtraction stops at zero.

From Altair the step raises the sum of the balances by a bounded amount.

It is at most 54/64 of the base reward per increment, for each active increment.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A reward entry can be read exactly at a position of the array. -/
theorem rewardEntry_ok_iff {α : Type} {entries : Array α} {i : Nat} {value : α} :
    rewardEntry entries i = .ok value ↔ entries[i]? = some value := by
  unfold rewardEntry
  split
  · rename_i inside
    simp [Array.getElem?_eq_getElem inside, pure, Except.pure]
  · rename_i outside
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside), bind_ok_iff, throw, throwThe,
      MonadExceptOf.throw]

/-- A read outside the array fails with the missing index if that index fits in 64 bits. -/
theorem rewardEntry_of_ge {α : Type} {entries : Array α} {i : Nat}
    (past : entries.size ≤ i) (small : i < 2 ^ 64) :
    rewardEntry entries i = .error (.indexOutOfRange i.toUInt64) := by
  simp [rewardEntry, Nat.not_lt.mpr past, liftArith, ofNatChecked_of_lt small, Except.mapError,
    bind, Except.bind]
  rfl

/-- At a position of the array, a read gives the entry used by the balance formulas. -/
theorem rewardEntry_of_lt {α : Type} {entries : Array α} {i : Nat}
    (inside : i < entries.size) (d : α) : rewardEntry entries i = .ok (entries.getD i d) := by
  rw [rewardEntry_ok_iff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem inside]
  rfl

/-- Reading a reward entry and continuing requires an entry at that position. -/
theorem exists_rewardEntry {α : Type} {entries : Array α} {i : Nat}
    {P : α → Prop} (d : α) :
    (∃ x, rewardEntry entries i = .ok x ∧ P x) ↔ i < entries.size ∧ P (entries.getD i d) := by
  constructor
  · rintro ⟨x, ok, holds⟩
    have lt := (Array.getElem?_eq_some_iff.mp (rewardEntry_ok_iff.mp ok)).1
    rw [rewardEntry_of_lt lt d] at ok
    exact ⟨lt, Except.ok.inj ok ▸ holds⟩
  · exact fun ⟨lt, holds⟩ => ⟨_, rewardEntry_of_lt lt d, holds⟩

/-- The table of marks has one entry for each validator. -/
theorem markIndices_size (size : Nat) (indices : List ValidatorIndex) :
    (markIndices size indices).size = size := by
  by_contra differs
  rcases Nat.lt_or_gt_of_ne differs with lt | gt
  · have h := getElem?_markIndices size indices (markIndices size indices).size
    simp [lt] at h
  · have h := getElem?_markIndices size indices size
    simp [gt] at h

/-- Reading the optional attestation requires both an entry and an attestation in it. -/
theorem inclusion_join (entries : Array (Option (PendingAttestation preset))) (i : Nat) :
    entries[i]?.join = entries.getD i none := by
  rw [Array.getD_eq_getD_getElem?]
  cases entries[i]? <;> rfl

/-- Adding a delta keeps the entries at the other indices. -/
theorem addDelta_getD_of_ne {deltas result : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (computed : addDelta deltas index amount = .ok result) {j : Nat}
    (other : j ≠ index.toNat) : result.getD j 0 = deltas.getD j 0 := by
  unfold addDelta at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    simp [Array.getD_eq_getD_getElem?, Ne.symm other]
  · cases computed

/-- Adding nothing keeps the deltas. -/
theorem addDelta_zero {deltas result : Array Gwei} {index : ValidatorIndex}
    (computed : addDelta deltas index 0 = .ok result) : result = deltas := by
  unfold addDelta at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨sum, ⟨_, value⟩, rfl⟩ := computed
    have same : sum = deltas[index.toNat] := UInt64.toNat_inj.mp (by simpa using value)
    subst same
    simp
  · cases computed

/-- Adding a delta adds its amount at its index. -/
theorem addDelta_getD_self {deltas result : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (computed : addDelta deltas index amount = .ok result) :
    (result.getD index.toNat 0).toNat = (deltas.getD index.toNat 0).toNat + amount.toNat := by
  unfold addDelta at computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨sum, ⟨_, value⟩, rfl⟩ := computed
    simp [Array.getD_eq_getD_getElem?, inside, value]
  · cases computed

/-- A validator whose vote does not match earns nothing for that kind of vote.

It pays the base reward instead. -/
theorem componentDelta_unmatched (state : BeaconState preset fork)
    (base attestingBalance totalActiveBalance : Gwei) :
    componentDelta state false base attestingBalance totalActiveBalance = .ok (0, base) := rfl

/-- A validator absent from the unslashed signers of some attestations earns nothing for them.

This holds in a leak and outside one. -/
theorem getAttestationComponentDeltas_absent {attestations : Array (PendingAttestation preset)}
    {rewards penalties : Array Gwei}
    (computed : getAttestationComponentDeltas state attestations = .ok (rewards, penalties))
    {attesters : List ValidatorIndex}
    (signers : getUnslashedAttestingIndices state attestations = .ok attesters) {index : Nat}
    (absent : ∀ attester ∈ attesters, attester.toNat ≠ index) : rewards.getD index 0 = 0 := by
  simp only [getAttestationComponentDeltas, bind_ok_iff, liftAccessor_ok, signers] at computed
  obtain ⟨_, _, _, found, _, _, eligible, _, folded⟩ := computed
  cases found
  have unmarked : (markIndices state.validators.data.size attesters).getD index false = false := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    split
    · simp only [Option.getD_some, List.any_eq_false, beq_iff_eq]
      exact fun attester member => absent attester member
    · rfl
  let P : Array Gwei × Array Gwei → Prop := fun deltas =>
    ∀ j, (markIndices state.validators.data.size attesters).getD j false = false →
      deltas.1.getD j 0 = 0
  have start : P (Array.replicate state.validators.data.size 0,
      Array.replicate state.validators.data.size 0) := by
    intro j _
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have holds := foldlM_ok_invariant P (fun deltas index next before step => by
    obtain ⟨rewards, penalties⟩ := deltas
    simp only [bind_ok_iff, liftAccessor_ok, exists_rewardEntry false, pure, Except.pure,
      Except.ok.injEq] at step
    obtain ⟨_, _, _, ⟨reward, penalty⟩, delta, newRewards, rewardsOk, _, _, rfl⟩ := step
    intro j unmarkedJ
    by_cases same : j = index.toNat
    · subst same
      rw [unmarkedJ] at delta
      rw [componentDelta_unmatched] at delta
      cases delta
      rw [addDelta_zero rewardsOk]
      exact before _ unmarkedJ
    · rw [addDelta_getD_of_ne rewardsOk same]
      exact before j unmarkedJ) start folded
  exact holds index unmarked

/-- A fold of steps that keep one entry of the deltas, from zeros, leaves that entry zero. -/
private theorem foldlM_getD_zero {step : Array Gwei × Array Gwei → ValidatorIndex →
      Except TransitionError (Array Gwei × Array Gwei)}
    (pick : Array Gwei × Array Gwei → Array Gwei) {j : Nat}
    (keeps : ∀ deltas index next, step deltas index = .ok next →
      (pick next).getD j 0 = (pick deltas).getD j 0)
    {indices : List ValidatorIndex} {start result : Array Gwei × Array Gwei}
    (zero : (pick start).getD j 0 = 0) (computed : indices.foldlM step start = .ok result) :
    (pick result).getD j 0 = 0 :=
  foldlM_ok_invariant (fun deltas => (pick deltas).getD j 0 = 0)
    (fun deltas index next before done => (keeps deltas index next done).trans before) zero computed

/-- An array of zeros is zero at every index. -/
theorem replicate_getD_zero (size j : Nat) :
    (Array.replicate size (0 : Gwei)).getD j 0 = 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- One step of the flag deltas keeps the reward of a validator that did not set the flag.

It also keeps the reward at every index other than its own. -/
theorem addFlagDelta_reward {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    {j : Nat} (kept : participated.getD j false = false ∨ j ≠ index.toNat) :
    next.1.getD j 0 = deltas.1.getD j 0 := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, exists_rewardEntry false] at computed
  obtain ⟨_, _, _, computed⟩ := computed
  by_cases marked : participated.getD index.toNat false = true <;>
    simp only [marked, Bool.false_eq_true, ↓reduceIte] at computed
  · have other : j ≠ index.toNat := by
      rcases kept with unset | other
      · exact fun same => by rw [same, marked] at unset; cases unset
      · exact other
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, ok, rfl⟩ := computed
      exact addDelta_getD_of_ne ok other
  · split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, rfl⟩ := computed
      rfl

/-- One step of the flag deltas keeps the penalty of a validator that set the flag.

It keeps every penalty for the head flag. -/
theorem addFlagDelta_penalty {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    {j : Nat} (exempt : participated.getD j false = true ∨
      flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX) :
    next.2.getD j 0 = deltas.2.getD j 0 := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, exists_rewardEntry false] at computed
  obtain ⟨_, _, _, computed⟩ := computed
  by_cases marked : participated.getD index.toNat false = true <;>
    simp only [marked, Bool.false_eq_true, ↓reduceIte] at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := computed
      rfl
  · split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      rfl
    · rename_i notHead
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, ok, rfl⟩ := computed
      refine addDelta_getD_of_ne ok fun same => ?_
      rcases exempt with set | head
      · rw [same] at set
        exact marked set
      · exact notHead head

/-- From Altair, a validator that did not set a flag in the previous epoch earns no reward for it.

This holds in a leak and outside one. -/
theorem getFlagIndexDeltas_absent {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas state altair flagIndex = .ok (rewards, penalties))
    {participating : List ValidatorIndex}
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {index : Nat} (absent : ∀ participant ∈ participating, participant.toNat ≠ index) :
    rewards.getD index 0 = 0 := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok, flagged] at computed
  obtain ⟨_, found, _, _, _, _, _, _, folded⟩ := computed
  cases found
  have unset : (markIndices state.validators.data.size participating).getD index false = false := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    split
    · simp only [Option.getD_some, List.any_eq_false, beq_iff_eq]
      exact fun participant member => absent participant member
    · rfl
  exact foldlM_getD_zero Prod.fst (fun _ _ _ step => addFlagDelta_reward step (.inl unset))
    (replicate_getD_zero _ _) folded

/-- From Altair, a validator that set a flag in the previous epoch pays no penalty for it. -/
theorem getFlagIndexDeltas_present {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas state altair flagIndex = .ok (rewards, penalties))
    {participating : List ValidatorIndex}
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {index : ValidatorIndex} (present : index ∈ participating)
    (inside : index.toNat < state.validators.data.size) :
    penalties.getD index.toNat 0 = 0 := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok, flagged] at computed
  obtain ⟨_, found, _, _, _, _, _, _, folded⟩ := computed
  cases found
  have set : (markIndices state.validators.data.size participating).getD index.toNat false =
      true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  exact foldlM_getD_zero Prod.snd (fun _ _ _ step => addFlagDelta_penalty step (.inl set))
    (replicate_getD_zero _ _) folded

/-- From Altair, the head flag has no penalties. -/
theorem getFlagIndexDeltas_head {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas state altair flagIndex = .ok (rewards, penalties))
    (head : flagIndex.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX) (j : Nat) :
    penalties.getD j 0 = 0 := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, folded⟩ := computed
  exact foldlM_getD_zero Prod.snd (fun _ _ _ step => addFlagDelta_penalty step (.inr head))
    (replicate_getD_zero _ _) folded

/-- A step of the flag deltas that succeeds has a base reward for its validator. -/
theorem addFlagDelta_base {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    ∃ base, getBaseReward state total index = .ok base := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨base, based, -⟩ := computed
  exact ⟨base, based⟩

/-- A step that succeeds at a validator that set the flag has a result for the leak check. -/
theorem addFlagDelta_leak {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    (set : participated.getD index.toNat false = true) :
    ∃ leak, isInInactivityLeak state = .ok leak := by
  obtain ⟨base, based⟩ := addFlagDelta_base computed
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, exists_rewardEntry false,
    based, set, Except.ok.injEq,
    exists_eq_left', ↓reduceIte] at computed
  obtain ⟨_, leak, leaked, -⟩ := computed
  exact ⟨leak, leaked⟩

/-- One step of the flag deltas at a validator that set the flag adds what it earns to its reward.

It earns nothing in a leak.

Otherwise it earns the weight of the flag in its base reward, scaled by the share that set it. -/
theorem addFlagDelta_reward_of_set {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements base : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex} {leak : Bool}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next)
    (set : participated.getD index.toNat false = true)
    (based : getBaseReward state total index = .ok base)
    (leaking : isInInactivityLeak state = .ok leak) :
    (next.1.getD index.toNat 0).toNat = (deltas.1.getD index.toNat 0).toNat + if leak then 0 else
      base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * participatingIncrements.toNat /
        (activeIncrements.toNat * WEIGHT_DENOMINATOR.toNat) := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff, liftAccessor_ok, exists_rewardEntry false,
    based, set, leaking, Except.ok.injEq,
    exists_eq_left', ↓reduceIte] at computed
  obtain ⟨_, computed⟩ := computed
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, ⟨_, scaledOk, numeratorOk⟩, _, denominatorOk, _, rewardOk, _, ok, rfl⟩ := computed
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Each checked step succeeded, so it gives the exact product or quotient.
    rw [addDelta_getD_self ok, (divChecked_ok_iff.mp rewardOk).2,
      (mulChecked_ok_iff.mp numeratorOk).2, (mulChecked_ok_iff.mp scaledOk).2,
      (mulChecked_ok_iff.mp denominatorOk).2]
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp

/-- A fold of the flag deltas over a list without a validator keeps the reward of that validator. -/
private theorem foldlM_addFlagDelta_reward_of_not_mem
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {participated : Array Bool}
    {total participatingIncrements activeIncrements : Gwei} {index : ValidatorIndex} :
    ∀ {indices : List ValidatorIndex} {start result : Array Gwei × Array Gwei}, index ∉ indices →
      indices.foldlM (addFlagDelta state flagIndex participated total participatingIncrements
        activeIncrements) start = .ok result →
      result.1.getD index.toNat 0 = start.1.getD index.toNat 0
  | [], _, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
  | other :: rest, _, _, absent, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, computed⟩ := computed
    rw [List.mem_cons, not_or] at absent
    rw [foldlM_addFlagDelta_reward_of_not_mem absent.2 computed]
    exact addFlagDelta_reward first (.inr fun same => absent.1 (UInt64.toNat_inj.mp same))

/-- The eligible indices are the positions of the validators that pass the eligibility check. -/
theorem getEligibleValidatorIndices_eq {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    eligible = state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if (match isEligibleValidator (getPreviousEpoch state) validator with
        | .ok passes => passes
        | .error _ => false) then some index.toUInt64 else none := by
  unfold getEligibleValidatorIndices at computed
  refine eq_filterMap_of_filterMapM_ok (fun ⟨validator, position⟩ _ image step => ?_) computed
  dsimp only at step ⊢
  rw [bind_ok_iff] at step
  obtain ⟨eligibility, tested, step⟩ := step
  rw [tested]
  cases eligibility with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step ⊢
    exact step
  | true =>
    simp only [↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step ⊢
    obtain ⟨index, converted, rfl⟩ := step
    -- A position that converts is below `2^64`, so it is its own index.
    obtain ⟨_, same⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp converted))
    rw [← same, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A successful computation leaves each eligible position below `2^64`. -/
theorem getEligibleValidatorIndices_fits {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    ∀ entry ∈ state.validators.data.toList.zipIdx,
      (match isEligibleValidator (getPreviousEpoch state) entry.1 with
        | .ok passes => passes
        | .error _ => false) = true → entry.2 < 2 ^ 64 := by
  rintro ⟨validator, position⟩ member eligible
  unfold getEligibleValidatorIndices at computed
  obtain ⟨_, step⟩ := filterMapM_ok_of_mem computed _ member
  dsimp only at step eligible
  rw [bind_ok_iff] at step
  obtain ⟨decided, tested, step⟩ := step
  rw [tested] at eligible
  subst eligible
  simp only [↓reduceIte, bind_ok_iff] at step
  obtain ⟨index, converted, -⟩ := step
  exact (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp converted))).1

/-- The eligible indices increase strictly. -/
theorem getEligibleValidatorIndices_sorted {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) :
    eligible.Pairwise (· < ·) := by
  have fits := getEligibleValidatorIndices_fits computed
  rw [getEligibleValidatorIndices_eq computed]
  exact validatorPositions_sorted_of_fits (fun validator =>
    match isEligibleValidator (getPreviousEpoch state) validator with
    | .ok passes => passes
    | .error _ => false) fits

/-- The eligibility of a validator for an epoch is decided unless the computation overflows.

It computes one past the epoch only for a validator that is inactive and slashed.

The validator is eligible when it is active in the epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem isEligibleValidator_eq_ok_iff {epoch : Epoch} {validator : Validator} {decided : Bool} :
    isEligibleValidator epoch validator = .ok decided ↔
      (isActiveValidator validator epoch = true ∨ validator.slashed = false ∨
          epoch.toNat + 1 < 2 ^ 64) ∧
        decided = (isActiveValidator validator epoch || (validator.slashed &&
          decide (epoch.toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  unfold isEligibleValidator
  by_cases active : isActiveValidator validator epoch = true
  · simp only [active, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.true_or, true_or,
      true_and]
    exact eq_comm
  by_cases slashed : validator.slashed = true
  · by_cases small : epoch.toNat + 1 < 2 ^ 64
    · have sum : epoch.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simpa using small
      simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, liftArith, addChecked_of_lt sum,
        liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Bool.false_or, Bool.true_and, small, or_true, true_and]
      have bound : epoch + 1 < validator.withdrawableEpoch ↔
          epoch.toNat + 1 < validator.withdrawableEpoch.toNat := by
        rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum, UInt64.toNat_one]
      constructor <;> rintro rfl <;> exact decide_eq_decide.mpr bound
    · simp [active, slashed, liftArith, addChecked, liftAccessor, Except.mapError, bind,
        Except.bind, small]
  · simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Bool.false_or, Bool.false_and, or_true, true_or, true_and]
    exact eq_comm

/-- The eligibility of a validator fails only for the epoch `2^64 - 1`.

It fails there exactly when the validator is inactive and slashed.

It then fails with an overflow. -/
theorem isEligibleValidator_eq_error_iff {epoch : Epoch} {validator : Validator}
    {error : TransitionError} :
    isEligibleValidator epoch validator = .error error ↔
      isActiveValidator validator epoch = false ∧ validator.slashed = true ∧
        epoch.toNat = 2 ^ 64 - 1 ∧ error = .accessor (.arith .overflow) := by
  have below := epoch.toNat_lt
  unfold isEligibleValidator
  by_cases active : isActiveValidator validator epoch = true
  · simp [active, pure, Except.pure]
  by_cases slashed : validator.slashed = true
  · by_cases small : epoch.toNat + 1 < 2 ^ 64
    · have sum : epoch.toNat + (1 : UInt64).toNat < 2 ^ 64 := by simpa using small
      simp only [active, slashed, Bool.false_eq_true, ↓reduceIte, liftArith, addChecked_of_lt sum,
        liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure, reduceCtorEq,
        false_iff, not_and]
      omega
    · have top : epoch.toNat = 2 ^ 64 - 1 := by omega
      simp [active, slashed, liftArith, addChecked, liftAccessor, Except.mapError, bind,
        Except.bind, top, eq_comm]
  · simp [active, slashed, pure, Except.pure]

/-- In the previous epoch of a state, the eligibility of a validator is decided without an error.

The previous epoch is at most `2^64 - 2`, so one past it does not overflow.

The validator is eligible when it is active in that epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem isEligibleValidator_getPreviousEpoch (validator : Validator) :
    isEligibleValidator (getPreviousEpoch state) validator =
      .ok (isActiveValidator validator (getPreviousEpoch state) || (validator.slashed &&
        decide ((getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat))) := by
  have previous := getPreviousEpoch_toNat state
  have below := (getCurrentEpoch state).toNat_lt
  exact isEligibleValidator_eq_ok_iff.mpr ⟨.inr (.inr (by omega)), rfl⟩

/-- Take the eligible indices of a state, computed without an error.

A position is among them exactly when it holds an eligible validator.

The validator is eligible when it is active in the previous epoch.

It is also eligible when it is slashed and not yet withdrawable in the epoch that follows. -/
theorem mem_getEligibleValidatorIndices_iff {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) {index : ValidatorIndex} :
    index ∈ eligible ↔ ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      (isActiveValidator validator (getPreviousEpoch state) = true ∨ validator.slashed = true ∧
        (getPreviousEpoch state).toNat + 1 < validator.withdrawableEpoch.toNat) := by
  have fits := getEligibleValidatorIndices_fits computed
  rw [getEligibleValidatorIndices_eq computed, List.mem_filterMap]
  simp only [isEligibleValidator_getPreviousEpoch] at fits ⊢
  constructor
  · rintro ⟨⟨validator, position⟩, member, image⟩
    obtain ⟨passes, picked⟩ := Option.ite_none_right_eq_some.mp image
    have small := fits _ member passes
    obtain rfl := Option.some.inj picked
    rw [List.mem_zipIdx_iff_getElem?] at member
    refine ⟨validator, ?_, ?_⟩
    · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
      simpa using member
    · simpa using passes
  · rintro ⟨validator, found, passes⟩
    refine ⟨(validator, index.toNat), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simpa using found
    · rcases passes with active | ⟨slashed, late⟩
      · simp [active]
      · simp [slashed, late]

/-- Each validator active in the previous epoch is eligible for the rewards of that epoch. -/
theorem mem_getEligibleValidatorIndices_of_active {eligible : List ValidatorIndex}
    (computed : getEligibleValidatorIndices state = .ok eligible) {index : ValidatorIndex}
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    (active : isActiveValidator validator (getPreviousEpoch state) = true) :
    index ∈ eligible :=
  (mem_getEligibleValidatorIndices_iff computed).mpr ⟨validator, found, .inl active⟩

/-- From Altair, take a validator active and unslashed in the previous epoch that set a flag in it.

It earns nothing for the flag in a leak.

That needs each position of the registry to fit 64 bits. -/
theorem getFlagIndexDeltas_reward {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (indexable : state.RegistryIndexable)
    (computed : getFlagIndexDeltas state altair flagIndex = .ok (rewards, penalties))
    {participating : List ValidatorIndex}
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {participatingBalance total : Gwei}
    (weighed : getTotalBalance state participating = .ok participatingBalance)
    (active : getTotalActiveBalance state = .ok total)
    {index : ValidatorIndex} (present : index ∈ participating) :
    ∃ base leak, getBaseReward state total index = .ok base ∧
      isInInactivityLeak state = .ok leak ∧
      -- Otherwise it earns the flag's weight in its base reward, scaled by the share that set it.
      --
      -- The share is the balance that set the flag over the active balance, in whole increments.
      (rewards.getD index.toNat 0).toNat = if leak then 0 else
        base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
          (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok, flagged] at computed
  obtain ⟨_, found, balance, balanced, sum, summed, eligible, listed, folded⟩ := computed
  cases found
  obtain rfl : balance = participatingBalance := Except.ok.inj (balanced.symm.trans weighed)
  obtain rfl : sum = total := Except.ok.inj (summed.symm.trans active)
  -- The validator is active in the previous epoch, so the fold reaches it once.
  obtain ⟨activeBefore, -, -⟩ := mem_getUnslashedParticipatingIndices flagged index present
  obtain ⟨validator, read, isActive⟩ :=
    (mem_getActiveValidatorIndices_of_indexable indexable).mp activeBefore
  have inside : index.toNat < state.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
  have sorted := getEligibleValidatorIndices_sorted listed
  obtain ⟨first, last, rfl⟩ :=
    List.append_of_mem (mem_getEligibleValidatorIndices_of_active listed read isActive)
  rw [List.pairwise_append, List.pairwise_cons] at sorted
  have notFirst : index ∉ first :=
    fun mem => UInt64.lt_irrefl _ (sorted.2.2 index mem index List.mem_cons_self)
  have notLast : index ∉ last := fun mem => UInt64.lt_irrefl _ (sorted.2.1.1 index mem)
  have set : (markIndices state.validators.data.size participating).getD index.toNat false =
      true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  rw [List.foldlM_append, bind_ok_iff] at folded
  obtain ⟨middle, before, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨step, stepped, after⟩ := folded
  have zero := foldlM_addFlagDelta_reward_of_not_mem notFirst before
  have kept := foldlM_addFlagDelta_reward_of_not_mem notLast after
  simp only at zero kept
  -- The step reads the base reward of the validator and the leak.
  obtain ⟨base, based⟩ := addFlagDelta_base stepped
  obtain ⟨leak, leaking⟩ := addFlagDelta_leak stepped set
  refine ⟨base, leak, based, leaking, ?_⟩
  rw [kept, addFlagDelta_reward_of_set stepped set based leaking, zero, replicate_getD_zero,
    UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_div, UInt64.toNat_div]

/-- The inactivity deltas hold no reward, at every fork. -/
theorem getInactivityPenaltyDeltas_rewards {config : Config} {rewards penalties : Array Gwei}
    (computed : getInactivityPenaltyDeltas config state = .ok (rewards, penalties)) (j : Nat) :
    rewards.getD j 0 = 0 := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := computed
    exact replicate_getD_zero _ _
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := computed
      exact replicate_getD_zero _ _
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, _⟩ := computed
      exact replicate_getD_zero _ _

/-- One step of the inactivity penalties keeps the penalty of a validator with a timely target. -/
theorem addInactivityScorePenalty_matched {config : Config} {altair : .altair ≤ fork}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    (computed : addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next)
    {j : Nat} (matched : targetMatched.getD j false = true) :
    next.getD j 0 = penalties.getD j 0 := by
  simp only [addInactivityScorePenalty, bind_ok_iff, liftAccessor_ok, exists_rewardEntry false]
    at computed
  obtain ⟨_, computed⟩ := computed
  by_cases marked : targetMatched.getD index.toNat false = true <;>
    simp only [marked, Bool.false_eq_true, ↓reduceIte] at computed
  · cases computed
    rfl
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, _, _, _, ok⟩ := computed
      exact addDelta_getD_of_ne ok fun same => marked (same ▸ matched)
    · cases computed

/-- From Altair, a validator with a timely target in the previous epoch pays no inactivity penalty.

This holds in a leak and outside one. -/
theorem getInactivityPenaltyDeltas_target {config : Config} (altair : .altair ≤ fork)
    {rewards penalties : Array Gwei}
    (computed : getInactivityPenaltyDeltas config state = .ok (rewards, penalties))
    {matching : List ValidatorIndex}
    (timely : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch state) = .ok matching)
    {index : ValidatorIndex} (present : index ∈ matching)
    (inside : index.toNat < state.validators.data.size) :
    penalties.getD index.toNat 0 = 0 := by
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, timely, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨_, found, _, _, _, folded, _, rfl⟩ := computed
  cases found
  have set : (markIndices state.validators.data.size matching).getD index.toNat false = true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  exact foldlM_ok_invariant (fun deltas : Array Gwei => deltas.getD index.toNat 0 = 0)
    (fun _ _ _ before step => (addInactivityScorePenalty_matched step set).trans before)
    (replicate_getD_zero _ _) folded

/-- In the first epoch, rewards and penalties change nothing. -/
theorem processRewardsAndPenalties_genesis (config : Config)
    (genesis : getCurrentEpoch state = GENESIS_EPOCH) :
    processRewardsAndPenalties config state = .ok state := by
  simp [processRewardsAndPenalties, genesis, pure, Except.pure]

/-- Applying the deltas of one validator keeps the sizes. -/
theorem sameSizes_applyDeltas {rewards penalties : Array Gwei} {index : Nat}
    (computed : applyDeltas rewards penalties state index = .ok after) : SameSizes state after := by
  simp only [applyDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, raised, raisedOk, _, _, lowered⟩ := computed
  exact (sameSizes_increaseBalance raisedOk).trans (sameSizes_decreaseBalance lowered)

/-- Applying some deltas to every validator keeps the sizes. -/
theorem sameSizes_applyAllDeltas {deltas : Array Gwei × Array Gwei}
    (computed : applyAllDeltas state deltas = .ok after) : SameSizes state after :=
  foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans (fun _ _ _ ok => sameSizes_applyDeltas ok)
    computed

/-- Rewards and penalties keep the sizes, at every fork. -/
theorem processRewardsAndPenalties_sameSizes {config : Config}
    (computed : processRewardsAndPenalties config state = .ok after) : SameSizes state after := by
  unfold processRewardsAndPenalties at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ SameSizes.refl _
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    exact foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_applyAllDeltas ok) applied
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact sameSizes_applyAllDeltas applied

/-! ## Finality delay and the inactivity leak -/

/-- The finality delay exists exactly when the finalized epoch is not after the previous epoch.

It is then the difference of the two. -/
theorem getFinalityDelay_ok_iff {delay : Epoch} :
    getFinalityDelay state = .ok delay ↔
      state.finalizedCheckpoint.epoch.toNat ≤ (getPreviousEpoch state).toNat ∧
        delay.toNat = (getPreviousEpoch state).toNat - state.finalizedCheckpoint.epoch.toNat := by
  unfold getFinalityDelay
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, subChecked_ok_iff]

/-- The chain leaks exactly when its finality delay exists and exceeds the fixed number of epochs.

The answer says whether it does. -/
theorem isInInactivityLeak_ok_iff {leak : Bool} :
    isInInactivityLeak state = .ok leak ↔
      ∃ delay, getFinalityDelay state = .ok delay ∧
        (leak = true ↔ preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay) := by
  unfold isInInactivityLeak
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨delay, found, rfl⟩
    exact ⟨delay, found, by simp⟩
  · rintro ⟨delay, found, iff⟩
    refine ⟨delay, found, ?_⟩
    cases leak <;> simp_all

/-! ## The earliest inclusion of each signer -/

/-- Recording one signer rejects an index outside the registry. -/
theorem recordInclusion_error_of_ge {attestation : PendingAttestation preset}
    {best : Array (Option (PendingAttestation preset))} {index : ValidatorIndex}
    (past : best.size ≤ index.toNat) :
    recordInclusion attestation best index = .error (.indexOutOfRange index) := by
  rw [recordInclusion, dite_eq_right (Nat.not_lt.mpr past)]

/-- A recorded signer has a position in the table, and the table keeps its size. -/
theorem recordInclusion_size {attestation : PendingAttestation preset}
    {best next : Array (Option (PendingAttestation preset))} {index : ValidatorIndex}
    (recorded : recordInclusion attestation best index = .ok next) :
    index.toNat < best.size ∧ next.size = best.size := by
  unfold recordInclusion at recorded
  split at recorded
  · rename_i inside
    refine ⟨inside, ?_⟩
    split at recorded
    · split at recorded <;> cases recorded <;> simp
    · cases recorded
      simp
  · cases recorded

/-- The table exists exactly when every signer has a registry position. -/
theorem earliestInclusions_exists_ok_iff {size : Nat}
    {signed : Array (PendingAttestation preset × List ValidatorIndex)} :
    (∃ table, earliestInclusions size signed = .ok table) ↔
      ∀ pair ∈ signed.toList, ∀ index ∈ pair.2, index.toNat < size := by
  unfold earliestInclusions
  let Sized (table : Array (Option (PendingAttestation preset))) := table.size = size
  have keeps (a : PendingAttestation preset) {signers : List ValidatorIndex} {best next}
      (sized : Sized best) (folded : signers.foldlM (recordInclusion a) best = .ok next) :
      Sized next :=
    foldlM_ok_invariant Sized (fun _ _ _ prior step =>
      (recordInclusion_size step).2.trans prior) sized folded
  constructor
  · rintro ⟨table, computed⟩ ⟨a, signers⟩ member index listed
    obtain ⟨_, _, before, _, _, priorPairs, recorded⟩ := foldlM_ok_of_mem member computed
    have beforeSize : Sized before := foldlM_ok_invariant Sized
      (fun _ pair _ sized step => keeps pair.1 sized step) (by simp [Sized]) priorPairs
    obtain ⟨_, _, best, _, _, earlier, step⟩ := foldlM_ok_of_mem listed recorded
    have bestSize : best.size = size := keeps a beforeSize earlier
    exact bestSize ▸ (recordInclusion_size step).1
  · intro valid
    refine foldlM_exists_ok_of_invariant Sized ?_ _ (by simp [Sized])
    rintro best ⟨a, signers⟩ member sized
    have success : ∃ next, signers.foldlM (recordInclusion a) best = .ok next := by
      refine foldlM_exists_ok_of_invariant Sized ?_ best sized
      intro current index listed currentSize
      have inside : index.toNat < current.size := by
        rw [show current.size = size from currentSize]
        exact valid (a, signers) member index listed
      rw [recordInclusion, dite_eq_left inside]
      split
      · split <;> exact ⟨_, rfl, by simpa [Sized] using currentSize⟩
      · exact ⟨_, rfl, by simpa [Sized] using currentSize⟩
    obtain ⟨next, recorded⟩ := success
    exact ⟨next, recorded, keeps a sized recorded⟩

/-- The earliest inclusions have one entry for each validator.

An entry that holds an attestation holds the attestation of one of the signed pairs. -/
theorem earliestInclusions_size_and_mem {size : Nat}
    {signed : Array (PendingAttestation preset × List ValidatorIndex)}
    {table : Array (Option (PendingAttestation preset))}
    (computed : earliestInclusions size signed = .ok table) :
    table.size = size ∧ ∀ (i : Nat) (a : PendingAttestation preset),
      table[i]? = some (some a) → ∃ signers, (a, signers) ∈ signed.toList := by
  let Inv (best : Array (Option (PendingAttestation preset))) : Prop :=
    best.size = size ∧ ∀ (i : Nat) (a : PendingAttestation preset), best[i]? = some (some a) →
      ∃ signers, (a, signers) ∈ signed.toList
  unfold earliestInclusions at computed
  -- The start holds no attestation.
  have start : Inv (Array.replicate size none) := by
    refine ⟨by simp, fun i a found => ?_⟩
    rw [Array.getElem?_replicate] at found
    split at found <;> cases found
  refine foldlM_ok_invariant_of_mem Inv ?_ start computed
  rintro best ⟨attestation, signers⟩ next pair prior recorded
  refine foldlM_ok_invariant Inv ?_ prior recorded
  rintro best index result ⟨sized, kept⟩ step
  -- Each way of updating the entry of a signer keeps the size and the origin of the entries.
  have put (inside : index.toNat < best.size) :
      Inv (best.set index.toNat (some attestation) inside) := by
    refine ⟨by simpa using sized, fun j a found => ?_⟩
    rw [Array.getElem?_set] at found
    split at found
    · exact ⟨signers, by cases found; exact pair⟩
    · exact kept j a found
  unfold recordInclusion at step
  split at step
  · rename_i inside
    split at step
    · split at step
      · cases step
        exact put inside
      · cases step
        exact ⟨sized, kept⟩
    · cases step
      exact put inside
  · cases step

/-! ## Balances after the rewards and penalties -/

/-- The deltas apply exactly at a valid position with both entries and no overflow. -/
theorem applyDeltas_eq_ok_iff {rewards penalties : Array Gwei} {position : Nat} :
    applyDeltas rewards penalties state position = .ok after ↔
      -- Its position is below `2^64`, and it names a balance.
      position < 2 ^ 64 ∧ position < rewards.size ∧ position < penalties.size ∧
      ∃ inside : position < state.balances.data.size,
        -- That balance plus the reward stays below `2^64`.
        state.balances.data[position].toNat + (rewards.getD position 0).toNat < 2 ^ 64 ∧
          -- The new balance is the old one plus the reward, minus the penalty.
          --
          -- It is zero if the penalty is larger.
          after = state.putBalance position inside
            (saturatingSub (state.balances.data[position] + rewards.getD position 0)
              (penalties.getD position 0)) := by
  simp only [applyDeltas, liftAccessor_ok, bind_ok_iff, increaseBalance_eq_ok_iff,
    decreaseBalance_eq_ok_iff, exists_rewardEntry (0 : Gwei)]
  constructor
  · rintro ⟨converted, convertedOk, reward, _, ⟨inside, fits, rfl⟩, penalty, again, rfl⟩
    obtain ⟨small, same⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp convertedOk)
    subst same
    exact ⟨small, reward, penalty, inside, fits, by simp [BeaconState.putBalance]⟩
  · rintro ⟨small, reward, penalty, inside, fits, rfl⟩
    -- Below `2^64` the position is its own validator position.
    have same : position.toUInt64.toNat = position := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
    have inside' : position.toUInt64.toNat < state.balances.data.size := by rw [same]; exact inside
    refine ⟨position.toUInt64, by rw [liftArith, ofNatChecked_of_lt small]; rfl, reward, _,
      ⟨inside', by simpa [same] using fits, rfl⟩, penalty,
      by simpa [BeaconState.putBalance] using inside',
      by simp [BeaconState.putBalance, same]⟩

/-- Applying the deltas of one validator changes only the balances. -/
theorem applyDeltas_frame {rewards penalties : Array Gwei} {index : Nat}
    (computed : applyDeltas rewards penalties state index = .ok after) :
    after = { state with balances := after.balances } := by
  obtain ⟨_, _, _, _, _, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
  rfl

/-- Applying some deltas to every validator changes only the balances. -/
theorem applyAllDeltas_frame {deltas : Array Gwei × Array Gwei}
    (computed : applyAllDeltas state deltas = .ok after) :
    after = { state with balances := after.balances } :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => b = { a with balances := b.balances })
    (fun _ => rfl) (fun one two => by rw [two, one]) (fun _ _ _ ok => applyDeltas_frame ok) computed

/-- Rewards and penalties change only the balances, at every fork. -/
theorem processRewardsAndPenalties_frame {config : Config}
    (computed : processRewardsAndPenalties config state = .ok after) :
    after = { state with balances := after.balances } := by
  unfold processRewardsAndPenalties at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, _, _, applied⟩ := computed
    exact foldlM_ok_rel (fun a b : BeaconState preset fork => b = { a with balances := b.balances })
      (fun _ => rfl) (fun one two => by rw [two, one]) (fun _ _ _ ok => applyAllDeltas_frame ok)
      applied
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact applyAllDeltas_frame applied

/-- A fold over the first positions whose step acts on the balance at its own position.

Each step from a state with a kept property gives a state with that property.

It relates the old and new entries at its position, and keeps the other entries.

The fold then gives a state with that property.

It relates the old and new entries at each of those positions, and keeps the entries past them. -/
theorem foldlM_range_balances {ε : Type}
    {step : BeaconState preset fork → Nat → Except ε (BeaconState preset fork)}
    (Keep : BeaconState preset fork → Prop) (Relates : Nat → Option Gwei → Option Gwei → Prop)
    {count : Nat}
    -- Each step from a state with a kept property gives a state with that property.
    --
    -- It relates the old and new entries at its position, and keeps the other entries.
    (stepped : ∀ {last next : BeaconState preset fork} {j : Nat}, j < count → Keep last →
      step last j = .ok next → Keep next ∧
        Relates j last.balances.data[j]? next.balances.data[j]? ∧
        ∀ k, k ≠ j → next.balances.data[k]? = last.balances.data[k]?)
    (kept : Keep state)
    (computed : (List.range count).foldlM step state = .ok after) :
    -- The fold then gives a state with that property.
    --
    -- It relates the old and new entries at each of those positions.
    --
    -- It keeps the entries past them.
    Keep after ∧ ∀ i, (i < count → Relates i state.balances.data[i]? after.balances.data[i]?) ∧
      (count ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  induction count generalizing after with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨kept, fun _ => ⟨fun lt => absurd lt (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  | succ count ih =>
    rw [List.range_succ, List.foldlM_append, bind_ok_iff] at computed
    obtain ⟨middle, folded, last⟩ := computed
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at last
    obtain ⟨final, step, rfl⟩ := last
    obtain ⟨keptMiddle, low⟩ := ih (fun lt => stepped (Nat.lt_succ_of_lt lt)) folded
    obtain ⟨keptFinal, atCount, other⟩ := stepped (Nat.lt_succ_self count) keptMiddle step
    rw [(low count).2 (Nat.le_refl _)] at atCount
    refine ⟨keptFinal, fun i => ⟨fun lt => ?_, fun ge => ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · rw [other i (by omega)]
        exact (low i).1 lt
      · exact atCount
    · rw [other i (by omega)]
      exact (low i).2 (by omega)

/-- The deltas of the first positions each apply at their own position.

The other balances stay. -/
private theorem foldlM_applyDeltas_balances {rewards penalties : Array Gwei} {count : Nat}
    (computed : (List.range count).foldlM (applyDeltas rewards penalties) state = .ok after) :
    ∀ i, (i < count → ∃ balance, state.balances.data[i]? = some balance ∧
      balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
      after.balances.data[i]? =
        some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
    (count ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  refine (foldlM_range_balances (fun _ => True) (fun i old new => ∃ balance, old = some balance ∧
    balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
    new = some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0)))
    (fun {middle final j} lt _ step => ?_) trivial computed).2
  obtain ⟨_, _, _, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp step
  refine ⟨trivial, ⟨middle.balances.data[j], Array.getElem?_eq_getElem inside, fits, ?_⟩,
    fun k ne => ?_⟩
  · simp [BeaconState.putBalance, inside]
  · simp [BeaconState.putBalance, Ne.symm ne]

/-- Applying some deltas changes the balance of each validator.

The step has read a reward and a penalty for every validator. -/
theorem applyAllDeltas_balances {rewards penalties : Array Gwei}
    (computed : applyAllDeltas state (rewards, penalties) = .ok after) (i : Nat) :
    -- It becomes the old balance plus the reward, minus the penalty.
    --
    -- It is zero if the penalty is larger.
    --
    -- That old balance exists, and adding the reward to it stays below `2^64`.
    (i < state.validators.data.size → ∃ balance, state.balances.data[i]? = some balance ∧
      balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
      after.balances.data[i]? =
        some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
    -- The balances past the registry stay.
    (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) :=
  foldlM_applyDeltas_balances computed i

/-- A list of deltas acts on each balance in the order of the list.

This holds when the deltas apply. -/
theorem foldlM_applyAllDeltas_balances {deltas : List (Array Gwei × Array Gwei)}
    (computed : deltas.foldlM applyAllDeltas state = .ok after) (i : Nat) :
    -- Each one adds the reward of the validator, then subtracts its penalty, stopping at zero.
    (i < state.validators.data.size → after.balances.data[i]? =
      state.balances.data[i]?.map fun balance => deltas.foldl (fun balance delta =>
        saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) balance) ∧
    -- Each of those sums stays below `2^64`, so a checked addition of each reward succeeds.
    (i < state.validators.data.size → ∀ balance, state.balances.data[i]? = some balance →
      deltas.foldlM (fun balance delta => (addChecked balance (delta.1.getD i 0)).map
          fun raised => saturatingSub raised (delta.2.getD i 0)) balance =
        .ok (deltas.foldl (fun balance delta =>
          saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) balance)) ∧
    -- The balances past the registry stay.
    (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  induction deltas generalizing state with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => by cases state.balances.data[i]? <;> rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons delta deltas ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, applied, folded⟩ := computed
    -- The first deltas keep the registry, so the rest apply to a registry of the same size.
    have sizes := sameSizes_applyAllDeltas applied
    have later := ih (state := middle) folded
    rw [sizes.1] at later
    have first := applyAllDeltas_balances (rewards := delta.1) (penalties := delta.2) applied i
    refine ⟨fun lt => ?_, fun lt balance held => ?_, fun ge => (later.2.2 ge).trans (first.2 ge)⟩
    · obtain ⟨balance, found, -, raised⟩ := first.1 lt
      rw [later.1 lt, raised, found]
      rfl
    · obtain ⟨balance', found, fits, raised⟩ := first.1 lt
      obtain rfl : balance' = balance := Option.some.inj (found.symm.trans held)
      -- The first reward fits, so the checked addition gives the wrapping sum.
      rw [List.foldlM_cons, addChecked_of_lt fits]
      exact later.2.1 lt _ raised

/-- Before Altair and after the first epoch, rewards and penalties apply the attestation deltas.

This holds when the step succeeds. -/
theorem processRewardsAndPenalties_balances_of_lt_altair {config : Config}
    (before : fork < .altair) (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∃ rewards penalties, getAttestationDeltas config state before = .ok (rewards, penalties) ∧
      -- The balance of each validator becomes the old balance plus the reward, minus the penalty.
      --
      -- It stops at zero when the penalty is larger.
      --
      -- That old balance exists, and adding the reward to it stays below `2^64`.
      ∀ i, (i < state.validators.data.size → ∃ balance, state.balances.data[i]? = some balance ∧
        balance.toNat + (rewards.getD i 0).toNat < 2 ^ 64 ∧
        after.balances.data[i]? =
          some (saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0))) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [processRewardsAndPenalties, later, notAltair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨⟨rewards, penalties⟩, found, applied⟩ := computed
  exact ⟨rewards, penalties, found, applyAllDeltas_balances applied⟩

/-- From Altair and after the first epoch, rewards and penalties apply the deltas of each flag.

They then apply the inactivity deltas.

This holds when the step succeeds. -/
theorem processRewardsAndPenalties_balances_of_altair {config : Config}
    (altair : .altair ≤ fork) (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∃ flagDeltas inactivityDeltas,
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM (getFlagIndexDeltas state altair) =
        .ok flagDeltas ∧
      getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
      -- Each set of deltas adds a validator's reward to its balance, then subtracts its penalty.
      --
      -- The balance stops at zero when the penalty is larger.
      ∀ i, (i < state.validators.data.size → after.balances.data[i]? =
        state.balances.data[i]?.map fun balance =>
          (flagDeltas ++ [inactivityDeltas]).foldl (fun balance delta =>
            saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) balance) ∧
      -- Each of those sums stays below `2^64`, so a checked addition of each reward succeeds.
      (i < state.validators.data.size → ∀ balance, state.balances.data[i]? = some balance →
        (flagDeltas ++ [inactivityDeltas]).foldlM (fun balance delta =>
            (addChecked balance (delta.1.getD i 0)).map
              fun raised => saturatingSub raised (delta.2.getD i 0)) balance =
          .ok ((flagDeltas ++ [inactivityDeltas]).foldl (fun balance delta =>
            saturatingSub (balance + delta.1.getD i 0) (delta.2.getD i 0)) balance)) ∧
      -- The balances past the registry stay.
      (state.validators.data.size ≤ i → after.balances.data[i]? = state.balances.data[i]?) := by
  simp only [processRewardsAndPenalties, later, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨flagDeltas, flagged, inactivityDeltas, penalized, applied⟩ := computed
  exact ⟨flagDeltas, inactivityDeltas, flagged, penalized,
    foldlM_applyAllDeltas_balances applied⟩

/-! ## Unpaid penalties across a sequence of deltas -/

/-- Add a reward and apply a saturating penalty to a natural balance. -/
def applyRewardPenaltyNat (balance : Nat) (delta : Nat × Nat) : Nat :=
  balance + delta.1 - delta.2

/-- Sum the penalties left unpaid as each delta adds its reward, then subtracts its penalty.

At each step that is the amount by which the penalty exceeds the balance plus the reward. -/
def unpaidPenalty : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | balance, delta :: rest =>
    (delta.2 - (balance + delta.1)) + unpaidPenalty (applyRewardPenaltyNat balance delta) rest

/-- The run ends at the start balance plus the rewards and the unpaid total, minus the penalties. -/
theorem unpaidPenalty_balance (balance : Nat) (deltas : List (Nat × Nat)) :
    deltas.foldl applyRewardPenaltyNat balance + (deltas.map Prod.snd).sum =
      balance + (deltas.map Prod.fst).sum + unpaidPenalty balance deltas := by
  induction deltas generalizing balance with
  | nil => simp [unpaidPenalty]
  | cons delta rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, unpaidPenalty]
    have tail := ih (balance := applyRewardPenaltyNat balance delta)
    unfold applyRewardPenaltyNat at *
    omega

private theorem unpaidPenalty_take_le (balance : Nat) (deltas : List (Nat × Nat)) (k : Nat) :
    unpaidPenalty balance (deltas.take k) ≤ unpaidPenalty balance deltas := by
  induction deltas generalizing balance k with
  | nil => simp [unpaidPenalty]
  | cons delta rest ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [List.take_succ_cons, unpaidPenalty]
      exact Nat.add_le_add_left (ih (balance := applyRewardPenaltyNat balance delta) (k := k)) _

/-- No penalty goes unpaid when the start balance covers all of them. -/
theorem unpaidPenalty_eq_zero_of_sum_le {balance : Nat} {deltas : List (Nat × Nat)}
    (covered : (deltas.map Prod.snd).sum ≤ balance) : unpaidPenalty balance deltas = 0 := by
  induction deltas generalizing balance with
  | nil => rfl
  | cons delta rest ih =>
    simp only [List.map_cons, List.sum_cons] at covered
    simp only [unpaidPenalty, applyRewardPenaltyNat]
    rw [ih (by omega)]
    omega

/-- The unpaid total is the largest shortfall of a prefix of the deltas.

That shortfall is the amount by which the prefix's penalties exceed the balance plus its rewards. -/
theorem unpaidPenalty_eq_max_prefix (balance : Nat) (deltas : List (Nat × Nat)) :
    -- Every prefix falls short by at most the unpaid total.
    (∀ k, ((deltas.take k).map Prod.snd).sum -
        (balance + ((deltas.take k).map Prod.fst).sum) ≤ unpaidPenalty balance deltas) ∧
    -- Some prefix falls short by exactly the unpaid total.
    ∃ k ≤ deltas.length, unpaidPenalty balance deltas =
      ((deltas.take k).map Prod.snd).sum - (balance + ((deltas.take k).map Prod.fst).sum) := by
  refine ⟨fun k => ?_, ?_⟩
  · have balanceOfPrefix := unpaidPenalty_balance balance (deltas.take k)
    have bound := unpaidPenalty_take_le balance deltas k
    omega
  · induction deltas generalizing balance with
    | nil => exact ⟨0, Nat.le_refl _, by simp [unpaidPenalty]⟩
    | cons delta rest ih =>
      have attained := ih (balance := applyRewardPenaltyNat balance delta)
      by_cases paid : unpaidPenalty (applyRewardPenaltyNat balance delta) rest = 0
      · refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        simp [unpaidPenalty, paid]
      · obtain ⟨k, inside, attained⟩ := attained
        refine ⟨k + 1, Nat.succ_le_succ inside, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, unpaidPenalty]
        unfold applyRewardPenaltyNat at *
        omega

/-- A checked run over delta sets ends at the natural run at one position. -/
theorem toNat_foldlM_addChecked_saturatingSub {deltas : List (Array Gwei × Array Gwei)}
    {i : Nat} {balance result : Gwei}
    (computed : deltas.foldlM (fun balance delta => (addChecked balance (delta.1.getD i 0)).map
      fun raised => saturatingSub raised (delta.2.getD i 0)) balance = .ok result) :
    result.toNat =
      (deltas.map fun delta => ((delta.1.getD i 0).toNat, (delta.2.getD i 0).toNat)).foldl
        applyRewardPenaltyNat balance.toNat := by
  induction deltas generalizing balance with
  | nil =>
    cases computed
    rfl
  | cons delta rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, next, folded⟩ := computed
    have mapped : (fun raised => saturatingSub raised (delta.2.getD i 0)) <$>
        addChecked balance (delta.1.getD i 0) = .ok middle := next
    obtain ⟨raised, added, rfl⟩ := map_ok_iff.mp mapped
    have sum := (addChecked_ok_iff.mp added).2
    rw [ih (balance := _) folded, List.map_cons, List.foldl_cons, applyRewardPenaltyNat,
      toNat_saturatingSub, sum]

/-- When a list of delta sets applies, a balance in the registry obeys an equation.

The final balance plus the penalties is the old balance plus the rewards plus the unpaid total. -/
theorem foldlM_applyAllDeltas_balance_unpaid {deltas : List (Array Gwei × Array Gwei)} {i : Nat}
    {balance : Gwei} (inside : i < state.validators.data.size)
    (held : state.balances.data[i]? = some balance)
    (computed : deltas.foldlM applyAllDeltas state = .ok after) :
    ∃ result, after.balances.data[i]? = some result ∧
      -- The reward and the penalty of the validator in each set, in the order they apply.
      let amounts := deltas.map fun delta => ((delta.1.getD i 0).toNat, (delta.2.getD i 0).toNat)
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  obtain ⟨balances, checked, _⟩ := foldlM_applyAllDeltas_balances computed i
  rw [balances inside, held]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [toNat_foldlM_addChecked_saturatingSub (checked inside balance held)]
  exact unpaidPenalty_balance _ _

/-- From Altair and after the first epoch, the unpaid total closes a balance of a successful step.

Its final value plus the penalties is the old one plus the rewards plus the unpaid total. -/
theorem processRewardsAndPenalties_balance_unpaid_of_altair {config : Config} {i : Nat}
    {balance : Gwei} (altair : .altair ≤ fork) (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (inside : i < state.validators.data.size) (held : state.balances.data[i]? = some balance)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∃ flagDeltas inactivityDeltas result,
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM (getFlagIndexDeltas state altair) =
        .ok flagDeltas ∧
      getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
      after.balances.data[i]? = some result ∧
      -- The reward and the penalty of the validator in each flag's set, then in the inactivity set.
      let amounts := (flagDeltas ++ [inactivityDeltas]).map fun delta =>
        ((delta.1.getD i 0).toNat, (delta.2.getD i 0).toNat)
      -- The final balance plus the penalties is the old balance plus the rewards plus the unpaid.
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  simp only [processRewardsAndPenalties, later, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨flags, flagged, inactivity, penalized, applied⟩ := computed
  obtain ⟨result, found, unpaid⟩ := foldlM_applyAllDeltas_balance_unpaid inside held applied
  exact ⟨flags, inactivity, result, flagged, penalized, found, unpaid⟩

/-- Before Altair and after the first epoch, the unpaid total closes a balance of a successful step.

Its final value plus the penalty is the old one plus the reward plus the unpaid total. -/
theorem processRewardsAndPenalties_balance_unpaid_of_lt_altair {config : Config} {i : Nat}
    {balance : Gwei} (before : fork < .altair) (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (inside : i < state.validators.data.size) (held : state.balances.data[i]? = some balance)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∃ rewards penalties result,
      getAttestationDeltas config state before = .ok (rewards, penalties) ∧
      after.balances.data[i]? = some result ∧
      -- The attestation deltas sum every reward and every penalty into one pair, applied once.
      let amounts := [((rewards.getD i 0).toNat, (penalties.getD i 0).toNat)]
      -- The final balance plus the penalty is the old balance plus the reward plus the unpaid.
      result.toNat + (amounts.map Prod.snd).sum =
        balance.toNat + (amounts.map Prod.fst).sum + unpaidPenalty balance.toNat amounts := by
  obtain ⟨rewards, penalties, deltas, balances⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before later computed
  obtain ⟨initial, found, fits, result⟩ := (balances i).1 inside
  obtain rfl : initial = balance := Option.some.inj (found.symm.trans held)
  refine ⟨rewards, penalties, _, deltas, result, ?_⟩
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unpaidPenalty]
  rw [toNat_saturatingSub, toNat_add_of_lt fits]
  omega

/-! ## A bound on what the step adds -/

/-- Bounds at each position by a factor times a quotient bound the sum in the same way. -/
private theorem sum_map_mul_le {n scale factor divisor : Nat} {f g : Nat → Nat}
    (pointwise : ∀ j ∈ List.range n, f j * scale ≤ factor * (g j / divisor)) :
    ((List.range n).map f).sum * scale ≤ factor * (((List.range n).map g).sum / divisor) := by
  rw [← sum_map_mul_right]
  refine Nat.le_trans (sum_map_le_sum_map pointwise) ?_
  rw [sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (sum_map_div_le _ _ _)

/-- From Altair, take the rewards of one flag over the registry.

In all they are at most the weight of the flag in the base reward per increment.

That needs each position of the registry to fit 64 bits. -/
theorem getFlagIndexDeltas_rewards_le {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (indexable : state.RegistryIndexable)
    (computed : getFlagIndexDeltas state altair flagIndex = .ok (rewards, penalties))
    {participating : List ValidatorIndex}
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    {participatingBalance total perIncrement : Gwei}
    (weighed : getTotalBalance state participating = .ok participatingBalance)
    (active : getTotalActiveBalance state = .ok total)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement) :
    -- Both sides are multiplied by 64 per active increment, so with none the bound says nothing.
    ((List.range state.validators.data.size).map fun index =>
        (rewards.getD index 0).toNat).sum *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      -- The weight counts once for each increment that set the flag in the previous epoch.
      --
      -- It is scaled by those increments over the active ones, a ratio that can exceed one.
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
        (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 := by
  obtain ⟨named, small, balance⟩ := getTotalBalance_ok_iff.mp weighed
  -- The effective balance of each validator that set the flag, and zero elsewhere.
  let marked : Nat → Nat := fun j =>
    if ((markIndices state.validators.data.size participating)[j]?).getD false then
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
    else 0
  have pointwise : ∀ j ∈ List.range state.validators.data.size,
      (rewards.getD j 0).toNat *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
          (participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
          (marked j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
    intro j _
    by_cases present : ∃ participant ∈ participating, participant.toNat = j
    · obtain ⟨participant, member, rfl⟩ := present
      obtain ⟨base, leak, based, -, reward⟩ :=
        getFlagIndexDeltas_reward indexable computed flagged weighed active member
      obtain ⟨validator, found, value⟩ := getBaseReward_eq_mul_of_altair altair per based
      have mark :
          ((markIndices state.validators.data.size participating)[participant.toNat]?).getD false =
            true := by
        rw [getElem?_markIndices]
        simp only [named participant member, ↓reduceIte, Option.getD_some, List.any_eq_true,
          beq_iff_eq]
        exact ⟨participant, member, rfl⟩
      have height : marked participant.toNat = validator.effectiveBalance.toNat := by
        simp only [marked, mark, ↓reduceIte, found, Option.map_some, Option.getD_some]
      rw [reward, height]
      split
      · simp
      · refine Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_eq ?_)
        rw [value]
        ac_rfl
    · have absent : ∀ participant ∈ participating, participant.toNat ≠ j :=
        fun participant member same => present ⟨participant, member, same⟩
      rw [getFlagIndexDeltas_absent computed flagged absent]
      simp
  -- The marked effective balances add up to at most the balance that set the flag.
  have whole : ((List.range state.validators.data.size).map marked).sum ≤
      participatingBalance.toNat := by
    have covers : sumMarked state.validators.data
        (markIndices state.validators.data.size participating) ≤ participatingBalance.toNat := by
      rw [balance, UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      exact Nat.le_max_right _ _
    rw [sumMarked_eq_sum] at covers
    exact covers
  refine Nat.le_trans (sum_map_mul_le pointwise) ?_
  rw [Nat.pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right whole)

/-- A measure of states that the deltas at one position raise by at most the reward there.

The sum of the balances is one. -/
def DeltasRaise (measure : BeaconState preset fork → Nat) : Prop :=
  ∀ {rewards penalties : Array Gwei} {index : Nat} {state after : BeaconState preset fork},
    applyDeltas rewards penalties state index = .ok after →
      measure after ≤ measure state + (rewards.getD index 0).toNat

/-- Applying the deltas of one validator raises the sum of the balances by at most its reward. -/
theorem deltasRaise_balanceSum : DeltasRaise (preset := preset) (fork := fork) balanceSum := by
  intro rewards penalties index state after computed
  obtain ⟨_, _, _, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have replaced := sum_set_add (l := state.balances.data.toList.map (·.toNat))
    (i := index) (by simpa using inside)
    (saturatingSub (state.balances.data[index] + rewards.getD index 0)
      (penalties.getD index 0)).toNat
  simp only [List.getElem_map, Array.getElem_toList] at replaced
  have value : (saturatingSub (state.balances.data[index] + rewards.getD index 0)
      (penalties.getD index 0)).toNat = state.balances.data[index].toNat +
        (rewards.getD index 0).toNat - (penalties.getD index 0).toNat := by
    rw [toNat_saturatingSub, toNat_add_of_lt fits]
  omega

/-- The deltas at some positions raise such a measure by at most their rewards. -/
theorem DeltasRaise.foldlM_applyDeltas_le {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) {rewards penalties : Array Gwei} :
    ∀ {indices : List Nat} {state after : BeaconState preset fork},
      indices.foldlM (applyDeltas rewards penalties) state = .ok after →
        measure after ≤ measure state +
          (indices.map fun index => (rewards.getD index 0).toNat).sum
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | index :: rest, state, after, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    have first := raise step
    have others := raise.foldlM_applyDeltas_le folded
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The deltas at some positions raise the sum of the balances by at most their rewards. -/
theorem balanceSum_foldlM_applyDeltas_le {rewards penalties : Array Gwei} {indices : List Nat}
    {state after : BeaconState preset fork}
    (computed : indices.foldlM (applyDeltas rewards penalties) state = .ok after) :
    balanceSum after ≤ balanceSum state +
      (indices.map fun index => (rewards.getD index 0).toNat).sum :=
  deltasRaise_balanceSum.foldlM_applyDeltas_le computed

/-- Deltas applied in turn raise such a measure by at most all their rewards. -/
private theorem DeltasRaise.foldlM_applyAllDeltas_le {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) :
    ∀ {deltas : List (Array Gwei × Array Gwei)} {state after : BeaconState preset fork},
      deltas.foldlM applyAllDeltas state = .ok after →
        measure after ≤ measure state + (deltas.map fun delta =>
          ((List.range state.validators.data.size).map fun index =>
            (delta.1.getD index 0).toNat).sum).sum
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | delta :: rest, state, after, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    have first : measure next ≤ measure state +
        ((List.range state.validators.data.size).map fun index =>
          (delta.1.getD index 0).toNat).sum :=
      raise.foldlM_applyDeltas_le step
    have others := raise.foldlM_applyAllDeltas_le folded
    rw [(sameSizes_applyAllDeltas step).1] at others
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From Altair, the step raises such a measure by at most the sum of three bounds.

Each bound is the weight of its flag in the base reward per increment.

That needs each position of the registry to fit 64 bits. -/
theorem processRewardsAndPenalties_measure_le {config : Config}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex)) :
    -- Both sides are multiplied by 64 per active increment, so with none the bound says nothing.
    measure after *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      measure state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          -- Each bound counts once for each increment that set the flag in the previous epoch.
          --
          -- It is scaled by those increments over the active ones, a ratio that can exceed one.
          PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
            ((participatingBalance flagIndex).toNat /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  simp only [processRewardsAndPenalties, genesis, altair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨flagDeltas, flagged, ⟨inactivityRewards, inactivityPenalties⟩, penalized, applied⟩ :=
    computed
  have raised := raise.foldlM_applyAllDeltas_le applied
  -- The inactivity deltas hold no reward.
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, getInactivityPenaltyDeltas_rewards penalized, UInt64.toNat_zero, List.map_const',
    List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at raised
  have flags : (flagDeltas.map fun deltas =>
      ((List.range state.validators.data.size).map fun index =>
        (deltas.1.getD index 0).toNat).sum *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat)).sum ≤
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
          ((participatingBalance flagIndex).toNat /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum := by
    refine sum_map_le_sum_map_of_mapM_ok ?_ flagged
    rintro flagIndex ⟨rewards, penalties⟩ step
    obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
    exact getFlagIndexDeltas_rewards_le indexable step listed weighs active per
  have scaled := Nat.mul_le_mul_right
    (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) raised
  rw [Nat.add_mul, ← sum_map_mul_right _ _ flagDeltas] at scaled
  exact Nat.le_trans scaled (Nat.add_le_add_left flags _)

/-- From Altair, the step raises the sum of the balances by at most the sum of three bounds.

Each bound is the weight of its flag in the base reward per increment.

That needs each position of the registry to fit 64 bits. -/
theorem processRewardsAndPenalties_balanceSum_le {config : Config}
    (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex)) :
    -- Both sides are multiplied by 64 per active increment, so with none the bound says nothing.
    balanceSum after *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      balanceSum state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          -- Each bound counts once for each increment that set the flag in the previous epoch.
          --
          -- It is scaled by those increments over the active ones, a ratio that can exceed one.
          PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
            ((participatingBalance flagIndex).toNat /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum :=
  processRewardsAndPenalties_measure_le deltasRaise_balanceSum altair indexable computed active
    per weighed

/-- The weights of the three flags add up to 54. -/
private theorem sum_flag_weights :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum = 54 := by
  decide

/-- From Altair, take a step where no flag was set by more balance than is active.

The flags are those of the previous epoch, and the active balance is that of the current one.

Then the step raises such a measure by at most 54/64 of the base reward per increment.

It counts once for each active increment.

That needs each position of the registry to fit 64 bits, and an increment above zero. -/
theorem processRewardsAndPenalties_measure_le_of_participating_le {config : Config}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    measure after ≤ measure state +
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 / 64 := by
  have bound :=
    processRewardsAndPenalties_measure_le raise altair indexable computed active per weighed
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator] at bound
  have positive : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))) increment
  -- Each flag counts at most every active increment.
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum ≤
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum *
        (perIncrement.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))) := by
    rw [← sum_map_mul_right]
    refine sum_map_le_sum_map fun flagIndex _ => ?_
    have share : (participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept flagIndex))
    rw [Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul share share))
  rw [sum_flag_weights] at flags
  -- From here on the active increments are one number, and the rest rearranges products.
  generalize total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increments at *
  have combined : measure after * 64 * increments ≤
      (measure state * 64 + increments * perIncrement.toNat * 54) * increments := by
    calc measure after * 64 * increments = measure after * (increments * 64) := by ac_rfl
      _ ≤ measure state * (increments * 64) +
          54 * (perIncrement.toNat * (increments * increments)) :=
        Nat.le_trans bound (Nat.add_le_add_left flags _)
      _ = (measure state * 64 + increments * perIncrement.toNat * 54) * increments := by
        rw [Nat.add_mul]
        ac_rfl
  have cancelled := Nat.le_of_mul_le_mul_right combined positive
  omega

/-- From Altair, take a step where no flag was set by more balance than is active.

The flags are those of the previous epoch, and the active balance is that of the current one.

Then the step raises the sum of the balances by at most 54/64 of the base reward per increment.

It counts once for each active increment.

That needs each position of the registry to fit 64 bits, and an increment above zero. -/
theorem processRewardsAndPenalties_balanceSum_le_of_participating_le {config : Config}
    (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total perIncrement : Gwei} (active : getTotalActiveBalance state = .ok total)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    balanceSum after ≤ balanceSum state +
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 / 64 :=
  processRewardsAndPenalties_measure_le_of_participating_le deltasRaise_balanceSum altair
    indexable computed active per weighed kept increment

end EthLib.Consensus
