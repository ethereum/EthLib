module

public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.Nat
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Accessors
public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Preset
import Batteries.Data.UInt

/-!
# Proofs: state accessors

It proves what the accessors of the beacon state return, from active indices to circular buffers.

It also gives the size of a beacon committee, and bounds it when the active count is bounded.

Before Gloas the type of the registry keeps it within the limit of the preset.

From Gloas the registry is a progressive list.

So from Gloas, the theorems that need the registry within that limit take it as a hypothesis.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- Whether the validator at a position of the registry is active in an epoch.

A position outside the registry is not active. -/
def isActiveAt (state : BeaconState preset fork) (epoch : Epoch) (position : Nat) : Bool :=
  (state.validators.data[position]?.map (isActiveValidator · epoch)).getD false

/-- A position is active in an epoch exactly when it holds a validator active in that epoch. -/
theorem isActiveAt_eq_true_iff {state : BeaconState preset fork} {epoch : Epoch}
    {position : Nat} :
    isActiveAt state epoch position = true ↔ ∃ validator,
      state.validators.data[position]? = some validator ∧
        isActiveValidator validator epoch = true := by
  cases found : state.validators.data[position]? <;> simp [isActiveAt, found]

/-- Every effective balance of the registry is a whole number of increments. -/
def EffectiveBalancesAligned (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data,
    validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0

/-- Each largest effective balance of the preset is a whole number of increments.

These are the largest before Electra, the activation balance and the largest from Electra. -/
def MaxEffectiveBalancesAligned (preset : Preset) : Prop :=
  preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MIN_ACTIVATION_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA % preset.EFFECTIVE_BALANCE_INCREMENT = 0

/-- The mainnet preset has aligned largest values. -/
theorem maxEffectiveBalancesAligned_mainnet : MaxEffectiveBalancesAligned Preset.mainnet := by
  unfold MaxEffectiveBalancesAligned
  decide

/-- The minimal preset has aligned largest values. -/
theorem maxEffectiveBalancesAligned_minimal : MaxEffectiveBalancesAligned Preset.minimal := by
  unfold MaxEffectiveBalancesAligned
  decide

/-- With aligned largest values in the preset, the largest of each validator is aligned. -/
theorem maxEffectiveBalanceAtFork_aligned (maxAligned : MaxEffectiveBalancesAligned preset)
    (validator : Validator) :
    maxEffectiveBalanceAtFork preset fork validator % preset.EFFECTIVE_BALANCE_INCREMENT =
      0 := by
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  split
  · split
    · exact maxAligned.2.2
    · exact maxAligned.2.1
  · exact maxAligned.1

/-- The largest effective balance of a validator depends only on whether it compounds. -/
theorem maxEffectiveBalanceAtFork_of_compounding {old new : Validator}
    (same : hasCompoundingWithdrawalCredential new = hasCompoundingWithdrawalCredential old) :
    maxEffectiveBalanceAtFork preset fork new =
      maxEffectiveBalanceAtFork preset fork old := by
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  rw [same]

/-- The largest effective balance of a validator depends only on its credentials. -/
theorem maxEffectiveBalanceAtFork_of_credentials {old new : Validator}
    (same : new.withdrawalCredentials = old.withdrawalCredentials) :
    maxEffectiveBalanceAtFork preset fork new =
      maxEffectiveBalanceAtFork preset fork old :=
  maxEffectiveBalanceAtFork_of_compounding (by
    unfold hasCompoundingWithdrawalCredential
    rw [same])

/-- A registry within the limit of the preset fits 64-bit validator indices. -/
theorem BeaconState.RegistryWithinLimit.indexable {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) : state.RegistryIndexable :=
  Nat.le_trans within (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)

/-- A position of the validator registry, as a validator index, keeps its value.

Each position must fit 64 bits, which every reachable state guarantees. -/
theorem toNat_toUInt64_of_indexable {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {i : Nat} (lt : i < state.validators.data.size) :
    i.toUInt64.toNat = i := by
  exact Uint64.toNat_toUInt64 (Nat.lt_of_lt_of_le lt indexable)

/-- A position of the validator registry, as a validator index, keeps its value.

The registry must stay within the limit of the preset, which its type says before Gloas. -/
theorem toNat_toUInt64_of_lt {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {i : Nat} (lt : i < state.validators.data.size) :
    i.toUInt64.toNat = i :=
  toNat_toUInt64_of_indexable within.indexable lt

/-- An index whose position holds a validator active in an epoch is active in that epoch. -/
theorem mem_getActiveValidatorIndices_of_isActiveAt {state : BeaconState preset fork}
    {epoch : Epoch} {index : ValidatorIndex} (active : isActiveAt state epoch index.toNat = true) :
    index ∈ getActiveValidatorIndices state epoch := by
  obtain ⟨validator, found, isActive⟩ := isActiveAt_eq_true_iff.mp active
  simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists]
  exact ⟨validator, index.toNat, by simpa using found, isActive, by simp⟩

/-- The active positions of a registry, converted without a check, are the active indices. -/
private theorem map_activePositions (state : BeaconState preset fork) (epoch : Epoch) :
    (state.validators.data.toList.zipIdx.filterMap fun (validator, position) =>
        if isActiveValidator validator epoch then some position else none).map Nat.toUInt64 =
      getActiveValidatorIndices state epoch := by
  rw [getActiveValidatorIndices, List.map_filterMap]
  congr
  funext ⟨validator, position⟩
  dsimp only
  split <;> rfl

/-- A position is an active position exactly when the validator there is active. -/
private theorem mem_activePositions {state : BeaconState preset fork} {epoch : Epoch}
    {position : Nat} :
    position ∈ (state.validators.data.toList.zipIdx.filterMap fun (validator, position) =>
        if isActiveValidator validator epoch then some position else none) ↔
      ∃ inside : position < state.validators.data.size,
        isActiveValidator state.validators.data[position] epoch = true := by
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists]
  constructor
  · rintro ⟨validator, _, found, active, rfl⟩
    obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp (by simpa using found)
    exact ⟨inside, read ▸ active⟩
  · rintro ⟨inside, active⟩
    exact ⟨_, position, by simp [inside], active, rfl⟩

/-- The checked read gives the active indices exactly when each active position is below `2^64`.

The specification builds each active index with that check, so it fails otherwise.

Otherwise the pure list wraps some active position modulo `2^64`. -/
theorem getActiveValidatorIndicesChecked_eq_ok_iff {state : BeaconState preset fork}
    {epoch : Epoch} :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) ↔
    ∀ position (inside : position < state.validators.data.size),
      isActiveValidator state.validators.data[position] epoch = true → position < 2 ^ 64 := by
  rw [getActiveValidatorIndicesChecked, liftArith, mapError_ok_iff, mapM_ofNatChecked_eq_ok_iff,
    map_activePositions]
  simp only [and_true]
  constructor
  · intro below position inside active
    exact below position (mem_activePositions.mpr ⟨inside, active⟩)
  · intro below position member
    obtain ⟨inside, active⟩ := mem_activePositions.mp member
    exact below position inside active

/-- A successful checked read agrees with the pure list of active indices. -/
theorem getActiveValidatorIndicesChecked_ok {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex}
    (computed : getActiveValidatorIndicesChecked state epoch = .ok indices) :
    indices = getActiveValidatorIndices state epoch := by
  rw [getActiveValidatorIndicesChecked, liftArith, mapError_ok_iff,
    mapM_ofNatChecked_eq_ok_iff, map_activePositions] at computed
  exact computed.2

/-- The checked read fails only by an overflow. -/
theorem getActiveValidatorIndicesChecked_error {state : BeaconState preset fork} {epoch : Epoch}
    {error : AccessorError}
    (computed : getActiveValidatorIndicesChecked state epoch = .error error) :
    error = .arith .overflow := by
  rw [getActiveValidatorIndicesChecked, liftArith] at computed
  cases converted : (state.validators.data.toList.zipIdx.filterMap fun (validator, position) =>
      if isActiveValidator validator epoch then some position else none).mapM ofNatChecked with
  | ok => simp [converted, Except.mapError] at computed
  | error arith =>
    simp only [converted, Except.mapError, Except.error.injEq] at computed
    rw [← computed, mapM_ofNatChecked_error converted]

/-- An active position of `2^64` or more makes the checked read fail by an overflow. -/
theorem getActiveValidatorIndicesChecked_eq_error {state : BeaconState preset fork}
    {epoch : Epoch}
    (large : ¬ ∀ position (inside : position < state.validators.data.size),
      isActiveValidator state.validators.data[position] epoch = true → position < 2 ^ 64) :
    getActiveValidatorIndicesChecked state epoch = .error (.arith .overflow) := by
  cases computed : getActiveValidatorIndicesChecked state epoch with
  | ok indices =>
    rw [getActiveValidatorIndicesChecked_ok computed] at computed
    exact absurd (getActiveValidatorIndicesChecked_eq_ok_iff.mp computed) large
  | error error => rw [getActiveValidatorIndicesChecked_error computed]

/-- A successful checked read leaves every active position below `2^64`. -/
theorem lt_of_getActiveValidatorIndicesChecked_ok {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {position : Nat} {validator : Validator}
    (computed : getActiveValidatorIndicesChecked state epoch = .ok indices)
    (found : state.validators.data[position]? = some validator)
    (active : isActiveValidator validator epoch = true) : position < 2 ^ 64 := by
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  rw [getActiveValidatorIndicesChecked_ok computed] at computed
  exact getActiveValidatorIndicesChecked_eq_ok_iff.mp computed position inside active

/-- The checked read succeeds when every position of the registry fits in 64 bits. -/
theorem getActiveValidatorIndicesChecked_of_size_le {state : BeaconState preset fork}
    (small : state.validators.data.size ≤ 2 ^ 64) (epoch : Epoch) :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) :=
  getActiveValidatorIndicesChecked_eq_ok_iff.mpr fun _ inside _ => Nat.lt_of_lt_of_le inside small

/-- A registry within its preset limit has the same checked and pure active indices. -/
theorem getActiveValidatorIndicesChecked_of_within {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) :=
  getActiveValidatorIndicesChecked_of_size_le
    (Nat.le_trans within (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)) epoch

/-- A successful checked read lists exactly the indices that name an active validator. -/
theorem mem_iff_of_getActiveValidatorIndicesChecked_ok {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex}
    (computed : getActiveValidatorIndicesChecked state epoch = .ok indices)
    {index : ValidatorIndex} :
    index ∈ indices ↔
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true := by
  rw [getActiveValidatorIndicesChecked_ok computed]
  refine ⟨fun member => ?_, fun found =>
    mem_getActiveValidatorIndices_of_isActiveAt (isActiveAt_eq_true_iff.mpr found)⟩
  rw [getActiveValidatorIndicesChecked, liftArith, mapError_ok_iff,
    mapM_ofNatChecked_eq_ok_iff] at computed
  obtain ⟨small, same⟩ := computed
  rw [← map_activePositions, List.mem_map] at member
  obtain ⟨position, listed, rfl⟩ := member
  obtain ⟨inside, active⟩ := mem_activePositions.mp listed
  have fits : position.toUInt64.toNat = position := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small position listed)]
  rw [fits]
  exact ⟨_, by simp [inside], active⟩

/-- An index is active exactly when it names a validator that is active in the epoch.

Each position of the registry must fit 64 bits. -/
theorem mem_getActiveValidatorIndices_of_indexable {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {epoch : Epoch} {index : ValidatorIndex} :
    index ∈ getActiveValidatorIndices state epoch ↔
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true :=
  mem_iff_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_size_le indexable epoch)

/-- An index is active exactly when it names a validator that is active in the epoch. -/
theorem mem_getActiveValidatorIndices {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {epoch : Epoch} {index : ValidatorIndex} :
    index ∈ getActiveValidatorIndices state epoch ↔
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true :=
  mem_getActiveValidatorIndices_of_indexable within.indexable

/-- Each active index names a position of the registry.

It needs no bound on the registry: a position that wraps to 64 bits only gets smaller. -/
theorem lt_size_of_mem_getActiveValidatorIndices {state : BeaconState preset fork}
    {epoch : Epoch} {index : ValidatorIndex}
    (member : index ∈ getActiveValidatorIndices state epoch) :
    index.toNat < state.validators.data.size := by
  simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, List.mem_zipIdx_iff_getElem?, Prod.exists] at member
  obtain ⟨_, position, found, -, rfl⟩ := member
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [Array.length_toList] at inside
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) inside

/-- The positions of the validators that pass a test increase strictly, as 64-bit indices.

That needs each position that passes to be below `2^64`. -/
theorem validatorPositions_sorted_of_fits {state : BeaconState preset fork}
    (test : Validator → Bool)
    (fits : ∀ entry ∈ state.validators.data.toList.zipIdx, test entry.1 = true →
      entry.2 < 2 ^ 64) :
    (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if test validator then some index.toUInt64 else none).Pairwise (· < ·) := by
  have base : state.validators.data.toList.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    have := List.pairwise_lt_range' (s := 0) (n := state.validators.data.toList.length)
    rw [← List.zipIdx_map_snd 0] at this
    exact List.pairwise_map.mp this
  refine List.Pairwise.filterMap _ ?_ (List.Pairwise.and_mem.mp base)
  rintro ⟨v, i⟩ ⟨w, j⟩ ⟨mi, mj, lt⟩ a ha b hb
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
  obtain ⟨vi, rfl⟩ := ha
  obtain ⟨wj, rfl⟩ := hb
  rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' (fits _ mi vi), UInt64.toNat_ofNat_of_lt' (fits _ mj wj)]
  exact lt

/-- The positions of the validators that pass a test increase strictly, as 64-bit indices.

That needs a registry within its limit. -/
theorem validatorPositions_sorted {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (test : Validator → Bool) :
    (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if test validator then some index.toUInt64 else none).Pairwise (· < ·) :=
  validatorPositions_sorted_of_fits test fun entry member _ => by
    have inside : entry.2 < state.validators.data.size := by
      simpa using (List.mem_zipIdx' member).1
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    have bound : state.validators.data.size ≤ _ := within
    omega

/-- After a successful checked read, the active indices increase strictly. -/
theorem sorted_of_getActiveValidatorIndicesChecked_ok {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex}
    (computed : getActiveValidatorIndicesChecked state epoch = .ok indices) :
    indices.Pairwise (· < ·) := by
  obtain rfl := getActiveValidatorIndicesChecked_ok computed
  refine validatorPositions_sorted_of_fits (isActiveValidator · epoch) fun entry member active => ?_
  obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp
    (by simpa using List.mem_zipIdx_iff_getElem?.mp member)
  exact getActiveValidatorIndicesChecked_eq_ok_iff.mp computed entry.2 inside (read ▸ active)

/-- The active indices increase strictly, when each position of the registry fits 64 bits. -/
theorem getActiveValidatorIndices_sorted_of_indexable {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).Pairwise (· < ·) :=
  sorted_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_size_le indexable epoch)

/-- The active indices increase strictly. -/
theorem getActiveValidatorIndices_sorted {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).Pairwise (· < ·) :=
  getActiveValidatorIndices_sorted_of_indexable within.indexable epoch

/-- Marking indices one after the other sets exactly the entries that some index names. -/
theorem getElem?_foldl_mark (indices : List ValidatorIndex) (init : Array Bool) (j : Nat) :
    (indices.foldl (fun marked index => marked.setIfInBounds index.toNat true) init)[j]? =
      init[j]?.map (· || indices.any (·.toNat == j)) := by
  induction indices generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.any_nil, Bool.or_false]
    cases init[j]? <;> rfl
  | cons index rest ih =>
    rw [List.foldl_cons, ih, Array.getElem?_setIfInBounds]
    by_cases same : index.toNat = j
    · subst same
      by_cases inside : index.toNat < init.size
      · simp [inside]
      · simp [inside]
    · have differ : (index.toNat == j) = false := by simpa using same
      cases init[j]? <;> simp [same, differ]

/-- The mark of a validator is set exactly when some index names it. -/
theorem getElem?_markIndices (size : Nat) (indices : List ValidatorIndex) (j : Nat) :
    (markIndices size indices)[j]? =
      if j < size then some (indices.any (·.toNat == j)) else none := by
  rw [markIndices, getElem?_foldl_mark]
  by_cases lt : j < size <;> simp [lt]

/-- Two lists with the same members mark the same validators. -/
theorem markIndices_congr {size : Nat} {first second : List ValidatorIndex}
    (same : ∀ index, index ∈ first ↔ index ∈ second) :
    markIndices size first = markIndices size second := by
  refine Array.ext_getElem? fun j => ?_
  rw [getElem?_markIndices, getElem?_markIndices]
  have : first.any (·.toNat == j) = second.any (·.toNat == j) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨x, m, e⟩ => ⟨x, (same x).mp m, e⟩, fun ⟨x, m, e⟩ => ⟨x, (same x).mpr m, e⟩⟩
  rw [this]

/-- A fold that adds the effective balance of each marked validator sums them by position. -/
private theorem foldl_zip_marks :
    -- The validators, their marks and the start of the sum are any.
    ∀ (validators : List Validator) (marks : List Bool) (sum : Nat),
      -- The fold over each validator paired with its mark adds the balance of the marked ones.
      (validators.zip marks).foldl (fun sum pair =>
          if pair.2 then sum + pair.1.effectiveBalance.toNat else sum) sum =
        -- It ends at the start plus a term for each position of the validators.
        sum + ((List.range validators.length).map fun j =>
          -- A position adds its effective balance when it is marked, and a missing mark is false.
          if marks.getD j false then
            ((validators[j]?).map (·.effectiveBalance.toNat)).getD 0
          else 0).sum
  | [], _, sum => by simp
  | _ :: _, [], sum => by
    simp only [List.zip_nil_right, List.foldl_nil, List.getD_nil, Bool.false_eq_true,
      ↓reduceIte, List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero]
  | validator :: validators, mark :: marks, sum => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_marks validators marks,
      List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some, Option.getD_some]
    cases mark <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The marked sum of the effective balances is their sum over the marked positions. -/
theorem sumMarked_eq_sum (validators : Array Validator) (marks : Array Bool) :
    sumMarked validators marks = ((List.range validators.size).map fun j =>
      if (marks[j]?).getD false then ((validators[j]?).map (·.effectiveBalance.toNat)).getD 0
      else 0).sum := by
  unfold sumMarked
  rw [← Array.foldl_toList, Array.toList_zip]
  change List.foldl (fun (sum : Nat) (pair : Validator × Bool) =>
      if pair.2 then sum + pair.1.effectiveBalance.toNat else sum) 0 _ = _
  rw [foldl_zip_marks, Nat.zero_add, Array.length_toList]
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- A total balance succeeds exactly when its indices name validators and their sum fits. -/
theorem getTotalBalance_ok_iff {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {total : Gwei} :
    -- The total balance of the indices is `total` exactly when three facts hold.
    getTotalBalance state indices = .ok total ↔
      -- Every index names a validator of the registry.
      (∀ index ∈ indices, index.toNat < state.validators.data.size) ∧
        -- The sum of the effective balances of the named validators, each once, is below `2 ^ 64`.
        sumMarked state.validators.data
          (markIndices state.validators.data.size indices) < 2 ^ 64 ∧
        -- The total is that sum, or one effective balance increment if the sum is smaller.
        total = max preset.EFFECTIVE_BALANCE_INCREMENT
          (sumMarked state.validators.data
            (markIndices state.validators.data.size indices)).toUInt64 := by
  unfold getTotalBalance
  cases found : indices.find? (state.validators.data.size ≤ ·.toNat) with
  | some index =>
    obtain ⟨outside, member⟩ := List.find?_eq_some_iff_append.mp found |>.imp_right
      fun ⟨as, bs, eq, _⟩ => eq ▸ List.mem_append_right as (List.mem_cons_self ..)
    have notAll : ¬ ∀ i ∈ indices, i.toNat < state.validators.data.size := fun inside => by
      have := inside index member
      simp at outside
      omega
    simp only [found]
    constructor
    · intro h
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · intro h
      exact absurd h.1 notAll
  | none =>
    have inside : ∀ index ∈ indices, index.toNat < state.validators.data.size := by
      intro index member
      have := List.find?_eq_none.mp found index member
      simp at this
      exact this
    simp only [found]
    by_cases big : 2 ^ 64 ≤ sumMarked state.validators.data
        (markIndices state.validators.data.size indices)
    · constructor
      · intro h
        simp [big, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · rintro ⟨-, lt, -⟩
        omega
    · have lt : sumMarked state.validators.data
          (markIndices state.validators.data.size indices) < 2 ^ 64 := by omega
      simp only [big, ite_false, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨inside, lt, rfl⟩
      · rintro ⟨-, -, rfl⟩
        rfl

/-- A total balance fails exactly in one of two cases, each with its own error. -/
theorem getTotalBalance_eq_error_iff {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {error : AccessorError} :
    -- The total balance of the indices fails with `error` exactly in one of two cases.
    getTotalBalance state indices = .error error ↔
      -- In the first, some index is the first one that names no validator of the registry.
      (∃ index, indices.find? (state.validators.data.size ≤ ·.toNat) = some index ∧
        -- The error then carries that index.
        error = .indexOutOfRange index) ∨
      -- In the second, every index names a validator of the registry.
      ((∀ index ∈ indices, index.toNat < state.validators.data.size) ∧
        -- Their effective balances, each validator once, sum to `2 ^ 64` or more.
        2 ^ 64 ≤ sumMarked state.validators.data
          (markIndices state.validators.data.size indices) ∧
        -- The error then carries that sum.
        error = .balanceOverflow (sumMarked state.validators.data
          (markIndices state.validators.data.size indices))) := by
  unfold getTotalBalance
  cases found : indices.find? (state.validators.data.size ≤ ·.toNat) with
  | some index =>
    obtain ⟨outside, member⟩ := List.find?_eq_some_iff_append.mp found |>.imp_right
      fun ⟨as, bs, eq, _⟩ => eq ▸ List.mem_append_right as (List.mem_cons_self ..)
    simp only [found, Option.some.injEq, exists_eq_left']
    change Except.error (.indexOutOfRange index) = Except.error error ↔ _
    refine ⟨fun h => .inl (Except.error.inj h).symm, ?_⟩
    rintro (rfl | ⟨inside, -⟩)
    · rfl
    · have := inside index member
      simp at outside
      omega
  | none =>
    have inside : ∀ index ∈ indices, index.toNat < state.validators.data.size := by
      intro index member
      have := List.find?_eq_none.mp found index member
      simp at this
      exact this
    simp only [found, reduceCtorEq, false_and, exists_false, false_or]
    split
    · rename_i big
      change Except.error (.balanceOverflow _) = Except.error error ↔ _
      exact ⟨fun h => ⟨inside, big, (Except.error.inj h).symm⟩, fun ⟨_, _, h⟩ => h ▸ rfl⟩
    · rename_i small
      exact ⟨(fun h => nomatch h), fun h => (small h.2.1).elim⟩

/-- A total balance is at least one effective balance increment. -/
theorem le_getTotalBalance {state : BeaconState preset fork} {indices : List ValidatorIndex}
    {total : Gwei} (ok : getTotalBalance state indices = .ok total) :
    preset.EFFECTIVE_BALANCE_INCREMENT ≤ total := by
  obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp ok
  rw [UInt64.max_def]
  split
  · assumption
  · exact UInt64.le_refl _

/-- A total balance is one increment exactly when its marked balances sum to at most that. -/
theorem getTotalBalance_eq_increment_iff {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {total : Gwei}
    (computed : getTotalBalance state indices = .ok total) :
    total = preset.EFFECTIVE_BALANCE_INCREMENT ↔
      sumMarked state.validators.data (markIndices state.validators.data.size indices) ≤
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  obtain ⟨-, small, rfl⟩ := getTotalBalance_ok_iff.mp computed
  rw [← UInt64.toNat_inj, UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  omega

/-- A total balance depends on its indices only as a set: their order and repeats do not matter. -/
theorem getTotalBalance_congr {state : BeaconState preset fork}
    {first second : List ValidatorIndex} (same : ∀ index, index ∈ first ↔ index ∈ second)
    {total : Gwei} :
    getTotalBalance state first = .ok total ↔ getTotalBalance state second = .ok total := by
  rw [getTotalBalance_ok_iff, getTotalBalance_ok_iff, markIndices_congr same]
  exact ⟨fun ⟨inside, rest⟩ => ⟨fun i m => inside i ((same i).mpr m), rest⟩,
    fun ⟨inside, rest⟩ => ⟨fun i m => inside i ((same i).mp m), rest⟩⟩

/-- A successful active-balance read is the total balance of the checked active indices. -/
theorem getTotalActiveBalance_ok {state : BeaconState preset fork} {total : Gwei}
    (computed : getTotalActiveBalance state = .ok total) :
    getTotalBalance state (getActiveValidatorIndices state (getCurrentEpoch state)) =
      .ok total := by
  obtain ⟨indices, checked, computed⟩ := bind_ok_iff.mp computed
  rw [getActiveValidatorIndicesChecked_ok checked] at computed
  exact computed

/-- The total active balance succeeds exactly when the active positions and balances fit. -/
theorem getTotalActiveBalance_eq_ok_iff {state : BeaconState preset fork} {total : Gwei} :
    -- The total active balance is `total` exactly when three facts hold.
    getTotalActiveBalance state = .ok total ↔
      -- The position of every validator active in the current epoch is below `2 ^ 64`.
      (∀ position (inside : position < state.validators.data.size),
        isActiveValidator state.validators.data[position] (getCurrentEpoch state) = true →
          position < 2 ^ 64) ∧
      -- The sum of the effective balances of the active validators is below `2 ^ 64`.
      sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getCurrentEpoch state))) < 2 ^ 64 ∧
      -- The total is that sum, or one effective balance increment if the sum is smaller.
      total = max preset.EFFECTIVE_BALANCE_INCREMENT
        (sumMarked state.validators.data (markIndices state.validators.data.size
          (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64 := by
  constructor
  · intro computed
    obtain ⟨indices, checked, -⟩ := bind_ok_iff.mp computed
    rw [getActiveValidatorIndicesChecked_ok checked] at checked
    obtain ⟨-, rest⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok computed)
    exact ⟨getActiveValidatorIndicesChecked_eq_ok_iff.mp checked, rest⟩
  · rintro ⟨fits, rest⟩
    rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_eq_ok_iff.mpr fits]
    refine getTotalBalance_ok_iff.mpr ⟨fun _ member => ?_, rest⟩
    exact lt_size_of_mem_getActiveValidatorIndices member

/-- The total active balance fails exactly in one of two cases, each with its own error. -/
theorem getTotalActiveBalance_eq_error_iff {state : BeaconState preset fork}
    {error : AccessorError} :
    -- The total active balance fails with `error` exactly in one of two cases.
    getTotalActiveBalance state = .error error ↔
      -- In the first, some active position is `2 ^ 64` or more, which can happen only from Gloas.
      (¬ (∀ position (inside : position < state.validators.data.size),
          isActiveValidator state.validators.data[position] (getCurrentEpoch state) = true →
            position < 2 ^ 64) ∧
        -- The error is then an overflow, which comes before the sum.
        error = .arith .overflow) ∨
      -- In the second, every validator active in the current epoch has a position below `2 ^ 64`.
      ((∀ position (inside : position < state.validators.data.size),
          isActiveValidator state.validators.data[position] (getCurrentEpoch state) = true →
            position < 2 ^ 64) ∧
        -- The sum of the effective balances of the active validators is `2 ^ 64` or more.
        2 ^ 64 ≤ sumMarked state.validators.data (markIndices state.validators.data.size
          (getActiveValidatorIndices state (getCurrentEpoch state))) ∧
        -- The error then carries that sum.
        error = .balanceOverflow (sumMarked state.validators.data
          (markIndices state.validators.data.size
            (getActiveValidatorIndices state (getCurrentEpoch state))))) := by
  by_cases fits : ∀ position (inside : position < state.validators.data.size),
      isActiveValidator state.validators.data[position] (getCurrentEpoch state) = true →
        position < 2 ^ 64
  · have inside : ∀ index ∈ getActiveValidatorIndices state (getCurrentEpoch state),
        index.toNat < state.validators.data.size :=
      fun _ member => lt_size_of_mem_getActiveValidatorIndices member
    -- Every active index names a validator, so the search for one out of range finds none.
    have none : (getActiveValidatorIndices state (getCurrentEpoch state)).find?
        (state.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro index member outside
      exact (Nat.not_le_of_lt (inside index member)) (decide_eq_true_eq.mp outside)
    rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_eq_ok_iff.mpr fits]
    change getTotalBalance state _ = _ ↔ _
    rw [getTotalBalance_eq_error_iff, none]
    simp only [reduceCtorEq, false_and, exists_false, false_or]
    refine ⟨fun ⟨_, rest⟩ => .inr ⟨fits, rest⟩, ?_⟩
    rintro (⟨large, -⟩ | ⟨-, rest⟩)
    · exact (large fits).elim
    · exact ⟨inside, rest⟩
  · rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_eq_error fits]
    refine ⟨fun h => .inl ⟨fits, (Except.error.inj h).symm⟩, ?_⟩
    rintro (⟨-, rfl⟩ | ⟨small, -⟩)
    · rfl
    · exact (fits small).elim

/-- The total active balance never fails on an index: every active index names a validator. -/
theorem getTotalActiveBalance_ne_indexOutOfRange {state : BeaconState preset fork}
    (index : ValidatorIndex) :
    getTotalActiveBalance state ≠ .error (.indexOutOfRange index) := fun computed => by
  rcases getTotalActiveBalance_eq_error_iff.mp computed with ⟨-, wrong⟩ | ⟨-, -, wrong⟩ <;>
    cases wrong

/-- From Electra, the pending balance of a validator succeeds exactly when its sum is below `2^64`.

The sum runs over the amounts of the pending partial withdrawals of that validator alone.

The result is then that sum. -/
theorem getPendingBalanceToWithdraw_ok_iff {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei} :
    getPendingBalanceToWithdraw state electra index = .ok amount ↔
      (((state.pendingPartialWithdrawals electra).data.toList.filter
          (·.validatorIndex = index)).map (·.amount.toNat)).sum < 2 ^ 64 ∧
        amount.toNat = (((state.pendingPartialWithdrawals electra).data.toList.filter
          (·.validatorIndex = index)).map (·.amount.toNat)).sum := by
  unfold getPendingBalanceToWithdraw
  simp only [EthLib.Base.sum_map_ite_eq_sum_filter
    fun withdrawal : PendingPartialWithdrawal => withdrawal.validatorIndex = index]
  split
  · rename_i sum converted
    have value := Uint64.ofNat?_eq_some_iff.mp converted
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨value ▸ sum.toNat_lt, value.symm⟩
    · rintro ⟨-, same⟩
      exact UInt64.toNat_inj.mp (same.trans value).symm
  · rename_i converted
    have := Uint64.ofNat?_eq_none_iff.mp converted
    simp only [reduceCtorEq, false_iff, not_and]
    omega

/-- From Electra, the pending balance of a validator fails exactly when its sum reaches `2^64`.

It then fails with a balance overflow that holds that sum. -/
theorem getPendingBalanceToWithdraw_eq_error_iff {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {error : AccessorError} :
    getPendingBalanceToWithdraw state electra index = .error error ↔
      2 ^ 64 ≤ (((state.pendingPartialWithdrawals electra).data.toList.filter
          (·.validatorIndex = index)).map (·.amount.toNat)).sum ∧
        error = .balanceOverflow (((state.pendingPartialWithdrawals electra).data.toList.filter
          (·.validatorIndex = index)).map (·.amount.toNat)).sum := by
  unfold getPendingBalanceToWithdraw
  simp only [EthLib.Base.sum_map_ite_eq_sum_filter
    fun withdrawal : PendingPartialWithdrawal => withdrawal.validatorIndex = index]
  split
  · rename_i sum converted
    have := Uint64.ofNat?_eq_some_iff.mp converted
    have := sum.toNat_lt
    simp only [reduceCtorEq, false_iff, not_and]
    omega
  · rename_i converted
    have := Uint64.ofNat?_eq_none_iff.mp converted
    simp only [Except.error.injEq]
    constructor
    · rintro rfl
      exact ⟨this, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- From Electra, the pending balance of a validator is zero exactly when each of its amounts is.

The amounts are those of its pending partial withdrawals. -/
theorem getPendingBalanceToWithdraw_eq_ok_zero_iff {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} :
    getPendingBalanceToWithdraw state electra index = .ok 0 ↔
      ∀ withdrawal ∈ (state.pendingPartialWithdrawals electra).data.toList,
        withdrawal.validatorIndex = index → withdrawal.amount = 0 := by
  rw [getPendingBalanceToWithdraw_ok_iff, UInt64.toNat_zero, eq_comm (a := 0),
    List.sum_eq_zero_iff_forall_eq_nat]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, vanish⟩ withdrawal member owned
    exact UInt64.toNat_inj.mp (vanish _ ⟨withdrawal, ⟨member, owned⟩, rfl⟩)
  · intro vanish
    have each : ∀ amount, (∃ withdrawal, (withdrawal ∈ (state.pendingPartialWithdrawals
        electra).data.toList ∧ withdrawal.validatorIndex = index) ∧
          withdrawal.amount.toNat = amount) → amount = 0 := by
      rintro amount ⟨withdrawal, ⟨member, owned⟩, rfl⟩
      simp [vanish withdrawal member owned]
    refine ⟨?_, each⟩
    rw [List.sum_eq_zero_iff_forall_eq_nat.mpr (by simpa using each)]
    omega

/-- From Electra, the pending balance of a validator bounds the amount of each of its withdrawals.

The withdrawals are those that wait in the queue of pending partial withdrawals. -/
theorem le_getPendingBalanceToWithdraw {state : BeaconState preset fork}
    -- From Electra, a validator, an amount and one withdrawal.
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    {withdrawal : PendingPartialWithdrawal}
    -- The pending balance of the validator is `amount`.
    (pending : getPendingBalanceToWithdraw state electra index = .ok amount)
    -- The withdrawal waits in the queue of pending partial withdrawals.
    (member : withdrawal ∈ (state.pendingPartialWithdrawals electra).data.toList)
    -- It belongs to the validator.
    (owned : withdrawal.validatorIndex = index) :
    -- The amount of the withdrawal is at most the pending balance.
    withdrawal.amount ≤ amount := by
  rw [UInt64.le_iff_toNat_le, (getPendingBalanceToWithdraw_ok_iff.mp pending).2]
  -- The withdrawal passes the filter on the validator.
  have kept : withdrawal ∈ (state.pendingPartialWithdrawals electra).data.toList.filter
      (·.validatorIndex = index) := List.mem_filter.mpr ⟨member, by simpa using owned⟩
  -- The amount is one term of the sum, and the other terms are natural numbers.
  obtain ⟨before, after, split⟩ := List.append_of_mem
    (List.mem_map_of_mem (f := fun entry : PendingPartialWithdrawal => entry.amount.toNat) kept)
  rw [split, List.sum_append, List.sum_cons]
  omega

/-- The validator churn limit succeeds exactly when the churn quotient is not 0.

It is then the larger of the least churn and the active validators over the quotient. -/
theorem getValidatorChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {limit : UInt64} :
    getValidatorChurnLimit config state = .ok limit ↔ config.CHURN_LIMIT_QUOTIENT ≠ 0 ∧
      limit = max config.MIN_PER_EPOCH_CHURN_LIMIT
        ((getActiveValidatorIndices state (getCurrentEpoch state)).length.toUInt64 /
          config.CHURN_LIMIT_QUOTIENT) := by
  unfold getValidatorChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
    simp [zero, bind, Except.bind, Except.mapError, pure, Except.pure, eq_comm]

/-- The validator churn limit fails with a division by zero exactly when its quotient is 0. -/
theorem getValidatorChurnLimit_eq_error_iff {config : Config} {state : BeaconState preset fork} :
    getValidatorChurnLimit config state = .error (.arith .divisionByZero) ↔
      config.CHURN_LIMIT_QUOTIENT = 0 := by
  unfold getValidatorChurnLimit liftArith divChecked
  by_cases zero : config.CHURN_LIMIT_QUOTIENT = 0 <;>
    simp [zero, bind, Except.bind, Except.mapError, pure, Except.pure]


/--
The previous epoch on natural numbers is the current epoch less one, and zero in the genesis epoch.
-/
theorem getPreviousEpoch_toNat (state : BeaconState preset fork) :
    (getPreviousEpoch state).toNat = (getCurrentEpoch state).toNat - 1 := by
  unfold getPreviousEpoch saturatingSub
  split
  · rename_i lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
    rfl
  · rename_i notLt
    rw [UInt64.lt_iff_toNat_lt] at notLt
    simp only [UInt64.toNat_one] at notLt
    simp only [UInt64.toNat_zero]
    omega

/-- In the genesis epoch, the previous epoch is the current one. -/
theorem getPreviousEpoch_eq_of_genesis {state : BeaconState preset fork}
    (first : (getCurrentEpoch state).toNat = 0) : getPreviousEpoch state = getCurrentEpoch state :=
  UInt64.toNat_inj.mp (by have := getPreviousEpoch_toNat state; omega)

/-- The current epoch on natural numbers is the slot divided by the length of an epoch. -/
theorem getCurrentEpoch_toNat (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat = state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
  simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]

/-- Every epoch is at most the far future one. -/
theorem le_farFuture (epoch : Epoch) : epoch ≤ FAR_FUTURE_EPOCH := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have small := epoch.toNat_lt
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- With at least two slots in an epoch, the current epoch is never the far future one. -/
theorem getCurrentEpoch_ne_farFuture (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset fork) : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH := by
  intro far
  have epoch := congrArg UInt64.toNat far
  rw [getCurrentEpoch_toNat] at epoch
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have half := Nat.div_le_div_left (a := state.slot.toNat) twoSlots (by decide)
  have := state.slot.toNat_lt_size
  simp only [UInt64.size] at this
  omega

/-- With at least two slots in an epoch, the epoch after the current one is before the far future.

It is the far future epoch less one at most, since the slot is below `2^64`. -/
theorem getCurrentEpoch_succ_lt_farFuture (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat + 1 < FAR_FUTURE_EPOCH.toNat := by
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have slotBound := state.slot.toNat_lt
  have quotient : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ state.slot.toNat / 2 :=
    Nat.div_le_div_left twoSlots (by omega)
  change state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 < 2 ^ 64 - 1
  omega

/-- With at least two slots in an epoch, the next epoch is before the far future.

The checked addition alone allows the far future, from the epoch just before it. -/
theorem nextEpoch_lt_farFuture {state : BeaconState preset fork} {next : Epoch}
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (nextOk : Uint64.addChecked (getCurrentEpoch state) 1 = .ok next) :
    next < FAR_FUTURE_EPOCH := by
  have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots state
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.lt_iff_toNat_lt]
  omega

/-- A validator active at the previous epoch is active at the current one or the one before it.

At epoch zero the previous epoch is the current one. -/
theorem active_current_or_before_of_active_previous (state : BeaconState preset fork)
    (v : Validator) (active : isActiveValidator v (getPreviousEpoch state) = true) :
    isActiveValidator v (getCurrentEpoch state) = true ∨
      isActiveValidator v (getCurrentEpoch state - 1) = true := by
  have previous := getPreviousEpoch_toNat state
  by_cases zero : (getCurrentEpoch state).toNat = 0
  · exact Or.inl (getPreviousEpoch_eq_of_genesis zero ▸ active)
  · have one : (1 : UInt64) ≤ getCurrentEpoch state :=
      UInt64.le_iff_toNat_le.mpr (by simp; omega)
    have same : getPreviousEpoch state = getCurrentEpoch state - 1 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ one, previous]
      rfl)
    exact Or.inr (same ▸ active)

/-- The current epoch is at most the slot, at every length of an epoch. -/
theorem getCurrentEpoch_toNat_le_slot (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat ≤ state.slot.toNat := by
  rw [getCurrentEpoch_toNat]
  exact Nat.div_le_self _ _

/-- The epoch after the current one exists when a next slot exists.

A next epoch alone would be enough for a caller that needs only that epoch. -/
theorem addChecked_getCurrentEpoch_one_total (state : BeaconState preset fork)
    (fits : state.slot.toNat + 1 < 2 ^ 64) :
    ∃ next, addChecked (getCurrentEpoch state) 1 = .ok next := by
  have le := getCurrentEpoch_toNat_le_slot state
  exact ⟨_, addChecked_of_lt (by simp; omega)⟩

/-- The previous epoch is at most the current epoch. -/
theorem getPreviousEpoch_le (state : BeaconState preset fork) :
    getPreviousEpoch state ≤ getCurrentEpoch state := by
  unfold getPreviousEpoch saturatingSub
  split
  · rename_i lt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
    omega
  · exact UInt64.zero_le

/-- The current or the previous epoch is at most the current one, and at most one before it. -/
theorem recentEpoch_bounds (state : BeaconState preset fork) (current : Bool) :
    (if current then getCurrentEpoch state else getPreviousEpoch state) ≤
        getCurrentEpoch state ∧
      (getCurrentEpoch state).toNat ≤
        (if current then getCurrentEpoch state else getPreviousEpoch state).toNat + 1 := by
  have previous := getPreviousEpoch_toNat state
  cases current
  · exact ⟨getPreviousEpoch_le state, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  · exact ⟨UInt64.le_refl _, by simp⟩

/-- After genesis, the previous epoch is the epoch just before the current one. -/
theorem getPreviousEpoch_add_one {state : BeaconState preset fork}
    (positive : getCurrentEpoch state ≠ 0) :
    getPreviousEpoch state + 1 = getCurrentEpoch state := by
  unfold getPreviousEpoch saturatingSub
  have nonzero : (getCurrentEpoch state).toNat ≠ 0 :=
    fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  split
  · rename_i lt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)]
    have := (getCurrentEpoch state).toNat_lt
    simp
    omega
  · rename_i notLt
    rw [UInt64.lt_iff_toNat_lt] at notLt
    have one : (getCurrentEpoch state).toNat = 1 := by simp at notLt; omega
    apply UInt64.toNat_inj.mp
    simp [one]

/-- No more validators are active in an epoch than the registry holds. -/
theorem length_getActiveValidatorIndices_le (state : BeaconState preset fork)
    (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).length ≤ state.validators.data.size := by
  unfold getActiveValidatorIndices
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  simp only [List.length_zipIdx, Array.length_toList, Nat.le_refl]

/-- The number of active validators fits in 64 bits, when the registry stays within its limit. -/
theorem length_getActiveValidatorIndices_lt {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).length < 2 ^ 64 := by
  unfold getActiveValidatorIndices
  refine Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) ?_
  have bound : state.validators.data.size ≤ _ := within
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  simp only [List.length_zipIdx, Array.length_toList]
  omega

/-- The number of active validators, as a 64-bit integer, keeps its value. -/
theorem toNat_length_getActiveValidatorIndices {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).length.toUInt64.toNat =
      (getActiveValidatorIndices state epoch).length := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (length_getActiveValidatorIndices_lt within epoch)]

/-- Checked division gives the committee count for every preset and active count. -/
theorem divChecked_committeeCount_eq_ok (preset : Preset) (active : UInt64) :
    (do
      let perSlot ← divChecked active preset.SLOTS_PER_EPOCH
      let count ← divChecked perSlot preset.TARGET_COMMITTEE_SIZE
      return max 1 (min preset.MAX_COMMITTEES_PER_SLOT count)) =
      (Except.ok (committeeCountOf preset active) : Except ArithError UInt64) := by
  simp only [committeeCountOf, divChecked, preset.SLOTS_PER_EPOCH_ne_zero,
    preset.TARGET_COMMITTEE_SIZE_ne_zero, ↓reduceIte]
  rfl

/-- Each slot has at least one committee. -/
theorem one_le_getCommitteeCountPerSlot (state : BeaconState preset fork) (epoch : Epoch) :
    1 ≤ getCommitteeCountPerSlot state epoch := by
  simp only [getCommitteeCountPerSlot, committeeCountOf, max, min]
  repeat' split
  all_goals simp_all [UInt64.le_iff_toNat_le]

/-- A slot has at most the most committees of the preset, or one if that is zero. -/
theorem getCommitteeCountPerSlot_le (state : BeaconState preset fork) (epoch : Epoch) :
    getCommitteeCountPerSlot state epoch ≤ max 1 preset.MAX_COMMITTEES_PER_SLOT := by
  simp only [getCommitteeCountPerSlot, committeeCountOf, max, min]
  repeat' split
  all_goals simp_all [UInt64.le_iff_toNat_le]
  all_goals omega

/-- The committee count of a slot, as a natural number, for fewer than `2^64` active validators.

It divides the active count by the slots of an epoch, then by the target size.

It caps that at the most committees of a slot, then raises it to at least one. -/
theorem toNat_getCommitteeCountPerSlot {state : BeaconState preset fork} {epoch : Epoch}
    (small : (getActiveValidatorIndices state epoch).length < 2 ^ 64) :
    (getCommitteeCountPerSlot state epoch).toNat =
      max 1 (min preset.MAX_COMMITTEES_PER_SLOT.toNat
        ((getActiveValidatorIndices state epoch).length / preset.SLOTS_PER_EPOCH.toNat /
          preset.TARGET_COMMITTEE_SIZE.toNat)) := by
  simp only [getCommitteeCountPerSlot, committeeCountOf, UInt64.toNat_max, UInt64.toNat_min,
    UInt64.toNat_div, toNat_toUInt64 small]
  rfl

/-- The committees of an epoch fit in 64 bits, and so do the active validators times them.

It needs the number of validators times a bound on the committees of an epoch to be below `2^64`.

The bound is one more than the most committees of a slot, times the slots of an epoch. -/
theorem committeeCount_fits {state : BeaconState preset fork} (epoch : Epoch)
    (committeeRoom : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      (getActiveValidatorIndices state epoch).length *
        ((getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
  have perSlotMax := UInt64.le_iff_toNat_le.mp (getCommitteeCountPerSlot_le state epoch)
  have lengthLe := length_getActiveValidatorIndices_le state epoch
  simp only [UInt64.toNat_max] at perSlotMax
  have one : (1 : UInt64).toNat = 1 := rfl
  -- With no validator, a slot has one committee.
  have empty : state.validators.data.size = 0 → getCommitteeCountPerSlot state epoch = 1 := by
    intro zero
    have hlen : (getActiveValidatorIndices state epoch).length = 0 := by omega
    simp [getCommitteeCountPerSlot, committeeCountOf, hlen]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_max, UInt64.toNat_min]
  have perSlotLe : (getCommitteeCountPerSlot state epoch).toNat ≤
      preset.MAX_COMMITTEES_PER_SLOT.toNat + 1 := by omega
  have slotsSmall := preset.SLOTS_PER_EPOCH.toNat_lt
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos state.validators.data.size with zero | pos
    · rw [empty zero, one]
      omega
    · calc _ ≤ (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ perSlotLe
        _ ≤ state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
            preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)
        _ < 2 ^ 64 := committeeRoom
  · calc _ ≤ state.validators.data.size * ((preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat) :=
        Nat.mul_le_mul lengthLe (Nat.mul_le_mul_right _ perSlotLe)
      _ = state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat := (Nat.mul_assoc _ _ _).symm
      _ < 2 ^ 64 := committeeRoom

/-- A committee that has a value comes from a positive count. -/
theorem count_ne_zero_of_computeCommittee {indices : Array ValidatorIndex} {seed : Bytes32}
    {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee) : count ≠ 0 :=
  (exists_computeCommittee_eq_ok_iff.mp ⟨_, computed⟩).1

/-- The seed of an epoch exists when the epoch plus the length of the history of mixes fits.

The seed lookahead must also be shorter than that history. -/
theorem getSeed_ok {state : BeaconState preset fork} {epoch : Epoch}
    (domain : DomainType)
    (epochRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    ∃ seed, getSeed state epoch domain = .ok seed := by
  have subOk : ∀ a b : UInt64, b.toNat ≤ a.toNat → Uint64.subChecked a b = .ok (a - b) :=
    fun a b le => by simp [Uint64.subChecked, UInt64.le_iff_toNat_le, le]
  have sum := Uint64.toNat_add_of_lt epochRoom
  have first := subOk (epoch + preset.EPOCHS_PER_HISTORICAL_VECTOR) preset.MIN_SEED_LOOKAHEAD
    (by omega)
  have second := subOk (epoch + preset.EPOCHS_PER_HISTORICAL_VECTOR - preset.MIN_SEED_LOOKAHEAD) 1
    (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; simp; omega)
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at lookahead
    simp at lookahead
  simp only [getSeed, getRandaoMix, readCircular, liftArith, Uint64.addChecked_of_lt epochRoom,
    first, second, nonzero, bind, Except.bind, Except.mapError, pure, Except.pure, dite_false]
  exact ⟨_, rfl⟩

/-- A successful shuffle uses the checked active indices, and then shuffles their positions. -/
theorem attesterShuffle_ok {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    ∃ seed, getSeed state epoch DOMAIN_BEACON_ATTESTER = .ok seed ∧
      computeShuffledPermutation preset
        (UInt64.ofNat (getActiveValidatorIndices state epoch).toArray.size) seed = .ok shuffled ∧
      active = (getActiveValidatorIndices state epoch).toArray := by
  simp only [attesterShuffle, bind_ok_iff] at computed
  obtain ⟨seed, seedOk, indices, indicesOk, rest⟩ := computed
  have same := getActiveValidatorIndicesChecked_ok indicesOk
  subst indices
  simp only [liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at rest
  obtain ⟨count, countOk, _, shuffleOk, activeEq, rfl⟩ := rest
  obtain ⟨-, value⟩ := ofNatChecked_ok_iff.mp countOk
  have same : count = UInt64.ofNat (getActiveValidatorIndices state epoch).toArray.size := by
    rw [← value, UInt64.ofNat_toNat]
  subst same
  exact ⟨seed, seedOk, shuffleOk, activeEq.symm⟩

/-- A successful shuffle has checked every active registry position. -/
theorem getActiveValidatorIndicesChecked_of_attesterShuffle
    {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) := by
  simp only [attesterShuffle, bind_ok_iff] at computed
  obtain ⟨_, _, indices, checked, _⟩ := computed
  rw [getActiveValidatorIndicesChecked_ok checked] at checked
  exact checked

/-- The shuffle of an epoch succeeds when the registry holds at most `2^40` validators.

It needs the epoch plus the length of the history of mixes to fit in 64 bits.

It needs a seed lookahead shorter than that history, and at most 256 rounds of the shuffle.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem attesterShuffle_ok_of_le {state : BeaconState preset fork} {epoch : Epoch}
    (seedRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (few : state.validators.data.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    ∃ shuffled, attesterShuffle state epoch =
      .ok ((getActiveValidatorIndices state epoch).toArray, shuffled) := by
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) (epoch := epoch) DOMAIN_BEACON_ATTESTER
    seedRoom lookahead
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega) epoch
  have lengthLe := length_getActiveValidatorIndices_le state epoch
  have lt : (getActiveValidatorIndices state epoch).toArray.size < 2 ^ 64 := by
    simp only [List.size_toArray]
    omega
  have countNat := UInt64.toNat_ofNat_of_lt' lt
  have permuted := computeShuffledPermutation_eq (preset := preset) (seed := seed)
    (count := UInt64.ofNat (getActiveValidatorIndices state epoch).toArray.size)
    (by rw [countNat]; simp only [List.size_toArray]; omega) rounds
  refine ⟨Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed
    (UInt64.ofNat (getActiveValidatorIndices state epoch).toArray.size).toNat, ?_⟩
  simp only [attesterShuffle, seedOk, checked, liftArith, bind, Except.bind, Except.mapError,
    Base.Uint64.ofNatChecked_of_lt lt, Nat.toUInt64_eq, permuted, pure, Except.pure]

/-- A registry within its preset limit has the same checked and pure committee count. -/
theorem getCommitteeCountPerSlotChecked_of_within {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) :
    getCommitteeCountPerSlotChecked state epoch = .ok (getCommitteeCountPerSlot state epoch) := by
  simp [getCommitteeCountPerSlotChecked, getCommitteeCountPerSlot,
    getActiveValidatorIndicesChecked_of_within within, liftArith,
    ofNatChecked_of_lt (length_getActiveValidatorIndices_lt within epoch), Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- A successful checked count agrees with the pure committee count. -/
theorem getCommitteeCountPerSlotChecked_ok {state : BeaconState preset fork} {epoch : Epoch}
    {count : UInt64} (computed : getCommitteeCountPerSlotChecked state epoch = .ok count) :
    count = getCommitteeCountPerSlot state epoch := by
  simp only [getCommitteeCountPerSlotChecked, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨active, checked, converted, convertedOk, rfl⟩ := computed
  obtain rfl := getActiveValidatorIndicesChecked_ok checked
  obtain ⟨-, value⟩ := ofNatChecked_ok_iff.mp convertedOk
  rw [getCommitteeCountPerSlot, ← value, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A successful shuffle of an epoch has checked its committee count too.

The shuffle has checked every active position, and the active count fits 64 bits. -/
theorem getCommitteeCountPerSlotChecked_of_attesterShuffle {state : BeaconState preset fork}
    {epoch : Epoch} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    getCommitteeCountPerSlotChecked state epoch = .ok (getCommitteeCountPerSlot state epoch) := by
  have checked := getActiveValidatorIndicesChecked_of_attesterShuffle computed
  simp only [attesterShuffle, bind_ok_iff] at computed
  obtain ⟨_, _, indices, indicesOk, count, countOk, -⟩ := computed
  rw [checked, Except.ok.injEq] at indicesOk
  subst indicesOk
  simp only [List.size_toArray] at countOk
  simp only [getCommitteeCountPerSlotChecked, getCommitteeCountPerSlot, checked, countOk, bind,
    Except.bind, pure, Except.pure, Except.ok.injEq]
  -- The checked conversion keeps the count of the active validators.
  obtain ⟨-, value⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)
  rw [← value, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A successful shuffle of an epoch has fewer than `2^64` active validators. -/
theorem length_getActiveValidatorIndices_lt_of_attesterShuffle
    {state : BeaconState preset fork} {epoch : Epoch} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    (getActiveValidatorIndices state epoch).length < 2 ^ 64 := by
  have checked := getActiveValidatorIndicesChecked_of_attesterShuffle computed
  simp only [attesterShuffle, bind_ok_iff] at computed
  obtain ⟨_, _, indices, indicesOk, count, countOk, -⟩ := computed
  rw [checked, Except.ok.injEq] at indicesOk
  subst indicesOk
  obtain ⟨fits, -⟩ := ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)
  simpa using fits

/-- A successful shuffle of an epoch has at most `2^40` active validators, or no round. -/
theorem length_getActiveValidatorIndices_le_of_attesterShuffle
    {state : BeaconState preset fork} {epoch : Epoch} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    preset.SHUFFLE_ROUND_COUNT = 0 ∨ (getActiveValidatorIndices state epoch).length ≤ 2 ^ 40 := by
  have fits := length_getActiveValidatorIndices_lt_of_attesterShuffle computed
  obtain ⟨_, -, permuted, -⟩ := attesterShuffle_ok computed
  -- The count fits 64 bits, so the shuffle bounds the count itself.
  have bounded := (computeShuffledPermutation_ok permuted).1
  rwa [List.size_toArray, UInt64.toNat_ofNat_of_lt' fits] at bounded

/-- An attester shuffle has an in-range position at each place below the active count. -/
theorem inBounds_of_attesterShuffle {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    Shuffle.InBounds active.size shuffled := by
  have fits := length_getActiveValidatorIndices_lt_of_attesterShuffle computed
  obtain ⟨seed, _, permuted, rfl⟩ := attesterShuffle_ok computed
  rw [(computeShuffledPermutation_ok permuted).2.2, List.size_toArray,
    UInt64.toNat_ofNat_of_lt' fits]
  exact Shuffle.shuffledPositions_inBounds _ _ _

/-- A successful shuffle of an epoch has at most 256 rounds.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
theorem shuffleRoundCount_le_of_attesterShuffle {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (computed : attesterShuffle state epoch = .ok (active, shuffled)) :
    preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
  obtain ⟨_, -, permuted, -⟩ := attesterShuffle_ok computed
  exact (computeShuffledPermutation_ok permuted).2.1

/-- The checked position of a committee: a product, then a sum, each below `2^64`. -/
private theorem committeePosition_eq (a c i : UInt64) :
    (do addChecked (← mulChecked a c) i : Except ArithError UInt64) =
      if a.toNat * c.toNat + i.toNat < 2 ^ 64 then .ok (a * c + i) else .error .overflow := by
  by_cases product : a.toNat * c.toNat < 2 ^ 64
  · have productNat : (a * c).toNat = a.toNat * c.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt product]
    simp only [mulChecked_of_lt product, bind, Except.bind, addChecked, productNat]
  · have sum : ¬ a.toNat * c.toNat + i.toNat < 2 ^ 64 := by omega
    simp [mulChecked, product, sum, bind, Except.bind]

/-- With the active indices read and counted, a beacon committee is the rule after those steps. -/
private theorem getBeaconCommittee_of_checked {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex}
    -- The checked read of the active validators of the epoch of the slot gives the plain list.
    (checked : getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
      .ok (getActiveValidatorIndices state (computeEpochAtSlot preset slot)))
    -- Their count is below `2 ^ 64`.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length < 2 ^ 64) :
    -- The committee is then the rest of the rule, with the plain count of committees per slot.
    getBeaconCommittee state slot index = (do
      -- The seed of the epoch for attesters.
      let seed ← getSeed state (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER
      -- The position of the committee in the epoch, or an overflow at `2 ^ 64` or more.
      let position ← liftArith (if (slot % preset.SLOTS_PER_EPOCH).toNat *
          (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
            index.toNat < 2 ^ 64 then
        .ok (slot % preset.SLOTS_PER_EPOCH *
          getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) + index)
        else .error .overflow)
      -- The count of committees in the epoch, or an overflow at `2 ^ 64` or more.
      let count ← liftArith (mulChecked
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) preset.SLOTS_PER_EPOCH)
      -- The committee cut from the active validators with the seed, at that position and count.
      (computeCommittee preset
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray
        seed position count).mapError .shuffle) := by
  rw [← committeePosition_eq]
  simp only [getBeaconCommittee, checked, liftArith, ofNatChecked_of_lt fits, Except.mapError,
    bind, Except.bind, getCommitteeCountPerSlot]

/-- A beacon committee has a value exactly when each step of the rule has one, in its order. -/
theorem getBeaconCommittee_eq_ok_iff {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex} :
    -- The committee is `committee` exactly when the steps below succeed.
    getBeaconCommittee state slot index = .ok committee ↔
      -- The checked read of the active validators of the epoch of the slot gives the plain list.
      getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
          .ok (getActiveValidatorIndices state (computeEpochAtSlot preset slot)) ∧
        -- Their count is below `2 ^ 64`.
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length < 2 ^ 64 ∧
        -- The seed of the epoch for attesters has a value `seed`.
        ∃ seed, getSeed state (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER = .ok seed ∧
          -- The position of the committee in the epoch is below `2 ^ 64`.
          (slot % preset.SLOTS_PER_EPOCH).toNat *
              (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
            index.toNat < 2 ^ 64 ∧
          -- The count of committees in the epoch is below `2 ^ 64`.
          (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
            preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
          -- The cut gives `committee`, and it needs the shuffle only for a nonempty committee.
          computeCommittee preset
            (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray seed
            (slot % preset.SLOTS_PER_EPOCH *
              getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) + index)
            (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) *
              preset.SLOTS_PER_EPOCH) = .ok committee := by
  constructor
  · intro computed
    -- The read of the active validators and their count come first.
    have whole := computed
    simp only [getBeaconCommittee, bind_ok_iff, liftArith, mapError_ok_iff] at computed
    obtain ⟨active, checked, converted, convertedOk, -⟩ := computed
    obtain rfl := getActiveValidatorIndicesChecked_ok checked
    have fits := (ofNatChecked_ok_iff.mp convertedOk).1
    rw [getBeaconCommittee_of_checked checked fits] at whole
    obtain ⟨seed, seedOk, rest⟩ := bind_ok_iff.mp whole
    refine ⟨checked, fits, seed, seedOk, ?_⟩
    by_cases position : (slot % preset.SLOTS_PER_EPOCH).toNat *
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
          index.toNat < 2 ^ 64
    · by_cases count : (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
          preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
      · rw [ite_eq_left position, mulChecked_of_lt count] at rest
        simp only [liftArith, Except.mapError, bind, Except.bind] at rest
        exact ⟨position, count, mapError_ok_iff.mp rest⟩
      · rw [ite_eq_left position, mulChecked, ite_eq_right count] at rest
        simp only [liftArith, Except.mapError, bind, Except.bind] at rest
        cases rest
    · rw [ite_eq_right position] at rest
      simp only [liftArith, Except.mapError, bind, Except.bind] at rest
      cases rest
  · rintro ⟨checked, fits, seed, seedOk, position, count, cut⟩
    rw [getBeaconCommittee_of_checked checked fits, seedOk, ite_eq_left position,
      mulChecked_of_lt count]
    simp only [liftArith, Except.mapError, bind, Except.bind, cut]

/-- A committee whose position or count in the epoch reaches `2^64` fails with an overflow. -/
theorem getBeaconCommittee_eq_overflow {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {seed : Bytes32}
    -- The checked read of the active validators of the epoch of the slot gives the plain list.
    (checked : getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
      .ok (getActiveValidatorIndices state (computeEpochAtSlot preset slot)))
    -- Their count is below `2 ^ 64`.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length < 2 ^ 64)
    -- The seed of the epoch for attesters has a value.
    (seedOk : getSeed state (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER = .ok seed)
    -- The position of the committee in the epoch is `2 ^ 64` or more.
    (overflow : 2 ^ 64 ≤ (slot % preset.SLOTS_PER_EPOCH).toNat *
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat + index.toNat ∨
      -- Or the count of committees in the epoch is `2 ^ 64` or more.
      2 ^ 64 ≤ (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) :
    -- It fails with an overflow at any number of rounds, since the shuffle is never read.
    getBeaconCommittee state slot index = .error (.arith .overflow) := by
  rw [getBeaconCommittee_of_checked checked fits]
  by_cases position : (slot % preset.SLOTS_PER_EPOCH).toNat *
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
        index.toNat < 2 ^ 64
  · have count : ¬ (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
    rw [seedOk, ite_eq_left position, mulChecked, ite_eq_right count]
    simp only [liftArith, Except.mapError, bind, Except.bind]
  · rw [seedOk, ite_eq_right position]
    simp only [liftArith, Except.mapError, bind, Except.bind]

/-- A beacon committee that has a value is one committee cut from the active indices. -/
theorem getBeaconCommittee_ok {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The committee has the value `committee`.
    (computed : getBeaconCommittee state slot index = .ok committee) :
    -- Some seed, position and count make the four facts below hold.
    ∃ seed position count,
      -- The seed is that of the epoch of the slot for attesters.
      getSeed state (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER = .ok seed ∧
      -- The position counts the committees of the earlier slots of the epoch, then the index.
      position.toNat = (slot % preset.SLOTS_PER_EPOCH).toNat *
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat + index.toNat ∧
      -- The count is the number of committees in the whole epoch.
      count.toNat = (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat ∧
      -- The cut of the active validators with that seed, position and count gives `committee`.
      computeCommittee preset
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray seed position
        count = .ok committee := by
  obtain ⟨-, -, seed, seedOk, position, count, cut⟩ := getBeaconCommittee_eq_ok_iff.mp computed
  have product : (slot % preset.SLOTS_PER_EPOCH).toNat *
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat < 2 ^ 64 := by
    omega
  refine ⟨seed, _, _, seedOk, ?_, ?_, cut⟩
  · rw [Base.Uint64.toNat_add_of_lt (by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt product]; omega),
      UInt64.toNat_mul, Nat.mod_eq_of_lt product]
  · rw [UInt64.toNat_mul, Nat.mod_eq_of_lt count]

/-- The last committee of the last slot of an epoch with an active validator is nonempty.

It holds the last share of the active validators, which is never empty. -/
theorem size_pos_of_getBeaconCommittee_last {state : BeaconState preset fork} {slot : Slot}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) - 1) = .ok committee)
    (last : (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (active : 0 < (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length) :
    0 < committee.size := by
  -- With no slot in an epoch, the remainder is the next slot, which is positive.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · rw [zero, Nat.mod_zero] at last
      omega
    · exact pos
  obtain ⟨seed, position, count, -, positionEq, countEq, cut⟩ := getBeaconCommittee_ok computed
  have perPos : 1 ≤ (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot _ _)
  -- The slot is the last of its epoch, and the index the last of its slot.
  have place : (slot % preset.SLOTS_PER_EPOCH).toNat + 1 = preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    have lt := Nat.mod_lt slot.toNat positive
    have split := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [← split, Nat.add_assoc, Nat.mul_add_mod] at last
    rcases Nat.lt_or_ge (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1)
      preset.SLOTS_PER_EPOCH.toNat with small | large
    · rw [Nat.mod_eq_of_lt small] at last
      omega
    · omega
  have indexNat : (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) - 1).toNat =
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (one_le_getCommitteeCountPerSlot _ _)]
    rfl
  -- So it is committee `N - 1` of the `N` committees of the epoch.
  have lastPosition : position.toNat + 1 = count.toNat := by
    rw [positionEq, countEq, indexNat]
    generalize (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat = c at *
    generalize (slot % preset.SLOTS_PER_EPOCH).toNat = k at *
    rw [← place, Nat.mul_succ, Nat.mul_comm c k]
    omega
  rw [size_of_computeCommittee cut, Shuffle.committeeSize, List.size_toArray, ← lastPosition,
    Nat.mul_div_cancel _ (Nat.succ_pos _)]
  refine Nat.sub_pos_of_lt (Nat.div_lt_of_lt_mul ?_)
  rw [Nat.mul_comm (position.toNat + 1)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) active

/-- A committee that has a value comes from a checked read of the active indices. -/
theorem getActiveValidatorIndicesChecked_of_getBeaconCommittee
    {state : BeaconState preset fork} {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee) :
    getActiveValidatorIndicesChecked state (computeEpochAtSlot preset slot) =
      .ok (getActiveValidatorIndices state (computeEpochAtSlot preset slot)) :=
  (getBeaconCommittee_eq_ok_iff.mp computed).1

/-- A committee that has a value comes from a checked count of committees, the pure one. -/
theorem getCommitteeCountPerSlotChecked_of_getBeaconCommittee
    {state : BeaconState preset fork} {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee) :
    getCommitteeCountPerSlotChecked state (computeEpochAtSlot preset slot) =
      .ok (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) := by
  obtain ⟨checked, fits, -⟩ := getBeaconCommittee_eq_ok_iff.mp computed
  simp [getCommitteeCountPerSlotChecked, getCommitteeCountPerSlot, checked, liftArith,
    ofNatChecked_of_lt fits, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A committee that has a value comes from fewer than `2^64` active validators. -/
theorem length_getActiveValidatorIndices_lt_of_getBeaconCommittee
    {state : BeaconState preset fork} {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee) :
    (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length < 2 ^ 64 :=
  (getBeaconCommittee_eq_ok_iff.mp computed).2.1

/-- With a shuffle of the epoch of its slot, a beacon committee is cut from that shuffle.

The two sides fail with the same error too. -/
theorem getBeaconCommittee_eq_of_attesterShuffle {state : BeaconState preset fork} {slot : Slot}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    (index : CommitteeIndex) :
    getBeaconCommittee state slot index = beaconCommitteeOf preset slot index
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) active shuffled := by
  have checked := getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk
  have fits := length_getActiveValidatorIndices_lt_of_attesterShuffle shuffleOk
  obtain ⟨seed, seedOk, permuted, rfl⟩ := attesterShuffle_ok shuffleOk
  rw [getBeaconCommittee_of_checked checked fits, ← committeePosition_eq]
  simp only [seedOk, beaconCommitteeOf, computeCommittee_eq_shuffledCommittee permuted, bind,
    Except.bind]

/-- A beacon committee below the count of the epoch is cut from an in-range shuffle. -/
theorem beaconCommitteeOf_ok {slot : Slot} {index : CommitteeIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The count of committees in the epoch is below `2 ^ 64`.
    (count : perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The position of the committee in the epoch is below that count.
    (inside : (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat <
      perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of active validators times that count is below `2 ^ 64`.
    (fits : active.size * (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- Each place below the number of active validators has a shuffled position below it.
    (bounded : Shuffle.InBounds active.size shuffled) :
    -- The committee has a value.
    ∃ committee, beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee := by
  have productFits : (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat < 2 ^ 64 := by omega
  have sumFits : ((slot % preset.SLOTS_PER_EPOCH) * perSlot).toNat + index.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt productFits]
    omega
  have positionNat : ((slot % preset.SLOTS_PER_EPOCH) * perSlot + index).toNat =
      (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat := by
    rw [Base.Uint64.toNat_add_of_lt sumFits, UInt64.toNat_mul, Nat.mod_eq_of_lt productFits]
  have countFits : perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := count
  have countNat : (perSlot * preset.SLOTS_PER_EPOCH).toNat =
      perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt countFits]
  obtain ⟨committee, cut⟩ := shuffledCommittee_ok (indices := active) (shuffled := shuffled)
    (index := (slot % preset.SLOTS_PER_EPOCH) * perSlot + index)
    (count := perSlot * preset.SLOTS_PER_EPOCH) (by
      rw [UInt64.lt_iff_toNat_lt, positionNat, countNat]
      exact inside) (by
      rw [positionNat]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) fits) bounded
  refine ⟨committee, ?_⟩
  simp only [beaconCommitteeOf, liftArith, Base.Uint64.mulChecked_of_lt
    (by simpa only using productFits : (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat <
      2 ^ 64), Base.Uint64.addChecked_of_lt sumFits,
    Base.Uint64.mulChecked_of_lt countFits, bind, Except.bind, Except.mapError, cut]

/-- A committee below the count of its slot is cut from an in-range shuffle.

An epoch must have a slot.

The count of the epoch, and the active validators times it, must fit in 64 bits. -/
theorem beaconCommitteeOf_ok_of_lt {slot : Slot} {index : CommitteeIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (count : perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (fits : active.size * (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    (below : index < perSlot) (bounded : Shuffle.InBounds active.size shuffled) :
    ∃ committee, beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee := by
  refine beaconCommitteeOf_ok count ?_ fits bounded
  -- The committees of the earlier slots of the epoch come first, then this slot's.
  have indexLt := UInt64.lt_iff_toNat_lt.mp below
  have remainder := Nat.mod_lt slot.toNat positive
  rw [UInt64.toNat_mod]
  generalize perSlot.toNat = p at *
  generalize slot.toNat % preset.SLOTS_PER_EPOCH.toNat = k at *
  generalize preset.SLOTS_PER_EPOCH.toNat = e at *
  calc k * p + index.toNat < k * p + p := Nat.add_lt_add_left indexLt _
    _ = (k + 1) * p := (Nat.succ_mul k p).symm
    _ ≤ e * p := Nat.mul_le_mul_right _ remainder
    _ = p * e := Nat.mul_comm _ _

/-- A beacon committee whose index is below the count of its slot is cut, when its bounds fit. -/
theorem getBeaconCommittee_exists {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex}
    -- The epoch of the slot plus the length of the buffer of mixes is below `2 ^ 64`.
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is below that length, so no step of the seed goes below zero.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The registry holds at most `2 ^ 40` validators, the most that the shuffle takes.
    --
    -- Each bucket of 256 positions has a four-byte number, and each round a one-byte number.
    --
    -- The Phase 0 beacon chain specification encodes them so, §Helpers, Misc.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The registry size times `MAX_COMMITTEES_PER_SLOT + 1` times the epoch length fits.
    (committeeRoom : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The index is below the count of committees in each slot of the epoch.
    (below : index < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) :
    -- The committee has a value.
    ∃ committee, getBeaconCommittee state slot index = .ok committee := by
  obtain ⟨countFits, activeFits⟩ := committeeCount_fits (state := state)
    (computeEpochAtSlot preset slot) committeeRoom
  obtain ⟨shuffled, shuffleOk⟩ := attesterShuffle_ok_of_le (state := state)
    (epoch := computeEpochAtSlot preset slot) seedRoom lookahead few rounds
  rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
  exact beaconCommitteeOf_ok_of_lt positive countFits
    (by simpa only [List.size_toArray] using activeFits) below
    (inBounds_of_attesterShuffle shuffleOk)

/-- Every committee of a slot has a value, when the bounds of a single committee fit. -/
theorem getBeaconCommittees_exists {state : BeaconState preset fork} {slot : Slot}
    -- The epoch of the slot plus the length of the buffer of mixes is below `2 ^ 64`.
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is below that length, so no step of the seed goes below zero.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The registry holds at most `2 ^ 40` validators, the most that the shuffle takes.
    --
    -- Each bucket of 256 positions has a four-byte number, and each round a one-byte number.
    --
    -- The Phase 0 beacon chain specification encodes them so, §Helpers, Misc.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The registry size times `MAX_COMMITTEES_PER_SLOT + 1` times the epoch length fits.
    (committeeRoom : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    -- The committees of all the indices below the count of the slot have values, read in order.
    ∃ committees, (List.range
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee state slot position.toUInt64) = .ok committees :=
  mapM_exists_ok fun _ inside => getBeaconCommittee_exists seedRoom lookahead few rounds
    committeeRoom positive (toUInt64_lt_of_lt (List.mem_range.mp inside))

/-- Each member of a committee is active in the epoch of its slot. -/
theorem mem_getActiveValidatorIndices_of_getBeaconCommittee {state : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) :
    member ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot) := by
  obtain ⟨_, _, _, _, _, _, committeeOk⟩ := getBeaconCommittee_ok computed
  simpa using mem_of_computeCommittee committeeOk mem

/-- A committee with a value comes from the checked read, so no active index repeats. -/
private theorem nodup_getActiveValidatorIndices_of_getBeaconCommittee
    {state : BeaconState preset fork} {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee) :
    (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.toList.Nodup := by
  have checked := getActiveValidatorIndicesChecked_of_getBeaconCommittee computed
  have sorted := sorted_of_getActiveValidatorIndicesChecked_ok checked
  simpa [List.Nodup] using sorted.imp UInt64.ne_of_lt

/-- No validator is in two beacon committees of one epoch. -/
theorem eq_of_mem_beaconCommittees {state : BeaconState preset fork}
    {firstSlot secondSlot : Slot} {firstIndex secondIndex : CommitteeIndex}
    -- The two slots are in one epoch.
    (sameEpoch : computeEpochAtSlot preset firstSlot = computeEpochAtSlot preset secondSlot)
    -- The first index is below the count of committees per slot of the epoch of its slot.
    (firstLt : firstIndex < getCommitteeCountPerSlot state (computeEpochAtSlot preset firstSlot))
    -- The second index is below the count of committees per slot of the epoch of its slot.
    (secondLt :
      secondIndex < getCommitteeCountPerSlot state (computeEpochAtSlot preset secondSlot))
    -- The active count times the committee count of the epoch fits in 64 bits.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset firstSlot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset firstSlot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {firstCommittee secondCommittee : Array ValidatorIndex}
    -- The committee at the first slot and index is `firstCommittee`.
    (first : getBeaconCommittee state firstSlot firstIndex = .ok firstCommittee)
    -- The committee at the second slot and index is `secondCommittee`.
    (second : getBeaconCommittee state secondSlot secondIndex = .ok secondCommittee)
    -- The validator `member` is in the first committee.
    {member : ValidatorIndex} (firstMem : member ∈ firstCommittee)
    -- The validator `member` is in the second committee.
    (secondMem : member ∈ secondCommittee) :
    -- The slots are equal.
    firstSlot = secondSlot ∧
      -- The indices are equal.
      firstIndex = secondIndex := by
  have nodup := nodup_getActiveValidatorIndices_of_getBeaconCommittee first
  obtain ⟨firstSeed, firstPosition, firstCount, firstSeedOk, firstPositionEq, firstCountEq,
    firstOk⟩ := getBeaconCommittee_ok first
  obtain ⟨secondSeed, secondPosition, secondCount, secondSeedOk, secondPositionEq,
    secondCountEq, secondOk⟩ := getBeaconCommittee_ok second
  rw [← sameEpoch] at secondSeedOk secondPositionEq secondCountEq secondOk secondLt
  rw [firstSeedOk, Except.ok.injEq] at secondSeedOk
  subst secondSeedOk
  have sameCount : firstCount = secondCount :=
    UInt64.toNat_inj.mp (firstCountEq.trans secondCountEq.symm)
  subst sameCount
  -- The names of the epoch's numbers, on natural numbers.
  generalize perSlotEq : (getCommitteeCountPerSlot state
    (computeEpochAtSlot preset firstSlot)).toNat = perSlot at *
  generalize epochLength : preset.SLOTS_PER_EPOCH.toNat = length at *
  have firstIndexLt : firstIndex.toNat < perSlot := perSlotEq ▸ UInt64.lt_iff_toNat_lt.mp firstLt
  have secondIndexLt : secondIndex.toNat < perSlot :=
    perSlotEq ▸ UInt64.lt_iff_toNat_lt.mp secondLt
  have lengthPos : 0 < length := by
    have nonzero := count_ne_zero_of_computeCommittee firstOk
    refine Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp ?_)
    rw [firstCountEq, zero, Nat.mul_zero]
    rfl
  have firstModLt : (firstSlot % preset.SLOTS_PER_EPOCH).toNat < length := by
    rw [UInt64.toNat_mod, epochLength]
    exact Nat.mod_lt _ lengthPos
  have secondModLt : (secondSlot % preset.SLOTS_PER_EPOCH).toNat < length := by
    rw [UInt64.toNat_mod, epochLength]
    exact Nat.mod_lt _ lengthPos
  -- A position below the count: the earlier slots, then the index, stay below the epoch.
  have positionLt : ∀ slotPart indexPart, slotPart < length → indexPart < perSlot →
      slotPart * perSlot + indexPart < perSlot * length := by
    intro slotPart indexPart slotLt indexLt
    calc slotPart * perSlot + indexPart < slotPart * perSlot + perSlot := by omega
      _ = (slotPart + 1) * perSlot := (Nat.succ_mul _ _).symm
      _ ≤ length * perSlot := Nat.mul_le_mul_right _ slotLt
      _ = perSlot * length := Nat.mul_comm _ _
  have samePosition := eq_of_mem_computeCommittee (count := firstCount) nodup
    (by simpa [firstCountEq] using fits)
    (first := firstPosition.toNat) (second := secondPosition.toNat)
    (by rw [firstPositionEq, firstCountEq]; exact positionLt _ _ firstModLt firstIndexLt)
    (by rw [secondPositionEq, firstCountEq]; exact positionLt _ _ secondModLt secondIndexLt)
    (by simpa using firstOk) (by simpa using secondOk) firstMem secondMem
  rw [firstPositionEq, secondPositionEq] at samePosition
  -- The slot part and the index part of one position are equal.
  have perSlotPos : 0 < perSlot := Nat.zero_lt_of_lt firstIndexLt
  have split : ∀ a b c d, b < perSlot → d < perSlot → a * perSlot + b = c * perSlot + d →
      a = c ∧ b = d := by
    intro a b c d bLt dLt equal
    have divided := congrArg (· / perSlot) equal
    have reduced := congrArg (· % perSlot) equal
    simp only [Nat.mul_comm _ perSlot, Nat.mul_add_div perSlotPos, Nat.div_eq_of_lt bLt,
      Nat.div_eq_of_lt dLt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt bLt,
      Nat.mod_eq_of_lt dLt] at divided reduced
    exact ⟨divided, reduced⟩
  obtain ⟨sameMod, sameIndex⟩ := split _ _ _ _ firstIndexLt secondIndexLt samePosition
  refine ⟨?_, UInt64.toNat_inj.mp sameIndex⟩
  -- A slot is its epoch times the length of an epoch, plus its place in the epoch.
  have epochNat := congrArg UInt64.toNat sameEpoch
  simp only [computeEpochAtSlot, UInt64.toNat_div, epochLength] at epochNat
  rw [UInt64.toNat_mod, UInt64.toNat_mod, epochLength] at sameMod
  apply UInt64.toNat_inj.mp
  rw [← Nat.div_add_mod firstSlot.toNat length, ← Nat.div_add_mod secondSlot.toNat length,
    epochNat, sameMod]

/-- A beacon committee has no repeated member. -/
private theorem getBeaconCommittee_nodup {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex}
    -- The index is below the count of committees in each slot of the epoch.
    (below : index < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
    -- The active count times the count of committees in the epoch is below `2 ^ 64`.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {committee : Array ValidatorIndex}
    -- The committee has the value `committee`.
    (computed : getBeaconCommittee state slot index = .ok committee) :
    -- No member appears twice.
    committee.toList.Nodup := by
  obtain ⟨seed, position, count, -, positionEq, countEq, committeeOk⟩ :=
    getBeaconCommittee_ok computed
  have nodup := nodup_getActiveValidatorIndices_of_getBeaconCommittee computed
  have countFits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size *
      count.toNat < 2 ^ 64 := by
    rw [countEq]
    simpa using fits
  generalize perSlotEq : (getCommitteeCountPerSlot state
    (computeEpochAtSlot preset slot)).toNat = perSlot at *
  generalize epochLength : preset.SLOTS_PER_EPOCH.toNat = length at *
  have indexLt : index.toNat < perSlot := perSlotEq ▸ UInt64.lt_iff_toNat_lt.mp below
  have lengthPos : 0 < length := by
    have nonzero := count_ne_zero_of_computeCommittee committeeOk
    refine Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp ?_)
    rw [countEq, zero, Nat.mul_zero]
    rfl
  have modLt : (slot % preset.SLOTS_PER_EPOCH).toNat < length := by
    rw [UInt64.toNat_mod, epochLength]
    exact Nat.mod_lt _ lengthPos
  -- The earlier slots of the epoch, then the index, stay below the count of the epoch.
  have positionLt : position < count := by
    rw [UInt64.lt_iff_toNat_lt, positionEq, countEq]
    calc (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + index.toNat
        < (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + perSlot := by omega
      _ = ((slot % preset.SLOTS_PER_EPOCH).toNat + 1) * perSlot := (Nat.succ_mul _ _).symm
      _ ≤ length * perSlot := Nat.mul_le_mul_right _ modLt
      _ = perSlot * length := Nat.mul_comm _ _
  have sizeFits : (getActiveValidatorIndices state
      (computeEpochAtSlot preset slot)).toArray.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
      (Nat.zero_lt_of_lt (UInt64.lt_iff_toNat_lt.mp positionLt))) countFits
  -- An empty committee has no repeat, and a nonempty one read the shuffle.
  rcases Nat.eq_zero_or_pos committee.size with empty | nonempty
  · simp [Array.size_eq_zero_iff.mp empty]
  have small := le_of_computeCommittee committeeOk nonempty
  have rounds := shuffleRoundCount_le_of_computeCommittee committeeOk nonempty
  rw [computeCommittee_eq positionLt small rounds countFits, Except.ok.injEq] at committeeOk
  subst committeeOk
  -- The committee is a slice of a permutation of the active indices.
  rw [List.toList_toArray]
  exact ((Shuffle.shuffledIndices_perm preset seed sizeFits).nodup_iff.mpr nodup).sublist
    ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- The committees of one slot together have no repeated member. -/
theorem getBeaconCommittees_nodup {state : BeaconState preset fork} {slot : Slot}
    -- The active count times the count of committees in the epoch is below `2 ^ 64`.
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {committees : List (Array ValidatorIndex)}
    -- The committees of the indices below the count of the slot, read in order, are `committees`.
    (mapped : (List.range
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun index => getBeaconCommittee state slot index.toUInt64) = .ok committees) :
    -- No member appears twice across all of them.
    (committees.flatMap Array.toList).Nodup := by
  obtain ⟨length, each⟩ := mapM_eq_ok_iff.mp mapped
  have below : ∀ i, i < (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat →
      i.toUInt64 < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) :=
    fun _ lt => Base.Uint64.toUInt64_lt_of_lt lt
  have read : ∀ i (lt : i < committees.length),
      getBeaconCommittee state slot i.toUInt64 = .ok committees[i] ∧
        i < (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat := by
    intro i lt
    have inRange : i < (List.range
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).length := by
      rw [← length]
      exact lt
    have := each i inRange
    simp only [List.getElem_range] at this
    exact ⟨this, by simpa using inRange⟩
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun c mem => ?_, ?_⟩
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ok, iLt⟩ := read i lt
    exact getBeaconCommittee_nodup (below i iLt) fits ok
  · -- Two committees of one slot that share a member have the same index.
    rw [List.pairwise_iff_getElem]
    intro i j iLt jLt lt v vIn v' vIn' equal
    subst equal
    obtain ⟨iOk, iBelow⟩ := read i iLt
    obtain ⟨jOk, jBelow⟩ := read j jLt
    have same := (eq_of_mem_beaconCommittees rfl (below i iBelow) (below j jBelow) fits
      iOk jOk (Array.mem_toList_iff.mp vIn) (Array.mem_toList_iff.mp vIn')).2
    have := congrArg UInt64.toNat same
    rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans iBelow (UInt64.toNat_lt _)), UInt64.toNat_ofNat_of_lt'
      (Nat.lt_trans jBelow (UInt64.toNat_lt _))] at this
    omega

/-- Each committee of an epoch, numbered across its slots, is a beacon committee of a slot in it. -/
theorem exists_getBeaconCommittee_eq {state : BeaconState preset fork} {epoch : Epoch}
    -- The checked read of the active validators of the epoch gives the plain list.
    (indicesFit : getActiveValidatorIndicesChecked state epoch =
      .ok (getActiveValidatorIndices state epoch))
    -- The seed of the epoch for attesters is `seed`.
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_BEACON_ATTESTER = .ok seed)
    -- The last slot of the epoch is below `2 ^ 64`.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The count of active validators is below `2 ^ 64`.
    (sizeLt : (getActiveValidatorIndices state epoch).length < 2 ^ 64)
    -- The count of committees in the epoch is below `2 ^ 64`.
    (countFits : (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64)
    {position : Nat}
    -- The position, numbering the committees across the slots of the epoch, is below that count.
    (positionLt : position <
      (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- Some slot and some index give that committee.
    ∃ slot index,
      -- The slot lies in the epoch.
      computeEpochAtSlot preset slot = epoch ∧
      -- The index is below the count of committees in each slot of the epoch.
      index < getCommitteeCountPerSlot state epoch ∧
      -- The committee at that slot and index is the cut at `position` of all the committees.
      getBeaconCommittee state slot index =
        (computeCommittee preset (getActiveValidatorIndices state epoch).toArray seed
          (UInt64.ofNat position)
          (getCommitteeCountPerSlot state epoch * preset.SLOTS_PER_EPOCH)).mapError .shuffle := by
  -- The position lies below the count, so the epoch has a slot.
  have lengthPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.mul_zero] at positionLt; omega
  have perPos : 0 < (getCommitteeCountPerSlot state epoch).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot state epoch)
  have perSmall := (getCommitteeCountPerSlot state epoch).toNat_lt
  generalize perEq : (getCommitteeCountPerSlot state epoch).toNat = perSlot at *
  generalize lengthEq : preset.SLOTS_PER_EPOCH.toNat = length at *
  -- That committee is committee `place mod perSlot` of the slot at `place` in the epoch.
  have placeLt : position / perSlot < length := Nat.div_lt_of_lt_mul positionLt
  have indexLt : position % perSlot < perSlot := Nat.mod_lt _ perPos
  have slotLt : epoch.toNat * length + position / perSlot < 2 ^ 64 := by
    have : epoch.toNat * length + position / perSlot < (epoch.toNat + 1) * length := by
      rw [Nat.succ_mul]
      omega
    omega
  have slotNat : (UInt64.ofNat (epoch.toNat * length + position / perSlot)).toNat =
      epoch.toNat * length + position / perSlot := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt slotLt]
  have indexNat : (UInt64.ofNat (position % perSlot)).toNat = position % perSlot := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have epochEq :
      computeEpochAtSlot preset (UInt64.ofNat (epoch.toNat * length + position / perSlot)) =
        epoch := by
    apply UInt64.toNat_inj.mp
    rw [computeEpochAtSlot, UInt64.toNat_div, slotNat, lengthEq, Nat.mul_comm,
      Nat.mul_add_div lengthPos, Nat.div_eq_of_lt placeLt, Nat.add_zero]
  have placeNat :
      (UInt64.ofNat (epoch.toNat * length + position / perSlot) % preset.SLOTS_PER_EPOCH).toNat =
        position / perSlot := by
    rw [UInt64.toNat_mod, slotNat, lengthEq, Nat.mul_comm, Nat.mul_add_mod,
      Nat.mod_eq_of_lt placeLt]
  refine ⟨UInt64.ofNat (epoch.toNat * length + position / perSlot),
    UInt64.ofNat (position % perSlot), epochEq, ?_, ?_⟩
  · exact UInt64.lt_iff_toNat_lt.mpr (by rw [indexNat, perEq]; exact indexLt)
  -- The checked products and sum of the position all fit, and give `position` back.
  have split : position / perSlot * perSlot + position % perSlot = position := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have productSmall : position / perSlot * perSlot < 2 ^ 64 := by omega
  have productNat :
      (UInt64.ofNat (epoch.toNat * length + position / perSlot) % preset.SLOTS_PER_EPOCH *
        getCommitteeCountPerSlot state epoch).toNat = position / perSlot * perSlot := by
    rw [UInt64.toNat_mul, placeNat, perEq, Nat.mod_eq_of_lt productSmall]
  have countOk := mulChecked_of_lt (a := getCommitteeCountPerSlot state epoch)
    (b := preset.SLOTS_PER_EPOCH) (by rw [perEq, lengthEq]; exact countFits)
  have positionEq :
      UInt64.ofNat (epoch.toNat * length + position / perSlot) % preset.SLOTS_PER_EPOCH *
          getCommitteeCountPerSlot state epoch + UInt64.ofNat (position % perSlot) =
        UInt64.ofNat position := by
    apply UInt64.toNat_inj.mp
    rw [Base.Uint64.toNat_add_of_lt (by rw [productNat, indexNat, split]; omega), productNat,
      indexNat, split, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  -- Each step of the rule before the cut has a value for that slot and index.
  rw [getBeaconCommittee_of_checked (by rw [epochEq]; exact indicesFit)
      (by rw [epochEq]; exact sizeLt), epochEq, seedOk,
    ite_eq_left (by rw [placeNat, perEq, indexNat, split]; omega), countOk]
  simp only [liftArith, Except.mapError, bind, Except.bind, positionEq]


/-- Every active validator is in a committee of its epoch. -/
theorem exists_mem_getBeaconCommittee {state : BeaconState preset fork} {epoch : Epoch}
    -- The checked read of the active indices of the epoch must succeed.
    (indicesFit : getActiveValidatorIndicesChecked state epoch =
      .ok (getActiveValidatorIndices state epoch))
    -- The seed of the epoch must have a value.
    {seed : Bytes32} (seedOk : getSeed state epoch DOMAIN_BEACON_ATTESTER = .ok seed)
    -- An epoch must have at least one slot.
    (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The slots of the epoch must fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- There must be at most `2^40` active validators, or no round of the shuffle.
    --
    -- Each bucket of 256 positions has a four-byte number, and each round a one-byte number.
    --
    -- The Phase 0 beacon chain specification encodes them so, §Helpers, Misc.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨
      (getActiveValidatorIndices state epoch).length ≤ 2 ^ 40)
    -- The shuffle must have at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The number of active validators times the committees of the epoch must be less than `2^64`.
    (fits : (getActiveValidatorIndices state epoch).length *
      ((getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The validator `member` is active in the epoch.
    {member : ValidatorIndex} (active : member ∈ getActiveValidatorIndices state epoch) :
    -- Some slot, index and committee exist, and the slot is in the epoch.
    ∃ slot index committee, computeEpochAtSlot preset slot = epoch ∧
      -- The index is less than the committee count per slot of the epoch.
      index < getCommitteeCountPerSlot state epoch ∧
      -- The slot and the index give that committee.
      getBeaconCommittee state slot index = .ok committee ∧
      -- The validator `member` is in that committee.
      member ∈ committee := by
  have lengthPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have perPos : 0 < (getCommitteeCountPerSlot state epoch).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot state epoch)
  -- The active validators number below `2^64`, since the epoch has a committee.
  have sizeLt : (getActiveValidatorIndices state epoch).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.mul_pos perPos lengthPos)) fits
  have countFits : (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (List.length_pos_of_mem active)) fits
  have countEq : (getCommitteeCountPerSlot state epoch * preset.SLOTS_PER_EPOCH).toNat =
      (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt countFits]
  have countPos : 0 < getCommitteeCountPerSlot state epoch * preset.SLOTS_PER_EPOCH :=
    UInt64.lt_iff_toNat_lt.mpr (by rw [countEq]; exact Nat.mul_pos perPos lengthPos)
  -- The validator is in committee `position` of the epoch.
  obtain ⟨position, positionLt, committee, computed, mem⟩ :=
    exists_mem_computeCommittee (preset := preset) (seed := seed)
      (indices := (getActiveValidatorIndices state epoch).toArray)
      (by simpa using small) rounds (by simpa [countEq] using fits) countPos
      (by simpa using active)
  rw [countEq] at positionLt
  -- That committee is a beacon committee of a slot of the epoch.
  obtain ⟨slot, index, epochEq, indexLt, committeeEq⟩ :=
    exists_getBeaconCommittee_eq indicesFit seedOk slotsFit sizeLt countFits positionLt
  exact ⟨slot, index, committee, epochEq, indexLt, by rw [committeeEq, computed]; rfl, mem⟩

/-- With a shuffle of the epoch, the members of a slot are those of each committee, in turn.

The committees of the slot share that shuffle, and each committee alone gives the same members. -/
theorem slotCommitteeMembers_eq_of_attesterShuffle {state : BeaconState preset fork}
    {slot : Slot} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled)) :
    slotCommitteeMembers state slot =
      (List.range (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).foldlM
        (fun members index => return members ++ (← getBeaconCommittee state slot index.toUInt64))
        #[] := by
  simp only [slotCommitteeMembers, slotCommitteeMembersOf, shuffleOk, bind, Except.bind,
    getBeaconCommittee_eq_of_attesterShuffle shuffleOk]

-- A cut committee is a slice of the indices read through the shuffle.
private theorem toList_of_shuffledCommittee {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex}
    -- Committee `index` of `count`, cut from the shuffle, is `committee`.
    (cut : shuffledCommittee indices shuffled index count = .ok committee) :
    -- It is the indices read through the shuffle, from the start of its range to the end.
    committee.toList =
      (((List.range indices.size).map fun place =>
          indices.getD (shuffled.getD place 0).toNat 0).drop
        (indices.size * index.toNat / count.toNat)).take
        (indices.size * (index.toNat + 1) / count.toNat -
          indices.size * index.toNat / count.toNat) := by
  obtain ⟨nonzero, _, _, inside, size, each⟩ := shuffledCommittee_eq_ok_iff.mp cut
  unfold Shuffle.committeeSize at size
  rcases Nat.eq_zero_or_pos committee.size with empty | nonempty
  · rw [← size, empty, List.take_zero,
      Array.toList_eq_nil_iff.mpr (Array.size_eq_zero_iff.mp empty)]
  have natLt : index.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp (inside nonempty)
  have stopLe : indices.size * (index.toNat + 1) / count.toNat ≤ indices.size :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ natLt)
      (Nat.le_of_eq (Nat.mul_comm _ _)))
  apply List.ext_getElem
  · simp only [Array.length_toList, List.length_take, List.length_drop, List.length_map,
      List.length_range]
    omega
  intro i lt _
  simp only [Array.length_toList] at lt
  obtain ⟨position, found, read⟩ := each i lt
  have placeLt : indices.size * index.toNat / count.toNat + i < indices.size := by omega
  simp only [Array.getElem_toList, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_range, Array.getD_eq_getD_getElem?, found, read, Option.getD_some]

-- A cut beacon committee is a slice of the active validators read through the shuffle.
private theorem toList_of_beaconCommitteeOf {slot : Slot} {index : CommitteeIndex}
    {perSlot : UInt64} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {committee : Array ValidatorIndex}
    -- The committee of the slot with the index, cut from the shuffle, is `committee`.
    (cut : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee) :
    -- It is the slice of the shuffled validators at its place among the committees of the epoch.
    committee.toList =
      (((List.range active.size).map fun place =>
          active.getD (shuffled.getD place 0).toNat 0).drop
        (active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat) /
          (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat))).take
        (active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat + 1) /
            (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) -
          active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat) /
            (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat)) := by
  simp only [beaconCommitteeOf, bind_ok_iff, liftArith, mapError_ok_iff,
    Base.Uint64.mulChecked_ok_iff, Base.Uint64.addChecked_ok_iff] at cut
  obtain ⟨position, ⟨product, ⟨_, productEq⟩, _, positionEq⟩,
    count, ⟨_, countEq⟩, committeeOk⟩ := cut
  rw [toList_of_shuffledCommittee committeeOk, positionEq, productEq, countEq]

/-- With a positive count per slot, the members of a slot are one slice of the shuffled validators.

The slice runs from `L * (s mod P) / P` up to, not including, `L * (s mod P + 1) / P`.

Here `L` is the number of active validators, `s` the slot and `P` the number of slots of an epoch.

The count per slot cancels from both bounds, so the slice does not depend on it. -/
theorem slotCommitteeMembersOf_eq_slice {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- A slot has at least one committee.
    (perSlotPos : 0 < perSlot.toNat)
    -- The count of committees in the epoch is below `2^64`.
    (count : perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The number of active validators times that count is below `2^64`.
    (fits : active.size * (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- Each place below the number of active validators has a shuffled position below it.
    (bounded : Shuffle.InBounds active.size shuffled) :
    -- The members are the active validators read through the shuffle at the places of the slice.
    slotCommitteeMembersOf preset slot perSlot active shuffled = .ok
      ((((List.range active.size).map fun place =>
          active.getD (shuffled.getD place 0).toNat 0).drop
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
          preset.SLOTS_PER_EPOCH.toNat)).take
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) /
            preset.SLOTS_PER_EPOCH.toNat -
          active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
            preset.SLOTS_PER_EPOCH.toNat)).toArray := by
  -- An epoch has at least one slot.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => preset.SLOTS_PER_EPOCH_ne_zero (UInt64.toNat_inj.mp zero)
  generalize readList : (List.range active.size).map
    (fun place => active.getD (shuffled.getD place 0).toNat 0) = read
  -- Committee `i` of the slot starts at bound `k * c + i` of the epoch, with `k = s mod P`.
  let bound := fun place => active.size * place / (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat)
  let first := (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat
  have each : ∀ i ∈ List.range perSlot.toNat,
      beaconCommitteeOf preset slot i.toUInt64 perSlot active shuffled =
        .ok (((read.drop (bound (first + i))).take
          (bound (first + i + 1) - bound (first + i))).toArray) := by
    intro i mem
    have lt := List.mem_range.mp mem
    obtain ⟨committee, cut⟩ := beaconCommitteeOf_ok_of_lt positive count fits
      (Base.Uint64.toUInt64_lt_of_lt lt) bounded
    have listed := toList_of_beaconCommitteeOf cut
    rw [Base.Uint64.toNat_toUInt64 (Nat.lt_trans lt perSlot.toNat_lt), readList] at listed
    rw [cut]
    exact congrArg Except.ok (Array.ext' (by simpa only [List.toList_toArray] using listed))
  unfold slotCommitteeMembersOf
  rw [foldlM_append_eq_flatten_mapM, Base.mapM_eq_ok_map each]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Array.empty_append]
  -- The bounds grow with the place.
  have mono : ∀ place, bound place ≤ bound (place + 1) := fun place =>
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ place))
  have monoLe : ∀ i, bound first ≤ bound (first + i) := fun i =>
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  -- The committees of the slot tile the shuffled validators from its first bound.
  have tiled := Shuffle.flatMap_slices (read.drop (bound first))
    (fun i => bound (first + i) - bound first) (by simp) (fun i => by
      have := mono (first + i)
      have := monoLe i
      rw [← Nat.add_assoc]
      omega) perSlot.toNat
  simp only [List.drop_drop, ← Nat.add_assoc] at tiled
  -- The count per slot cancels from both bounds of the slot.
  have cancel : ∀ k, bound (k * perSlot.toNat) =
      active.size * k / preset.SLOTS_PER_EPOCH.toNat := fun k => by
    simp only [bound]
    rw [← Nat.mul_assoc, Nat.mul_comm perSlot.toNat]
    exact Nat.mul_div_mul_right _ _ perSlotPos
  have startEq : bound first = active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
      preset.SLOTS_PER_EPOCH.toNat := by
    rw [cancel, UInt64.toNat_mod]
  have stopEq : bound (first + perSlot.toNat) =
      active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) /
        preset.SLOTS_PER_EPOCH.toNat := by
    rw [show first + perSlot.toNat = ((slot % preset.SLOTS_PER_EPOCH).toNat + 1) * perSlot.toNat
      from (Nat.succ_mul _ _).symm, cancel, UInt64.toNat_mod]
  apply Array.ext'
  simp only [Array.toList_flatten, List.map_map,
    Function.comp_def]
  rw [← startEq, ← stopEq, ← tiled, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Nat.add_sub_cancel' (monoLe i), Nat.sub_sub_sub_cancel_right (monoLe i)]

/-- With a shuffle of the epoch, the members of a slot are one slice of the shuffled validators.

The slice runs from `L * (s mod P) / P` up to, not including, `L * (s mod P + 1) / P`.

Here `L` is the number of active validators, `s` the slot and `P` the number of slots of an epoch.

The count of committees per slot cancels from both bounds, so the slice does not depend on it. -/
theorem slotCommitteeMembers_eq_slice {state : BeaconState preset fork}
    {slot : Slot} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The shuffle of the epoch of the slot gives the active validators and their positions.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    -- The number of active validators times the count of committees of the epoch is below `2^64`.
    (fits : active.size * ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64) :
    -- The members are the active validators read through the shuffle at the places of the slice.
    slotCommitteeMembers state slot = .ok
      ((((List.range active.size).map fun place =>
          active.getD (shuffled.getD place 0).toNat 0).drop
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
          preset.SLOTS_PER_EPOCH.toNat)).take
        (active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) /
            preset.SLOTS_PER_EPOCH.toNat -
          active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat) /
            preset.SLOTS_PER_EPOCH.toNat)).toArray := by
  have perSlotPos := UInt64.le_iff_toNat_le.mp
    (one_le_getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
  -- The count of committees of the epoch fits: with no active validator, a slot has one.
  have count : (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos active.size with empty | nonempty
    · obtain ⟨_, -, -, rfl⟩ := attesterShuffle_ok shuffleOk
      have none : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = 0 :=
        by simpa using empty
      have one : getCommitteeCountPerSlot state (computeEpochAtSlot preset slot) = 1 := by
        simp only [getCommitteeCountPerSlot, committeeCountOf, none, max, min]
        repeat' split
        all_goals simp_all [UInt64.le_iff_toNat_le]
      rw [one, UInt64.toNat_one, Nat.one_mul]
      exact preset.SLOTS_PER_EPOCH.toNat_lt
    · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ nonempty) fits
  unfold slotCommitteeMembers
  simp only [shuffleOk, bind, Except.bind]
  exact slotCommitteeMembersOf_eq_slice perSlotPos count fits
    (inBounds_of_attesterShuffle shuffleOk)

/-- A validator is among the members of a slot exactly when a beacon committee of it holds it. -/
theorem mem_slotCommitteeMembers {state : BeaconState preset fork} {slot : Slot}
    {members : Array ValidatorIndex} (found : slotCommitteeMembers state slot = .ok members)
    {validator : ValidatorIndex} :
    validator ∈ members ↔
      ∃ i < (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat,
        ∃ committee, getBeaconCommittee state slot i.toUInt64 = .ok committee ∧
          validator ∈ committee := by
  -- The members have a value, so the shuffle of the epoch has one.
  have shuffled : ∃ pair, attesterShuffle state (computeEpochAtSlot preset slot) = .ok pair := by
    unfold slotCommitteeMembers at found
    cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) with
    | error e => simp [shuffleOk, bind, Except.bind] at found
    | ok pair => exact ⟨pair, rfl⟩
  obtain ⟨⟨_, _⟩, shuffleOk⟩ := shuffled
  rw [slotCommitteeMembers_eq_of_attesterShuffle shuffleOk, foldlM_append_eq_flatten_mapM]
    at found
  simp only [bind, Except.bind] at found
  split at found
  · cases found
  rename_i committees mapped
  simp only [pure, Except.pure, Except.ok.injEq] at found
  subst found
  simp only [Array.empty_append, Array.mem_flatten, List.mem_toArray]
  constructor
  · rintro ⟨committee, member, holds⟩
    obtain ⟨i, inRange, made⟩ := mapM_ok_mem mapped committee member
    exact ⟨i, List.mem_range.mp inRange, committee, made, holds⟩
  · rintro ⟨i, inRange, committee, made, holds⟩
    have bound : i < (List.range
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).length := by
      simpa using inRange
    have atIndex := mapM_ok_getElem mapped i bound
    rw [List.getElem_range, made] at atIndex
    cases atIndex
    exact ⟨_, List.getElem_mem _, holds⟩

/-- One step of the pass that drops repeats keeps its list decreasing, below the rest. -/
theorem keepNew_step {kept rest : List ValidatorIndex} {first : ValidatorIndex}
    (decreasing : kept.Pairwise (· > ·)) (keptLe : ∀ last ∈ kept, last ≤ first)
    (firstLe : ∀ index ∈ rest, first ≤ index) :
    (keepNew kept first).Pairwise (· > ·) ∧
      (∀ last ∈ keepNew kept first, ∀ index ∈ rest, last ≤ index) ∧
      ∀ index, index ∈ keepNew kept first ↔ index ∈ kept ∨ index = first := by
  have trans : ∀ a b c : UInt64, a ≤ b → b ≤ c → a ≤ c := fun a b c ab bc => by
    rw [UInt64.le_iff_toNat_le] at *; omega
  match kept with
  | [] => simpa [keepNew] using firstLe
  | last :: older =>
    by_cases same : last = first
    · subst same
      refine ⟨by simpa [keepNew] using decreasing, ?_, ?_⟩
      · intro other mem index inRest
        simp only [keepNew, ite_true] at mem
        exact trans _ _ _ (keptLe other mem) (firstLe index inRest)
      · intro index
        simp only [keepNew, ite_true, List.mem_cons]
        constructor
        · exact Or.inl
        · rintro (inKept | rfl)
          · exact inKept
          · exact Or.inl rfl
    · simp only [keepNew, same, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun other mem => ?_, decreasing⟩
        have otherLe := keptLe other mem
        have lastLe := keptLe last (by simp)
        rw [List.mem_cons] at mem
        rcases mem with rfl | inOlder
        · rw [UInt64.le_iff_toNat_le] at otherLe
          have : other.toNat ≠ first.toNat := fun eq => same (UInt64.toNat_inj.mp eq)
          show other < first
          rw [UInt64.lt_iff_toNat_lt]
          omega
        · have below := (List.pairwise_cons.mp decreasing).1 other inOlder
          show other < first
          rw [UInt64.lt_iff_toNat_lt]
          rw [UInt64.le_iff_toNat_le] at lastLe
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at below
          omega
      · intro other mem index inRest
        rw [List.mem_cons] at mem
        rcases mem with rfl | inKept
        · exact firstLe index inRest
        · exact trans _ _ _ (keptLe other inKept) (firstLe index inRest)
      · intro index
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | inKept)
          · exact Or.inr rfl
          · exact Or.inl inKept
        · rintro (inKept | rfl)
          · exact Or.inr inKept
          · exact Or.inl rfl

/-- The pass that drops repeats, on a sorted list, onto a list kept in decreasing order. -/
theorem foldl_keepNew {indices kept : List ValidatorIndex}
    (sorted : indices.Pairwise (· ≤ ·)) (decreasing : kept.Pairwise (· > ·))
    (below : ∀ last ∈ kept, ∀ index ∈ indices, last ≤ index) :
    (indices.foldl keepNew kept).Pairwise (· > ·) ∧
      ∀ index, index ∈ indices.foldl keepNew kept ↔ index ∈ kept ∨ index ∈ indices := by
  induction indices generalizing kept with
  | nil => simpa using decreasing
  | cons first rest ih =>
    rw [List.pairwise_cons] at sorted
    obtain ⟨stepDecreasing, stepBelow, stepMem⟩ := keepNew_step (rest := rest) decreasing
      (fun last mem => below last mem first (by simp)) sorted.1
    obtain ⟨resultDecreasing, resultMem⟩ := ih sorted.2 stepDecreasing stepBelow
    refine ⟨resultDecreasing, fun index => ?_⟩
    rw [List.foldl_cons, resultMem, stepMem, List.mem_cons, or_assoc]

/-- The sort of a list of indices is in increasing order. -/
theorem mergeSort_sorted (indices : List ValidatorIndex) :
    (indices.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have sorted := List.pairwise_mergeSort (le := fun a b : UInt64 => decide (a ≤ b))
    (fun a b c ab bc => by simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]; omega)
    indices
  simpa using sorted

/-- The pass over the sorted list gives a decreasing list with the same members. -/
theorem sortedSet_spec (indices : List ValidatorIndex) :
    ((indices.mergeSort (· ≤ ·)).foldl keepNew []).Pairwise (· > ·) ∧
      ∀ index, index ∈ (indices.mergeSort (· ≤ ·)).foldl keepNew [] ↔
        index ∈ [] ∨ index ∈ indices.mergeSort (· ≤ ·) :=
  foldl_keepNew (mergeSort_sorted indices) List.Pairwise.nil (by simp)

/-- The set of a list has the same members as the list. -/
theorem mem_sortedSet {indices : List ValidatorIndex} {index : ValidatorIndex} :
    index ∈ sortedSet indices ↔ index ∈ indices := by
  rw [sortedSet, List.mem_reverse, (sortedSet_spec indices).2, List.mem_mergeSort]
  simp

/-- The set of a list increases strictly, so it holds each index once. -/
theorem sortedSet_sorted (indices : List ValidatorIndex) :
    (sortedSet indices).Pairwise (· < ·) := by
  rw [sortedSet, List.pairwise_reverse]
  exact (sortedSet_spec indices).1

/-- The set of a list is empty exactly when the list is. -/
@[simp]
theorem sortedSet_eq_nil_iff {indices : List ValidatorIndex} :
    sortedSet indices = [] ↔ indices = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_sortedSet]

/-- The attesters of a committee have a value exactly when the bits reach each of its members.

That value is then the members whose bit is set, in the order of the committee. -/
theorem committeeAttesters_eq_ok_iff {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex} :
    committeeAttesters bits offset committee = .ok attesters ↔
      (0 < committee.size → offset + committee.size ≤ bits.size) ∧
        attesters = committee.toList.zipIdx.filterMap fun (member, seat) =>
          if bits.getD (offset + seat) false then some member else none := by
  unfold committeeAttesters
  split
  · exact ⟨nofun, fun ⟨reach, _⟩ => by omega⟩
  · -- Each bit `o + j` is in range, so the default bit of the statement is never read.
    simp only [Except.ok.injEq, Array.getElem_eq_getD false, List.filterMap_subtype,
      List.unattach_attach]
    exact ⟨fun listed => ⟨by omega, listed.symm⟩, fun ⟨_, listed⟩ => listed.symm⟩

/-- The attesters of a committee fail exactly when it is nonempty and the bits miss a member.

The error names the first bit position of the committee that the bits do not reach. -/
theorem committeeAttesters_eq_error_iff {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {error : AccessorError} :
    committeeAttesters bits offset committee = .error error ↔
      (0 < committee.size ∧ bits.size < offset + committee.size) ∧
        error = .bitOutOfRange (max offset bits.size) := by
  unfold committeeAttesters
  split
  · exact ⟨fun computed => ⟨‹_›, by cases computed; rfl⟩, fun ⟨_, named⟩ => by rw [named]⟩
  · exact ⟨nofun, fun ⟨short, _⟩ => by omega⟩

/-- The attesters of a committee are none exactly when no bit of a member is set. -/
theorem committeeAttesters_eq_nil_iff {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    -- The attesters of the committee, from the bit at `offset` on, are `attesters`.
    (computed : committeeAttesters bits offset committee = .ok attesters) :
    -- There are none exactly when the bit of each member is unset.
    attesters = [] ↔ ∀ seat < committee.size, bits.getD (offset + seat) false = false := by
  obtain ⟨-, rfl⟩ := committeeAttesters_eq_ok_iff.mp computed
  rw [List.filterMap_eq_nil_iff]
  constructor
  · intro none seat below
    have := none (committee[seat], seat) (List.mem_zipIdx_iff_getElem?.mpr (by simp [below]))
    simpa using this
  · rintro unset ⟨member, seat⟩ mem
    have found := List.mem_zipIdx_iff_getElem?.mp mem
    have below : seat < committee.size := by
      simpa using (List.getElem?_eq_some_iff.mp found).1
    simp [unset seat below]

/-- The attesters of a committee are its members whose bit is set, from the offset. -/
theorem mem_committeeAttesters_iff {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    (computed : committeeAttesters bits offset committee = .ok attesters)
    {validatorIndex : ValidatorIndex} :
    validatorIndex ∈ attesters ↔ ∃ (seat : Nat) (inside : seat < committee.size),
      committee[seat] = validatorIndex ∧ bits.getD (offset + seat) false = true := by
  obtain ⟨_, rfl⟩ := committeeAttesters_eq_ok_iff.mp computed
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists]
  constructor
  · rintro ⟨member, seat, found, set, rfl⟩
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨seat, by simpa using inside, by simpa using read, set⟩
  · rintro ⟨seat, inside, rfl, set⟩
    exact ⟨_, seat, by simp [inside], set, rfl⟩

/-- Each attester of a committee is a member of it. -/
theorem mem_of_committeeAttesters {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    (computed : committeeAttesters bits offset committee = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) : attester ∈ committee := by
  obtain ⟨seat, inside, rfl, -⟩ := (mem_committeeAttesters_iff computed).mp mem
  exact Array.getElem_mem inside

/-- The attesters of a committee whose bits sit as a block inside longer bits, from its offset.

The block has one bit per member, and the attesters are those of the block alone. -/
theorem committeeAttesters_block {bits block : Array Bool} {before after : List Bool}
    {committee : Array ValidatorIndex} (split : bits.toList = before ++ block.toList ++ after)
    (sized : block.size = committee.size) :
    committeeAttesters bits before.length committee = committeeAttesters block 0 committee := by
  have lengths := congrArg List.length split
  simp only [Array.length_toList, List.length_append] at lengths
  -- Each bit of the block is the bit at its place in the longer bits.
  have read : ∀ seat < block.size,
      bits.getD (before.length + seat) false = block.getD seat false := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      ← Array.getElem?_toList, split, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
  -- The block and the longer bits both reach every member, so compare the two lists of attesters.
  rw [show committeeAttesters block 0 committee = .ok _ from
    committeeAttesters_eq_ok_iff.mpr ⟨by omega, rfl⟩, committeeAttesters_eq_ok_iff]
  refine ⟨by omega, ?_⟩
  refine Base.filterMap_congr fun ⟨member, seat⟩ inside => ?_
  have below : seat < committee.size := by simpa using (List.mem_zipIdx' inside).1
  simp only [Nat.zero_add, read seat (sized ▸ below)]

/-- From Electra: given a shuffle with a value, each committee of a list is read from the state. -/
theorem committeesAttestersOf_cons_of_attesterShuffle {state : BeaconState preset fork}
    {slot : Slot} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The shuffle of the epoch of the slot for attesters has a value.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    -- The bits, the first index, the other indices and the offset into the bits are any.
    (bits : Array Bool) (index : CommitteeIndex) (rest : List CommitteeIndex) (offset : Nat) :
    -- The attesters cut from that shuffle, with the count per slot of the epoch, are read so.
    committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) active shuffled
        (index :: rest) offset = (do
      -- The first committee is read from the state.
      let committee ← getBeaconCommittee state slot index
      -- Its attesters are the members whose bit, counted from the offset, is set.
      let here ← committeeAttesters bits offset committee
      -- The attesters of the rest follow, with the offset grown by the size of the committee.
      return here ++ (← committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) active shuffled rest
        (offset + committee.size))) := by
  simp only [committeesAttestersOf, getBeaconCommittee_eq_of_attesterShuffle shuffleOk]

/-- A nonempty committee that has a value comes from a shuffle of its epoch that has one.

An empty committee reads no shuffle, so it has a value even where the shuffle has none. -/
theorem attesterShuffle_ok_of_getBeaconCommittee {state : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee)
    (nonempty : 0 < committee.size) :
    ∃ active shuffled,
      attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled) := by
  obtain ⟨checked, fits, seed, seedOk, -, -, cut⟩ := getBeaconCommittee_eq_ok_iff.mp computed
  -- A nonempty cut read the shuffle, so its checks pass.
  have small := le_of_computeCommittee cut nonempty
  have rounds := shuffleRoundCount_le_of_computeCommittee cut nonempty
  have sizeFits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size <
      2 ^ 64 := by simpa using fits
  have countNat := UInt64.toNat_ofNat_of_lt' sizeFits
  have permuted := computeShuffledPermutation_eq (preset := preset) (seed := seed)
    (count :=
      UInt64.ofNat (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size)
    (by rw [countNat]; exact small) rounds
  refine ⟨(getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray,
    Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed
      (UInt64.ofNat
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size).toNat,
    ?_⟩
  simp only [attesterShuffle, seedOk, checked, liftArith, bind, Except.bind, Except.mapError,
    Base.Uint64.ofNatChecked_of_lt sizeFits, Nat.toUInt64_eq, permuted, pure, Except.pure]

/-- A beacon committee that is cut has the size of its range of positions in the epoch. -/
theorem size_of_beaconCommitteeOf {slot : Slot} {index : CommitteeIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {committee : Array ValidatorIndex}
    (cut : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee) :
    committee.size = active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat +
        index.toNat + 1) / (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) -
      active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  simp only [beaconCommitteeOf, bind_ok_iff, liftArith, mapError_ok_iff,
    Base.Uint64.mulChecked_ok_iff, Base.Uint64.addChecked_ok_iff] at cut
  obtain ⟨position, ⟨product, ⟨_, productEq⟩, _, positionEq⟩,
    count, ⟨_, countEq⟩, committeeOk⟩ := cut
  rw [(size_of_shuffledCommittee committeeOk).2, positionEq, productEq, countEq]

/-- A beacon committee holds the gap between the bounds of its place among those of the epoch. -/
theorem size_of_getBeaconCommittee {state : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The committee has the value `committee`.
    (computed : getBeaconCommittee state slot index = .ok committee) :
    -- Its size is its end minus its start, both positions in the active validators.
    committee.size =
      -- The end is the active count times the place plus one, over the committees of the epoch.
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
          -- The place counts the committees of the earlier slots of the epoch, then the index.
          ((slot % preset.SLOTS_PER_EPOCH).toNat *
            (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
              index.toNat + 1) /
        ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) -
      -- The start is the active count times the place, over the committees of the epoch.
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
          ((slot % preset.SLOTS_PER_EPOCH).toNat *
            (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat +
              index.toNat) /
        ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) := by
  -- The committee is cut from the validators active in the epoch of its slot.
  obtain ⟨seed, position, count, -, positionEq, countEq, cut⟩ := getBeaconCommittee_ok computed
  rw [size_of_computeCommittee cut, Shuffle.committeeSize, List.size_toArray, positionEq, countEq]

/-- A beacon committee that has a value has at most `bound` members, for few active validators.

Few means that at most the committees of its epoch times the bound are active in that epoch. -/
theorem size_le_of_getBeaconCommittee {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex} {bound : Nat}
    (computed : getBeaconCommittee state slot index = .ok committee)
    (few : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length ≤
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat * bound) :
    committee.size ≤ bound := by
  rw [size_of_getBeaconCommittee computed]
  generalize (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = n at few ⊢
  generalize (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
    preset.SLOTS_PER_EPOCH.toNat = count at few ⊢
  generalize (slot % preset.SLOTS_PER_EPOCH).toNat * _ + index.toNat = place
  rcases Nat.eq_zero_or_pos count with zero | positive
  · simp [zero]
  -- The upper bound of the place is `floor((n * place + n) / count)`, and `n ≤ count * bound`.
  have upper : n * (place + 1) / count ≤ n * place / count + bound := by
    rw [Nat.mul_add_one]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_left few _))
      (Nat.le_of_eq (Nat.add_mul_div_left _ _ positive))
  omega

/-- The validators active in an epoch are at most the committees of the epoch times `bound`. -/
theorem length_getActiveValidatorIndices_le_committeeCount_mul {state : BeaconState preset fork}
    {epoch : Epoch} {bound : Nat}
    -- The active count is below `2 ^ 64`.
    (small : (getActiveValidatorIndices state epoch).length < 2 ^ 64)
    -- Twice the target size is at most the bound.
    (twice : 2 * preset.TARGET_COMMITTEE_SIZE.toNat ≤ bound)
    -- The active count is at most `SLOTS_PER_EPOCH * MAX_COMMITTEES_PER_SLOT * bound`.
    (few : (getActiveValidatorIndices state epoch).length ≤
      preset.SLOTS_PER_EPOCH.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat * bound) :
    -- The active count is at most the count of committees in the epoch times `bound`.
    (getActiveValidatorIndices state epoch).length ≤
      (getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat * bound := by
  -- Let `n` be the active count, `P = SLOTS_PER_EPOCH` and `T = TARGET_COMMITTEE_SIZE`.
  --
  -- With `q = floor(floor(n / P) / T)`, a slot has `max(1, min(MAX_COMMITTEES_PER_SLOT, q))`.
  rw [toNat_getCommitteeCountPerSlot small]
  generalize (getActiveValidatorIndices state epoch).length = n at few ⊢
  -- With no slot in an epoch, the assumption leaves no active validator.
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [zero, Nat.zero_mul, Nat.zero_mul] at few
    exact Nat.le_trans few (Nat.zero_le _)
  -- The two divisions round down, so `n < P * T * (q + 1)`.
  have below : n < preset.SLOTS_PER_EPOCH.toNat * (preset.TARGET_COMMITTEE_SIZE.toNat *
      (n / preset.SLOTS_PER_EPOCH.toNat / preset.TARGET_COMMITTEE_SIZE.toNat + 1)) :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ n positive) (Nat.mul_le_mul_left _
      (Nat.succ_le_of_lt (Nat.lt_mul_div_succ (n / preset.SLOTS_PER_EPOCH.toNat)
        preset.targetCommitteeSize_toNat_pos)))
  generalize n / preset.SLOTS_PER_EPOCH.toNat / preset.TARGET_COMMITTEE_SIZE.toNat = q at below ⊢
  rcases Nat.lt_or_ge q preset.MAX_COMMITTEES_PER_SLOT.toNat with fewer | capped
  -- Below the most committees, a slot has `max(1, q)` of them, and `q + 1` is at most twice that.
  · have double : q + 1 ≤ 2 * max 1 (min preset.MAX_COMMITTEES_PER_SLOT.toNat q) := by omega
    calc n ≤ preset.SLOTS_PER_EPOCH.toNat * (preset.TARGET_COMMITTEE_SIZE.toNat * (q + 1)) :=
          Nat.le_of_lt below
      _ ≤ preset.SLOTS_PER_EPOCH.toNat * (preset.TARGET_COMMITTEE_SIZE.toNat *
          (2 * max 1 (min preset.MAX_COMMITTEES_PER_SLOT.toNat q))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ double)
      _ = max 1 (min preset.MAX_COMMITTEES_PER_SLOT.toNat q) * preset.SLOTS_PER_EPOCH.toNat *
          (2 * preset.TARGET_COMMITTEE_SIZE.toNat) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ twice
  -- At the most committees, the assumption on the count is the bound.
  · rcases Nat.eq_zero_or_pos preset.MAX_COMMITTEES_PER_SLOT.toNat with none | some
    · rw [none, Nat.mul_zero, Nat.zero_mul] at few
      exact Nat.le_trans few (Nat.zero_le _)
    · rw [show max 1 (min preset.MAX_COMMITTEES_PER_SLOT.toNat q) =
        preset.MAX_COMMITTEES_PER_SLOT.toNat by omega, Nat.mul_comm _ preset.SLOTS_PER_EPOCH.toNat]
      exact few

/-- A beacon committee that has a value has at most `bound` members, for few active validators. -/
theorem size_le_of_getBeaconCommittee_of_length_le {state : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex} {bound : Nat}
    -- Twice the target size is at most the bound.
    (twice : 2 * preset.TARGET_COMMITTEE_SIZE.toNat ≤ bound)
    -- The active count is at most `SLOTS_PER_EPOCH * MAX_COMMITTEES_PER_SLOT * bound`.
    (few : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length ≤
      preset.SLOTS_PER_EPOCH.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat * bound)
    -- The committee has the value `committee`.
    (computed : getBeaconCommittee state slot index = .ok committee) :
    -- It has at most `bound` members.
    committee.size ≤ bound := by
  -- The committee has a value, so fewer than `2^64` validators are active.
  have small := length_getActiveValidatorIndices_lt_of_getBeaconCommittee computed
  exact size_le_of_getBeaconCommittee computed
    (length_getActiveValidatorIndices_le_committeeCount_mul small twice few)

/-- With a shuffle that has a value, an attestation shows the signers cut from that shuffle. -/
theorem getAttestingIndices_of_attesterShuffle {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {active : Array ValidatorIndex}
    {shuffled : Array UInt64}
    -- The shuffle of the epoch of the slot of the attestation has a value.
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) =
      .ok (active, shuffled)) :
    -- The signers are cut from that shuffle, with the count of committees per slot of that epoch.
    getAttestingIndices state attestation =
      attestingIndicesOf attestation
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot)) active
        shuffled := by
  unfold getAttestingIndices
  split
  · rename_i unnamed
    obtain ⟨electra, empty⟩ := unnamed
    simp [attestingIndicesOf, electra, empty, committeesAttestersOf, sortedSet, Functor.map,
      Except.map]
  split
  · simp only [shuffleOk]
  · rename_i electra
    simp only [attestingIndicesOf, electra, dite_false,
      getBeaconCommittee_eq_of_attesterShuffle shuffleOk]

/-- Before Electra, the signers of an attestation are those of its one committee, as a set.

The committee is read from the state. -/
theorem getAttestingIndices_of_lt_electra (before : fork < .pectra)
    (state : BeaconState preset fork) (attestation : Attestation preset fork) :
    getAttestingIndices state attestation = (do
      let committee ← getBeaconCommittee state attestation.data.slot attestation.data.index
      return sortedSet (← committeeAttesters attestation.aggregationBits.bits 0 committee)) := by
  have notElectra : ¬.pectra ≤ fork := Nat.not_le_of_lt before
  unfold getAttestingIndices
  rw [ite_eq_right fun ⟨electra, _⟩ => notElectra electra, dite_eq_right notElectra]

/-- Without a shuffle of the epoch, the committees read alone show no attester.

Each committee with a member reads that shuffle, so every committee read is empty. -/
private theorem committeesAttesters_eq_nil {state : BeaconState preset fork} {slot : Slot}
    {bits : Array Bool} {fault : AccessorError}
    (shuffleError : attesterShuffle state (computeEpochAtSlot preset slot) = .error fault) :
    ∀ {committees : List CommitteeIndex} {offset : Nat} {listed : List ValidatorIndex},
      committeesAttesters state slot bits committees offset = .ok listed → listed = [] := by
  intro committees
  induction committees with
  | nil =>
    intro offset listed computed
    cases computed
    rfl
  | cons index rest ih =>
    intro offset listed computed
    obtain ⟨committee, committeeOk, computed⟩ := bind_ok_iff.mp computed
    -- A committee with a member would read the shuffle, which has no value.
    have empty : committee = #[] := by
      rcases Nat.eq_zero_or_pos committee.size with zero | nonempty
      · exact Array.size_eq_zero_iff.mp zero
      · obtain ⟨_, _, read⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk nonempty
        rw [shuffleError] at read
        cases read
    subst empty
    simp only [committeeAttesters, Array.size_empty, Nat.lt_irrefl, false_and, ↓reduceDIte,
      bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i later laterOk
    cases computed
    simpa using ih laterOk

/-- The signers of an attestation are none, or are cut from a shuffle of its epoch with a value. -/
theorem getAttestingIndices_ok {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    -- The signers of the attestation are `attesters`.
    (computed : getAttestingIndices state attestation = .ok attesters) :
    -- There are no signers, or a shuffle such that the two facts below hold.
    attesters = [] ∨ ∃ active shuffled,
      -- The shuffle of the epoch of the slot of the attestation has a value.
      attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) =
        .ok (active, shuffled) ∧
      -- The signers are cut from it, with the count of committees per slot of that epoch.
      attestingIndicesOf attestation
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot)) active
        shuffled = .ok attesters := by
  cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) with
  | ok pair =>
    exact .inr ⟨pair.1, pair.2, rfl, by rw [← getAttestingIndices_of_attesterShuffle shuffleOk,
      computed]⟩
  | error e =>
    unfold getAttestingIndices at computed
    split at computed
    · cases computed
      exact .inl rfl
    split at computed
    -- From Electra, each committee is read alone, and each is empty without the shuffle.
    · simp only [shuffleOk, bind, Except.bind, pure, Except.pure] at computed
      split at computed
      · cases computed
      rename_i listed listedOk
      cases computed
      rw [committeesAttesters_eq_nil shuffleOk listedOk]
      exact .inl (by simp [sortedSet])
    -- Before Electra, a nonempty committee would have read the shuffle, so the committee is empty.
    obtain ⟨committee, committeeOk, rest⟩ := bind_ok_iff.mp computed
    rcases Nat.eq_zero_or_pos committee.size with empty | nonempty
    · rw [Array.size_eq_zero_iff.mp empty] at rest
      simp [committeeAttesters, sortedSet, bind, Except.bind, pure, Except.pure] at rest
      exact .inl rest
    · obtain ⟨_, _, read⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk nonempty
      rw [shuffleOk] at read
      cases read

/-- Each signer of an attestation sits in one of the committees that the attestation names. -/
theorem exists_mem_getBeaconCommittee_of_getAttestingIndices {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    -- The signers of the attestation are `attesters`.
    (computed : getAttestingIndices state attestation = .ok attesters)
    -- The validator `attester` is one of them.
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    -- Some index and some committee make the three facts below hold.
    ∃ index committee,
      -- From Electra, the index is one of the committee bits (EIP-7549, consensus layer).
      (if electra : .pectra ≤ fork then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      -- Before Electra, it is the index of the attestation.
      else index = attestation.data.index) ∧
      -- The beacon committee at the slot of the attestation and that index is `committee`.
      getBeaconCommittee state attestation.data.slot index = .ok committee ∧
      -- The signer is a member of it.
      attester ∈ committee := by
  rcases getAttestingIndices_ok computed with rfl | ⟨active, shuffled, shuffleOk, computed⟩
  · simp at mem
  unfold attestingIndicesOf at computed
  split at computed
  · rename_i electra
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i listed listedOk
    cases computed
    -- Each attester of the walk sits in a committee of the list that the walk reads.
    have walk : ∀ {committees : List CommitteeIndex} {offset : Nat} {listed : List ValidatorIndex},
        committeesAttestersOf preset attestation.data.slot attestation.aggregationBits.bits
          (getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot))
          active shuffled committees offset = .ok listed →
        attester ∈ listed → ∃ index ∈ committees, ∃ committee,
          getBeaconCommittee state attestation.data.slot index = .ok committee ∧
          attester ∈ committee := by
      intro committees
      induction committees with
      | nil =>
        intro offset listed computed mem
        cases computed
        simp at mem
      | cons index rest ih =>
        intro offset listed computed mem
        simp only [committeesAttestersOf_cons_of_attesterShuffle shuffleOk, bind, Except.bind,
          pure, Except.pure] at computed
        split at computed
        · cases computed
        rename_i committee committeeOk
        split at computed
        · cases computed
        rename_i here hereOk
        split at computed
        · cases computed
        rename_i later laterOk
        cases computed
        rcases List.mem_append.mp mem with inHere | inLater
        · exact ⟨index, List.mem_cons_self, committee, committeeOk,
            mem_of_committeeAttesters hereOk inHere⟩
        · obtain ⟨other, named, committee, committeeOk, inCommittee⟩ := ih laterOk inLater
          exact ⟨other, List.mem_cons_of_mem _ named, committee, committeeOk, inCommittee⟩
    obtain ⟨index, named, committee, committeeOk, inCommittee⟩ :=
      walk listedOk (mem_sortedSet.mp mem)
    exact ⟨index, committee, by simpa [electra] using named, committeeOk, inCommittee⟩
  · rename_i electra
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i committee committeeOk
    split at computed
    · cases computed
    rename_i listed listedOk
    cases computed
    have readOk : getBeaconCommittee state attestation.data.slot attestation.data.index =
        .ok committee := by
      rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk, committeeOk]
    exact ⟨_, committee, by simp [electra], readOk,
      mem_of_committeeAttesters listedOk (mem_sortedSet.mp mem)⟩

/-- Each validator that an attestation shows as a signer is active in the epoch of its slot. -/
theorem mem_getActiveValidatorIndices_of_getAttestingIndices {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    attester ∈
      getActiveValidatorIndices state (computeEpochAtSlot preset attestation.data.slot) := by
  obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
  exact mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk inCommittee

/-- The validators that an attestation shows as signers increase strictly. -/
theorem getAttestingIndices_sorted {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters) :
    attesters.Pairwise (· < ·) := by
  rcases getAttestingIndices_ok computed with rfl | ⟨_, _, _, computed⟩
  · exact List.Pairwise.nil
  unfold attestingIndicesOf at computed
  split at computed <;>
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' (split at computed; · cases computed)
    cases computed
    exact sortedSet_sorted _

/-- With one bit per committee member, an attestation has no signer exactly when no bit is set. -/
theorem attestingIndicesOf_eq_nil_iff {attestation : Attestation preset fork} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    -- From Electra the committee bits name the one committee `index`, before it the data does.
    (named : if electra : .pectra ≤ fork then
        getCommitteeIndices (attestation.committeeBits electra) = [index]
      else attestation.data.index = index)
    -- That committee, cut from the shuffle, is `committee`.
    (read : beaconCommitteeOf preset attestation.data.slot index perSlot active shuffled =
      .ok committee)
    -- The attestation has one bit for each member of the committee.
    (sized : attestation.aggregationBits.bits.size = committee.size)
    -- The signers of the attestation are `attesters`.
    (computed : attestingIndicesOf attestation perSlot active shuffled = .ok attesters) :
    -- There are none exactly when no bit is set.
    attesters = [] ↔ attestation.aggregationBits.bits.any id = false := by
  -- The signers are the set of the attesters of the committee.
  have here : ∃ listed, committeeAttesters attestation.aggregationBits.bits 0 committee =
      .ok listed ∧ attesters = sortedSet listed := by
    unfold attestingIndicesOf at computed
    split at computed
    · rename_i electra
      simp only [electra, dite_true] at named
      simp only [named, committeesAttestersOf, read, bind, Except.bind, pure, Except.pure]
        at computed
      cases listedOk : committeeAttesters attestation.aggregationBits.bits 0 committee with
      | error e => simp [listedOk] at computed
      | ok listed => exact ⟨listed, rfl, by simpa [listedOk] using computed.symm⟩
    · rename_i electra
      simp only [electra, dite_false] at named
      simp only [named, read, bind, Except.bind, pure, Except.pure] at computed
      split at computed
      · cases computed
      rename_i listed listedOk
      exact ⟨listed, listedOk, (Except.ok.inj computed).symm⟩
  obtain ⟨listed, listedOk, rfl⟩ := here
  rw [sortedSet_eq_nil_iff, committeeAttesters_eq_nil_iff listedOk, Array.any_eq_false]
  -- Each seat of the committee is a position of the bits, and the reverse.
  constructor
  · intro unset seat below
    simpa [Array.getD, below] using unset seat (sized ▸ below)
  · intro unset seat below
    have inside : seat < attestation.aggregationBits.bits.size := sized ▸ below
    simpa [Array.getD, inside] using unset seat inside

/-- A state's attestation with a bit per member has no signer exactly when no bit is set. -/
theorem getAttestingIndices_eq_nil_iff {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    -- From Electra the committee bits name the one committee `index`, before it the data does.
    (named : if electra : .pectra ≤ fork then
        getCommitteeIndices (attestation.committeeBits electra) = [index]
      else attestation.data.index = index)
    -- That committee, read from the state, is `committee`.
    (read : getBeaconCommittee state attestation.data.slot index = .ok committee)
    -- The attestation has one bit for each member of the committee.
    (sized : attestation.aggregationBits.bits.size = committee.size)
    -- The signers of the attestation are `attesters`.
    (computed : getAttestingIndices state attestation = .ok attesters) :
    -- There are none exactly when no bit is set.
    attesters = [] ↔ attestation.aggregationBits.bits.any id = false := by
  cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) with
  | ok pair =>
    rw [getAttestingIndices_of_attesterShuffle shuffleOk] at computed
    rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk] at read
    exact attestingIndicesOf_eq_nil_iff named read sized computed
  | error fault =>
    -- A nonempty committee would read a shuffle with a value, so the committee is empty.
    have empty : committee.size = 0 := by
      rcases Nat.eq_zero_or_pos committee.size with zero | nonempty
      · exact zero
      · obtain ⟨_, _, ok⟩ := attesterShuffle_ok_of_getBeaconCommittee read nonempty
        rw [shuffleOk] at ok
        cases ok
    have noBit : attestation.aggregationBits.bits.any id = false := by
      rw [Array.any_eq_false]
      intro i inside
      omega
    refine ⟨fun _ => noBit, fun _ => ?_⟩
    rcases getAttestingIndices_ok computed with none | ⟨_, _, ok, _⟩
    · exact none
    · rw [shuffleOk] at ok
      cases ok

/-- The pass that drops repeats adds at most one index for each index it reads. -/
theorem length_foldl_keepNew_le (indices kept : List ValidatorIndex) :
    (indices.foldl keepNew kept).length ≤ kept.length + indices.length := by
  induction indices generalizing kept with
  | nil => simp
  | cons first rest ih =>
    have step : (keepNew kept first).length ≤ kept.length + 1 := by
      unfold keepNew
      split
      · split <;> simp
      · simp
    have := ih (keepNew kept first)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The set of a list has at most as many indices as the list. -/
theorem length_sortedSet_le (indices : List ValidatorIndex) :
    (sortedSet indices).length ≤ indices.length := by
  have := length_foldl_keepNew_le (indices.mergeSort (· ≤ ·)) []
  simpa [sortedSet, List.length_mergeSort] using this

/-- The attesters of a committee read one bit each, from an offset.

So they end before the last bit, and an empty committee has none, wherever its bits start. -/
theorem length_committeeAttesters {bits : Array Bool} {offset : Nat}
    {committee : Array ValidatorIndex} {attesters : List ValidatorIndex}
    (computed : committeeAttesters bits offset committee = .ok attesters) :
    attesters.length ≤ committee.size ∧
      (0 < committee.size → offset + committee.size ≤ bits.size) := by
  obtain ⟨reach, rfl⟩ := committeeAttesters_eq_ok_iff.mp computed
  exact ⟨Nat.le_trans (List.length_filterMap_le _ _) (by simp), reach⟩

/-- From Electra: the attesters of a list of committees end before the last bit. -/
theorem length_committeesAttestersOf {slot : Slot} {bits : Array Bool} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {committees : List CommitteeIndex} {offset : Nat} {attesters : List ValidatorIndex}
    (computed : committeesAttestersOf preset slot bits perSlot active shuffled committees offset =
      .ok attesters) :
    offset + attesters.length ≤ max offset bits.size := by
  induction committees generalizing offset attesters with
  | nil =>
    cases computed
    simp only [List.length_nil, Nat.add_zero]
    omega
  | cons index rest ih =>
    simp only [committeesAttestersOf, bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i committee _
    split at computed
    · cases computed
    rename_i here hereOk
    split at computed
    · cases computed
    rename_i later laterOk
    cases computed
    obtain ⟨hereLe, reach⟩ := length_committeeAttesters hereOk
    have second := ih laterOk
    simp only [List.length_append]
    -- An empty committee moves no offset; a nonempty one ends before the last bit.
    by_cases empty : committee.size = 0
    · simp only [empty, Nat.add_zero] at second
      omega
    · have := reach (Nat.pos_of_ne_zero empty)
      omega

/-- The validators that an attestation shows as signers are at most its bits. -/
theorem length_getAttestingIndices_le {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters) :
    attesters.length ≤ attestation.aggregationBits.bits.size := by
  rcases getAttestingIndices_ok computed with rfl | ⟨_, _, _, computed⟩
  · exact Nat.zero_le _
  unfold attestingIndicesOf at computed
  split at computed
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i listed listedOk
    cases computed
    have := length_committeesAttestersOf listedOk
    have := length_sortedSet_le listed
    omega
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i committee _ _ listed listedOk
    cases computed
    obtain ⟨short, reach⟩ := length_committeeAttesters listedOk
    have := length_sortedSet_le listed
    by_cases empty : committee.size = 0
    · omega
    · have := reach (Nat.pos_of_ne_zero empty)
      omega

/-- The check of the limit on an indexed attestation never fails.

The signers are at most the bits, and the bits are at most the limit.

So the indexed form fails exactly when the signers do, with the same error. -/
theorem getIndexedAttestation_eq_error_iff {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {error : AccessorError} :
    getIndexedAttestation state attestation = .error error ↔
      getAttestingIndices state attestation = .error error := by
  simp only [getIndexedAttestation, indexedAttestationOf, bind, Except.bind]
  split
  · rename_i failure
    simp [failure]
  · rename_i attesters attestersOk
    simp only [attestersOk, reduceCtorEq, iff_false]
    split
    · simp [pure, Except.pure]
    · rename_i over
      exact absurd (Nat.le_trans (length_getAttestingIndices_le attestersOk)
        attestation.aggregationBits.size_le_limit) over

/-- The signers of an indexed attestation that has a value are the signers of the attestation. -/
theorem getAttestingIndices_of_getIndexedAttestation {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (computed : getIndexedAttestation state attestation = .ok indexed) :
    ∃ attesters, getAttestingIndices state attestation = .ok attesters ∧
      indexed.attestingIndices.data = attesters.toArray := by
  simp only [getIndexedAttestation, indexedAttestationOf, bind, Except.bind] at computed
  split at computed
  · cases computed
  rename_i attesters attestersOk
  split at computed
  · cases computed
    exact ⟨attesters, attestersOk, rfl⟩
  · cases computed

/-- The indices of an indexed attestation increase strictly, as its validity check asks. -/
theorem getIndexedAttestation_sorted {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (computed : getIndexedAttestation state attestation = .ok indexed) :
    indexed.attestingIndices.data.toList.Pairwise (· < ·) := by
  obtain ⟨attesters, attestersOk, data⟩ := getAttestingIndices_of_getIndexedAttestation computed
  rw [data]
  exact getAttestingIndices_sorted attestersOk

/-- When the signers of an attestation have a value, its indexed form lists them in order. -/
theorem getIndexedAttestation_of_getAttestingIndices {state : BeaconState preset fork}
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters) :
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      indexed.attestingIndices.data = attesters.toArray ∧ indexed.data = attestation.data ∧
      indexed.signature = attestation.signature := by
  simp only [getIndexedAttestation, indexedAttestationOf, bind, Except.bind, computed]
  split
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rename_i over
    exact absurd (Nat.le_trans (length_getAttestingIndices_le computed)
      attestation.aggregationBits.size_le_limit) over

/-- A position outside the candidates stops the search before it reads the registry. -/
theorem proposerSearch_eq_error_of_size_le
    {validators : Array Validator} {indices : Array ValidatorIndex} {order : Nat → Nat}
    {seed : Bytes32} {i : Nat}
    -- The order gives a position at or beyond the end of the candidates.
    (outside : indices.size ≤ order (i % indices.size)) :
    -- Below `2^64`, the error reports the position and the count; at or above, it is an overflow.
    proposerSearch preset fork validators indices order seed i =
      .error (if order (i % indices.size) < 2 ^ 64 then
        .shuffle (.indexOutOfRange (order (i % indices.size)).toUInt64 indices.size.toUInt64)
      else .arith .overflow) := by
  rw [proposerSearch]
  -- The equation keeps the `let` of the position as a `have`, so `dsimp only` substitutes it.
  dsimp only
  rw [Array.getElem?_eq_none outside]
  rfl

/-- Every successful search returns a supplied candidate, for any order. -/
theorem mem_of_proposerSearch
    {validators : Array Validator} {indices : Array ValidatorIndex} {order : Nat → Nat}
    {seed : Bytes32} {i : Nat} {proposer : ValidatorIndex}
    (found : proposerSearch preset fork validators indices order seed i = .ok proposer) :
    proposer ∈ indices := by
  -- Each step either returns its candidate or moves closer to the end of the counter.
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing i with
  | _ left ih =>
    unfold proposerSearch at found
    dsimp only at found
    -- A position outside the candidates is an error, never a success.
    cases read : indices[order (i % indices.size)]? with
    | none => simp only [read] at found; cases found
    | some candidate =>
    simp only [read, bind, Except.bind, pure, Except.pure] at found
    split at found
    · split at found
      · cases found
      split at found
      · cases found
        exact Array.mem_of_getElem? read
      split at found
      · exact ih (2 ^ 64 - (i + 1)) (by omega) found rfl
      · cases found
    · cases found

/-- A proposer is one of the indices it is drawn from. -/
theorem mem_of_computeProposerIndex {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {seed : Bytes32} {proposer : ValidatorIndex}
    (computed : computeProposerIndex state indices seed = .ok proposer) :
    proposer ∈ indices := by
  unfold computeProposerIndex at computed
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
  by_cases fits : indices.size < 2 ^ 64
  · by_cases large : preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size
    · simp only [empty, fits, large, ↓reduceIte] at computed
      simp [large.1, bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at computed
    by_cases many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat
    · simp [empty, fits, large, many, bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at computed
    simp only [empty, fits, large, many, ↓reduceIte] at computed
    exact mem_of_proposerSearch computed
  · simp [empty, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed

/-- Two orders that agree on the positions below the number of indices give one proposer search.

The search reads the order only at a candidate number modulo that number. -/
theorem proposerSearch_congr {preset : Preset} {fork : Base.Fork}
    {validators : Array Validator} {indices : Array ValidatorIndex} {first second : Nat → Nat}
    {seed : Bytes32} (nonempty : 0 < indices.size)
    (agree : ∀ place < indices.size, first place = second place) :
    ∀ {i : Nat}, proposerSearch preset fork validators indices first seed i =
      proposerSearch preset fork validators indices second seed i := by
  intro i
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing i with
  | _ left ih =>
    unfold proposerSearch
    simp only [agree _ (Nat.mod_lt i nonempty), bind, Except.bind]
    repeat' split
    all_goals first
      | rfl
      | exact ih _ (by omega) rfl

/-- The proposer draw returns what a walk over the full shuffle of its indices returns. -/
theorem computeProposerIndex_eq (state : BeaconState preset fork) (indices : Array ValidatorIndex)
    (seed : Bytes32) :
    -- Each position the draw shuffles alone lands where the full shuffle puts it, errors included.
    computeProposerIndex state indices seed = (do
      -- With no index, the draw fails with no candidate.
      if indices.size = 0 then throw .noCandidates
      -- A count of `2 ^ 64` or more is an overflow.
      unless indices.size < 2 ^ 64 do throw (.arith .overflow)
      -- The full shuffle of the positions of the indices with the seed, or its error.
      let shuffled ←
        (computeShuffledPermutation preset indices.size.toUInt64 seed).mapError .shuffle
      -- The weighted walk from the first candidate, in the order of the full shuffle.
      proposerSearch preset fork state.validators.data indices
        (fun place => (shuffled.getD place 0).toNat) seed 0) := by
  unfold computeProposerIndex
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]
  by_cases fits : indices.size < 2 ^ 64
  · have sizeEq : indices.size.toUInt64.toNat = indices.size := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    by_cases large : preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size
    · rw [computeShuffledPermutation_countTooLarge large.1 (by rw [sizeEq]; exact large.2)]
      simp only [empty, fits, large, ↓reduceIte]
      simp [large.1, Except.mapError, bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw]
    -- The count passes the check of the shuffle, which runs it only with a round.
    have small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size.toUInt64.toNat ≤ 2 ^ 40 := by
      rw [sizeEq]
      by_cases none : preset.SHUFFLE_ROUND_COUNT = 0
      · exact .inl none
      · exact .inr (Nat.le_of_not_lt fun more => large ⟨none, more⟩)
    by_cases many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat
    · rw [computeShuffledPermutation_eq_roundCountTooLarge_iff.mpr ⟨small.resolve_left
        (fun none => by simp [none] at many), many⟩]
      simp [empty, fits, large, many, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExcept.throw, MonadExceptOf.throw]
    simp only [empty, fits, large, many, ↓reduceIte,
      computeShuffledPermutation_eq small (Nat.le_of_not_lt many), sizeEq, Except.mapError, bind,
      Except.bind]
    -- Both read the shuffled position of each candidate.
    refine proposerSearch_congr (Nat.pos_of_ne_zero empty) fun place lt => ?_
    change Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size place = _
    rw [Array.getD_eq_getD_getElem?, Shuffle.shuffledPositions_getElem lt, Option.getD_some,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Shuffle.shuffledIndex_lt lt) fits)]
  · simp [empty, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw]

/-- A proposer search in an order equals the search in turn over its candidates so reordered.

The search reads the order only at a candidate number modulo the number of candidates. -/
theorem proposerSearch_reorder {validators : Array Validator}
    {indices permuted : Array ValidatorIndex} {order : Nat → Nat} {seed : Bytes32}
    -- There is at least one candidate.
    (nonempty : 0 < indices.size)
    -- The reordered candidates are as many as the candidates.
    (permutedSize : permuted.size = indices.size)
    -- At each place, the reordered candidate is the candidate at its position.
    (permutedAt : ∀ place < indices.size, permuted[place]? = indices[order place]?) :
    -- From any candidate number, both searches return the same, errors included.
    ∀ {i : Nat}, proposerSearch preset fork validators indices order seed i =
      proposerSearch preset fork validators permuted id seed i := by
  intro i
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing i with
  | _ left ih =>
    have place := Nat.mod_lt i nonempty
    -- The position of the place holds a candidate, as the reordered one exists.
    have inside : order (i % indices.size) < indices.size := by
      have read := permutedAt _ place
      rw [Array.getElem?_eq_getElem (permutedSize ▸ place)] at read
      exact (Array.getElem?_eq_some_iff.mp read.symm).1
    have read := (permutedAt _ place).trans (Array.getElem?_eq_getElem inside)
    conv => lhs; rw [proposerSearch]
    conv => rhs; rw [proposerSearch]
    simp only [id, permutedSize, read, Array.getElem?_eq_getElem inside, bind, Except.bind]
    repeat' split
    all_goals first
      | rfl
      | exact ih (2 ^ 64 - (i + 1)) (by omega) rfl

/-- The proposer draw is the search in turn over its candidates shuffled once, errors included.

Candidate `i` of the draw is the index at the shuffled position of `i mod n`.

That is entry `i mod n` of the candidates in shuffled order. -/
theorem computeProposerIndex_eq_preshuffled (state : BeaconState preset fork)
    (indices : Array ValidatorIndex) (seed : Bytes32) :
    -- The draw returns what the search in turn over the shuffled candidates returns.
    computeProposerIndex state indices seed = (do
      -- With no index, the draw fails with no candidate.
      if indices.size = 0 then throw .noCandidates
      -- A count of `2 ^ 64` or more is an overflow.
      unless indices.size < 2 ^ 64 do throw (.arith .overflow)
      -- The full shuffle of the positions of the indices with the seed, or its error.
      let shuffled ←
        (computeShuffledPermutation preset indices.size.toUInt64 seed).mapError .shuffle
      -- The weighted walk from the first candidate, in turn over the shuffled candidates.
      proposerSearch preset fork state.validators.data
        ((List.range indices.size).map fun place =>
          indices.getD (shuffled.getD place 0).toNat 0).toArray id seed 0) := by
  rw [computeProposerIndex_eq]
  by_cases empty : indices.size = 0
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw]
  by_cases large : ¬ indices.size < 2 ^ 64
  · simp [empty, large, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw]
  have fits : indices.size < 2 ^ 64 := Classical.not_not.mp large
  simp only [empty, fits, ↓reduceIte]
  cases shuffleOk : computeShuffledPermutation preset indices.size.toUInt64 seed with
  | error e => simp only [Except.mapError, bind, Except.bind]
  | ok shuffled =>
    simp only [Except.mapError, bind, Except.bind]
    obtain ⟨-, -, shuffledEq⟩ := computeShuffledPermutation_ok shuffleOk
    rw [Base.Uint64.toNat_toUInt64 fits] at shuffledEq
    have bounded : Shuffle.InBounds indices.size shuffled :=
      shuffledEq ▸ Shuffle.shuffledPositions_inBounds _ _ _
    refine proposerSearch_reorder (Nat.pos_of_ne_zero empty) (by simp) fun place lt => ?_
    obtain ⟨position, found, below⟩ := bounded place lt
    simp [Array.getD_eq_getD_getElem?, found, lt, below]

/-- Before Fulu, the proposer of a slot is active in the epoch of the state. -/
theorem mem_getActiveValidatorIndices_of_getBeaconProposerIndex
    {state : BeaconState preset fork} (beforeFulu : ¬.fusaka ≤ fork)
    {proposer : ValidatorIndex} (computed : getBeaconProposerIndex state = .ok proposer) :
    proposer ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  simp only [getBeaconProposerIndex, beforeFulu, ↓reduceDIte, bind, Except.bind] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  have same := getActiveValidatorIndicesChecked_ok (show
    getActiveValidatorIndicesChecked state (getCurrentEpoch state) = .ok _ from by assumption)
  subst same
  simpa using mem_of_computeProposerIndex computed

/-- A domain always has a value. -/
theorem getDomain_total (config : Config) (state : BeaconState preset fork)
    (domainType : DomainType) (epoch : Option Epoch) :
    ∃ domain, getDomain config state domainType epoch = .ok domain := by
  unfold getDomain
  obtain ⟨domain, computed⟩ := computeDomain_total config domainType
    (state.forkVersions.versionAt (epoch.getD (getCurrentEpoch state)))
    state.genesisValidatorsRoot
  exact ⟨domain, by simp only [computed]; rfl⟩

/-- A write to a circular buffer of nonzero length replaces the entry at position `i mod n`. -/
theorem writeCircular_of_ne_zero {α : Type} {n : UInt64} (buffer : Vector α n.toNat)
    (i : UInt64) (value : α) (nonzero : n ≠ 0) :
    writeCircular buffer i value =
      .ok (buffer.set (i % n).toNat value (toNat_mod_lt nonzero)) := by
  simp [writeCircular, nonzero]

/-- A write to a circular buffer of length zero is a division-by-zero error. -/
theorem writeCircular_zero {α : Type} (buffer : Vector α (0 : UInt64).toNat) (i : UInt64)
    (value : α) : writeCircular buffer i value = .error (.arith .divisionByZero) := by
  simp [writeCircular]

/-- A write to a circular buffer holds its value at position `i mod n`. -/
theorem getElem?_writeCircular {α : Type} {n : UInt64} {buffer written : Vector α n.toNat}
    {i : UInt64} {value : α} (computed : writeCircular buffer i value = .ok written) :
    written[(i % n).toNat]? = some value := by
  unfold writeCircular at computed
  split at computed
  · cases computed
  · cases computed
    simp

/-- A write to a circular buffer is read back at the position it wrote. -/
theorem readCircular_writeCircular {α : Type} {n : UInt64} {buffer written : Vector α n.toNat}
    {i : UInt64} {value : α} (computed : writeCircular buffer i value = .ok written) :
    readCircular written i = .ok value := by
  unfold writeCircular at computed
  split at computed
  · cases computed
  · next nonzero =>
    cases computed
    simp [readCircular, nonzero]

/-- A write to a circular buffer leaves the entry at every other position unchanged. -/
theorem readCircular_writeCircular_of_ne {α : Type} {n : UInt64}
    {buffer written : Vector α n.toNat} {i j : UInt64} {value : α}
    (computed : writeCircular buffer i value = .ok written) (other : i % n ≠ j % n) :
    readCircular written j = readCircular buffer j := by
  unfold writeCircular at computed
  split at computed
  · cases computed
  · next nonzero =>
    cases computed
    have differ : i.toNat % n.toNat ≠ j.toNat % n.toNat := by
      rw [← UInt64.toNat_mod, ← UInt64.toNat_mod]
      exact fun same => other (UInt64.toNat_inj.mp same)
    simp [readCircular, nonzero, differ]

/-- A write to a circular buffer sets the entry at its position and keeps every other entry. -/
theorem getElem?_writeCircular_eq_ite {α : Type} {n : UInt64}
    {buffer written : Vector α n.toNat} {i j : UInt64} {value : α}
    (computed : writeCircular buffer i value = .ok written) :
    written[(j % n).toNat]? = if i % n = j % n then some value else buffer[(j % n).toNat]? := by
  unfold writeCircular at computed
  split at computed
  · cases computed
  · cases computed
    split
    · next same => simp [same]
    · next other =>
      have differ : i.toNat % n.toNat ≠ j.toNat % n.toNat := by
        rw [← UInt64.toNat_mod, ← UInt64.toNat_mod]
        exact fun same => other (UInt64.toNat_inj.mp same)
      simp [differ]

/-- A write to a circular buffer that keeps its tree writes its elements as a plain buffer. -/
theorem writeCircularRooted_elements {α : Type} [SszType α] {n : UInt64}
    (buffer : RootedVector α n.toNat) (i : UInt64) (value : α) :
    RootedVector.elements <$> writeCircularRooted buffer i value
      = writeCircular buffer.elements i value := by
  unfold writeCircularRooted writeCircular
  split <;> rfl

/-- A write to a circular buffer of nonzero length that keeps its tree replaces entry `i mod n`. -/
theorem writeCircularRooted_of_ne_zero {α : Type} [SszType α] {n : UInt64}
    (buffer : RootedVector α n.toNat) (i : UInt64) (value : α) (nonzero : n ≠ 0) :
    writeCircularRooted buffer i value =
      .ok (buffer.set (i % n).toNat value (toNat_mod_lt nonzero)) := by
  simp [writeCircularRooted, nonzero]

/-- A write to a circular buffer of length zero that keeps its tree is a division-by-zero error. -/
theorem writeCircularRooted_of_eq_zero {α : Type} [SszType α] {n : UInt64}
    (buffer : RootedVector α n.toNat) (i : UInt64) (value : α) (zero : n = 0) :
    writeCircularRooted buffer i value = .error (.arith .divisionByZero) := by
  simp [writeCircularRooted, zero]

/-- A read of a circular buffer returns the entry at `i mod n`, which a buffer of length 0 lacks. -/
theorem readCircular_ok_iff {α : Type} {n : UInt64} {buffer : Vector α n.toNat} {i : UInt64}
    {value : α} : readCircular buffer i = .ok value ↔ buffer[(i % n).toNat]? = some value := by
  unfold readCircular
  split
  · rename_i zero
    subst zero
    simp
  · rename_i nonzero
    rw [Except.ok.injEq, Vector.getElem?_eq_getElem (toNat_mod_lt nonzero), Option.some.injEq]

/-- A read of a circular buffer of positive length succeeds. -/
theorem readCircular_total {α : Type} {n : UInt64} [NeZero n.toNat] (buffer : Vector α n.toNat)
    (i : UInt64) : ∃ value, readCircular buffer i = .ok value :=
  ⟨_, by rw [readCircular, dite_eq_right ne_zero_of_neZero_toNat]⟩

/-- A write to a circular buffer of positive length succeeds. -/
theorem writeCircular_total {α : Type} {n : UInt64} [NeZero n.toNat] (buffer : Vector α n.toNat)
    (i : UInt64) (value : α) : ∃ written, writeCircular buffer i value = .ok written :=
  ⟨_, writeCircular_of_ne_zero buffer i value ne_zero_of_neZero_toNat⟩

/-- A write to a circular buffer of positive length that keeps its tree succeeds. -/
theorem writeCircularRooted_total {α : Type} [SszType α] {n : UInt64} [NeZero n.toNat]
    (buffer : RootedVector α n.toNat) (i : UInt64) (value : α) :
    ∃ written, writeCircularRooted buffer i value = .ok written := by
  simp [writeCircularRooted, ne_zero_of_neZero_toNat (n := n)]

/-- A read of a block root is before the slot of the state, and reads the buffer of roots. -/
theorem getBlockRootAtSlot_read {state : BeaconState preset fork} {slot : Slot} {root : Root}
    (computed : getBlockRootAtSlot state slot = .ok root) :
    slot < state.slot ∧ readCircular state.blockRoots.elements slot = .ok root := by
  unfold getBlockRootAtSlot at computed
  by_cases lt : slot < state.slot
  · simp only [lt, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · exact ⟨lt, computed⟩
    · cases computed
  · simp only [lt, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, thrown, _⟩ := computed
    cases thrown

/-- A read of the root of an epoch is a read of the root at the first slot of the epoch. -/
theorem getBlockRoot_ok_iff {state : BeaconState preset fork} {epoch : Epoch} {root : Root} :
    getBlockRoot state epoch = .ok root ↔ ∃ start,
      computeStartSlotAtEpoch preset epoch = .ok start ∧
        getBlockRootAtSlot state start = .ok root := by
  unfold getBlockRoot
  simp only [bind_ok_iff, liftArith, mapError_ok_iff]

/-- A read of the root of an epoch reads a slot before the slot of the state. -/
theorem getBlockRoot_start_lt {state : BeaconState preset fork} {epoch : Epoch} {root : Root}
    (computed : getBlockRoot state epoch = .ok root) :
    epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < state.slot.toNat := by
  obtain ⟨start, startOk, read⟩ := getBlockRoot_ok_iff.mp computed
  rw [← (mulChecked_ok_iff.mp startOk).2]
  exact UInt64.lt_iff_toNat_lt.mp (getBlockRootAtSlot_read read).1

/-- A read of a recorded root succeeds exactly when the slot is recent and its bound fits.

The read of the buffer must then succeed too. -/
theorem getBlockRootAtSlot_ok_iff {state : BeaconState preset fork}
    {slot : Slot} {root : Root} :
    getBlockRootAtSlot state slot = .ok root ↔ slot.toNat < state.slot.toNat ∧
      slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 ∧
      state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ∧
      readCircular state.blockRoots.elements slot = .ok root := by
  unfold getBlockRootAtSlot
  by_cases lt : slot < state.slot
  · simp only [lt, ↓reduceIte, bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff]
    have lt' := UInt64.lt_iff_toNat_lt.mp lt
    constructor
    · rintro ⟨bound, ⟨fits, boundEq⟩, rest⟩
      by_cases within : state.slot ≤ bound
      · simp only [within, ↓reduceIte] at rest
        exact ⟨lt', fits, boundEq ▸ UInt64.le_iff_toNat_le.mp within, rest⟩
      · simp only [within, ↓reduceIte, bind_ok_iff] at rest
        obtain ⟨_, thrown, _⟩ := rest
        cases thrown
    · rintro ⟨-, fits, within, rest⟩
      have sum : (slot + preset.SLOTS_PER_HISTORICAL_ROOT).toNat =
          slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
      refine ⟨slot + preset.SLOTS_PER_HISTORICAL_ROOT, ⟨fits, sum⟩, ?_⟩
      simp only [UInt64.le_iff_toNat_le.mpr (sum ▸ within), ↓reduceIte]
      exact rest
  · have lt' : ¬slot.toNat < state.slot.toNat := fun lt' => lt (UInt64.lt_iff_toNat_lt.mpr lt')
    simp only [lt, lt', ↓reduceIte, false_and, iff_false]
    intro computed
    rw [bind_ok_iff] at computed
    obtain ⟨_, thrown, _⟩ := computed
    cases thrown

/-- A read of the root of an epoch reads a slot within the buffer of roots of the state. -/
theorem getBlockRoot_le_window {state : BeaconState preset fork} {epoch : Epoch} {root : Root}
    (computed : getBlockRoot state epoch = .ok root) :
    state.slot.toNat ≤
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
  obtain ⟨start, startOk, read⟩ := getBlockRoot_ok_iff.mp computed
  rw [← (mulChecked_ok_iff.mp startOk).2]
  exact (getBlockRootAtSlot_ok_iff.mp read).2.2.1

/-- A read of a recorded root fails only for a slot out of range.

It needs the slot of the state plus the length of the buffer of roots to be at most `2^64`. -/
theorem getBlockRootAtSlot_error {state : BeaconState preset fork} {slot : Slot}
    {fault : AccessorError}
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    (failed : getBlockRootAtSlot state slot = .error fault) :
    fault = .slotOutOfRange slot state.slot := by
  unfold getBlockRootAtSlot at failed
  by_cases before : slot < state.slot
  · -- The bound of a slot before the state fits, so only the range checks can fail.
    have bound : Uint64.addChecked slot preset.SLOTS_PER_HISTORICAL_ROOT =
        .ok (slot + preset.SLOTS_PER_HISTORICAL_ROOT) :=
      Uint64.addChecked_of_lt (by have := UInt64.lt_iff_toNat_lt.mp before; omega)
    by_cases within : state.slot ≤ slot + preset.SLOTS_PER_HISTORICAL_ROOT
    · have nonzero : preset.SLOTS_PER_HISTORICAL_ROOT ≠ 0 := by
        intro zero
        rw [zero, UInt64.add_zero] at within
        exact absurd before (UInt64.not_lt.mpr within)
      simp [before, liftArith, bound, within, readCircular, nonzero, Except.mapError, bind,
        Except.bind] at failed
    · simp [before, liftArith, bound, within, throw, throwThe, MonadExceptOf.throw,
        Except.mapError, bind, Except.bind] at failed
      exact failed.symm
  · simp [before, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at failed
    exact failed.symm

/-- A read of a recorded root succeeds when the slot is recent and its bound does not overflow.

The buffer of roots must not be empty. -/
theorem getBlockRootAtSlot_exists {state : BeaconState preset fork}
    {slot : Slot} (before : slot.toNat < state.slot.toNat)
    (fits : slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (within : state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∃ root, getBlockRootAtSlot state slot = .ok root := by
  have : NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat := ⟨Nat.pos_iff_ne_zero.mp nonempty⟩
  obtain ⟨root, read⟩ := readCircular_total state.blockRoots.elements slot
  exact ⟨root, getBlockRootAtSlot_ok_iff.mpr ⟨before, fits, within, read⟩⟩

/-- A read of the root of an epoch succeeds when the first slot of the epoch is recent.

The bound of that slot must not overflow. -/
theorem getBlockRoot_exists {state : BeaconState preset fork} {epoch : Epoch}
    (before : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < state.slot.toNat)
    (fits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat <
      2 ^ 64)
    (within : state.slot.toNat ≤
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    ∃ root, getBlockRoot state epoch = .ok root := by
  obtain ⟨start, startEq⟩ := exists_toNat_eq
    (n := epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) (by omega)
  have startOk : computeStartSlotAtEpoch preset epoch = .ok start :=
    mulChecked_ok_iff.mpr ⟨by omega, startEq⟩
  obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := start)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨root, getBlockRoot_ok_iff.mpr ⟨start, startOk, read⟩⟩

/-- A read of a recorded root succeeds at each slot between two slots where it succeeds. -/
theorem getBlockRootAtSlot_between {state : BeaconState preset fork}
    {low middle high : Slot} {lowRoot highRoot : Root}
    (lowRead : getBlockRootAtSlot state low = .ok lowRoot)
    (highRead : getBlockRootAtSlot state high = .ok highRoot)
    (above : low.toNat ≤ middle.toNat) (below : middle.toNat ≤ high.toNat) :
    ∃ root, getBlockRootAtSlot state middle = .ok root := by
  obtain ⟨-, -, lowWithin, -⟩ := getBlockRootAtSlot_ok_iff.mp lowRead
  obtain ⟨highLt, highFits, -, highBuffer⟩ := getBlockRootAtSlot_ok_iff.mp highRead
  unfold readCircular at highBuffer
  split at highBuffer
  · cases highBuffer
  rename_i nonzero
  exact getBlockRootAtSlot_exists (by omega) (by omega) (by omega)
    (Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero)))

/-- Two states with the same slot and buffer of roots read the same root at each slot. -/
theorem getBlockRootAtSlot_congr {post : Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} (slot : other.slot = state.slot)
    (roots : other.blockRoots = state.blockRoots) (index : Slot) :
    getBlockRootAtSlot other index = getBlockRootAtSlot state index := by
  simp only [getBlockRootAtSlot, slot, roots]

/-- The proposer search reads only the effective balances of the validators it draws. -/
theorem proposerSearch_congr_validators {fork : Fork} {first second : Array Validator}
    {indices : Array ValidatorIndex} {order : Nat → Nat} {seed : Bytes32}
    (inside : ∀ index ∈ indices, index.toNat < first.size)
    (agree : ∀ j < first.size, (first[j]?).map (·.effectiveBalance) =
      (second[j]?).map (·.effectiveBalance)) :
    ∀ {i : Nat}, proposerSearch preset fork first indices order seed i =
      proposerSearch preset fork second indices order seed i := by
  intro i
  obtain ⟨left, leftEq⟩ : ∃ left, left = 2 ^ 64 - i := ⟨_, rfl⟩
  induction left using Nat.strongRecOn generalizing i with
  | _ left ih =>
    unfold proposerSearch
    -- A missing candidate gives the same error for both registries.
    dsimp only
    cases read : indices[order (i % indices.size)]? with
    | none => rfl
    | some candidate =>
    have same := agree _ (inside candidate (Array.mem_of_getElem? read))
    cases hf : first[candidate.toNat]? <;> cases hs : second[candidate.toNat]? <;>
      simp only [hf, hs, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at same
    · simp only [hf, hs]
    · simp only [hf, hs, same]
      by_cases next : i + 1 < 2 ^ 64
      · rw [ih (2 ^ 64 - (i + 1)) (by omega) rfl]
      · have far : ¬ i + 1 < 18446744073709551616 := by omega
        simp only [far, dite_false]

/-- Two states of one fork read the same proposer of the slot, or fail with the same error. -/
theorem getBeaconProposerIndex_congr_of_seed {fork : Fork} {s w : BeaconState preset fork}
    -- The theorem takes an equal slot.
    (slot : w.slot = s.slot)
    -- From Fusaka, it takes equal proposer lookahead vectors.
    (lookahead : ∀ fulu : .fusaka ≤ fork, w.proposerLookahead fulu = s.proposerLookahead fulu)
    -- Before Fusaka, it takes an equal seed of the current epoch of `s` with the proposer domain.
    (seed : fork < .fusaka → getSeed w (getCurrentEpoch s) DOMAIN_BEACON_PROPOSER =
      getSeed s (getCurrentEpoch s) DOMAIN_BEACON_PROPOSER)
    -- Before Fusaka, it also takes equal checked active indices of that epoch.
    (active : fork < .fusaka → getActiveValidatorIndicesChecked w (getCurrentEpoch s) =
      getActiveValidatorIndicesChecked s (getCurrentEpoch s))
    -- Before Fusaka, it takes equal effective balances at every position of the registry of `s`.
    (effective : fork < .fusaka → ∀ j < s.validators.data.size,
      (s.validators.data[j]?).map (·.effectiveBalance) =
        (w.validators.data[j]?).map (·.effectiveBalance)) :
    -- The proposer reads of `w` and `s` give the same result.
    getBeaconProposerIndex w = getBeaconProposerIndex s := by
  have epoch : getCurrentEpoch w = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  unfold getBeaconProposerIndex
  split
  · rename_i fulu
    simp only [slot, lookahead fulu]
  · rename_i notFulu
    have early : fork < .fusaka := Nat.lt_of_not_le notFulu
    dsimp only
    rw [epoch, seed early, active early, slot]
    cases checked : getActiveValidatorIndicesChecked s (getCurrentEpoch s) with
    | error => simp only [bind, Except.bind]
    | ok indices =>
      simp only [bind, Except.bind]
      cases getSeed s (getCurrentEpoch s) DOMAIN_BEACON_PROPOSER with
      | error => simp only
      | ok mix =>
        simp only
        unfold computeProposerIndex
        by_cases empty : indices.toArray.size = 0
        · simp [empty, bind, Except.bind, throw, throwThe, MonadExcept.throw,
            MonadExceptOf.throw]
        have inside : ∀ index ∈ indices.toArray, index.toNat < s.validators.data.size := by
          intro index member
          obtain ⟨v, found, _⟩ :=
            (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (by simpa using member)
          exact (Array.getElem?_eq_some_iff.mp found).1
        simp only [empty, ↓reduceIte]
        rw [proposerSearch_congr_validators inside (effective early)]

/-- The proposer of a slot reads the slot, the RANDAO mixes and the proposer lookahead. -/
theorem getBeaconProposerIndex_congr {fork : Fork} {s w : BeaconState preset fork}
    -- The two states have the same slot.
    (slot : w.slot = s.slot)
    -- They have the same RANDAO mixes.
    (mixes : w.randaoMixes = s.randaoMixes)
    -- From Fulu, they have the same proposer lookahead (EIP-7917).
    (lookahead : ∀ fulu : .fusaka ≤ fork, w.proposerLookahead fulu = s.proposerLookahead fulu)
    -- The checked read of the validators active in the current epoch of `s` agrees in both.
    (active : getActiveValidatorIndicesChecked w (getCurrentEpoch s) =
      getActiveValidatorIndicesChecked s (getCurrentEpoch s))
    -- Each position of the registry of `s` holds the same effective balance in `w`.
    (effective : ∀ j < s.validators.data.size, (s.validators.data[j]?).map (·.effectiveBalance) =
      (w.validators.data[j]?).map (·.effectiveBalance)) :
    -- The two states have the same proposer.
    getBeaconProposerIndex w = getBeaconProposerIndex s :=
  getBeaconProposerIndex_congr_of_seed slot lookahead
    (fun _ => by unfold getSeed getRandaoMix; rw [mixes]) (fun _ => active) (fun _ => effective)

end EthLib.Consensus
