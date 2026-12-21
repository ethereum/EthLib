module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.FilterM
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Consensus.Proofs.Preset
public import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the arithmetic and the updates of the fast confirmation rule

The arithmetic covers the sums of weights, the committees of a range of slots and the adversary.

The updates cover the tracked heads and checkpoints, a restart and the execution blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- A sum over no items is zero. -/
theorem sumGwei_nil {α : Type} {weight : α → Except ForkChoiceError Gwei} :
    sumGwei [] weight = .ok 0 := by
  simp [sumGwei, bind, Except.bind, pure, Except.pure]

/-- The fold of a sum succeeds exactly when each weight does, and adds them to its start. -/
private theorem foldlM_sumGwei_ok_iff {α : Type} {weight : α → Except ForkChoiceError Gwei} :
    ∀ {items : List α} {start sum : Nat},
      items.foldlM (fun sum item => return sum + (← weight item).toNat) start = .ok sum ↔
        ∃ weights : List Gwei, items.mapM weight = .ok weights ∧
          sum = start + (weights.map UInt64.toNat).sum
  | [], start, sum => by
    simp [pure, Except.pure, eq_comm]
  | first :: rest, start, sum => by
    simp only [List.foldlM_cons, bind_ok_iff, pure, Except.pure, Except.ok.injEq, mapM_cons_ok]
    constructor
    · rintro ⟨_, ⟨value, valueOk, rfl⟩, folded⟩
      obtain ⟨weights, weightsOk, rfl⟩ := foldlM_sumGwei_ok_iff.mp folded
      exact ⟨value :: weights, ⟨value, weights, valueOk, weightsOk, rfl⟩, by simp; omega⟩
    · rintro ⟨_, ⟨value, weights, valueOk, weightsOk, rfl⟩, rfl⟩
      exact ⟨_, ⟨value, valueOk, rfl⟩,
        foldlM_sumGwei_ok_iff.mpr ⟨weights, weightsOk, by simp; omega⟩⟩

/-- A sum of weights is computed exactly when each weight is computed, in order.

The sum of the weights is then the total, so it fits in 64 bits. -/
theorem sumGwei_eq_ok_iff {α : Type} {items : List α} {weight : α → Except ForkChoiceError Gwei}
    {total : Gwei} :
    sumGwei items weight = .ok total ↔ ∃ weights : List Gwei, items.mapM weight = .ok weights ∧
      (weights.map UInt64.toNat).sum < 2 ^ 64 ∧ total.toNat = (weights.map UInt64.toNat).sum := by
  simp only [sumGwei, bind_ok_iff, foldlM_sumGwei_ok_iff, Nat.zero_add]
  constructor
  · rintro ⟨_, ⟨weights, weightsOk, rfl⟩, summed⟩
    split at summed
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at summed
    · rename_i small
      simp only [pure, Except.pure, Except.ok.injEq] at summed
      subst summed
      refine ⟨weights, weightsOk, by omega, ?_⟩
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨weights, weightsOk, small, summed⟩
    refine ⟨_, ⟨weights, weightsOk, rfl⟩, ?_⟩
    simp only [Nat.not_le.mpr small, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    rw [← summed, Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A sum that the store computes is the sum of its weights. -/
theorem toNat_eq_of_sumGwei {α : Type} {items : List α}
    {weight : α → Except ForkChoiceError Gwei} {value : α → Nat} {total : Gwei}
    (summed : sumGwei items weight = .ok total)
    (each : ∀ item ∈ items, ∀ computed, weight item = .ok computed →
      computed.toNat = value item) :
    total.toNat = (items.map value).sum := by
  obtain ⟨weights, weightsOk, -, totalEq⟩ := sumGwei_eq_ok_iff.mp summed
  -- Each weight is the value of its item, so the two lists of numbers agree.
  have same : ∀ (xs : List α) (ws : List Gwei),
      (∀ item ∈ xs, ∀ computed, weight item = .ok computed → computed.toNat = value item) →
      xs.mapM weight = .ok ws → ws.map UInt64.toNat = xs.map value := by
    intro xs
    induction xs with
    | nil =>
      intro ws _ mapped
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
      simp [← mapped]
    | cons first rest ih =>
      intro ws each mapped
      obtain ⟨computed, others, head, tail, rfl⟩ := mapM_cons_ok.mp mapped
      simp [each first List.mem_cons_self computed head,
        ih others (fun item member => each item (List.mem_cons_of_mem _ member)) tail]
  rw [totalEq, same items weights each weightsOk]

/-- A sum that the store computes is at most the sum of bounds on its weights. -/
theorem toNat_le_of_sumGwei {α : Type} {items : List α}
    {weight : α → Except ForkChoiceError Gwei} {bound : α → Nat} {total : Gwei}
    (summed : sumGwei items weight = .ok total)
    (each : ∀ item ∈ items, ∀ value, weight item = .ok value → value.toNat ≤ bound item) :
    total.toNat ≤ (items.map bound).sum := by
  let value : α → Nat := fun item => match weight item with
    | .ok computed => computed.toNat
    | .error _ => 0
  rw [toNat_eq_of_sumGwei (value := value) summed fun item _ computed computedOk => by
    simp only [value, computedOk]]
  clear summed
  induction items with
  | nil => simp
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (ih fun item member => each item (List.mem_cons_of_mem _ member))
    · cases computed : weight first with
      | error _ => simp only [value, computed, Nat.zero_le]
      | ok computed' =>
        simpa only [value, computed] using each first List.mem_cons_self computed' computed

/-- The validator at an index is the one that the registry holds there. -/
theorem validatorAt_ok_iff {state : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} :
    validatorAt state index = .ok validator ↔
      state.validators.data[index.toNat]? = some validator := by
  unfold validatorAt getValidator
  split <;> simp_all [Except.mapError]

/-- The members of a set with a list folded in: those of the set and of the list. -/
private theorem mem_list_foldl_insert {v : ValidatorIndex} :
    ∀ {members : List ValidatorIndex} {start : Std.TreeSet ValidatorIndex},
      v ∈ members.foldl (·.insert ·) start ↔ v ∈ start ∨ v ∈ members := by
  intro members start
  rw [← (Std.TreeSet.insertMany_list_equiv_foldl (t₁ := start) (l := members)).mem_iff,
    Std.TreeSet.mem_insertMany_list, List.contains_iff_mem]

/-- The members of a set with a committee folded in: those of the set and of the committee. -/
private theorem mem_foldl_insert {committee participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} :
    v ∈ committee.foldl (·.insert ·) participants ↔ v ∈ participants ∨ v ∈ committee := by
  rw [Std.TreeSet.foldl_eq_foldl_toList, mem_list_foldl_insert, Std.TreeSet.mem_toList]

/-- The members of a set with an array folded in: those of the set and of the array. -/
theorem mem_array_foldl_insert {committee : Array ValidatorIndex}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex} :
    v ∈ committee.foldl (·.insert ·) participants ↔ v ∈ participants ∨ v ∈ committee := by
  rw [← Array.foldl_toList, mem_list_foldl_insert, Array.mem_toList_iff]

/-- The members of a fold that adds what it reads: those it starts with, and those it reads. -/
private theorem mem_foldlM_add_iff {α β : Type} [Membership ValidatorIndex β]
    -- A read of each item, a way to add a read value to a set, and a validator index `v`.
    {read : α → Except ForkChoiceError β}
    {add : Std.TreeSet ValidatorIndex → β → Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    -- Adding a read value gives the members of the set and of the value.
    (adds : ∀ participants committee,
      v ∈ add participants committee ↔ v ∈ participants ∨ v ∈ committee) :
    -- Take any items, a start set and a result set.
    ∀ {items : List α} {start out : Std.TreeSet ValidatorIndex},
      -- Assume the fold that reads each item and adds it to the set gives `out` from `start`.
      items.foldlM (fun (participants : Std.TreeSet ValidatorIndex) item => do
          let committee ← read item
          return add participants committee) start =
        (.ok out : Except ForkChoiceError _) →
      -- Then `v` is in `out` exactly when it is in `start` or in the read value of some item.
      (v ∈ out ↔
        v ∈ start ∨ ∃ item ∈ items, ∃ committee, read item = .ok committee ∧ v ∈ committee)
  | [], start, out, folded => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
    subst folded
    simp
  | first :: rest, start, out, folded => by
    simp only [List.foldlM_cons, bind_ok_iff, pure, Except.pure] at folded
    obtain ⟨next, ⟨committee, readOk, nextOk⟩, folded⟩ := folded
    simp only [Except.ok.injEq] at nextOk
    subst nextOk
    rw [mem_foldlM_add_iff adds folded, adds]
    constructor
    · rintro ((inside | inCommittee) | ⟨item, member, other, otherOk, inOther⟩)
      · exact .inl inside
      · exact .inr ⟨first, List.mem_cons_self, committee, readOk, inCommittee⟩
      · exact .inr ⟨item, List.mem_cons_of_mem first member, other, otherOk, inOther⟩
    · rintro (inside | ⟨item, member, other, otherOk, inOther⟩)
      · exact .inl (.inl inside)
      · rcases List.mem_cons.mp member with rfl | later
        · rw [readOk, Except.ok.injEq] at otherOk
          subst otherOk
          exact .inl (.inr inOther)
        · exact .inr ⟨item, later, other, otherOk, inOther⟩

/-- The members of a fold of committees: those it starts with, and those of a committee it reads.
-/
theorem mem_foldlM_committees_iff {α : Type}
    -- A read of a committee for each item, and a validator index `v`.
    {read : α → Except ForkChoiceError (Std.TreeSet ValidatorIndex)} {v : ValidatorIndex} :
    -- Take any items, a start set and a result set.
    ∀ {items : List α} {start out : Std.TreeSet ValidatorIndex},
      -- Assume the fold that reads each committee and inserts its members gives `out` from `start`.
      items.foldlM (fun (participants : Std.TreeSet ValidatorIndex) item => do
          let committee ← read item
          return committee.foldl (·.insert ·) participants) start =
        (.ok out : Except ForkChoiceError _) →
      -- Then `v` is in `out` exactly when it is in `start` or in the committee of some item.
      (v ∈ out ↔
        v ∈ start ∨ ∃ item ∈ items, ∃ committee, read item = .ok committee ∧ v ∈ committee) :=
  mem_foldlM_add_iff fun _ _ => mem_foldl_insert

/-- An offset below the length of a range, added to its first slot, gives exactly its slots.

The offsets range below the successor of the last slot minus the first slot.

Each offset is added to the first slot. -/
theorem exists_offset_eq_iff {first last after slot : Slot}
    (afterOk : Uint64.addChecked last 1 = .ok after) :
    (∃ offset ∈ List.range (after.toNat - first.toNat), first + offset.toUInt64 = slot) ↔
      first ≤ slot ∧ slot ≤ last := by
  have value := (Uint64.addChecked_ok_iff.mp afterOk).2
  simp only [UInt64.toNat_one] at value
  constructor
  · rintro ⟨offset, inside, rfl⟩
    have offsetLt := List.mem_range.mp inside
    have bound := last.toNat_lt
    have fits : offset < 2 ^ 64 := by omega
    have sumFits : first.toNat + offset < 2 ^ 64 := by omega
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
      UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt sumFits]
    omega
  · rintro ⟨low, high⟩
    have lowNat := UInt64.le_iff_toNat_le.mp low
    have highNat := UInt64.le_iff_toNat_le.mp high
    refine ⟨slot.toNat - first.toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [← UInt64.toNat_sub_of_le _ _ low, Nat.toUInt64_eq, UInt64.ofNat_toNat,
      UInt64.add_comm, UInt64.sub_add_cancel]

/-- The parameter bounds that, with a held head state, let every committee window read.

The windows are those that end by the end of a store's current epoch, before the last 64-bit slot.
-/
structure Config.CommitteeWindowsFit (config : Config) (preset : Preset) : Prop where
  /-- The registry limit is at most `2^40`, the most validators the shuffle takes. -/
  registry : preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40
  /-- Let `n` be the registry limit and `c` the most committees of a slot at any fork.

  Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` fits in 64 bits. -/
  committees : (preset.VALIDATOR_REGISTRY_LIMIT.toNat + 1) *
    (max preset.MAX_COMMITTEES_PER_SLOT.toNat preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- The epoch of the latest 64-bit time, plus the history of mixes, fits in 64 bits. -/
  seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
    preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  /-- The shortest seed lookahead is shorter than the history of mixes. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- An epoch has a slot. -/
  positive : 0 < preset.SLOTS_PER_EPOCH.toNat
  /-- The committee counts of the configuration are valid. -/
  valid : config.CommitteeCountsValid preset
  /-- The shuffle has at most 256 rounds, so each round number fits in one byte.

  The Phase 0 beacon chain specification hashes the round as one byte, §Helpers, Misc. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- The committee windows of mainnet fit. -/
theorem Config.committeeWindowsFit_mainnet : Config.mainnet.CommitteeWindowsFit Preset.mainnet := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Config.committeeCountsValid_mainnet, ?_⟩ <;> decide

/-- The committee windows of minimal fit. -/
theorem Config.committeeWindowsFit_minimal : Config.minimal.CommitteeWindowsFit Preset.minimal := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Config.committeeCountsValid_minimal, ?_⟩ <;> decide

/-- A registry within its limit leaves room for the committees of an epoch, at any fork. -/
theorem Config.CommitteeWindowsFit.committeeRoom {config : Config} {fork : Base.Fork}
    (fit : config.CommitteeWindowsFit preset) {size : Nat}
    (within : size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    (size + 1) * ((maxCommitteesPerSlot preset fork).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have most := toNat_maxCommitteesPerSlot_le (preset := preset) (fork := fork)
  refine Nat.lt_of_le_of_lt ?_ fit.committees
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

/-- The coverage test returns a value exactly when both sums fit and that value is the comparison.

It compares the epochs of slots `a + P - 1` and `b + 1`, for the start `a` and the end `b`. -/
private theorem isFullValidatorSetCovered_eq_ok_iff {first last : Slot} {value : Bool} :
    isFullValidatorSetCovered preset first last = .ok value ↔
      first.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧ last.toNat + 1 < 2 ^ 64 ∧
        decide ((first.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) /
          preset.SLOTS_PER_EPOCH.toNat < (last.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat) =
          value := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := preset.slotsPerEpoch_toNat_pos
  simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff]
  constructor
  · rintro ⟨_, firstOk, _, subOk, _, lastOk, result⟩
    obtain ⟨firstFits, firstNat⟩ := Uint64.addChecked_ok_iff.mp firstOk
    obtain ⟨-, subNat⟩ := Uint64.subChecked_ok_iff.mp subOk
    obtain ⟨lastFits, lastNat⟩ := Uint64.addChecked_ok_iff.mp lastOk
    simp only [UInt64.toNat_one, firstNat] at subNat
    simp only [UInt64.toNat_one] at lastFits lastNat
    refine ⟨firstFits, lastFits, ?_⟩
    simpa only [pure, Except.pure, Except.ok.injEq, computeEpochAtSlot,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_div, subNat, lastNat] using result
  · rintro ⟨firstFits, lastFits, result⟩
    have firstNat := Uint64.toNat_add_of_lt firstFits
    -- The epoch has a slot, so the subtraction of one does not underflow.
    have oneLe : (1 : UInt64) ≤ first + preset.SLOTS_PER_EPOCH :=
      UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one, firstNat]; omega)
    have subNat := UInt64.toNat_sub_of_le _ _ oneLe
    have lastFits' : last.toNat + (1 : UInt64).toNat < 2 ^ 64 := lastFits
    have lastNat := Uint64.toNat_add_of_lt lastFits'
    refine ⟨_, Uint64.addChecked_of_lt firstFits, _, Uint64.subChecked_ok_iff.mpr
      ⟨UInt64.le_iff_toNat_le.mp oneLe, subNat⟩, _, Uint64.addChecked_of_lt lastFits', ?_⟩
    simpa only [pure, Except.pure, Except.ok.injEq, computeEpochAtSlot,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_div, subNat, firstNat, lastNat, UInt64.toNat_one]
      using result

/-- The epoch of `a + p - 1` is below that of `b + 1` exactly when `[a, b]` holds a whole epoch.

An epoch here is `p` slots, with `p` positive. -/
private theorem div_lt_div_iff_exists_epoch {a b p : Nat} (positive : 0 < p) :
    (a + p - 1) / p < (b + 1) / p ↔ ∃ epoch : Nat, a ≤ epoch * p ∧ (epoch + 1) * p ≤ b + 1 := by
  constructor
  · intro earlier
    -- The first epoch that starts at or after `a` is `(a + p - 1) / p`.
    have remainder := Nat.mod_lt (a + p - 1) positive
    have decomp := Nat.div_add_mod (a + p - 1) p
    refine ⟨(a + p - 1) / p, ?_, (Nat.le_div_iff_mul_le positive).mp earlier⟩
    generalize (a + p - 1) / p = q at decomp ⊢
    generalize (a + p - 1) % p = r at remainder decomp
    rw [Nat.mul_comm p q] at decomp
    omega
  · rintro ⟨epoch, low, high⟩
    have first : (a + p - 1) / p < epoch + 1 := by
      rw [Nat.div_lt_iff_lt_mul positive, Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_of_lt_of_le first ((Nat.le_div_iff_mul_le positive).mpr high)

/-- The coverage test returns a value exactly when both sums fit and the value is correct.

The value is true exactly when the slots hold a whole epoch. -/
private theorem isFullValidatorSetCovered_eq_ok_iff_exists {first last : Slot} {value : Bool} :
    isFullValidatorSetCovered preset first last = .ok value ↔
      first.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧ last.toNat + 1 < 2 ^ 64 ∧
        ((∃ epoch : Nat, first.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat ∧
          (epoch + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ last.toNat + 1) ↔ value = true) := by
  rw [isFullValidatorSetCovered_eq_ok_iff, Bool.eq_iff_iff, decide_eq_true_eq,
    div_lt_div_iff_exists_epoch preset.slotsPerEpoch_toNat_pos]

/-- The test says yes exactly when the slots hold a whole epoch and the end plus one fits.

The slots run from the start to the end, both included.

The start plus an epoch then fits in 64 bits as well. -/
theorem isFullValidatorSetCovered_eq_ok_true_iff {first last : Slot} :
    isFullValidatorSetCovered preset first last = .ok true ↔
      last.toNat + 1 < 2 ^ 64 ∧
        ∃ epoch : Nat, first.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat ∧
          (epoch + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ last.toNat + 1 := by
  rw [isFullValidatorSetCovered_eq_ok_iff_exists]
  simp only [iff_true]
  constructor
  · rintro ⟨-, lastFits, epoch⟩
    exact ⟨lastFits, epoch⟩
  · rintro ⟨lastFits, epoch, low, high⟩
    -- The epoch ends within the range, so the start plus an epoch fits too.
    have high' := high
    rw [Nat.add_mul, Nat.one_mul] at high'
    exact ⟨by omega, lastFits, epoch, low, high⟩

/-- The test says no exactly when both sums fit and the slots hold no whole epoch.

The two sums are the start plus an epoch and the end plus one, and each must stay below `2^64`. -/
theorem isFullValidatorSetCovered_eq_ok_false_iff {first last : Slot} :
    isFullValidatorSetCovered preset first last = .ok false ↔
      first.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧ last.toNat + 1 < 2 ^ 64 ∧
        ¬ ∃ epoch : Nat, first.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat ∧
          (epoch + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ last.toNat + 1 := by
  simpa using isFullValidatorSetCovered_eq_ok_iff_exists (preset := preset) (first := first)
    (last := last) (value := false)

/-- The test fails exactly when at least one of its two sums overflows. -/
theorem exists_isFullValidatorSetCovered_eq_error_iff {first last : Slot} :
    (∃ error, isFullValidatorSetCovered preset first last = .error error) ↔
      2 ^ 64 ≤ first.toNat + preset.SLOTS_PER_EPOCH.toNat ∨ 2 ^ 64 ≤ last.toNat + 1 := by
  cases outcome : isFullValidatorSetCovered preset first last with
  | ok _ =>
    obtain ⟨firstFits, lastFits, _⟩ := isFullValidatorSetCovered_eq_ok_iff.mp outcome
    constructor
    · rintro ⟨_, ⟨⟩⟩
    · omega
  | error error =>
    refine ⟨fun _ => ?_, fun _ => ⟨error, rfl⟩⟩
    -- If neither sum overflows, the test succeeds, which contradicts the error.
    refine Classical.byContradiction fun fits => ?_
    have success := (isFullValidatorSetCovered_eq_ok_iff (preset := preset) (first := first)
      (last := last) (value := _)).mpr ⟨by omega, by omega, rfl⟩
    rw [outcome] at success
    cases success

/-- A covered range holds at least as many slots as an epoch. -/
theorem add_le_of_isFullValidatorSetCovered {first last : Slot}
    (covered : isFullValidatorSetCovered preset first last = .ok true) :
    first.toNat + preset.SLOTS_PER_EPOCH.toNat ≤ last.toNat + 1 := by
  obtain ⟨-, epoch, low, high⟩ := isFullValidatorSetCovered_eq_ok_true_iff.mp covered
  rw [Nat.add_mul, Nat.one_mul] at high
  omega

/-- A range of slots that holds a covered range is covered, when its end plus one fits. -/
theorem isFullValidatorSetCovered_of_le {first last first' last' : Slot}
    (covered : isFullValidatorSetCovered preset first last = .ok true)
    (firstLe : first' ≤ first) (lastLe : last ≤ last') (lastFits : last'.toNat + 1 < 2 ^ 64) :
    isFullValidatorSetCovered preset first' last' = .ok true := by
  obtain ⟨-, epoch, low, high⟩ := isFullValidatorSetCovered_eq_ok_true_iff.mp covered
  have firstLe := UInt64.le_iff_toNat_le.mp firstLe
  have lastLe := UInt64.le_iff_toNat_le.mp lastLe
  exact isFullValidatorSetCovered_eq_ok_true_iff.mpr
    ⟨lastFits, epoch, Nat.le_trans firstLe low, by omega⟩

namespace Store

variable {config : Config} {store : Store preset} {optimistic : OptimisticStore preset fork}

/-- A range that starts after it ends weighs nothing. -/
theorem computeCommitteeWeightBetweenSlots_of_gt {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork} {startSlot endSlot : Slot}
    (empty : endSlot < startSlot) :
    store.computeCommitteeWeightBetweenSlots config fork head balanceSource startSlot endSlot =
      .ok 0 := by
  simp [computeCommitteeWeightBetweenSlots, computeCommitteeWeightAndMembers, empty, bind,
    Except.bind, pure, Except.pure]

/-- A range that covers a whole epoch weighs the total active balance of the source. -/
theorem computeCommitteeWeightBetweenSlots_of_covered {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork} {startSlot endSlot : Slot}
    (covered : isFullValidatorSetCovered preset startSlot endSlot = .ok true) :
    store.computeCommitteeWeightBetweenSlots config fork head balanceSource startSlot endSlot =
      (getTotalActiveBalance balanceSource).mapError .accessor := by
  -- A covered range holds at least an epoch of slots, so it is not empty.
  have ordered : startSlot ≤ endSlot := by
    have span := add_le_of_isFullValidatorSetCovered covered
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := preset.slotsPerEpoch_toNat_pos
    rw [UInt64.le_iff_toNat_le]
    omega
  have notGt : ¬ endSlot < startSlot := UInt64.not_lt.mpr ordered
  simp only [computeCommitteeWeightBetweenSlots, computeCommitteeWeightAndMembers, notGt,
    covered, ↓reduceIte]
  cases (getTotalActiveBalance balanceSource) <;> rfl

/-- A range of slots that starts after it ends has no members of its committees. -/
theorem getCommitteesBetweenSlots_of_gt {head : Root} {startSlot endSlot : Slot}
    (empty : endSlot < startSlot) :
    store.getCommitteesBetweenSlots config fork head startSlot endSlot = .ok ∅ := by
  have below : endSlot.toNat + 1 < 2 ^ 64 := by
    have := UInt64.lt_iff_toNat_lt.mp empty
    have := startSlot.toNat_lt
    omega
  have afterEndOk : Uint64.addChecked endSlot 1 = .ok (endSlot + 1) := by
    rw [Uint64.addChecked_ok_iff]
    refine ⟨by simpa using below, ?_⟩
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using below)]
  have zero : (endSlot + 1).toNat - startSlot.toNat = 0 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using below)]
    have := UInt64.lt_iff_toNat_lt.mp empty
    simp only [UInt64.toNat_one]
    omega
  simp only [getCommitteesBetweenSlots, afterEndOk, Except.mapError, bind, Except.bind, zero,
    List.range_zero, List.foldlM_nil, pure, Except.pure]

/-- A slot is before another when the committees of the slots between them have a member.

The range starts at the slot after the first and ends at the slot before the second.

This is the empty-slot range of arXiv 2405.00549v4, Definition 5. -/
theorem lt_of_mem_getCommitteesBetweenSlots {head : Root} {low high firstSlot lastSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    (firstOk : Uint64.addChecked low 1 = .ok firstSlot)
    (lastOk : Uint64.subChecked high 1 = .ok lastSlot)
    (participantsOk : store.getCommitteesBetweenSlots config fork head firstSlot lastSlot =
      .ok participants)
    (member : v ∈ participants) : low < high := by
  refine UInt64.not_le.mp fun notLower => ?_
  have empty : lastSlot < firstSlot := by
    rw [Uint64.subChecked_ok_iff] at lastOk
    rw [Uint64.addChecked_ok_iff] at firstOk
    rw [UInt64.le_iff_toNat_le] at notLower
    rw [UInt64.lt_iff_toNat_lt]
    simp only [UInt64.toNat_one] at firstOk lastOk
    omega
  rw [getCommitteesBetweenSlots_of_gt empty, Except.ok.injEq] at participantsOk
  exact absurd (participantsOk ▸ member) Std.TreeSet.not_mem_emptyc

/-- The members that come with a committee weight are those of the committees of its range. -/
theorem getCommitteesBetweenSlots_of_computeCommitteeWeightAndMembers {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork}
    {startSlot endSlot : Slot} {weight : Gwei}
    {participants : Std.TreeSet ValidatorIndex}
    (computed : store.computeCommitteeWeightAndMembers config fork head balanceSource
        startSlot endSlot =
      .ok (weight, some participants)) :
    store.getCommitteesBetweenSlots config fork head startSlot endSlot = .ok participants := by
  simp only [computeCommitteeWeightAndMembers] at computed
  split at computed
  · simp [pure, Except.pure] at computed
  · rw [bind_ok_iff] at computed
    obtain ⟨covered, -, computed⟩ := computed
    cases covered
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at computed
      obtain ⟨found, foundOk, _, -, _, -, final⟩ := computed
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at final
      exact final.2 ▸ foundOk
    · simp only [↓reduceIte, bind_ok_iff, mapError_ok_iff] at computed
      obtain ⟨_, -, final⟩ := computed
      simp [pure, Except.pure] at final

/-- A member of the committees of a range is a member of those of a range that ends later.

Both ranges start at one slot. -/
theorem mem_getCommitteesBetweenSlots_of_le {head : Root} {startSlot shortEnd endSlot : Slot}
    {short long : Std.TreeSet ValidatorIndex}
    (shortOk : store.getCommitteesBetweenSlots config fork head startSlot shortEnd = .ok short)
    (longOk : store.getCommitteesBetweenSlots config fork head startSlot endSlot = .ok long)
    (le : shortEnd ≤ endSlot) {v : ValidatorIndex} (member : v ∈ short) : v ∈ long := by
  simp only [getCommitteesBetweenSlots, bind_ok_iff, mapError_ok_iff] at shortOk longOk
  obtain ⟨afterShort, afterShortOk, shortOk⟩ := shortOk
  obtain ⟨afterEnd, afterEndOk, longOk⟩ := longOk
  rw [Uint64.addChecked_ok_iff] at afterShortOk afterEndOk
  rw [UInt64.le_iff_toNat_le] at le
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at afterShortOk afterEndOk
  rcases (mem_foldlM_committees_iff shortOk).mp member with none | ⟨offset, inRange, rest⟩
  · simp at none
  refine (mem_foldlM_committees_iff longOk).mpr (.inr ⟨offset, ?_, rest⟩)
  rw [List.mem_range] at inRange ⊢
  omega

/-- A member of a committee of a slot, in the head state, is one that the rule reads for it. -/
theorem mem_getSlotCommittee {head : Root} {slot : Slot}
    {stateFork : Fork} {headState : BeaconState preset stateFork}
    -- A head, a slot, a committee index, a committee, a set of members and a validator index.
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    {members : Std.TreeSet ValidatorIndex} {validator : ValidatorIndex}
    -- The rule reads the members of the committees of the slot from the head.
    (computed : store.getSlotCommittee config fork head slot = .ok members)
    -- The store holds the state of the head.
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    -- The index is below the count of committees per slot of the epoch of the slot.
    (below :
      index < getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot) fork)
    -- The state of the head gives the committee at that slot and index.
    (committeeOk : getBeaconCommittee config headState slot index fork = .ok committee)
    -- The validator is in that committee.
    (member : validator ∈ committee) :
    -- The validator is among the members that the rule reads.
    validator ∈ members := by
  simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr stateOk, bind, Except.bind] at computed
  have back : index.toNat.toUInt64 = index := UInt64.ofNat_toNat
  refine (mem_foldlM_add_iff (fun _ _ => mem_array_foldl_insert) computed).mpr
    (.inr ⟨index.toNat, ?_, committee, ?_, member⟩)
  · exact List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below)
  · rw [back, committeeOk]
    rfl

/-- A member that the rule reads for a slot is in a committee of the slot in the head state. -/
theorem exists_mem_getBeaconCommittee_of_mem_getSlotCommittee {head : Root} {slot : Slot}
    -- A head, a slot, the state of the head, a set of members and a validator index.
    {headState : BeaconState preset fork} {members : Std.TreeSet ValidatorIndex}
    {validator : ValidatorIndex}
    -- The rule reads the members of the committees of the slot from the head.
    (computed : store.getSlotCommittee config fork head slot = .ok members)
    -- The store holds the state of the head.
    (stateOk : store.blockState fork head = .ok headState)
    -- The validator is among those members.
    (member : validator ∈ members) :
    -- Some committee index and committee have the three properties below.
    ∃ index committee,
      -- The index is below the count of committees per slot of the epoch of the slot.
      index < getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot) ∧
      -- The state of the head gives the committee at that slot and index.
      getBeaconCommittee config headState slot index = .ok committee ∧ validator ∈ committee := by
  simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr (blockState_ok_iff.mp stateOk), bind,
    Except.bind] at computed
  rcases (mem_foldlM_add_iff (fun _ _ => mem_array_foldl_insert) computed).mp member with
    empty | ⟨item, inside, committee, committeeOk, inCommittee⟩
  · simp at empty
  · refine ⟨item.toUInt64, committee,
      Base.Uint64.toUInt64_lt_of_lt (List.mem_range.mp inside), ?_, inCommittee⟩
    exact mapError_ok_iff.mp committeeOk

/-- A successful read of a range reads every slot inside it. -/
theorem getSlotCommittee_ok_of_getCommitteesBetweenSlots {head : Root} {first last : Slot}
    {members : Std.TreeSet ValidatorIndex}
    (read : store.getCommitteesBetweenSlots config fork head first last = .ok members)
    {slot : Slot} (low : first ≤ slot) (high : slot ≤ last) :
    ∃ committee, store.getSlotCommittee config fork head slot = .ok committee := by
  unfold getCommitteesBetweenSlots at read
  obtain ⟨after, afterOk, folded⟩ := bind_ok_iff.mp read
  obtain ⟨offset, inside, same⟩ :=
    (exists_offset_eq_iff (mapError_ok_iff.mp afterOk)).mpr ⟨low, high⟩
  obtain ⟨committee, committeeOk⟩ := foldlM_forall_of_ok
    (fun _ _ _ stepOk => (bind_ok_iff.mp stepOk).imp fun _ read => read.1)
    _ _ _ folded offset inside
  exact ⟨committee, same ▸ committeeOk⟩

/-- A window reads when its slots read and its end has a checked successor. -/
theorem getCommitteesBetweenSlots_ok_of_slots {head : Root} {first last after : Slot}
    (afterOk : Uint64.addChecked last 1 = .ok after)
    (slots : ∀ slot, first ≤ slot → slot ≤ last →
      ∃ committee, store.getSlotCommittee config fork head slot = .ok committee) :
    ∃ members, store.getCommitteesBetweenSlots config fork head first last = .ok members := by
  unfold getCommitteesBetweenSlots
  simp only [afterOk, Except.mapError, bind, Except.bind]
  apply foldlM_exists_ok_of_invariant (P := fun _ => True)
  · intro acc offset inside _
    obtain ⟨low, high⟩ := (exists_offset_eq_iff afterOk).mp ⟨_, inside, rfl⟩
    obtain ⟨committee, committeeOk⟩ := slots _ low high
    exact ⟨committee.foldl (·.insert ·) acc,
      by simp only [committeeOk, pure, Except.pure], trivial⟩
  · trivial

/-- The committees of a slot read from a held head state whose registry and seed fit. -/
private theorem getSlotCommittee_exists (valid : config.CommitteeCountsValid preset)
    {head : Root} {stateFork : Fork} {headState : BeaconState preset stateFork}
    -- A head, its state and a slot.
    {slot : Slot}
    -- The store holds the state of the head.
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    -- The epoch of the slot plus the length of the buffer of mixes is below `2 ^ 64`.
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is below that length.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The registry of the state holds at most `2 ^ 40` validators.
    (few : headState.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The registry size times the committee cap plus one, times the epoch length, is below `2^64`.
    (committeeRoom : (headState.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    -- The rule reads the members of the committees of the slot from the head.
    ∃ committee, store.getSlotCommittee config fork head slot = .ok committee := by
  simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr stateOk, bind, Except.bind]
  apply foldlM_exists_ok_of_invariant (P := fun _ => True)
  · intro acc index inside _
    -- Each index of the fold is below the count of committees of the slot.
    have indexLt := List.mem_range.mp inside
    have below : index.toUInt64 <
        getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot) fork :=
      Base.Uint64.toUInt64_lt_of_lt indexLt
    obtain ⟨committee, committeeOk⟩ :=
      getBeaconCommittee_exists valid seedRoom lookahead few rounds committeeRoom positive below
    exact ⟨committee.foldl (·.insert ·) acc,
      by simp only [committeeOk, Except.mapError, pure, Except.pure], trivial⟩
  · trivial

/-- Every committee window ending by the end of the current epoch reads, from a held head state. -/
theorem getCommitteesBetweenSlots_exists_of_epoch_le {head : Root}
    {stateFork : Fork} {headState : BeaconState preset stateFork} {first last current : Slot}
    -- The parameter bounds of the committee windows hold.
    (fit : config.CommitteeWindowsFit preset)
    -- The store holds the state `headState` of the block at `head`.
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    -- The registry of that state stays within its limit.
    (within : headState.RegistryWithinLimit)
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The slot after the window fits in 64 bits.
    (room : last.toNat + 1 < 2 ^ 64)
    -- The window ends in the epoch of the current slot or before it.
    (ends : (computeEpochAtSlot preset last).toNat ≤ (computeEpochAtSlot preset current).toNat) :
    -- The committees of the slots from `first` to `last` read.
    ∃ participants, store.getCommitteesBetweenSlots config fork head first last =
        .ok participants := by
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have registryLe : headState.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat :=
    within
  refine getCommitteesBetweenSlots_ok_of_slots (Uint64.addChecked_of_lt (by
    simp only [UInt64.toNat_one]
    exact room)) fun slot _ high => getSlotCommittee_exists fit.valid stateOk ?_ fit.lookahead
      (Nat.le_trans registryLe fit.registry) fit.rounds (fit.committeeRoom registryLe)
      fit.positive
  -- The epoch of the slot is at most that of the current slot, so its seed fits.
  have slotEpoch := epoch_le_of_slot_le (preset := preset) slot last
    (UInt64.le_iff_toNat_le.mp high)
  have currentEpoch : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [computeEpochAtSlot, UInt64.toNat_div, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have := fit.seeds
  omega

/-- Every committee window that ends before the current slot reads, from a held head state.

The registry of that state stays within its limit, and the parameter bounds hold. -/
theorem getCommitteesBetweenSlots_exists {head : Root}
    {stateFork : Fork} {headState : BeaconState preset stateFork}
    {first last current : Slot} (fit : config.CommitteeWindowsFit preset)
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    (within : headState.RegistryWithinLimit)
    (currentOk : store.getCurrentSlot config = .ok current) (before : last < current) :
    ∃ participants, store.getCommitteesBetweenSlots config fork head first last =
        .ok participants := by
  have lastLt := UInt64.lt_iff_toNat_lt.mp before
  exact getCommitteesBetweenSlots_exists_of_epoch_le fit stateOk within currentOk
    (by have := current.toNat_lt; omega) (epoch_le_of_slot_le _ _ (Nat.le_of_lt lastLt))

/-- A range contains exactly the members of the committees that the rule reads for its slots. -/
theorem mem_getCommitteesBetweenSlots_iff {head : Root} {first last : Slot}
    {members : Std.TreeSet ValidatorIndex}
    (read : store.getCommitteesBetweenSlots config fork head first last = .ok members)
    (v : ValidatorIndex) :
    v ∈ members ↔ ∃ slot, first ≤ slot ∧ slot ≤ last ∧ ∃ committee,
      store.getSlotCommittee config fork head slot = .ok committee ∧ v ∈ committee := by
  unfold getCommitteesBetweenSlots at read
  obtain ⟨after, afterOk, folded⟩ := bind_ok_iff.mp read
  have afterOk := mapError_ok_iff.mp afterOk
  rw [mem_foldlM_committees_iff folded]
  constructor
  · rintro (empty | ⟨offset, inside, committee, committeeOk, member⟩)
    · simp at empty
    · obtain ⟨low, high⟩ := (exists_offset_eq_iff afterOk).mp ⟨offset, inside, rfl⟩
      exact ⟨_, low, high, committee, committeeOk, member⟩
  · rintro ⟨slot, low, high, committee, committeeOk, member⟩
    obtain ⟨offset, inside, same⟩ := (exists_offset_eq_iff afterOk).mpr ⟨low, high⟩
    exact .inr ⟨offset, inside, committee, same.symm ▸ committeeOk, member⟩

/-- A member of a committee of a slot of a range, in the head state, is one the rule reads. -/
theorem mem_getCommitteesBetweenSlots {head : Root} {startSlot endSlot slot : Slot}
    -- A head, a range, a slot, the state of the head, a committee and a validator index.
    {participants : Std.TreeSet ValidatorIndex}
    {stateFork : Fork} {headState : BeaconState preset stateFork}
    {index : CommitteeIndex} {committee : Array ValidatorIndex} {validator : ValidatorIndex}
    -- The rule reads the members of the committees of the range from the head.
    (computed : store.getCommitteesBetweenSlots config fork head startSlot endSlot =
      .ok participants)
    -- The slot is at or after the start of the range.
    (low : startSlot ≤ slot)
    -- The slot is at or before the end of the range.
    (high : slot ≤ endSlot)
    -- The store holds the state of the head.
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    -- The index is below the count of committees per slot of the epoch of the slot.
    (below :
      index < getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot) fork)
    -- The state of the head gives the committee at that slot and index.
    (committeeOk : getBeaconCommittee config headState slot index fork = .ok committee)
    -- The validator is in that committee.
    (member : validator ∈ committee) :
    -- The validator is among the members that the rule reads for the range.
    validator ∈ participants := by
  obtain ⟨members, membersOk⟩ := getSlotCommittee_ok_of_getCommitteesBetweenSlots computed low high
  exact (mem_getCommitteesBetweenSlots_iff computed validator).mpr
    ⟨slot, low, high, members, membersOk,
      mem_getSlotCommittee membersOk stateOk below committeeOk member⟩

/-- No validator is in the committees of a range and in those of later slots of the same epoch. -/
theorem not_mem_getCommitteesBetweenSlots_of_mem {head : Root} {first last next final : Slot}
    {participants later : Std.TreeSet ValidatorIndex} {headState : BeaconState preset fork}
    {validator : ValidatorIndex}
    (valid : config.CommitteeCountsValid preset)
    -- The committees are read in the state `headState` of the head.
    (stateOk : store.blockState fork head = .ok headState)
    -- The registry of that state stays within its limit.
    (within : headState.RegistryWithinLimit)
    -- Its validators times a bound on the committees of an epoch fit in 64 bits.
    (committeeRoom : (headState.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The committees of the slots from `first` to `last` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots config fork head first last =
      .ok participants)
    -- The committees of the slots from `next` to `final` are `later`.
    (laterOk : store.getCommitteesBetweenSlots config fork head next final = .ok later)
    -- The later slots start after the range.
    (after : last < next)
    -- The later slots end in the epoch of the first slot of the range.
    (sameEpoch : computeEpochAtSlot preset final = computeEpochAtSlot preset first)
    -- The validator is in the committees of the range.
    (member : validator ∈ participants) : validator ∉ later := by
  intro inLater
  obtain ⟨slot, low, high, members, membersOk, inMembers⟩ :=
    (mem_getCommitteesBetweenSlots_iff participantsOk validator).mp member
  obtain ⟨laterSlot, laterLow, laterHigh, laterMembers, laterMembersOk, inLaterMembers⟩ :=
    (mem_getCommitteesBetweenSlots_iff laterOk validator).mp inLater
  obtain ⟨index, committee, below, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_mem_getSlotCommittee membersOk stateOk inMembers
  obtain ⟨laterIndex, laterCommittee, laterBelow, laterCommitteeOk, inLaterCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_mem_getSlotCommittee laterMembersOk stateOk inLaterMembers
  -- Both slots lie in the epoch of the first slot.
  have slotLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans high
    (UInt64.le_trans (UInt64.le_of_lt after) laterLow))
  have lowEpoch := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp low)
  have midEpoch := epoch_le_of_slot_le (preset := preset) _ _ slotLe
  have highEpoch := epoch_le_of_slot_le (preset := preset) _ _
    (UInt64.le_iff_toNat_le.mp laterHigh)
  rw [sameEpoch] at highEpoch
  have same : computeEpochAtSlot preset slot = computeEpochAtSlot preset laterSlot :=
    UInt64.toNat_inj.mp (by omega)
  obtain ⟨slotEq, -⟩ := eq_of_mem_getBeaconCommittee within same below laterBelow
    (committeeCount_fits valid _ committeeRoom).2 committeeOk laterCommitteeOk inCommittee
    inLaterCommittee
  -- The same slot cannot be both in the range and after it.
  subst slotEq
  exact absurd (UInt64.lt_of_le_of_lt high (UInt64.lt_of_lt_of_le after laterLow))
    (UInt64.lt_irrefl _)

/-- A range that holds every slot of an epoch holds each validator active in that epoch.

The committees are read in the state of the head.

Every committee of the last slot of the epoch has a value.

So the checked products of the epoch fit, and its committees hold all its active validators.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem mem_getCommitteesBetweenSlots_of_active (valid : config.CommitteeCountsValid preset)
    {head : Root} {startSlot endSlot : Slot}
    -- A head, a range, the state of the head, an epoch and a validator index.
    {participants : Std.TreeSet ValidatorIndex}
    {stateFork : Fork} {headState : BeaconState preset stateFork}
    {epoch : Epoch} {validator : ValidatorIndex}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The rule reads the members of the committees of the range from the head.
    (computed : store.getCommitteesBetweenSlots config fork head startSlot endSlot =
      .ok participants)
    -- The store holds the state of the head.
    (stateOk : store.blockStates[head]? = some ⟨stateFork, headState⟩)
    -- The range starts at or before the first slot of the epoch.
    (low : startSlot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The range ends at or after the last slot of the epoch.
    (high : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ endSlot.toNat + 1)
    -- The validator is active in the epoch, in the state of the head.
    (active : validator ∈ getActiveValidatorIndices headState epoch) :
    -- The validator is among the members that the rule reads for the range.
    validator ∈ participants := by
  -- Every committee of the last slot of the epoch has a value, so the products of the epoch fit.
  have endLt := endSlot.toNat_lt
  -- A slot of the range is in the epoch exactly when its number divided by the length is it.
  have epochOf : ∀ slot : Slot, (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := fun slot => by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The last slot of the epoch is in the range.
  let lastSlot : Slot := UInt64.ofNat (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
    (preset.SLOTS_PER_EPOCH.toNat - 1))
  have lastNat : lastSlot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1) := by
    simp only [lastSlot, UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    rw [Nat.succ_mul] at high
    omega
  have lastEpoch : computeEpochAtSlot preset lastSlot = epoch := by
    apply UInt64.toNat_inj.mp
    rw [epochOf, lastNat, Nat.mul_comm, Nat.mul_add_div positive,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have lastPlace : (lastSlot % preset.SLOTS_PER_EPOCH).toNat =
      preset.SLOTS_PER_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_mod, lastNat, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have lastLow : startSlot ≤ lastSlot := UInt64.le_iff_toNat_le.mpr (by rw [lastNat]; omega)
  have lastHigh : lastSlot ≤ endSlot := by
    rw [UInt64.le_iff_toNat_le, lastNat]
    rw [Nat.succ_mul] at high
    omega
  -- The rule read every committee of that slot, the last one included.
  obtain ⟨members, membersOk⟩ :=
    getSlotCommittee_ok_of_getCommitteesBetweenSlots computed lastLow lastHigh
  simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr stateOk, bind, Except.bind] at membersOk
  have perPos := UInt64.le_iff_toNat_le.mp
    (one_le_getCommitteeCountPerSlot valid headState (computeEpochAtSlot preset lastSlot) fork)
  obtain ⟨committee, committeeOk⟩ := foldlM_forall_of_ok
    (P := fun index : Nat => ∃ committee, getBeaconCommittee config headState lastSlot
      index.toUInt64 fork = .ok committee)
    (fun _ _ _ stepOk => by
      obtain ⟨committee, committeeOk, -⟩ := bind_ok_iff.mp stepOk
      exact ⟨committee, mapError_ok_iff.mp committeeOk⟩)
    _ _ _ membersOk
    ((getCommitteeCountPerSlot config headState (computeEpochAtSlot preset lastSlot) fork).toNat -
      1)
    (List.mem_range.mpr (by simp only [UInt64.toNat_one] at perPos; omega))
  -- Its checked cut gives the bound on the active validators times the committees.
  have indicesFit := getActiveValidatorIndicesChecked_of_getBeaconCommittee committeeOk
  obtain ⟨seed, position, count, seedOk, positionEq, countEq, cut⟩ :=
    getBeaconCommittee_ok committeeOk
  -- It is the last committee of the epoch, which holds at least one active validator.
  have lastEnd : (lastSlot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    rw [lastNat, Nat.add_assoc, Nat.sub_add_cancel positive, ← Nat.succ_mul, Nat.mul_mod_left]
  have lastIndex : ((getCommitteeCountPerSlot config headState
      (computeEpochAtSlot preset lastSlot) fork).toNat - 1).toUInt64 =
        getCommitteeCountPerSlot config headState (computeEpochAtSlot preset lastSlot) fork -
          1 := by
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt64.toNat_lt _)),
      UInt64.toNat_sub_of_le _ _ (one_le_getCommitteeCountPerSlot valid _ _ _)]
    rfl
  have nonempty := size_pos_of_getBeaconCommittee_last valid (lastIndex ▸ committeeOk) lastEnd
    (by rw [lastEpoch]; exact List.length_pos_of_mem active)
  obtain ⟨active', shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee committeeOk nonempty
  rw [lastEpoch] at shuffleOk indicesFit seedOk positionEq countEq cut perPos
  obtain ⟨_, ⟨_, bound⟩, _, _⟩ := exists_computeCommittee_eq_ok_iff.mp ⟨_, cut⟩
  simp only [List.size_toArray] at bound
  have countLt := (getCommitteeCountPerSlot config headState epoch fork).toNat_lt
  rw [positionEq, lastPlace, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)] at bound
  -- The last position plus one is the count of committees of the epoch.
  have fits : (getActiveValidatorIndices headState epoch).length *
      ((getCommitteeCountPerSlot config headState epoch fork).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    obtain ⟨s, hs⟩ : ∃ s, preset.SLOTS_PER_EPOCH.toNat = s + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
    obtain ⟨c, hc⟩ : ∃ c, (getCommitteeCountPerSlot config headState epoch fork).toNat = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos perPos).symm⟩
    rw [hs, hc, Nat.add_sub_cancel, Nat.add_sub_cancel] at bound
    rw [hs, hc]
    have same : s * (c + 1) + c + 1 = (c + 1) * (s + 1) := by
      rw [Nat.mul_comm s, Nat.mul_succ]
      omega
    rw [← same]
    exact bound
  -- So the active validators number below `2^64`, and the shuffle bounds them by `2^40`.
  have lengthLt : (getActiveValidatorIndices headState epoch).length < 2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    have countPos : 1 ≤ (getCommitteeCountPerSlot config headState epoch fork).toNat *
        preset.SLOTS_PER_EPOCH.toNat := Nat.mul_pos perPos positive
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ countPos) fits
  have small := length_getActiveValidatorIndices_le_of_attesterShuffle shuffleOk
  have rounds := shuffleRoundCount_le_of_attesterShuffle shuffleOk
  have slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by omega
  -- The committees of the epoch hold the validator, at a slot of the epoch.
  obtain ⟨slot, index, found, slotEpoch, below, foundOk, member⟩ :=
    exists_mem_getBeaconCommittee valid indicesFit seedOk (by
      intro zero
      rw [zero] at positive
      simp at positive) slotsFit small rounds fits active
  have slotNat := congrArg UInt64.toNat slotEpoch
  rw [epochOf] at slotNat
  have slotLow : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat := by
    rw [← slotNat]
    exact Nat.div_mul_le_self _ _
  have slotHigh : slot.toNat < (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← slotNat]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) positive
  exact mem_getCommitteesBetweenSlots computed (UInt64.le_iff_toNat_le.mpr (by omega))
    (UInt64.le_iff_toNat_le.mpr (by omega)) stateOk (slotEpoch ▸ below) foundOk member

/-- A validator active in an epoch and outside the committees of a range is in those after it. -/
theorem mem_getCommitteesBetweenSlots_of_not_mem {head : Root}
    {startSlot endSlot nextSlot lastSlot : Slot}
    {participants remaining : Std.TreeSet ValidatorIndex} {headState : BeaconState preset fork}
    {epoch : Epoch} {validator : ValidatorIndex} (valid : config.CommitteeCountsValid preset)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The committees are read in the state `headState` of the head.
    (stateOk : store.blockState fork head = .ok headState)
    -- The committees of the range from `startSlot` to `endSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots config fork head startSlot endSlot =
      .ok participants)
    -- The slots after the range run from the next slot to a last slot.
    (next : nextSlot.toNat = endSlot.toNat + 1)
    -- The committees of the slots from `nextSlot` to `lastSlot` are `remaining`.
    (remainingOk : store.getCommitteesBetweenSlots config fork head nextSlot lastSlot =
      .ok remaining)
    -- The range starts at the first slot of the epoch or before it.
    (low : startSlot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slots after the range end at the last slot of the epoch or after it.
    (high : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ lastSlot.toNat + 1)
    -- The validator is active in the epoch, in the head state.
    (active : validator ∈ getActiveValidatorIndices headState epoch)
    -- The validator is not in the committees of the range.
    (outside : validator ∉ participants) :
    -- The validator is in the committees of the slots after the range.
    validator ∈ remaining := by
  -- The two reads join into one from the first slot to the last.
  obtain ⟨after, afterOk, -⟩ := bind_ok_iff.mp remainingOk
  obtain ⟨whole, wholeOk⟩ := getCommitteesBetweenSlots_ok_of_slots (first := startSlot)
    (mapError_ok_iff.mp afterOk) fun slot atLeast atMost => by
      by_cases before : slot ≤ endSlot
      · exact getSlotCommittee_ok_of_getCommitteesBetweenSlots participantsOk atLeast before
      · have later := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp before)
        exact getSlotCommittee_ok_of_getCommitteesBetweenSlots remainingOk
          (UInt64.le_iff_toNat_le.mpr (by omega)) atMost
  -- The committees of the epoch hold the validator, at a slot of that joined read.
  obtain ⟨slot, atLeast, atMost, committee, committeeOk, inCommittee⟩ :=
    (mem_getCommitteesBetweenSlots_iff wholeOk validator).mp
      (mem_getCommitteesBetweenSlots_of_active valid positive wholeOk
        (blockState_ok_iff.mp stateOk) low high active)
  by_cases before : slot ≤ endSlot
  · -- A slot of the range would put the validator among its participants.
    exact absurd ((mem_getCommitteesBetweenSlots_iff participantsOk validator).mpr
      ⟨slot, atLeast, before, committee, committeeOk, inCommittee⟩) outside
  · have later := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp before)
    exact (mem_getCommitteesBetweenSlots_iff remainingOk validator).mpr
      ⟨slot, UInt64.le_iff_toNat_le.mpr (by omega), atMost, committee, committeeOk, inCommittee⟩

/-- Two head states with the same committees of a slot's epoch read the same members for it. -/
theorem getSlotCommittee_congr {store other : Store preset} {head otherHead : Root}
    -- Two stores, a head in each, their two states and a slot.
    {headState otherState : BeaconState preset fork} {slot : Slot}
    -- The first store holds the state of its head.
    (stateOk : store.blockStates[head]? = some ⟨fork, headState⟩)
    -- The other store holds the state of its head.
    (otherOk : other.blockStates[otherHead]? = some ⟨fork, otherState⟩)
    -- The two states give the same beacon committees at each slot of the epoch of the slot.
    (kept : CommitteesKept config (computeEpochAtSlot preset slot) headState otherState)
    -- The two states give the same count of committees per slot for that epoch.
    (count : getCommitteeCountPerSlot config otherState (computeEpochAtSlot preset slot) =
      getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot)) :
    -- The rule reads the same result for the slot from both heads.
    other.getSlotCommittee config fork otherHead slot =
        store.getSlotCommittee config fork head slot := by
  simp only [Store.getSlotCommittee, Store.forkedBlockState_ok_iff.mpr stateOk,
    Store.forkedBlockState_ok_iff.mpr otherOk, bind, Except.bind, count]
  exact foldlM_congr_mem _ _ fun index _ acc => by rw [kept slot index.toUInt64 rfl]

/-- Two head states with the same committees on the epochs of a range read the same members. -/
theorem getCommitteesBetweenSlots_congr {store other : Store preset}
    -- Two stores, a head in each, their two states, and a range from `first` to `last`.
    {head otherHead : Root} {headState otherState : BeaconState preset fork}
    {first last : Slot}
    -- The first store holds the state of its head.
    (stateOk : store.blockStates[head]? = some ⟨fork, headState⟩)
    -- The other store holds the state of its head.
    (otherOk : other.blockStates[otherHead]? = some ⟨fork, otherState⟩)
    -- The two states agree at each slot from `first` to `last`, both included.
    (agree : ∀ slot, first ≤ slot → slot ≤ last →
      -- They give the same beacon committees at each slot of its epoch.
      CommitteesKept config (computeEpochAtSlot preset slot) headState otherState ∧
      -- They give the same count of committees per slot for that epoch.
      getCommitteeCountPerSlot config otherState (computeEpochAtSlot preset slot) =
        getCommitteeCountPerSlot config headState (computeEpochAtSlot preset slot)) :
    -- The rule reads the same result for the range from both heads.
    other.getCommitteesBetweenSlots config fork otherHead first last =
      store.getCommitteesBetweenSlots config fork head first last := by
  unfold getCommitteesBetweenSlots
  cases afterOk : (Uint64.addChecked last 1).mapError ForkChoiceError.arith with
  | error _ => rfl
  | ok afterLast =>
    simp only [bind, Except.bind]
    refine foldlM_congr_mem _ _ fun offset member acc => ?_
    obtain ⟨low, high⟩ := (exists_offset_eq_iff (mapError_ok_iff.mp afterOk)).mp
      ⟨offset, member, rfl⟩
    obtain ⟨kept, count⟩ := agree _ low high
    rw [getSlotCommittee_congr stateOk otherOk kept count]

/-- The adversary of a range reads the committee weight, its share, then the equivocators.

That holds for every input, errors included, so reading the members once changes nothing. -/
theorem computeAdversarialWeight_eq_spec {config : Config} {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork} {startSlot endSlot : Slot} :
    store.computeAdversarialWeight config fork head balanceSource startSlot endSlot = (do
      let w ← store.computeCommitteeWeightBetweenSlots config fork head balanceSource
          startSlot endSlot
      let s ← (Uint64.mulChecked (w / 100) config.CONFIRMATION_BYZANTINE_THRESHOLD).mapError .arith
      let e ← store.getEquivocationScore config fork head balanceSource startSlot endSlot
      return Uint64.saturatingSub s e) := by
  unfold computeAdversarialWeight computeCommitteeWeightBetweenSlots
  rcases pair :
      store.computeCommitteeWeightAndMembers config fork head balanceSource startSlot endSlot with
    _ | ⟨w, _ | m⟩
  · rfl
  · simp only [bind, Except.bind, pure, Except.pure, getEquivocationScore]
    split <;> try rfl
    split <;> rfl
  · have := getCommitteesBetweenSlots_of_computeCommitteeWeightAndMembers pair
    simp [bind, Except.bind, pure, Except.pure, getEquivocationScore, this]

/-- A range of slots that starts after it ends has no adversarial weight.

This serves the case of arXiv 2405.00549v4, Definition 5, with no empty slot. -/
theorem computeAdversarialWeight_of_gt {config : Config} {head : Root}
    {stateFork : Fork} {balanceSource : BeaconState preset stateFork} {startSlot endSlot : Slot}
    (empty : endSlot < startSlot) :
    store.computeAdversarialWeight config fork head balanceSource startSlot endSlot = .ok 0 := by
  have noMember : (∅ : Std.TreeSet ValidatorIndex).toList = [] := rfl
  have noShare : Uint64.mulChecked (0 / 100) config.CONFIRMATION_BYZANTINE_THRESHOLD = .ok 0 := by
    rw [Uint64.mulChecked_ok_iff]
    simp
  have noScore : store.getEquivocationScoreOf balanceSource ∅ = .ok 0 := by
    unfold getEquivocationScoreOf
    rw [noMember]
    obtain ⟨out, filtered⟩ := filterM_exists_ok
      (test := fun v : ValidatorIndex => do
        return isActiveValidator (← validatorAt balanceSource v) (getCurrentEpoch balanceSource))
      (list := []) (by simp)
    have emptyOut := List.eq_nil_of_sublist_nil (sublist_of_filterM_ok filtered)
    simp only [List.filter_nil]
    rw [filtered, emptyOut]
    simp only [bind, Except.bind, sumGwei_nil]
  rw [computeAdversarialWeight_eq_spec, computeCommitteeWeightBetweenSlots_of_gt empty]
  simp only [getEquivocationScore, getCommitteesBetweenSlots_of_gt empty, noShare, noScore, bind,
    Except.bind, pure, Except.pure, Except.mapError]
  rfl

/-- At each slot the tracked heads move on: the current head becomes the previous one. -/
theorem updateFastConfirmationVariables_heads {fcr after : FastConfirmationStore} {head : Root}
    (updated : store.updateFastConfirmationVariables config fcr head = .ok after) :
    (after.previousSlotHead, after.currentSlotHead) = (fcr.currentSlotHead, head) := by
  unfold updateFastConfirmationVariables at updated
  simp only [bind_ok_iff] at updated
  obtain ⟨_, -, _, -, _, -, updated⟩ := updated
  split at updated <;> simp only [bind_ok_iff] at updated <;>
    obtain ⟨_, -, updated⟩ := updated <;> split at updated <;>
    (simp only [pure, Except.pure, Except.ok.injEq] at updated; subst updated; rfl)

/-- The update of the tracked variables leaves the confirmed block as it was. -/
theorem updateFastConfirmationVariables_confirmedRoot {fcr after : FastConfirmationStore}
    {head : Root}
    (updated : store.updateFastConfirmationVariables config fcr head = .ok after) :
    after.confirmedRoot = fcr.confirmedRoot := by
  unfold updateFastConfirmationVariables at updated
  simp only [bind_ok_iff] at updated
  obtain ⟨_, -, _, -, _, -, updated⟩ := updated
  split at updated <;> simp only [bind_ok_iff] at updated <;>
    obtain ⟨_, -, updated⟩ := updated <;> split at updated <;>
    (simp only [pure, Except.pure, Except.ok.injEq] at updated; subst updated; rfl)

/-- The update of the tracked variables sets the checkpoints by the epoch boundaries. -/
theorem updateFastConfirmationVariables_checkpoints
    -- The tracked variables before and after, and a head.
    {fcr after : FastConfirmationStore} {head : Root}
    -- The update with that head succeeds.
    (updated : store.updateFastConfirmationVariables config fcr head = .ok after) :
    -- The store reads a current slot `slot`, with the four facts below.
    ∃ slot, store.getCurrentSlot config = .ok slot ∧
      -- Suppose that `slot` is the last slot of an epoch, so its successor starts an epoch.
      (∀ next, Uint64.addChecked slot 1 = .ok next →
        isStartSlotAtEpoch preset next = .ok true →
        -- Then the greatest unrealized checkpoint is the store's unrealized justified checkpoint.
        after.previousEpochGreatestUnrealizedCheckpoint = store.unrealizedJustifiedCheckpoint) ∧
      -- Suppose instead that the successor of `slot` starts no epoch.
      (∀ next, Uint64.addChecked slot 1 = .ok next →
        isStartSlotAtEpoch preset next = .ok false →
        -- Then the greatest unrealized checkpoint stays.
        after.previousEpochGreatestUnrealizedCheckpoint =
          fcr.previousEpochGreatestUnrealizedCheckpoint) ∧
      -- Suppose that `slot` is the first slot of an epoch.
      (isStartSlotAtEpoch preset slot = .ok true →
        -- Then the current observed justified checkpoint takes the new greatest unrealized one.
        after.currentEpochObservedJustifiedCheckpoint =
          after.previousEpochGreatestUnrealizedCheckpoint ∧
        -- The previous observed justified checkpoint takes the old current one.
        after.previousEpochObservedJustifiedCheckpoint =
          fcr.currentEpochObservedJustifiedCheckpoint) ∧
      -- Suppose that `slot` starts no epoch.
      (isStartSlotAtEpoch preset slot = .ok false →
        -- Then the current observed justified checkpoint stays.
        after.currentEpochObservedJustifiedCheckpoint =
          fcr.currentEpochObservedJustifiedCheckpoint ∧
        -- The previous observed justified checkpoint stays too.
        after.previousEpochObservedJustifiedCheckpoint =
          fcr.previousEpochObservedJustifiedCheckpoint) := by
  unfold updateFastConfirmationVariables at updated
  simp only [bind_ok_iff] at updated
  obtain ⟨slot, slotOk, next, nextOk, nextStart, nextStartOk, updated⟩ := updated
  have nextOk := mapError_ok_iff.mp nextOk
  refine ⟨slot, slotOk, ?_⟩
  split at updated <;> simp only [bind_ok_iff] at updated <;>
    obtain ⟨atStart, atStartOk, updated⟩ := updated <;> split at updated <;>
    simp only [pure, Except.pure, Except.ok.injEq] at updated <;> subst updated <;>
    simp_all

/-- A restart keeps the old confirmed block, or takes the block confirmed before the restart. -/
theorem getRestartResilientConfirmedRoot_eq_or {fcr : FastConfirmationStore}
    {head rootBeforeRestart root : Root}
    (restarted : store.getRestartResilientConfirmedRoot config fork fcr head rootBeforeRestart =
      .ok root) :
    root = fcr.confirmedRoot ∨ root = rootBeforeRestart := by
  unfold getRestartResilientConfirmedRoot at restarted
  simp only [bind_ok_iff] at restarted
  obtain ⟨_, -, _, -, restarted⟩ := restarted
  split at restarted
  · simp only [pure, Except.pure, Except.ok.injEq] at restarted
    exact Or.inl restarted.symm
  · simp only [bind_ok_iff] at restarted
    obtain ⟨_, -, restarted⟩ := restarted
    split at restarted
    · simp only [pure, Except.pure, Except.ok.injEq] at restarted
      exact Or.inl restarted.symm
    · simp only [bind_ok_iff] at restarted
      obtain ⟨_, -, restarted⟩ := restarted
      split at restarted
      · simp only [pure, Except.pure, Except.ok.injEq] at restarted
        exact Or.inl restarted.symm
      · simp only [pure, Except.pure, Except.ok.injEq] at restarted
        exact Or.inr restarted.symm

/-- Whether a block is due for finality, once the block and the current slot are known. -/
theorem blockShouldBeFinalized_eq_ok_iff {root : Root} {block : ForkedBeaconBlock preset}
    -- A block, the current slot and a verdict.
    {currentSlot : Slot} {due : Bool}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- The store holds the block at the root.
    (stored : store.blocks[root]? = some block)
    -- The store reads the current slot `currentSlot`.
    (now : store.getCurrentSlot config = .ok currentSlot) :
    -- The test gives the verdict exactly when the facts below hold.
    store.blockShouldBeFinalized config root = .ok due ↔
      -- The slot of the block plus the length of an epoch is below `2^64`.
      block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- The first slot two epochs after the block's next checkpoint epoch is below `2^64`.
        ((block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat +
          2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- The block is due exactly when that slot is at most the current slot.
        (due = true ↔
          ((block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat +
            2) * preset.SLOTS_PER_EPOCH.toNat ≤ currentSlot.toNat) := by
  -- The next checkpoint is at the first epoch that starts at or after the slot of the block.
  have spe : 0 < preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp positive
  unfold blockShouldBeFinalized
  simp only [Store.block, stored, now, bind, Except.bind, pure, Except.pure, Except.mapError]
  by_cases sumFits : block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  case neg => simp [Uint64.addChecked, sumFits]
  have oneLe : (1 : UInt64) ≤ block.slot + preset.SLOTS_PER_EPOCH :=
    UInt64.le_iff_toNat_le.mpr (by rw [Uint64.toNat_add_of_lt sumFits]; simp; omega)
  have lastValue : (block.slot + preset.SLOTS_PER_EPOCH - 1).toNat =
      block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ oneLe, Uint64.toNat_add_of_lt sumFits]
    rfl
  simp only [Uint64.addChecked_of_lt sumFits, Uint64.subChecked, oneLe, ↓reduceIte, sumFits,
    true_and]
  generalize block.slot + preset.SLOTS_PER_EPOCH - 1 = last at lastValue ⊢
  have epochValue : (computeEpochAtSlot preset last).toNat =
      (block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat := by
    rw [computeEpochAtSlot, UInt64.toNat_div, lastValue]
  generalize computeEpochAtSlot preset last = epoch at epochValue ⊢
  rw [← epochValue]
  by_cases epochFits : epoch.toNat + 2 < 2 ^ 64
  case neg =>
    have tooLarge : 2 ^ 64 ≤ (epoch.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ spe)
    simp [Uint64.addChecked, epochFits, Nat.not_lt.mpr tooLarge]
  have twoFits : epoch.toNat + (2 : UInt64).toNat < 2 ^ 64 := epochFits
  have nextValue : (epoch + 2).toNat = epoch.toNat + 2 := Uint64.toNat_add_of_lt twoFits
  simp only [Uint64.addChecked_of_lt twoFits, computeStartSlotAtEpoch]
  by_cases productFits : (epoch.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  case neg => simp [Uint64.mulChecked, nextValue, productFits]
  rw [← nextValue] at productFits
  rw [Uint64.mulChecked_of_lt productFits]
  have startValue : ((epoch + 2) * preset.SLOTS_PER_EPOCH).toNat =
      (epoch + 2).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt productFits]
  rw [nextValue] at startValue productFits
  simp only [UInt64.le_iff_toNat_le, startValue, Except.ok.injEq, productFits, true_and]
  cases due <;> simp

/-- The confirmed block after a restart, once the two blocks and the current slot are known. -/
theorem getRestartResilientConfirmedRoot_eq_ok_iff {fcr : FastConfirmationStore}
    {head rootBeforeRestart root : Root} {before confirmed : ForkedBeaconBlock preset}
    {currentSlot : Slot}
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- The store holds the block `before`, confirmed before the restart, at its root.
    (storedBefore : store.blocks[rootBeforeRestart]? = some before)
    -- The store holds the block `confirmed` at the confirmed root.
    (storedConfirmed : store.blocks[fcr.confirmedRoot]? = some confirmed)
    -- The current slot of the store is `currentSlot`.
    (now : store.getCurrentSlot config = .ok currentSlot) :
    -- The restart gives `root` exactly when the cases below allow it.
    store.getRestartResilientConfirmedRoot config fork fcr head rootBeforeRestart = .ok root ↔
      -- First, a block `before` at no later slot than the confirmed block leaves it in place.
      if before.slot.toNat ≤ confirmed.slot.toNat then root = fcr.confirmedRoot
      -- For a newer block, the restart fails when the test of finality overflows.
      else before.slot.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- The slot from which the block is due for finality also fits in 64 bits.
        ((before.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat +
          2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        -- Second, a block due for finality by the current slot leaves the confirmed block in place.
        if ((before.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) / preset.SLOTS_PER_EPOCH.toNat +
            2) * preset.SLOTS_PER_EPOCH.toNat ≤ currentSlot.toNat then root = fcr.confirmedRoot
        -- For a newer block not yet due, the restart fails when the test of the chain fails.
        else ∃ onChain,
          -- The chain test from the head gives `onChain`; from Gloas it ignores the payload status.
          store.isAncestor fork { root := head } { root := rootBeforeRestart } = .ok onChain ∧
            -- Third, the block `before` replaces the confirmed block exactly when on that chain.
            root = if onChain then rootBeforeRestart else fcr.confirmedRoot := by
  unfold getRestartResilientConfirmedRoot
  simp only [Store.block, storedBefore, storedConfirmed, bind, Except.bind, pure, Except.pure]
  by_cases older : before.slot.toNat ≤ confirmed.slot.toNat
  · have older' : before.slot ≤ confirmed.slot := UInt64.le_iff_toNat_le.mpr older
    simp only [older', older, ↓reduceIte, Except.ok.injEq]
    exact eq_comm
  have newer : ¬before.slot ≤ confirmed.slot := mt UInt64.le_iff_toNat_le.mp older
  simp only [newer, older, ↓reduceIte]
  cases finalized : store.blockShouldBeFinalized config rootBeforeRestart with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨sumFits, startFits, -⟩
    have computed := (blockShouldBeFinalized_eq_ok_iff positive storedBefore now).mpr
      ⟨sumFits, startFits, decide_eq_true_iff⟩
    rw [finalized] at computed
    cases computed
  | ok due =>
    obtain ⟨sumFits, startFits, value⟩ :=
      (blockShouldBeFinalized_eq_ok_iff positive storedBefore now).mp finalized
    simp only [sumFits, startFits, true_and]
    by_cases late : ((before.slot.toNat + preset.SLOTS_PER_EPOCH.toNat - 1) /
        preset.SLOTS_PER_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤ currentSlot.toNat
    · simp only [late, value.mpr late, ↓reduceIte, Except.ok.injEq]
      exact eq_comm
    · have notDue : due = false := by simpa [late] using value
      simp only [late, notDue, Bool.false_eq_true, ↓reduceIte]
      cases ancestor : store.isAncestor fork ⟨head, .pending⟩ ⟨rootBeforeRestart, .pending⟩ with
      | error e => simp
      | ok onChain => cases onChain <;> simp [eq_comm]

/-- The fast confirmation of a slot records the head of the store as the head of the slot.

The head of the slot before becomes the previous head.

This holds at every fork. -/
theorem onFastConfirmation_heads {fcr after : FastConfirmationStore}
    (confirmed : store.onFastConfirmation config optimistic fcr = .ok after) :
    ∃ head, store.getHead config fork = .ok head ∧
      (after.previousSlotHead, after.currentSlotHead) = (fcr.currentSlotHead, head.root) := by
  unfold onFastConfirmation at confirmed
  simp only [bind_ok_iff] at confirmed
  obtain ⟨head, found, updated, update, root, -, confirmed⟩ := confirmed
  simp only [pure, Except.pure, Except.ok.injEq] at confirmed
  subst confirmed
  exact ⟨head, found, updateFastConfirmationVariables_heads (after := updated) update⟩

/-- A fast confirmation sets the checkpoints as the update of the tracked variables does. -/
theorem onFastConfirmation_checkpoints {fcr after : FastConfirmationStore}
    -- The fast confirmation of the slot succeeds.
    (confirmed : store.onFastConfirmation config optimistic fcr = .ok after) :
    -- The store reads a current slot `slot`, with the four facts below.
    ∃ slot, store.getCurrentSlot config = .ok slot ∧
      -- Suppose that `slot` is the last slot of an epoch, so its successor starts an epoch.
      (∀ next, Uint64.addChecked slot 1 = .ok next →
        isStartSlotAtEpoch preset next = .ok true →
        -- Then the greatest unrealized checkpoint is the store's unrealized justified checkpoint.
        after.previousEpochGreatestUnrealizedCheckpoint = store.unrealizedJustifiedCheckpoint) ∧
      -- Suppose instead that the successor of `slot` starts no epoch.
      (∀ next, Uint64.addChecked slot 1 = .ok next →
        isStartSlotAtEpoch preset next = .ok false →
        -- Then the greatest unrealized checkpoint stays.
        after.previousEpochGreatestUnrealizedCheckpoint =
          fcr.previousEpochGreatestUnrealizedCheckpoint) ∧
      -- Suppose that `slot` is the first slot of an epoch.
      (isStartSlotAtEpoch preset slot = .ok true →
        -- Then the current observed justified checkpoint takes the new greatest unrealized one.
        after.currentEpochObservedJustifiedCheckpoint =
          after.previousEpochGreatestUnrealizedCheckpoint ∧
        -- The previous observed justified checkpoint takes the old current one.
        after.previousEpochObservedJustifiedCheckpoint =
          fcr.currentEpochObservedJustifiedCheckpoint) ∧
      -- Suppose that `slot` starts no epoch.
      (isStartSlotAtEpoch preset slot = .ok false →
        -- Then the current observed justified checkpoint stays.
        after.currentEpochObservedJustifiedCheckpoint =
          fcr.currentEpochObservedJustifiedCheckpoint ∧
        -- The previous observed justified checkpoint stays too.
        after.previousEpochObservedJustifiedCheckpoint =
          fcr.previousEpochObservedJustifiedCheckpoint) := by
  unfold onFastConfirmation at confirmed
  simp only [bind_ok_iff] at confirmed
  obtain ⟨head, -, updated, update, root, -, confirmed⟩ := confirmed
  simp only [pure, Except.pure, Except.ok.injEq] at confirmed
  subst confirmed
  exact updateFastConfirmationVariables_checkpoints (after := updated) update

/-- The execution block of a block of the store is read at the fork of that block. -/
theorem executionBlockHashAt_eq {root : Root} {bellatrix : .bellatrix ≤ fork} {blockFork : Fork}
    {block : BeaconBlock preset blockFork} (held : store.blocks[root]? = some ⟨blockFork, block⟩) :
    store.executionBlockHashAt root bellatrix =
      .ok (if gloas : .glamsterdam ≤ blockFork then
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
        else if merged : .bellatrix ≤ blockFork then
          (block.body.executionPayload ⟨merged, Nat.lt_of_not_le gloas⟩).blockHash
        else ZERO_HASH) := by
  unfold executionBlockHashAt Store.block
  simp only [held, bind, Except.bind, pure, Except.pure]
  by_cases gloas : .glamsterdam ≤ blockFork <;> by_cases merged : .bellatrix ≤ blockFork <;>
    simp [gloas, merged]

/-- Before Gloas the execution block of a block of the store is its payload. -/
theorem executionBlockHashAt_of_lt {root : Root} {bellatrix : .bellatrix ≤ fork}
    (before : fork < .glamsterdam)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset}, store.blocks[root]? = some block →
      block.fork = fork) :
    store.executionBlockHashAt root bellatrix =
      (fun block => (block.body.executionPayload ⟨bellatrix, before⟩).blockHash) <$>
        store.blockAt fork root := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le.mpr before
  unfold executionBlockHashAt Store.blockAt Store.block
  cases held : store.blocks[root]? with
  | none => rfl
  | some block =>
    obtain ⟨blockFork, value⟩ := block
    obtain rfl : blockFork = fork := atFork held
    simp [notGloas, bellatrix, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- From Gloas the execution block of a block of the store is the parent payload of its bid. -/
theorem executionBlockHashAt_of_gloas {root : Root} {bellatrix : .bellatrix ≤ fork}
    (gloas : .glamsterdam ≤ fork)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset}, store.blocks[root]? = some block →
      block.fork = fork) :
    store.executionBlockHashAt root bellatrix =
      (fun block => (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) <$>
        store.blockAt fork root := by
  unfold executionBlockHashAt Store.blockAt Store.block
  cases held : store.blocks[root]? with
  | none => rfl
  | some block =>
    obtain ⟨blockFork, value⟩ := block
    obtain rfl : blockFork = fork := atFork held
    simp [gloas, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- Before Gloas the safe execution block is the payload of the confirmed block. -/
theorem getSafeExecutionBlockHash_of_lt {fcr : FastConfirmationStore}
    {bellatrix : .bellatrix ≤ fork} (before : fork < .glamsterdam)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset}, store.blocks[fcr.confirmedRoot]? = some block →
      block.fork = fork) :
    store.getSafeExecutionBlockHash fcr bellatrix =
      (fun block => (block.body.executionPayload ⟨bellatrix, before⟩).blockHash) <$>
        store.blockAt fork fcr.confirmedRoot :=
  store.executionBlockHashAt_of_lt before atFork

/-- From Gloas the safe execution block is the parent payload of the bid of the confirmed block. -/
theorem getSafeExecutionBlockHash_of_gloas {fcr : FastConfirmationStore}
    {bellatrix : .bellatrix ≤ fork} (gloas : .glamsterdam ≤ fork)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset}, store.blocks[fcr.confirmedRoot]? = some block →
      block.fork = fork) :
    store.getSafeExecutionBlockHash fcr bellatrix =
      (fun block => (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) <$>
        store.blockAt fork fcr.confirmedRoot :=
  store.executionBlockHashAt_of_gloas gloas atFork

/-- Before Gloas the finalized execution block is the payload of the finalized block. -/
theorem getFinalizedExecutionBlockHash_of_lt {bellatrix : .bellatrix ≤ fork}
    (before : fork < .glamsterdam)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset},
      store.blocks[store.finalizedCheckpoint.root]? = some block → block.fork = fork) :
    store.getFinalizedExecutionBlockHash bellatrix =
      (fun block => (block.body.executionPayload ⟨bellatrix, before⟩).blockHash) <$>
        store.blockAt fork store.finalizedCheckpoint.root :=
  store.executionBlockHashAt_of_lt before atFork

/-- From Gloas the finalized execution block is the parent payload of the finalized bid. -/
theorem getFinalizedExecutionBlockHash_of_gloas {bellatrix : .bellatrix ≤ fork}
    (gloas : .glamsterdam ≤ fork)
    -- A block that the store holds for the root is of the fork of the rule.
    (atFork : ∀ {block : ForkedBeaconBlock preset},
      store.blocks[store.finalizedCheckpoint.root]? = some block → block.fork = fork) :
    store.getFinalizedExecutionBlockHash bellatrix =
      (fun block => (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) <$>
        store.blockAt fork store.finalizedCheckpoint.root :=
  store.executionBlockHashAt_of_gloas gloas atFork

end Store

end EthLib.Consensus
