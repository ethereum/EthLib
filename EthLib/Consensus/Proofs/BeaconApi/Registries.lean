module

public import EthLib.Base.Proofs.List
public import EthLib.Consensus.BeaconApi.Registries

/-!
# Proofs: the registry answers of the Beacon API

An entry is in the validators answer exactly when four conditions hold.

The request names its index.

Its record and its balance are those of the state.

Its status is the status at the current epoch, and it passes the filter.

An empty request names every validator.

Otherwise an identifier names an index by its value, or by the public key of its validator.

Each index appears at most once, so the entries of an answer fix it up to order.

The balances and identities answers follow the same rule, without a filter.

A status filter keeps the entries of the unfiltered validators answer that pass it.

The balances and identities answers are the unfiltered validators answer, cut to their fields.

For the identities answer this needs a balance for every validator.

The builders answer follows the same rule, with a filter on the status of a builder.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork}

/-- An index names itself when it is below the size of the registry, and nothing otherwise. -/
theorem resolveValidatorId_index {state : BeaconState preset fork} {i index : ValidatorIndex} :
    resolveValidatorId state (.index i) = some index ↔
      i = index ∧ index.toNat < state.validators.data.size := by
  simp only [resolveValidatorId]
  split
  · constructor
    · intro h
      cases h
      exact ⟨rfl, by assumption⟩
    · rintro ⟨rfl, _⟩
      rfl
  · simp only [reduceCtorEq, false_iff, not_and]
    intro h; subst h; omega

/-- A public key names the first position of the registry whose validator holds it. -/
theorem resolveValidatorId_pubkey {state : BeaconState preset fork} {pubkey : BLSPubkey}
    {index : ValidatorIndex} :
    -- The key names the index exactly when the parts below hold.
    resolveValidatorId state (.pubkey pubkey) = some index ↔
      -- The registry holds a validator at some position.
      ∃ position validator, state.validators.data[position]? = some validator ∧
        -- That validator holds the key.
        validator.pubkey = pubkey ∧
        -- No validator at an earlier position holds it.
        (∀ j < position, ∀ other, state.validators.data[j]? = some other →
          other.pubkey ≠ pubkey) ∧
        -- The index is that position, as a 64-bit number.
        index = UInt64.ofNat position := by
  simp only [resolveValidatorId, Option.map_eq_some_iff, Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨n, ⟨hn, hp, hbefore⟩, rfl⟩
    refine ⟨n, _, Array.getElem?_eq_getElem hn, by simpa using hp, ?_, rfl⟩
    intro j hj other hother
    have hjn : j < state.validators.data.size := by omega
    rw [Array.getElem?_eq_getElem hjn] at hother
    cases hother
    simpa using hbefore j hj
  · rintro ⟨n, validator, hv, hp, hbefore, rfl⟩
    have hn := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨n, ⟨hn, ?_, ?_⟩, rfl⟩
    · have := (Array.getElem?_eq_some_iff.mp hv).2
      simpa [this] using hp
    · intro j hj
      have := hbefore j hj _ (Array.getElem?_eq_getElem (by omega))
      simpa using this

/-- A public key that some validator of the registry holds names a validator. -/
theorem resolveValidatorId_pubkey_isSome {state : BeaconState preset fork} {pubkey : BLSPubkey}
    (held : ∃ validator ∈ state.validators.data, validator.pubkey = pubkey) :
    (resolveValidatorId state (.pubkey pubkey)).isSome := by
  obtain ⟨validator, inside, rfl⟩ := held
  obtain ⟨i, lt, read⟩ := Array.mem_iff_getElem.mp inside
  simp only [resolveValidatorId, Option.isSome_map, Array.findIdx?_isSome]
  exact Array.any_eq_true.mpr ⟨i, lt, by simp [read]⟩

/-- An empty request selects every index below the size, and any other request each named index. -/
private theorem mem_selectIndices {size : Nat} {resolve : ValidatorId → Option UInt64}
    {ids : List ValidatorId} {index : UInt64} :
    index ∈ selectIndices size resolve ids ↔
      (ids = [] ∧ index.toNat < size) ∨ ∃ id ∈ ids, resolve id = some index := by
  unfold selectIndices
  by_cases hids : ids = []
  · subst hids
    simp only [List.isEmpty_nil, ite_true, List.mem_map, List.mem_range, List.not_mem_nil,
      or_false, true_and, exists_false, false_and]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have := UInt64.toNat_ofNat_le (n := n)
      omega
    · intro h
      have := index.toNat_lt_size
      exact ⟨index.toNat, by omega, by simp⟩
  · have : ids.isEmpty = false := by simpa using hids
    simp [this, hids, List.mem_mergeSort, List.mem_eraseDups, List.mem_filterMap]

/-- A selection holds each index at most once. -/
private theorem selectIndices_nodup (size : Nat) (resolve : ValidatorId → Option UInt64)
    (ids : List ValidatorId) : (selectIndices size resolve ids).Nodup := by
  unfold selectIndices
  split
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hne h
    have ha := List.mem_range.mp ha
    have hb := List.mem_range.mp hb
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at this
    omega
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _)

/-- The selection of one identifier is the index that it names, or nothing. -/
private theorem selectIndices_single (size : Nat) (resolve : ValidatorId → Option UInt64)
    (id : ValidatorId) : selectIndices size resolve [id] = (resolve id).toList := by
  unfold selectIndices
  cases h : resolve id <;> simp [h, List.eraseDups_cons, List.eraseDups_nil]

/-- An empty request selects every index of the registry.

Otherwise it selects each index that one of its identifiers names. -/
theorem mem_selectValidators {state : BeaconState preset fork} {ids : List ValidatorId}
    {index : ValidatorIndex} :
    index ∈ selectValidators state ids ↔
      (ids = [] ∧ index.toNat < state.validators.data.size) ∨
        ∃ id ∈ ids, resolveValidatorId state id = some index :=
  mem_selectIndices

/-- A request selects each index at most once. -/
theorem selectValidators_nodup (state : BeaconState preset fork) (ids : List ValidatorId) :
    (selectValidators state ids).Nodup :=
  selectIndices_nodup _ _ _

/-- The validators answer holds each requested index that has a balance and passes the filter. -/
theorem stateValidators_mem {state : BeaconState preset fork} {ids : List ValidatorId}
    {filter : StatusFilter} {entry : ValidatorResponse} :
    -- The answer holds the entry exactly when the parts below hold.
    entry ∈ stateValidators state ids filter ↔
      -- With no identifiers, any index of the registry is requested; else one names the index.
      ((ids = [] ∧ entry.index.toNat < state.validators.data.size) ∨
          ∃ id ∈ ids, resolveValidatorId state id = some entry.index) ∧
        -- The entry has the record of the state at its index.
        state.validators.data[entry.index.toNat]? = some entry.validator ∧
        -- It has the balance of the state at its index.
        state.balances.data[entry.index.toNat]? = some entry.balance ∧
        -- Its status is that of the validator at the current epoch.
        entry.status = validatorStatus entry.validator entry.balance (getCurrentEpoch state) ∧
        -- That status passes the filter.
        filter.passes entry.status = true := by
  unfold stateValidators
  simp only [List.mem_filterMap, mem_selectValidators]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨validator, hv, balance, hb, h⟩ := h
    split at h
    · cases h
      exact ⟨ha, hv, hb, rfl, by assumption⟩
    · cases h
  · rintro ⟨ha, hv, hb, hs, hp⟩
    refine ⟨entry.index, ha, ?_⟩
    simp only [bind, Option.bind_eq_some_iff, hv, hb]
    cases entry
    simp_all

/-- The balance of each entry of the validators answer is the balance of its index. -/
theorem stateValidators_balance {state : BeaconState preset fork} {ids : List ValidatorId}
    {filter : StatusFilter} {entry : ValidatorResponse}
    (mem : entry ∈ stateValidators state ids filter) :
    state.balances.data[entry.index.toNat]? = some entry.balance :=
  (stateValidators_mem.mp mem).2.2.1

/-- When each row carries the index it came from, the response indices are a sublist. -/
private theorem responseIndices_sublist {κ α : Type} {indices : List κ}
    {emit : κ → Option α} {index : α → κ}
    (keeps : ∀ i row, emit i = some row → index row = i) :
    ((indices.filterMap emit).map index).Sublist indices := by
  -- Projecting the rows to their indices keeps exactly the indices that emit a row.
  rw [List.map_filterMap, filterMap_congr (g := Option.guard fun i => (emit i).isSome) ?_,
    List.filterMap_eq_filter]
  · exact List.filter_sublist
  · intro i _
    cases h : emit i with
    | none => simp [Option.guard, h]
    | some row => simp [Option.guard, h, keeps i row h]

/-- The validators answer has each index at most once. -/
theorem stateValidators_nodup (state : BeaconState preset fork) (ids : List ValidatorId)
    (filter : StatusFilter) :
    ((stateValidators state ids filter).map (·.index)).Nodup := by
  unfold stateValidators
  refine (responseIndices_sublist ?_).nodup (selectValidators_nodup state ids)
  intro i row emitted
  simp only [bind, Option.bind_eq_some_iff] at emitted
  obtain ⟨validator, _, balance, _, h⟩ := emitted
  split at h <;> cases h
  rfl

/-- The selection of one identifier is the index that it names, or nothing. -/
private theorem selectValidators_single (state : BeaconState preset fork) (id : ValidatorId) :
    selectValidators state [id] = (resolveValidatorId state id).toList :=
  selectIndices_single _ _ _

/-- The endpoint for one validator answers the entry of the index that the identifier names.

The entry has the record and the balance of the state, and the status at the current epoch. -/
theorem stateValidator_ok {state : BeaconState preset fork} {id : ValidatorId}
    {entry : ValidatorResponse} :
    stateValidator state id = .ok entry ↔
      resolveValidatorId state id = some entry.index ∧
        state.validators.data[entry.index.toNat]? = some entry.validator ∧
        state.balances.data[entry.index.toNat]? = some entry.balance ∧
        entry.status = validatorStatus entry.validator entry.balance (getCurrentEpoch state) := by
  unfold stateValidator
  unfold stateValidators
  rw [selectValidators_single]
  cases h : resolveValidatorId state id with
  | none => simp
  | some i =>
    simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil]
    cases hv : state.validators.data[i.toNat]? with
    | none => simp; intro hi; subst hi; simp_all
    | some validator =>
      cases hb : state.balances.data[i.toNat]? with
      | none => simp; intro hi; subst hi; simp_all
      | some balance =>
        simp only [bind, Option.bind_some, StatusFilter.passes, List.isEmpty_nil, Bool.true_or,
          ite_true, Except.ok.injEq, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, hv, hb, rfl⟩
        · rintro ⟨hi, hv', hb', hs⟩
          cases entry
          simp_all

/-- The balances answer holds each requested index that has a balance, with that balance. -/
theorem stateBalances_mem {state : BeaconState preset fork} {ids : List ValidatorId}
    {entry : ValidatorBalanceResponse} :
    entry ∈ stateBalances state ids ↔
      ((ids = [] ∧ entry.index.toNat < state.validators.data.size) ∨
          ∃ id ∈ ids, resolveValidatorId state id = some entry.index) ∧
        state.balances.data[entry.index.toNat]? = some entry.balance := by
  unfold stateBalances
  simp only [List.mem_filterMap, mem_selectValidators, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, balance, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨entry.index, ha, entry.balance, hb, rfl⟩

/-- The identities answer holds each requested index.

Its entry has the public key and the activation epoch of its validator. -/
theorem stateIdentities_mem {state : BeaconState preset fork} {ids : List ValidatorId}
    {entry : ValidatorIdentityResponse} :
    entry ∈ stateIdentities state ids ↔
      ((ids = [] ∧ entry.index.toNat < state.validators.data.size) ∨
          ∃ id ∈ ids, resolveValidatorId state id = some entry.index) ∧
        ∃ validator, state.validators.data[entry.index.toNat]? = some validator ∧
          entry.pubkey = validator.pubkey ∧ entry.activationEpoch = validator.activationEpoch := by
  unfold stateIdentities
  simp only [List.mem_filterMap, mem_selectValidators, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, validator, hv, rfl⟩
    exact ⟨ha, validator, hv, rfl, rfl⟩
  · rintro ⟨ha, validator, hv, hp, he⟩
    exact ⟨entry.index, ha, validator, hv, by cases entry; simp_all⟩

/-- The endpoint for one validator fails only with code 404. -/
theorem stateValidator_error_code {state : BeaconState preset fork} {id : ValidatorId}
    {error : ErrorMessage} (h : stateValidator state id = .error error) : error.code = 404 := by
  unfold stateValidator at h
  split at h
  · cases h
  · cases h
    rfl

/-- The balances answer has each index at most once. -/
theorem stateBalances_nodup (state : BeaconState preset fork) (ids : List ValidatorId) :
    ((stateBalances state ids).map (·.index)).Nodup := by
  unfold stateBalances
  refine (responseIndices_sublist ?_).nodup (selectValidators_nodup state ids)
  intro i row emitted
  obtain ⟨balance, _, rfl⟩ := Option.map_eq_some_iff.mp emitted
  rfl

/-- The identities answer has each index at most once. -/
theorem stateIdentities_nodup (state : BeaconState preset fork) (ids : List ValidatorId) :
    ((stateIdentities state ids).map (·.index)).Nodup := by
  unfold stateIdentities
  refine (responseIndices_sublist ?_).nodup (selectValidators_nodup state ids)
  intro i row emitted
  obtain ⟨validator, _, rfl⟩ := Option.map_eq_some_iff.mp emitted
  rfl

/-- The reader of a filter takes the name of each status. -/
theorem StatusName.parse_status_name (status : ValidatorStatus) :
    StatusName.parse status.name = .ok (.status status) := by
  cases status <;> rfl

/-- The reader of a filter takes the name of each group. -/
theorem StatusName.parse_group_name (group : CoarseStatus) :
    StatusName.parse group.name = .ok (.group group) := by
  cases group <;> rfl

/-- More than 64 identifiers in a query string give the error with code 414.

The [validators endpoint] allows 64 identifiers, and [answers 414] for too many.

[validators endpoint]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validators.yaml?plain=1#L23
[answers 414]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/beacon/states/validators.yaml?plain=1#L76
-/
theorem readValidatorIds_too_many {texts : List String} (long : texts.length > MAX_QUERY_IDS) :
    readValidatorIds true texts =
      .error { code := 414, message := "Too many validator IDs in request" } := by
  simp [readValidatorIds, long]

/-- An answer of the validators endpoint holds the same entries as the reference list. -/
theorem IsValidatorsAnswer.mem_iff {state : BeaconState preset fork} {ids : List ValidatorId}
    {filter : StatusFilter} {answer : List ValidatorResponse}
    (h : IsValidatorsAnswer state ids filter answer) {entry : ValidatorResponse} :
    entry ∈ answer ↔ entry ∈ stateValidators state ids filter :=
  List.Perm.mem_iff h

/-- An answer of the balances endpoint holds the same entries as the reference list. -/
theorem IsBalancesAnswer.mem_iff {state : BeaconState preset fork} {ids : List ValidatorId}
    {answer : List ValidatorBalanceResponse} (h : IsBalancesAnswer state ids answer)
    {entry : ValidatorBalanceResponse} : entry ∈ answer ↔ entry ∈ stateBalances state ids :=
  List.Perm.mem_iff h

/-- An answer of the identities endpoint holds the same entries as the reference list. -/
theorem IsIdentitiesAnswer.mem_iff {state : BeaconState preset fork} {ids : List ValidatorId}
    {answer : List ValidatorIdentityResponse} (h : IsIdentitiesAnswer state ids answer)
    {entry : ValidatorIdentityResponse} : entry ∈ answer ↔ entry ∈ stateIdentities state ids :=
  List.Perm.mem_iff h

/-! ## Builders -/

/-- The builders answer holds each requested builder whose status passes the filter. -/
theorem stateBuilders_mem {state : BeaconState preset fork}
    -- The state is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    {ids : List ValidatorId} {filter : List BuilderStatus} {entry : BuilderResponse} :
    -- The answer holds the entry exactly when the parts below hold.
    entry ∈ stateBuilders state gloas ids filter ↔
      -- With no identifiers, any index of the registry is requested; else one names the index.
      ((ids = [] ∧ entry.index.toNat < (state.builders gloas).data.size) ∨
          ∃ id ∈ ids, resolveBuilderId state gloas id = some entry.index) ∧
        -- The entry has the record of the state at its index.
        (state.builders gloas).data[entry.index.toNat]? = some entry.builder ∧
        -- Its status is the one that the state gives the builder.
        builderStatus state gloas entry.index = .ok entry.status ∧
        -- That status passes the filter.
        builderStatusPasses filter entry.status = true := by
  unfold stateBuilders
  simp only [List.mem_filterMap, mem_selectIndices]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨builder, hv, status, hs, h⟩ := h
    split at h
    · cases h
      refine ⟨ha, hv, ?_, by assumption⟩
      revert hs
      cases builderStatus state gloas a <;> simp [Except.toOption]
    · cases h
  · rintro ⟨ha, hv, hs, hp⟩
    refine ⟨entry.index, ha, ?_⟩
    simp only [bind, Option.bind_eq_some_iff, hv, hs, Except.toOption]
    cases entry
    simp_all

/-- The builders answer has each index at most once. -/
theorem stateBuilders_nodup (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (ids : List ValidatorId) (filter : List BuilderStatus) :
    ((stateBuilders state gloas ids filter).map (·.index)).Nodup := by
  unfold stateBuilders
  refine (responseIndices_sublist ?_).nodup (selectIndices_nodup _ _ _)
  intro i row emitted
  simp only [bind, Option.bind_eq_some_iff] at emitted
  obtain ⟨builder, _, status, _, h⟩ := emitted
  split at h <;> cases h
  rfl

/-- A status filter keeps the entries of the unfiltered builders answer that pass it. -/
theorem stateBuilders_eq_filter (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (ids : List ValidatorId) (filter : List BuilderStatus) :
    -- The answer with the filter is the unfiltered answer, filtered on the status of each entry.
    stateBuilders state gloas ids filter =
      (stateBuilders state gloas ids []).filter fun entry =>
        builderStatusPasses filter entry.status := by
  unfold stateBuilders
  rw [List.filter_filterMap]
  refine filterMap_congr fun index _ => ?_
  cases (state.builders gloas).data[index.toNat]? <;>
    cases (builderStatus state gloas index).toOption <;>
    simp [bind, builderStatusPasses, Option.filter]

/-- The three single-status builders answers partition the unfiltered builders answer. -/
theorem length_stateBuilders_partition (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (ids : List ValidatorId) :
    -- The pending, active and exited answers sum to the length of the unfiltered answer.
    (stateBuilders state gloas ids [.pending]).length +
      (stateBuilders state gloas ids [.active]).length +
      (stateBuilders state gloas ids [.exited]).length =
        (stateBuilders state gloas ids []).length := by
  rw [stateBuilders_eq_filter state gloas ids [.pending],
    stateBuilders_eq_filter state gloas ids [.active],
    stateBuilders_eq_filter state gloas ids [.exited]]
  induction stateBuilders state gloas ids [] with
  | nil => rfl
  | cons entry rest ih =>
    cases h : entry.status <;> simp [builderStatusPasses, h] at ih ⊢ <;> omega

/-- Every index in range gives a builder status. -/
private theorem builderStatus_isOk_of_lt {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (inside : index.toNat < (state.builders gloas).data.size) :
    ∃ status, builderStatus state gloas index = .ok status := by
  have found : getBuilder state gloas index = .ok (state.builders gloas).data[index.toNat] := by
    simp [getBuilder, Array.getElem?_eq_getElem inside]
  unfold builderStatus
  simp only [found, isActiveBuilder, bind, Except.bind, pure, Except.pure]
  split
  · exact ⟨.exited, rfl⟩
  · split
    · exact ⟨.active, rfl⟩
    · exact ⟨.pending, rfl⟩

/-- Mapping a total `filterMap` that preserves each element returns the input list. -/
private theorem map_filterMap_of_all_some {α β : Type} {f : α → Option β} {g : β → α} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = some b ∧ g b = a) → (l.filterMap f).map g = l
  | [], _ => rfl
  | a :: rest, all => by
    obtain ⟨b, emitted, key⟩ := all a (by simp)
    simp only [List.filterMap_cons, emitted, List.map_cons, key]
    exact congrArg (a :: ·)
      (map_filterMap_of_all_some rest fun x hx => all x (List.mem_cons_of_mem a hx))

/-- With no identifier and no filter, the builders answer covers every 64-bit registry index. -/
theorem map_index_stateBuilders_all (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) :
    -- The indices of the whole answer are the initial segment of the registry fitting in 64 bits.
    (stateBuilders state gloas [] []).map (·.index.toNat) =
      List.range (min (state.builders gloas).data.size UInt64.size) := by
  unfold stateBuilders selectIndices
  simp only [List.isEmpty_nil, ↓reduceIte, List.filterMap_map]
  refine map_filterMap_of_all_some _ fun position member => ?_
  have below : position < min (state.builders gloas).data.size UInt64.size :=
    List.mem_range.mp member
  have inside : position < (state.builders gloas).data.size :=
    Nat.lt_of_lt_of_le below (Nat.min_le_left _ _)
  have fits : position < UInt64.size :=
    Nat.lt_of_lt_of_le below (Nat.min_le_right _ _)
  have toNatEq : (UInt64.ofNat position).toNat = position := UInt64.toNat_ofNat_of_lt' fits
  obtain ⟨status, computed⟩ := builderStatus_isOk_of_lt (state := state) (gloas := gloas)
    (index := UInt64.ofNat position) (by rwa [toNatEq])
  let entry : BuilderResponse :=
    { index := UInt64.ofNat position, status := status,
      builder := (state.builders gloas).data[position] }
  refine ⟨entry, ?_, toNatEq⟩
  simp [entry, Function.comp, toNatEq, Array.getElem?_eq_getElem inside, computed, Except.toOption,
    builderStatusPasses]

/-- An index names a builder when it is below the size of the registry, and nothing otherwise. -/
theorem resolveBuilderId_index {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {i index : BuilderIndex} :
    resolveBuilderId state gloas (.index i) = some index ↔
      i = index ∧ index.toNat < (state.builders gloas).data.size := by
  simp only [resolveBuilderId]
  split
  · constructor
    · intro h
      cases h
      exact ⟨rfl, by assumption⟩
    · rintro ⟨rfl, _⟩
      rfl
  · simp only [reduceCtorEq, false_iff, not_and]
    intro h; subst h; omega

/-- A public key names the first position of the registry whose builder holds it. -/
theorem resolveBuilderId_pubkey {state : BeaconState preset fork}
    -- The state is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    {pubkey : BLSPubkey} {index : BuilderIndex} :
    -- The key names the index exactly when the parts below hold.
    resolveBuilderId state gloas (.pubkey pubkey) = some index ↔
      -- The registry of builders holds a builder at some position.
      ∃ position builder, (state.builders gloas).data[position]? = some builder ∧
        -- That builder holds the key.
        builder.pubkey = pubkey ∧
        -- No builder at an earlier position holds it.
        (∀ j < position, ∀ other, (state.builders gloas).data[j]? = some other →
          other.pubkey ≠ pubkey) ∧
        -- The index is that position, as a 64-bit number.
        index = UInt64.ofNat position := by
  simp only [resolveBuilderId, Option.map_eq_some_iff, Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨n, ⟨hn, hp, hbefore⟩, rfl⟩
    refine ⟨n, _, Array.getElem?_eq_getElem hn, by simpa using hp, ?_, rfl⟩
    intro j hj other hother
    have hjn : j < (state.builders gloas).data.size := by omega
    rw [Array.getElem?_eq_getElem hjn] at hother
    cases hother
    simpa using hbefore j hj
  · rintro ⟨n, builder, hv, hp, hbefore, rfl⟩
    have hn := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨n, ⟨hn, ?_, ?_⟩, rfl⟩
    · have := (Array.getElem?_eq_some_iff.mp hv).2
      simpa [this] using hp
    · intro j hj
      have := hbefore j hj _ (Array.getElem?_eq_getElem (by omega))
      simpa using this

/-- The reader of a filter takes the name of each builder status. -/
theorem BuilderStatus.parse_name (status : BuilderStatus) :
    BuilderStatus.parse status.name = .ok status := by
  cases status <;> rfl

/-- A state before Gloas gives the error with code 400 to the builders endpoint. -/
theorem buildersResponse_before_gloas {state : BeaconState preset fork}
    (before : ¬.glamsterdam ≤ fork) (ids : List ValidatorId) (filter : List BuilderStatus) :
    buildersResponse state ids filter = .error (beforeForkError "builders" .glamsterdam) := by
  simp [buildersResponse, before]

/-- An answer of the builders endpoint holds the same entries as the reference list. -/
theorem IsBuildersAnswer.mem_iff {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {ids : List ValidatorId} {filter : List BuilderStatus} {answer : List BuilderResponse}
    (h : IsBuildersAnswer state gloas ids filter answer) {entry : BuilderResponse} :
    entry ∈ answer ↔ entry ∈ stateBuilders state gloas ids filter :=
  List.Perm.mem_iff h

/-- An index that a request selects names a validator of the registry. -/
theorem lt_of_mem_selectValidators {state : BeaconState preset fork} {ids : List ValidatorId}
    {index : ValidatorIndex}
    (selected : index ∈ selectValidators state ids) :
    index.toNat < state.validators.data.size := by
  rcases mem_selectValidators.mp selected with ⟨_, inside⟩ | ⟨id, _, resolved⟩
  · exact inside
  · cases id with
    | index i => exact (resolveValidatorId_index.mp resolved).2
    | pubkey pubkey =>
      obtain ⟨position, validator, found, _, _, rfl⟩ := resolveValidatorId_pubkey.mp resolved
      have bound := (Array.getElem?_eq_some_iff.mp found).1
      have := UInt64.toNat_ofNat_le (n := position)
      omega

/-- A partial map that agrees with another wherever it gives a value keeps a sublist. -/
private theorem filterMap_sublist_filterMap {α β : Type} {f g : α → Option β}
    (keeps : ∀ a b, f a = some b → g a = some b) :
    ∀ l : List α, (l.filterMap f).Sublist (l.filterMap g)
  | [] => .slnil
  | a :: l => by
    rw [List.filterMap_cons, List.filterMap_cons]
    cases emitted : f a with
    | none =>
      cases g a with
      | none => exact filterMap_sublist_filterMap keeps l
      | some b => exact (filterMap_sublist_filterMap keeps l).cons b
    | some b =>
      rw [keeps a b emitted]
      exact (filterMap_sublist_filterMap keeps l).cons_cons b

/-- A status filter keeps the entries of the unfiltered validators answer that pass it. -/
theorem stateValidators_eq_filter (state : BeaconState preset fork) (ids : List ValidatorId)
    (filter : StatusFilter) :
    -- The answer with the filter is the unfiltered answer, filtered on the status of each entry.
    stateValidators state ids filter =
      (stateValidators state ids []).filter fun entry => filter.passes entry.status := by
  unfold stateValidators
  rw [List.filter_filterMap]
  refine filterMap_congr fun index _ => ?_
  cases state.validators.data[index.toNat]? <;> cases state.balances.data[index.toNat]? <;>
    simp [bind, StatusFilter.passes, Option.filter]

/-- The balances answer is the unfiltered validators answer, cut to index and balance.

It holds for every state, since each selected index has a record. -/
theorem stateBalances_eq_map_stateValidators (state : BeaconState preset fork)
    (ids : List ValidatorId) :
    -- The balances answer is the unfiltered validators answer cut to index and balance.
    stateBalances state ids =
      (stateValidators state ids []).map fun entry =>
        { index := entry.index, balance := entry.balance } := by
  unfold stateBalances stateValidators
  rw [List.map_filterMap]
  refine filterMap_congr fun index selected => ?_
  -- A selected index has a record, so only its balance decides whether it gives an entry.
  obtain ⟨validator, found⟩ : ∃ validator, state.validators.data[index.toNat]? = some validator :=
    ⟨_, Array.getElem?_eq_getElem (lt_of_mem_selectValidators selected)⟩
  cases state.balances.data[index.toNat]? <;> simp [found, bind, StatusFilter.passes]

/-- The identities of the entries of a validators answer are a sublist of the identities answer.

It holds for every filter and every state. -/
theorem stateValidators_sublist_stateIdentities (state : BeaconState preset fork)
    (ids : List ValidatorId) (filter : StatusFilter) :
    -- The answer cut to index, key and activation epoch is a sublist of the identities answer.
    ((stateValidators state ids filter).map fun entry =>
        ({ index := entry.index, pubkey := entry.validator.pubkey,
            activationEpoch := entry.validator.activationEpoch } :
          ValidatorIdentityResponse)).Sublist
      (stateIdentities state ids) := by
  unfold stateValidators stateIdentities
  rw [List.map_filterMap]
  refine filterMap_sublist_filterMap ?_ _
  intro index row emitted
  simp only [bind, Option.map_eq_some_iff, Option.bind_eq_some_iff] at emitted ⊢
  obtain ⟨entry, ⟨validator, found, balance, -, h⟩, rfl⟩ := emitted
  split at h <;> cases h
  exact ⟨validator, found, rfl⟩

/-- With a balance for every validator, the identities answer is the unfiltered validators one.

Each entry is cut to its index, key and activation epoch, in the same order. -/
theorem stateIdentities_eq_map_stateValidators {state : BeaconState preset fork}
    -- The balances reach at least as far as the registry.
    (covered : state.validators.data.size ≤ state.balances.data.size)
    (ids : List ValidatorId) :
    -- The identities answer is the unfiltered validators answer cut to index, key and epoch.
    stateIdentities state ids =
      (stateValidators state ids []).map fun entry =>
        { index := entry.index, pubkey := entry.validator.pubkey,
          activationEpoch := entry.validator.activationEpoch } := by
  unfold stateIdentities stateValidators
  rw [List.map_filterMap]
  refine filterMap_congr fun index selected => ?_
  -- A selected index has a record, and then a balance too.
  have inside := lt_of_mem_selectValidators selected
  obtain ⟨validator, found⟩ : ∃ validator, state.validators.data[index.toNat]? = some validator :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨balance, paid⟩ : ∃ balance, state.balances.data[index.toNat]? = some balance :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  simp [found, paid, bind, StatusFilter.passes]

end EthLib.Consensus.BeaconApi
