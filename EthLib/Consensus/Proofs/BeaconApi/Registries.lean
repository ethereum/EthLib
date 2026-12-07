module

public import EthLib.Base.Proofs.List
public import EthLib.Consensus.BeaconApi.Registries
public import EthLib.Consensus.Proofs.BeaconApi.Identifiers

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

The builders answer follows the same rule, with a filter on the status of a builder.

From PQ a builder is named by its leanXMSS key, and a 48-byte key names no builder.

Before PQ, a builder identifier reads and names as it did before PQ existed.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls Serialization.Ssz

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
    resolveValidatorId state (.pubkey pubkey) = some index ↔
      ∃ position validator, state.validators.data[position]? = some validator ∧
        validator.pubkey = pubkey ∧
        (∀ j < position, ∀ other, state.validators.data[j]? = some other →
          other.pubkey ≠ pubkey) ∧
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
private theorem mem_selectIndices {Id : Type} {size : Nat} {resolve : Id → Option UInt64}
    {ids : List Id} {index : UInt64} :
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
private theorem selectIndices_nodup {Id : Type} (size : Nat) (resolve : Id → Option UInt64)
    (ids : List Id) : (selectIndices size resolve ids).Nodup := by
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
private theorem selectIndices_single {Id : Type} (size : Nat) (resolve : Id → Option UInt64)
    (id : Id) : selectIndices size resolve [id] = (resolve id).toList := by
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

/-- The validators answer holds each requested index that has a balance.

Its status at the current epoch must pass the filter.

Its entry has the record and the balance of the state. -/
theorem stateValidators_mem {state : BeaconState preset fork} {ids : List ValidatorId}
    {filter : StatusFilter} {entry : ValidatorResponse} :
    entry ∈ stateValidators state ids filter ↔
      ((ids = [] ∧ entry.index.toNat < state.validators.data.size) ∨
          ∃ id ∈ ids, resolveValidatorId state id = some entry.index) ∧
        state.validators.data[entry.index.toNat]? = some entry.validator ∧
        state.balances.data[entry.index.toNat]? = some entry.balance ∧
        entry.status = validatorStatus entry.validator entry.balance (getCurrentEpoch state) ∧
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

/-- More than 64 identifiers in a query string give the error with code 414. -/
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

/-- The builders answer holds each requested builder whose status passes the filter.

Its entry has the record of the state, and the status that the state gives it. -/
theorem stateBuilders_mem {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {ids : List BuilderId} {filter : List BuilderStatus} {entry : BuilderResponse} :
    entry ∈ stateBuilders state gloas ids filter ↔
      ((ids = [] ∧ entry.index.toNat < (state.builders gloas).data.size) ∨
          ∃ id ∈ ids, resolveBuilderId state gloas id = some entry.index) ∧
        (state.builders gloas).data[entry.index.toNat]? = some entry.builder ∧
        builderStatus state gloas entry.index = .ok entry.status ∧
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
    (ids : List BuilderId) (filter : List BuilderStatus) :
    ((stateBuilders state gloas ids filter).map (·.index)).Nodup := by
  unfold stateBuilders
  refine (responseIndices_sublist ?_).nodup (selectIndices_nodup _ _ _)
  intro i row emitted
  simp only [bind, Option.bind_eq_some_iff] at emitted
  obtain ⟨builder, _, status, _, h⟩ := emitted
  split at h <;> cases h
  rfl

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

/-- Before PQ, a public key names the first position of the registry whose builder holds it. -/
theorem resolveBuilderId_pubkey {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (before : ¬.pq ≤ fork) {pubkey : BLSPubkey} {index : BuilderIndex} :
    resolveBuilderId state gloas (.pubkey pubkey) = some index ↔
      ∃ position builder, (state.builders gloas).data[position]? = some builder ∧
        builder.pubkey = pubkey ∧
        (∀ j < position, ∀ other, (state.builders gloas).data[j]? = some other →
          other.pubkey ≠ pubkey) ∧
        index = UInt64.ofNat position := by
  simp only [resolveBuilderId, before, ↓reduceIte, Option.map_eq_some_iff,
    Array.findIdx?_eq_some_iff_getElem]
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

/-- From PQ, a 48-byte public key names no builder. -/
theorem resolveBuilderId_pubkey_pq {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (pq : .pq ≤ fork) (pubkey : BLSPubkey) :
    resolveBuilderId state gloas (.pubkey pubkey) = none := by
  simp [resolveBuilderId, pq]

/-- From PQ, a leanXMSS key names the first position of the registry whose builder holds it. -/
theorem resolveBuilderId_xmssPubkey {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {key : XMSSPubkey} {index : BuilderIndex} :
    resolveBuilderId state gloas (.xmssPubkey key) = some index ↔
      ∃ position builder, (state.builders gloas).data[position]? = some builder ∧
        builder.xmssPubkey = key ∧
        (∀ j < position, ∀ other, (state.builders gloas).data[j]? = some other →
          other.xmssPubkey ≠ key) ∧
        index = UInt64.ofNat position := by
  simp only [resolveBuilderId, pq, ↓reduceIte, Option.map_eq_some_iff,
    Array.findIdx?_eq_some_iff_getElem]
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

/-- Before PQ, a leanXMSS key names no builder. -/
theorem resolveBuilderId_xmssPubkey_before {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (before : ¬.pq ≤ fork) (key : XMSSPubkey) :
    resolveBuilderId state gloas (.xmssPubkey key) = none := by
  simp [resolveBuilderId, before]

/-- At every fork, the hex text of 48 bytes reads as that public key, with no error. -/
theorem parseBuilderId_pubkey (pubkey : BLSPubkey) :
    parseBuilderId fork (toHex ⟨pubkey.bytes.toArray⟩) = .ok (.pubkey pubkey) := by
  simp [parseBuilderId, parseUInt64_toHex, parseHexBytes_toHex]

/-- From PQ, the hex text of a leanXMSS key reads as that key. -/
theorem parseBuilderId_xmssPubkey (pq : .pq ≤ fork) (key : XMSSPubkey) :
    parseBuilderId fork (toHex ⟨key.bytes.toArray⟩) = .ok (.xmssPubkey key) := by
  simp only [parseBuilderId, parseUInt64_toHex,
    parseHexBytes_toHex_of_ne (count := 48) key.bytes (by decide),
    pq, ↓reduceIte, parseHexBytes_toHex]

/-- Before PQ, the hex text of a leanXMSS key gives the error with code 400. -/
theorem parseBuilderId_xmssPubkey_before (before : ¬.pq ≤ fork) (key : XMSSPubkey) :
    parseBuilderId fork (toHex ⟨key.bytes.toArray⟩) =
      .error (invalidId "builder" (toHex ⟨key.bytes.toArray⟩)) := by
  simp only [parseBuilderId, parseUInt64_toHex,
    parseHexBytes_toHex_of_ne (count := 48) key.bytes (by decide),
    before, ↓reduceIte]

/-- Before PQ, a builder identifier reads as a validator identifier, with the builder error. -/
theorem parseBuilderId_before (before : ¬.pq ≤ fork) (text : String) :
    parseBuilderId fork text =
      match parseValidatorId text with
      | .ok (.index index) => .ok (.index index)
      | .ok (.pubkey pubkey) => .ok (.pubkey pubkey)
      | .error _ => .error (invalidId "builder" text) := by
  cases h : parseUInt64 text <;> cases h' : parseHexBytes 48 text <;>
    simp [parseBuilderId, parseValidatorId, h, h', before]

/-- A text that is no builder identifier gives an error with code 400. -/
theorem parseBuilderId_error_code {text : String} {error : ErrorMessage}
    (refused : parseBuilderId fork text = .error error) : error.code = 400 := by
  unfold parseBuilderId at refused
  repeat' split at refused
  all_goals (cases refused; try rfl)

/-- From PQ, the hex text of a leanXMSS key names the first builder of the registry with it. -/
theorem resolveBuilderId_parse_xmssPubkey {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {key : XMSSPubkey} {index : BuilderIndex} :
    ((parseBuilderId fork (toHex ⟨key.bytes.toArray⟩)).toOption.bind
        (resolveBuilderId state gloas) = some index) ↔
      ∃ position builder, (state.builders gloas).data[position]? = some builder ∧
        builder.xmssPubkey = key ∧
        (∀ j < position, ∀ other, (state.builders gloas).data[j]? = some other →
          other.xmssPubkey ≠ key) ∧
        index = UInt64.ofNat position := by
  rw [parseBuilderId_xmssPubkey pq]
  exact resolveBuilderId_xmssPubkey pq

/-- The reader of a filter takes the name of each builder status. -/
theorem BuilderStatus.parse_name (status : BuilderStatus) :
    BuilderStatus.parse status.name = .ok status := by
  cases status <;> rfl

/-- A state before Gloas gives the error with code 400 to the builders endpoint. -/
theorem buildersResponse_before_gloas {state : BeaconState preset fork}
    (before : ¬.glamsterdam ≤ fork) (ids : List BuilderId) (filter : List BuilderStatus) :
    buildersResponse state ids filter = .error (beforeFork "builders" .glamsterdam) := by
  simp [buildersResponse, before]

/-- An answer of the builders endpoint holds the same entries as the reference list. -/
theorem IsBuildersAnswer.mem_iff {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {ids : List BuilderId} {filter : List BuilderStatus} {answer : List BuilderResponse}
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

end EthLib.Consensus.BeaconApi
