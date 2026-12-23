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

A status filter keeps the entries of the unfiltered validators answer that pass it.

The balances and identities answers are the unfiltered validators answer, cut to their fields.

For the identities answer this needs a balance for every validator.

The builders answer follows the same rule, with a filter on the status of a builder.

From PQ a validator or a builder is named by its leanXMSS key, and a 48-byte key names none.

Before PQ, an identifier reads and names as it did before PQ existed.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Fork}

/-! ## Registry identifiers -/

section Registry

variable {α : Type} {registry : Array α} {pubkey : α → BLSPubkey} {xmssPubkey : α → XMSSPubkey}

/-- The first position of a registry whose entry has a key, as a 64-bit index. -/
private theorem findIdx_key_eq_some_iff {β : Type} [BEq β] [LawfulBEq β] {key : α → β}
    {wanted : β} {index : UInt64} :
    (registry.findIdx? (key · == wanted)).map UInt64.ofNat = some index ↔
      ∃ position entry, registry[position]? = some entry ∧ key entry = wanted ∧
        (∀ j < position, ∀ other, registry[j]? = some other → key other ≠ wanted) ∧
        index = UInt64.ofNat position := by
  simp only [Option.map_eq_some_iff, Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨n, ⟨hn, hp, hbefore⟩, rfl⟩
    refine ⟨n, _, Array.getElem?_eq_getElem hn, by simpa using hp, ?_, rfl⟩
    intro j hj other hother
    have hjn : j < registry.size := by omega
    rw [Array.getElem?_eq_getElem hjn] at hother
    cases hother
    simpa using hbefore j hj
  · rintro ⟨n, entry, hv, hp, hbefore, rfl⟩
    have hn := (Array.getElem?_eq_some_iff.mp hv).1
    refine ⟨n, ⟨hn, ?_, ?_⟩, rfl⟩
    · have := (Array.getElem?_eq_some_iff.mp hv).2
      simpa [this] using hp
    · intro j hj
      have := hbefore j hj _ (Array.getElem?_eq_getElem (by omega))
      simpa using this

/-- A key that an entry of a registry holds is found at some position. -/
private theorem findIdx_key_isSome {β : Type} [BEq β] [LawfulBEq β] {key : α → β} {wanted : β}
    (held : ∃ entry ∈ registry, key entry = wanted) :
    ((registry.findIdx? (key · == wanted)).map UInt64.ofNat).isSome := by
  obtain ⟨entry, inside, rfl⟩ := held
  obtain ⟨i, lt, read⟩ := Array.mem_iff_getElem.mp inside
  simp only [Option.isSome_map, Array.findIdx?_isSome]
  exact Array.any_eq_true.mpr ⟨i, lt, by simp [read]⟩

/-- An index names itself when it is below the size of the registry, and nothing otherwise. -/
theorem resolveRegistryId_index {i index : UInt64} :
    resolveRegistryId fork registry pubkey xmssPubkey (.index i) = some index ↔
      i = index ∧ index.toNat < registry.size := by
  simp only [resolveRegistryId]
  split
  · constructor
    · intro h
      cases h
      exact ⟨rfl, by assumption⟩
    · rintro ⟨rfl, _⟩
      rfl
  · simp only [reduceCtorEq, false_iff, not_and]
    intro h; subst h; omega

/-- Before PQ, a public key names the first position of the registry whose entry holds it. -/
theorem resolveRegistryId_pubkey (before : ¬.pq ≤ fork) {key : BLSPubkey} {index : UInt64} :
    resolveRegistryId fork registry pubkey xmssPubkey (.pubkey key) = some index ↔
      ∃ position entry, registry[position]? = some entry ∧ pubkey entry = key ∧
        (∀ j < position, ∀ other, registry[j]? = some other → pubkey other ≠ key) ∧
        index = UInt64.ofNat position := by
  simp only [resolveRegistryId, before, ↓reduceIte]
  exact findIdx_key_eq_some_iff

/-- From PQ, a 48-byte public key names no entry. -/
theorem resolveRegistryId_pubkey_pq (pq : .pq ≤ fork) (key : BLSPubkey) :
    resolveRegistryId fork registry pubkey xmssPubkey (.pubkey key) = none := by
  simp [resolveRegistryId, pq]

/-- From PQ, a leanXMSS key names the first position of the registry whose entry holds it. -/
theorem resolveRegistryId_xmssPubkey (pq : .pq ≤ fork) {key : XMSSPubkey} {index : UInt64} :
    resolveRegistryId fork registry pubkey xmssPubkey (.xmssPubkey key) = some index ↔
      ∃ position entry, registry[position]? = some entry ∧ xmssPubkey entry = key ∧
        (∀ j < position, ∀ other, registry[j]? = some other → xmssPubkey other ≠ key) ∧
        index = UInt64.ofNat position := by
  simp only [resolveRegistryId, pq, ↓reduceIte]
  exact findIdx_key_eq_some_iff

/-- Before PQ, a leanXMSS key names no entry. -/
theorem resolveRegistryId_xmssPubkey_before (before : ¬.pq ≤ fork) (key : XMSSPubkey) :
    resolveRegistryId fork registry pubkey xmssPubkey (.xmssPubkey key) = none := by
  simp [resolveRegistryId, before]

/-- Before PQ, a public key that an entry of the registry holds names an entry. -/
theorem resolveRegistryId_pubkey_isSome (before : ¬.pq ≤ fork) {key : BLSPubkey}
    (held : ∃ entry ∈ registry, pubkey entry = key) :
    (resolveRegistryId fork registry pubkey xmssPubkey (.pubkey key)).isSome := by
  simp only [resolveRegistryId, before, ↓reduceIte]
  exact findIdx_key_isSome held

/-- From PQ, a leanXMSS key that an entry of the registry holds names an entry. -/
theorem resolveRegistryId_xmssPubkey_isSome (pq : .pq ≤ fork) {key : XMSSPubkey}
    (held : ∃ entry ∈ registry, xmssPubkey entry = key) :
    (resolveRegistryId fork registry pubkey xmssPubkey (.xmssPubkey key)).isSome := by
  simp only [resolveRegistryId, pq, ↓reduceIte]
  exact findIdx_key_isSome held

/-- Each index that an identifier names is below the size of the registry. -/
theorem resolveRegistryId_lt {id : RegistryId} {index : UInt64}
    (resolved : resolveRegistryId fork registry pubkey xmssPubkey id = some index) :
    index.toNat < registry.size := by
  -- A key names a position of the registry, which fits in 64 bits.
  have ofPosition : ∀ {position : Nat} {entry : α}, registry[position]? = some entry →
      (UInt64.ofNat position).toNat < registry.size := by
    intro position entry found
    have bound := (Array.getElem?_eq_some_iff.mp found).1
    have := UInt64.toNat_ofNat_le (n := position)
    omega
  cases id with
  | index i => exact (resolveRegistryId_index.mp resolved).2
  | pubkey key =>
    by_cases pq : .pq ≤ fork
    · simp [resolveRegistryId_pubkey_pq pq] at resolved
    · obtain ⟨_, _, found, _, _, rfl⟩ := (resolveRegistryId_pubkey pq).mp resolved
      exact ofPosition found
  | xmssPubkey key =>
    by_cases pq : .pq ≤ fork
    · obtain ⟨_, _, found, _, _, rfl⟩ := (resolveRegistryId_xmssPubkey pq).mp resolved
      exact ofPosition found
    · simp [resolveRegistryId_xmssPubkey_before pq] at resolved

end Registry

/-! ## Validator identifiers -/

/-- An index names itself when it is below the size of the registry, and nothing otherwise. -/
theorem resolveValidatorId_index {state : BeaconState preset fork} {i index : ValidatorIndex} :
    resolveValidatorId state (.index i) = some index ↔
      i = index ∧ index.toNat < state.validators.data.size :=
  resolveRegistryId_index

/-- Before PQ, a public key names the first position of the registry whose validator holds it. -/
theorem resolveValidatorId_pubkey {state : BeaconState preset fork} (before : ¬.pq ≤ fork)
    {pubkey : BLSPubkey} {index : ValidatorIndex} :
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
        index = UInt64.ofNat position :=
  resolveRegistryId_pubkey before

/-- From PQ, a 48-byte public key names no validator. -/
theorem resolveValidatorId_pubkey_pq {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (pubkey : BLSPubkey) : resolveValidatorId state (.pubkey pubkey) = none :=
  resolveRegistryId_pubkey_pq pq pubkey

/-- From PQ, a leanXMSS key names the first position of the registry whose validator holds it. -/
theorem resolveValidatorId_xmssPubkey {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {key : XMSSPubkey} {index : ValidatorIndex} :
    resolveValidatorId state (.xmssPubkey key) = some index ↔
      ∃ position validator, state.validators.data[position]? = some validator ∧
        validator.xmssPubkey = key ∧
        (∀ j < position, ∀ other, state.validators.data[j]? = some other →
          other.xmssPubkey ≠ key) ∧
        index = UInt64.ofNat position :=
  resolveRegistryId_xmssPubkey pq

/-- Before PQ, a leanXMSS key names no validator. -/
theorem resolveValidatorId_xmssPubkey_before {state : BeaconState preset fork}
    (before : ¬.pq ≤ fork) (key : XMSSPubkey) :
    resolveValidatorId state (.xmssPubkey key) = none :=
  resolveRegistryId_xmssPubkey_before before key

/-- Before PQ, a public key that some validator of the registry holds names a validator. -/
theorem resolveValidatorId_pubkey_isSome {state : BeaconState preset fork}
    (before : ¬.pq ≤ fork) {pubkey : BLSPubkey}
    (held : ∃ validator ∈ state.validators.data, validator.pubkey = pubkey) :
    (resolveValidatorId state (.pubkey pubkey)).isSome :=
  resolveRegistryId_pubkey_isSome before held

/-- From PQ, a leanXMSS key that some validator of the registry holds names a validator. -/
theorem resolveValidatorId_xmssPubkey_isSome {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {key : XMSSPubkey}
    (held : ∃ validator ∈ state.validators.data, validator.xmssPubkey = key) :
    (resolveValidatorId state (.xmssPubkey key)).isSome :=
  resolveRegistryId_xmssPubkey_isSome pq held

/-- From PQ, the hex text of a leanXMSS key names the first validator of the registry with it. -/
theorem resolveValidatorId_parse_xmssPubkey {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {key : XMSSPubkey} {index : ValidatorIndex} :
    ((parseValidatorId fork (toHex ⟨key.bytes.toArray⟩)).toOption.bind
        (resolveValidatorId state) = some index) ↔
      ∃ position validator, state.validators.data[position]? = some validator ∧
        validator.xmssPubkey = key ∧
        (∀ j < position, ∀ other, state.validators.data[j]? = some other →
          other.xmssPubkey ≠ key) ∧
        index = UInt64.ofNat position := by
  rw [parseValidatorId_xmssPubkey pq]
  exact resolveValidatorId_xmssPubkey pq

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

Its entry has the keys and the activation epoch of its validator. -/
theorem stateIdentities_mem {state : BeaconState preset fork} {ids : List ValidatorId}
    {entry : ValidatorIdentityResponse} :
    entry ∈ stateIdentities state ids ↔
      ((ids = [] ∧ entry.index.toNat < state.validators.data.size) ∨
          ∃ id ∈ ids, resolveValidatorId state id = some entry.index) ∧
        ∃ validator, state.validators.data[entry.index.toNat]? = some validator ∧
          entry.pubkey = validator.pubkey ∧ entry.xmssPubkey = validator.xmssPubkey ∧
          entry.activationEpoch = validator.activationEpoch := by
  unfold stateIdentities
  simp only [List.mem_filterMap, mem_selectValidators, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, validator, hv, rfl⟩
    exact ⟨ha, validator, hv, rfl, rfl, rfl⟩
  · rintro ⟨ha, validator, hv, hp, hx, he⟩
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
    readValidatorIds fork true texts =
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
    {ids : List BuilderId} {filter : List BuilderStatus} {entry : BuilderResponse} :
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
    (ids : List BuilderId) (filter : List BuilderStatus) :
    ((stateBuilders state gloas ids filter).map (·.index)).Nodup := by
  unfold stateBuilders
  refine (responseIndices_sublist ?_).nodup (selectIndices_nodup _ _ _)
  intro i row emitted
  simp only [bind, Option.bind_eq_some_iff] at emitted
  obtain ⟨builder, _, status, _, h⟩ := emitted
  split at h <;> cases h
  rfl

/-- A status filter keeps the entries of the unfiltered builders answer that pass it. -/
theorem stateBuilders_eq_filter (state : BeaconState preset fork)
    -- The state is from Gloas.
    (gloas : .glamsterdam ≤ fork)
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

/-- Every index in range gives a builder status. -/
private theorem exists_builderStatus_eq_ok_of_lt {state : BeaconState preset fork}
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

/-- With no identifier and no filter, the builders answer lists each registry index below 2^64. -/
theorem map_index_stateBuilders_nil_nil (state : BeaconState preset fork)
    -- The state is from Gloas.
    (gloas : .glamsterdam ≤ fork) :
    -- The indices of the whole answer are the initial segment of the registry fitting in 64 bits.
    (stateBuilders state gloas [] []).map (·.index.toNat) =
      List.range (min (state.builders gloas).data.size UInt64.size) := by
  unfold stateBuilders selectIndices
  simp only [List.isEmpty_nil, ↓reduceIte, List.filterMap_map, List.map_filterMap]
  -- Each position of the range gives an entry that carries the position as its index.
  refine (filterMap_congr fun position member => ?_).trans List.filterMap_some
  have below : position < min (state.builders gloas).data.size UInt64.size :=
    List.mem_range.mp member
  have inside : position < (state.builders gloas).data.size :=
    Nat.lt_of_lt_of_le below (Nat.min_le_left _ _)
  have fits : position < UInt64.size :=
    Nat.lt_of_lt_of_le below (Nat.min_le_right _ _)
  have toNatEq : (UInt64.ofNat position).toNat = position := UInt64.toNat_ofNat_of_lt' fits
  obtain ⟨status, computed⟩ :=
    exists_builderStatus_eq_ok_of_lt (state := state) (gloas := gloas)
      (index := UInt64.ofNat position) (by rwa [toNatEq])
  simp [Function.comp, toNatEq, Array.getElem?_eq_getElem inside, computed, Except.toOption,
    builderStatusPasses]

/-- An index names a builder when it is below the size of the registry, and nothing otherwise. -/
theorem resolveBuilderId_index {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {i index : BuilderIndex} :
    resolveBuilderId state gloas (.index i) = some index ↔
      i = index ∧ index.toNat < (state.builders gloas).data.size :=
  resolveRegistryId_index

/-- Before PQ, a public key names the first position of the registry whose builder holds it. -/
theorem resolveBuilderId_pubkey {state : BeaconState preset fork}
    -- The state is from Gloas.
    {gloas : .glamsterdam ≤ fork}
    (before : ¬.pq ≤ fork) {pubkey : BLSPubkey} {index : BuilderIndex} :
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
        index = UInt64.ofNat position :=
  resolveRegistryId_pubkey before

/-- From PQ, a 48-byte public key names no builder. -/
theorem resolveBuilderId_pubkey_pq {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (pq : .pq ≤ fork) (pubkey : BLSPubkey) :
    resolveBuilderId state gloas (.pubkey pubkey) = none :=
  resolveRegistryId_pubkey_pq pq pubkey

/-- From PQ, a leanXMSS key names the first position of the registry whose builder holds it. -/
theorem resolveBuilderId_xmssPubkey {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) {key : XMSSPubkey} {index : BuilderIndex} :
    resolveBuilderId state gloas (.xmssPubkey key) = some index ↔
      ∃ position builder, (state.builders gloas).data[position]? = some builder ∧
        builder.xmssPubkey = key ∧
        (∀ j < position, ∀ other, (state.builders gloas).data[j]? = some other →
          other.xmssPubkey ≠ key) ∧
        index = UInt64.ofNat position :=
  resolveRegistryId_xmssPubkey pq

/-- Before PQ, a leanXMSS key names no builder. -/
theorem resolveBuilderId_xmssPubkey_before {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (before : ¬.pq ≤ fork) (key : XMSSPubkey) :
    resolveBuilderId state gloas (.xmssPubkey key) = none :=
  resolveRegistryId_xmssPubkey_before before key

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
    buildersResponse state ids filter = .error (beforeForkError "builders" .glamsterdam) := by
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
  rcases mem_selectValidators.mp selected with ⟨_, inside⟩ | ⟨_, _, resolved⟩
  · exact inside
  · exact resolveRegistryId_lt resolved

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
    -- The answer cut to index, keys and activation epoch is a sublist of the identities answer.
    ((stateValidators state ids filter).map fun entry =>
        ({ index := entry.index, pubkey := entry.validator.pubkey,
            xmssPubkey := entry.validator.xmssPubkey,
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

Each entry is cut to its index, keys and activation epoch, in the same order. -/
theorem stateIdentities_eq_map_stateValidators {state : BeaconState preset fork}
    -- The balances reach at least as far as the registry.
    (covered : state.validators.data.size ≤ state.balances.data.size)
    (ids : List ValidatorId) :
    -- The identities answer is the unfiltered validators answer cut to index, keys and epoch.
    stateIdentities state ids =
      (stateValidators state ids []).map fun entry =>
        { index := entry.index, pubkey := entry.validator.pubkey,
          xmssPubkey := entry.validator.xmssPubkey,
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
