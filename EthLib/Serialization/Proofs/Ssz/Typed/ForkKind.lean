module

public import EthLib.Serialization.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container

/-!
# Proofs: kinds that a fork chooses are lawful

At every fork, a fork-chosen list, bitlist or container reads back the value it came from.

Before the switch, each one has the SSZ type and the values of the kind it replaces.

So a fork that the switch does not reach encodes and roots exactly as before.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open Base SszType

variable {switch fork : Fork}

/-- Before the switch, the fork is below it. -/
theorem lt_of_not_switch (before : ¬switch ≤ fork) : fork < switch := Nat.lt_of_not_le before

/-- From the switch on, the fork is not below it. -/
theorem not_lt_of_switch (from_ : switch ≤ fork) : ¬fork < switch := Nat.not_lt.mpr from_

/-- Below the switch, the fork has not reached it. -/
theorem not_switch_of_lt (before : fork < switch) : ¬switch ≤ fork := Nat.not_le.mpr before

variable {limit : Nat} {progressive : Option Nat}

/-- Before the switch, the limit at the fork is that of the list. -/
theorem forkLimit_of_lt (before : fork < switch) :
    forkLimit switch fork limit progressive = some limit := by
  simp [forkLimit, not_switch_of_lt before]

/-- From the switch on, the limit at the fork is that of the progressive list. -/
theorem forkLimit_of_switch (after : switch ≤ fork) :
    forkLimit switch fork limit progressive = progressive := by
  simp [forkLimit, after]

/-- A count within the limit at the fork passes the check. -/
theorem checkForkLimit_ok {count : Nat}
    (within : withinBound (forkLimit switch fork limit progressive) count) :
    checkForkLimit switch fork limit progressive count = .ok ⟨within⟩ := by
  simp [checkForkLimit, within]

/-- A count past the limit at the fork fails the check, with that limit and the count. -/
theorem checkForkLimit_error {count cap : Nat}
    (bound : forkLimit switch fork limit progressive = some cap) (over : cap < count) :
    checkForkLimit switch fork limit progressive count = .error (.overLimit cap count) := by
  simp [checkForkLimit, bound, withinBound, Nat.not_le.mpr over]

section List

variable {α : Type} [SszType α]

/-- Before the switch, a fork-chosen list has the SSZ type of a list with the limit. -/
theorem desc_forkList (before : fork < switch) :
    desc (ForkList switch fork α limit progressive) = desc (SszList α limit) := by
  simp [desc, not_switch_of_lt before]

/-- From the switch on, a fork-chosen list with a declared limit is a progressive list with it. -/
theorem desc_forkList_of_switch {bound : Nat} (after : switch ≤ fork) :
    desc (ForkList switch fork α limit (some bound)) = desc (LimitedProgressiveList α bound) := by
  simp [desc, after]

/-- Before the switch, a fork-chosen list has the value of the list with its elements. -/
theorem toValue_forkList_ofSszList (l : SszList α limit) :
    toValue (ForkList.ofSszList (switch := switch) (fork := fork) l) = toValue l := rfl

/-- Before the switch, a fork-chosen list has the bytes and the root of the same list. -/
theorem serialize_forkList_ofSszList (before : fork < switch) (l : SszList α limit) :
    SszType.serialize (ForkList.ofSszList (switch := switch) (fork := fork) l) =
        SszType.serialize l ∧
      SszType.hashTreeRoot (ForkList.ofSszList (switch := switch) (fork := fork) l) =
        SszType.hashTreeRoot l := by
  constructor
  · simp only [SszType.serialize, SszType.encode]
    simp [not_switch_of_lt before, ForkList.ofSszList]
  · simp only [SszType.hashTreeRoot, SszType.root]
    simp [not_switch_of_lt before, ForkList.ofSszList]

/-- A list with the same elements has the same bytes after the switch as before it.

The bytes of a progressive list do not depend on its limit. -/
theorem serialize_forkList_across {earlier later : Fork} {progressive' : Option Nat}
    (after : switch ≤ later) (before : earlier < switch)
    {a : ForkList switch later α limit progressive'}
    {b : ForkList switch earlier α limit progressive}
    (same : a.data = b.data) :
    SszType.serialize a = SszType.serialize b := by
  have within' := a.bound
  rw [forkLimit_of_switch after] at within'
  simp only [SszType.serialize, SszType.encode, after, not_switch_of_lt before, ite_true,
    ite_false, same]
  rw [same] at within'
  simp [Serialization.Ssz.serialize, boundCheck, b.size_le before]
  cases progressive' with
  | none => rfl
  | some cap =>
    simp only [withinBound, decide_eq_true_eq] at within'
    simp [within', bind, Except.bind]

/-- The empty bytes decode to the empty list, before and after the switch. -/
theorem deserialize_forkList_empty :
    SszType.deserialize (ForkList switch fork α limit progressive) ByteArray.empty =
      .ok ⟨#[], (withinBound_zero _)⟩ := by
  unfold SszType.deserialize SszType.decode
  show (do SszType.ofValue (← Ssz.deserialize _ .empty)) = _
  split <;>
  · rw [Ssz.deserialize]
    simp [listSlices_empty, deserializeEach_nil, bind, Except.bind, pure, Except.pure,
      SszType.ofValue, SszType.ofElements, SszType.ofElementsOnto, checkForkLimit,
      withinBound_zero]

/-- A fork-chosen list is a lawful projection when its elements are. -/
instance [LawfulSszProjection α] : LawfulSszProjection (ForkList switch fork α limit progressive)
    where
  wellFormed := by
    simp only [desc]
    split <;> exact LawfulSszProjection.wellFormed (α := α)
  fits l := by
    simp only [desc, toValue]
    split
    · rename_i after
      have within := l.bound
      rw [forkLimit_of_switch after] at within
      exact .progressiveList (by simpa using within) (forall_fits_map l.data.toList)
    · rename_i before
      exact .list (by simpa using l.size_le (lt_of_not_switch before))
        (forall_fits_map l.data.toList)
  toValue_of_ofValue {value l} made := by
    cases value <;> simp only [ofValue] at made <;> try cases made
    rename_i elements
    cases read : ofElements (α := α) elements with
    | error fault => simp [read, bind, Except.bind] at made
    | ok items =>
      simp only [read, bind, Except.bind] at made
      split at made
      · cases made
      · simp only [pure, Except.pure, Except.ok.injEq] at made
        subst made
        simp [toValue, ← map_toValue_of_ofElements read]
  ofValue_ne_error {value fault} fits made := by
    simp only [desc] at fits
    split at fits
    · rename_i after
      cases fits with
      | progressiveList within each =>
        obtain ⟨items, read, size⟩ := ofElements_ok each
        have ok : withinBound (forkLimit switch fork limit progressive) items.size := by
          rw [forkLimit_of_switch after, size]
          exact within
        simp only [ofValue, read, bind, Except.bind, checkForkLimit_ok ok] at made
        cases made
    · rename_i before
      cases fits with
      | list within each =>
        obtain ⟨items, read, size⟩ := ofElements_ok each
        have ok : withinBound (forkLimit switch fork limit progressive) items.size := by
          rw [forkLimit_of_lt (lt_of_not_switch before), size]
          simpa [withinBound] using within
        simp only [ofValue, read, bind, Except.bind, checkForkLimit_ok ok] at made
        cases made
  encode_eq l := by
    by_cases fixed : (desc α).isFixed
    · simp only [encode, fixed, ite_true, encodeFixedElements_eq fixed, desc, toValue]
      split
      · rename_i after
        have within := l.bound
        rw [forkLimit_of_switch after] at within
        simp [Ssz.serialize, serializeSequence, boundCheck_of_withinBound _ _ within, bind,
          Except.bind]
      · rename_i before
        simp [Ssz.serialize, serializeSequence, l.size_le (lt_of_not_switch before)]
    · simp only [encode, fixed, Bool.false_eq_true, ite_false]
      rfl

/-- A fork-chosen list whose elements each read back from their values reads back. -/
theorem ForkList.ofValue_toValue_of {l : ForkList switch fork α limit progressive}
    (back : ∀ a ∈ l.data, ofValue (toValue a) = .ok a) : ofValue (toValue l) = .ok l := by
  have read : ofElements (l.data.toList.map toValue) = .ok l.data := by
    simpa using ofElements_map_of_mem (items := l.data.toList) fun a member =>
      back a (Array.mem_toList_iff.mp member)
  simp only [toValue, ofValue, read, bind, Except.bind, checkForkLimit_ok l.bound]
  rfl

variable [LawfulSszType α]

instance : LawfulSszType (ForkList switch fork α limit progressive) :=
  .ofProjection fun _ => ForkList.ofValue_toValue_of fun a _ => LawfulSszType.ofValue_toValue a

/-- The empty list has empty SSZ bytes. -/
theorem serialize_forkList_empty :
    SszType.serialize (⟨#[], (withinBound_zero _)⟩ : ForkList switch fork α limit progressive) =
      .ok .empty :=
  SszType.serialize_deserialize deserialize_forkList_empty

/-- A list with SSZ bytes is empty exactly when its bytes are. -/
theorem forkList_size_eq_zero_iff {list : ForkList switch fork α limit progressive}
    {data : ByteArray} (wrote : SszType.serialize list = .ok data) :
    list.data.size = 0 ↔ data.size = 0 := by
  rw [SszType.size_eq_zero_iff_of_deserialize_empty deserialize_forkList_empty wrote]
  cases list
  simp [Array.size_eq_zero_iff]

/-- A value with more elements than the limit at the fork does not decode. -/
theorem ofValue_forkList_overLimit {elements : List Value} {bound : Nat}
    (declared : forkLimit switch fork limit progressive = some bound)
    (each : ∀ value ∈ elements, Fits (desc α) value) (over : bound < elements.length) :
    ofValue (α := ForkList switch fork α limit progressive) (.seq elements) =
      .error (.overLimit bound elements.length) := by
  obtain ⟨items, read, size⟩ := ofElements_ok each
  simp only [ofValue, read, bind, Except.bind, ← size,
    checkForkLimit_error declared (size ▸ over)]

end List

section Bytes

variable {limit : Nat}

/-- Before the switch, fork-chosen bytes have the SSZ type of a byte list with the limit. -/
theorem desc_forkList_uint8 (before : fork < switch) :
    desc (ForkList switch fork UInt8 limit progressive) = desc (SszList UInt8 limit) := by
  simp [desc, not_switch_of_lt before]

/-- Before the switch, fork-chosen bytes have the value of the byte list with those bytes. -/
theorem toValue_forkList_uint8 (before : fork < switch) (l : SszList UInt8 limit) :
    toValue (ForkList.ofSszList (switch := switch) (fork := fork) l) = toValue l := by
  simp [toValue, ForkList.ofSszList, not_switch_of_lt before]

/-- Before the switch, fork-chosen bytes have the bytes and the root of the same byte list. -/
theorem serialize_forkList_uint8 (before : fork < switch) (l : SszList UInt8 limit) :
    SszType.serialize (ForkList.ofSszList (switch := switch) (fork := fork) l) =
        SszType.serialize l ∧
      SszType.hashTreeRoot (ForkList.ofSszList (switch := switch) (fork := fork) l) =
        SszType.hashTreeRoot l := by
  constructor
  · simp only [SszType.serialize, SszType.encode]
    simp [not_switch_of_lt before, ForkList.ofSszList]
  · simp only [SszType.hashTreeRoot, SszType.root]
    simp [not_switch_of_lt before, ForkList.ofSszList]

instance : LawfulSszType (ForkList switch fork UInt8 limit progressive) where
  wellFormed := by
    simp only [desc]
    split
    · exact LawfulSszType.wellFormed (α := UInt8)
    · rfl
  fits l := by
    simp only [desc, toValue]
    split
    · rename_i after
      have within := l.bound
      rw [forkLimit_of_switch after] at within
      exact .progressiveList (by simpa using within) (forall_fits_map l.data.toList)
    · rename_i before
      exact .byteList (l.size_le (lt_of_not_switch before))
  ofValue_toValue l := by
    by_cases from_ : switch ≤ fork
    · have read := ofElements_map (α := UInt8) l.data.toList
      simp only [toValue] at read
      simp only [toValue, ofValue, from_, ↓reduceIte, read, bind, Except.bind,
        Array.toArray_toList, checkForkLimit_ok l.bound]
      rfl
    · simp only [toValue, ofValue, from_, ↓reduceIte, Base.byteArray_size_mk, bind, Except.bind,
        checkForkLimit_ok l.bound]
      rfl
  toValue_of_ofValue {value l} made := by
    by_cases from_ : switch ≤ fork
    · simp only [ofValue, from_, ↓reduceIte] at made
      cases value <;> simp only at made <;> try cases made
      rename_i elements
      cases read : ofElements (α := UInt8) elements with
      | error fault => simp [read, bind, Except.bind] at made
      | ok items =>
        simp only [read, bind, Except.bind] at made
        split at made
        · cases made
        · simp only [pure, Except.pure, Except.ok.injEq] at made
          subst made
          simp [toValue, from_, ← map_toValue_of_ofElements read]
    · simp only [ofValue, from_, ↓reduceIte] at made
      cases value <;> simp only at made <;> try cases made
      rename_i data
      simp only [bind, Except.bind] at made
      split at made
      · cases made
      · simp only [pure, Except.pure, Except.ok.injEq] at made
        subst made
        simp [toValue, from_]
  ofValue_ne_error {value fault} fits made := by
    simp only [desc] at fits
    split at fits
    · rename_i after
      cases fits with
      | progressiveList within each =>
        obtain ⟨items, read, size⟩ := ofElements_ok (α := UInt8) each
        have ok : withinBound (forkLimit switch fork limit progressive) items.size := by
          rw [forkLimit_of_switch after, size]
          exact within
        simp only [ofValue, after, ↓reduceIte, read, bind, Except.bind, checkForkLimit_ok ok]
          at made
        cases made
    · rename_i before
      cases fits with
      | byteList within =>
        rename_i data
        have ok : withinBound (forkLimit switch fork limit progressive) data.size := by
          rw [forkLimit_of_lt (lt_of_not_switch before)]
          simpa [withinBound] using within
        simp only [ofValue, before, ↓reduceIte, bind, Except.bind, checkForkLimit_ok ok] at made
        cases made

end Bytes

section Bitlist

variable {limit : Nat}

/-- Before the switch, a fork-chosen bitlist has the SSZ type of a bitlist with the limit. -/
theorem desc_forkBitlist (before : fork < switch) :
    desc (ForkBitlist switch fork limit progressive) = desc (Bitlist limit) := by
  simp [desc, not_switch_of_lt before]

/-- A fork-chosen bitlist has the value of the bitlist with its bits. -/
theorem toValue_forkBitlist_ofBitlist (b : Bitlist limit) :
    toValue (ForkBitlist.ofBitlist (switch := switch) (fork := fork) b) = toValue b := rfl

/-- Before the switch, a fork-chosen bitlist has the bytes and the root of the same bitlist. -/
theorem serialize_forkBitlist_ofBitlist (before : fork < switch) (b : Bitlist limit) :
    SszType.serialize (ForkBitlist.ofBitlist (switch := switch) (fork := fork) b) =
        SszType.serialize b ∧
      SszType.hashTreeRoot (ForkBitlist.ofBitlist (switch := switch) (fork := fork) b) =
        SszType.hashTreeRoot b := by
  constructor
  · simp only [SszType.serialize, SszType.encode]
    simp [not_switch_of_lt before, ForkBitlist.ofBitlist]
  · simp only [SszType.hashTreeRoot, SszType.root]
    simp [not_switch_of_lt before, ForkBitlist.ofBitlist]

instance : LawfulSszType (ForkBitlist switch fork limit progressive) where
  wellFormed := by
    simp only [desc]
    split <;> rfl
  fits b := by
    simp only [desc, toValue]
    split
    · rename_i after
      have within := b.bound
      rw [forkLimit_of_switch after] at within
      exact .progressiveBitList within
    · rename_i before
      exact .bitList (b.size_le (lt_of_not_switch before))
  ofValue_toValue b := by
    simp only [toValue, ofValue, bind, Except.bind, checkForkLimit_ok b.bound]
    rfl
  toValue_of_ofValue {value b} made := by
    cases value <;> simp only [ofValue] at made <;> try cases made
    simp only [bind, Except.bind] at made
    split at made
    · cases made
    · simp only [pure, Except.pure, Except.ok.injEq] at made
      subst made
      rfl
  ofValue_ne_error {value fault} fits made := by
    simp only [desc] at fits
    split at fits
    · rename_i after
      cases fits with
      | progressiveBitList within =>
        rename_i data
        have ok : withinBound (forkLimit switch fork limit progressive) data.size := by
          rw [forkLimit_of_switch after]
          exact within
        simp only [ofValue, bind, Except.bind, checkForkLimit_ok ok] at made
        cases made
    · rename_i before
      cases fits with
      | bitList within =>
        rename_i data
        have ok : withinBound (forkLimit switch fork limit progressive) data.size := by
          rw [forkLimit_of_lt (lt_of_not_switch before)]
          simpa [withinBound] using within
        simp only [ofValue, bind, Except.bind, checkForkLimit_ok ok] at made
        cases made

end Bitlist

/--
A fork-chosen container is a lawful projection when its kind at the fork is.

The layout matters only from the switch on.
-/
theorem LawfulSszProjection.forkContainer {σ β : Type} [SszFields β]
    [LawfulSszFieldsProjection β] {active : List Bool} {names : List String} {fields : σ → β}
    {build : β → σ}
    (layout : switch ≤ fork → active.getLast? = some true ∧
      active.length ≤ maxActiveFields ∧ active.count true = (SszFields.descs β).length)
    (named : names.length = (SszFields.descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (right : ∀ b, fields (build b) = b) :
    @LawfulSszProjection σ (SszType.forkContainer switch fork active names fields build) := by
  by_cases from_ : switch ≤ fork
  · have chosen : SszType.forkContainer switch fork active names fields build =
        .progressiveContainer active names fields build := by simp [SszType.forkContainer, from_]
    rw [chosen]
    exact LawfulSszProjection.progressiveContainer (layout from_) named right
  · have chosen : SszType.forkContainer switch fork active names fields build =
        .container names fields build := by simp [SszType.forkContainer, from_]
    rw [chosen]
    exact LawfulSszProjection.container named right

/-- A fork-chosen container reads back a value whose fields read back and build it again. -/
theorem SszType.forkContainer_ofValue_toValue {σ β : Type} [SszFields β] {active : List Bool}
    {names : List String} {fields : σ → β} {build : β → σ} {s : σ}
    (read : SszFields.ofValues (SszFields.toValues (fields s)) = .ok (fields s))
    (left : build (fields s) = s) :
    @SszType.ofValue σ (SszType.forkContainer switch fork active names fields build)
      (@SszType.toValue σ (SszType.forkContainer switch fork active names fields build) s) =
      .ok s := by
  by_cases from_ : switch ≤ fork
  · rw [show SszType.forkContainer switch fork active names fields build =
        .progressiveContainer active names fields build by simp [SszType.forkContainer, from_]]
    show build <$> SszFields.ofValues (SszFields.toValues (fields s)) = .ok s
    rw [read]
    exact congrArg Except.ok left
  · rw [show SszType.forkContainer switch fork active names fields build =
        .container names fields build by simp [SszType.forkContainer, from_]]
    show build <$> SszFields.ofValues (SszFields.toValues (fields s)) = .ok s
    rw [read]
    exact congrArg Except.ok left

/-- A fork-chosen container is lawful when its kind at the fork is.

The layout matters only from the switch on. -/
theorem LawfulSszType.forkContainer {σ β : Type} [SszFields β] [LawfulSszFields β]
    {active : List Bool} {names : List String} {fields : σ → β} {build : β → σ}
    (layout : switch ≤ fork → active.getLast? = some true ∧
      active.length ≤ maxActiveFields ∧ active.count true = (SszFields.descs β).length)
    (named : names.length = (SszFields.descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (left : ∀ s, build (fields s) = s) (right : ∀ b, fields (build b) = b) :
    @LawfulSszType σ (SszType.forkContainer switch fork active names fields build) := by
  by_cases from_ : switch ≤ fork
  · have chosen : SszType.forkContainer switch fork active names fields build =
        .progressiveContainer active names fields build := by simp [SszType.forkContainer, from_]
    rw [chosen]
    exact LawfulSszType.progressiveContainer (layout from_) named left right
  · have chosen : SszType.forkContainer switch fork active names fields build =
        .container names fields build := by simp [SszType.forkContainer, from_]
    rw [chosen]
    exact LawfulSszType.container named left right

/-- Before the switch, a fork-chosen container is the container of the same fields. -/
theorem forkContainer_of_lt {σ β : Type} [SszFields β] {active : List Bool}
    {names : List String} {fields : σ → β} {build : β → σ} (before : fork < switch) :
    SszType.forkContainer switch fork active names fields build =
      SszType.container names fields build := by
  simp [SszType.forkContainer, not_switch_of_lt before]

end EthLib.Serialization.Ssz
