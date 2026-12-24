module

public import EthLib.Serialization.Ssz.Typed.Container
public import EthLib.Serialization.Proofs.Ssz.Typed.Class
public import EthLib.Serialization.Proofs.Ssz.Codec.RootDomain
public import EthLib.Serialization.Proofs.Ssz.Codec.Summary
public import EthLib.Serialization.Proofs.Ssz.Codec.StructBodies

/-!
# Proofs: typed SSZ containers are lawful

The fields of a container convert one by one, so their laws follow from those of each field.

A structure is then lawful when it converts to and from the tuple of its fields without loss.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType SszFields

/--
The laws of the fields of a container whose untyped values may omit part of them.

They are the laws of the fields, except that the fields need not read back from their values.
-/
class LawfulSszFieldsProjection (β : Type) [SszFields β] : Prop where
  /-- Every field type is well formed. -/
  allWellFormed : Desc.allWellFormed (descs β) = .ok ()
  /-- Every field stands for a value that its own type admits, one value for each type. -/
  fits : ∀ b : β, (descs β).length = (toValues b).length ∧
    ∀ pair ∈ (descs β).zip (toValues b), Fits pair.1 pair.2
  /-- Untyped fields that read back are the ones their typed fields stand for. -/
  toValues_of_ofValues : ∀ {values : List Value} {b : β}, ofValues values = .ok b →
    toValues b = values
  /-- The roots of the fields are the roots of their untyped values. -/
  roots_eq : ∀ b : β,
    roots b = ((descs β).zip (toValues b)).mapM fun field => Ssz.hashTreeRoot field.1 field.2
  /-- The fields never refuse untyped values that their types admit, one value for each type. -/
  ofValues_ne_error : ∀ {values : List Value} {fault : Err}, (descs β).length = values.length →
    (∀ pair ∈ (descs β).zip values, Fits pair.1 pair.2) → ofValues (β := β) values ≠ .error fault
  /-- The bytes of the fields are the bytes of their untyped values. -/
  encodes_eq : ∀ b : β,
    encodes b = serializeFields (descs β) (toValues b)
  /-- Decoding the fields written in place refuses what the untyped check of them refuses. -/
  decodeSlots_check : ∀ slots : List FixedPartSlot,
    (fun _ => ()) <$> decodeSlots (β := β) slots =
      checkInline (descs β) slots
  /--
  The reader of the other fields gives the typed fields of the untyped decoding of every field.

  This holds with one slot for each field and one body for each slot behind an offset.
  -/
  decodeSlots_read : ∀ {slots : List FixedPartSlot} {read : List ByteArray → Except Err β}
    (bodies : List ByteArray), decodeSlots slots = .ok read →
    slots.length = (descs β).length → (bodyStarts slots).length = bodies.length →
    read bodies = (do ofValues (β := β) (← deserializeFields (descs β) (fillSlots slots bodies)))

/-- A lawful container serializes by assembling the encodings of its fields in order. -/
theorem SszType.serialize_eq_assemble {α : Type} [SszType α] [LawfulSszType α]
    -- The container and the names, types and values of its fields.
    (a : α) {names : List String} {fields : List Desc} {values : List Value}
    -- A plain or progressive container declares these fields in this order.
    (shape : desc α = .container names fields ∨
      ∃ active, desc α = .progressiveContainer active names fields)
    -- The container holds these field values.
    (held : toValue a = .seq values) :
    -- Serialize the fields in order, propagating the first failure.
    SszType.serialize a = (do
      let parts ← (fields.zip values).mapM fun field => Ssz.serialize field.1 field.2
      -- Fixed fields sit in place and the rest leave offsets to their bodies.
      assemble (fields.map Desc.isFixed) parts) := by
  have fit := LawfulSszType.fits a
  rw [SszType.serialize_eq]
  rw [held] at fit ⊢
  -- Both kinds of container have one value per field, so pairing the lists loses no field.
  rcases shape with declared | ⟨_, declared⟩ <;> rw [declared] at fit ⊢
  all_goals
    have paired : fields.length = values.length := by cases fit; assumption
    rw [← serializeFields_eq_mapM paired]
    rfl

/-- The laws of the fields of a container, as those of a typed value hold for one field. -/
class LawfulSszFields (β : Type) [SszFields β] : Prop where
  /-- Every field type is well formed. -/
  allWellFormed : Desc.allWellFormed (descs β) = .ok ()
  /-- Every field stands for a value that its own type admits, one value for each type. -/
  fits : ∀ b : β, (descs β).length = (toValues b).length ∧
    ∀ pair ∈ (descs β).zip (toValues b), Fits pair.1 pair.2
  /-- Reading back untyped fields gives the typed fields they came from. -/
  ofValues_toValues : ∀ b : β, ofValues (toValues b) = .ok b
  /-- Untyped fields that read back are the ones their typed fields stand for. -/
  toValues_of_ofValues : ∀ {values : List Value} {b : β}, ofValues values = .ok b →
    toValues b = values
  /-- The roots of the fields are the roots of their untyped values. -/
  roots_eq : ∀ b : β,
    roots b = ((descs β).zip (toValues b)).mapM fun field => Ssz.hashTreeRoot field.1 field.2
  /-- The fields never refuse untyped values that their types admit, one value for each type. -/
  ofValues_ne_error : ∀ {values : List Value} {fault : Err}, (descs β).length = values.length →
    (∀ pair ∈ (descs β).zip values, Fits pair.1 pair.2) → ofValues (β := β) values ≠ .error fault
  /-- The bytes of the fields are the bytes of their untyped values. -/
  encodes_eq : ∀ b : β,
    encodes b = serializeFields (descs β) (toValues b)
  /-- Decoding the fields written in place refuses what the untyped check of them refuses. -/
  decodeSlots_check : ∀ slots : List FixedPartSlot,
    (fun _ => ()) <$> decodeSlots (β := β) slots =
      checkInline (descs β) slots
  /--
  The reader of the other fields gives the typed fields of the untyped decoding of every field.

  This holds with one slot for each field and one body for each slot behind an offset.
  -/
  decodeSlots_read : ∀ {slots : List FixedPartSlot} {read : List ByteArray → Except Err β}
    (bodies : List ByteArray), decodeSlots slots = .ok read →
    slots.length = (descs β).length → (bodyStarts slots).length = bodies.length →
    read bodies = (do ofValues (β := β) (← deserializeFields (descs β) (fillSlots slots bodies)))

/-- Lawful fields are a lawful projection that omits nothing. -/
instance (priority := low) {β : Type} [SszFields β] [LawfulSszFields β] :
    LawfulSszFieldsProjection β where
  allWellFormed := LawfulSszFields.allWellFormed
  fits := LawfulSszFields.fits
  toValues_of_ofValues := LawfulSszFields.toValues_of_ofValues
  roots_eq := LawfulSszFields.roots_eq
  ofValues_ne_error := LawfulSszFields.ofValues_ne_error
  encodes_eq := LawfulSszFields.encodes_eq
  decodeSlots_check := LawfulSszFields.decodeSlots_check
  decodeSlots_read := LawfulSszFields.decodeSlots_read

/-- Fields that are a lawful projection are lawful when they read back from their values. -/
theorem LawfulSszFields.ofProjection {β : Type} [SszFields β] [LawfulSszFieldsProjection β]
    (back : ∀ b : β, ofValues (toValues b) = .ok b) : LawfulSszFields β where
  allWellFormed := LawfulSszFieldsProjection.allWellFormed
  fits := LawfulSszFieldsProjection.fits
  ofValues_toValues := back
  toValues_of_ofValues := LawfulSszFieldsProjection.toValues_of_ofValues
  roots_eq := LawfulSszFieldsProjection.roots_eq
  ofValues_ne_error := LawfulSszFieldsProjection.ofValues_ne_error
  encodes_eq := LawfulSszFieldsProjection.encodes_eq
  decodeSlots_check := LawfulSszFieldsProjection.decodeSlots_check
  decodeSlots_read := LawfulSszFieldsProjection.decodeSlots_read

/--
Decoding with a lawful type fails as the untyped decoder fails, or gives the typed value.

The untyped value always converts, since it fits its type.
-/
theorem LawfulSszProjection.decode_cases {α : Type} [SszType α] [LawfulSszProjection α]
    (data : ByteArray) :
    (∃ fault, Ssz.deserialize (desc α) data = .error fault ∧
      decode (α := α) data = .error fault) ∨
    (∃ value a, Ssz.deserialize (desc α) data = .ok value ∧ ofValue (α := α) value = .ok a ∧
      decode (α := α) data = .ok a) := by
  rw [LawfulSszProjection.decode_eq]
  cases read : Ssz.deserialize (desc α) data with
  | error fault => exact .inl ⟨fault, rfl, rfl⟩
  | ok value =>
    cases made : ofValue (α := α) value with
    | error fault =>
      exact absurd made (LawfulSszProjection.ofValue_ne_error (fits_of_deserialize _ _ _ read))
    | ok a => exact .inr ⟨value, a, rfl, made, by simp [made, bind, Except.bind]⟩

/-- Fields all written in place decode in order, so they fail where their check fails. -/
private theorem deserializeFields_of_checkInline : ∀ (fields : List Desc)
    (slots : List FixedPartSlot)
    (bodies : List ByteArray) {fault : Err}, bodyStarts slots = [] →
    checkInline fields slots = .error fault →
    deserializeFields fields (fillSlots slots bodies) = .error fault
  | [], _, _, _, _, failed => by simp [checkInline] at failed
  | _ :: _, [], _, _, _, failed => by simp [checkInline] at failed
  | _ :: _, .offset _ :: _, _, _, inline, _ => by simp [bodyStarts] at inline
  | field :: fields, .inline bytes :: slots, bodies, fault, inline, failed => by
    simp only [checkInline] at failed
    rw [fillSlots, deserializeFields]
    cases read : Ssz.deserialize field bytes with
    | error other => simpa [read, bind, Except.bind] using failed
    | ok value =>
      simp only [read, bind, Except.bind] at failed ⊢
      rw [deserializeFields_of_checkInline fields slots bodies inline failed]

/-- One field that is a lawful projection is a lawful projection of fields. -/
instance (priority := low) {α : Type} [SszType α] [LawfulSszProjection α] :
    LawfulSszFieldsProjection α where
  allWellFormed := by
    simp [descs, Desc.allWellFormed, LawfulSszProjection.wellFormed (α := α), bind, Except.bind]
  fits a := by simpa [descs, toValues] using LawfulSszProjection.fits a
  toValues_of_ofValues {values a} read := by
    match values, read with
    | [value], read => simp [toValues, LawfulSszProjection.toValue_of_ofValue read]
    | [], read | _ :: _ :: _, read => cases read
  roots_eq a := by simp [roots, descs, toValues, LawfulSszProjection.root_eq]
  ofValues_ne_error {values fault} count each := by
    match values, count, each with
    | [value], _, each =>
      exact LawfulSszProjection.ofValue_ne_error (each (desc α, value) (by simp [descs]))
    | [], count, _ | _ :: _ :: _, count, _ => simp [descs] at count
  encodes_eq a := by
    simp only [encodes, descs, toValues, LawfulSszProjection.encode_eq, serializeFields_cons,
      serializeFields_nil]
    cases Ssz.serialize (desc α) (toValue a) <;> rfl
  decodeSlots_check slots := by
    match slots with
    | .inline bytes :: _ =>
      rcases LawfulSszProjection.decode_cases (α := α) bytes with
        ⟨fault, read, dec⟩ | ⟨value, a, read, -, dec⟩ <;>
      simp [decodeSlots, descs, checkInline, read, dec, bind, Except.bind,
        Functor.map, Except.map, pure, Except.pure]
    | .offset _ :: _ | [] =>
      simp [decodeSlots, descs, checkInline, Functor.map, Except.map]
  decodeSlots_read {slots read} bodies made count starts := by
    match slots, made, count, starts with
    | [.inline bytes], made, _, starts =>
      obtain rfl : bodies = [] := List.eq_nil_of_length_eq_zero (by simpa [bodyStarts] using
        starts.symm)
      rcases LawfulSszProjection.decode_cases (α := α) bytes with
        ⟨fault, -, dec⟩ | ⟨value, a, good, conv, dec⟩
      · simp [decodeSlots, dec, bind, Except.bind] at made
      · simp only [decodeSlots, dec, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at made
        subst made
        simp [descs, fillSlots, deserializeFields, good, ofValues, conv, bind, Except.bind,
          pure, Except.pure]
    | [.offset _], made, _, starts =>
      match bodies, starts with
      | [bytes], _ =>
        simp only [decodeSlots, Except.ok.injEq] at made
        subst made
        rcases LawfulSszProjection.decode_cases (α := α) bytes with
          ⟨fault, read, dec⟩ | ⟨value, a, read, conv, dec⟩
        · simp [descs, fillSlots, deserializeFields, read, dec, bind, Except.bind]
        · simp [descs, fillSlots, deserializeFields, read, dec, ofValues, conv, bind,
            Except.bind, pure, Except.pure]
      | [], starts | _ :: _ :: _, starts => simp [bodyStarts] at starts
    | [], _, count, _ | _ :: _ :: _, _, count, _ => simp [descs] at count

/-- One lawful field is a lawful field list. -/
instance (priority := low) {α : Type} [SszType α] [LawfulSszType α] : LawfulSszFields α :=
  .ofProjection LawfulSszType.ofValue_toValue

/-- A projection field before projection fields is a projection of fields. -/
instance {α β : Type} [SszType α] [LawfulSszProjection α] [SszFields β]
    [LawfulSszFieldsProjection β] : LawfulSszFieldsProjection (α × β) where
  allWellFormed := by
    simp [descs, Desc.allWellFormed, LawfulSszProjection.wellFormed (α := α),
      LawfulSszFieldsProjection.allWellFormed (β := β), bind, Except.bind]
  fits pair := by
    obtain ⟨count, each⟩ := LawfulSszFieldsProjection.fits pair.2
    refine ⟨by simp [descs, toValues, count], ?_⟩
    simp only [descs, toValues, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨LawfulSszProjection.fits pair.1, each⟩
  toValues_of_ofValues {values pair} read := by
    match values, read with
    | [], read => cases read
    | value :: rest, read =>
      simp only [ofValues, bind, Except.bind] at read
      cases head : ofValue (α := α) value with
      | error fault => simp [head] at read
      | ok first =>
        cases tail : ofValues (β := β) rest with
        | error fault => simp [head, tail] at read
        | ok others =>
          simp only [head, tail, pure, Except.pure, Except.ok.injEq] at read
          subst read
          simp [toValues, LawfulSszProjection.toValue_of_ofValue head,
            LawfulSszFieldsProjection.toValues_of_ofValues tail]
  roots_eq pair := by
    simp [roots, descs, toValues, LawfulSszProjection.root_eq,
      LawfulSszFieldsProjection.roots_eq (β := β)]
  ofValues_ne_error {values fault} count each := by
    match values, count, each with
    | [], count, _ => simp [descs] at count
    | value :: rest, count, each =>
      simp only [descs, List.length_cons, List.zip_cons_cons, List.mem_cons,
        forall_eq_or_imp] at count each
      cases head : ofValue (α := α) value with
      | error other => exact absurd head (LawfulSszProjection.ofValue_ne_error each.1)
      | ok a =>
        cases tail : ofValues (β := β) rest with
        | error other =>
          exact absurd tail (LawfulSszFieldsProjection.ofValues_ne_error (by omega) each.2)
        | ok b => simp [ofValues, head, tail, bind, Except.bind, pure, Except.pure]
  encodes_eq pair := by
    simp only [encodes, descs, toValues, LawfulSszProjection.encode_eq, serializeFields_cons,
      LawfulSszFieldsProjection.encodes_eq (β := β)]
  decodeSlots_check slots := by
    match slots with
    | .inline bytes :: slots =>
      have rest := LawfulSszFieldsProjection.decodeSlots_check (β := β) slots
      rcases LawfulSszProjection.decode_cases (α := α) bytes with
        ⟨fault, read, dec⟩ | ⟨value, a, read, -, dec⟩
      · simp [decodeSlots, descs, checkInline, read, dec, bind, Except.bind,
          Functor.map, Except.map]
      · simp only [decodeSlots, descs, checkInline, read, dec,
          bind, Except.bind, ← rest]
        cases decodeSlots (β := β) slots <;> rfl
    | .offset _ :: slots =>
      simp only [decodeSlots, descs, checkInline,
        ← LawfulSszFieldsProjection.decodeSlots_check (β := β) slots, bind, Except.bind]
      cases decodeSlots (β := β) slots <;> rfl
    | [] => simp [decodeSlots, descs, checkInline, Functor.map, Except.map]
  decodeSlots_read {slots read} bodies made count starts := by
    match slots, made, count, starts with
    | .inline bytes :: slots, made, count, starts =>
      rcases LawfulSszProjection.decode_cases (α := α) bytes with
        ⟨fault, -, dec⟩ | ⟨value, a, read, conv, dec⟩
      · simp [decodeSlots, dec, bind, Except.bind] at made
      cases rest : decodeSlots (β := β) slots with
      | error fault => simp [decodeSlots, dec, rest, bind, Except.bind] at made
      | ok reader =>
        simp only [decodeSlots, dec, rest, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at made
        subst made
        have tail := LawfulSszFieldsProjection.decodeSlots_read bodies rest
          (by simpa [descs] using count) (by simpa [bodyStarts] using starts)
        simp only [descs, fillSlots, deserializeFields, read, tail, ofValues, bind,
          Except.bind, pure, Except.pure]
        rcases deserializeFields (descs β) (fillSlots slots bodies) with _ | values
        · rfl
        · cases others : ofValues (β := β) values <;> simp [others, conv]
    | .offset _ :: slots, made, count, starts =>
      cases rest : decodeSlots (β := β) slots with
      | error fault => simp [decodeSlots, rest, bind, Except.bind] at made
      | ok reader =>
        simp only [decodeSlots, rest, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at made
        subst made
        match bodies, starts with
        | [], starts => simp [bodyStarts] at starts
        | bytes :: bodies, starts =>
          have tail := LawfulSszFieldsProjection.decodeSlots_read bodies rest
            (by simpa [descs] using count) (by simpa [bodyStarts] using starts)
          rcases LawfulSszProjection.decode_cases (α := α) bytes with
            ⟨fault, read, dec⟩ | ⟨value, a, read, conv, dec⟩
          · simp [descs, fillSlots, deserializeFields, read, dec, bind, Except.bind]
          · simp only [descs, fillSlots, deserializeFields, read, dec, tail, ofValues,
              bind, Except.bind, pure, Except.pure]
            rcases deserializeFields (descs β) (fillSlots slots bodies) with _ | values
            · rfl
            · cases others : ofValues (β := β) values <;> simp [others, conv]
    | [], _, count, _ => simp [descs] at count

/-- A field and the fields after it read back from their untyped values when each of them does. -/
theorem SszFields.ofValues_toValues_prod {α β : Type} [SszType α] [SszFields β] {a : α} {b : β}
    (head : ofValue (toValue a) = .ok a) (tail : ofValues (toValues b) = .ok b) :
    ofValues (toValues (a, b)) = .ok (a, b) := by
  simp [toValues, ofValues, head, tail, bind, Except.bind, pure, Except.pure]

/-- A lawful field before lawful fields makes lawful fields. -/
instance {α β : Type} [SszType α] [LawfulSszType α] [SszFields β] [LawfulSszFields β] :
    LawfulSszFields (α × β) :=
  .ofProjection fun _ => SszFields.ofValues_toValues_prod (LawfulSszType.ofValue_toValue _)
    (LawfulSszFields.ofValues_toValues _)

/-- Fields of well-formed types, each admitting its value with counts that fit, all have roots. -/
theorem fieldRoots_total : ∀ {fields : List (Desc × Value)},
    (∀ field ∈ fields,
      field.1.wellFormed = .ok () ∧ Fits field.1 field.2 ∧ CommitmentSized field.1 field.2) →
    ∃ roots, fields.mapM (fun field => Ssz.hashTreeRoot field.1 field.2) = .ok roots
  | [], _ => ⟨[], rfl⟩
  | field :: fields, sound => by
    obtain ⟨root, rooted, -⟩ := Ssz.hashTreeRoot_total field.1 field.2
      (sound field (by simp)).1 (sound field (by simp)).2.1 (sound field (by simp)).2.2
    obtain ⟨roots, rest⟩ := fieldRoots_total fun other member =>
      sound other (List.mem_cons_of_mem _ member)
    exact ⟨root :: roots, by simp [List.mapM_cons, rooted, rest, bind, Except.bind, pure,
      Except.pure]⟩

/-- The fields of lawful types all have roots, when their counts fit. -/
theorem LawfulSszFieldsProjection.roots_total {β : Type} [SszFields β]
    [LawfulSszFieldsProjection β] (b : β)
    (sized : ∀ field ∈ (descs β).zip (toValues b), CommitmentSized field.1 field.2) :
    ∃ roots, ((descs β).zip (toValues b)).mapM
      (fun field => Ssz.hashTreeRoot field.1 field.2) = .ok roots :=
  fieldRoots_total fun field member =>
    ⟨allWellFormed_mem _ LawfulSszFieldsProjection.allWellFormed _ (List.of_mem_zip member).1,
      (LawfulSszFieldsProjection.fits b).2 field member, sized field member⟩

/-- The bytes of a struct are the untyped bytes of its fields' values. -/
private theorem encodeStruct_eq {β : Type} [SszFields β] [LawfulSszFieldsProjection β] (b : β) :
    encodeStruct b = serializeStruct (descs β) (toValues b) := by
  simp only [encodeStruct, serializeStruct, assembleStruct, LawfulSszFieldsProjection.encodes_eq]

/-- The fields that a struct's bytes encode are the typed fields of their untyped decoding. -/
private theorem decodeStruct_eq {β : Type} [SszFields β] [LawfulSszFieldsProjection β]
    (data : ByteArray) :
    decodeStruct (β := β) data =
      (do ofValues (β := β) (← deserializeStruct (descs β) data)) := by
  rw [decodeStruct, deserializeStruct]
  cases cut : structSlots (descs β) data with
  | error fault => rfl
  | ok pair =>
    obtain ⟨slots, leading⟩ := pair
    have count := structSlots_length cut
    simp only [bind, Except.bind, structBodies]
    have check := LawfulSszFieldsProjection.decodeSlots_check (β := β) slots
    by_cases offsets : (bodyStarts slots).isEmpty
    · -- With no bodies the size check runs first, then each field written in place.
      simp only [offsets, ite_true, Bool.not_true]
      cases bodies : offsetBodies data slots leading with
      | error fault => rfl
      | ok bodies' =>
        cases reader : decodeSlots (β := β) slots with
        | error fault =>
          rw [reader] at check
          have := deserializeFields_of_checkInline (descs β) slots bodies'
            (List.isEmpty_iff.mp offsets) check.symm
          simp [Functor.map, Except.map, this]
        | ok read =>
          simp only [Functor.map, Except.map]
          rw [LawfulSszFieldsProjection.decodeSlots_read bodies' reader count
            (offsetBodies_length bodies).symm]
          rfl
    · -- With bodies, the fields written in place run before the offsets are read.
      simp only [offsets, Bool.not_false]
      cases reader : decodeSlots (β := β) slots with
      | error fault =>
        rw [reader] at check
        simp [← check, Functor.map, Except.map]
      | ok read =>
        rw [reader] at check
        simp only [← check, Functor.map, Except.map]
        cases bodies : offsetBodies data slots leading with
        | error fault => rfl
        | ok bodies' =>
          simp only
          rw [LawfulSszFieldsProjection.decodeSlots_read bodies' reader count
            (offsetBodies_length bodies).symm]
          rfl

/--
A container is a lawful projection when its names are well formed and its fields convert back.

The names must be distinct, at least one, and one for each field.

The structure built from fields must give back those fields.
-/
theorem LawfulSszProjection.container {σ β : Type} [SszFields β] [LawfulSszFieldsProjection β]
    {names : List String} {fields : σ → β} {build : β → σ}
    (named : names.length = (descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (right : ∀ b, fields (build b) = b) :
    @LawfulSszProjection σ (SszType.container names fields build) := by
  letI := SszType.container names fields build
  obtain ⟨count, present, distinct⟩ := named
  have nonempty : descs β ≠ [] := fun empty => present (List.eq_nil_of_length_eq_zero (by
    simp [count, empty]))
  exact {
    wellFormed := by
      simp [desc, Desc.wellFormed, List.isEmpty_iff, nonempty, count, distinct,
        LawfulSszFieldsProjection.allWellFormed (β := β)]
    fits := fun s => .container (LawfulSszFieldsProjection.fits (fields s)).1
      (LawfulSszFieldsProjection.fits (fields s)).2
    toValue_of_ofValue := fun {value s} made => by
      cases value <;> simp only [ofValue] at made <;> try cases made
      rename_i values
      cases read : ofValues (β := β) values with
      | error fault => simp [read, Functor.map, Except.map] at made
      | ok b =>
        simp only [read, Functor.map, Except.map, Except.ok.injEq] at made
        subst made
        simp [toValue, right, LawfulSszFieldsProjection.toValues_of_ofValues read]
    root_eq := fun s => by
      -- The container of the field roots has the container's root.
      --
      -- A field that fails to root makes both fail alike.
      cases rooted : ((descs β).zip (toValues (fields s))).mapM
          (fun field => Ssz.hashTreeRoot field.1 field.2) with
      | ok roots =>
        simp only [root, LawfulSszFieldsProjection.roots_eq, rooted, bind, Except.bind,
          summaryRoot]
        exact hashTreeRoot_container_roots (LawfulSszFieldsProjection.fits (fields s)).1 rooted
      | error fault =>
        simp only [root, LawfulSszFieldsProjection.roots_eq, rooted, bind, Except.bind]
        exact (hashTreeRoot_container_refused (LawfulSszFieldsProjection.fits (fields s)).1
          rooted).symm
    ofValue_ne_error := fun {value fault} fits => by
      change Fits (.container names (descs β)) value at fits
      cases fits with
      | container paired each =>
        cases read : ofValues (β := β) _ with
        | error other =>
          exact absurd read (LawfulSszFieldsProjection.ofValues_ne_error paired each)
        | ok b => simp [ofValue, read, Functor.map, Except.map]
    encode_eq := fun s => by
      simp only [encode, encodeStruct_eq, desc, toValue, serialize_container_seq]
    decode_eq := fun data => by
      simp only [decode, decodeStruct_eq, desc, Ssz.deserialize]
      cases deserializeStruct (descs β) data <;> rfl }

/--
A container is lawful when its names are well formed and its two conversions undo each other.

The names must be distinct, at least one, and one for each field.
-/
theorem LawfulSszType.container {σ β : Type} [SszFields β] [LawfulSszFields β]
    {names : List String} {fields : σ → β} {build : β → σ}
    (named : names.length = (descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (left : ∀ s, build (fields s) = s) (right : ∀ b, fields (build b) = b) :
    @LawfulSszType σ (SszType.container names fields build) := by
  letI := SszType.container names fields build
  haveI := LawfulSszProjection.container named right
  exact .ofProjection fun s => by
    simp [toValue, ofValue, LawfulSszFields.ofValues_toValues, left, Functor.map, Except.map]

/--
A progressive container is a lawful projection when its layout and names are well formed.

The layout ends on a set bit, has at most 256 bits, and sets one bit for each field.

The names must be distinct, at least one, and one for each field.

The structure built from fields must give back those fields.
-/
theorem LawfulSszProjection.progressiveContainer {σ β : Type} [SszFields β]
    [LawfulSszFieldsProjection β] {active : List Bool} {names : List String} {fields : σ → β}
    {build : β → σ}
    (layout : active.getLast? = some true ∧ active.length ≤ maxActiveFields ∧
      active.count true = (descs β).length)
    (named : names.length = (descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (right : ∀ b, fields (build b) = b) :
    @LawfulSszProjection σ (SszType.progressiveContainer active names fields build) := by
  letI := SszType.progressiveContainer active names fields build
  -- EIP-7495 codes a progressive container as a container of the same fields.
  have ordinary := LawfulSszProjection.container named right
  obtain ⟨last, narrow, set⟩ := layout
  obtain ⟨count, present, distinct⟩ := named
  have nonempty : descs β ≠ [] := fun empty => present (List.eq_nil_of_length_eq_zero (by
    simp [count, empty]))
  have occupied : active ≠ [] := by rintro rfl; simp at last
  exact {
    wellFormed := by
      simp [desc, Desc.wellFormed, List.isEmpty_iff, occupied, last, Nat.not_lt.mpr narrow,
        nonempty, ← set, List.count, count, distinct,
        LawfulSszFieldsProjection.allWellFormed (β := β)]
    fits := fun s => .progressiveContainer (LawfulSszFieldsProjection.fits (fields s)).1
      (LawfulSszFieldsProjection.fits (fields s)).2
    toValue_of_ofValue := ordinary.toValue_of_ofValue
    root_eq := fun s => by
      -- The progressive container of the field roots has the container's root.
      --
      -- A field that fails to root makes both fail alike.
      cases rooted : ((descs β).zip (toValues (fields s))).mapM
          (fun field => Ssz.hashTreeRoot field.1 field.2) with
      | ok roots =>
        simp only [root, LawfulSszFieldsProjection.roots_eq, rooted, bind, Except.bind,
          summaryRoot]
        exact hashTreeRoot_progressiveContainer_roots
          (LawfulSszFieldsProjection.fits (fields s)).1 rooted
      | error fault =>
        simp only [root, LawfulSszFieldsProjection.roots_eq, rooted, bind, Except.bind]
        exact (hashTreeRoot_progressiveContainer_refused
          (LawfulSszFieldsProjection.fits (fields s)).1
          (by rw [← set, List.count]; congr)
          (by simpa [bitsPerChunk, bytesPerChunk, maxActiveFields] using narrow) rooted).symm
    ofValue_ne_error := fun {value fault} fits => by
      change Fits (.progressiveContainer active names (descs β)) value at fits
      cases fits with
      | progressiveContainer paired each =>
        exact ordinary.ofValue_ne_error (.container paired each)
    encode_eq := ordinary.encode_eq
    decode_eq := fun data => by
      simpa only [decode, desc, Ssz.deserialize, ofValue] using ordinary.decode_eq data }

/--
A progressive container is lawful when its layout and names are well formed.

The layout ends on a set bit, has at most 256 bits, and sets one bit for each field.

The names must be distinct, at least one, and one for each field.

The two conversions must undo each other.
-/
theorem LawfulSszType.progressiveContainer {σ β : Type} [SszFields β] [LawfulSszFields β]
    {active : List Bool} {names : List String} {fields : σ → β} {build : β → σ}
    (layout : active.getLast? = some true ∧ active.length ≤ maxActiveFields ∧
      active.count true = (descs β).length)
    (named : names.length = (descs β).length ∧ names ≠ [] ∧ names.Nodup)
    (left : ∀ s, build (fields s) = s) (right : ∀ b, fields (build b) = b) :
    @LawfulSszType σ (SszType.progressiveContainer active names fields build) := by
  letI := SszType.progressiveContainer active names fields build
  haveI := LawfulSszProjection.progressiveContainer layout named right
  exact .ofProjection (LawfulSszType.container named left right).ofValue_toValue

end EthLib.Serialization.Ssz
