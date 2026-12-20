module

public import EthLib.Base.Proofs.Except
public import EthLib.Serialization.Proofs.Rlp.Codec
public import EthLib.Serialization.Rlp.Fields

/-!
# Proofs: the decoder of the fields of a structure

The decoders of fields form a lawful applicative, and their counts add up along a sequence.

The lemmas below give the count, the read and the success of each decoder.

So a proof need not unfold one.
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

open EthLib.Base

namespace FieldsDecoder

variable {ε α β : Type}

/-- The decoders of fields satisfy the laws of an applicative.

Each law holds of the count, since addition is associative with 0 as its unit.

It holds of the read, since the reads form a lawful monad. -/
instance : LawfulApplicative (FieldsDecoder ε) where
  -- A constant map is a map, as in every functor.
  map_const := rfl
  -- The identity map keeps the count, and keeps the read by the laws of the reads.
  id_map decoder := FieldsDecoder.ext rfl (id_map decoder.read)
  -- Two maps keep the count, and compose on the read.
  comp_map f g decoder := FieldsDecoder.ext rfl (comp_map f g decoder.read)
  -- The two one-sided sequences are sequences of a constant map, by their definitions.
  seqLeft_eq _ _ := rfl
  seqRight_eq _ _ := rfl
  -- A constant first takes no item: `0 + n = n`.
  pure_seq f decoder := FieldsDecoder.ext (Nat.zero_add _) (pure_seq f decoder.read)
  -- A map of a constant is a constant, with no item.
  map_pure f a := FieldsDecoder.ext rfl (map_pure (f := FieldsRead ε) f a)
  -- A constant second takes no item: `n + 0 = n`.
  seq_pure decoder a := FieldsDecoder.ext rfl (seq_pure decoder.read a)
  -- Three decoders take `(a + b) + c = a + (b + c)` items, in either grouping.
  seq_assoc first second third :=
    FieldsDecoder.ext (Nat.add_assoc _ _ _).symm (seq_assoc first.read second.read third.read)

/-! ## The count -/

/-- A constant takes no item. -/
@[simp] theorem count_pure (a : α) : (pure a : FieldsDecoder ε α).count = 0 := rfl

/-- A function of the value of fields takes their items. -/
@[simp] theorem count_map (f : α → β) (decoder : FieldsDecoder ε α) :
    (f <$> decoder).count = decoder.count :=
  rfl

/-- Two decoders, one after the other, take the items of both. -/
@[simp] theorem count_seq (first : FieldsDecoder ε (α → β)) (second : FieldsDecoder ε α) :
    (first <*> second).count = first.count + second.count :=
  rfl

/-- Two decoders that keep the value of the first take the items of both. -/
@[simp] theorem count_seqLeft (first : FieldsDecoder ε α) (second : FieldsDecoder ε β) :
    (first <* second).count = first.count + second.count :=
  rfl

/-- Two decoders that keep the value of the second take the items of both. -/
@[simp] theorem count_seqRight (first : FieldsDecoder ε α) (second : FieldsDecoder ε β) :
    (first *> second).count = first.count + second.count :=
  rfl

/-- One field takes one item. -/
@[simp] theorem count_fieldAt (decode : Nat → Item → Except ε α) : (fieldAt decode).count = 1 :=
  rfl

/-- One field of a type with a codec takes one item. -/
@[simp] theorem count_field [Codec α] : (field : FieldsDecoder RlpError α).count = 1 := rfl

/-- One field decoded without its position takes one item. -/
@[simp] theorem count_fieldWith (decode : Item → Except ε α) : (fieldWith decode).count = 1 :=
  rfl

/-- One field kept as its item takes one item. -/
@[simp] theorem count_rawItem : (rawItem : FieldsDecoder ε Item).count = 1 := rfl

/-- Fields under a condition take their items when it holds, and none otherwise. -/
@[simp] theorem count_presentIf (p : Prop) [Decidable p] (decoder : FieldsDecoder ε α) :
    (presentIf p decoder).count = if p then decoder.count else 0 := by
  -- Each branch of the condition gives its count.
  unfold presentIf
  split <;> simp_all

/-- A field that appears at fork `f` takes one item from `f` on, and none before. -/
@[simp] theorem count_since (f fork : Fork) [Codec α] :
    (since f fork : FieldsDecoder RlpError (Since f fork α)).count =
      if f ≤ fork then 1 else 0 := by
  -- It is one field under the condition `f ≤ fork`.
  simp [since]

/-- A step after the fields takes no further item. -/
@[simp] theorem count_bindExcept (decoder : FieldsDecoder ε α) (step : α → Except ε β) :
    (decoder.bindExcept step).count = decoder.count :=
  rfl

/-! ## The read -/

/-- A read that succeeds had at least the count of items, and leaves those after them. -/
theorem count_le_and_rest_eq_drop_of_run {decoder : FieldsDecoder ε α} {missing : ε}
    {items rest : List (Item × Nat)} {value : α}
    (h : decoder.run missing items = .ok (value, rest)) :
    decoder.count ≤ items.length ∧ rest = items.drop decoder.count :=
  decoder.count_le_and_rest_eq_drop h

/-- A read of at least the count of items sees only the first that many: the rest pass through. -/
theorem run_append_of_count_le (decoder : FieldsDecoder ε α) (missing other : ε)
    {items : List (Item × Nat)} (extra : List (Item × Nat)) (h : decoder.count ≤ items.length) :
    decoder.run missing (items ++ extra) =
      (fun p => (p.1, p.2 ++ extra)) <$> decoder.run other items :=
  decoder.read_append_of_count_le missing other extra h

/-- A read of at least the count of items never meets the error for a missing item. -/
theorem run_eq_run_of_count_le (decoder : FieldsDecoder ε α) (missing other : ε)
    {items : List (Item × Nat)} (h : decoder.count ≤ items.length) :
    decoder.run missing items = decoder.run other items := by
  -- No item follows, so only the error for a missing item changes, and it is never met.
  have hAppend := decoder.run_append_of_count_le missing other [] h
  simp only [List.append_nil] at hAppend
  rw [hAppend]
  cases decoder.run other items <;> rfl

/-- A constant reads no item. -/
@[simp] theorem run_pure (a : α) (missing : ε) (items : List (Item × Nat)) :
    (pure a : FieldsDecoder ε α).run missing items = pure (a, items) :=
  rfl

/-- A function of the value of fields reads their items, then applies to the value. -/
@[simp] theorem run_map (f : α → β) (decoder : FieldsDecoder ε α) (missing : ε)
    (items : List (Item × Nat)) :
    (f <$> decoder).run missing items = (fun p => (f p.1, p.2)) <$> decoder.run missing items := by
  -- The map of the reads, in the reader and then in the state.
  show ((f <$> decoder.read).run missing).run items = _
  rw [ReaderT.run_map, StateT.run_map]
  rfl

/-- Two decoders read the items of the first, then the second reads from where the first stops. -/
@[simp] theorem run_seq (first : FieldsDecoder ε (α → β)) (second : FieldsDecoder ε α)
    (missing : ε) (items : List (Item × Nat)) :
    (first <*> second).run missing items =
      first.run missing items >>= fun p =>
        (fun q => (p.1 q.1, q.2)) <$> second.run missing p.2 := by
  -- The sequence of the reads, in the reader and then in the state.
  show ((first.read <*> second.read).run missing).run items = _
  simp only [ReaderT.run_seq, StateT.run_seq]
  rfl

/-- Two decoders that keep the value of the first read both, one after the other. -/
@[simp] theorem run_seqLeft (first : FieldsDecoder ε α) (second : FieldsDecoder ε β)
    (missing : ε) (items : List (Item × Nat)) :
    (first <* second).run missing items =
      first.run missing items >>= fun p => (fun q => (p.1, q.2)) <$> second.run missing p.2 := by
  -- It is a sequence after a constant map.
  rw [seqLeft_eq, run_seq, run_map]
  cases first.run missing items <;> rfl

/-- Two decoders that keep the value of the second read both, one after the other. -/
@[simp] theorem run_seqRight (first : FieldsDecoder ε α) (second : FieldsDecoder ε β)
    (missing : ε) (items : List (Item × Nat)) :
    (first *> second).run missing items =
      first.run missing items >>= fun p => second.run missing p.2 := by
  -- It is a sequence after a constant map.
  rw [seqRight_eq, run_seq, run_map]
  cases first.run missing items with
  -- A failed first read fails alike on both sides.
  | error e => rfl
  | ok p =>
    -- The value of the second read passes through the identity.
    show (fun q => (id q.1, q.2)) <$> second.run missing p.2 = second.run missing p.2
    cases second.run missing p.2 <;> rfl

/-- One field with no item left fails with the error for a missing item. -/
@[simp] theorem run_fieldAt_nil (decode : Nat → Item → Except ε α) (missing : ε) :
    (fieldAt decode).run missing [] = .error missing :=
  rfl

/-- One field decodes the first item with its position, and leaves the items after it. -/
@[simp] theorem run_fieldAt_cons (decode : Nat → Item → Except ε α) (missing : ε) (item : Item)
    (position : Nat) (rest : List (Item × Nat)) :
    (fieldAt decode).run missing ((item, position) :: rest) =
      (fun value => (value, rest)) <$> decode position item := by
  -- The decode of the first item, then the items after it.
  show (do return (← decode position item, rest)) = _
  cases decode position item <;> rfl

/-- One field of a type with a codec is one field decoded by that codec, with its position. -/
theorem field_eq [Codec α] : (field : FieldsDecoder RlpError α) = fieldAt Item.field := rfl

/-- One field decoded without its position is one field whose decode ignores it. -/
theorem fieldWith_eq (decode : Item → Except ε α) : fieldWith decode = fieldAt fun _ => decode :=
  rfl

/-- One field kept as its item is one field whose decode always succeeds. -/
theorem rawItem_eq : (rawItem : FieldsDecoder ε Item) = fieldWith .ok := rfl

/-- One field of a type with a codec, with no item left, fails with the error for a missing item.
-/
@[simp] theorem run_field_nil [Codec α] (missing : RlpError) :
    (field : FieldsDecoder RlpError α).run missing [] = .error missing :=
  rfl

/-- One field of a type with a codec decodes its item, and an error names its position. -/
theorem run_field_cons [Codec α] (missing : RlpError) (item : Item) (position : Nat)
    (rest : List (Item × Nat)) :
    (field : FieldsDecoder RlpError α).run missing ((item, position) :: rest) =
      (fun value => (value, rest)) <$> Item.field position item :=
  run_fieldAt_cons _ missing item position rest

/-- A field of a lawful codec reads its value back from the item of that value. -/
@[simp] theorem run_field_toItem_cons [Codec α] [LawfulCodec α] (value : α) (missing : RlpError)
    (position : Nat) (rest : List (Item × Nat)) :
    (field : FieldsDecoder RlpError α).run missing ((Codec.toItem value, position) :: rest) =
      pure (value, rest) := by
  -- The codec reads its own item back.
  rw [run_field_cons, Item.field_toItem]
  rfl

/-- One field decoded without its position, with no item left, fails with the missing error. -/
@[simp] theorem run_fieldWith_nil (decode : Item → Except ε α) (missing : ε) :
    (fieldWith decode).run missing [] = .error missing :=
  rfl

/-- One field decoded without its position decodes the first item. -/
@[simp] theorem run_fieldWith_cons (decode : Item → Except ε α) (missing : ε) (item : Item)
    (position : Nat) (rest : List (Item × Nat)) :
    (fieldWith decode).run missing ((item, position) :: rest) =
      (fun value => (value, rest)) <$> decode item :=
  run_fieldAt_cons _ missing item position rest

/-- One field kept as its item, with no item left, fails with the error for a missing item. -/
@[simp] theorem run_rawItem_nil (missing : ε) :
    (rawItem : FieldsDecoder ε Item).run missing [] = .error missing :=
  rfl

/-- One field kept as its item reads the first item as it is. -/
@[simp] theorem run_rawItem_cons (missing : ε) (item : Item) (position : Nat)
    (rest : List (Item × Nat)) :
    (rawItem : FieldsDecoder ε Item).run missing ((item, position) :: rest) = pure (item, rest) :=
  rfl

/-- Fields under a condition that holds read as the fields themselves. -/
@[simp] theorem run_presentIf_of_pos {p : Prop} [Decidable p] (hp : p)
    (decoder : FieldsDecoder ε α) (missing : ε) (items : List (Item × Nat)) :
    (presentIf p decoder).run missing items =
      (fun q => (fun _ => q.1, q.2)) <$> decoder.run missing items := by
  -- The branch under the condition.
  simp [presentIf, hp]

/-- Fields under a condition that fails read no item and hold nothing. -/
@[simp] theorem run_presentIf_of_neg {p : Prop} [Decidable p] (hp : ¬p)
    (decoder : FieldsDecoder ε α) (missing : ε) (items : List (Item × Nat)) :
    (presentIf p decoder).run missing items = pure (fun holds => absurd holds hp, items) := by
  -- The branch without the condition.
  simp [presentIf, hp]

/-- A field that appears at fork `f` is one field under the condition `f ≤ fork`. -/
theorem since_eq (f fork : Fork) [Codec α] :
    (since f fork : FieldsDecoder RlpError (Since f fork α)) = presentIf (f ≤ fork) field :=
  rfl

/-- A field that appears at fork `f` reads one field at a fork from `f` on. -/
@[simp] theorem run_since_of_le {f fork : Fork} (h : f ≤ fork) [Codec α] (missing : RlpError)
    (items : List (Item × Nat)) :
    (since f fork : FieldsDecoder RlpError (Since f fork α)).run missing items =
      (fun q => (fun _ => q.1, q.2)) <$> (field : FieldsDecoder RlpError α).run missing items :=
  run_presentIf_of_pos h _ missing items

/-- A field that appears at fork `f` reads no item, and holds nothing, at a fork before `f`. -/
@[simp] theorem run_since_of_not_le {f fork : Fork} (h : ¬f ≤ fork) [Codec α]
    (missing : RlpError) (items : List (Item × Nat)) :
    (since f fork : FieldsDecoder RlpError (Since f fork α)).run missing items =
      pure (fun holds => absurd holds h, items) :=
  run_presentIf_of_neg h _ missing items

/-- A step after the fields runs on their value, after their read, and reads no item. -/
@[simp] theorem run_bindExcept (decoder : FieldsDecoder ε α) (step : α → Except ε β)
    (missing : ε) (items : List (Item × Nat)) :
    (decoder.bindExcept step).run missing items =
      decoder.run missing items >>= fun p => (fun value => (value, p.2)) <$> step p.1 := by
  -- The read of the fields, then the step lifted into the reads.
  show ((decoder.read >>= fun a => (monadLift (step a) : FieldsRead ε β)).run missing).run
    items = ((decoder.read.run missing).run items >>= _)
  simp only [ReaderT.run_bind, StateT.run_bind]
  cases (decoder.read.run missing).run items with
  -- A failed read fails alike on both sides.
  | error e => rfl
  -- The step leaves the items as the read left them.
  | ok p => cases step p.1 <;> rfl

/-! ## The success of a read

A proof that an item holds a structure takes its read apart with these lemmas, field by field. -/

/-- A constant succeeds on any items, with its value, and leaves them all. -/
@[simp] theorem run_pure_eq_ok_iff {a value : α} {missing : ε} {items rest : List (Item × Nat)} :
    (pure a : FieldsDecoder ε α).run missing items = .ok (value, rest) ↔
      value = a ∧ rest = items := by
  -- The read of a constant is its value with the items.
  rw [run_pure]
  show Except.ok (a, items) = _ ↔ _
  simp [eq_comm]

/-- A function of a read succeeds exactly when the read succeeds. -/
theorem run_map_eq_ok_iff {f : α → β} {decoder : FieldsDecoder ε α} {missing : ε}
    {items rest : List (Item × Nat)} {value : β} :
    (f <$> decoder).run missing items = .ok (value, rest) ↔
      ∃ a, decoder.run missing items = .ok (a, rest) ∧ value = f a := by
  -- A map succeeds exactly when the read under it does.
  rw [run_map, map_ok_iff]
  constructor
  · rintro ⟨⟨a, rest'⟩, hRun, hEq⟩
    -- The value is the function applied to the value read, and the rest is unchanged.
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨a, hRun, rfl⟩
  · rintro ⟨a, hRun, rfl⟩
    -- The read succeeds, so its map does.
    exact ⟨(a, rest), hRun, rfl⟩

/-- A sequence of two reads succeeds exactly when each succeeds, the second after the first. -/
theorem run_seq_eq_ok_iff {first : FieldsDecoder ε (α → β)} {second : FieldsDecoder ε α}
    {missing : ε} {items rest : List (Item × Nat)} {value : β} :
    (first <*> second).run missing items = .ok (value, rest) ↔
      ∃ f middle a, first.run missing items = .ok (f, middle) ∧
        second.run missing middle = .ok (a, rest) ∧ value = f a := by
  -- A bind succeeds exactly when both of its reads do.
  rw [run_seq, bind_ok_iff]
  constructor
  · rintro ⟨⟨f, middle⟩, hFirst, hSecond⟩
    -- The second read succeeds on the items that the first leaves.
    have hMap : (fun q => (f q.1, q.2)) <$> second.run missing middle = .ok (value, rest) :=
      hSecond
    obtain ⟨⟨a, rest'⟩, hRun, hEq⟩ := map_ok_iff.mp hMap
    -- The value is the function of the first applied to the value of the second.
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨f, middle, a, hFirst, hRun, rfl⟩
  · rintro ⟨f, middle, a, hFirst, hSecond, rfl⟩
    -- Both reads succeed, one after the other.
    exact ⟨(f, middle), hFirst, by rw [hSecond]; rfl⟩

/-- One field reads exactly when an item is left and its decode succeeds. -/
theorem run_fieldAt_eq_ok_iff {decode : Nat → Item → Except ε α} {missing : ε}
    {items rest : List (Item × Nat)} {value : α} :
    (fieldAt decode).run missing items = .ok (value, rest) ↔
      ∃ item position, items = (item, position) :: rest ∧ decode position item = .ok value := by
  cases items with
  -- With no item left, the read fails.
  | nil => simp
  | cons p tail =>
    -- The first item and its position.
    obtain ⟨item, position⟩ := p
    rw [run_fieldAt_cons, map_ok_iff]
    constructor
    · rintro ⟨a, hDecode, hEq⟩
      -- The value is the decode of the first item, and the rest is the items after it.
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨item, position, rfl, hDecode⟩
    · rintro ⟨item', position', hEq, hDecode⟩
      -- The first item and its position are those of the statement.
      simp only [List.cons.injEq, Prod.mk.injEq] at hEq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEq
      exact ⟨value, hDecode, rfl⟩

/-- A field of a lawful codec reads a value exactly from the item of that value. -/
theorem run_field_eq_ok_iff [Codec α] [LawfulCodec α] {missing : RlpError}
    {items rest : List (Item × Nat)} {value : α} :
    (field : FieldsDecoder RlpError α).run missing items = .ok (value, rest) ↔
      ∃ position, items = (Codec.toItem value, position) :: rest := by
  -- A field of a codec is one field decoded with its position.
  rw [field_eq, run_fieldAt_eq_ok_iff]
  constructor
  · rintro ⟨item, position, rfl, hDecode⟩
    -- An item that holds a value is the item of that value.
    rw [LawfulCodec.toItem_of_ofItem (Item.field_eq_ok.mp hDecode)]
    exact ⟨position, rfl⟩
  · rintro ⟨position, rfl⟩
    -- The item of a value holds that value.
    exact ⟨_, position, rfl, Item.field_toItem position value⟩

/-- One field decoded without its position reads exactly when an item is left that it decodes. -/
theorem run_fieldWith_eq_ok_iff {decode : Item → Except ε α} {missing : ε}
    {items rest : List (Item × Nat)} {value : α} :
    (fieldWith decode).run missing items = .ok (value, rest) ↔
      ∃ item position, items = (item, position) :: rest ∧ decode item = .ok value :=
  -- It is one field whose decode ignores the position.
  run_fieldAt_eq_ok_iff

/-- One field kept as its item reads exactly the first item. -/
theorem run_rawItem_eq_ok_iff {missing : ε} {items rest : List (Item × Nat)} {value : Item} :
    (rawItem : FieldsDecoder ε Item).run missing items = .ok (value, rest) ↔
      ∃ position, items = (value, position) :: rest := by
  -- It is one field whose decode always succeeds with the item.
  rw [rawItem_eq, run_fieldWith_eq_ok_iff]
  simp

/-- Fields under a condition read as the fields when it holds, and read no item otherwise. -/
theorem run_presentIf_eq_ok_iff {p : Prop} [Decidable p] {decoder : FieldsDecoder ε α}
    {missing : ε} {items rest : List (Item × Nat)} {value : p → α} :
    (presentIf p decoder).run missing items = .ok (value, rest) ↔
      if hp : p then decoder.run missing items = .ok (value hp, rest) else rest = items := by
  -- Whether the condition holds.
  by_cases hp : p
  · -- Under the condition, the value is the value of the fields.
    rw [run_presentIf_of_pos hp, map_ok_iff, dite_eq_left_of_eq_true (eq_true hp)]
    constructor
    · rintro ⟨⟨a, rest'⟩, hRun, hEq⟩
      -- The value and the rest are those of the fields.
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact hRun
    · intro hRun
      -- The value under the condition is the value of the fields, whatever proof it is given.
      exact ⟨(value hp, rest), hRun, rfl⟩
  · -- Without it, the value holds nothing, and no item is read.
    rw [run_presentIf_of_neg hp, dite_eq_right_of_eq_false (eq_false hp)]
    -- The value is unique, so only the rest matters.
    show Except.ok _ = _ ↔ _
    simp only [Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => h.2.symm, fun h => ⟨funext fun holds => absurd holds hp, h.symm⟩⟩

/-- A field from fork `f` of a lawful codec reads a value exactly from the items it writes.

From `f` on that is the item of the value, and before `f` it is no item. -/
theorem run_since_eq_ok_iff {f fork : Fork} [Codec α] [LawfulCodec α] {missing : RlpError}
    {items rest : List (Item × Nat)} {value : Since f fork α} :
    (since f fork : FieldsDecoder RlpError (Since f fork α)).run missing items =
        .ok (value, rest) ↔
      ∃ taken, items = taken ++ rest ∧ taken.map Prod.fst = Item.ofSince value := by
  -- First the success of the fields under the condition.
  refine (run_presentIf_eq_ok_iff (decoder := (field : FieldsDecoder RlpError α))
    (value := value)).trans ?_
  unfold Item.ofSince
  by_cases h : f ≤ fork
  · -- From `f` on, one field holds the value.
    simp only [h, ↓reduceDIte, run_field_eq_ok_iff]
    constructor
    · rintro ⟨position, rfl⟩
      exact ⟨[(Codec.toItem (value h), position)], rfl, rfl⟩
    · rintro ⟨taken, rfl, hTaken⟩
      -- The items taken are one item, the item of the value.
      match taken, hTaken with
      | [(item, position)], hTaken =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hTaken
        exact ⟨position, by rw [hTaken]; rfl⟩
  · -- Before `f`, no item is read.
    simp only [h, ↓reduceDIte]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨taken, rfl, hTaken⟩
      rw [List.map_eq_nil_iff.mp hTaken]
      rfl

/-- A step after the fields succeeds exactly when the fields and then the step succeed. -/
theorem run_bindExcept_eq_ok_iff {decoder : FieldsDecoder ε α} {step : α → Except ε β}
    {missing : ε} {items rest : List (Item × Nat)} {value : β} :
    (decoder.bindExcept step).run missing items = .ok (value, rest) ↔
      ∃ a, decoder.run missing items = .ok (a, rest) ∧ step a = .ok value := by
  -- A bind succeeds exactly when the read and then the step succeed.
  rw [run_bindExcept, bind_ok_iff]
  constructor
  · rintro ⟨⟨a, middle⟩, hRun, hStep⟩
    -- The step leaves the items as the read left them.
    have hMap : (fun value => (value, middle)) <$> step a = .ok (value, rest) := hStep
    obtain ⟨b, hStepOk, hEq⟩ := map_ok_iff.mp hMap
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨a, hRun, hStepOk⟩
  · rintro ⟨a, hRun, hStep⟩
    -- The read succeeds, then the step on its value.
    exact ⟨(a, rest), hRun, by rw [hStep]; rfl⟩

/-- Items numbered from a position are the first components of their numbered form. -/
theorem eq_map_fst_of_zipIdx_eq {items : List Item} {start : Nat} {numbered : List (Item × Nat)}
    (h : items.zipIdx start = numbered) : items = numbered.map Prod.fst := by
  -- Dropping the positions gives the items back.
  rw [← h, List.zipIdx_map_fst]

/-! ## Decoding a list of items -/

/-- A list of another length than the count fails first, with the error for its length. -/
theorem decodeItems_of_length_ne (decoder : FieldsDecoder ε α) (wrongCount : Nat → ε)
    {items : List Item} (h : items.length ≠ decoder.count) :
    decoder.decodeItems wrongCount items = .error (wrongCount items.length) := by
  -- The count check fails before any read.
  simp [decodeItems, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A list of exactly the count of items holds what the fields read from it, numbered from 0. -/
@[simp] theorem decodeItems_of_length_eq (decoder : FieldsDecoder ε α) (wrongCount : Nat → ε)
    {items : List Item} (h : items.length = decoder.count) :
    decoder.decodeItems wrongCount items =
      Prod.fst <$> decoder.run (wrongCount items.length) items.zipIdx := by
  -- The count check passes, so the fields read the items.
  simp only [decodeItems, h, ne_eq, not_true_eq_false, ↓reduceIte]
  cases decoder.run (wrongCount decoder.count) items.zipIdx <;> rfl

/-- A list holds a value exactly when it has the count of items and the fields read it from all.
-/
theorem decodeItems_eq_ok_iff {decoder : FieldsDecoder ε α} {wrongCount : Nat → ε}
    {items : List Item} {value : α} :
    decoder.decodeItems wrongCount items = .ok value ↔
      items.length = decoder.count ∧
        decoder.run (wrongCount items.length) items.zipIdx = .ok (value, []) := by
  -- Whether the list has the count of items.
  by_cases hLength : items.length = decoder.count
  · -- With the count, the decode is the read of the fields.
    rw [decodeItems_of_length_eq decoder wrongCount hLength, map_ok_iff]
    constructor
    · rintro ⟨⟨value', rest⟩, hRun, rfl⟩
      -- The fields take all the items, so none is left.
      have hRest := (decoder.count_le_and_rest_eq_drop_of_run hRun).2
      rw [List.drop_eq_nil_of_le (by simp [hLength])] at hRest
      exact ⟨hLength, hRest ▸ hRun⟩
    · rintro ⟨-, hRun⟩
      -- A read that takes all the items gives the decode.
      exact ⟨(value, []), hRun, rfl⟩
  · -- With another length, the decode fails.
    rw [decodeItems_of_length_ne decoder wrongCount hLength]
    simp [hLength]

/-- A list of fewer items than the count fails first, with the error for its length. -/
theorem decodeLeadingItems_of_length_lt (decoder : FieldsDecoder ε α) (tooFew : Nat → ε)
    {items : List Item} (h : items.length < decoder.count) :
    decoder.decodeLeadingItems tooFew items = .error (tooFew items.length) := by
  -- The count check fails before any read.
  simp [decodeLeadingItems, h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A list of at least the count of items holds what the fields read from its front. -/
theorem decodeLeadingItems_of_count_le (decoder : FieldsDecoder ε α) (tooFew : Nat → ε)
    {items : List Item} (h : decoder.count ≤ items.length) :
    decoder.decodeLeadingItems tooFew items =
      (fun p => (p.1, p.2.map Prod.fst)) <$> decoder.run (tooFew items.length) items.zipIdx := by
  -- The count check passes, so the fields read the front of the items.
  simp only [decodeLeadingItems, Nat.not_lt.mpr h, ↓reduceIte]
  cases decoder.run (tooFew items.length) items.zipIdx <;> rfl

/-- Items after the fields only pass through, as [EIP-8][eip8] asks: the value read ignores them.

[eip8]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8.md
-/
theorem decodeLeadingItems_append (decoder : FieldsDecoder ε α) (tooFew : Nat → ε)
    {items : List Item} (extra : List Item) (h : decoder.count ≤ items.length) :
    decoder.decodeLeadingItems tooFew (items ++ extra) =
      (fun p => (p.1, p.2 ++ extra)) <$> decoder.decodeLeadingItems tooFew items := by
  -- Both lists have at least the count of items.
  rw [decodeLeadingItems_of_count_le decoder tooFew (by simp; omega),
    decodeLeadingItems_of_count_le decoder tooFew h, List.zipIdx_append,
    decoder.run_append_of_count_le _ (tooFew items.length) _ (by simpa using h)]
  -- The items after the fields pass through, with their positions dropped.
  cases decoder.run (tooFew items.length) items.zipIdx with
  | error e => rfl
  | ok p =>
    show Except.ok _ = Except.ok _
    simp [List.zipIdx_map_fst]

/-- On a list of exactly the count of items, both decoders agree, and nothing is left over. -/
theorem decodeLeadingItems_of_length_eq (decoder : FieldsDecoder ε α) (wrongCount : Nat → ε)
    {items : List Item} (h : items.length = decoder.count) :
    decoder.decodeLeadingItems wrongCount items =
      (fun value => (value, [])) <$> decoder.decodeItems wrongCount items := by
  -- Both decoders pass their count check and read the same items.
  rw [decodeLeadingItems_of_count_le decoder wrongCount (Nat.le_of_eq h.symm),
    decodeItems_of_length_eq decoder wrongCount h]
  cases hRun : decoder.run (wrongCount items.length) items.zipIdx with
  -- A failed read fails alike on both sides.
  | error e => rfl
  | ok p =>
    -- The fields take all the items, so none is left.
    obtain ⟨value, rest⟩ := p
    have hRest := (decoder.count_le_and_rest_eq_drop_of_run hRun).2
    rw [List.drop_eq_nil_of_le (by simp [h])] at hRest
    subst hRest
    rfl

end FieldsDecoder

/-! ## Decoding a structure -/

section Decode

variable {α : Type}

/-- A byte string holds no structure. -/
@[simp] theorem Item.decodeFields_bytes (decoder : FieldsDecoder RlpError α) (data : ByteArray) :
    Item.decodeFields decoder (.bytes data) = .error .bytesAsList :=
  rfl

/-- A list holds the structure that its items hold, with the count of fields as the expected count.
-/
@[simp] theorem Item.decodeFields_list (decoder : FieldsDecoder RlpError α) (items : List Item) :
    Item.decodeFields decoder (.list items) =
      decoder.decodeItems (.wrongFieldCount decoder.count) items :=
  rfl

/-- A structure decodes to a value exactly when its item is a list of as many items as it takes.

The fields must then read the value from all those items. -/
theorem Item.decodeFields_eq_ok_iff {decoder : FieldsDecoder RlpError α} {item : Item}
    {value : α} :
    Item.decodeFields decoder item = .ok value ↔
      ∃ items, item = .list items ∧ items.length = decoder.count ∧
        decoder.run (.wrongFieldCount decoder.count items.length) items.zipIdx =
          .ok (value, []) := by
  cases item with
  -- A byte string fails.
  | bytes data => simp
  -- A list decodes as its items do.
  | list items => simp [FieldsDecoder.decodeItems_eq_ok_iff]

/-- A byte string holds no structure, even when items after the fields are allowed. -/
@[simp] theorem Item.decodeLeadingFields_bytes (decoder : FieldsDecoder RlpError α)
    (data : ByteArray) : Item.decodeLeadingFields decoder (.bytes data) = .error .bytesAsList :=
  rfl

/-- A list holds the structure that the front of its items holds. -/
@[simp] theorem Item.decodeLeadingFields_list (decoder : FieldsDecoder RlpError α)
    (items : List Item) :
    Item.decodeLeadingFields decoder (.list items) =
      Prod.fst <$> decoder.decodeLeadingItems (.wrongFieldCount decoder.count) items := by
  -- The value, without the items after the fields.
  show (do let (value, _) ← decoder.decodeLeadingItems (.wrongFieldCount decoder.count) items
           return value) = _
  cases decoder.decodeLeadingItems (.wrongFieldCount decoder.count) items <;> rfl

/-- On a list of exactly as many items as the fields take, the exact and at-least decoders agree.
-/
theorem Item.decodeLeadingFields_list_of_length_eq (decoder : FieldsDecoder RlpError α)
    {items : List Item} (h : items.length = decoder.count) :
    Item.decodeLeadingFields decoder (.list items) = Item.decodeFields decoder (.list items) := by
  -- Both read all the items with the same check.
  rw [Item.decodeLeadingFields_list, Item.decodeFields_list,
    FieldsDecoder.decodeLeadingItems_of_length_eq decoder _ h]
  cases decoder.decodeItems (.wrongFieldCount decoder.count) items <;> rfl

/-- Items after the fields change nothing, as [EIP-8][eip8] asks.

[eip8]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8.md
-/
theorem Item.decodeLeadingFields_list_append (decoder : FieldsDecoder RlpError α)
    {items : List Item} (extra : List Item) (h : decoder.count ≤ items.length) :
    Item.decodeLeadingFields decoder (.list (items ++ extra)) =
      Item.decodeLeadingFields decoder (.list items) := by
  -- The items after the fields only pass through, and the value ignores them.
  rw [Item.decodeLeadingFields_list, Item.decodeLeadingFields_list,
    FieldsDecoder.decodeLeadingItems_append decoder _ extra h]
  cases decoder.decodeLeadingItems (.wrongFieldCount decoder.count) items <;> rfl

end Decode

end EthLib.Serialization.Rlp
