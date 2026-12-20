module

public import EthLib.Serialization.Rlp.Codec

/-!
# `Serialization.Rlp.Fields`

The fields of a structure as the list of their items: a decoder, and a codec that writes them too.

Source: Appendix B of the Yellow Paper, Shanghai version, in [`Paper.tex` at `efc5f9a`][paper].

The decoder fixes its number of items before it reads one, so no value read can change it.

The codec names, for each field, the projection of the structure that it writes and reads.

[paper]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

open EthLib.Base

/-- A read of fields that fails with an error of `ε`.

It is given the error for a missing item, and reads the remaining items, each with its position.
-/
abbrev FieldsRead (ε α : Type) : Type := ReaderT ε (StateT (List (Item × Nat)) (Except ε)) α

/-- The decoder of the fields of a structure: how many items it takes, and how it reads them. -/
@[ext] structure FieldsDecoder (ε α : Type) where
  /-- The number of items that the fields take. -/
  count : Nat
  /-- The read of the fields from the front of the remaining items. -/
  read : FieldsRead ε α
  /-- A read that succeeds had at least the count of items, and leaves those after them. -/
  count_le_and_rest_eq_drop : ∀ {missing items value rest},
    (read.run missing).run items = .ok (value, rest) →
      count ≤ items.length ∧ rest = items.drop count
  /-- A read of at least the count of items sees only the first that many.

  So neither the items after them nor the error for a missing item changes it. -/
  read_append_of_count_le : ∀ {items} (missing other : ε) (extra : List (Item × Nat)),
    count ≤ items.length →
      (read.run missing).run (items ++ extra) =
        (fun p => (p.1, p.2 ++ extra)) <$> (read.run other).run items

namespace FieldsDecoder

variable {ε α β : Type}

/-- The read of the fields on items with their positions, with the error for a missing item. -/
def run (decoder : FieldsDecoder ε α) (missing : ε) (items : List (Item × Nat)) :
    Except ε (α × List (Item × Nat)) :=
  (decoder.read.run missing).run items

/-! ## The applicative

Each combinator comes with proofs that its read takes its count of items and sees no others. -/

/-- A function of a value read takes the items of that read. -/
theorem map_count_le_and_rest_eq_drop (f : α → β) (decoder : FieldsDecoder ε α)
    {missing items value rest}
    (h : ((f <$> decoder.read).run missing).run items = .ok (value, rest)) :
    decoder.count ≤ items.length ∧ rest = items.drop decoder.count := by
  -- The map keeps the items that the read leaves.
  simp only [ReaderT.run_map, StateT.run_map] at h
  cases hRead : (decoder.read.run missing).run items with
  -- A failed read has no rest.
  | error e => simp [hRead, Functor.map, Except.map] at h
  | ok p =>
    -- The rest is the rest of the read.
    simp only [hRead, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ decoder.count_le_and_rest_eq_drop hRead

/-- A function of a value read sees only the items of that read. -/
theorem map_read_append_of_count_le (f : α → β) (decoder : FieldsDecoder ε α) {items}
    (missing other : ε) (extra : List (Item × Nat)) (h : decoder.count ≤ items.length) :
    ((f <$> decoder.read).run missing).run (items ++ extra) =
      (fun p => (p.1, p.2 ++ extra)) <$> ((f <$> decoder.read).run other).run items := by
  -- The read under the map sees only its own items.
  simp only [ReaderT.run_map, StateT.run_map,
    decoder.read_append_of_count_le missing other extra h]
  -- The map and the appended items then commute, whether the read fails or not.
  cases (decoder.read.run other).run items <;> rfl

/-- A constant takes no item. -/
theorem pure_count_le_and_rest_eq_drop (a : α) {missing items value rest}
    (h : (((pure a : FieldsRead ε α).run missing).run items = .ok (value, rest))) :
    0 ≤ items.length ∧ rest = items.drop 0 := by
  -- A constant leaves every item.
  simp only [ReaderT.run, StateT.run, pure, ReaderT.pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  simp [h.2]

/-- A constant sees no item. -/
theorem pure_read_append_of_count_le (a : α) {items} (missing other : ε)
    (extra : List (Item × Nat)) :
    (((pure a : FieldsRead ε α).run missing).run (items ++ extra)) =
      (fun p => (p.1, p.2 ++ extra)) <$> ((pure a : FieldsRead ε α).run other).run items :=
  -- A constant returns its items as they are.
  rfl

/-- Two reads, one after the other, take the items of the first, then those of the second. -/
theorem seq_count_le_and_rest_eq_drop (first : FieldsDecoder ε (α → β))
    (second : FieldsDecoder ε α) {missing items value rest}
    (h : ((first.read <*> second.read).run missing).run items = .ok (value, rest)) :
    first.count + second.count ≤ items.length ∧
      rest = items.drop (first.count + second.count) := by
  -- The second read runs on the items that the first leaves.
  simp only [ReaderT.run_seq, StateT.run_seq] at h
  cases hFirst : (first.read.run missing).run items with
  -- A failed first read has no rest.
  | error e => simp [hFirst, bind, Except.bind] at h
  | ok p =>
    -- The first read succeeded, so the second runs on its rest.
    simp only [hFirst, bind, Except.bind] at h
    cases hSecond : (second.read.run missing).run p.2 with
    -- A failed second read has no rest.
    | error e => simp [hSecond, Functor.map, Except.map] at h
    | ok q =>
      simp only [hSecond, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      -- Each read had its count of items, one after the other.
      obtain ⟨hFirstCount, hFirstRest⟩ := first.count_le_and_rest_eq_drop hFirst
      obtain ⟨hSecondCount, hSecondRest⟩ := second.count_le_and_rest_eq_drop hSecond
      rw [hFirstRest, List.length_drop] at hSecondCount
      -- So their counts add up, and the second read stops where the rest starts.
      refine ⟨by omega, ?_⟩
      rw [← h.2, hSecondRest, hFirstRest, List.drop_drop]

/-- Two reads, one after the other, see only the items of the first, then of the second. -/
theorem seq_read_append_of_count_le (first : FieldsDecoder ε (α → β))
    (second : FieldsDecoder ε α) {items} (missing other : ε) (extra : List (Item × Nat))
    (h : first.count + second.count ≤ items.length) :
    ((first.read <*> second.read).run missing).run (items ++ extra) =
      (fun p => (p.1, p.2 ++ extra)) <$> ((first.read <*> second.read).run other).run items := by
  -- The sequence of the reads, in the reader and then in the state.
  simp only [ReaderT.run_seq, StateT.run_seq]
  -- The first read sees only its own items.
  rw [first.read_append_of_count_le (items := items) missing other extra (by omega)]
  cases hFirst : (first.read.run other).run items with
  -- A failed first read fails alike on both sides.
  | error e => rfl
  | ok p =>
    -- The second read starts on the items that the first leaves, which are enough for it.
    have hRest : second.count ≤ p.2.length := by
      rw [(first.count_le_and_rest_eq_drop hFirst).2, List.length_drop]
      omega
    -- So the second read sees only its own items too.
    simp only [Functor.map, Except.map, bind, Except.bind]
    rw [second.read_append_of_count_le missing other extra hRest]
    cases (second.read.run other).run p.2 <;> rfl

/-- Decoders of fields form an applicative: the counts add up, and the reads run left to right. -/
instance : Applicative (FieldsDecoder ε) where
  -- A function of the value of fields takes their items.
  map f decoder := { count := decoder.count, read := f <$> decoder.read,
                     count_le_and_rest_eq_drop := map_count_le_and_rest_eq_drop f decoder,
                     read_append_of_count_le := map_read_append_of_count_le f decoder }
  -- A constant takes no item.
  pure a := { count := 0, read := pure a,
              count_le_and_rest_eq_drop := pure_count_le_and_rest_eq_drop a,
              read_append_of_count_le := fun missing other extra _ =>
                pure_read_append_of_count_le a missing other extra }
  -- Two decoders, one after the other, take the items of the first, then those of the second.
  seq first second := { count := first.count + (second ()).count,
                        read := first.read <*> (second ()).read,
                        count_le_and_rest_eq_drop :=
                          seq_count_le_and_rest_eq_drop first (second ()),
                        read_append_of_count_le :=
                          seq_read_append_of_count_le first (second ()) }

/-! ## One field -/

/-- The read of one item, decoded from its position and the item. -/
def readFieldAt (decode : Nat → Item → Except ε α) : FieldsRead ε α :=
  fun missing items => match items with
    -- No item is left, which cannot happen after a check of the count.
    | [] => .error missing
    -- The first remaining item, decoded with its position in the list.
    | (item, position) :: rest => do return (← decode position item, rest)

/-- The read of one item takes that item. -/
theorem readFieldAt_count_le_and_rest_eq_drop (decode : Nat → Item → Except ε α)
    {missing items value rest}
    (h : ((readFieldAt decode).run missing).run items = .ok (value, rest)) :
    1 ≤ items.length ∧ rest = items.drop 1 := by
  -- Whether any item is left.
  cases items with
  -- No item is left, so the read fails.
  | nil => cases h
  | cons p tail =>
    -- The first item and its position.
    obtain ⟨item, position⟩ := p
    -- The read decodes the first item.
    simp only [readFieldAt, ReaderT.run, StateT.run] at h
    -- A failed decode has no rest.
    cases hDecode : decode position item <;>
      simp [hDecode, bind, Except.bind, pure, Except.pure] at h
    -- The rest is the items after the first.
    simp [h.2]

/-- The read of one item sees only that item. -/
theorem readFieldAt_append_of_count_le (decode : Nat → Item → Except ε α) {items}
    (missing other : ε) (extra : List (Item × Nat)) (h : 1 ≤ items.length) :
    ((readFieldAt decode).run missing).run (items ++ extra) =
      (fun p => (p.1, p.2 ++ extra)) <$> ((readFieldAt decode).run other).run items := by
  -- At least one item is left, so the error for a missing item is never used.
  match items, h with
  | (item, position) :: tail, _ =>
    simp only [readFieldAt, ReaderT.run, StateT.run, List.cons_append]
    -- The decode sees the first item only, whether it fails or not.
    cases decode position item <;> rfl

/-- One field, decoded from its position in the list and its item. -/
def fieldAt (decode : Nat → Item → Except ε α) : FieldsDecoder ε α :=
  -- One item, read by the decode.
  { count := 1, read := readFieldAt decode,
    count_le_and_rest_eq_drop := readFieldAt_count_le_and_rest_eq_drop decode,
    read_append_of_count_le := readFieldAt_append_of_count_le decode }

/-- One field of a type with a codec, whose error names the position of the field. -/
def field [Codec α] : FieldsDecoder RlpError α :=
  -- The codec of the type decodes the item, and its error is wrapped with the position.
  fieldAt Item.field

/-- One field, decoded from its item, whose error is the error of the decoder as it is. -/
def fieldWith (decode : Item → Except ε α) : FieldsDecoder ε α :=
  -- The decoder does not see the position.
  fieldAt fun _ => decode

/-- One field that holds its item as it is, so it fails only when no item is left. -/
def rawItem : FieldsDecoder ε Item :=
  -- The item is the value, so its decode always succeeds.
  fieldWith .ok

/-! ## Fields under a condition -/

/-- Fields present only under a condition `p`, such as a fork or a protocol version.

Under `p` they take their items, and otherwise they take none and hold nothing. -/
def presentIf (p : Prop) [Decidable p] (decoder : FieldsDecoder ε α) :
    FieldsDecoder ε (p → α) :=
  -- Under the condition, the fields hold the value they read.
  if present : p then (fun value _ => value) <$> decoder
  -- Without it, they hold nothing, and nothing is read.
  else pure fun holds => absurd holds present

/-- A field that appears at fork `f`, in a structure at fork `fork`: one item from `f` on. -/
def since (f fork : Fork) [Codec α] : FieldsDecoder RlpError (Since f fork α) :=
  -- The field is present exactly from `f` on.
  presentIf (f ≤ fork) field

/-! ## A step after the fields -/

/-- A read followed by a step that can fail takes the items of the read. -/
theorem bindExcept_count_le_and_rest_eq_drop (decoder : FieldsDecoder ε α)
    (step : α → Except ε β) {missing items value rest}
    (h : ((decoder.read >>= fun a => (monadLift (step a) : FieldsRead ε β)).run missing).run
      items = .ok (value, rest)) :
    decoder.count ≤ items.length ∧ rest = items.drop decoder.count := by
  -- The read of the fields, then the step.
  simp only [ReaderT.run_bind, StateT.run_bind] at h
  cases hRead : (decoder.read.run missing).run items with
  -- A failed read has no rest.
  | error e => simp [hRead, bind, Except.bind] at h
  | ok p =>
    -- The read succeeded, so the step runs on its value.
    simp only [hRead, bind, Except.bind] at h
    -- A failed step has no rest.
    cases hStep : step p.1 <;>
      simp [hStep, monadLift, MonadLift.monadLift, ReaderT.run, StateT.run, StateT.lift,
        bind, Except.bind, pure, Except.pure] at h
    -- The step reads no item, so the rest is the rest of the read.
    exact h.2 ▸ decoder.count_le_and_rest_eq_drop hRead

/-- A read followed by a step that can fail sees only the items of the read. -/
theorem bindExcept_read_append_of_count_le (decoder : FieldsDecoder ε α)
    -- The step after the read, the items, two errors for a missing item, and the items after.
    (step : α → Except ε β) {items} (missing other : ε) (extra : List (Item × Nat))
    -- The read has at least its count of items.
    (h : decoder.count ≤ items.length) :
    -- The read of the items with others appended, under one error for a missing item,
    ((decoder.read >>= fun a => (monadLift (step a) : FieldsRead ε β)).run missing).run
        (items ++ extra) =
      -- equals the read of the items alone under the other, with the others appended to its rest.
      (fun p => (p.1, p.2 ++ extra)) <$>
        ((decoder.read >>= fun a => (monadLift (step a) : FieldsRead ε β)).run other).run
          items := by
  -- The read sees only its own items.
  simp only [ReaderT.run_bind, StateT.run_bind,
    decoder.read_append_of_count_le missing other extra h]
  cases (decoder.read.run other).run items with
  -- A failed read fails alike on both sides.
  | error e => rfl
  | ok p =>
    -- The step reads no item, whether it fails or not.
    simp only [Functor.map, Except.map, bind, Except.bind]
    cases step p.1 <;> rfl

/-- The fields, then a step on their value that can fail, which takes no further item.

The step can decode a field that was read as its item, so fields can decode out of list order. -/
def bindExcept (decoder : FieldsDecoder ε α) (step : α → Except ε β) : FieldsDecoder ε β :=
  -- The step reads no item, so the count is that of the fields.
  { count := decoder.count,
    -- The fields first, then the step on their value.
    read := decoder.read >>= fun a => monadLift (step a),
    count_le_and_rest_eq_drop := bindExcept_count_le_and_rest_eq_drop decoder step,
    read_append_of_count_le := bindExcept_read_append_of_count_le decoder step }

/-! ## Decoding a list of items -/

/-- The value that a list of exactly the count of items holds.

A list of another length fails first, with the error for its length. -/
def decodeItems (decoder : FieldsDecoder ε α) (wrongCount : Nat → ε) (items : List Item) :
    Except ε α := do
  -- A list of exactly as many items as the fields take.
  if items.length ≠ decoder.count then throw (wrongCount items.length)
  -- The fields read the items in list order, numbered from 0; after the check none is missing.
  let (value, _) ← decoder.run (wrongCount items.length) items.zipIdx
  return value

/-- The value that the front of a list of at least the count of items holds, and the items after.

A shorter list fails first, with the error for its length. -/
def decodeLeadingItems (decoder : FieldsDecoder ε α) (tooFew : Nat → ε) (items : List Item) :
    Except ε (α × List Item) := do
  -- Only a list with fewer items than the fields take fails on its count.
  if items.length < decoder.count then throw (tooFew items.length)
  -- The fields read the front of the list, numbered from 0; after the check none is missing.
  let (value, rest) ← decoder.run (tooFew items.length) items.zipIdx
  -- The items after the fields, without their positions.
  return (value, rest.map Prod.fst)

end FieldsDecoder

/-- The value of a structure whose item is a list of exactly as many items as its fields take.

A byte string fails. A list of another length fails with the expected and the actual count. -/
def Item.decodeFields {α : Type} (decoder : FieldsDecoder RlpError α) (item : Item) :
    Except RlpError α := do
  -- Yellow Paper, Appendix B: a sequence of fields is a list item, so a byte string fails here.
  let items ← item.toItems
  -- Exactly as many items as the fields take, read in the order of the list.
  decoder.decodeItems (.wrongFieldCount decoder.count) items

/-- The value of a structure whose item is a list of at least as many items as its fields take.

A byte string fails. A list of fewer items fails with the expected and the actual count.

The items after the fields are ignored, as [EIP-8][eip8] asks of messages that may gain fields.

[eip8]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8.md
-/
def Item.decodeLeadingFields {α : Type} (decoder : FieldsDecoder RlpError α) (item : Item) :
    Except RlpError α := do
  -- Yellow Paper, Appendix B: a sequence of fields is a list item, so a byte string fails here.
  let items ← item.toItems
  -- EIP-8: implementations should ignore any additional list elements.
  let (value, _) ← decoder.decodeLeadingItems (.wrongFieldCount decoder.count) items
  return value

/-! ## Fields that write and read

A codec of fields writes the items of a structure and reads them back, from one declaration.

Each field names the projection of the structure that it writes, and decodes one item for it.
-/

/-- The codec of the fields of a structure `σ`, whose decoder reads a value of `α`.

The decoder reads the items.

Each structure has the items that the fields write, and the value that they stand for. -/
@[ext] structure Fields (ε σ α : Type) where
  /-- The decoder of the items of the fields. -/
  decoder : FieldsDecoder ε α
  /-- The items that the fields write for a structure, in list order. -/
  itemsOf : σ → List Item
  /-- The value that the fields stand for in a structure; a lawful codec reads it back. -/
  valueOf : σ → α
  /-- The fields write as many items as the decoder takes. -/
  length_itemsOf : ∀ s, (itemsOf s).length = decoder.count

namespace Fields

variable {ε σ τ α β : Type}

/-- The number of items that the fields write and read. -/
def count (fields : Fields ε σ α) : Nat := fields.decoder.count

/-- Codecs of fields form an applicative: the items add up in order, and so do the values. -/
instance : Applicative (Fields ε σ) where
  -- A function of the value read: the same items.
  map f fields := { decoder := f <$> fields.decoder, itemsOf := fields.itemsOf,
                    valueOf := fun s => f (fields.valueOf s),
                    length_itemsOf := fields.length_itemsOf }
  -- A constant: no item.
  pure a := { decoder := pure a, itemsOf := fun _ => [], valueOf := fun _ => a,
              length_itemsOf := fun _ => rfl }
  -- Two codecs, one after the other: the items of the first, then those of the second.
  seq first second := { decoder := first.decoder <*> (second ()).decoder,
                        itemsOf := fun s => first.itemsOf s ++ (second ()).itemsOf s,
                        valueOf := fun s => first.valueOf s ((second ()).valueOf s),
                        length_itemsOf := fun s => by
                          -- The lengths add up, as the counts do.
                          rw [List.length_append, first.length_itemsOf,
                            (second ()).length_itemsOf]
                          rfl }

/-! ### One field -/

/-- One field at the projection `proj`, written by the given encoder and decoded with its position.
-/
def fieldAt (toItem : β → Item) (decode : Nat → Item → Except ε β) (proj : σ → β) :
    Fields ε σ β :=
  -- One item, the item of the projection.
  { decoder := .fieldAt decode, itemsOf := fun s => [toItem (proj s)], valueOf := proj,
    length_itemsOf := fun _ => rfl }

/-- One field at the projection `proj`, of a type with a codec.

An error of its codec names the position of the field. -/
def field [Codec β] (proj : σ → β) : Fields RlpError σ β :=
  fieldAt Codec.toItem Item.field proj

/-- One field at the projection `proj`, written and decoded by the given encoder and decoder.

An error of the decoder is returned as it is, without the position of the field. -/
def fieldWith (toItem : β → Item) (ofItem : Item → Except ε β) (proj : σ → β) : Fields ε σ β :=
  fieldAt toItem (fun _ => ofItem) proj

/-- One field at the projection `proj`, of a type with a codec, whose error has no position. -/
def fieldWithoutPosition [Codec β] (proj : σ → β) : Fields RlpError σ β :=
  fieldWith Codec.toItem Codec.ofItem proj

/-- One field that holds the item at the projection `proj` as it is. -/
def rawItem (proj : σ → Item) : Fields ε σ Item :=
  fieldWith id .ok proj

/-- One field that always writes the item `expected`, such as a version, and that `read` checks.
-/
def constant (expected : Item) (read : Item → Except ε Unit) : Fields ε σ Unit :=
  fieldWith (fun _ => expected) read fun _ => ()

/-! ### Fields under a condition, and fields of a part -/

/-- The fields `fields` under a condition `p`, such as a fork or a protocol version.

The projection `proj` holds their structure only under `p`.

Under `p` they write and read their items, and otherwise none. -/
def presentIf (p : Prop) [Decidable p] (fields : Fields ε τ α) (proj : σ → p → τ) :
    Fields ε σ (p → α) :=
  { decoder := .presentIf p fields.decoder,
    -- Under `p`, the items of the structure that the projection holds; otherwise none.
    itemsOf := fun s => if present : p then fields.itemsOf (proj s present) else [],
    valueOf := fun s present => fields.valueOf (proj s present),
    length_itemsOf := fun s => by
      -- Whether the condition holds.
      by_cases present : p
      · simp only [present, ↓reduceDIte, FieldsDecoder.presentIf]
        exact fields.length_itemsOf _
      · simp only [present, ↓reduceDIte, FieldsDecoder.presentIf]
        rfl }

/-- A field that appears at fork `f`, at the projection `proj`, in a structure at fork `fork`.

From `f` on it is one field of a type with a codec, and before `f` it has no item. -/
def since (f fork : Fork) [Codec β] (proj : σ → Since f fork β) :
    Fields RlpError σ (Since f fork β) :=
  presentIf (f ≤ fork) (field id) proj

/-- The fields `fields` of the part of the structure at the projection `proj`, in line.

Their items take their place in the list of the structure, with no list of their own.

A part that is a list of its own is one field of its codec instead. -/
def inline (fields : Fields ε τ α) (proj : σ → τ) : Fields ε σ α :=
  { decoder := fields.decoder, itemsOf := fun s => fields.itemsOf (proj s),
    valueOf := fun s => fields.valueOf (proj s),
    length_itemsOf := fun s => fields.length_itemsOf (proj s) }

/-! ### A step after the fields -/

/-- The fields, then a step that can fail on the value they read, with `valueOf` as its value.

The step takes no item, so it can decode a field kept as its item after the others. -/
def bindExcept (fields : Fields ε σ α) (step : α → Except ε β) (valueOf : σ → β) :
    Fields ε σ β :=
  { decoder := fields.decoder.bindExcept step, itemsOf := fields.itemsOf, valueOf,
    length_itemsOf := fields.length_itemsOf }

/-! ### The item of a structure -/

/-- The item of a structure: the list of the items of its fields. -/
def toItem (fields : Fields ε σ α) (s : σ) : Item :=
  -- Yellow Paper, Appendix B: a sequence of fields is a list item.
  .list (fields.itemsOf s)

/-- The value of a structure whose item is a list of exactly as many items as its fields take.

A byte string, a list of another length or a field that its decoder rejects fails. -/
def ofItemWith (lift : RlpError → ε) (fields : Fields ε σ α) (item : Item) : Except ε α := do
  -- Yellow Paper, Appendix B: a sequence of fields is a list item, so a byte string fails here.
  --
  -- The errors of the item itself are lifted to the errors of the fields.
  let items ← item.toItems.mapError lift
  -- A list of another length fails first, with the expected and the actual count.
  --
  -- Then the fields read the items in list order, and a field fails with its decoder's error.
  fields.decoder.decodeItems (lift ∘ .wrongFieldCount fields.count) items

/-- The value that the front of `items` holds, and the items after the fields.

A list of fewer items than the fields take fails first, with `tooFew` of its length. -/
def ofLeadingItems (fields : Fields ε σ α) (tooFew : Nat → ε) (items : List Item) :
    Except ε (α × List Item) :=
  fields.decoder.decodeLeadingItems tooFew items

/-- The value of a structure whose item is a list of at least as many items as its fields take.

The items after the fields are ignored, as [EIP-8][eip8] asks of messages that may gain fields.

[eip8]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8.md
-/
def ofItemAtLeastWith (lift : RlpError → ε) (fields : Fields ε σ α) (item : Item) :
    Except ε α := do
  -- Yellow Paper, Appendix B: a sequence of fields is a list item, so a byte string fails here.
  --
  -- The errors of the item itself are lifted to the errors of the fields.
  let items ← item.toItems.mapError lift
  -- A list of fewer items fails first, with the expected and the actual count.
  --
  -- Then the fields read the front of the list, and a field fails with its decoder's error.
  --
  -- EIP-8: implementations should ignore any additional list elements.
  let (value, _) ← fields.ofLeadingItems (lift ∘ .wrongFieldCount fields.count) items
  return value

/-- The exact decoder of a structure, with the errors of RLP as they are. -/
def ofItem (fields : Fields RlpError σ α) : Item → Except RlpError α :=
  fields.ofItemWith id

/-- The at-least decoder of a structure, with the errors of RLP as they are.

It ignores the items after the fields, as [EIP-8][eip8] asks.

[eip8]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8.md
-/
def ofItemAtLeast (fields : Fields RlpError σ α) : Item → Except RlpError α :=
  fields.ofItemAtLeastWith id

/-- The codec of a type whose values are structures with these fields. -/
@[instance_reducible] def toCodec (fields : Fields RlpError σ σ) : Codec σ :=
  { toItem := fields.toItem, ofItem := fields.ofItem }

end Fields

end EthLib.Serialization.Rlp
