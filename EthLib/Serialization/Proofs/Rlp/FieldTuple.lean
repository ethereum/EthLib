module

public import EthLib.Serialization.Rlp.FieldTuple
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the codec of a tuple of fields

A tuple of fields of lawful codecs reads back from its items, and its items are those it reads.

So the codec of a structure that its tuple determines is lawful, in both directions.
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

open EthLib.Base

/-- A tuple of fields that reads back from its items, and whose items are those it reads. -/
class LawfulFieldTuple (α : Type) [FieldTuple α] : Prop where
  /-- The fields take as many items as their count. -/
  length_toItems (x : α) : (FieldTuple.toItems x).length = FieldTuple.itemCount α
  /-- Reading the items of the fields gives the fields, and leaves the items after them. -/
  read_toItems (index : Nat) (x : α) (rest : List Item) :
    FieldTuple.read index (FieldTuple.toItems x ++ rest) = .ok (x, rest)
  /-- Items that the fields read are the items of those fields, then the items left. -/
  toItems_of_read {index : Nat} {items rest : List Item} {x : α} :
    FieldTuple.read index items = .ok (x, rest) → items = FieldTuple.toItems x ++ rest

namespace LawfulFieldTuple

/-- A value of a lawful codec is a lawful field. -/
instance (priority := low) ofCodec {α : Type} [Codec α] [LawfulCodec α] :
    LawfulFieldTuple α where
  length_toItems _ := rfl
  read_toItems index x rest := by
    simp [FieldTuple.read, FieldTuple.toItems, Item.field_toItem, bind, Except.bind, pure,
      Except.pure]
  toItems_of_read {index items rest x} h := by
    match items, h with
    | item :: tail, h =>
      -- The first item holds the field, and the items after it are left.
      obtain ⟨y, hy, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [FieldTuple.toItems, LawfulCodec.toItem_of_ofItem (Item.field_eq_ok.mp hy)]

/-- A field of a lawful codec that appears at a fork is a lawful field. -/
instance since {f fork : Fork} {α : Type} [Codec α] [LawfulCodec α] :
    LawfulFieldTuple (Since f fork α) where
  length_toItems x := Item.length_ofSince x
  read_toItems index x rest := by
    simp only [FieldTuple.read, FieldTuple.toItems, Item.ofSince]
    split
    -- From its fork on, the field reads back from its one item.
    · simp [Item.field_toItem, bind, Except.bind, pure, Except.pure]
    -- Before its fork, the field has only one value, and it reads no item.
    · simp only [List.nil_append, Except.ok.injEq]
      exact Prod.ext (Since.eq_of_not_le ‹_› _ _) rfl
  toItems_of_read {index items rest x} h := by
    simp only [FieldTuple.read, FieldTuple.toItems, Item.ofSince] at h ⊢
    split at h
    -- From its fork on, the field took the first item.
    · obtain ⟨⟨y, tail⟩, hy, h⟩ := bind_ok_iff.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [*, toItems_of_read (α := α) hy]
      rfl
    -- Before its fork, the field took no item.
    · simp only [Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [*]

/-- Two lawful runs of fields, one after the other, are a lawful run. -/
instance prod {α β : Type} [FieldTuple α] [FieldTuple β] [LawfulFieldTuple α]
    [LawfulFieldTuple β] : LawfulFieldTuple (α × β) where
  length_toItems p := by
    simp [FieldTuple.toItems, FieldTuple.itemCount, length_toItems]
  read_toItems index p rest := by
    simp [FieldTuple.read, FieldTuple.toItems, read_toItems, bind, Except.bind, pure, Except.pure]
  toItems_of_read {index items rest x} h := by
    -- The first run took the front of the items, and the second run the front of what was left.
    obtain ⟨⟨a, middle⟩, ha, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨b, tail⟩, hb, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [FieldTuple.toItems, toItems_of_read ha, toItems_of_read hb]

end LawfulFieldTuple

/-- A structure and its tuple of lawful fields, each rebuilt from the other, give a lawful codec. -/
theorem LawfulCodec.ofFieldTuple {σ α : Type} [FieldTuple α] [LawfulFieldTuple α]
    -- The tuple of the fields of a structure, and the structure that a tuple rebuilds.
    (toTuple : σ → α) (ofTuple : α → σ)
    -- Each one undoes the other.
    (ofTuple_toTuple : ∀ s, ofTuple (toTuple s) = s)
    (toTuple_ofTuple : ∀ tuple, toTuple (ofTuple tuple) = tuple) :
    @LawfulCodec σ (Codec.ofFieldTuple toTuple ofTuple) := by
  letI := Codec.ofFieldTuple toTuple ofTuple
  refine ⟨fun s => ?_, fun {item s} h => ?_⟩
  -- The list has the count of the fields, and the fields read back from it with nothing left.
  · have hRead := LawfulFieldTuple.read_toItems 0 (toTuple s) []
    rw [List.append_nil] at hRead
    simp [Codec.ofItem, Codec.toItem,
      Item.fields_list (LawfulFieldTuple.length_toItems _), hRead, ofTuple_toTuple, bind,
      Except.bind, pure, Except.pure]
  -- A list of the count of the fields that they read is their items, with nothing after them.
  · obtain ⟨items, rfl, hLength, h⟩ := Item.fields_bind_eq_ok.mp h
    obtain ⟨⟨tuple, rest⟩, hRead, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hItems := LawfulFieldTuple.toItems_of_read hRead
    obtain rfl : rest = [] := by
      have := congrArg List.length hItems
      rw [List.length_append, LawfulFieldTuple.length_toItems, hLength] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp [Codec.toItem, toTuple_ofTuple, hItems]

/-- The codec of a tuple of fields rejects a list of another count, with both counts. -/
theorem Codec.ofFieldTuple_wrongFieldCount {σ α : Type} [FieldTuple α] {toTuple : σ → α}
    {ofTuple : α → σ} {count : Nat} {items : List Item}
    (hCount : FieldTuple.itemCount α = count) (hLength : items.length ≠ count) :
    (Codec.ofFieldTuple toTuple ofTuple).ofItem (.list items) =
      .error (.wrongFieldCount count items.length) := by
  subst hCount
  unfold Codec.ofFieldTuple
  simp [Item.fields, Item.toItems, hLength, bind, Except.bind]

end EthLib.Serialization.Rlp
