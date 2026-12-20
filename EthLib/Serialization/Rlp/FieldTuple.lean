module

public import EthLib.Serialization.Rlp.Codec

/-!
# `Serialization.Rlp.FieldTuple`

The codec of a structure that RLP writes as the list of its fields, in order.

The Yellow Paper, Shanghai version, gives these lists in §4.1, §4.4.1 and §4.4.3.

Source: [`Paper.tex` at `efc5f9a`][paper].

[paper]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Serialization.Rlp

open EthLib.Base

/-- A tuple of fields that a structure writes as consecutive items of its list. -/
class FieldTuple (α : Type) where
  /-- The count of items of the fields. -/
  itemCount : Nat
  /-- The items of the fields, in order. -/
  toItems : α → List Item
  /-- The fields at the front of a list of items, the first at position `index`, and the rest. -/
  read (index : Nat) (items : List Item) : Except RlpError (α × List Item)

namespace FieldTuple

/-- A value of a type with a codec is one field: one item. -/
instance (priority := low) ofCodec {α : Type} [Codec α] : FieldTuple α where
  itemCount := 1
  toItems x := [Codec.toItem x]
  read index
    -- The list ends before this field, which the check of the count excludes.
    | [] => .error (.wrongFieldCount (index + 1) index)
    -- The first item, whose error names its position.
    | item :: rest => return (← Item.field index item, rest)

/-- A field that appears at fork `f`: one item from `f` on, and none before. -/
instance since {f fork : Fork} {α : Type} [Codec α] : FieldTuple (Since f fork α) where
  itemCount := Item.sinceCount f fork
  toItems := Item.ofSince
  read index items :=
    if h : f ≤ fork then do
      let (x, rest) ← (read index items : Except RlpError (α × List Item))
      return (fun _ => x, rest)
    else .ok (fun h' => absurd h' h, items)

/-- Two runs of fields: the items of the second follow those of the first, in the same list. -/
instance prod {α β : Type} [FieldTuple α] [FieldTuple β] : FieldTuple (α × β) where
  itemCount := itemCount α + itemCount β
  toItems p := toItems p.1 ++ toItems p.2
  read index items := do
    let (a, rest) ← read index items
    -- The second run starts where the first ends.
    let (b, rest) ← read (index + itemCount α) rest
    return ((a, b), rest)

end FieldTuple

/-- The codec of a structure whose item is the list of the fields of its tuple. -/
@[instance_reducible]
def Codec.ofFieldTuple {σ α : Type} [FieldTuple α] (toTuple : σ → α) (ofTuple : α → σ) :
    Codec σ where
  toItem s := .list (FieldTuple.toItems (toTuple s))
  ofItem item := do
    -- A list of exactly the count of the fields, else the expected and the actual count.
    let items ← item.fields (FieldTuple.itemCount α)
    -- The fields in order, each failure with the position of its field.
    let (tuple, _) ← FieldTuple.read 0 items
    return ofTuple tuple

end EthLib.Serialization.Rlp
