module

public import EthLib.Serialization.Ssz.Typed.Class

/-!
# Typed SSZ values: compatible unions

A compatible union is a Lean type whose value holds one of several options, each an SSZ type.

Each option stands under a selector of its own, and the selector says which option a value holds.

The rules are stated in EthLib's own terms, one step per comment.

Source: [EIP-8016][eip8016].

[eip8016]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8016.md#compatibleunionselector-type
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The option that a value of a compatible union holds: its position, and its untyped value. -/
structure UnionChoice where
  /-- The position of the option among the options, from `0` in declaration order. -/
  position : Nat
  /-- The untyped value of the option. -/
  value : Value

/-- The options of a compatible union, as a sum of SSZ types nested to the right. -/
class SszOptions (β : Type) where
  -- The options, in declaration order, form a sum such as `α ⊕ (β ⊕ γ)`.
  --
  -- A sum in last place is read as further options.
  --
  -- The sum gives the option types and values, and the union type converts to and from it.
  /-- The option types, in order. -/
  descs : List Desc
  /-- The option that a value holds. -/
  toChoice : β → UnionChoice
  /-- The position of the option that a value holds is one of the options. -/
  toChoice_lt : ∀ b, (toChoice b).position < descs.length
  /-- The option at a position that an untyped value stands for, or why it stands for none. -/
  ofChoice : (position : Nat) → (value : Value) → Except Err β

open SszType

/-- The last option of a compatible union. -/
instance (priority := low) {α : Type} [SszType α] : SszOptions α where
  descs := [desc α]
  toChoice a := { position := 0, value := toValue a }
  toChoice_lt _ := Nat.zero_lt_one
  ofChoice
    | 0, value => ofValue value
    -- A position past the options pairs with no option, as a list of options too short.
    | _, _ => .error .badDeclaration

/-- One option of a compatible union, in front of the options that follow it. -/
instance {α β : Type} [SszType α] [SszOptions β] : SszOptions (α ⊕ β) where
  descs := desc α :: SszOptions.descs β
  toChoice
    | .inl a => { position := 0, value := toValue a }
    -- The options of the rest come one position later.
    | .inr b =>
      let choice := SszOptions.toChoice b
      { choice with position := choice.position + 1 }
  toChoice_lt
    | .inl _ => Nat.succ_pos _
    | .inr b => Nat.succ_lt_succ (SszOptions.toChoice_lt b)
  ofChoice
    | 0, value => Sum.inl <$> ofValue value
    | position + 1, value => Sum.inr <$> SszOptions.ofChoice position value

/-- The compatible union with the given selectors, over a type and the sum of its options. -/
@[instance_reducible]
def SszType.compatibleUnion {σ β : Type} [SszOptions β] (selectors : List Nat)
    (paired : selectors.length = (SszOptions.descs β).length) (options : σ → β)
    (build : β → σ) : SszType σ where
  -- EIP-8016: CompatibleUnion({selector: type, ...}), one type option under each selector.
  --
  -- The selectors pair with the options in order, one selector for each option.
  --
  -- The declaration is legal only as the untyped one is, which the proofs of the instance assume.
  --
  -- The two conversions must undo each other, which the proofs of the instance assume too.
  desc := .compatibleUnion selectors (SszOptions.descs β)
  toValue s :=
    -- The value of the option held, under the selector at the position of that option.
    let choice := SszOptions.toChoice (options s)
    .union (selectors[choice.position]'(paired ▸ SszOptions.toChoice_lt _)) choice.value
  ofValue
    | .union selector value =>
      -- EIP-8016: a selector that names no option is refused.
      --
      -- A named option reads the value at the position of its selector.
      match selectors.idxOf? selector with
      | some position => build <$> SszOptions.ofChoice position value
      | none => .error (.unknownSelector selector)
    | _ => .error .typeMismatch

end EthLib.Serialization.Ssz
