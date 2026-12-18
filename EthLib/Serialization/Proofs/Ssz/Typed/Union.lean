module

public import EthLib.Serialization.Ssz.Typed.Union
public import EthLib.Serialization.Proofs.Ssz.Typed.Class
public import EthLib.Serialization.Proofs.Ssz.Type.Legality
public import EthLib.Serialization.Proofs.Ssz.Codec.Admits

/-!
# Proofs: typed SSZ compatible unions are lawful

The options of a union convert one by one, so their laws follow from those of each option.

A union is then lawful when its declaration is legal and it converts to and from its options.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType SszOptions

/-- The laws of the options of a compatible union, as those of a typed value hold for one. -/
class LawfulSszOptions (β : Type) [SszOptions β] : Prop where
  /-- Every option type is well formed. -/
  allWellFormed : Desc.allWellFormed (descs β) = .ok ()
  /-- A value holds the option at a position that the options declare, and fits its type. -/
  toChoice_fits : ∀ b : β, ∃ option, (descs β)[(toChoice b).position]? = some option ∧
    Fits option (toChoice b).value
  /-- Reading back the option that a value holds gives that value. -/
  ofChoice_toChoice : ∀ b : β, ofChoice (toChoice b).position (toChoice b).value = .ok b
  /-- An option that reads back is the one that its typed value holds. -/
  toChoice_of_ofChoice : ∀ {position : Nat} {value : Value} {b : β},
    ofChoice position value = .ok b → toChoice b = { position, value }
  /-- The options never refuse a value that the type at its position admits. -/
  ofChoice_ne_error : ∀ {position : Nat} {value : Value} {option : Desc} {fault : Err},
    (descs β)[position]? = some option → Fits option value →
    ofChoice (β := β) position value ≠ .error fault

instance (priority := low) {α : Type} [SszType α] [LawfulSszType α] : LawfulSszOptions α where
  allWellFormed := by
    simp [descs, Desc.allWellFormed, LawfulSszType.wellFormed (α := α), bind, Except.bind]
  toChoice_fits a := ⟨desc α, rfl, LawfulSszType.fits a⟩
  ofChoice_toChoice a := LawfulSszType.ofValue_toValue a
  toChoice_of_ofChoice {position value a} made := by
    cases position with
    | zero =>
      exact congrArg (fun value => ({ position := 0, value } : UnionChoice))
        (LawfulSszType.toValue_of_ofValue made)
    | succ position => cases made
  ofChoice_ne_error {position value option fault} found fits := by
    cases position with
    | zero =>
      obtain rfl : desc α = option := Option.some.inj found
      exact LawfulSszType.ofValue_ne_error fits
    | succ position => cases found

instance {α β : Type} [SszType α] [LawfulSszType α] [SszOptions β] [LawfulSszOptions β] :
    LawfulSszOptions (α ⊕ β) where
  allWellFormed := by
    simp [descs, Desc.allWellFormed, LawfulSszType.wellFormed (α := α),
      LawfulSszOptions.allWellFormed (β := β), bind, Except.bind]
  toChoice_fits
    | .inl a => ⟨desc α, rfl, LawfulSszType.fits a⟩
    | .inr b => by
      -- The position of an option past the first is one more than its position among the rest.
      obtain ⟨option, found, fits⟩ := LawfulSszOptions.toChoice_fits b
      exact ⟨option, by simpa [toChoice, descs] using found, by simpa [toChoice] using fits⟩
  ofChoice_toChoice
    | .inl a => by
      simp [toChoice, ofChoice, LawfulSszType.ofValue_toValue, Functor.map, Except.map]
    | .inr b => by
      simp [toChoice, ofChoice, LawfulSszOptions.ofChoice_toChoice b, Functor.map, Except.map]
  toChoice_of_ofChoice {position value s} made := by
    cases position with
    | zero =>
      cases read : ofValue (α := α) value with
      | error fault => simp [ofChoice, read, Functor.map, Except.map] at made
      | ok a =>
        simp only [ofChoice, read, Functor.map, Except.map, Except.ok.injEq] at made
        subst made
        simp [toChoice, LawfulSszType.toValue_of_ofValue read]
    | succ position =>
      cases read : ofChoice (β := β) position value with
      | error fault => simp [ofChoice, read, Functor.map, Except.map] at made
      | ok b =>
        simp only [ofChoice, read, Functor.map, Except.map, Except.ok.injEq] at made
        subst made
        simp [toChoice, LawfulSszOptions.toChoice_of_ofChoice read]
  ofChoice_ne_error {position value option fault} found fits := by
    cases position with
    | zero =>
      obtain rfl : desc α = option := Option.some.inj found
      cases read : ofValue (α := α) value with
      | error other => exact absurd read (LawfulSszType.ofValue_ne_error fits)
      | ok a => simp [ofChoice, read, Functor.map, Except.map]
    | succ position =>
      cases read : ofChoice (β := β) position value with
      | error other => exact absurd read (LawfulSszOptions.ofChoice_ne_error found fits)
      | ok b => simp [ofChoice, read, Functor.map, Except.map]

/-- A compatible union is lawful when its selectors are legal and its conversions are inverse. -/
theorem LawfulSszType.compatibleUnion
    -- Fix a union type and the sum of its options, whose options are lawful.
    {σ β : Type} [SszOptions β] [LawfulSszOptions β]
    -- Fix the selectors, and the conversions from the union to its options and back.
    {selectors : List Nat} {options : σ → β} {build : β → σ}
    -- There is one selector per option.
    (paired : selectors.length = (descs β).length)
    -- The selectors are not empty, have no repeat, and each lies from 1 to 127.
    (selected : selectors ≠ [] ∧ selectors.Nodup ∧
      ∀ selector ∈ selectors, minSelector ≤ selector ∧ selector ≤ maxSelector)
    -- Every two options merkleize alike.
    (compatible : Desc.optionsCompatible selectors (descs β) = .ok ())
    -- Converting to the options and back gives the union value.
    (left : ∀ s, build (options s) = s)
    -- Converting back and then to the options gives the option value.
    (right : ∀ b, options (build b) = b) :
    -- The union with these selectors and conversions is lawful.
    @LawfulSszType σ (SszType.compatibleUnion selectors paired options build) := by
  letI := SszType.compatibleUnion selectors paired options build
  obtain ⟨present, distinct, ranged⟩ := selected
  -- EIP-8016: a union needs at least one option, so at least one selector.
  have offered : descs β ≠ [] := fun empty => present (List.eq_nil_of_length_eq_zero (by
    simp [paired, empty]))
  -- EIP-8016: each selector lies in 1 to 127, and each names one option of its own.
  --
  -- The options are legal, by their laws, and every two of them are compatible.
  have legal : (Desc.compatibleUnion selectors (descs β)).wellFormed = .ok () :=
    (wellFormed_compatibleUnion_iff selectors (descs β)).mpr
      ⟨present, offered, paired, distinct,
        List.find?_eq_none.mpr fun selector member => by
          have bounds := ranged selector member
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt]
          exact bounds,
        LawfulSszOptions.allWellFormed, compatible⟩
  -- The option a value holds stands under the selector at its position, which names that option.
  have chosen : ∀ b : β, ∃ inside : (toChoice b).position < selectors.length,
      ∃ option, (descs β)[(toChoice b).position]? = some option ∧
        Fits option (toChoice b).value := fun b => by
    obtain ⟨option, found, fits⟩ := LawfulSszOptions.toChoice_fits b
    have inside : (toChoice b).position < selectors.length := by
      rw [paired]
      exact (List.getElem?_eq_some_iff.mp found).1
    exact ⟨inside, option, found, fits⟩
  exact {
    wellFormed := legal
    fits := fun s => by
      obtain ⟨inside, option, found, fits⟩ := chosen (options s)
      simp only [toValue, desc]
      exact .compatibleUnion (ranged _ (List.getElem_mem inside))
        (lookupOption_of_position (Base.idxOf?_getElem_of_nodup distinct inside) found) fits
    ofValue_toValue := fun s => by
      obtain ⟨inside, -⟩ := chosen (options s)
      simp [toValue, ofValue, Base.idxOf?_getElem_of_nodup distinct inside,
        LawfulSszOptions.ofChoice_toChoice, left, Functor.map, Except.map]
    toValue_of_ofValue := fun {value s} made => by
      cases value <;> simp only [ofValue] at made <;> try cases made
      rename_i selector value
      cases position : selectors.idxOf? selector with
      | none => simp [position] at made
      | some slot =>
        cases read : ofChoice (β := β) slot value with
        | error fault => simp [position, read, Functor.map, Except.map] at made
        | ok b =>
          simp only [position, read, Functor.map, Except.map, Except.ok.injEq] at made
          subst made
          obtain ⟨inside, same, -⟩ := List.idxOf?_eq_some_iff.mp position
          simp [toValue, right, LawfulSszOptions.toChoice_of_ofChoice read, same]
    ofValue_ne_error := fun {value fault} fits => by
      change Fits (.compatibleUnion selectors (descs β)) value at fits
      cases fits with
      | compatibleUnion bounded named inner =>
        obtain ⟨slot, indexed, found⟩ := lookupOption_position _ _ _ _ named
        cases read : ofChoice (β := β) slot _ with
        | error other => exact absurd read (LawfulSszOptions.ofChoice_ne_error found inner)
        | ok b => simp [ofValue, indexed, read, Functor.map, Except.map] }

end EthLib.Serialization.Ssz
