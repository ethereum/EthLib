module

public import EthLib.Serialization.Proofs.Ssz.Codec.BindingTrace
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import EthLib.Serialization.Proofs.Ssz.Codec.Layout
import EthLib.Serialization.Proofs.Ssz.Codec.Admits

/-!
# Proofs: how many hashes an SSZ root takes

The count of a type bounds the hashes of the root of each value of it.

A progressive list or bitlist with no declared limit has no count.

Source: EIP-7916, section "Merkleization", for the progressive tree.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Base

/-- The hashes of a bounded tree over `capacity` leaves: one per inner node of its padded tree. -/
def boundedCalls (capacity : Nat) : Nat :=
  2 ^ depthFor capacity - 1

/-- A bounded tree over `4 ^ level` leaves has `4 ^ level - 1` inner nodes.

Level `level` of a progressive tree is such a tree. -/
theorem boundedCalls_four_pow (level : Nat) : boundedCalls (4 ^ level) = 4 ^ level - 1 := by
  rw [boundedCalls, show 4 ^ level = 2 ^ (2 * level) by rw [Nat.pow_mul], depthFor_pow]

mutual

/--
An upper bound on the hashes of the root of a value of the type, or none for an unbounded type.

A progressive list or bitlist with no declared limit has no count, since its length is the value's.
-/
def Desc.hashBound : Desc → Option Nat
  -- A bounded tree counts every inner node of its padded tree, and a mixed-in word counts one.
  | .bool => some (boundedCalls (chunksForBytes 1))
  | .uint width => some (boundedCalls (chunksForBytes width))
  | .byteVector length => some (boundedCalls (chunksForBytes length))
  | .byteList limit => some (boundedCalls (chunksForBytes limit) + 1)
  | .bitVector length => some (boundedCalls (chunksForBits length))
  | .bitList limit => some (boundedCalls (chunksForBits limit) + 1)
  -- A progressive tree is allowed four hashes per node or position, up to the declared limit.
  | .progressiveBitList limit => limit.map fun limit => 4 * chunksForBits limit + 1
  -- A nested type adds its count once per position that can hold a value of it.
  | .vector element length =>
    if element.isBasic then some (boundedCalls (chunksForBytes (length * element.itemLength)))
    else element.hashBound.map fun calls => boundedCalls length + length * calls
  | .list element limit =>
    if element.isBasic then some (boundedCalls (chunksForBytes (limit * element.itemLength)) + 1)
    else element.hashBound.map fun calls => boundedCalls limit + limit * calls + 1
  | .progressiveList element limit =>
    limit.bind fun limit =>
      if element.isBasic then some (4 * chunksForBytes (limit * element.itemLength) + 1)
      else element.hashBound.map fun calls => 4 * limit + limit * calls + 1
  | .container _ fields => (Desc.fieldsHashBound fields).map (boundedCalls fields.length + ·)
  | .progressiveContainer active _ fields =>
    (Desc.fieldsHashBound fields).map (4 * active.length + · + 1)
  | .compatibleUnion _ options => (Desc.optionsHashBound options).map (· + 1)

/-- The sum of the counts of a list of types, or none if one of them has none. -/
def Desc.fieldsHashBound : List Desc → Option Nat
  | [] => some 0
  | field :: rest => do
    let first ← field.hashBound
    let others ← Desc.fieldsHashBound rest
    return first + others

/-- The largest count of a list of types, or none if one of them has none. -/
def Desc.optionsHashBound : List Desc → Option Nat
  | [] => some 0
  | option :: rest => do
    let first ← option.hashBound
    let others ← Desc.optionsHashBound rest
    return max first others

end

/-- The count of the type at a layout position, and nothing for a position with no value.

A type with no count also adds 0. -/
def slotHashBound : Option (Desc × Value) → Nat
  | none => 0
  | some (shape, _) => shape.hashBound.getD 0

/-- The hashes of a layout itself: its tree and its mixed-in word, without its nested values.

A bounded tree counts every inner node of its padded tree.

A progressive tree counts four per leaf. -/
def MerkleLayout.ownCalls (layout : MerkleLayout) : Nat :=
  (match layout.limit with
    | some capacity => boundedCalls capacity
    | none => 4 * layout.leaves.count) +
  layout.mixin.isSome.toNat

/-- The counts of the nested values of a layout, one per position that holds a value.

It bounds their hashes only when every nested type has a count. -/
def Leaves.nestedCalls : Leaves → Nat
  | .packed _ => 0
  | .nested slots => (slots.map slotHashBound).sum

/-! ## The count of a layout -/

private theorem chunksForBytes_mono {small large : Nat} (le : small ≤ large) :
    chunksForBytes small ≤ chunksForBytes large :=
  Nat.div_le_div_right (by omega)

private theorem chunksForBits_mono {small large : Nat} (le : small ≤ large) :
    chunksForBits small ≤ chunksForBits large :=
  Nat.div_le_div_right (by omega)

/-- A basic value writes exactly the width of its type. -/
private theorem serialize_size_of_basic {shape : Desc} {value : Value} {bytes : Bytes}
    (basic : shape.isBasic = true) (wrote : serialize shape value = .ok bytes) :
    bytes.size = shape.itemLength := by
  cases shape <;> simp [Desc.isBasic] at basic <;> cases value <;>
    simp only [serialize, reduceCtorEq] at wrote
  · cases wrote
    rfl
  · split at wrote <;> cases wrote
    simp [uintBytes_size, Desc.itemLength]

/-- Basic values pack into the nodes that their count of the type's width takes. -/
private theorem packElements_size {element : Desc} (basic : element.isBasic = true) :
    ∀ (values : List Value) (parts : List Bytes), serializeEach element values = .ok parts →
      (packElements parts).size = chunksForBytes (values.length * element.itemLength) := by
  have fold : ∀ (parts : List Bytes) (front : Bytes),
      (parts.foldl (fun total part => total ++ part) front).size =
        front.size + (parts.map ByteArray.size).sum := by
    intro parts
    induction parts <;> simp [*, Nat.add_assoc]
  have widths : ∀ (values : List Value) (parts : List Bytes),
      serializeEach element values = .ok parts →
        (parts.map ByteArray.size).sum = values.length * element.itemLength := by
    intro values
    induction values with
    | nil => intro parts wrote; simp_all [serializeEach_nil]
    | cons value values ih =>
      intro parts wrote
      cases head : serialize element value <;> cases tail : serializeEach element values <;>
        simp [serializeEach_cons, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure]
          at wrote
      subst wrote
      simp [serialize_size_of_basic basic head, ih _ tail, Nat.add_mul, Nat.add_comm]
  intro values parts wrote
  rw [packElements, packBytes_size]
  simp [fold, widths values parts wrote, chunksForBytes]

/-- The fields of a container add their counts, and each has one. -/
private theorem fieldsHashBound_zip :
    ∀ {fields : List Desc} {values : List Value} {total : Nat},
      Desc.fieldsHashBound fields = some total → fields.length = values.length →
        (((fields.zip values).map some).map slotHashBound).sum = total ∧
          ∀ field ∈ fields, field.hashBound.isSome
  | [], [], _, bound, _ => by simp_all [Desc.fieldsHashBound]
  | [], _ :: _, _, _, lengths => by simp at lengths
  | _ :: _, [], _, _, lengths => by simp at lengths
  | field :: fields, value :: values, total, bound, lengths => by
    simp only [Desc.fieldsHashBound, Option.bind_eq_bind, Option.pure_def] at bound
    cases first : field.hashBound <;> simp [first] at bound
    cases rest : Desc.fieldsHashBound fields <;> simp [rest] at bound
    subst total
    obtain ⟨sum, each⟩ := fieldsHashBound_zip rest (by simpa using lengths)
    refine ⟨?_, ?_⟩
    · simp [slotHashBound, first]
      simpa using sum
    · intro other member
      rcases List.mem_cons.mp member with rfl | later
      · simp [first]
      · exact each other later

/-- Each option of a union has a count, at most the largest. -/
private theorem optionsHashBound_mem :
    ∀ {options : List Desc} {largest : Nat}, Desc.optionsHashBound options = some largest →
      ∀ option ∈ options, ∃ calls, option.hashBound = some calls ∧ calls ≤ largest
  | [], _, _, _, member => by simp at member
  | first :: rest, largest, bound, option, member => by
    simp only [Desc.optionsHashBound, Option.bind_eq_bind, Option.pure_def] at bound
    cases head : first.hashBound <;> simp [head] at bound
    cases tail : Desc.optionsHashBound rest <;> simp [tail] at bound
    subst largest
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, head, Nat.le_max_left _ _⟩
    · obtain ⟨calls, own, le⟩ := optionsHashBound_mem tail option later
      exact ⟨calls, own, le.trans (Nat.le_max_right _ _)⟩

/-- The positions of a progressive container add the counts of its fields, since gaps add none. -/
private theorem placeSlots_nestedCalls {active : List Bool} {fields : List (Desc × Value)}
    {slots : List (Option (Desc × Value))} (placed : placeSlots active fields = .ok slots) :
    (slots.map slotHashBound).sum = (fields.map (slotHashBound ∘ some)).sum := by
  rw [← placeSlots_fields placed]
  clear placed
  induction slots with
  | nil => rfl
  | cons slot slots ih => cases slot <;> simp_all [slotHashBound]

/-- A fixed-width basic value takes the hashes of the padded tree of its width. -/
private theorem fixedLeaf_ownCalls {shape : Desc} {value : Value} {layout : MerkleLayout}
    (basic : shape.isBasic = true) (laid : fixedLeaf shape value = .ok layout) :
    layout.ownCalls + layout.leaves.nestedCalls = boundedCalls (chunksForBytes shape.itemLength) ∧
      ∃ chunks, layout.leaves = .packed chunks := by
  cases wrote : serialize shape value <;>
    simp [fixedLeaf, wrote, Bind.bind, Except.bind, Pure.pure, Except.pure] at laid
  subst layout
  simp only [MerkleLayout.packing, MerkleLayout.ownCalls, Leaves.nestedCalls,
    serialize_size_of_basic basic wrote, Option.isSome_none]
  simp [chunksForBytes]

/-- A sequence takes the hashes of its tree and mixed-in word, plus the count of each value. -/
private theorem sequenceLayout_hashBound {element : Desc} {values : List Value}
    -- Fix the declared positions if any, the mixed-in word if any, a layout and a count.
    {positions : Option Nat} {mixin : Option Bytes} {layout : MerkleLayout} {calls : Nat}
    -- The sequence lays out as `layout`.
    (laid : sequenceLayout element values positions mixin = .ok layout)
    -- The type of a value that is not basic has the count `calls`.
    (own : element.isBasic = false → element.hashBound = some calls) :
    -- The hashes of the layout itself and the counts of its nested values sum as follows.
    layout.ownCalls + layout.leaves.nestedCalls =
      -- Basic values pack into the nodes of their bytes.
      (if element.isBasic then
        (match positions with
          -- Declared positions give a bounded tree over the nodes of their bytes.
          | some capacity => boundedCalls (chunksForBytes (capacity * element.itemLength))
          -- No declared positions give four hashes per node of the bytes of the values.
          | none => 4 * chunksForBytes (values.length * element.itemLength))
      -- Any other value takes a position, and each value adds the count `calls`.
      else
        (match positions with
          -- Declared positions give a bounded tree over them.
          | some capacity => boundedCalls capacity
          -- No declared positions give four hashes per value.
          | none => 4 * values.length) + values.length * calls) +
        -- A mixed-in word adds one hash.
        mixin.isSome.toNat ∧
    -- The type of each nested value of the layout has a count.
    ∀ slots, layout.leaves = .nested slots →
      ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome := by
  unfold sequenceLayout at laid
  split at laid
  · rename_i basic
    cases wrote : serializeEach element values <;>
      simp [wrote, Bind.bind, Except.bind, Pure.pure, Except.pure] at laid
    subst layout
    refine ⟨?_, fun slots same => by cases same⟩
    cases positions <;> simp [MerkleLayout.packing, MerkleLayout.ownCalls, Leaves.nestedCalls,
      Leaves.count, basic, packElements_size basic _ _ wrote]
  · rename_i basic
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at laid
    subst layout
    have counted := own (by simpa using basic)
    have sum : ∀ values : List Value,
        ((values.map fun value => some (element, value)).map slotHashBound).sum =
          values.length * calls := by
      intro values
      induction values <;> simp_all [slotHashBound, Nat.succ_mul, Nat.add_comm]
    refine ⟨?_, fun slots same child inner member => ?_⟩
    · cases positions <;> simp only [MerkleLayout.nesting, MerkleLayout.ownCalls,
        Leaves.nestedCalls, Leaves.count, List.length_map, sum values, basic] <;> simp <;> omega
    · simp only [MerkleLayout.nesting, Leaves.nested.injEq] at same
      subst slots
      simp only [List.mem_map, Option.some.injEq, Prod.mk.injEq] at member
      obtain ⟨_, _, rfl, rfl⟩ := member
      simp [counted]

/-- The layout of a value takes at most the count of its type, and each nested type has one. -/
private theorem merkleLayout_counts {shape : Desc} {value : Value} {layout : MerkleLayout}
    {bound : Nat} (counted : shape.hashBound = some bound)
    (laid : merkleLayout shape value = .ok layout) :
    layout.ownCalls + layout.leaves.nestedCalls ≤ bound ∧
      ∀ slots, layout.leaves = .nested slots →
        ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome := by
  have packedOnly : ∀ {layout : MerkleLayout} {chunks}, layout.leaves = .packed chunks →
      ∀ slots, layout.leaves = .nested slots →
        ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome := by
    intro layout chunks packed slots nested
    rw [packed] at nested
    cases nested
  cases shape with
  | bool | uint width =>
    simp only [merkleLayout] at laid
    simp only [Desc.hashBound, Option.some.injEq] at counted
    subst bound
    obtain ⟨own, chunks, packed⟩ := fixedLeaf_ownCalls rfl laid
    exact ⟨own.le, packedOnly packed⟩
  | byteVector length | byteList limit | bitVector length | bitList limit =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    simp only [Desc.hashBound, Option.some.injEq] at counted
    subst bound
    repeat' split at laid
    all_goals simp [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at laid
    try (split at laid <;> simp only [reduceCtorEq, Except.ok.injEq] at laid)
    subst layout
    refine ⟨?_, packedOnly rfl⟩
    simp_all [MerkleLayout.packing, MerkleLayout.ownCalls, Leaves.nestedCalls, chunksForBytes]
  | progressiveBitList limit =>
    cases limit with
    | none => simp [Desc.hashBound] at counted
    | some limit =>
    simp only [Desc.hashBound, Option.map_some, Option.some.injEq] at counted
    subst bound
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i data
    cases checked : boundCheck (some limit) data.size <;>
      simp [checked, Bind.bind, Except.bind] at laid
    cases word : lengthWord data.size <;> simp [word, Pure.pure, Except.pure] at laid
    subst layout
    simp only [boundCheck] at checked
    split at checked <;> simp only [reduceCtorEq] at checked
    refine ⟨?_, packedOnly rfl⟩
    simp only [MerkleLayout.packing, MerkleLayout.ownCalls, Leaves.nestedCalls, Leaves.count,
      packedBits_size, Option.isSome_some, Bool.toNat_true, Nat.add_zero]
    have := chunksForBits_mono (by assumption : data.size ≤ limit)
    omega
  | vector element length =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i elements
    split at laid
    · cases laid
    rename_i lengths
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at lengths
    obtain ⟨sum, each⟩ := sequenceLayout_hashBound (calls := element.hashBound.getD 0) laid
      fun _ => by cases own : element.hashBound <;> simp_all [Desc.hashBound]
    refine ⟨?_, each⟩
    cases basic : element.isBasic <;> cases own : element.hashBound <;>
      simp_all [Desc.hashBound]
  | list element limit =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i elements
    split at laid
    · cases laid
    rename_i within
    simp only [gt_iff_lt, Nat.not_lt] at within
    cases word : lengthWord elements.length <;>
      simp only [word, Bind.bind, Except.bind, reduceCtorEq] at laid
    obtain ⟨sum, each⟩ := sequenceLayout_hashBound (calls := element.hashBound.getD 0) laid
      fun _ => by cases own : element.hashBound <;> simp_all [Desc.hashBound]
    refine ⟨?_, each⟩
    have := Nat.mul_le_mul_right (element.hashBound.getD 0) within
    cases basic : element.isBasic <;> cases own : element.hashBound <;>
      simp_all [Desc.hashBound]
    omega
  | progressiveList element limit =>
    cases limit with
    | none => simp [Desc.hashBound] at counted
    | some limit =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i elements
    cases checked : boundCheck (some limit) elements.length <;>
      simp only [checked, Bind.bind, Except.bind, reduceCtorEq] at laid
    simp only [boundCheck] at checked
    split at checked <;> simp only [reduceCtorEq] at checked
    rename_i within
    cases word : lengthWord elements.length <;>
      simp only [word, reduceCtorEq] at laid
    obtain ⟨sum, each⟩ := sequenceLayout_hashBound (calls := element.hashBound.getD 0) laid
      fun _ => by cases own : element.hashBound <;> simp_all [Desc.hashBound]
    refine ⟨?_, each⟩
    have := Nat.mul_le_mul_right (element.hashBound.getD 0) within
    have := chunksForBytes_mono (Nat.mul_le_mul_right element.itemLength within)
    cases basic : element.isBasic <;> cases own : element.hashBound <;>
      simp_all [Desc.hashBound] <;> omega
  | container names fields =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i values
    split at laid
    · cases laid
    rename_i lengths
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at lengths
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at laid
    subst layout
    simp only [Desc.hashBound] at counted
    cases total : Desc.fieldsHashBound fields <;> simp [total] at counted
    subst bound
    obtain ⟨sum, each⟩ := fieldsHashBound_zip total lengths
    refine ⟨?_, ?_⟩
    · simp only [MerkleLayout.nesting, MerkleLayout.ownCalls, Leaves.nestedCalls, sum,
        Option.isSome_none, Bool.toNat_false, Nat.add_zero, le_refl]
    · intro slots same child inner member
      simp only [MerkleLayout.nesting, Leaves.nested.injEq] at same
      subst slots
      simp only [List.mem_map, Option.some.injEq] at member
      obtain ⟨pair, zipped, rfl⟩ := member
      exact each _ (List.of_mem_zip zipped).1
  | progressiveContainer active names fields =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i values
    cases placed : layoutSlots active fields values <;>
      simp only [placed, Bind.bind, Except.bind, reduceCtorEq] at laid
    cases word : activeFieldsWord active <;>
      simp only [word, Pure.pure, Except.pure, reduceCtorEq, Except.ok.injEq] at laid
    subst layout
    rename_i slots _
    simp only [layoutSlots, Bind.bind, Except.bind] at placed
    split at placed
    · cases placed
    rename_i lengths
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at lengths
    split at placed
    · cases placed
    simp only [Desc.hashBound] at counted
    cases total : Desc.fieldsHashBound fields <;> simp [total] at counted
    subst bound
    obtain ⟨sum, each⟩ := fieldsHashBound_zip total lengths
    refine ⟨?_, ?_⟩
    · simp only [MerkleLayout.nesting, MerkleLayout.ownCalls, Leaves.nestedCalls, Leaves.count,
        Option.isSome_some, Bool.toNat_true, placeSlots_nestedCalls placed,
        placeSlots_length placed]
      rw [List.map_map] at sum
      omega
    · intro slots' same child inner member
      simp only [MerkleLayout.nesting, Leaves.nested.injEq] at same
      subst slots'
      have kept : (child, inner) ∈ slots.filterMap id := List.mem_filterMap.mpr ⟨_, member, rfl⟩
      rw [placeSlots_fields placed] at kept
      exact each _ (List.of_mem_zip kept).1
  | compatibleUnion selectors options =>
    cases value <;> simp only [merkleLayout, reduceCtorEq] at laid
    rename_i selector data
    cases found : lookupOption selectors options selector <;>
      simp only [found, Bind.bind, Except.bind, reduceCtorEq] at laid
    cases word : selectorWord selector <;>
      simp only [word, Pure.pure, Except.pure, reduceCtorEq, Except.ok.injEq] at laid
    subst layout
    rename_i chosen _
    simp only [Desc.hashBound] at counted
    cases largest : Desc.optionsHashBound options <;> simp [largest] at counted
    subst bound
    obtain ⟨calls, own, le⟩ :=
      optionsHashBound_mem largest chosen (lookupOption_mem _ _ _ _ found)
    refine ⟨?_, ?_⟩
    · simp [MerkleLayout.nesting, MerkleLayout.ownCalls, Leaves.nestedCalls, slotHashBound, own,
        boundedCalls, depthFor]
      omega
    · intro slots same child inner member
      simp only [MerkleLayout.nesting, Leaves.nested.injEq] at same
      subst slots
      simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq] at member
      obtain ⟨rfl, rfl⟩ := member
      simp [own]

/-- The layout of a value takes at most the count of its type.

Each nested value is counted by the count of its own type.

It assumes that the type has a count. -/
theorem merkleLayout_hashBound {shape : Desc} {value : Value} {layout : MerkleLayout}
    {bound : Nat} (counted : shape.hashBound = some bound)
    (laid : merkleLayout shape value = .ok layout) :
    layout.ownCalls + layout.leaves.nestedCalls ≤ bound :=
  (merkleLayout_counts counted laid).1

/-- Each nested value of the layout of a value has a type with a count.

It assumes that the type of the value has a count. -/
theorem merkleLayout_nested_hashBound_isSome {shape : Desc} {value : Value}
    {layout : MerkleLayout} {bound : Nat} (counted : shape.hashBound = some bound)
    (laid : merkleLayout shape value = .ok layout) :
    ∀ slots, layout.leaves = .nested slots →
      ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome :=
  (merkleLayout_counts counted laid).2

/-! ## The expanded computation -/

namespace CommitmentTree

variable {hash : ByteArray → ByteArray}

/-- A fork hashes once more than its two children. -/
@[simp] theorem messages_length_fork (left right : CommitmentTree) :
    ((CommitmentTree.fork left right).messages hash).length =
      (left.messages hash).length + (right.messages hash).length + 1 := by
  simp [messages, Nat.add_comm]

/-- A perfect tree hashes once per inner node, plus the hashes of its leaves. -/
theorem perfectTrees_messages_length (depth : Nat) (leaves : Nat → CommitmentTree) :
    ((perfectTrees depth leaves).messages hash).length =
      2 ^ depth - 1 + ∑ i ∈ Finset.range (2 ^ depth), ((leaves i).messages hash).length := by
  induction depth generalizing leaves with
  | zero => simp [perfectTrees]
  | succ depth ih =>
    rw [perfectTrees, messages_length_fork, ih, ih, Nat.pow_succ, Nat.mul_two,
      Finset.sum_range_add]
    have : 1 ≤ 2 ^ depth := Nat.one_le_two_pow
    simp only [Nat.add_comm _ (2 ^ depth)]
    omega

/-- Padding adds no hash, so the leaves of a padded tree hash as the trees they pad. -/
private theorem sum_paddedTrees (trees : List CommitmentTree) :
    ∀ width, trees.length ≤ width →
      ∑ i ∈ Finset.range width, ((paddedTrees trees.toArray i).messages hash).length =
        (trees.map fun tree => (tree.messages hash).length).sum := by
  induction trees with
  | nil => intro width _; simp [paddedTrees, messages]
  | cons tree trees ih =>
    intro width room
    obtain ⟨width, rfl⟩ : ∃ rest, width = rest + 1 := ⟨width - 1, by simp at room; omega⟩
    have shift : ∀ k,
        paddedTrees (tree :: trees).toArray (k + 1) = paddedTrees trees.toArray k := by
      intro k
      simp [paddedTrees]
    rw [Finset.sum_range_succ']
    simp only [shift]
    rw [ih width (by simp at room; omega)]
    simp [paddedTrees, Nat.add_comm]

/-- A bounded tree hashes once per inner node of its padded tree, plus the hashes of its trees.

It assumes that the trees fit its capacity. -/
theorem bounded_messages_length (trees : List CommitmentTree) {capacity : Nat}
    (room : trees.length ≤ capacity) :
    ((bounded trees.toArray capacity).messages hash).length =
      boundedCalls capacity + (trees.map fun tree => (tree.messages hash).length).sum := by
  rw [bounded, perfectTrees_messages_length, sum_paddedTrees trees _
    (room.trans (le_two_pow_depthFor capacity)), boundedCalls]

/-- A progressive tree over `k` trees hashes at most `4 * k` times, plus the hashes of its trees.

From a later level, the bound adds the leaves of that level less one. -/
theorem progressive_messages_length (trees : List CommitmentTree) (level : Nat) :
    ((progressive trees level).messages hash).length ≤
      4 * trees.length + 4 ^ level - 1 +
        (trees.map fun tree => (tree.messages hash).length).sum := by
  induction trees, level using progressive.induct with
  | case1 trees level empty =>
    rw [progressive, ite_eq_left empty]
    simp [messages]
  | case2 trees level nonempty ih =>
    rw [progressive, ite_eq_right nonempty, messages_length_fork,
      bounded_messages_length _ (by simp), boundedCalls_four_pow]
    have positive : 0 < trees.length := by cases trees <;> simp_all
    have split := List.take_append_drop (4 ^ level) trees
    have sums : (trees.map fun tree => (tree.messages hash).length).sum =
        ((trees.take (4 ^ level)).map fun tree => (tree.messages hash).length).sum +
          ((trees.drop (4 ^ level)).map fun tree => (tree.messages hash).length).sum := by
      conv_lhs => rw [← split]
      simp
    have : 1 ≤ 4 ^ level := Nat.one_le_pow _ _ (by decide)
    by_cases rest : (trees.drop (4 ^ level)).isEmpty
    · rw [progressive, ite_eq_left rest]
      simp only [messages, List.length_nil]
      simp only [List.isEmpty_iff] at rest
      simp only [rest, List.map_nil, List.sum_nil, Nat.add_zero] at sums
      omega
    · have long : 4 ^ level < trees.length := by
        simp only [List.isEmpty_iff, List.drop_eq_nil_iff, Nat.not_le] at rest
        exact rest
      simp only [List.length_drop, Nat.pow_succ] at ih
      omega

/-- A mixed-in word adds one hash. -/
theorem withMixin_messages_length (tree : CommitmentTree) (mixin : Option Bytes) :
    ((tree.withMixin mixin).messages hash).length =
      (tree.messages hash).length + mixin.isSome.toNat := by
  cases mixin <;> simp [withMixin, messages]

end CommitmentTree

variable {hash : ByteArray → ByteArray}

/-- The trees of the positions of a layout hash at most the counts of their types. -/
private theorem mapM_slotTrees (budget : Nat)
    -- A tree built within `budget` from a value whose type has a count hashes at most that count.
    (ih : ∀ (shape : Desc) (value : Value) (tree : CommitmentTree) (calls : Nat),
      shape.hashBound = some calls → valueTreeAt budget shape value = .ok tree →
        (tree.messages hash).length ≤ calls) :
    -- This holds for any positions of a layout and any trees.
    ∀ (slots : List (Option (Desc × Value))) (trees : List CommitmentTree),
      -- The type of each nested value has a count.
      (∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) →
      -- Each position builds its tree, a zero leaf when it holds no value.
      (slots.mapM fun slot => match slot with
          | none => Except.ok (CommitmentTree.leaf zeroChunk)
          | some (shape, value) => valueTreeAt budget shape value) = .ok trees →
      -- There is one tree per position.
      trees.length = slots.length ∧
        -- The trees hash at most the sum of the counts of the positions.
        (trees.map fun tree => (tree.messages hash).length).sum ≤ (slots.map slotHashBound).sum
  | [], trees, _, built => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at built
    simp [← built]
  | slot :: slots, trees, each, built => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at built
    cases first : (match slot with
        | none => Except.ok (CommitmentTree.leaf zeroChunk)
        | some (shape, value) => valueTreeAt budget shape value) <;>
      simp only [first, reduceCtorEq] at built
    rename_i head
    cases rest : slots.mapM (fun slot => match slot with
        | none => Except.ok (CommitmentTree.leaf zeroChunk)
        | some (shape, value) => valueTreeAt budget shape value) <;>
      simp only [rest, reduceCtorEq, Except.ok.injEq] at built
    rename_i tail
    subst trees
    obtain ⟨length, sum⟩ := mapM_slotTrees budget ih slots tail
      (fun child inner member => each child inner (List.mem_cons_of_mem _ member)) rest
    have own : (head.messages hash).length ≤ slotHashBound slot := by
      rcases slot with _ | ⟨shape, value⟩
      · dsimp only at first
        cases first
        simp [CommitmentTree.messages]
      · obtain ⟨calls, counted⟩ :=
          Option.isSome_iff_exists.mp (each shape value List.mem_cons_self)
        simpa [slotHashBound, counted] using ih shape value head calls counted first
    simp only [List.length_cons, length, List.map_cons, List.sum_cons, true_and]
    omega

/-- The expanded computation of the root of a value hashes at most the count of its type.

It assumes that the type has a count.

It holds for every budget and every value for which the computation returns a tree. -/
theorem valueTreeAt_messages_length :
    ∀ (budget : Nat) (shape : Desc) (value : Value) {tree : CommitmentTree} {calls : Nat},
      shape.hashBound = some calls → valueTreeAt budget shape value = .ok tree →
        (tree.messages hash).length ≤ calls
  | 0, _, _, _, _, _, built => by simp [valueTreeAt] at built
  | budget + 1, shape, value, tree, calls, counted, built => by
    rw [valueTreeAt] at built
    cases laid : merkleLayout shape value <;>
      simp only [laid, Bind.bind, Except.bind, reduceCtorEq] at built
    rename_i layout
    obtain ⟨le, each⟩ := merkleLayout_counts counted laid
    cases made : layoutTreesAt budget layout <;>
      simp only [made, reduceCtorEq] at built
    rename_i trees
    obtain ⟨list⟩ := trees
    obtain ⟨leaves, limit, mixin⟩ := layout
    have sized : list.length = leaves.count ∧
        (list.map fun tree => (tree.messages hash).length).sum ≤ leaves.nestedCalls := by
      cases leaves with
      | packed chunks =>
        unfold layoutTreesAt at made
        simp only [Except.ok.injEq] at made
        rw [← Array.toList_inj] at made
        simp only [Array.toList_map] at made
        subst list
        simp [Leaves.count, Leaves.nestedCalls, Function.comp_def, CommitmentTree.messages]
      | nested slots =>
        unfold layoutTreesAt at made
        simp at made
        exact mapM_slotTrees budget
          (fun shape value tree _ own built => valueTreeAt_messages_length budget shape value own
            built) slots list (each slots rfl) made
    cases limit with
    | none =>
      dsimp only at built
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at built
      subst tree
      have := CommitmentTree.progressive_messages_length (hash := hash) list 0
      rw [CommitmentTree.withMixin_messages_length]
      simp only [MerkleLayout.ownCalls, sized.1, pow_zero] at le this
      omega
    | some capacity =>
      dsimp only at built
      split at built
      · simp [throw, throwThe, MonadExceptOf.throw] at built
      rename_i fits
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at built
      subst tree
      simp only [List.size_toArray, Nat.not_lt] at fits
      rw [CommitmentTree.withMixin_messages_length,
        CommitmentTree.bounded_messages_length list fits]
      simp only [MerkleLayout.ownCalls] at le
      omega

end EthLib.Serialization.Ssz
