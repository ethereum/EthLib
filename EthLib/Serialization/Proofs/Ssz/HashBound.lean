module

public import EthLib.Serialization.Proofs.Ssz.RandomOracle
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingTrace
import EthLib.Serialization.Proofs.Ssz.Codec.RootHasher
import EthLib.Serialization.Proofs.Ssz.Codec.Layout
import EthLib.Serialization.Proofs.Ssz.Codec.Admits

/-!
# Proofs: how many hashes an SSZ root takes

The count of a type, read from its Merkle layout, bounds the hashes of the root of each value.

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

/-- The count of the type at a layout position, and nothing for a position with no value. -/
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

/-- The counts of the nested values of a layout, one per position that holds a value. -/
def Leaves.nestedCalls : Leaves → Nat
  | .packed _ => 0
  | .nested slots => (slots.map slotHashBound).sum

/-! ## The count of a layout -/

private theorem packBytes_chunks (data : Bytes) :
    (packBytes data).size = chunksForBytes data.size :=
  packBytes_size data

private theorem packedBits_size (data : Array Bool) :
    (packedBits data).size = chunksForBits data.size := by
  simp only [packedBits, packBytes_size, packBits, ByteArray.size, Array.size_ofFn,
    chunksForBits, bytesPerChunk]
  omega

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
  rw [packElements, packBytes_chunks]
  simp [fold, widths values parts wrote]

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

/-- A sequence takes the hashes of its tree and mixed-in word, plus the count of each value.

Basic values pack into the nodes of their bytes, and any other value takes a position.

It assumes that the type of a value that is not basic has the count `calls`. -/
private theorem sequenceLayout_hashBound {element : Desc} {values : List Value}
    {positions : Option Nat} {mixin : Option Bytes} {layout : MerkleLayout} {calls : Nat}
    (laid : sequenceLayout element values positions mixin = .ok layout)
    (own : element.isBasic = false → element.hashBound = some calls) :
    layout.ownCalls + layout.leaves.nestedCalls =
      (if element.isBasic then
        (match positions with
          | some capacity => boundedCalls (chunksForBytes (capacity * element.itemLength))
          | none => 4 * chunksForBytes (values.length * element.itemLength))
      else
        (match positions with
          | some capacity => boundedCalls capacity
          | none => 4 * values.length) + values.length * calls) +
        mixin.isSome.toNat ∧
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

/-- The layout of a value takes at most the count of its type.

Each nested value is counted by the count of its own type, and each nested type has one.

It assumes that the type has a count. -/
theorem merkleLayout_hashBound {shape : Desc} {value : Value} {layout : MerkleLayout}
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



/-! ## The expanded computation -/

namespace CommitmentTree

/-- A fork hashes once more than its two children. -/
@[simp] theorem messages_length_fork (left right : CommitmentTree) :
    (CommitmentTree.fork left right).messages.length =
      left.messages.length + right.messages.length + 1 := by
  simp [messages, Nat.add_comm]

/-- A perfect tree hashes once per inner node, plus the hashes of its leaves. -/
theorem perfectTrees_messages_length (depth : Nat) (leaves : Nat → CommitmentTree) :
    (perfectTrees depth leaves).messages.length =
      2 ^ depth - 1 + ∑ i ∈ Finset.range (2 ^ depth), (leaves i).messages.length := by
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
      ∑ i ∈ Finset.range width, (paddedTrees trees.toArray i).messages.length =
        (trees.map fun tree => tree.messages.length).sum := by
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
    (bounded trees.toArray capacity).messages.length =
      boundedCalls capacity + (trees.map fun tree => tree.messages.length).sum := by
  rw [bounded, perfectTrees_messages_length, sum_paddedTrees trees _
    (room.trans (le_two_pow_depthFor capacity)), boundedCalls]

/-- A progressive tree over `k` trees hashes at most `4 * k` times, plus the hashes of its trees.

From a later level, the bound adds the leaves of that level less one. -/
theorem progressive_messages_length (trees : List CommitmentTree) (level : Nat) :
    (progressive trees level).messages.length ≤
      4 * trees.length + 4 ^ level - 1 + (trees.map fun tree => tree.messages.length).sum := by
  induction trees, level using progressive.induct with
  | case1 trees level empty =>
    rw [progressive, ite_eq_left empty]
    simp [messages]
  | case2 trees level nonempty ih =>
    rw [progressive, ite_eq_right nonempty, messages_length_fork,
      bounded_messages_length _ (by simp), boundedCalls_four_pow]
    have positive : 0 < trees.length := by cases trees <;> simp_all
    have split := List.take_append_drop (4 ^ level) trees
    have sums : (trees.map fun tree => tree.messages.length).sum =
        ((trees.take (4 ^ level)).map fun tree => tree.messages.length).sum +
          ((trees.drop (4 ^ level)).map fun tree => tree.messages.length).sum := by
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
    (tree.withMixin mixin).messages.length =
      tree.messages.length + mixin.isSome.toNat := by
  cases mixin <;> simp [withMixin, messages]

end CommitmentTree

/-- The trees of the positions of a layout hash at most the counts of their types.

There is one tree per position.

It assumes that the type of each nested value has a count. -/
private theorem mapM_slotTrees (budget : Nat)
    (ih : ∀ (shape : Desc) (value : Value) (tree : CommitmentTree) (calls : Nat),
      shape.hashBound = some calls → valueTreeAt budget shape value = .ok tree →
        tree.messages.length ≤ calls) :
    ∀ (slots : List (Option (Desc × Value))) (trees : List CommitmentTree),
      (∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) →
      (slots.mapM fun slot => match slot with
          | none => Except.ok (CommitmentTree.leaf zeroChunk)
          | some (shape, value) => valueTreeAt budget shape value) = .ok trees →
      trees.length = slots.length ∧
        (trees.map fun tree => tree.messages.length).sum ≤ (slots.map slotHashBound).sum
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
    have own : head.messages.length ≤ slotHashBound slot := by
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
        tree.messages.length ≤ calls
  | 0, _, _, _, _, _, built => by simp [valueTreeAt] at built
  | budget + 1, shape, value, tree, calls, counted, built => by
    rw [valueTreeAt] at built
    cases laid : merkleLayout shape value <;>
      simp only [laid, Bind.bind, Except.bind, reduceCtorEq] at built
    rename_i layout
    obtain ⟨le, each⟩ := merkleLayout_hashBound counted laid
    cases made : layoutTreesAt budget layout <;>
      simp only [made, reduceCtorEq] at built
    rename_i trees
    obtain ⟨list⟩ := trees
    obtain ⟨leaves, limit, mixin⟩ := layout
    have sized : list.length = leaves.count ∧
        (list.map fun tree => tree.messages.length).sum ≤ leaves.nestedCalls := by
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
      have := CommitmentTree.progressive_messages_length list 0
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

namespace EthLib.Serialization.Ssz.RandomOracle

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Merkle.RandomOracle (experimentWith_queryBound)

/-- An `ExceptT` bind makes the calls of its first step, then those of its continuation. -/
private theorem isQueryBoundP_exceptT_bind {α β : Type}
    {first : ExceptT Err (OracleComp HashOracle) α}
    {next : α → ExceptT Err (OracleComp HashOracle) β} {n m : Nat}
    (head : IsQueryBoundP first.run (fun _ => True) n)
    (tail : ∀ a, Except.ok a ∈ support first.run → IsQueryBoundP (next a).run (fun _ => True) m) :
    IsQueryBoundP (first >>= next).run (fun _ => True) (n + m) := by
  rw [ExceptT.run_bind]
  refine isQueryBoundP_bind head fun result member => ?_
  cases result with
  | error => exact isQueryBoundP_pure _ _ _
  | ok a => exact tail a member

/-- From level 0, the root of a progressive tree over `k` nodes makes at most `4 * k` oracle calls.

From a later level, the first subtree may hold more leaves than nodes remain.

The bound then adds the leaves of that level less one. -/
theorem merkleizeProgressiveUncheckedM_queryBound (chunks : List Bytes) (level : Nat) :
    IsQueryBoundP (merkleizeProgressiveUncheckedM oracleHasher chunks level) (fun _ => True)
      (4 * chunks.length + 4 ^ level - 1) := by
  induction chunks, level using progressiveWindows.induct with
  | case1 chunks level empty =>
    rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_left (by simpa using empty)]
    exact isQueryBoundP_pure _ _ _
  | case2 chunks level nonempty ih =>
    rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_right (by simpa using nonempty)]
    have positive : 0 < chunks.length := by cases chunks <;> simp_all
    have here := (subtreeAtM_queryBound (chunks.take (4 ^ level)).toArray (depthFor (4 ^ level))
      0)
    rw [← boundedCalls, boundedCalls_four_pow] at here
    by_cases rest : (chunks.drop (4 ^ level)).isEmpty
    · have none : IsQueryBoundP
          (merkleizeProgressiveUncheckedM oracleHasher (chunks.drop (4 ^ level)) (level + 1))
          (fun _ => True) 0 := by
        rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_left rest]
        exact isQueryBoundP_pure _ _ _
      refine (isQueryBoundP_bind here fun _ _ => isQueryBoundP_bind none fun _ _ =>
        combineM_queryBound _ _).mono ?_
      have : 1 ≤ 4 ^ level := Nat.one_le_pow _ _ (by decide)
      omega
    · have long : 4 ^ level < chunks.length := by
        simp only [List.isEmpty_iff, List.drop_eq_nil_iff, Nat.not_le] at rest
        exact rest
      refine (isQueryBoundP_bind here fun _ _ => isQueryBoundP_bind ih fun _ _ =>
        combineM_queryBound _ _).mono ?_
      simp only [List.length_drop, Nat.pow_succ]
      have : 1 ≤ 4 ^ level := Nat.one_le_pow _ _ (by decide)
      omega

/-- A list rooted in `ExceptT` that succeeds has one root per entry. -/
private theorem length_of_ok_mem_support_mapM {β γ : Type}
    (g : β → ExceptT Err (OracleComp HashOracle) γ) :
    ∀ (entries : List β) (out : List γ), Except.ok out ∈ support (entries.mapM g).run →
      out.length = entries.length
  | [], out, member => by
    simp only [List.mapM_nil, ExceptT.run_pure, support_pure, Set.mem_singleton_iff,
      Except.ok.injEq] at member
    simp [member]
  | entry :: entries, out, member => by
    rw [List.mapM_cons, ExceptT.run_bind] at member
    simp only [mem_support_bind_iff] at member
    obtain ⟨first, _, member⟩ := member
    cases first with
    | error => simp at member
    | ok root =>
      simp only [ExceptT.run_bind, mem_support_bind_iff] at member
      obtain ⟨rest, restMember, member⟩ := member
      cases rest with
      | error => simp at member
      | ok roots =>
        simp only [ExceptT.run_pure, support_pure, Set.mem_singleton_iff, Except.ok.injEq]
          at member
        subst out
        simp [length_of_ok_mem_support_mapM g entries roots restMember]

/-- The positions of a layout make at most the counts of their types in oracle calls.

It assumes that the type of each nested value has a count. -/
private theorem mapM_slots_queryBound (budget : Nat)
    (ih : ∀ (shape : Desc) (value : Value) (calls : Nat), shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls) :
    ∀ (slots : List (Option (Desc × Value))),
      (∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) →
      IsQueryBoundP (slots.mapM fun slot => match slot with
          | none => pure zeroChunk
          | some (shape, value) => hashTreeRootAtM oracleHasher budget shape value).run
        (fun _ => True) (slots.map slotHashBound).sum
  | [], _ => by
    simp only [List.mapM_nil, ExceptT.run_pure]
    exact isQueryBoundP_pure _ _ _
  | slot :: slots, each => by
    rw [List.mapM_cons]
    have rest := mapM_slots_queryBound budget ih slots fun child inner member =>
      each child inner (List.mem_cons_of_mem _ member)
    have first : IsQueryBoundP (ExceptT.run (match slot with
        | none => (pure zeroChunk : ExceptT Err (OracleComp HashOracle) Bytes)
        | some (shape, value) => hashTreeRootAtM oracleHasher budget shape value))
        (fun _ => True) (slotHashBound slot) := by
      rcases slot with _ | ⟨shape, value⟩
      · exact isQueryBoundP_pure _ _ _
      · obtain ⟨calls, own⟩ := Option.isSome_iff_exists.mp (each shape value List.mem_cons_self)
        simpa [slotHashBound, own] using ih shape value calls own
    refine (isQueryBoundP_exceptT_bind first fun _ _ =>
      isQueryBoundP_exceptT_bind rest fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp [Nat.add_comm])

/-- The leaves of a layout make at most the counts of their nested types in oracle calls.

A layout that succeeds gives one node per leaf.

It assumes that the type of each nested value has a count. -/
private theorem layoutChunksAtM_queryBound (budget : Nat)
    (ih : ∀ (shape : Desc) (value : Value) (calls : Nat), shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls)
    (layout : MerkleLayout)
    (each : ∀ slots, layout.leaves = .nested slots →
      ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) :
    IsQueryBoundP (layoutChunksAtM oracleHasher budget layout).run (fun _ => True)
        layout.leaves.nestedCalls ∧
      ∀ chunks, Except.ok chunks ∈ support (layoutChunksAtM oracleHasher budget layout).run →
        chunks.size = layout.leaves.count := by
  obtain ⟨leaves, limit, mixin⟩ := layout
  cases leaves with
  | packed chunks =>
    simp only [layoutChunksAtM, layoutChunksWithM, Leaves.count, Option.getD_none,
      ExceptT.run_pure]
    refine ⟨isQueryBoundP_pure _ _ _, fun found member => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff, Except.ok.injEq] at member
    simp [member]
  | nested slots =>
    simp only [layoutChunksAtM, layoutChunksWithM, Leaves.count, Option.getD_none,
      List.drop_zero, Nat.sub_zero, List.take_length]
    have roots := mapM_slots_queryBound budget ih slots (each slots rfl)
    refine ⟨(isQueryBoundP_exceptT_bind roots fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp [Leaves.nestedCalls]), fun found member => ?_⟩
    rw [ExceptT.run_bind] at member
    simp only [mem_support_bind_iff] at member
    obtain ⟨result, inner, member⟩ := member
    cases result with
    | error => simp at member
    | ok roots =>
      simp only [ExceptT.run_pure, support_pure, Set.mem_singleton_iff, Except.ok.injEq]
        at member
      subst found
      simp [length_of_ok_mem_support_mapM _ slots roots inner]

/-- The root of a value under the oracle makes at most the count of its type in oracle calls.

It assumes that the type has a count.

It holds for every budget and every value, also a value that does not fit the type. -/
theorem hashTreeRootAtM_queryBound :
    ∀ (budget : Nat) (shape : Desc) (value : Value) {calls : Nat}, shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls
  | 0, _, _, _, _ => isQueryBoundP_pure _ _ _
  | budget + 1, shape, value, calls, counted => by
    rw [hashTreeRootAtM_succ]
    cases laid : merkleLayout shape value with
    | error => exact isQueryBoundP_pure _ _ _
    | ok layout =>
    obtain ⟨le, each⟩ := merkleLayout_hashBound counted laid
    obtain ⟨roots, sized⟩ := layoutChunksAtM_queryBound budget
      (fun shape value _ own => hashTreeRootAtM_queryBound budget shape value own) layout each
    have lifted : ∀ {α : Type} (x : Except Err α),
        (liftM x : ExceptT Err (OracleComp HashOracle) α) = ExceptT.mk (pure x) := fun _ => rfl
    rw [lifted, ExceptT.run_bind, ExceptT.run_mk, pure_bind]
    dsimp only
    refine (isQueryBoundP_exceptT_bind roots fun chunks member => ?_).mono
      (le.trans' (by rw [Nat.add_comm]))
    have size := sized chunks member
    obtain ⟨leaves, limit, mixin⟩ := layout
    have mixed : ∀ root, IsQueryBoundP (ExceptT.run (match mixin with
        | none => (pure root : ExceptT Err (OracleComp HashOracle) Bytes)
        | some word => ExceptT.lift (mixInM oracleHasher root word))) (fun _ => True)
        mixin.isSome.toNat := by
      intro root
      cases mixin with
      | none => exact isQueryBoundP_pure _ _ _
      | some word =>
        simp only [ExceptT.run_lift, Option.isSome_some, Bool.toNat_true, isQueryBoundP_map_iff]
        exact combineM_queryBound _ _
    cases limit with
    | none =>
      have tree := merkleizeProgressiveUncheckedM_queryBound chunks.toList 0
      simp only [Array.length_toList, size, pow_zero, Nat.add_sub_cancel] at tree
      refine (isQueryBoundP_exceptT_bind (n := 4 * leaves.count) ?_ fun root _ => mixed root).mono
        (by simp [MerkleLayout.ownCalls])
      simpa only [ExceptT.run_lift, isQueryBoundP_map_iff] using tree
    | some capacity =>
      refine (isQueryBoundP_exceptT_bind (n := boundedCalls capacity) ?_ fun root _ =>
        mixed root).mono (by simp [MerkleLayout.ownCalls])
      simp only [merkleizeBoundedUncheckedM]
      split
      · exact isQueryBoundP_pure _ _ _
      · simpa only [ExceptT.run_lift, isQueryBoundP_map_iff, boundedCalls] using
          subtreeAtM_queryBound chunks (depthFor capacity) 0

/-- The rehash of an expanded computation makes one oracle call per hash input. -/
theorem rehash_queryBound (tree : CommitmentTree) :
    IsQueryBoundP (rehash tree) (fun _ => True) tree.messages.length := by
  induction tree with
  | leaf => exact isQueryBoundP_pure _ _ _
  | fork left right leftBound rightBound =>
    rw [rehash, CommitmentTree.messages_length_fork]
    refine (isQueryBoundP_bind (m := right.messages.length + 1) leftBound fun pair _ => ?_).mono
      (by omega)
    obtain ⟨leftRoot, leftMessages⟩ := pair
    refine (isQueryBoundP_bind (m := 1) rightBound fun pair _ => ?_).mono le_rfl
    obtain ⟨rightRoot, rightMessages⟩ := pair
    exact (isQueryBoundP_bind (combineM_queryBound _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      le_rfl

/-- The extraction of the whole-value bound makes at most four times the count of the type.

It roots each value, then rehashes each expanded computation.

It holds for every two values, also values that do not fit the type. -/
theorem extract_queryBound {shape : Desc} {calls : Nat} (counted : shape.hashBound = some calls)
    (first second : Value) :
    IsQueryBoundP (extract shape first second) (fun _ => True) (4 * calls) := by
  unfold extract
  rw [show 4 * calls = calls + (calls + (calls + (calls + 0))) by omega]
  refine isQueryBoundP_bind (hashTreeRootAtM_queryBound _ shape first counted) fun _ _ =>
    isQueryBoundP_bind (hashTreeRootAtM_queryBound _ shape second counted) fun _ _ => ?_
  dsimp only
  split
  · rename_i firstTree secondTree firstBuilt secondBuilt
    exact isQueryBoundP_bind ((rehash_queryBound firstTree).mono
      (valueTreeAt_messages_length _ shape first counted firstBuilt)) fun _ _ =>
        isQueryBoundP_bind ((rehash_queryBound secondTree).mono
          (valueTreeAt_messages_length _ shape second counted secondBuilt)) fun _ _ =>
            isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_pure _ _ _

/-- The whole-value bound for an adversary of `q` oracle calls, on a type of count `calls`.

A win has probability at most `(q + 4 * calls)^2 / 2^256`. -/
theorem prEvent_wins_le_of_adversary {shape : Desc} {calls : Nat}
    (counted : shape.hashBound = some calls)
    (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl (experiment shape adversary)).run ∅}[Wins shape z.1] ≤
      (q + 4 * calls : Nat) * (((q + 4 * calls : Nat) : ℝ≥0∞) / 2 ^ 256) :=
  prEvent_wins_le_two_pow shape adversary
    (experimentWith_queryBound hq fun pair => extract_queryBound counted pair.1 pair.2)

end EthLib.Serialization.Ssz.RandomOracle
