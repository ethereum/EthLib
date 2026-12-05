module

public import EthLib.Serialization.Proofs.Ssz.Codec.BindingDomain
public import EthLib.Serialization.Proofs.Ssz.Codec.Loops
public import EthLib.Serialization.Proofs.Ssz.Codec.RootLaws
public import EthLib.Serialization.Proofs.Ssz.Merkle.Widths
public import EthLib.Serialization.Proofs.Ssz.Type.Equality

/-! Admissible values whose counts fit their length words have a Merkle root. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Packed leaves have complete node widths.

Nested leaves admit rooting, and bounded trees hold every supplied position.

Every count inside a nested leaf fits its length word.
-/
def LayoutFits (layout : MerkleLayout) : Prop :=
  (match layout.leaves with
    | .packed chunks => ∀ chunk ∈ chunks, chunk.size = bytesPerChunk
    | .nested slots => ∀ shape value, some (shape, value) ∈ slots →
        Fits shape value ∧ shape.wellFormed = .ok () ∧ CommitmentSized shape value) ∧
  ∀ capacity, layout.limit = some capacity → layout.leaves.count ≤ capacity

private theorem packed_fits (data : Bytes) (limit : Option Nat) (mixin : Option Bytes)
    (bounded : ∀ capacity, limit = some capacity → chunksForBytes data.size ≤ capacity) :
    LayoutFits (.packing (packBytes data) limit mixin) := by
  -- The byte count rounds up to whole nodes, which must fit the declared capacity.
  exact ⟨packBytes_mem_size data, by simpa [MerkleLayout.packing, Leaves.count, chunksForBytes] using bounded⟩

private theorem basic_encoding {shape : Desc} {value : Value}
    (basic : shape.isBasic = true) (fitted : Fits shape value) :
    ∃ bytes, serialize shape value = .ok bytes ∧ bytes.size = shape.itemLength := by
  -- Only booleans and integers share nodes with their neighbors.
  cases fitted <;> simp [Desc.isBasic] at basic
  case bool b => exact ⟨⟨#[if b then 1 else 0]⟩, by simp [serialize], rfl⟩
  case uint width n bound => exact ⟨uintBytes width n, by simp [serialize, bound], uintBytes_size _ _⟩

/-- Basic elements serialize to exactly their fixed byte widths, without offset tables. -/
theorem serializeEach_basic_size {shape : Desc} (basic : shape.isBasic = true) :
    ∀ values, (∀ value ∈ values, Fits shape value) →
    ∃ parts, serializeEach shape values = .ok parts ∧
      (parts.foldl (fun total part => total ++ part) (.empty : Bytes)).size =
        values.length * shape.itemLength := by
  -- Concatenating basic encodings adds their fixed byte widths.
  -- The accumulated prefix contributes its existing width, followed by the sum of every encoded part.
  have fold_size : ∀ (parts : List Bytes) (front : Bytes),
      (parts.foldl (fun total part => total ++ part) front).size =
        front.size + (parts.map ByteArray.size).sum := by
    intro parts
    induction parts <;> simp [*, Nat.add_assoc]
  intro values
  induction values with
  | nil => intro _; exact ⟨[], by simp [serializeEach_nil], by simp⟩
  | cons value values ih =>
    intro each
    -- The first basic value contributes its fixed byte width to the remaining sequence.
    obtain ⟨head, wrote, sized⟩ := basic_encoding basic (each value List.mem_cons_self)
    obtain ⟨tail, rest, total⟩ := ih (fun item member => each item (List.mem_cons_of_mem _ member))
    refine ⟨head :: tail, by simp [serializeEach_cons, wrote, rest, Bind.bind, Except.bind, pure,
        Except.pure], ?_⟩
    simp only [fold_size, ByteArray.size_empty, Nat.zero_add] at total ⊢
    simp [sized, total, Nat.add_mul, Nat.add_comm]

private theorem sequence_fits {element : Desc} {values : List Value}
    (sound : element.wellFormed = .ok ()) (each : ∀ value ∈ values, Fits element value)
    (sizedEach : ∀ value ∈ values, CommitmentSized element value) (positions : Option Nat)
    (mixin : Option Bytes)
    (bounded : ∀ capacity, positions = some capacity → values.length ≤ capacity) :
    ∃ layout, sequenceLayout element values positions mixin = .ok layout ∧ LayoutFits layout := by
  -- Composite elements contribute individual roots.
  -- Basic elements contribute consecutive packed bytes.
  cases basic : element.isBasic with
  | false =>
    refine ⟨.nesting (values.map fun value => some (element, value)) positions mixin,
      by simp [sequenceLayout, basic, pure, Except.pure], ?_, ?_⟩
    · intro shape value member
      obtain ⟨inside, rfl⟩ := by simpa using member
      exact ⟨each value inside, sound, sizedEach value inside⟩
    · simpa [MerkleLayout.nesting, Leaves.count] using bounded
  | true =>
    -- A basic sequence occupies its element count times its declared byte width.
    obtain ⟨parts, wrote, sized⟩ := serializeEach_basic_size basic values each
    refine ⟨.packing (packElements parts)
      (positions.map fun count => chunksForBytes (count * element.itemLength)) mixin,
      by simp [sequenceLayout, basic, wrote, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
    apply packed_fits
    intro capacity named
    obtain ⟨count, rfl, rfl⟩ := Option.map_eq_some_iff.mp named
    change chunksForBytes (parts.foldl _ (.empty : Bytes)).size ≤ _
    rw [sized]
    unfold chunksForBytes
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (bounded count rfl)) _) _)

/-- A matching active-field count supplies exactly one slot per layout position. -/
theorem placeSlots_exists : ∀ active fields,
    active.countP id = fields.length → ∃ slots, placeSlots active fields = .ok slots := by
  -- Each active position consumes one field, while gaps consume none.
  intro active
  induction active with
  | nil =>
    intro fields counted
    cases fields <;> simp_all [placeSlots]
  | cons bit active ih =>
    intro fields counted
    cases bit with
    | false =>
      obtain ⟨slots, placed⟩ := ih fields (by simpa using counted)
      exact ⟨none :: slots, by simp [placeSlots, placed, Bind.bind, Except.bind, pure, Except.pure]⟩
    | true =>
      cases fields with
      | nil => simp at counted
      | cons field fields =>
        obtain ⟨slots, placed⟩ := ih fields (by simpa using counted)
        exact ⟨some field :: slots, by simp [placeSlots, placed, Bind.bind, Except.bind, pure, Except.pure]⟩

/-- A well-formed progressive container declares one field per active position. -/
theorem progressive_count {active names fields}
    (sound : (Desc.progressiveContainer active names fields).wellFormed = .ok ()) :
    active.countP id = fields.length := by
  -- A legal progressive layout has exactly one active position per declared field.
  rw [Desc.wellFormed] at sound
  repeat' first | split at sound | simp only [Bind.bind, Except.bind] at sound
  all_goals simp_all
  change active.countP (fun x => x) = fields.length
  assumption

private theorem fixed_fits {shape : Desc} {value : Value} {bytes : Bytes}
    (wrote : serialize shape value = .ok bytes) :
    ∃ layout, fixedLeaf shape value = .ok layout ∧ LayoutFits layout := by
  -- A fixed leaf chooses precisely the capacity its own bytes require.
  refine ⟨.packing (packBytes bytes) (some (packBytes bytes).size),
    by simp [fixedLeaf, wrote, Bind.bind, Except.bind, pure, Except.pure], ?_⟩
  apply packed_fits
  rintro _ ⟨⟩
  simp [chunksForBytes]

private theorem bits_fits (data : Array Bool) (limit : Option Nat) (mixin : Option Bytes)
    (bounded : ∀ capacity, limit = some capacity → chunksForBits data.size ≤ capacity) :
    LayoutFits (.packing (packedBits data) limit mixin) := by
  -- Rounding bits to bytes and then nodes is the same as rounding directly to 256 bits.
  apply packed_fits
  intro capacity named
  have bound := bounded capacity named
  simp only [packBits, Base.byteArray_size_mk, Array.size_ofFn, chunksForBytes, chunksForBits,
    bytesPerChunk] at *
  omega

/-- A well-formed type and an admissible value whose counts fit supply a valid layout. -/
theorem layout_exists {shape : Desc} {value : Value}
    (fitted : Fits shape value) (sound : shape.wellFormed = .ok ())
    (sized : CommitmentSized shape value) :
    ∃ layout, merkleLayout shape value = .ok layout ∧ LayoutFits layout := by
  -- Each admissibility constructor supplies exactly the count or bound its layout needs.
  cases fitted with
  | bool b => exact fixed_fits (bytes := ⟨#[if b then 1 else 0]⟩) (by simp [serialize])
  | @uint width n bound => exact fixed_fits (bytes := uintBytes width n) (by simp [serialize, bound])
  | @byteVector length data exact =>
    refine ⟨.packing (packBytes data) (some (packBytes data).size),
      by simp [merkleLayout, exact, pure, Except.pure], ?_⟩
    apply packed_fits
    rintro _ ⟨⟩
    simp [chunksForBytes]
  | @byteList limit data within =>
    cases sized with
    | byteList count =>
    refine ⟨.packing (packBytes data) (some (chunksForBytes limit))
        (some (uintBytes bytesPerChunk data.size)),
      by simp [merkleLayout, Nat.not_lt.mpr within, lengthWord_of_lt count, bind, Except.bind,
        pure, Except.pure], ?_⟩
    apply packed_fits
    rintro _ ⟨⟩
    unfold chunksForBytes
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right within _) _)
  | @bitVector length data exact =>
    refine ⟨.packing (packedBits data) (some (chunksForBits length)),
      by simp [merkleLayout, exact, pure, Except.pure], ?_⟩
    apply bits_fits
    rintro _ ⟨⟩
    simp [exact]
  | @bitList limit data within =>
    cases sized with
    | bitList count =>
    refine ⟨.packing (packedBits data) (some (chunksForBits limit))
        (some (uintBytes bytesPerChunk data.size)),
      by simp [merkleLayout, Nat.not_lt.mpr within, lengthWord_of_lt count, bind, Except.bind,
        pure, Except.pure], ?_⟩
    apply bits_fits
    rintro _ ⟨⟩
    unfold chunksForBits
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right within _) _)
  | @progressiveBitList limit data within =>
    cases sized with
    | progressiveBitList count =>
    refine ⟨_, by simp [merkleLayout, boundCheck_of_withinBound limit _ within,
      lengthWord_of_lt count, Bind.bind, Except.bind]; rfl, ?_⟩
    apply bits_fits
    simp
  | @vector element length elements count each =>
    cases sized with
    | vector sizedEach =>
    simpa [merkleLayout, count] using
      sequence_fits (wellFormed_vector sound) each sizedEach (some length) none (by simp [count])
  | @list element limit elements within each =>
    cases sized with
    | list count sizedEach =>
    simpa [merkleLayout, Nat.not_lt.mpr within, lengthWord_of_lt count, bind, Except.bind] using
      sequence_fits (wellFormed_list sound) each sizedEach (some limit)
        (some (uintBytes bytesPerChunk elements.length))
        (by intro capacity named; cases named; exact within)
  | @progressiveList element limit elements within each =>
    cases sized with
    | progressiveList count sizedEach =>
    simpa [merkleLayout, boundCheck_of_withinBound limit _ within, lengthWord_of_lt count,
      Bind.bind, Except.bind] using
      sequence_fits (wellFormed_progressiveList sound) each sizedEach none
        (some (uintBytes bytesPerChunk elements.length)) (by simp)
  | @container names fields values paired each =>
    cases sized with
    | container sizedEach =>
    refine ⟨.nesting ((fields.zip values).map some) (some fields.length),
      by simp [merkleLayout, paired, pure, Except.pure], ?_, ?_⟩
    · intro child inner member
      replace member : (child, inner) ∈ fields.zip values := by simpa using member
      exact ⟨each (child, inner) member, allWellFormed_mem _ (wellFormed_container sound)
        child (List.of_mem_zip member).1, sizedEach (child, inner) member⟩
    · simp [MerkleLayout.nesting, Leaves.count, paired]
  | @progressiveContainer active names fields values paired each =>
    cases sized with
    | progressiveContainer sizedEach =>
    -- Gaps remain explicit leaves, but only occupied positions need recursive roots.
    obtain ⟨slots, placed⟩ := placeSlots_exists active (fields.zip values)
      (by simp [progressive_count sound, paired])
    -- A legal layout has at most 256 positions, so its word exists.
    have word := activeFieldsWord_of_length_le
      (by simpa [bitsPerChunk, bytesPerChunk, maxActiveFields] using
        (wellFormed_progressiveContainer_layout sound).2)
    refine ⟨.nesting slots none (some (packBits active.toArray bytesPerChunk)), ?_, ?_,
      by intro capacity named; cases named⟩
    · simp [merkleLayout, layoutSlots, paired, progressive_count sound, placed, word,
        Bind.bind, Except.bind, pure, Except.pure]
    · intro child inner member
      -- Removing the inserted gaps recovers membership in the original field-value pairing.
      have pairedMember : (child, inner) ∈ fields.zip values := by
        rw [← placeSlots_fields placed]
        exact List.mem_filterMap.mpr ⟨some (child, inner), member, rfl⟩
      exact ⟨each _ pairedMember, allWellFormed_mem _ (wellFormed_progressiveContainer sound)
        child (List.of_mem_zip pairedMember).1, sizedEach _ pairedMember⟩
  | @compatibleUnion selectors options selector option data bounded named inner =>
    have top : maxSelector = 127 := rfl
    refine ⟨.nesting [some (option, data)] (some 1) (some (uintBytes bytesPerChunk selector)),
      by simp [merkleLayout, named, selectorWord, checkSelector_of_range bounded,
      lengthWord_of_lt (by omega : selector < 2 ^ 256), Bind.bind, Except.bind, pure,
      Except.pure], ?_, ?_⟩
    · intro child value member
      obtain ⟨rfl, rfl⟩ := by simpa using member
      cases sized with
      | compatibleUnion otherNamed sizedInner =>
      cases named.symm.trans otherNamed
      exact ⟨inner, allWellFormed_mem _ (wellFormed_union sound) _ (lookupOption_mem _ _ _ _ named),
        sizedInner⟩
    · simp [MerkleLayout.nesting, Leaves.count]

private theorem root_slots (budget : Nat) : ∀ slots : List (Option (Desc × Value)),
    (∀ shape value, some (shape, value) ∈ slots →
      ∃ root, hashTreeRootAt budget shape value = .ok root ∧ root.size = bytesPerChunk) →
    ∃ chunks, slots.mapM (m := Except Err) (fun slot => match slot with
      | none => Except.ok zeroChunk
      | some (shape, value) => hashTreeRootAt budget shape value) = .ok chunks ∧
      ∀ chunk ∈ chunks, chunk.size = bytesPerChunk := by
  -- Root the occupied slots in order and fill every gap with one zero node.
  intro slots
  induction slots with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | cons slot slots ih =>
    intro each
    obtain ⟨tail, rooted, widths⟩ := ih (fun shape value member =>
      each shape value (List.mem_cons_of_mem _ member))
    -- An inactive position contributes the complete zero node, while an occupied position supplies its child root.
    have head : ∃ root, (match slot with
        | none => Except.ok zeroChunk
        | some (shape, value) => hashTreeRootAt budget shape value) = .ok root ∧
        root.size = bytesPerChunk := by
      cases slot with
      | none => exact ⟨zeroChunk, rfl, zeroChunk_size⟩
      | some pair => exact each pair.1 pair.2 List.mem_cons_self
    obtain ⟨root, first, sized⟩ := head
    refine ⟨root :: tail, ?_, ?_⟩
    · simp only [List.mapM_cons, first, rooted, Bind.bind, Except.bind, pure, Except.pure]
    · exact List.forall_mem_cons.mpr ⟨sized, widths⟩

private theorem materialize_layout (budget : Nat) (layout : MerkleLayout)
    (fitted : LayoutFits layout)
    (each : ∀ slots, layout.leaves = .nested slots → ∀ shape value,
      some (shape, value) ∈ slots →
      ∃ root, hashTreeRootAt budget shape value = .ok root ∧ root.size = bytesPerChunk) :
    ∃ chunks, layoutChunksAt budget layout = .ok chunks ∧
      (∀ chunk ∈ chunks, chunk.size = bytesPerChunk) ∧
      ∀ capacity, layout.limit = some capacity → chunks.size ≤ capacity := by
  -- Materialization preserves the leaf count and the width of every node.
  rcases layout with ⟨leaves, limit, mixin⟩
  cases leaves with
  | packed chunks =>
    refine ⟨chunks, ?_, fitted.1, fitted.2⟩
    simp [layoutChunksAt_eq, Leaves.count, pure, Except.pure]
  | nested slots =>
    obtain ⟨chunks, rooted, widths⟩ := root_slots budget slots (each slots rfl)
    have wrote : layoutChunksAt budget ⟨.nested slots, limit, mixin⟩ = .ok chunks.toArray := by
      simp only [layoutChunksAt_eq, Leaves.count, Option.getD_none, List.drop_zero, Nat.sub_zero,
        List.take_length, pure, Except.pure]
      apply Eq.trans ?_ (congrArg (fun result : Except Err (List Bytes) =>
        result.bind fun result => Except.ok result.toArray) rooted)
      congr 2
    refine ⟨chunks.toArray, wrote, ?_, ?_⟩
    · simpa using widths
    · exact layoutChunksAt_size _ _ _ wrote ▸ fitted.2

/-- A sufficient type-depth budget roots every admissible value whose counts fit into one node. -/
theorem hashTreeRootAt_total (budget : Nat) (shape : Desc) (value : Value)
    (enough : shape.nesting ≤ budget) (sound : shape.wellFormed = .ok ())
    (fitted : Fits shape value) (sized : CommitmentSized shape value) :
    ∃ root, hashTreeRootAt budget shape value = .ok root ∧ root.size = bytesPerChunk := by
  -- Every nested type is shallower, so one less recursion step still suffices.
  induction budget generalizing shape value with
  | zero => have positive := shape.nesting_pos; omega
  | succ budget ih =>
    -- The admissibility proof provides both complete packed leaves and valid nested values.
    obtain ⟨layout, laid, valid⟩ := layout_exists fitted sound sized
    obtain ⟨chunks, materialized, widths, bounded⟩ := materialize_layout budget layout valid
      (by
        intro slots nested child inner member
        -- A nested child consumes one less depth level than the declaration enclosing it.
        have smaller := merkleLayout_child_nesting shape value layout laid slots nested child inner member
        have admissible := valid.1
        rw [nested] at admissible
        obtain ⟨childFits, childSound, childSized⟩ := admissible child inner member
        exact ih child inner (by omega) childSound childFits childSized)
    -- The declared capacity holds all materialized leaves, so no tree truncates data.
    have contents : ∃ root, (match layout.limit with
        | none => Except.ok (ε := Err) (merkleizeProgressiveUnchecked chunks.toList)
        | some capacity => merkleizeBoundedUnchecked chunks (some capacity)) = .ok root ∧
        root.size = bytesPerChunk := by
      cases capacity : layout.limit with
      | none => exact ⟨_, rfl, merkleizeProgressiveUnchecked_size _ _⟩
      | some limit =>
        have within := bounded limit capacity
        refine ⟨subtreeAt chunks (depthFor limit) 0, ?_, subtreeAt_size chunks widths _ _⟩
        simp [merkleizeBoundedUnchecked_eq, Nat.not_lt.mpr within, pure, Except.pure]
    -- An optional count, layout, or selector is hashed with the contents root.
    obtain ⟨contents, rooted, sized⟩ := contents
    refine ⟨match layout.mixin with | none => contents | some word => mixIn contents word, ?_, ?_⟩
    · cases limit : layout.limit with
      | none =>
        simp only [limit, Except.ok.injEq] at rooted
        subst contents
        simp only [hashTreeRootAt_succ, bind, Except.bind, laid, materialized, limit, pure,
          Except.pure, Except.ok.injEq]
        cases layout.mixin <;> rfl
      | some capacity =>
        simp only [limit] at rooted
        simp only [hashTreeRootAt_succ, bind, Except.bind, laid, materialized, limit, rooted, pure,
          Except.pure, Except.ok.injEq]
        cases layout.mixin <;> rfl
    · cases layout.mixin <;> simp [sized]

/-- An admissible basic value mixes in no count. -/
private theorem commitmentSized_of_basic {shape : Desc} {value : Value}
    (basic : shape.isBasic = true) (fitted : Fits shape value) : CommitmentSized shape value := by
  cases fitted <;> simp [Desc.isBasic] at basic
  · exact .bool _
  · exact .uint _ _

/-- Every child that a successful materialization reads has a root. -/
private theorem layoutChunksAt_children {budget : Nat} {layout : MerkleLayout}
    {chunks : Array Bytes} (made : layoutChunksAt budget layout = .ok chunks)
    {slots : List (Option (Desc × Value))} (nested : layout.leaves = .nested slots)
    {child : Desc} {inner : Value} (member : some (child, inner) ∈ slots) :
    ∃ root, hashTreeRootAt budget child inner = .ok root := by
  rw [layoutChunksAt_eq, nested] at made
  simp only [Option.getD_none, Leaves.count, List.drop_zero, Nat.sub_zero, List.take_length,
    bind, Except.bind] at made
  split at made
  · cases made
  rename_i roots mapped
  exact Base.mapM_ok_of_mem mapped _ member

mutual

/-- Whether a declared limit below 2^256 bounds every count that a value of the type mixes in. -/
def Desc.countsBounded : Desc → Bool
  | .byteList limit | .bitList limit => decide (limit < 2 ^ 256)
  | .progressiveBitList limit => limit.any (· < 2 ^ 256)
  | .vector element _ => element.countsBounded
  | .list element limit => decide (limit < 2 ^ 256) && element.countsBounded
  | .progressiveList element limit => limit.any (· < 2 ^ 256) && element.countsBounded
  | .container _ fields | .progressiveContainer _ _ fields => Desc.allCountsBounded fields
  | .compatibleUnion _ options => Desc.allCountsBounded options
  -- A boolean, an integer and a fixed byte or bit count mix in no count.
  | _ => true

/-- Whether every type in a list has its counts bounded. -/
def Desc.allCountsBounded : List Desc → Bool
  | [] => true
  | shape :: rest => shape.countsBounded && Desc.allCountsBounded rest

end

/-- Every type of a list whose counts are bounded has its counts bounded. -/
theorem Desc.countsBounded_of_mem : ∀ {shapes : List Desc} {shape : Desc},
    Desc.allCountsBounded shapes = true → shape ∈ shapes → shape.countsBounded = true
  | [], _, _, member => by cases member
  | head :: rest, shape, bounded, member => by
    simp only [Desc.allCountsBounded, Bool.and_eq_true] at bounded
    rcases List.mem_cons.mp member with rfl | inside
    · exact bounded.1
    · exact Desc.countsBounded_of_mem bounded.2 inside

/-- A value that a type with bounded counts admits has every count below 2^256. -/
theorem commitmentSized_of_countsBounded {shape : Desc} {value : Value}
    (bounded : shape.countsBounded = true) (fitted : Fits shape value) :
    CommitmentSized shape value := by
  induction fitted with
  | bool b => exact .bool b
  | uint _ => exact .uint _ _
  | byteVector _ => exact .byteVector _ _
  | bitVector _ => exact .bitVector _ _
  | byteList within =>
    simp only [Desc.countsBounded, decide_eq_true_eq] at bounded
    exact .byteList (by omega)
  | bitList within =>
    simp only [Desc.countsBounded, decide_eq_true_eq] at bounded
    exact .bitList (by omega)
  | @progressiveBitList limit data within =>
    cases limit with
    | none => simp [Desc.countsBounded] at bounded
    | some limit =>
      simp only [Desc.countsBounded, Option.any_some, decide_eq_true_eq] at bounded
      simp only [withinBound, decide_eq_true_eq] at within
      exact .progressiveBitList (by omega)
  | vector _ _ ih =>
    exact .vector fun value member => ih value member bounded
  | list within _ ih =>
    simp only [Desc.countsBounded, Bool.and_eq_true, decide_eq_true_eq] at bounded
    exact .list (by omega) fun value member => ih value member bounded.2
  | @progressiveList element limit elements within _ ih =>
    cases limit with
    | none => simp [Desc.countsBounded] at bounded
    | some limit =>
      simp only [Desc.countsBounded, Option.any_some, Bool.and_eq_true,
        decide_eq_true_eq] at bounded
      simp only [withinBound, decide_eq_true_eq] at within
      exact .progressiveList (by omega) fun value member => ih value member bounded.2
  | container _ _ ih =>
    simp only [Desc.countsBounded] at bounded
    exact .container fun pair member =>
      ih pair member (Desc.countsBounded_of_mem bounded (List.of_mem_zip member).1)
  | progressiveContainer _ _ ih =>
    simp only [Desc.countsBounded] at bounded
    exact .progressiveContainer fun pair member =>
      ih pair member (Desc.countsBounded_of_mem bounded (List.of_mem_zip member).1)
  | compatibleUnion _ named _ ih =>
    simp only [Desc.countsBounded] at bounded
    exact .compatibleUnion named
      (ih (Desc.countsBounded_of_mem bounded (lookupOption_mem _ _ _ _ named)))

/-- An admissible value with a root has every count below 2^256, since its root writes each one. -/
theorem commitmentSized_of_hashTreeRootAt : ∀ {budget : Nat} {shape : Desc} {value : Value}
    {root : Bytes}, Fits shape value → hashTreeRootAt budget shape value = .ok root →
    CommitmentSized shape value
  | 0, _, _, _, _, rooted => by simp [hashTreeRootAt_zero] at rooted
  | budget + 1, shape, value, root, fitted, rooted => by
    rw [hashTreeRootAt_succ] at rooted
    obtain ⟨layout, laid, rest⟩ := Base.bind_ok_iff.mp rooted
    obtain ⟨chunks, made, -⟩ := Base.bind_ok_iff.mp rest
    -- Each child that the layout reads has a root one level down, so the claim descends.
    have descend : ∀ {slots : List (Option (Desc × Value))}, layout.leaves = .nested slots →
        ∀ {child inner}, some (child, inner) ∈ slots → Fits child inner →
        CommitmentSized child inner := fun nested _ _ member childFits => by
      obtain ⟨_, childRooted⟩ := layoutChunksAt_children made nested member
      exact commitmentSized_of_hashTreeRootAt childFits childRooted
    cases fitted with
    | bool => exact .bool _
    | uint => exact .uint _ _
    | byteVector => exact .byteVector _ _
    | bitVector => exact .bitVector _ _
    | @byteList limit data within =>
      cases word : lengthWord data.size with
      | error => simp [merkleLayout, Nat.not_lt.mpr within, word, bind, Except.bind] at laid
      | ok => exact .byteList (lengthWord_eq_ok.mp word).1
    | @bitList limit data within =>
      cases word : lengthWord data.size with
      | error => simp [merkleLayout, Nat.not_lt.mpr within, word, bind, Except.bind] at laid
      | ok => exact .bitList (lengthWord_eq_ok.mp word).1
    | @progressiveBitList limit data within =>
      cases word : lengthWord data.size with
      | error =>
        simp [merkleLayout, boundCheck_of_withinBound limit _ within, word, bind,
          Except.bind] at laid
      | ok => exact .progressiveBitList (lengthWord_eq_ok.mp word).1
    | @vector element length elements count each =>
      refine .vector fun value member => ?_
      by_cases basic : element.isBasic
      · exact commitmentSized_of_basic basic (each value member)
      · simp [merkleLayout, count, sequenceLayout, basic, pure, Except.pure] at laid
        subst laid
        exact descend rfl (List.mem_map.mpr ⟨value, member, rfl⟩) (each value member)
    | @list element limit elements within each =>
      cases word : lengthWord elements.length with
      | error => simp [merkleLayout, Nat.not_lt.mpr within, word, bind, Except.bind] at laid
      | ok =>
        refine .list (lengthWord_eq_ok.mp word).1 fun value member => ?_
        by_cases basic : element.isBasic
        · exact commitmentSized_of_basic basic (each value member)
        · simp [merkleLayout, Nat.not_lt.mpr within, word, sequenceLayout, basic, bind,
            Except.bind, pure, Except.pure] at laid
          subst laid
          exact descend rfl (List.mem_map.mpr ⟨value, member, rfl⟩) (each value member)
    | @progressiveList element limit elements within each =>
      cases word : lengthWord elements.length with
      | error =>
        simp [merkleLayout, boundCheck_of_withinBound limit _ within, word, bind,
          Except.bind] at laid
      | ok =>
        refine .progressiveList (lengthWord_eq_ok.mp word).1 fun value member => ?_
        by_cases basic : element.isBasic
        · exact commitmentSized_of_basic basic (each value member)
        · simp [merkleLayout, boundCheck_of_withinBound limit _ within, word, sequenceLayout,
            basic, bind, Except.bind, pure, Except.pure] at laid
          subst laid
          exact descend rfl (List.mem_map.mpr ⟨value, member, rfl⟩) (each value member)
    | @container names fields values paired each =>
      simp [merkleLayout, paired, pure, Except.pure] at laid
      subst laid
      exact .container fun pair member =>
        descend rfl (List.mem_map.mpr ⟨pair, member, rfl⟩) (each pair member)
    | @progressiveContainer active names fields values paired each =>
      cases placed : layoutSlots active fields values with
      | error => simp [merkleLayout, placed, bind, Except.bind] at laid
      | ok slots =>
        cases word : activeFieldsWord active with
        | error => simp [merkleLayout, placed, word, bind, Except.bind] at laid
        | ok =>
          simp [merkleLayout, placed, word, bind, Except.bind, pure, Except.pure] at laid
          subst laid
          refine .progressiveContainer fun pair member => ?_
          simp only [layoutSlots] at placed
          split at placed
          · cases placed
          split at placed
          · cases placed
          have inside : some pair ∈ slots := by
            have := (placeSlots_fields placed).symm ▸ member
            obtain ⟨slot, slotMember, same⟩ := List.mem_filterMap.mp this
            cases slot with
            | none => cases same
            | some found => cases same; exact slotMember
          exact descend rfl inside (each pair member)
    | @compatibleUnion selectors options selector option data bounded named inner =>
      cases word : selectorWord selector with
      | error => simp [merkleLayout, named, word, bind, Except.bind] at laid
      | ok =>
        simp [merkleLayout, named, word, bind, Except.bind, pure, Except.pure] at laid
        subst laid
        exact .compatibleUnion named (descend rfl (List.mem_singleton.mpr rfl) inner)

/-- An admissible value with a root has every count below 2^256. -/
theorem commitmentSized_of_hashTreeRoot {shape : Desc} {value : Value} {root : Bytes}
    (fitted : Fits shape value) (rooted : hashTreeRoot shape value = .ok root) :
    CommitmentSized shape value :=
  commitmentSized_of_hashTreeRootAt fitted (budget := shape.nesting) rooted

/-- Every admissible value of a well-formed type whose counts fit has a 32-byte SSZ root. -/
theorem hashTreeRoot_total (shape : Desc) (value : Value)
    (sound : shape.wellFormed = .ok ()) (fitted : Fits shape value)
    (sized : CommitmentSized shape value) :
    ∃ root, hashTreeRoot shape value = .ok root ∧ root.size = bytesPerChunk :=
  hashTreeRootAt_total shape.nesting shape value (Nat.le_refl _) sound fitted sized

end EthLib.Serialization.Ssz
