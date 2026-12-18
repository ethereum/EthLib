module

public import EthLib.Serialization.Proofs.Ssz.Codec.Admits
public import EthLib.Serialization.Proofs.Ssz.Codec.NodeWidths
public import EthLib.Serialization.Proofs.Ssz.Codec.RootDomain
public import EthLib.Serialization.Proofs.Ssz.Type.Equality

/-!
Replacing nested values by their roots leaves the outer root unchanged.

The spec calls the result a summary of the original value.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A byte string exactly one node wide packs into that one node. -/
private theorem packBytes_chunk {data : Bytes} (width : data.size = bytesPerChunk) :
    packBytes data = #[data] := by
  have size : (packBytes data).size = 1 := by simp [width, bytesPerChunk]
  apply Array.ext
  · simp [size]
  · intro position inside _
    obtain rfl : position = 0 := by omega
    -- Two nodes are equal when the arrays that hold their bytes are.
    apply ByteArray.ext
    apply Array.ext
    · simp [packBytes_chunk_size _ _ (by omega : 0 < _), width]
    · intro byte inner _
      rw [ByteArray.size_data, packBytes_chunk_size _ _ (by omega)] at inner
      simpa [ByteArray.getElem_eq_getElem_data] using
        packBytes_get data 0 byte (by omega) inner (by omega)

/-- A complete node held as a fixed byte array is its own root. -/
theorem hashTreeRoot_chunk {data : Bytes} (width : data.size = bytesPerChunk) :
    hashTreeRoot (.byteVector bytesPerChunk) (.bytes data) = .ok data := by
  have flat : depthFor 1 = 0 := depthFor_pow 0
  simp only [hashTreeRoot_eq_nesting, Desc.nesting, hashTreeRootAt_succ, merkleLayout, width,
    bne_self_eq_false, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, pure, Except.pure,
    MerkleLayout.packing, packBytes_chunk width, layoutChunksAt_eq, Leaves.count]
  simp only [merkleizeBoundedUnchecked_eq, flat, subtreeAt_eq, padded, Array.size_singleton,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- The root one leaf position contributes, a gap counting as a zero node. -/
private def slotRoot : Option (Desc × Value) → Except Err Bytes
  | none => .ok zeroChunk
  | some (shape, value) => hashTreeRoot shape value

/-- Two lists mapped to the same results give the same traversal. -/
private theorem mapM_of_map {α β : Type} {f : α → Except Err Bytes} {g : β → Except Err Bytes} :
    ∀ {left : List α} {right : List β}, left.map f = right.map g → left.mapM f = right.mapM g
  | [], [], _ => rfl
  | [], _ :: _, same | _ :: _, [], same => by simp at same
  | _ :: _, _ :: _, same => by
    simp only [List.map_cons, List.cons.injEq] at same
    simp [List.mapM_cons, same.1, mapM_of_map same.2]

/-- Nested leaves give the same nodes at any budget deep enough for them. -/
private theorem chunks_nested {budget : Nat} {slots : List (Option (Desc × Value))}
    {limit : Option Nat} {mixin : Option Bytes}
    (enough : ∀ shape value, some (shape, value) ∈ slots → shape.nesting ≤ budget) :
    layoutChunksAt budget { leaves := .nested slots, limit, mixin }
      = (do let chunks ← slots.mapM slotRoot; return chunks.toArray) := by
  simp only [layoutChunksAt_eq, Leaves.count, Option.getD_none, Nat.sub_zero, List.drop_zero,
    List.take_length]
  congr 1
  apply mapM_of_map
  apply List.map_congr_left
  intro slot member
  rcases slot with _ | ⟨shape, value⟩
  · rfl
  · exact hashTreeRootAt_eq_hashTreeRoot _ _ _ (enough _ _ member)

/-- A root spends one level of its budget on the layout at the top. -/
private theorem hashTreeRoot_step {shape : Desc} :
    hashTreeRoot shape = hashTreeRootAt (shape.nesting - 1 + 1) shape := by
  rw [Nat.sub_add_cancel shape.nesting_pos]
  rfl

/-- A layout that fails makes the root fail the same way. -/
private theorem hashTreeRoot_refused {shape : Desc} {value : Value} {fault : Err}
    (failed : merkleLayout shape value = .error fault) :
    hashTreeRoot shape value = .error fault := by
  simp [hashTreeRoot_step, hashTreeRootAt_succ, failed, Bind.bind, Except.bind]

/-- Two nested layouts with the same tree shape and the same leaf roots give the same root. -/
private theorem hashTreeRoot_slots {left right : Desc} {first second : Value}
    {leftSlots rightSlots : List (Option (Desc × Value))}
    {limit : Option Nat} {mixin : Option Bytes}
    (leftLaid : merkleLayout left first = .ok { leaves := .nested leftSlots, limit, mixin })
    (rightLaid : merkleLayout right second = .ok { leaves := .nested rightSlots, limit, mixin })
    (same : leftSlots.map slotRoot = rightSlots.map slotRoot) :
    hashTreeRoot left first = hashTreeRoot right second := by
  have below {shape value} {slots} {layoutLimit layoutMixin}
      (laid : merkleLayout shape value = .ok ⟨.nested slots, layoutLimit, layoutMixin⟩) :
      layoutChunksAt (shape.nesting - 1) ⟨.nested slots, layoutLimit, layoutMixin⟩
        = (do let chunks ← slots.mapM slotRoot; return chunks.toArray) :=
    chunks_nested fun child inner member => by
      have := merkleLayout_child_nesting _ _ _ laid slots rfl child inner member
      omega
  rw [hashTreeRoot_step, hashTreeRoot_step]
  simp only [hashTreeRootAt_succ, leftLaid, rightLaid, below leftLaid, below rightLaid,
    mapM_of_map same, Bind.bind, Except.bind]

/-- A nested layout whose leaves fail to root makes the root fail the same way. -/
private theorem hashTreeRoot_slots_refused {shape : Desc} {value : Value}
    {slots : List (Option (Desc × Value))} {limit : Option Nat} {mixin : Option Bytes}
    {fault : Err} (laid : merkleLayout shape value = .ok { leaves := .nested slots, limit, mixin })
    (failed : slots.mapM slotRoot = .error fault) :
    hashTreeRoot shape value = .error fault := by
  have below : layoutChunksAt (shape.nesting - 1) ⟨.nested slots, limit, mixin⟩
      = (do let chunks ← slots.mapM slotRoot; return chunks.toArray) :=
    chunks_nested fun child inner member => by
      have := merkleLayout_child_nesting _ _ _ laid slots rfl child inner member
      omega
  rw [hashTreeRoot_step]
  simp only [hashTreeRootAt_succ, laid, below, failed, Bind.bind, Except.bind]

/-- Fields that fail to root, in order, make their leaf positions fail the same way. -/
private theorem placeSlots_mapM_refused {fault : Err} :
    ∀ {active : List Bool} {pairs : List (Desc × Value)} {slots},
      placeSlots active pairs = .ok slots →
      pairs.mapM (fun pair => hashTreeRoot pair.1 pair.2) = .error fault →
      slots.mapM slotRoot = .error fault
  | [], [], _, _, failed => by simp [pure, Except.pure] at failed
  | [], _ :: _, _, placed, _ => by simp [placeSlots] at placed
  | false :: active, pairs, _, placed, failed => by
    cases rest : placeSlots active pairs with
    | error => simp [placeSlots, rest, Bind.bind, Except.bind] at placed
    | ok tail =>
      simp only [placeSlots, rest, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at placed
      subst placed
      simp [List.mapM_cons, slotRoot, placeSlots_mapM_refused rest failed, Bind.bind,
        Except.bind]
  | true :: active, pair :: pairs, _, placed, failed => by
    cases rest : placeSlots active pairs with
    | error => simp [placeSlots, rest, Bind.bind, Except.bind] at placed
    | ok tail =>
      simp only [placeSlots, rest, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at placed
      subst placed
      cases first : hashTreeRoot pair.1 pair.2 with
      | error =>
        simp only [List.mapM_cons, first, Bind.bind, Except.bind] at failed
        simp [List.mapM_cons, slotRoot, first, failed, Bind.bind, Except.bind]
      | ok root =>
        cases others : pairs.mapM (fun pair => hashTreeRoot pair.1 pair.2) with
        | ok => simp [List.mapM_cons, first, others, Bind.bind, Except.bind, pure,
            Except.pure] at failed
        | error =>
          simp only [List.mapM_cons, first, others, Bind.bind, Except.bind,
            Except.error.injEq] at failed
          subst failed
          simp [List.mapM_cons, slotRoot, first, placeSlots_mapM_refused rest others, Bind.bind,
            Except.bind]
  | true :: _, [], _, placed, _ => by simp [placeSlots] at placed

/-- A field that fails to root makes the container's root fail the same way. -/
theorem hashTreeRoot_container_refused {names : List String} {fields : List Desc}
    {values : List Value} {fault : Err} (paired : fields.length = values.length)
    (failed : (fields.zip values).mapM (fun field => hashTreeRoot field.1 field.2)
      = .error fault) :
    hashTreeRoot (.container names fields) (.seq values) = .error fault := by
  apply hashTreeRoot_slots_refused (slots := (fields.zip values).map some)
    (limit := some fields.length) (mixin := none)
    (by simp [merkleLayout, paired, MerkleLayout.nesting, pure, Except.pure])
  simpa [List.mapM_map, Function.comp_def, slotRoot] using failed

/-- A field that fails to root makes the progressive container's root fail the same way. -/
theorem hashTreeRoot_progressiveContainer_refused {active : List Bool} {names : List String}
    {fields : List Desc} {values : List Value} {fault : Err}
    (paired : fields.length = values.length) (counted : active.countP id = fields.length)
    (narrow : active.length ≤ bitsPerChunk)
    (failed : (fields.zip values).mapM (fun field => hashTreeRoot field.1 field.2)
      = .error fault) :
    hashTreeRoot (.progressiveContainer active names fields) (.seq values) = .error fault := by
  obtain ⟨slots, placed⟩ := placeSlots_exists active (fields.zip values)
    (by simp [counted, paired])
  apply hashTreeRoot_slots_refused (slots := slots) (limit := none)
    (mixin := some (packBits active.toArray bytesPerChunk))
    (by simp [merkleLayout, layoutSlots, paired, counted, placed,
      activeFieldsWord_of_length_le narrow, MerkleLayout.nesting, Bind.bind, Except.bind, pure,
      Except.pure])
  exact placeSlots_mapM_refused placed failed

/-- Placing fields with the same roots gives leaf positions with the same roots. -/
private theorem placeSlots_congr :
    ∀ (active : List Bool) {left right : List (Desc × Value)} {slots},
      left.map (fun pair => slotRoot (some pair)) = right.map (fun pair => slotRoot (some pair)) →
      placeSlots active left = .ok slots →
      ∃ others, placeSlots active right = .ok others ∧ slots.map slotRoot = others.map slotRoot
  | [], [], [], _, _, placed => ⟨[], rfl, by simp_all [placeSlots]⟩
  | [], _ :: _, _, _, _, placed => by simp [placeSlots] at placed
  | [], [], _ :: _, _, same, _ => by simp at same
  | false :: active, left, _, _, same, placed => by
    cases rest : placeSlots active left with
    | error => simp [placeSlots, rest, Bind.bind, Except.bind] at placed
    | ok tail =>
      obtain ⟨others, placedRight, roots⟩ := placeSlots_congr active same rest
      simp only [placeSlots, rest, placedRight, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at placed ⊢
      simp_all [← placed, slotRoot]
  | true :: active, _ :: left, _ :: _, _, same, placed => by
    simp only [List.map_cons, List.cons.injEq] at same
    cases rest : placeSlots active left with
    | error => simp [placeSlots, rest, Bind.bind, Except.bind] at placed
    | ok tail =>
      obtain ⟨others, placedRight, roots⟩ := placeSlots_congr active same.2 rest
      simp only [placeSlots, rest, placedRight, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at placed ⊢
      simp_all [← placed, slotRoot]
  | true :: _, [], _, _, _, placed => by simp [placeSlots] at placed
  | true :: _, _ :: _, [], _, same, _ => by simp at same

/-- Setting one entry of each of two lists sets the one entry of the list they zip to. -/
private theorem zip_set {α β : Type} :
    ∀ (left : List α) (right : List β) (position : Nat) (a : α) (b : β),
      (left.set position a).zip (right.set position b)
        = (left.zip right).set position (a, b)
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | _ :: _, _ :: _, 0, _, _ => by simp
  | _ :: leftRest, _ :: rightRest, position + 1, a, b => by
    simp [zip_set leftRest rightRest position a b]

/-- Replacing one entry by another with the same image leaves the image unchanged. -/
private theorem map_set_same {α β : Type} {f : α → β} {entries : List α} {position : Nat}
    {original replacement : α} (held : entries[position]? = some original)
    (agree : f replacement = f original) :
    (entries.set position replacement).map f = entries.map f := by
  apply List.ext_getElem?
  grind

/-- Replacing a field by one with the same root leaves the struct root unchanged. -/
theorem hashTreeRoot_container_congr {names : List String} {fields : List Desc}
    -- Fix the values, a position, the old and new field types and values, and a root.
    {values : List Value} {position : Nat} {nested replacement : Desc} {held replaced : Value}
    {root : Bytes}
    -- There are as many values as fields.
    (paired : fields.length = values.length)
    -- The field at `position` has type `nested`.
    (declared : fields[position]? = some nested)
    -- The value at `position` is `held`.
    (carried : values[position]? = some held)
    -- The old field value has root `root`.
    (rooted : hashTreeRoot nested held = .ok root)
    -- The new field value has the same root `root`.
    (same : hashTreeRoot replacement replaced = .ok root) :
    -- The struct with the new field at `position` has the root of the original struct.
    hashTreeRoot (.container names (fields.set position replacement))
        (.seq (values.set position replaced))
      = hashTreeRoot (.container names fields) (.seq values) := by
  apply hashTreeRoot_slots (limit := some fields.length) (mixin := none)
    (leftSlots := ((fields.set position replacement).zip (values.set position replaced)).map some)
    (rightSlots := (fields.zip values).map some)
    (by simp [merkleLayout, paired, MerkleLayout.nesting, pure, Except.pure])
    (by simp [merkleLayout, paired, MerkleLayout.nesting, pure, Except.pure])
  rw [zip_set, List.map_set]
  exact map_set_same (original := some (nested, held))
    (by simp [List.getElem?_zip_eq_some, declared, carried]) (by simp [slotRoot, rooted, same])

/-- A field replaced by its own root gives the same struct root. -/
theorem hashTreeRoot_summary {names : List String} {fields : List Desc} {values : List Value}
    -- Fix a position, the type and value of the field there, and a root.
    {position : Nat} {nested : Desc} {held : Value} {root : Bytes}
    -- There are as many values as fields.
    (paired : fields.length = values.length)
    -- The field at `position` has type `nested`.
    (declared : fields[position]? = some nested)
    -- The value at `position` is `held`.
    (carried : values[position]? = some held)
    -- The field value has root `root`.
    (rooted : hashTreeRoot nested held = .ok root) :
    -- With the field replaced by its root, the struct keeps its root, whichever a party holds.
    hashTreeRoot (.container names (fields.set position (.byteVector bytesPerChunk)))
        (.seq (values.set position (.bytes root)))
      = hashTreeRoot (.container names fields) (.seq values) :=
  -- So proofs inside the field verify against either value; deeper summaries replace inside first.
  hashTreeRoot_container_congr paired declared carried rooted
    (hashTreeRoot_chunk (hashTreeRoot_size _ _ _ rooted))

/-- Placing fields fails only when the layout and the fields disagree. -/
private theorem placeSlots_refused {fault : Err} :
    ∀ {active : List Bool} {fields : List (Desc × Value)},
      placeSlots active fields = .error fault → fault = .badDeclaration
  | [], [], failed => by simp [placeSlots] at failed
  | false :: active, fields, failed | true :: active, _ :: fields, failed => by
    cases rest : placeSlots active fields <;>
      simp_all [placeSlots, Bind.bind, Except.bind, pure, Except.pure]
    exact placeSlots_refused rest
  | [], _ :: _, failed | true :: _, [], failed => by simpa [placeSlots] using failed.symm

/-- Replacing a field of a progressive struct by one with the same root leaves its root unchanged. -/
theorem hashTreeRoot_progressiveContainer_congr {active : List Bool} {names : List String}
    -- Fix field types and values, a position, old and new field types and values, and a root.
    {fields : List Desc} {values : List Value} {position : Nat} {nested replacement : Desc}
    {held replaced : Value} {root : Bytes}
    -- There are as many values as fields.
    (paired : fields.length = values.length)
    -- The field at `position` has type `nested`.
    (declared : fields[position]? = some nested)
    -- The value at `position` is `held`.
    (carried : values[position]? = some held)
    -- The old field value has root `root`.
    (rooted : hashTreeRoot nested held = .ok root)
    -- The new field value has the same root `root`.
    (same : hashTreeRoot replacement replaced = .ok root) :
    -- The progressive struct with the new field at `position` keeps its root.
    hashTreeRoot (.progressiveContainer active names (fields.set position replacement))
        (.seq (values.set position replaced))
      = hashTreeRoot (.progressiveContainer active names fields) (.seq values) := by
  have roots : ((fields.set position replacement).zip (values.set position replaced)).map
      (fun pair => slotRoot (some pair)) = (fields.zip values).map (fun pair => slotRoot (some pair)) := by
    rw [zip_set]
    exact map_set_same (original := (nested, held))
      (by simp [List.getElem?_zip_eq_some, declared, carried]) (by simp [slotRoot, rooted, same])
  by_cases counted : active.countP id = fields.length
  · cases placed : placeSlots active (fields.zip values) with
    | ok slots =>
      obtain ⟨others, placedLeft, agree⟩ := placeSlots_congr active roots.symm placed
      cases word : activeFieldsWord active with
      | ok mixed =>
        exact hashTreeRoot_slots (leftSlots := others) (rightSlots := slots) (limit := none)
          (mixin := some mixed)
          (by simp [merkleLayout, layoutSlots, paired, counted, placedLeft, word,
            MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure])
          (by simp [merkleLayout, layoutSlots, paired, counted, placed, word,
            MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]) agree.symm
      | error fault =>
        -- A layout too wide for its word is refused on both sides alike.
        rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
        all_goals simp [merkleLayout, layoutSlots, paired, counted, placed, placedLeft, word,
          Bind.bind, Except.bind]
    | error fault =>
      cases placedLeft : placeSlots active
          ((fields.set position replacement).zip (values.set position replaced)) with
      | ok others =>
        obtain ⟨_, refused, _⟩ := placeSlots_congr active roots placedLeft
        simp [placed] at refused
      | error other =>
        rw [hashTreeRoot_refused (fault := other), hashTreeRoot_refused (fault := fault),
          placeSlots_refused placed, placeSlots_refused placedLeft]
        all_goals simp [merkleLayout, layoutSlots, paired, counted, placed, placedLeft,
          Bind.bind, Except.bind]
  · rw [hashTreeRoot_refused (fault := .layoutFieldCount (active.countP id) fields.length),
      hashTreeRoot_refused (fault := .layoutFieldCount (active.countP id) fields.length)]
    all_goals simp [merkleLayout, layoutSlots, paired, paired ▸ counted, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]

/-- Fields rooted one by one give leaves with the same roots as those roots held as nodes. -/
private theorem summary_fields :
    ∀ {fields : List (Desc × Value)} {roots : List Bytes},
      fields.mapM (fun field => hashTreeRoot field.1 field.2) = .ok roots →
      (roots.map fun root => (Desc.byteVector bytesPerChunk, Value.bytes root)).map
          (fun field => slotRoot (some field))
        = fields.map (fun field => slotRoot (some field)) ∧
      roots.length = fields.length
  | [], roots, rooted => by
    simp_all [pure, Except.pure]
  | field :: fields, roots, rooted => by
    cases first : hashTreeRoot field.1 field.2 with
    | error => simp [first, Bind.bind, Except.bind] at rooted
    | ok root =>
      cases rest : fields.mapM (fun field => hashTreeRoot field.1 field.2) with
      | error => simp [first, rest, Bind.bind, Except.bind] at rooted
      | ok tail =>
        simp only [List.mapM_cons, first, rest, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at rooted
        subst rooted
        have := summary_fields rest
        simp_all [slotRoot, hashTreeRoot_chunk (hashTreeRoot_size _ _ _ first)]

/--
A container has the root of the container of its field roots.

Each field is declared there as one 32-byte node, which holds that field's root.
-/
theorem hashTreeRoot_container_roots {names : List String} {fields : List Desc}
    {values : List Value} {roots : List Bytes} (paired : fields.length = values.length)
    (rooted : (fields.zip values).mapM (fun field => hashTreeRoot field.1 field.2) = .ok roots) :
    hashTreeRoot (.container names (roots.map fun _ => .byteVector bytesPerChunk))
        (.seq (roots.map .bytes))
      = hashTreeRoot (.container names fields) (.seq values) := by
  obtain ⟨same, counted⟩ := summary_fields rooted
  rw [List.length_zip, paired, Nat.min_self] at counted
  apply hashTreeRoot_slots (limit := some fields.length) (mixin := none)
    (leftSlots := ((roots.map fun _ => Desc.byteVector bytesPerChunk).zip
      (roots.map Value.bytes)).map some)
    (rightSlots := (fields.zip values).map some)
    (by simp [merkleLayout, counted, paired, MerkleLayout.nesting, pure, Except.pure])
    (by simp [merkleLayout, paired, MerkleLayout.nesting, pure, Except.pure])
  simpa [List.zip_map', List.map_map, Function.comp_def] using same

/--
A progressive container has the root of the progressive container of its field roots.

Each field is declared there as one 32-byte node, which holds that field's root.
-/
theorem hashTreeRoot_progressiveContainer_roots {active : List Bool} {names : List String}
    {fields : List Desc} {values : List Value} {roots : List Bytes}
    (paired : fields.length = values.length)
    (rooted : (fields.zip values).mapM (fun field => hashTreeRoot field.1 field.2) = .ok roots) :
    hashTreeRoot (.progressiveContainer active names (roots.map fun _ => .byteVector bytesPerChunk))
        (.seq (roots.map .bytes))
      = hashTreeRoot (.progressiveContainer active names fields) (.seq values) := by
  obtain ⟨same, counted⟩ := summary_fields rooted
  rw [List.length_zip, paired, Nat.min_self] at counted
  have leaves : ((roots.map fun _ => Desc.byteVector bytesPerChunk).zip
      (roots.map Value.bytes)).map (fun field => slotRoot (some field))
      = (fields.zip values).map (fun field => slotRoot (some field)) := by
    simpa [List.zip_map', List.map_map, Function.comp_def] using same
  by_cases fitted : active.countP id = fields.length
  · cases placed : placeSlots active (fields.zip values) with
    | ok slots =>
      obtain ⟨others, placedLeft, agree⟩ := placeSlots_congr active leaves.symm placed
      cases word : activeFieldsWord active with
      | ok mixed =>
        exact hashTreeRoot_slots (leftSlots := others) (rightSlots := slots) (limit := none)
          (mixin := some mixed)
          (by simp [merkleLayout, layoutSlots, counted, paired, fitted, placedLeft, word,
            MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure])
          (by simp [merkleLayout, layoutSlots, paired, fitted, placed, word,
            MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure]) agree.symm
      | error fault =>
        -- A layout too wide for its word is refused on both sides alike.
        rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
        all_goals simp [merkleLayout, layoutSlots, counted, paired, fitted, placed, placedLeft,
          word, Bind.bind, Except.bind]
    | error fault =>
      cases placedLeft : placeSlots active ((roots.map fun _ => Desc.byteVector bytesPerChunk).zip
          (roots.map Value.bytes)) with
      | ok others =>
        obtain ⟨_, refused, _⟩ := placeSlots_congr active leaves placedLeft
        simp [placed] at refused
      | error other =>
        rw [hashTreeRoot_refused (fault := other), hashTreeRoot_refused (fault := fault),
          placeSlots_refused placed, placeSlots_refused placedLeft]
        all_goals simp [merkleLayout, layoutSlots, counted, paired, fitted, placed, placedLeft,
          Bind.bind, Except.bind]
  · rw [hashTreeRoot_refused (fault := .layoutFieldCount (active.countP id) fields.length),
      hashTreeRoot_refused (fault := .layoutFieldCount (active.countP id) fields.length)]
    all_goals simp [merkleLayout, layoutSlots, counted, paired, paired ▸ fitted, Bind.bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Replacing the payload of a union by one with the same root leaves its root unchanged. -/
theorem hashTreeRoot_union_congr {selectors : List Nat} {options : List Desc}
    -- Fix a selector, its option position, the old and new payload types and values, and a root.
    {selector slot : Nat} {nested replacement : Desc} {held replaced : Value} {root : Bytes}
    -- The selector first appears in the list of selectors at position `slot`.
    (indexed : selectors.idxOf? selector = some slot)
    -- The payload is read against the option its selector names, of type `nested`.
    (declared : options[slot]? = some nested)
    -- The old payload has root `root`.
    (rooted : hashTreeRoot nested held = .ok root)
    -- The new payload has the same root `root`.
    (same : hashTreeRoot replacement replaced = .ok root) :
    -- With the new type in that option's place and the new payload, the union keeps its root.
    hashTreeRoot (.compatibleUnion selectors (options.set slot replacement))
        (.union selector replaced)
      = hashTreeRoot (.compatibleUnion selectors options) (.union selector held) := by
  have chosen := lookupOption_of_position indexed declared
  have swapped := lookupOption_of_position (options := options.set slot replacement) indexed
    (child := replacement) (by simp [(List.getElem?_eq_some_iff.mp declared).1])
  cases word : selectorWord selector with
  | ok mixed =>
    exact hashTreeRoot_slots (leftSlots := [some (replacement, replaced)])
      (rightSlots := [some (nested, held)]) (limit := some 1) (mixin := some mixed)
      (by simp [merkleLayout, swapped, word, MerkleLayout.nesting, Bind.bind, Except.bind, pure,
        Except.pure])
      (by simp [merkleLayout, chosen, word, MerkleLayout.nesting, Bind.bind, Except.bind, pure,
        Except.pure])
      (by simp [slotRoot, rooted, same])
  | error fault =>
    rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
    all_goals simp [merkleLayout, chosen, swapped, word, Bind.bind, Except.bind]

/-- Elements rooted one by one give leaves with the same roots as those roots held as nodes. -/
private theorem summary_slots {element : Desc} :
    ∀ {values : List Value} {roots : List Bytes}, values.mapM (hashTreeRoot element) = .ok roots →
      ((roots.map Value.bytes).map fun value => some (.byteVector bytesPerChunk, value)).map slotRoot
        = (values.map fun value => some (element, value)).map slotRoot ∧
      (roots.map Value.bytes).length = values.length
  | [], roots, rooted => by
    simp_all [pure, Except.pure]
  | value :: values, roots, rooted => by
    cases first : hashTreeRoot element value with
    | error => simp [first, Bind.bind, Except.bind] at rooted
    | ok root =>
      cases rest : values.mapM (hashTreeRoot element) with
      | error => simp [first, rest, Bind.bind, Except.bind] at rooted
      | ok tail =>
        simp only [List.mapM_cons, first, rest, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at rooted
        subst rooted
        have := summary_slots rest
        simp_all [slotRoot, hashTreeRoot_chunk (hashTreeRoot_size _ _ _ first)]

/-- A vector of composite elements has the root of the vector of their roots. -/
theorem hashTreeRoot_vector_summary {element : Desc} {length : Nat} {values : List Value}
    {roots : List Bytes} (composite : element.isBasic = false)
    (rooted : values.mapM (hashTreeRoot element) = .ok roots) :
    hashTreeRoot (.vector (.byteVector bytesPerChunk) length) (.seq (roots.map Value.bytes))
      = hashTreeRoot (.vector element length) (.seq values) := by
  obtain ⟨same, counted⟩ := summary_slots rooted
  by_cases sized : values.length = length
  · exact hashTreeRoot_slots (limit := some length) (mixin := none)
      (by simp [merkleLayout, sequenceLayout, counted, sized, Desc.isBasic, MerkleLayout.nesting,
        pure, Except.pure])
      (by simp [merkleLayout, sequenceLayout, composite, sized, MerkleLayout.nesting,
        pure, Except.pure]) same
  · rw [hashTreeRoot_refused (fault := .scope length values.length),
      hashTreeRoot_refused (fault := .scope length values.length)]
    all_goals simp [merkleLayout, counted, sized, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]

/-- A list of composite elements has the root of the list of their roots. -/
theorem hashTreeRoot_list_summary {element : Desc} {limit : Nat} {values : List Value}
    {roots : List Bytes} (composite : element.isBasic = false)
    (rooted : values.mapM (hashTreeRoot element) = .ok roots) :
    hashTreeRoot (.list (.byteVector bytesPerChunk) limit) (.seq (roots.map Value.bytes))
      = hashTreeRoot (.list element limit) (.seq values) := by
  obtain ⟨same, counted⟩ := summary_slots rooted
  by_cases fits : values.length ≤ limit
  · cases word : lengthWord values.length with
    | ok mixed =>
      exact hashTreeRoot_slots (limit := some limit) (mixin := some mixed)
        (by simp [merkleLayout, sequenceLayout, counted, fits, word, Desc.isBasic,
          MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure])
        (by simp [merkleLayout, sequenceLayout, composite, fits, word, MerkleLayout.nesting,
          Bind.bind, Except.bind, pure, Except.pure]) same
    | error fault =>
      -- A count too large for its word is refused on both sides alike.
      rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
      all_goals simp [merkleLayout, counted, Nat.not_lt.mpr fits, word, Bind.bind, Except.bind]
  · rw [hashTreeRoot_refused (fault := .overLimit limit values.length),
      hashTreeRoot_refused (fault := .overLimit limit values.length)]
    all_goals simp [merkleLayout, counted, Nat.lt_of_not_le fits, Bind.bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw]

/-- A progressive list of composite elements has the root of the progressive list of their roots. -/
theorem hashTreeRoot_progressiveList_summary {element : Desc} {limit : Option Nat}
    {values : List Value} {roots : List Bytes} (composite : element.isBasic = false)
    (rooted : values.mapM (hashTreeRoot element) = .ok roots) :
    hashTreeRoot (.progressiveList (.byteVector bytesPerChunk) limit) (.seq (roots.map Value.bytes))
      = hashTreeRoot (.progressiveList element limit) (.seq values) := by
  obtain ⟨same, counted⟩ := summary_slots rooted
  cases checked : boundCheck limit values.length with
  | ok _ =>
    cases word : lengthWord values.length with
    | ok mixed =>
      exact hashTreeRoot_slots (limit := none) (mixin := some mixed)
        (by simp [merkleLayout, sequenceLayout, counted, checked, word, Desc.isBasic,
          MerkleLayout.nesting, Bind.bind, Except.bind, pure, Except.pure])
        (by simp [merkleLayout, sequenceLayout, composite, checked, word, MerkleLayout.nesting,
          Bind.bind, Except.bind, pure, Except.pure])
        same
    | error fault =>
      -- A count too large for its word is refused on both sides alike.
      rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
      all_goals simp [merkleLayout, counted, checked, word, Bind.bind, Except.bind]
  | error fault =>
    rw [hashTreeRoot_refused (fault := fault), hashTreeRoot_refused (fault := fault)]
    all_goals simp [merkleLayout, counted, checked, Bind.bind, Except.bind]

end EthLib.Serialization.Ssz
