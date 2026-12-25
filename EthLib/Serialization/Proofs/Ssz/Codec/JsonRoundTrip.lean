module

public import EthLib.Serialization.Proofs.Ssz.Codec.Loops
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-! A JSON document written for a value reads back as that value, at every shape. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

open Lean
open EthLib.Base.Json (getObjVal?_mkObj getObjVal?_mkObj_of_not_mem)

/-- Whether the mapping reads back every value of a shape that it writes. -/
def Rewrites (shape : Desc) : Prop :=
  ∀ (spelling : Spelling) (value : Value) (document : Json),
    Fits shape value → jsonOf shape spelling value = .ok document →
    valueOf shape spelling document = .ok value

/-- One byte on the front of a run gives one value on the front of the elements. -/
theorem byteElements_cons (byte : UInt8) (data : Bytes) :
    byteElements (⟨#[byte]⟩ ++ data) = .uint byte.toNat :: byteElements data := by
  simp [byteElements, ByteArray.data_append]

/-- A run of one-byte values is recovered from the bytes it wrote. -/
theorem byteElements_byteRun : ∀ (values : List Value) (data : Bytes),
    byteRun values = .ok data → byteElements data = values
  | [], data, wrote => by
    simp only [byteRun_nil, Except.ok.injEq] at wrote
    subst wrote
    rfl
  | .uint n :: rest, data, wrote => by
    -- A small value writes one byte, and that byte reads back as the same value.
    cases run : byteRun rest <;> by_cases wide : 256 ≤ n <;>
      simp [byteRun_uint, run, wide, Bind.bind, Except.bind, pure, Except.pure] at wrote
    subst wrote
    rw [byteElements_cons, byteElements_byteRun rest _ run]
    simp
    omega
  | .bool _ :: _, _, wrote | .bytes _ :: _, _, wrote | .bits _ :: _, _, wrote
  | .seq _ :: _, _, wrote | .union _ _ :: _, _, wrote => by simp [byteRun, byteRunFrom] at wrote

/-- Each entry of a sequence document reads back as the element it was written from. -/
theorem valueOfEntries_jsonOfEach (element : Desc) (spelling : Spelling)
    -- A document written for a value of the element type reads back as that value.
    (back : ∀ (value : Value) (document : Json), Fits element value →
      jsonOf element spelling value = .ok document →
        valueOf element spelling document = .ok value) :
    -- Take any elements and documents.
    ∀ (values : List Value) (documents : List Json),
      -- Each element fits the element type.
      (∀ value ∈ values, Fits element value) →
      -- Writing the elements one by one gives the documents.
      jsonOfEach element spelling values = .ok documents →
      -- Reading the documents one by one gives the elements back.
      valueOfEntries element spelling documents = .ok values
  | [], documents, _, wrote => by simp_all [jsonOfEach, valueOfEntries]
  | value :: rest, documents, fitted, wrote => by
    rw [jsonOfEach] at wrote
    cases head : jsonOf element spelling value <;> cases tail : jsonOfEach element spelling rest <;>
      simp [head, tail, Bind.bind, Except.bind, pure, Except.pure] at wrote
    subst wrote
    rw [valueOfEntries, back value _ (fitted value (by simp)) head,
      valueOfEntries_jsonOfEach element spelling back rest _
        (fun v member => fitted v (by simp [member])) tail]
    rfl

/-- Two lists that hold an entry at one position hold their pair there once zipped. -/
theorem zip_getElem? {α β : Type} :
    ∀ (left : List α) (right : List β) (offset : Nat) (a : α) (b : β),
      left[offset]? = some a → right[offset]? = some b →
      (left.zip right)[offset]? = some (a, b) := by
  -- Both lists hold an entry there, so the zipped list holds their pair.
  intros
  simp_all [List.getElem?_zip_eq_some]

/-- The part written under one name is read back under that name. -/
theorem getObjVal?_zip {names : List String} {parts : List Json} (distinct : names.Nodup)
    {offset : Nat} {name : String} {part : Json}
    (named : names[offset]? = some name) (held : parts[offset]? = some part) :
    (Json.mkObj (names.zip parts)).getObjVal? name = .ok part :=
  getObjVal?_mkObj (Base.pairwise_zip_of_pairwise distinct parts)
    (List.mem_of_getElem? (zip_getElem? names parts offset name part named held))

/-- Each field of a struct reads back as the value it was written from. -/
theorem valueOfFields_jsonOfFields (names : List String) (document : Json) (spelling : Spelling) :
    -- Take any fields, values, documents and first position.
    ∀ (fields : List Desc) (values : List Value) (documents : List Json) (position : Nat),
      -- The mapping reads back every value it writes at the type of each field.
      (∀ pair ∈ fields.zip values, Rewrites pair.1) →
      -- Each value fits the type of its field.
      (∀ pair ∈ fields.zip values, Fits pair.1 pair.2) →
      -- Writing the fields from `position` gives the documents.
      jsonOfFields fields spelling position values = .ok documents →
      -- The object holds each document under the name at its position.
      (∀ (offset : Nat) (part : Json), documents[offset]? = some part →
        document.getObjVal? (names.getD (position + offset) "") = .ok part) →
      -- Reading the fields from `position` gives the values back.
      valueOfFields fields names spelling position document = .ok values
  | [], [], documents, _, _, _, wrote, _ => by simp_all [jsonOfFields, valueOfFields]
  | [], _ :: _, _, _, _, _, wrote, _ | _ :: _, [], _, _, _, _, wrote, _ => by
    simp [jsonOfFields] at wrote
  | field :: fields, value :: values, documents, position, rewrites, fitted, wrote, reads => by
    -- The last hypothesis gives what the object holds, so only the recursion is proved here.
    rw [jsonOfFields] at wrote
    cases head : jsonOf field (spelling.part position) value <;>
      cases tail : jsonOfFields fields spelling (position + 1) values <;>
      simp [head, tail, Bind.bind, Except.bind, pure, Except.pure] at wrote
    subst wrote
    rename_i first others
    have here : document.getObjVal? (names.getD position "") = .ok first := by
      simpa using reads 0 first (by simp)
    have inner : valueOf field (spelling.part position) first = .ok value :=
      rewrites (field, value) (by simp) (spelling.part position) value first
        (fitted (field, value) (by simp)) head
    have shorter : valueOfFields fields names spelling (position + 1) document = .ok values :=
      valueOfFields_jsonOfFields names document spelling fields values others (position + 1)
        (fun pair member => rewrites pair (by simp [member]))
        (fun pair member => fitted pair (by simp [member])) tail
        (fun offset part held => by
          simpa [Nat.add_assoc, Nat.add_comm 1 offset] using
            reads (offset + 1) part (by simpa using held))
    rw [valueOfFields]
    -- The equation keeps the `let` of the name as a `have`, so `dsimp only` substitutes it.
    dsimp only
    rw [here]
    simp only [Except.toOption, Bind.bind, Except.bind, pure, Except.pure, inner, shorter]

/-- The option a selector names is the one the reader walks to. -/
theorem valueOfOption_found (spelling : Spelling) (payload : Json) (option : Desc)
    (value : Value) :
    -- Take any selectors, options, first position, selector and slot.
    ∀ (selectors : List Nat) (options : List Desc) (start selector slot : Nat),
      -- The selector first appears at position `slot` among the selectors.
      selectors.findIdx? (· == selector) = some slot →
      -- The selector names `option`.
      lookupOption selectors options selector = .ok option →
      -- The payload reads as `value` under the spelling at position `start + slot`.
      valueOf option (spelling.part (start + slot)) payload = .ok value →
      -- The reader of the options gives the union of the selector and `value`.
      valueOfOption selectors options spelling start selector payload
        = .ok (.union selector value)
  | [], _, _, _, _, found, _, _ => by simp at found
  | _ :: _, [], _, _, _, _, named, _ => by simp [lookupOption_cons_nil] at named
  | chosen :: selectors, first :: options, start, selector, slot, found, named, inner => by
    rw [lookupOption_cons] at named
    by_cases here : chosen == selector
    · rw [ite_eq_left here] at named
      simp only [Except.ok.injEq] at named
      subst named
      have zero : slot = 0 := by
        rw [List.findIdx?_cons, ite_eq_left (by simpa using here)] at found
        simpa using found.symm
      rw [valueOfOption, ite_eq_left here]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [show start + slot = start from by omega] at inner
      rw [inner]
    · rw [ite_eq_right here] at named
      obtain ⟨earlier, place, split⟩ : ∃ earlier, selectors.findIdx? (· == selector) = some earlier
          ∧ slot = earlier + 1 := by
        rw [List.findIdx?_cons, ite_eq_right (by simpa using here)] at found
        obtain ⟨earlier, place, plus⟩ := Option.map_eq_some_iff.mp found
        exact ⟨earlier, place, by omega⟩
      rw [valueOfOption, ite_eq_right here]
      refine valueOfOption_found spelling payload option value selectors options
        (start + 1) selector earlier place named ?_
      rw [show start + 1 + earlier = start + slot from by omega]
      exact inner

/-- A sequence document reads back as the elements it was written from. -/
theorem valueOfSequence_jsonOfSequence (element : Desc) (spelling : Spelling)
    (back : Rewrites element) (elements : List Value) (document : Json)
    (fitted : ∀ value ∈ elements, Fits element value)
    (wrote : jsonOfSequence element spelling elements = .ok document) :
    valueOfSequence element spelling document = .ok elements := by
  rw [jsonOfSequence] at wrote
  by_cases alias? : (spelling.isByte && element.isOneByte) = true
  · rw [ite_eq_left alias?] at wrote
    cases run : byteRun elements <;> simp [run, Bind.bind, Except.bind, pure, Except.pure] at wrote
    subst wrote
    rw [valueOfSequence, ite_eq_left alias?]
    simp [collectionHex, ofHex_toHex, byteElements_byteRun elements _ run,
      Bind.bind, Except.bind, pure, Except.pure]
    simp
  · rw [ite_eq_right alias?] at wrote
    cases each : jsonOfEach element spelling elements <;>
      simp [each, Bind.bind, Except.bind, pure, Except.pure] at wrote
    subst wrote
    rw [valueOfSequence, ite_eq_right alias?]
    simpa using valueOfEntries_jsonOfEach element spelling (fun v d => back spelling v d)
      elements _ fitted each

/-- A struct writes one document per value it holds. -/
theorem jsonOfFields_length (spelling : Spelling) :
    ∀ (fields : List Desc) (values : List Value) (position : Nat) (documents : List Json),
      jsonOfFields fields spelling position values = .ok documents →
      documents.length = values.length
  | [], [], _, documents, wrote => by simp_all [jsonOfFields]
  | [], _ :: _, _, _, wrote | _ :: _, [], _, _, wrote => by simp [jsonOfFields] at wrote
  | field :: fields, value :: values, position, documents, wrote => by
    rw [jsonOfFields] at wrote
    cases head : jsonOf field (spelling.part position) value <;>
      cases tail : jsonOfFields fields spelling (position + 1) values <;>
      simp [head, tail, Bind.bind, Except.bind, pure, Except.pure] at wrote
    simp [← wrote, jsonOfFields_length spelling fields values (position + 1) _ tail]

/-- A written struct carries no name it did not declare. -/
theorem find?_undeclared (names : List String) (documents : List Json) :
    (objectNames (Json.mkObj (names.zip documents))).find?
      (fun name => !names.contains name) = none := by
  rw [List.find?_eq_none]
  intro name member declared
  obtain ⟨pair, member, named⟩ := List.mem_map.mp (objectNames_mkObj member)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at declared
  exact declared (named ▸ (List.of_mem_zip member).1)

/-- A struct object reads back as the values it was written from. -/
theorem valueOfFields_object {names : List String} {fields : List Desc} {values : List Value}
    {spelling : Spelling} {documents : List Json}
    -- No name appears twice.
    (distinct : names.Nodup)
    -- There are as many names as fields.
    (counted : names.length = fields.length)
    -- There are as many values as fields.
    (paired : fields.length = values.length)
    -- The mapping reads back every value it writes at the type of each field.
    (rewrites : ∀ pair ∈ fields.zip values, Rewrites pair.1)
    -- Each value fits the type of its field.
    (fitted : ∀ pair ∈ fields.zip values, Fits pair.1 pair.2)
    -- Writing the fields from the first position gives the documents.
    (wrote : jsonOfFields fields spelling 0 values = .ok documents) :
    -- The object of the names and documents reads back as the values.
    valueOfFields fields names spelling 0 (Json.mkObj (names.zip documents)) = .ok values := by
  refine valueOfFields_jsonOfFields names _ spelling fields values documents 0
    rewrites fitted wrote ?_
  intro offset part held
  have inside : offset < names.length := by
    have := (List.getElem?_eq_some_iff.mp held).1
    have := jsonOfFields_length spelling fields values 0 documents wrote
    omega
  have named : names[offset]? = some (names.getD offset "") := by
    simp [List.getElem?_eq_getElem inside, List.getD]
  simpa using getObjVal?_zip distinct named held

/-- A selector that names an option is found at a position among the selectors. -/
theorem findIdx?_of_lookupOption {selectors : List Nat} {options : List Desc} {selector : Nat}
    {option : Desc} (named : lookupOption selectors options selector = .ok option) :
    ∃ slot, selectors.findIdx? (· == selector) = some slot := by
  cases place : selectors.findIdx? (· == selector) with
  | some slot => exact ⟨slot, rfl⟩
  | none =>
    rw [List.findIdx?_eq_none_iff] at place
    exact absurd (place selector (lookupOption_selector _ _ _ _ named)) (by simp)

/-- The names of a two-member object come out in the order of `compare`, whatever the values. -/
private theorem keys_ofList_pair {a b : String} (x y : Json) (lt : compare b a = .lt) :
    (Std.TreeMap.Raw.ofList [(a, x), (b, y)] (cmp := compare)).keys = [b, a] := by
  have wf : (Std.TreeMap.Raw.ofList [(a, x), (b, y)] (cmp := compare)).WF :=
    Std.TreeMap.Raw.WF.ofList
  have gt : compare a b = .gt := Std.OrientedCmp.gt_of_lt lt
  have ne : a ≠ b := fun same => by subst same; simp [Std.ReflCmp.compare_self] at gt
  have size := Std.TreeMap.Raw.length_keys wf
  rw [Std.TreeMap.Raw.size_ofList (by simpa using ne)] at size
  have mem : ∀ k, k ∈ (Std.TreeMap.Raw.ofList [(a, x), (b, y)] (cmp := compare)).keys ↔
      k = a ∨ k = b := by
    intro k; rw [Std.TreeMap.Raw.mem_keys wf, Std.TreeMap.Raw.mem_ofList]; simp
  have ordered := Std.TreeMap.Raw.ordered_keys wf
  revert size mem ordered
  generalize (Std.TreeMap.Raw.ofList [(a, x), (b, y)] (cmp := compare)).keys = keys
  intro size mem ordered
  match keys, size with
  | [c, d], _ =>
    have hc := (mem c).mp (by simp)
    have hd := (mem d).mp (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true] at ordered
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all [Std.ReflCmp.compare_self]

/-- A union object reads back as the value it was written from, under its own selector. -/
theorem valueOf_union {selectors : List Nat} {options : List Desc} {spelling : Spelling}
    {selector : Nat} {option : Desc} {data : Value} {payload : Json}
    -- The selector names `option`.
    (named : lookupOption selectors options selector = .ok option)
    -- The mapping reads back every value it writes at the type `option`.
    (back : Rewrites option)
    -- The data fits the type `option`.
    (fitted : Fits option data)
    -- The data is written as `payload`, under the spelling at the position of the selector.
    (wrote : jsonOf option (spelling.part ((selectors.findIdx? (· == selector)).getD 0)) data
      = .ok payload) :
    -- The object with the selector in decimal and the payload reads back as the union value.
    valueOf (.compatibleUnion selectors options) spelling
        (Json.mkObj [("selector", decimalJson selector), ("data", payload)])
      = .ok (.union selector data) := by
  obtain ⟨slot, place⟩ := findIdx?_of_lookupOption named
  rw [place] at wrote
  have names : objectNames (Json.mkObj [("selector", decimalJson selector), ("data", payload)])
      = ["data", "selector"] := by
    rw [Base.Toolchain.Json.mkObj_eq]
    simpa [objectNames] using
      keys_ofList_pair (decimalJson selector) payload (by decide)
  have carried : (Json.mkObj
      [("selector", decimalJson selector), ("data", payload)]).getObjVal? "data"
      = .ok payload := getObjVal?_mkObj (by simp) (by simp)
  have tagged :
      (Json.mkObj [("selector", decimalJson selector), ("data", payload)]).getObjVal? "selector"
      = .ok (decimalJson selector) := getObjVal?_mkObj (by simp) (by simp)
  have inner : valueOf option (spelling.part (0 + slot)) payload = .ok data :=
    back _ data payload fitted (by simpa using wrote)
  rw [Base.Toolchain.Json.mkObj_eq, valueOf]
  simp only [Base.Toolchain.Json.mkObj_eq] at names tagged carried
  simp only [names, List.isEmpty_cons, Bool.false_eq_true, ite_false, tagged, carried,
    Except.toOption, Bind.bind, Except.bind, readNat_decimalJson]
  exact valueOfOption_found spelling payload option data selectors options 0 selector slot
    place named inner

/-- What the reader checks and reads on a struct object, shared by both struct shapes. -/
theorem valueOf_struct {names : List String} {fields : List Desc} {values : List Value}
    {spelling : Spelling} {documents : List Json}
    -- The mapping reads back every value it writes at the type of each field.
    (rewrites : ∀ field ∈ fields, Rewrites field)
    -- No name appears twice.
    (distinct : names.Nodup)
    -- There are as many names as fields.
    (counted : names.length = fields.length)
    -- There are as many values as fields.
    (paired : fields.length = values.length)
    -- Each value fits the type of its field.
    (fitted : ∀ pair ∈ fields.zip values, Fits pair.1 pair.2)
    -- Writing the fields from the first position gives the documents.
    (wrote : jsonOfFields fields spelling 0 values = .ok documents) :
    -- The object of the names and documents carries no name outside `names`.
    (objectNames (Json.mkObj (names.zip documents))).find?
        (fun name => !names.contains name) = none
      -- The object reads back as the values.
      ∧ valueOfFields fields names spelling 0 (Json.mkObj (names.zip documents)) = .ok values :=
  ⟨find?_undeclared names documents,
    valueOfFields_object distinct counted paired
      (fun pair member => rewrites pair.1 (List.of_mem_zip member).1) fitted wrote⟩

/--
A document the mapping wrote for a value of a real type reads back as that value.

Every shape of the universe is covered, with nothing left to check first.
-/
theorem valueOf_jsonOf : ∀ (shape : Desc), shape.wellFormed = .ok () → Rewrites shape := by
  intro shape
  induction shape using Desc.rec
    (motive_2 := fun fields => Desc.allWellFormed fields = .ok () →
      ∀ field ∈ fields, Rewrites field) with
  | bool =>
    intro _ _ _ _ fitted wrote
    cases fitted
    exact valueOf_jsonOf_bool wrote
  | uint width =>
    intro _ _ _ _ fitted wrote
    cases fitted with
    | uint bound => exact valueOf_jsonOf_uint bound wrote
  | byteVector length =>
    intro _ _ _ _ fitted wrote
    cases fitted with
    | byteVector exact => exact valueOf_jsonOf_byteVector exact wrote
  | byteList limit =>
    intro _ _ _ _ fitted wrote
    cases fitted with
    | byteList within => exact valueOf_jsonOf_byteList within wrote
  | bitVector length =>
    intro sound _ _ _ fitted wrote
    cases fitted with
    | bitVector exact =>
      subst exact
      exact valueOf_jsonOf_bitVector sound (.bitVector rfl) wrote
  | bitList limit =>
    intro sound _ _ _ fitted wrote
    cases fitted with
    | bitList within => exact valueOf_jsonOf_bitList within sound (.bitList within) wrote
  | progressiveBitList limit =>
    intro sound _ _ _ fitted wrote
    cases fitted with
    | progressiveBitList within =>
      exact valueOf_jsonOf_progressiveBitList within sound (.progressiveBitList within) wrote
  | vector element length ih =>
    intro sound spelling _ document fitted wrote
    cases fitted with
    | vector count each =>
      rw [jsonOf, ite_eq_left (by simp [count])] at wrote
      rw [valueOf, valueOfSequence_jsonOfSequence element _ (ih (wellFormed_vector sound)) _
        document each wrote]
      simp [count, Bind.bind, Except.bind]
      rfl
  | list element limit ih =>
    intro sound spelling _ document fitted wrote
    cases fitted with
    | list within each =>
      rw [jsonOf, ite_eq_left within] at wrote
      rw [valueOf, valueOfSequence_jsonOfSequence element _ (ih (wellFormed_list sound)) _
        document each wrote]
      simp [Nat.not_lt.mpr within, Bind.bind, Except.bind]
      rfl
  | progressiveList element limit ih =>
    intro sound spelling _ document fitted wrote
    cases fitted with
    | progressiveList within each =>
      rw [jsonOf] at wrote
      simp only [boundCheck_of_withinBound limit _ within, Bind.bind, Except.bind] at wrote
      rw [valueOf, valueOfSequence_jsonOfSequence element _ (ih (wellFormed_progressiveList sound))
        _ document each wrote]
      cases limit with
      | none => simp [Bind.bind, Except.bind]; rfl
      | some bound =>
        simp only [withinBound, decide_eq_true_eq] at within
        simp [Nat.not_lt.mpr within, Bind.bind, Except.bind]
        rfl
  | container names fields ih =>
    intro sound spelling value document fitted wrote
    cases fitted with
    | @container _ _ values paired each =>
      obtain ⟨counted, once⟩ := wellFormed_container_names sound
      rw [jsonOf] at wrote
      cases parts : jsonOfFields fields spelling 0 values <;>
        simp only [parts, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          reduceCtorEq] at wrote
      subst wrote
      obtain ⟨undeclared, read⟩ := valueOf_struct (ih (wellFormed_container sound))
        once counted paired each parts
      rw [Base.Toolchain.Json.mkObj_eq, valueOf]
      simp only [Base.Toolchain.Json.mkObj_eq] at undeclared read
      simp only [undeclared, read, Bind.bind, Except.bind]
      rfl
  | progressiveContainer active names fields ih =>
    intro sound spelling value document fitted wrote
    cases fitted with
    | @progressiveContainer _ _ _ values paired each =>
      obtain ⟨counted, once⟩ := wellFormed_progressiveContainer_names sound
      rw [jsonOf] at wrote
      cases parts : jsonOfFields fields spelling 0 values <;>
        simp only [parts, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          reduceCtorEq] at wrote
      subst wrote
      obtain ⟨undeclared, read⟩ := valueOf_struct (ih (wellFormed_progressiveContainer sound))
        once counted paired each parts
      rw [Base.Toolchain.Json.mkObj_eq, valueOf]
      simp only [Base.Toolchain.Json.mkObj_eq] at undeclared read
      simp only [undeclared, read, Bind.bind, Except.bind]
      rfl
  | compatibleUnion selectors options ih =>
    intro sound spelling value document fitted wrote
    cases fitted with
    | @compatibleUnion _ _ selector option data bounded named inner =>
      rw [jsonOf, named] at wrote
      cases payload : jsonOf option
          (spelling.part ((selectors.findIdx? (· == selector)).getD 0)) data <;>
        simp only [payload, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          reduceCtorEq] at wrote
      subst wrote
      exact valueOf_union named (ih (wellFormed_union sound) _ (lookupOption_mem _ _ _ _ named))
        inner payload
  | nil =>
    rename_i _ field member
    simp at member
  | cons field fields ih ihRest =>
    rename_i sound target member
    rcases List.mem_cons.mp member with here | later
    · subst target
      exact ih (allWellFormed_mem _ sound field List.mem_cons_self)
    · exact ihRest (allWellFormed_tail sound) target later

end EthLib.Serialization.Ssz
