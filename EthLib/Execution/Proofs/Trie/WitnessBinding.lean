module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Trie.WitnessRebuild
public import EthLib.Execution.Proofs.Trie.Witness
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Nodup

/-!
# Soundness of updates from a trie witness
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- An absent slot has no keys. An occupied slot holds the built node or its child reference. -/
def Represents (hash : ByteArray → Hash32) (obj : List (List Nibble × ByteArray)) (level : Nat) :
    Option Child → Prop
  | none => obj = []
  | some (.node n) => patricialize hash obj level = .ok (some n)
  | some (.held item) => ∃ n, patricialize hash obj level = .ok (some n) ∧
      encodeInternalNode hash (some n) = .ok item

/-- Representation fixes occupancy, the encoded child, and the node itself for a decoded child. -/
theorem represents_iff (hash : ByteArray → Hash32) (obj : List (List Nibble × ByteArray))
    (level : Nat) (child : Option Child) :
    Represents hash obj level child ↔
      (child = none ↔ obj = []) ∧ ∃ built,
        patricialize hash obj level = .ok built ∧
        (match child with
         | none => .ok (.bytes .empty)
         | some c => encodeChild hash c) = (encodeInternalNode hash built).mapError .rlp ∧
        ∀ n, child = some (.node n) → built = some n := by
  constructor
  · intro h
    cases child with
    | none =>
      change obj = [] at h
      have hnil := patricialize_nil hash level
      have hocc : (none : Option Child) = none ↔ obj = [] := ⟨fun _ => h, fun _ => rfl⟩
      refine ⟨hocc, none, ?_, ?_, ?_⟩
      · simpa [h] using hnil
      · rfl
      · intro n hnode
        cases hnode
    | some child =>
      cases child with
      | held item =>
        change ∃ n, patricialize hash obj level = .ok (some n) ∧
          encodeInternalNode hash (some n) = .ok item at h
        rcases h with ⟨node, hbuilt, hencode⟩
        obtain ⟨_, hmem⟩ := exists_mem_of_patricialize_some hbuilt
        refine ⟨?_, some node, hbuilt, ?_, ?_⟩
        · simp [List.ne_nil_of_mem hmem]
        · simp [encodeChild, hencode, Except.mapError]
        · intro other hnode
          cases hnode
      | node node =>
        change patricialize hash obj level = .ok (some node) at h
        obtain ⟨_, hmem⟩ := exists_mem_of_patricialize_some h
        refine ⟨?_, some node, h, ?_, ?_⟩
        · simp [List.ne_nil_of_mem hmem]
        · rfl
        · intro other hnode
          cases hnode
          rfl
  · rintro ⟨hocc, built, hbuilt, hencode, hnode⟩
    cases child with
    | none =>
      exact hocc.mp rfl
    | some child =>
      cases child with
      | held item =>
        change (some (.held item) : Option Child) = none ↔ obj = [] at hocc
        have hobj : obj ≠ [] := by
          intro hobj
          have hnone : (some (.held item) : Option Child) = none := hocc.mpr hobj
          cases hnone
        cases hbuilt' : built with
        | none =>
          have hb := built_of_patricialize hash hbuilt
          rw [hbuilt'] at hb
          cases hb with
          | none hobj' => exact (hobj hobj').elim
        | some node =>
          refine ⟨node, ?_, ?_⟩
          · simpa [hbuilt'] using hbuilt
          · have hencode0 := hencode
            simp only [encodeChild] at hencode0
            have hencode' :
                (encodeInternalNode hash (some node)).mapError WitnessError.rlp = .ok item := by
              simpa [hbuilt'] using hencode0.symm
            exact mapError_ok_iff.mp hencode'
      | node node =>
        change patricialize hash obj level = .ok (some node)
        have hbuiltNode := hnode node rfl
        simpa [hbuiltNode] using hbuilt

/-- The canonical preimage of a hash held in this slot belongs to the original trie. -/
def HeldHashInTrie (hash : ByteArray → Hash32) (trie : Trie)
    (obj : List (List Nibble × ByteArray)) (level : Nat) (child : Option Child) : Prop :=
  ∀ n encoded, patricialize hash obj level = .ok (some n) →
    encode (unencoded (some n)) = .ok encoded →
    child = some (.held (.bytes ⟨(hash encoded).toArray⟩)) → encoded ∈ trieNodes hash trie

/-- The cross search finds two distinct encodings with one hash in the honest and read sets. -/
def WitnessCrossCollision (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
    (nodes : List ByteArray) : Prop :=
  ∃ pair, findCrossCollision hash (trieNodes hash trie) ((readSet hash r nodes).map Prod.snd) =
    some pair ∧ IsCollision hash pair

/-- A node that `patricialize` builds decodes from its unencoded item. -/
theorem decodeNode_unencoded_of_patricialize (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat} {node : InternalNode}
    (h : patricialize hash obj level = .ok (some node)) :
    decodeNode (unencoded (some node)) = .ok node := by
  cases built_of_patricialize hash h with
  | leaf => exact decodeNode_leaf _ _
  | extension _ _ _ hseg _ _ _ => exact decodeNode_extension hseg _
  | branch => exact decodeNode_branch _ _

set_option linter.unusedSimpArgs false in
/-- A successful read of a held reference gives the canonical node or a cross collision. -/
theorem readChild_sound (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
    (nodes : List ByteArray) {obj : List (List Nibble × ByteArray)} {level : Nat}
    {slot : Option Item} {actual : Option InternalNode}
    (hrep : Represents hash obj level (slot.map Child.held))
    (hheld : HeldHashInTrie hash trie obj level (slot.map Child.held))
    (hread : readChild (readSet hash r nodes) (.held (slot.getD (.bytes .empty))) = .ok actual) :
    patricialize hash obj level = .ok actual ∨ WitnessCrossCollision hash trie r nodes := by
  cases hfind : findCrossCollision hash (trieNodes hash trie)
      ((readSet hash r nodes).map Prod.snd) with
  | some pair =>
    exact .inr ⟨pair, hfind, findCrossCollision_valid hash hfind⟩
  | none =>
    have hcross := (findCrossCollision_eq_none_iff hash).mp hfind
    cases slot with
    | none =>
      change obj = [] at hrep
      have hnil := patricialize_nil hash level
      have hactual : actual = none := by
        have hread' :
            (Except.ok none : Except WitnessError (Option InternalNode)) = .ok actual := by
          simpa [readChild, readChildWith, lookupNode, Except.bind, Bind.bind, pure, Except.pure,
            Except.mapError] using hread
        exact (Except.ok.inj hread').symm
      rw [hactual]
      exact .inl (by simpa [hrep] using hnil)
    | some item =>
      change ∃ n, patricialize hash obj level = .ok (some n) ∧
        encodeInternalNode hash (some n) = .ok item at hrep
      rcases hrep with ⟨node, hbuilt, hencode⟩
      cases item with
      | list items =>
        cases hdecode : decodeNode (.list items) with
        | error error =>
          simp [readChild, readChildWith, lookupNode, hdecode, Except.bind, Bind.bind,
            Except.mapError] at hread
        | ok decoded =>
          have hactual : actual = decoded := by
            have hread' :
                (Except.ok (some decoded) : Except WitnessError (Option InternalNode)) =
                  .ok actual := by
              simpa [readChild, readChildWith, lookupNode, hdecode, Except.bind,
                Bind.bind, pure, Except.pure,
                Except.mapError]
                using hread
            exact (Except.ok.inj hread').symm
          rw [hactual]
          have hencoded := encode_of_encodeInternalNode hencode
          obtain ⟨encoded, hencodeBytes, hitem⟩ := hencoded
          by_cases hsize : encoded.size < 32
          · have hnode : (.list items : Item) = unencoded (some node) := by
              simpa [hsize] using hitem
            have hdecoded := decodeNode_unencoded_of_patricialize hash hbuilt
            rw [hnode] at hdecode
            have hdecodedEq : decoded = node := Except.ok.inj (hdecode.symm.trans hdecoded)
            exact .inl (by simpa [hdecodedEq] using hbuilt)
          ·
            have hbad : (.list items : Item) =
                .bytes ⟨(hash encoded).toArray⟩ := by
              have hitem' := hitem
              simp [hsize] at hitem'
            cases hbad
      | bytes data =>
        obtain ⟨encoded, hencodeBytes, hitem⟩ := encode_of_encodeInternalNode hencode
        by_cases hsize : encoded.size < 32
        ·
          have hbad : (.bytes data : Item) = unencoded (some node) := by
            simpa [hsize] using hitem
          rcases unencoded_shape (some node) with ⟨items, hitems⟩ | hitems
          · have hbad' : (.bytes data : Item) = .list items := hbad.trans hitems
            cases hbad'
          · exact (unencoded_some_ne_empty node hitems).elim
        ·
          have hitem' : data = ⟨(hash encoded).toArray⟩ := by
            have hitem'' : (.bytes data : Item) =
                .bytes ⟨(hash encoded).toArray⟩ := by simpa [hsize] using hitem
            exact Item.bytes.inj hitem''
          have hmem : encoded ∈ trieNodes hash trie := by
            apply hheld node encoded hbuilt hencodeBytes
            simp [hitem, hsize]
          have hdecode : decode encoded = .ok (unencoded (some node)) :=
            (decode_eq_ok_iff _ _).mpr hencodeBytes
          cases hlookup : lookupNode (readSet hash r nodes)
              (.bytes ⟨(hash encoded).toArray⟩) with
          | error error =>
            simp [readChild, readChildWith, hitem', hlookup, Except.bind, Bind.bind,
              Except.mapError] at hread
          | ok found =>
            have hlookup' := lookupNode_readSet_eq hash r nodes
              (trieNodes hash trie) (unencoded (some node)) hmem hcross hdecode hlookup
            have hactual : actual = node := by
              have hread' := hread
              simp only [readChild, readChildWith, hitem', Option.getD_some] at hread'
              rw [hlookup, hlookup'] at hread'
              simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure] at hread'
              have hdecoded := decodeNode_unencoded_of_patricialize hash hbuilt
              obtain ⟨items, hitems⟩ : ∃ items, unencoded (some node) = .list items := by
                cases node <;> simp [unencoded]
              rw [hitems] at hread' hdecoded
              simp only [hdecoded] at hread'
              exact (Except.ok.inj hread').symm
            exact .inl (by simpa [hactual] using hbuilt)

set_option linter.unusedSimpArgs false in
/-- Successful normalization of represented children gives their parent or a cross collision. -/
theorem normalize_represents (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
    (nodes : List ByteArray) {obj : List (List Nibble × ByteArray)} {level : Nat}
    (honest : Honest obj level) (children : Vector (Option Child) 16) {result : Option Child}
    (hchildren : ∀ i : Nibble, Represents hash (sub obj level i) (level + 1) children[i])
    (hsurvivor : endValue obj level = .empty → ∀ i : Nibble,
      (∀ j : Nibble, j ≠ i → children[j] = none) →
      HeldHashInTrie hash trie (sub obj level i) (level + 1) children[i])
    (hnormalize : normalize hash (readSet hash r nodes) children (endValue obj level) =
      .ok result) :
    Represents hash obj level result ∨ WitnessCrossCollision hash trie r nodes := by
  have hbuiltExists : ∀ i : Nibble, ∃ built,
      patricialize hash (sub obj level i) (level + 1) = .ok built ∧
      (match children[i] with
       | none => .ok (.bytes .empty)
       | some c => encodeChild hash c) =
        (encodeInternalNode hash built).mapError .rlp ∧
      ∀ n, children[i] = some (.node n) → built = some n := by
    intro i
    exact (represents_iff hash (sub obj level i) (level + 1) children[i]).mp
      (hchildren i) |>.2
  let built : Nibble → Option InternalNode := fun i => Classical.choose (hbuiltExists i)
  have hbuilt : ∀ i, patricialize hash (sub obj level i) (level + 1) = .ok (built i) := by
    intro i
    exact (Classical.choose_spec (hbuiltExists i)).1
  have hencode : ∀ i,
      (match children[i] with
       | none => .ok (.bytes .empty)
       | some c => encodeChild hash c) =
        (encodeInternalNode hash (built i)).mapError .rlp := by
    intro i
    exact (Classical.choose_spec (hbuiltExists i)).2.1
  have hnode : ∀ i, ∀ n, children[i] = some (.node n) → built i = some n := by
    intro i n hchild
    exact (Classical.choose_spec (hbuiltExists i)).2.2 n hchild
  let nodeVector : Vector (Option Child) 16 :=
    Vector.ofFn fun i => Option.map Child.node (built i)
  have hnormal := (normalize_patricialize hash (readSet hash r nodes) honest).1 built hbuilt
  have hnormal' : normalize hash (readSet hash r nodes) nodeVector (endValue obj level) =
      Except.mapError WitnessError.rlp
        ((patricialize hash obj level).map (fun x => Option.map Child.node x)) := by
    simpa [nodeVector] using hnormal
  have hoccupied : ∀ i : Nibble, children[i].isSome ↔ (built i).isSome := by
    intro i
    have hrep := (represents_iff hash (sub obj level i) (level + 1) children[i]).mp
      (hchildren i)
    constructor
    · intro hsome
      cases hchild : children[i] with
      | none => simp [hchild] at hsome
      | some child =>
        cases hb : built i with
        | none =>
          have hb' := hbuilt i
          rw [hb] at hb'
          have hbuiltNone := built_of_patricialize hash hb'
          cases hbuiltNone with
          | none hobj =>
            have : children[i] = none := hrep.1.mpr hobj
            simp [hchild] at this
        | some node => simp [hb]
    · intro hsome
      cases hb : built i with
      | none => simp [hb] at hsome
      | some node =>
        cases hchild : children[i] with
        | none =>
          have hsub := hrep.1.mp hchild
          have hb' := hbuilt i
          rw [hsub] at hb'
          rw [hb] at hb'
          have hnil := patricialize_nil hash (level + 1)
          have : (some node : Option InternalNode) = none := by
            exact Except.ok.inj (hb'.symm.trans hnil)
          cases this
        | some child => simp [hb, hchild]
  have hencode' : ∀ i : Nibble,
      (match children[i] with
       | none => (.ok (.bytes .empty) : Except WitnessError Item)
       | some c => encodeChild hash c) =
      (match Option.map Child.node (built i) with
       | none => (.ok (.bytes .empty) : Except WitnessError Item)
       | some c => encodeChild hash c) := by
    intro i
    cases hb : built i with
    | none =>
      have hchildNone : children[i] = none := by
        cases hchild' : children[i] with
        | none => rfl
        | some child =>
          have hsome := (hoccupied i).mp (by simp [hchild'])
          simp [hb] at hsome
      simp [hchildNone, hb, encodeInternalNode_none]
    | some node =>
      have hchild := hencode i
      simpa [hb, encodeChild] using hchild
  have hoccupiedA :
      (List.finRange 16).filter (fun i => children[i].isSome) =
        (List.finRange 16).filter (fun i => (built i).isSome) := by
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff]
    exact hoccupied i
  have hnodeOccupied :
      (List.finRange 16).filter (fun i => nodeVector[i].isSome) =
        (List.finRange 16).filter (fun i => (built i).isSome) := by
    apply List.filter_congr
    intro i hi
    simp only [nodeVector, Fin.getElem_fin, Vector.getElem_ofFn]
    cases hb : built i <;> simp [hb]
  have hencodeChildren : encodeChildren hash children = encodeChildren hash nodeVector := by
    unfold encodeChildren
    apply mapMVector_congr
    intro i hi
    have hencode := hencode' (i : Nibble)
    cases hchild : children[i] <;> rw [hchild] at hencode <;>
      simp only [nodeVector, Fin.getElem_fin, Vector.getElem_ofFn, hchild, Option.map_none,
        Option.map_some] <;> exact hencode
  have hparentRep : ∀ {res},
      ((patricialize hash obj level).map (fun x => x.map Child.node)).mapError WitnessError.rlp =
        (.ok res : Except WitnessError (Option Child)) → Represents hash obj level res := by
    intro res hparent
    cases hbuild : patricialize hash obj level with
    | error error =>
      simp [hbuild] at hparent
      cases hparent
    | ok builtNode =>
      rw [hbuild] at hparent
      simp only [Except.map, Except.mapError, Except.ok.injEq] at hparent
      cases hb : builtNode with
      | none =>
        have hbuiltNode := built_of_patricialize hash hbuild
        have hobj : obj = [] := by
          rw [hb] at hbuiltNode
          cases hbuiltNode with
          | none hobj => exact hobj
        rw [hb] at hparent
        simp at hparent
        cases hparent
        subst obj
        rfl
      | some node =>
        rw [hb] at hparent
        simp at hparent
        cases hparent
        change patricialize hash obj level = .ok (some node)
        rw [hb] at hbuild
        exact hbuild
  have hsame : normalize hash (readSet hash r nodes) nodeVector (endValue obj level) =
      normalize hash (readSet hash r nodes) children (endValue obj level) ∨
        WitnessCrossCollision hash trie r nodes := by
    unfold normalize normalizeWith
    rw [hnodeOccupied, ← hoccupiedA]
    cases hocc : (List.finRange 16).filter (fun i => children[i].isSome) with
    | nil =>
      simp [hocc]
    | cons i rest =>
      by_cases hrest : rest = []
      · subst rest
        by_cases hv : (endValue obj level).size = 0
        · have hv' : endValue obj level = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hv
          have honly : ∀ j : Nibble, j ≠ i → children[j] = none := by
            intro j hji
            cases hc : children[j] with
            | none => rfl
            | some child =>
              have hjmem : j ∈ (List.finRange 16).filter
                  (fun k => children[k].isSome) := by
                apply List.mem_filter.mpr
                constructor
                · simp
                · change children[j].isSome = true
                  have hc' : children[↑j] = some child := by simpa using hc
                  rw [hc']
                  rfl
              rw [hocc] at hjmem
              have hji' : j = i := by simpa using hjmem
              exact (hji hji').elim
          cases hchild : children[i] with
          | none =>
            have himem : i ∈ (List.finRange 16).filter
                (fun k => children[k].isSome) := by
              rw [hocc]
              simp
            have himem' : children[i].isSome = true := by
              exact (List.mem_filter.mp himem).2
            rw [hchild] at himem'
            simp at himem'
          | some child =>
            cases child with
            | node node =>
              have hb : built i = some node := hnode i node hchild
              simp [hocc, hv, hchild, hb, nodeVector]
            | held item =>
              have hrepChild : Represents hash (sub obj level i) (level + 1)
                  ((some item).map Child.held) := by
                simpa [hchild] using hchildren i
              have hheldChild : HeldHashInTrie hash trie (sub obj level i) (level + 1)
                  ((some item).map Child.held) := by
                simpa [hchild] using hsurvivor hv' i honly
              cases hread : readChild (readSet hash r nodes) (.held item) with
              | error error =>
                simp only [normalize, normalizeWith] at hnormalize
                rw [hocc] at hnormalize
                simp [hv', hchild, hread, Except.bind, Bind.bind] at hnormalize
              | ok actual =>
                have hread' : readChild (readSet hash r nodes)
                    (.held ((some item).getD (.bytes .empty))) = .ok actual := by
                  simpa using hread
                have hsound := readChild_sound hash trie r nodes hrepChild hheldChild hread'
                cases hsound with
                | inr hcollision => exact .inr hcollision
                | inl hpat =>
                  cases actual with
                  | none =>
                    simp only [normalize, normalizeWith] at hnormalize
                    rw [hocc] at hnormalize
                    simp [hv', hchild, hread, Except.bind, Bind.bind] at hnormalize
                  | some node =>
                    have hb : built i = some node := by
                      exact Except.ok.inj ((hbuilt i).symm.trans hpat)
                    simp only [nodeVector, Fin.getElem_fin, Vector.getElem_ofFn, hb,
                      Option.map_some, Option.getD_some, hchild]
                    simp only [hv']
                    simp only [hread]
                    simp [hb, nodeVector, readChildWith, Except.bind, Bind.bind,
                      pure, Except.pure]
        · simp [hocc, hv, hencodeChildren]
      · cases hcase : rest with
        | nil => exact (hrest hcase).elim
        | cons j tail =>
          rw [hencodeChildren]
          exact .inl rfl
  cases hsame with
  | inl hsame =>
    have hparent := hnormal'.symm.trans hsame
    exact .inl (hparentRep (hparent.trans hnormalize))
  | inr hcollision =>
    exact .inr hcollision

/-- Apply the writes with `setPairs`, using hex-prefix encoding.

The encoding is reversible for each path. -/
def applyPathWrites (obj writes : List (List Nibble × ByteArray)) :
    List (List Nibble × ByteArray) :=
  let pairs := (obj ++ writes).map fun (path, value) => (nibbleListToCompact path false, value)
  (setPairs pairs).filterMap fun (key, value) =>
    (compactToNibbleList key).toOption.map fun (path, _) => (path, value)

/-- Decode the compact path of an entry and keep its value. -/
private def decodePathPair (entry : ByteArray × ByteArray) : Option (List Nibble × ByteArray) :=
  (compactToNibbleList entry.1).toOption.map fun (path, _) => (path, entry.2)

set_option linter.unusedSimpArgs false in
/-- Decoding a compact path recovers the compact key and the value. -/
private theorem decodePathPair_spec {entry : ByteArray × ByteArray}
    {decoded : List Nibble × ByteArray}
    (hdecode : decodePathPair entry = some decoded) :
    ∃ isLeaf, entry.1 = nibbleListToCompact decoded.1 isLeaf ∧ entry.2 = decoded.2 := by
  unfold decodePathPair at hdecode
  cases hcompact : compactToNibbleList entry.1 with
  | error error =>
    rw [hcompact] at hdecode
    simp [Except.toOption] at hdecode
  | ok compact =>
    cases compact with
    | mk path isLeaf =>
      rw [hcompact] at hdecode
      simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdecode
      have hkey := nibbleListToCompact_of_compactToNibbleList hcompact
      cases hdecode
      exact ⟨isLeaf, hkey.symm, rfl⟩

/-- Compact decoding preserves distinct path keys. -/
private theorem decodePathPair_filterMap_nodup
    {pairs : List (ByteArray × ByteArray)} (pre : List Nibble)
    (hkeys : (pairs.map Prod.fst).Nodup)
    (hfalse : ∀ pair ∈ pairs, ∃ path, pair.1 = nibbleListToCompact path false ∧
      pre <+: path) :
    ((pairs.filterMap decodePathPair).map fun entry => entry.1.drop pre.length).Nodup := by
  induction pairs with
  | nil => simp
  | cons pair rest ih =>
    cases hdecode : decodePathPair pair with
    | none =>
      simp only [List.filterMap, hdecode]
      exact ih (List.nodup_cons.mp hkeys |>.2) (by
        intro other hother
        exact hfalse other (by simp [hother]))
    | some decoded =>
      simp only [List.filterMap, hdecode, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hkeys |>.2) (by
        intro other hother
        exact hfalse other (by simp [hother]))⟩
      intro hmem
      obtain ⟨otherOutput, hother, houtput⟩ := List.mem_map.mp hmem
      obtain ⟨other, hother, hotherDecode⟩ := List.mem_filterMap.mp hother
      obtain ⟨isLeaf, hpairKey, -⟩ := decodePathPair_spec hdecode
      obtain ⟨otherIsLeaf, hotherKey, -⟩ := decodePathPair_spec hotherDecode
      obtain ⟨path, hfalseKey, hpathPrefix⟩ := hfalse pair (by simp)
      obtain ⟨otherPath, hotherFalseKey, hotherPathPrefix⟩ :=
        hfalse other (by simp [hother])
      have hkey : pair.1 = other.1 := by
        have hdrop : decoded.1.drop pre.length = otherOutput.1.drop pre.length := by
          simpa using houtput.symm
        have hpath₁ : path = decoded.1 := by
          exact (nibbleListToCompact_injective (hpairKey.symm.trans hfalseKey)).1.symm
        have hpath₂ : otherPath = otherOutput.1 := by
          exact (nibbleListToCompact_injective (hotherKey.symm.trans hotherFalseKey)).1.symm
        have hpath : path = otherPath := by
          obtain ⟨rest, hpathEq⟩ := hpathPrefix
          obtain ⟨otherRest, hotherPathEq⟩ := hotherPathPrefix
          have hpathFull : path = pre ++ path.drop pre.length := by
            rw [← hpathEq, List.drop_append]
            simp
          have hotherPathFull : otherPath = pre ++ otherPath.drop pre.length := by
            rw [← hotherPathEq, List.drop_append]
            simp
          rw [hpathFull, hotherPathFull, hpath₁, hpath₂, hdrop]
        rw [hfalseKey, hotherFalseKey, hpath]
      apply (List.nodup_cons.mp hkeys).1
      exact List.mem_map.mpr ⟨other, hother, hkey.symm⟩

/-- A nonempty result of `trieGet` occurs in the data. -/
private theorem mem_of_trieGet_eq {data : List (ByteArray × ByteArray)} {key value : ByteArray}
    (hget : trieGet ⟨false, data⟩ key = value) (hvalue : value.size ≠ 0) :
    (key, value) ∈ data := by
  unfold trieGet at hget
  cases hfind : data.find? (fun (k, _) => sameBytes k key) with
  | none =>
    have hzero : value.size = 0 := by simpa [hfind] using hget.symm
    exact (hvalue hzero).elim
  | some entry =>
    have hkey : entry.1 = key := by
      have hpred := List.find?_some hfind
      exact (sameBytes_iff _ _).mp (by simpa using hpred)
    have hentry : entry.2 = value := by simpa [hfind] using hget
    have hmem := List.mem_of_find?_eq_some hfind
    rw [← hkey, ← hentry]
    exact hmem

/-- A key with a unique occurrence has its stored value in `trieGet`. -/
private theorem trieGet_eq_of_mem_of_nodup {data : List (ByteArray × ByteArray)}
    (hkeys : (data.map Prod.fst).Nodup) {entry : ByteArray × ByteArray} (hmem : entry ∈ data) :
    trieGet ⟨false, data⟩ entry.1 = entry.2 := by
  obtain ⟨key, value⟩ := entry
  induction data with
  | nil => cases hmem
  | cons first rest ih =>
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl hfirst =>
      cases hfirst
      unfold trieGet
      simp only [List.find?_cons]
      rw [(sameBytes_iff _ _).2 rfl]
      rfl
    | inr hrest =>
      have hfirst : first.1 ≠ key := by
        intro heq
        have hnodup := List.nodup_cons.mp hkeys
        apply hnodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨(key, value), hrest, rfl⟩
      have hsame : sameBytes first.1 key = false := by
        cases hvalue : sameBytes first.1 key with
        | false => rfl
        | true => exact (hfirst ((sameBytes_iff _ _).mp hvalue)).elim
      unfold trieGet
      rw [List.find?_cons]
      simp only [hsame]
      change trieGet ⟨false, rest⟩ key = value
      exact ih (List.nodup_cons.mp hkeys |>.2) hrest

/-- Filtering by a key predicate preserves the last matching pair. -/
private theorem reverseFind_filter_eq {pairs : List (ByteArray × ByteArray)}
    (predicate : ByteArray → Bool) {key : ByteArray} (hpredicate : predicate key = true) :
    (pairs.filter fun pair => predicate pair.1).reverse.find?
        (fun pair => pair.1 == key) =
      pairs.reverse.find? (fun pair => pair.1 == key) := by
  rw [← List.filter_reverse, List.find?_filter]
  apply List.find?_congr
  intro pair hpair
  by_cases hkey : pair.1 == key
  · have heq : pair.1 = key := beq_iff_eq.mp hkey
    simp [heq, hpredicate]
  · simp [hkey]

/-- A set pair comes from one of the input pairs without changing its fields. -/
private theorem setPairs_origin {pairs : List (ByteArray × ByteArray)}
    {entry : ByteArray × ByteArray} (hmem : entry ∈ setPairs pairs) :
    ∃ source, source ∈ pairs ∧ source.1 = entry.1 ∧ source.2 = entry.2 := by
  have hvalue := size_ne_zero_of_mem_setPairs hmem
  have hget := trieGet_eq_of_mem_of_nodup (nodup_keys_setPairs pairs) hmem
  rw [trieGet_setPairs] at hget
  cases hfind : pairs.reverse.find? (fun pair => pair.1 == entry.1) with
  | none =>
    have hzero : entry.2.size = 0 := by simpa [hfind] using hget.symm
    exact (hvalue hzero).elim
  | some source =>
    have hpred := List.find?_some hfind
    have hkey : source.1 = entry.1 := beq_iff_eq.mp (by simpa using hpred)
    have hvalue' : source.2 = entry.2 := by simpa [hfind] using hget
    exact ⟨source, List.mem_reverse.mp (List.mem_of_find?_eq_some hfind), hkey, hvalue'⟩

/-- A set pair is present exactly when its last input value is nonempty and equal. -/
private theorem setPairs_mem_iff_last {pairs : List (ByteArray × ByteArray)}
    {entry : ByteArray × ByteArray} :
    entry ∈ setPairs pairs ↔ entry.2.size ≠ 0 ∧
      ((pairs.reverse.find? (fun pair => pair.1 == entry.1)).map Prod.snd).getD
          .empty = entry.2 := by
  constructor
  · intro hmem
    refine ⟨size_ne_zero_of_mem_setPairs hmem, ?_⟩
    have hget := trieGet_eq_of_mem_of_nodup (nodup_keys_setPairs pairs) hmem
    rw [trieGet_setPairs] at hget
    exact hget
  · rintro ⟨hvalue, hlast⟩
    apply mem_of_trieGet_eq
    · calc
        trieGet ⟨false, setPairs pairs⟩ entry.1 =
            ((pairs.reverse.find? (fun pair => pair.1 == entry.1)).map Prod.snd).getD .empty :=
          trieGet_setPairs false pairs entry.1
        _ = entry.2 := hlast
    · exact hvalue

/-- Membership in a path update is determined by the last matching path. -/
private theorem mem_applyPathWrites_iff {obj writes : List (List Nibble × ByteArray)}
    {e : List Nibble × ByteArray} :
    e ∈ applyPathWrites obj writes ↔ e.2.size ≠ 0 ∧
      (obj ++ writes).reverse.find? (fun w => w.1 == e.1) = some e := by
  let enc := fun (w : List Nibble × ByteArray) => (nibbleListToCompact w.1 false, w.2)
  let pairs := (obj ++ writes).map enc
  have hm : e ∈ applyPathWrites obj writes ↔ enc e ∈ setPairs pairs := by
    change e ∈ (setPairs pairs).filterMap decodePathPair ↔ _
    rw [List.mem_filterMap]
    have hd (a : List Nibble × ByteArray) : decodePathPair (enc a) = some a := by
      simp [decodePathPair, enc, compactToNibbleList_nibbleListToCompact, Except.toOption]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨source, hs, hk, hv⟩ := setPairs_origin hp
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs
      obtain rfl := Prod.ext hk hv
      exact Option.some.inj ((hd w).symm.trans he) ▸ hp
    · exact fun hp => ⟨_, hp, hd e⟩
  have hpred : (fun p : ByteArray × ByteArray => p.1 == (enc e).1) ∘ enc =
      fun w => w.1 == e.1 := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, enc, beq_iff_eq]
    exact ⟨fun h => (nibbleListToCompact_injective h).1, fun h => by rw [h]⟩
  rw [hm, setPairs_mem_iff_last]
  simp only [pairs, ← List.map_reverse, List.find?_map, hpred]
  cases hf : (obj ++ writes).reverse.find? (fun w => w.1 == e.1) with
  | none =>
    simp only [enc, Option.map_none, Option.getD_none, reduceCtorEq, and_false, iff_false]
    rintro ⟨hne, hv⟩
    exact hne (by rw [← hv]; rfl)
  | some w =>
    have hk : w.1 = e.1 := beq_iff_eq.mp (by simpa using List.find?_some hf)
    simp only [enc, Option.map_some, Option.getD_some, Option.some.injEq]
    exact and_congr_right fun _ => ⟨fun h => Prod.ext hk h, fun h => congrArg Prod.snd h⟩

set_option linter.unusedSimpArgs false in
/-- Updating a path map leaves its output paths distinct and honest. -/
theorem honest_applyPathWrites {obj writes : List (List Nibble × ByteArray)}
    {pre : List Nibble} (hpre : ∀ entry ∈ obj, pre <+: entry.1)
    (hwrites : ∀ entry ∈ writes, pre <+: entry.1) :
    Honest (applyPathWrites obj writes) pre.length := by
  let pairs := (obj ++ writes).map fun (path, value) => (nibbleListToCompact path false, value)
  have hkeys : ((setPairs pairs).map Prod.fst).Nodup := nodup_keys_setPairs pairs
  have hfalse : ∀ pair ∈ setPairs pairs, ∃ path,
      pair.1 = nibbleListToCompact path false ∧ pre <+: path := by
    intro pair hmem
    obtain ⟨source, hsource, hkey, hvalue⟩ := setPairs_origin hmem
    obtain ⟨entry, hentry, hsourceEq⟩ := List.mem_map.mp hsource
    obtain ⟨path, value⟩ := entry
    simp only [Prod.fst, Prod.snd] at hsourceEq
    have hprefix : pre <+: path := by
      rcases List.mem_append.mp (by simpa [pairs] using hentry) with hobj | hwritesMem
      · exact hpre (path, value) hobj
      · exact hwrites (path, value) hwritesMem
    have hsourceKey : nibbleListToCompact path false = source.1 :=
      congrArg Prod.fst hsourceEq
    exact ⟨path, hkey.symm.trans hsourceKey.symm, hprefix⟩
  have hdistinct : Distinct (applyPathWrites obj writes) pre.length := by
    have hnodup := decodePathPair_filterMap_nodup pre hkeys hfalse
    have hpaths : ((applyPathWrites obj writes).map
        (fun entry => entry.1.drop pre.length)).Nodup := by
      change ((setPairs pairs).filterMap decodePathPair).map
          (fun entry => entry.1.drop pre.length) |>.Nodup
      exact hnodup
    exact hpaths
  refine ⟨hdistinct, fun entry hmem => ?_, fun entry hmem => (mem_applyPathWrites_iff.mp hmem).1⟩
  obtain ⟨_, hf⟩ := mem_applyPathWrites_iff.mp hmem
  rcases List.mem_append.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)) with h | h
  · exact (hpre entry h).length_le
  · exact (hwrites entry h).length_le

/-- A common prefix and distinct suffixes give distinct full paths. -/
private theorem nodup_paths_of_distinct_prefix
    {obj : List (List Nibble × ByteArray)} {pre : List Nibble}
    (hdistinct : (obj.map fun entry => entry.1.drop pre.length).Nodup) :
    (obj.map Prod.fst).Nodup :=
  nodup_of_map (List.drop pre.length) (by simpa [List.map_map, Function.comp_def] using hdistinct)

/-- The branch view of a built node holds its end value and children for its child maps. -/
theorem branchView_represents (hash : ByteArray → Hash32)
    {obj : List (List Nibble × ByteArray)} {level : Nat} {node : InternalNode}
    {view : Vector (Option Child) 16 × ByteArray}
    (honest : Honest obj level) (hpat : patricialize hash obj level = .ok (some node))
    (hview : branchView node = .ok view) :
    view.2 = endValue obj level ∧
      ∀ i : Nibble, Represents hash (sub obj level i) (level + 1) view.1[i] := by
  obtain ⟨children, hbranchPat, hchildren⟩ := branchView_of_patricialize hash honest hpat
  obtain rfl : view = (children, endValue obj level) := Except.ok.inj (hview.symm.trans hbranchPat)
  refine ⟨rfl, fun i => ?_⟩
  have hi := hchildren i
  apply (represents_iff hash (sub obj level i) (level + 1) children[i]).mpr
  refine ⟨hi.1, ?_⟩
  cases hchild : children[i] with
  | none =>
    have hsub : sub obj level i = [] := hi.1.mp (by simp [hchild])
    refine ⟨none, ?_, rfl, ?_⟩
    · rw [hsub, patricialize_nil]
    · intro n hnode
      cases hnode
  | some child =>
    obtain ⟨n, hpatChild, hencodeChild, hnodeChild⟩ := hi.2 child (by simp [hchild])
    refine ⟨some n, hpatChild, ?_, ?_⟩
    · simpa [encodeChild] using hencodeChild
    · intro decoded hdecoded
      have hnodeEq : decoded = n := hnodeChild decoded (Option.some.inj hdecoded)
      exact congrArg (fun node => (some node : Option InternalNode)) hnodeEq.symm

set_option linter.unusedSimpArgs false in
/-- A successful branch view represents the original submaps, or finds a collision. -/
private theorem childBranchView_represents (hash : ByteArray → Hash32) (trie : Trie)
    (r : Hash32) (nodes : List ByteArray) {obj : List (List Nibble × ByteArray)}
    {level : Nat} {slot : Option Item}
    (honest : Honest obj level)
    (hrep : Represents hash obj level (slot.map Child.held))
    (hheld : HeldHashInTrie hash trie obj level (slot.map Child.held))
    {view : Vector (Option Child) 16 × ByteArray}
    (hview : childBranchView (readSet hash r nodes)
        (.held (slot.getD (Item.bytes .empty))) = .ok view) :
    (∃ children value, view = (children, value) ∧ value = endValue obj level ∧
      ∀ i : Nibble, Represents hash (sub obj level i) (level + 1) children[i]) ∨
      WitnessCrossCollision hash trie r nodes := by
  cases hread : readChild (readSet hash r nodes)
      (.held (slot.getD (Item.bytes .empty))) with
  | error error =>
    simp [childBranchView, childBranchViewWith, ← readChild.eq_def, hread, Except.bind,
      Bind.bind] at hview
  | ok actual =>
    have hread' : readChild (readSet hash r nodes)
        (.held (slot.getD (Item.bytes .empty))) = .ok actual := by
      simpa using hread
    have hsound := readChild_sound hash trie r nodes
      (hrep := hrep) (hheld := hheld) hread'
    cases hsound with
    | inr hcollision => exact .inr hcollision
    | inl hpat =>
      cases actual with
      | none =>
        have hobj : obj = [] := by
          cases built_of_patricialize hash hpat with
          | none hobj => exact hobj
        subst obj
        have hview' : (Except.ok emptyBranchView :
            Except WitnessError (Vector (Option Child) 16 × ByteArray)) = .ok view := by
          simpa [childBranchView, childBranchViewWith, ← readChild.eq_def, hread,
            Except.bind, Bind.bind, pure, Except.pure] using hview
        have hviewEq : view = emptyBranchView := (Except.ok.inj hview').symm
        apply Or.inl
        refine ⟨Vector.replicate 16 none, .empty, ?_, rfl, ?_⟩
        · simpa [emptyBranchView] using hviewEq
        · intro i
          have hnone : Represents hash [] (level + 1) (none : Option Child) := rfl
          have hsub : sub [] level i = [] := by simp [sub]
          rw [hsub]
          simpa [emptyBranchView] using hnone
      | some node =>
        have hbranchView : branchView node = .ok view := by
          simpa [childBranchView, childBranchViewWith, ← readChild.eq_def, hread,
            Except.bind, Bind.bind, pure, Except.pure] using hview
        obtain ⟨hvalue, hchildren'⟩ := branchView_represents hash honest hpat hbranchView
        exact .inl ⟨view.1, view.2, rfl, hvalue, hchildren'⟩

/-- The last matching entry in a list of distinct keys is its only matching entry. -/
private theorem find_reverse_eq_some_iff {α : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × ByteArray)} (hd : (xs.map Prod.fst).Nodup) (e : α × ByteArray) :
    xs.reverse.find? (fun w => w.1 == e.1) = some e ↔ e ∈ xs := by
  refine ⟨fun h => List.mem_reverse.mp (List.mem_of_find?_eq_some h), ?_⟩
  intro he
  cases hf : xs.reverse.find? (fun w => w.1 == e.1) with
  | none => exact (List.find?_eq_none.mp hf e (List.mem_reverse.mpr he) (by simp)).elim
  | some w =>
    exact congrArg some (List.inj_on_of_nodup_map hd
      (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)) he
      (beq_iff_eq.mp (by simpa using List.find?_some hf)))

/-- With unique keys and nonempty values, the batch keeps exactly the input entries. -/
private theorem setPairs_mem_iff {pairs : List (ByteArray × ByteArray)}
    (hkeys : (pairs.map Prod.fst).Nodup)
    (hfull : ∀ entry ∈ pairs, entry.2.size ≠ 0) {entry : ByteArray × ByteArray} :
    entry ∈ setPairs pairs ↔ entry ∈ pairs := by
  rw [setPairs_mem_iff_last, ← find_reverse_eq_some_iff hkeys entry]
  constructor
  · rintro ⟨hne, hv⟩
    cases hf : pairs.reverse.find? (fun w => w.1 == entry.1) with
    | none =>
      rw [hf] at hv
      exact (hne (by rw [← hv]; rfl)).elim
    | some w =>
      rw [hf] at hv
      exact congrArg some (Prod.ext (beq_iff_eq.mp (by simpa using List.find?_some hf)) hv)
  · intro hf
    exact ⟨hfull entry (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)), by rw [hf]; rfl⟩

/-- The live entries and the update by compact keys differ only in order. -/
private theorem applyPathWrites_perm_liveEntries {obj writes : List (List Nibble × ByteArray)}
    (ho : (obj.map Prod.fst).Nodup) (hw : (writes.map Prod.fst).Nodup) :
    (applyPathWrites obj writes).Perm (liveEntries obj writes) := by
  have ha := honest_applyPathWrites (obj := obj) (writes := writes) (pre := []) (by simp) (by simp)
  have hleft := nodup_of_map _ ha.distinct
  have hright : (liveEntries obj writes).Nodup := by
    apply List.Nodup.filter
    rw [List.nodup_append]
    refine ⟨(nodup_of_map _ ho).filter _, nodup_of_map _ hw, ?_⟩
    rintro e he _ hw' rfl
    have hn := (List.mem_filter.mp he).2
    simp [show writes.any (fun w => w.1 == e.1) = true from
      List.any_eq_true.mpr ⟨e, hw', by simp⟩] at hn
  apply (List.perm_ext_iff_of_nodup hleft hright).mpr
  intro e
  rw [mem_applyPathWrites_iff, List.reverse_append, List.find?_append, liveEntries,
    List.mem_filter, List.mem_append, List.mem_filter, and_comm]
  simp only [bne_iff_ne, Bool.not_eq_true']
  apply and_congr_left
  intro _
  cases hf : writes.reverse.find? (fun w => w.1 == e.1) with
  | none =>
    have hn : writes.any (fun w => w.1 == e.1) = false := by
      apply List.any_eq_false.mpr
      intro w hw'
      exact (List.find?_eq_none.mp hf w (List.mem_reverse.mpr hw'))
    have he : e ∉ writes := by rw [← find_reverse_eq_some_iff hw]; simp [hf]
    simp [hn, he, find_reverse_eq_some_iff ho]
  | some w =>
    have hy : writes.any (fun w => w.1 == e.1) = true := List.any_eq_true.mpr
      ⟨w, List.mem_reverse.mp (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩
    rw [← find_reverse_eq_some_iff hw e, hf, hy]
    simp

/-- With no writes, the path map is a permutation of the original map. -/
private theorem applyPathWrites_nil_perm {obj : List (List Nibble × ByteArray)}
    {pre : List Nibble} (hdistinct : (obj.map fun entry => entry.1.drop pre.length).Nodup)
    (hfull : ∀ entry ∈ obj, entry.2.size ≠ 0) :
    List.Perm (applyPathWrites obj []) obj := by
  have hp := applyPathWrites_perm_liveEntries (writes := [])
    (nodup_paths_of_distinct_prefix hdistinct) (by simp)
  have hf : obj.filter (fun e => e.2.size != 0) = obj :=
    List.filter_eq_self.mpr fun e he => bne_iff_ne.mpr (hfull e he)
  simpa [liveEntries, hf] using hp

/-- Filtering a set of pairs commutes with setting the pairs. -/
private theorem setPairs_filter_perm (pairs : List (ByteArray × ByteArray))
    (predicate : ByteArray → Bool) :
    List.Perm ((setPairs pairs).filter (fun entry => predicate entry.1))
      (setPairs (pairs.filter fun entry => predicate entry.1)) := by
  have hleft : ((setPairs pairs).filter (fun entry => predicate entry.1)).Nodup :=
    (List.Nodup.filter _ (nodup_of_map _ (nodup_keys_setPairs pairs)))
  have hright : (setPairs (pairs.filter fun entry => predicate entry.1)).Nodup :=
    nodup_of_map _ (nodup_keys_setPairs _)
  apply (List.perm_ext_iff_of_nodup hleft hright).mpr
  intro entry
  constructor
  · intro hmem
    have hentry := List.mem_filter.mp hmem
    have hlast := (setPairs_mem_iff_last.mp hentry.1).2
    have hlast' := reverseFind_filter_eq predicate hentry.2 ▸ hlast
    exact setPairs_mem_iff_last.mpr ⟨(setPairs_mem_iff_last.mp hentry.1).1, hlast'⟩
  · intro hmem
    obtain ⟨source, hsource, hkey, hvalue⟩ := setPairs_origin hmem
    have hpredicate := (List.mem_filter.mp hsource).2
    have hentry : entry.1 = source.1 := hkey.symm
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · have hlast := (setPairs_mem_iff_last.mp hmem).2
      have hpredicate' : predicate entry.1 = true := by simpa [hentry] using hpredicate
      rw [reverseFind_filter_eq predicate hpredicate'] at hlast
      exact setPairs_mem_iff_last.mpr ⟨size_ne_zero_of_mem_setPairs hmem, hlast⟩
    · simpa [hentry] using hpredicate

/-- Filtering after `filterMap` can be pushed to its input. -/
private theorem filterMap_filter_perm {α β : Type} (f : α → Option β)
    (predicate : β → Bool)
    (items : List α) :
    List.Perm ((items.filterMap f).filter predicate)
      ((items.filter fun item => (f item).map predicate |>.getD false).filterMap f) := by
  apply List.Perm.of_eq
  rw [List.filter_filterMap, List.filterMap_filter]
  congr
  funext item
  cases hvalue : f item <;> simp [Option.filter]

/-- A path filter and its drop-based form select the same entries. -/
theorem path_filter_eq_drop_filter {entries : List (List Nibble × ByteArray)}
    (level : Nat) (nibble : Nibble) :
    entries.filter (fun entry => decide (entry.1[level]? = some nibble)) =
      entries.filter (fun entry =>
        match entry.1.drop level with
        | next :: _ => next = nibble
        | [] => false) := by
  apply List.filter_congr
  intro entry hentry
  cases hdrop : entry.1.drop level with
  | nil =>
    have hle : entry.1.length ≤ level := List.drop_eq_nil_iff.mp hdrop
    simp [List.getElem?_eq_none hle]
  | cons next rest =>
    have hget := (drop_eq_cons_iff entry.1 level next rest).mp hdrop |>.1
    simp [hget]

/-- Updating and then selecting one path branch commutes up to list permutation. -/
theorem applyPathWrites_sub_perm {obj writes : List (List Nibble × ByteArray)}
    (level : Nat) (nibble : Nibble) :
    List.Perm (sub (applyPathWrites obj writes) level nibble)
      (applyPathWrites (sub obj level nibble)
        (writes.filter fun entry =>
          match entry.1.drop level with
          | next :: _ => next = nibble
          | [] => false)) := by
  let pathPredicate : (List Nibble × ByteArray) → Bool :=
    fun entry => decide (entry.1[level]? = some nibble)
  let encodePath : (List Nibble × ByteArray) → ByteArray × ByteArray :=
    fun entry => (nibbleListToCompact entry.1 false, entry.2)
  let decodePair : (ByteArray × ByteArray) → Option (List Nibble × ByteArray) :=
    fun entry => (compactToNibbleList entry.1).toOption.map fun (path, _) => (path, entry.2)
  let keyPredicate : ByteArray → Bool := fun key =>
    ((compactToNibbleList key).toOption.map
        (fun (path, _) => decide (path[level]? = some nibble))).getD false
  have hencoded : ∀ entry, keyPredicate (encodePath entry).1 = pathPredicate entry := by
    intro entry
    simp [keyPredicate, encodePath, pathPredicate, compactToNibbleList_nibbleListToCompact,
      Option.getD, Except.toOption]
  have hmap :
      ((obj ++ writes).map encodePath).filter (fun entry => keyPredicate entry.1) =
        ((obj ++ writes).filter pathPredicate).map encodePath := by
    rw [List.filter_map]
    exact congrArg (fun p => ((obj ++ writes).filter p).map encodePath) (funext hencoded)
  have hset := setPairs_filter_perm ((obj ++ writes).map encodePath) keyPredicate
  have hfilter := filterMap_filter_perm decodePair
      (fun entry => pathPredicate entry) (setPairs ((obj ++ writes).map encodePath))
  have hdecode : ∀ entry : ByteArray × ByteArray,
      ((decodePair entry).map pathPredicate).getD false = keyPredicate entry.1 := by
    intro entry
    cases hcompact : compactToNibbleList entry.1 with
    | error error => simp [decodePair, keyPredicate, hcompact, Except.toOption]
    | ok decoded =>
      cases decoded with
      | mk path isLeaf => simp [decodePair, keyPredicate, pathPredicate, hcompact, Except.toOption]
  have hfilter' :
      List.Perm
        ((setPairs ((obj ++ writes).map encodePath)).filterMap decodePair |>.filter
          (fun entry => pathPredicate entry))
        (((setPairs ((obj ++ writes).map encodePath)).filter
          (fun entry => keyPredicate entry.1)).filterMap decodePair) := by
    simpa [hdecode] using hfilter
  have hset' := hset.filterMap decodePair
  have hperm := hfilter'.trans (hset'.trans (by rw [hmap]))
  rw [List.filter_append] at hperm
  rw [path_filter_eq_drop_filter (entries := writes) level nibble] at hperm
  unfold sub applyPathWrites
  exact hperm

/-- A represented child is unchanged when its source entries are permuted. -/
theorem represents_perm (hash : ByteArray → Hash32)
    {obj obj' : List (List Nibble × ByteArray)} {level : Nat} {child : Option Child}
    (hperm : obj.Perm obj') (hdistinct : Distinct obj level)
    (hrep : Represents hash obj level child) : Represents hash obj' level child := by
  cases child with
  | none =>
    have hobj : obj = [] := hrep
    have hobj' : obj' = [] := by
      cases obj' with
      | nil => rfl
      | cons entry rest =>
        have hmem : entry ∈ obj := hperm.mem_iff.mpr (by simp)
        simp [hobj] at hmem
    change obj' = []
    exact hobj'
  | some child =>
    cases child with
    | node node =>
      change patricialize hash obj level = .ok (some node) at hrep
      change patricialize hash obj' level = .ok (some node)
      rw [← patricialize_perm hash hperm hdistinct]
      exact hrep
    | held item =>
      change ∃ node, patricialize hash obj level = .ok (some node) ∧
        encodeInternalNode hash (some node) = .ok item at hrep
      change ∃ node, patricialize hash obj' level = .ok (some node) ∧
        encodeInternalNode hash (some node) = .ok item
      rcases hrep with ⟨node, hpat, hencode⟩
      refine ⟨node, ?_, hencode⟩
      rw [← patricialize_perm hash hperm hdistinct]
      exact hpat

/-- A path with a selected next nibble has the corresponding longer prefix. -/
theorem prefix_cons_of_drop {pre path : List Nibble} {nibble : Nibble}
    (hpre : pre <+: path) (hdrop : path.drop pre.length = nibble :: path.drop (pre.length + 1)) :
    pre ++ [nibble] <+: path := by
  obtain ⟨rest, hpath⟩ := hpre
  have hrest : rest = nibble :: rest.drop 1 := by
    have hnil : pre.drop (pre.length + 1) = [] := by
      rw [List.drop_eq_nil_iff]
      omega
    simpa [← hpath, List.drop_append, hnil] using hdrop
  refine ⟨rest.drop 1, ?_⟩
  rw [← hpath, hrest]
  simp

/-- A submap of an honest map is honest one nibble below its parent. -/
theorem honest_sub {obj : List (List Nibble × ByteArray)} {level : Nat}
    (honest : Honest obj level) (nibble : Nibble) : Honest (sub obj level nibble) (level + 1) :=
  honest.filter nibble

/-- Every entry of a selected submap has the parent prefix and its selected nibble. -/
theorem prefix_sub {obj : List (List Nibble × ByteArray)} {pre : List Nibble}
    {nibble : Nibble} (hpre : ∀ entry ∈ obj, pre <+: entry.1) :
    ∀ entry ∈ sub obj pre.length nibble, pre ++ [nibble] <+: entry.1 := by
  intro entry hmem
  have hentry := List.mem_filter.mp hmem
  have hget : entry.1[pre.length]? = some nibble := by simpa [sub] using hentry.2
  have hdrop : entry.1.drop pre.length = nibble :: entry.1.drop (pre.length + 1) :=
    (drop_eq_cons_iff entry.1 pre.length nibble _).mpr ⟨hget, rfl⟩
  exact prefix_cons_of_drop (hpre entry hentry.1) hdrop

/-- A branch with no writes keeps its original submap up to permutation. -/
theorem sub_perm_of_no_writes
    {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble} (nibble : Nibble)
    (honest : Honest obj pre.length) (hpre : ∀ entry ∈ obj, pre <+: entry.1)
    (hbelow : (writes.filter fun entry =>
        match entry.1.drop pre.length with
        | next :: _ => next = nibble
        | [] => false) = []) :
    List.Perm (sub (applyPathWrites obj writes) pre.length nibble)
      (sub obj pre.length nibble) := by
  have hsubHonest := honest_sub honest nibble
  have hsubPre : ∀ entry ∈ sub obj pre.length nibble, pre ++ [nibble] <+: entry.1 := by
    exact prefix_sub hpre
  have hdistinct : (sub obj pre.length nibble).map
      (fun entry => entry.1.drop (pre ++ [nibble]).length) |>.Nodup := by
    simpa [Distinct, List.length_append] using hsubHonest.distinct
  have hnil := applyPathWrites_nil_perm
    (obj := sub obj pre.length nibble) (pre := pre ++ [nibble])
    hdistinct hsubHonest.full
  have hperm := applyPathWrites_sub_perm (obj := obj) (writes := writes) pre.length nibble
  have happly : applyPathWrites (sub obj pre.length nibble)
      (writes.filter fun entry =>
        match entry.1.drop pre.length with
        | next :: _ => next = nibble
        | [] => false) = applyPathWrites (sub obj pre.length nibble) [] := by
    unfold applyPathWrites
    rw [hbelow]
  exact hperm.trans ((List.Perm.of_eq happly).trans hnil)

/-- Every write in a selected child has the child prefix. -/
theorem prefix_below {writes : List (List Nibble × ByteArray)} {pre : List Nibble}
    {nibble : Nibble} (hwrites : ∀ entry ∈ writes, pre <+: entry.1) :
    ∀ entry ∈ writes.filter (fun entry =>
      match entry.1.drop pre.length with
      | next :: _ => next = nibble
      | [] => false), pre ++ [nibble] <+: entry.1 := by
  intro entry hmem
  have hentry := List.mem_filter.mp hmem
  have hget : entry.1[pre.length]? = some nibble := by
    cases hdrop : entry.1.drop pre.length with
    | nil => simp [hdrop] at hentry
    | cons next rest =>
      have hnext : next = nibble := by simpa [hdrop] using hentry.2
      obtain ⟨hlt, hvalue⟩ := (drop_eq_cons_iff entry.1 pre.length next rest).mp hdrop
      simpa [hvalue, hnext] using hlt
  have hdrop : entry.1.drop pre.length = nibble :: entry.1.drop (pre.length + 1) :=
    (drop_eq_cons_iff entry.1 pre.length nibble _).mpr ⟨hget, rfl⟩
  exact prefix_cons_of_drop (hwrites entry hentry.1) hdrop

/-- A selected write path leaves one fuel step for its child. -/
theorem longestPath_filter_sub_lt_fuel {writes : List (List Nibble × ByteArray)} {pre : List Nibble}
    {nibble : Nibble} (hwrites : ∀ entry ∈ writes, pre <+: entry.1)
    (hbelow : (writes.filter (fun entry =>
      match entry.1.drop pre.length with
      | next :: _ => next = nibble
      | [] => false)) ≠ [])
    (hfuel : longestPath writes - pre.length < fuel + 1) :
    longestPath (writes.filter (fun entry =>
      match entry.1.drop pre.length with
      | next :: _ => next = nibble
      | [] => false)) - (pre.length + 1) < fuel := by
  have hlong := longestPath_filter_le writes (fun entry =>
    match entry.1.drop pre.length with
    | next :: _ => next = nibble
    | [] => false)
  have hsub := Nat.sub_le_sub_right hlong (pre.length + 1)
  obtain ⟨entry, hentry⟩ := List.exists_mem_of_ne_nil _ hbelow
  have hprefix := prefix_below hwrites entry hentry
  obtain ⟨rest, hpath⟩ := hprefix
  have hlen : pre.length + 1 ≤ entry.1.length := by
    rw [← hpath]
    simp
  have hmax := (longestPath_le_iff _ _).mp (Nat.le_refl _) entry hentry
  omega

/-- The trie contains each child held by hash in the view, or the search finds a collision. -/
theorem heldHashInTrie_of_childBranchView (hash : ByteArray → Hash32) (trie : Trie)
    (r : Hash32) (nodes : List ByteArray) {obj : List (List Nibble × ByteArray)} {level : Nat}
    {slot : Option Child} {children : Vector (Option Child) 16} {value : ByteArray}
    (honest : Honest obj level) (hrep : Represents hash obj level slot)
    (hheld : HeldHashInTrie hash trie obj level slot)
    (hbelow : ∀ budget path below, proofBelow hash budget obj level path = .ok below →
      ∀ encoded ∈ below, encoded ∈ trieNodes hash trie)
    (hview : childBranchView (readSet hash r nodes) (slot.getD (.held (.bytes .empty))) =
      .ok (children, value)) (i : Nibble) :
    HeldHashInTrie hash trie (sub obj level i) (level + 1) children[i] ∨
      WitnessCrossCollision hash trie r nodes := by
  have hencoded_long : ∀ {node : InternalNode} {encoded : ByteArray},
      encode (unencoded (some node)) = .ok encoded →
      encodeInternalNode hash (some node) =
        .ok (.bytes ⟨(hash encoded).toArray⟩) →
      ¬ encoded.size < 32 := by
    intro node encoded hencode hitem hshort
    have hitem' := encodeInternalNode_of_encode (hash := hash) hencode
    have heq : (if encoded.size < 32 then unencoded (some node) else
        .bytes ⟨(hash encoded).toArray⟩) =
        .bytes ⟨(hash encoded).toArray⟩ :=
      Except.ok.inj (hitem'.symm.trans hitem)
    rw [ite_eq_left hshort] at heq
    rcases unencoded_shape (some node) with ⟨items, hshape⟩ | hshape
    · rw [hshape] at heq
      cases heq
    · rw [hshape] at heq
      have hbytes := Item.bytes.inj heq
      have hsize := congrArg ByteArray.size hbytes
      simp [size_hashBytes] at hsize
  have hparent_case : ∀ {parentNode : InternalNode},
      patricialize hash obj level = .ok (some parentNode) →
      branchView parentNode = .ok (children, value) →
      HeldHashInTrie hash trie (sub obj level i) (level + 1) children[i] := by
    intro parentNode hparent hbranch
    have hsetNe : ∀ (j : Nibble) (c : Child), i ≠ j →
        ((Vector.replicate 16 none : Vector (Option Child) 16).set j (some c))[i] = none := by
      intro j c hij
      have hne : (j : Nat) ≠ (i : Nat) := fun heq => hij (Fin.ext heq.symm)
      simp [Vector.set, hne]
    cases parentNode with
    | leaf rest leafValue =>
      cases rest with
      | nil =>
        have hchildren : children = Vector.replicate 16 none := by
          exact (congrArg Prod.fst (Except.ok.inj hbranch)).symm
        intro node encoded hpat hencode hchild
        rw [hchildren] at hchild
        simp at hchild
      | cons first rest =>
        have hchildren : children = (Vector.replicate 16 none).set first
            (some (.node (.leaf rest leafValue))) := by
          exact (congrArg Prod.fst (Except.ok.inj hbranch)).symm
        intro node encoded hpat hencode hchild
        rw [hchildren] at hchild
        by_cases hi : i = first
        · subst i
          simp at hchild
        · rw [hsetNe first _ hi] at hchild
          cases hchild
    | extension segment subnode =>
      cases segment with
      | nil =>
        simp [branchView] at hbranch
      | cons first rest =>
        cases rest with
        | nil =>
          have hchildren : children = (Vector.replicate 16 none).set first
              (some (.held subnode)) := by
            exact (congrArg Prod.fst (Except.ok.inj hbranch)).symm
          intro node encoded hpat hencode hchild
          have hchild' := hchild
          rw [hchildren] at hchild'
          have hi : i = first := by
            by_contra hne
            rw [hsetNe first _ hne] at hchild'
            cases hchild'
          subst i
          have hsubnode : subnode = .bytes ⟨(hash encoded).toArray⟩ := by
            simp [Vector.set, Array.getElem_set_self] at hchild'
            have hsame : some (Child.held subnode) =
                some (Child.held (.bytes ⟨(hash encoded).toArray⟩)) := by
              simpa using hchild'
            exact Child.held.inj (Option.some.inj hsame)
          have hcommon : ∀ entry ∈ obj,
              (entry.1.drop level).take [first].length = [first] := by
            intro entry hmem
            cases built_of_patricialize hash hparent with
            | extension segment subnode child hsegment hcommon hchild hsubnode' =>
              simpa using (hcommon entry hmem)
          have hpaths := paths_of_segment (rest := []) hcommon
          have hsuball := (shared_nibble_subs hpaths).1
          have hchildData :
              ∃ child : Option InternalNode,
                patricialize hash obj (level + 1) = .ok child ∧
                encodeInternalNode hash child = .ok subnode := by
            cases built_of_patricialize hash hparent with
            | extension segment subnode child hsegment hcommon hchild hsubnode' =>
              exact ⟨child, hchild, hsubnode'⟩
          obtain ⟨child, hchildPat0, hchildEncode⟩ := hchildData
          have hchildPat :
              patricialize hash (sub obj level first) (level + 1) = .ok child := by
            simpa [hsuball] using hchildPat0
          have hnode : child = some node :=
            (Except.ok.inj (hpat.symm.trans hchildPat)).symm
          have hitem : encodeInternalNode hash (some node) =
              .ok (.bytes ⟨(hash encoded).toArray⟩) := by
            rw [← hnode, ← hsubnode]
            exact hchildEncode
          have hlong := hencoded_long hencode hitem
          have hencodeChild : encode (unencoded child) = .ok encoded := by
            simpa [hnode] using hencode
          obtain ⟨parentBelow, hparentProof⟩ :=
            proofBelow_ok hash 1 hparent [first]
          obtain ⟨below, hchildProof, hconcat⟩ :=
            proofBelow_extension hparent hchildPat0 hencodeChild (by simp) hparentProof
          have hmem : encoded ∈ parentBelow := by
            rw [hconcat, ite_eq_right hlong]
            simp
          exact hbelow 1 [first] parentBelow hparentProof encoded hmem
        | cons next rest =>
          have hchildren : children = (Vector.replicate 16 none).set first
                (some (Child.node (InternalNode.extension (next :: rest) subnode))) := by
            exact (congrArg Prod.fst (Except.ok.inj hbranch)).symm
          intro node encoded hpat hencode hchild
          rw [hchildren] at hchild
          by_cases hi : i = first
          · subst i
            simp at hchild
          · rw [hsetNe first _ hi] at hchild
            cases hchild
    | branch subnodes branchValue =>
      have hchildren : children = Vector.ofFn (fun nibble =>
          let item := subnodes[nibble]
          if item == .bytes .empty then none else some (Child.held item)) := by
        exact (congrArg Prod.fst (Except.ok.inj hbranch)).symm
      intro node encoded hpat hencode hchild
      have hchild' := hchild
      rw [hchildren] at hchild'
      have hchild'' :
          (if subnodes[i] == .bytes .empty then none
            else some (Child.held (subnodes[i]))) =
            some (Child.held (.bytes ⟨(hash encoded).toArray⟩)) := by
        simpa using hchild'
      have hitemEq : subnodes[i] = .bytes ⟨(hash encoded).toArray⟩ := by
        have hcases : ¬subnodes[↑i] = .bytes .empty ∧
            subnodes[↑i] = .bytes ⟨(hash encoded).toArray⟩ := by
          simpa using hchild''
        exact hcases.2
      have hchildData : ∃ child : Option InternalNode,
          patricialize hash (sub obj level i) (level + 1) = .ok child ∧
            encodeInternalNode hash child = .ok (subnodes[i]) := by
        cases built_of_patricialize hash hparent with
        | branch subnodes hchildren value hvalue =>
          obtain ⟨child, hchildPat, hsubnode⟩ := hchildren i
          exact ⟨child, hchildPat, hsubnode⟩
      obtain ⟨child, hpat', hsubnode⟩ := hchildData
      have hnode : child = some node := Except.ok.inj (hpat'.symm.trans hpat)
      have hitemNode : encodeInternalNode hash (some node) = .ok (subnodes[i]) := by
        rw [← hnode]
        exact hsubnode
      have hitem : encodeInternalNode hash (some node) =
          .ok (.bytes ⟨(hash encoded).toArray⟩) := by
        rw [hitemNode, hitemEq]
      have hlong := hencoded_long hencode hitem
      obtain ⟨parentBelow, hparentProof⟩ := proofBelow_ok hash 1 hparent [i]
      obtain ⟨below, hchildProof, hconcat⟩ :=
        proofBelow_branch hparent hpat' (by simpa [hnode] using hencode) hparentProof
      have hmem : encoded ∈ parentBelow := by
        rw [hconcat, ite_eq_right hlong]
        simp
      exact hbelow 1 [i] parentBelow hparentProof encoded hmem
  cases hslot : slot with
  | none =>
    have hrep' : Represents hash obj level (none : Option Child) := by
      simpa [hslot] using hrep
    change obj = [] at hrep'
    have hobj : obj = [] := hrep'
    subst obj
    apply Or.inl
    intro node encoded hpat hencode hchild
    have hnil := patricialize_nil hash (level + 1)
    have hpat' := hpat
    simp [sub, hnil] at hpat'
  | some child =>
    cases child with
    | node parentNode =>
      have hrep' : Represents hash obj level (some (.node parentNode)) := by
        simpa [hslot] using hrep
      change patricialize hash obj level = .ok (some parentNode) at hrep'
      have hbranch : branchView parentNode = .ok (children, value) := by
        simpa [hslot, childBranchView, childBranchViewWith, readChildWith] using hview
      exact .inl (hparent_case hrep' hbranch)
    | held item =>
      rw [hslot] at hview
      have hrep' : Represents hash obj level (some (.held item)) := by
        simpa [hslot] using hrep
      have hheld' : HeldHashInTrie hash trie obj level (some (.held item)) := by
        simpa [hslot] using hheld
      cases hread : readChild (readSet hash r nodes) (.held item) with
      | error error =>
        simp [childBranchView, childBranchViewWith, hread, Except.bind, Bind.bind] at hview
      | ok actual =>
        have hread' : readChild (readSet hash r nodes) (.held item) = .ok actual := by
          simpa using hread
        have hsound := readChild_sound (slot := (some item : Option Item))
          hash trie r nodes (by simpa using hrep') (by simpa using hheld')
          (by simpa using hread')
        cases hsound with
        | inr hcollision => exact .inr hcollision
        | inl hparent =>
          cases actual with
          | none =>
            rcases hrep' with ⟨node, hbuilt, hencode⟩
            rw [hparent] at hbuilt
            cases hbuilt
          | some parentNode =>
            have hbranch : branchView parentNode = .ok (children, value) := by
              simpa [childBranchView, childBranchViewWith, ← readChild.eq_def, hread,
                Except.bind, Bind.bind, pure, Except.pure] using
                hview
            exact .inl (hparent_case hparent hbranch)

/-- If the trie contains all proofs below a parent, it contains those below each child. -/
theorem proofBelow_sub_mem_trieNodes (hash : ByteArray → Hash32) (trie : Trie)
    {obj : List (List Nibble × ByteArray)} {level : Nat} {parent : Option InternalNode}
    (honest : Honest obj level) (hparent : patricialize hash obj level = .ok parent)
    (hbelow : ∀ budget path below, proofBelow hash budget obj level path = .ok below →
      ∀ encoded ∈ below, encoded ∈ trieNodes hash trie) (i : Nibble)
    {budget : Nat} {path : List Nibble} {below : List ByteArray}
    (hsub : proofBelow hash budget (sub obj level i) (level + 1) path = .ok below) :
    ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
  induction budget generalizing obj level parent path below with
  | zero =>
    rw [proofBelow_zero] at hsub
    cases hsub
    simp
  | succ budget ih =>
    have hempty : sub obj level i = [] → ∀ encoded ∈ below, encoded ∈ trieNodes hash trie := by
      intro he
      rw [he, proofBelow_succ, patricialize_nil] at hsub
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hsub
      cases hsub
      simp
    have hbuilt := built_of_patricialize hash hparent
    cases hbuilt with
    | none hobj =>
      subst obj
      exact hempty (by simp [sub])
    | leaf key value hobj =>
      subst obj
      by_cases hmatch : key[level]? = some i
      · have hsub' : sub [(key, value)] level i = [(key, value)] := by
          simp [sub, hmatch]
        rw [hsub'] at hsub
        have hnode : patricialize hash [(key, value)] (level + 1) =
            .ok (some (.leaf (key.drop (level + 1)) value)) := by
          rw [patricialize_eq, patricializeAux_add_one, patricializeStep_singleton]
        rw [proofBelow_succ, hnode] at hsub
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hsub
        cases hsub
        simp
      · exact hempty (by simp [sub, hmatch])
    | extension segment subnode child hsegment hcommon hchild hsubnode =>
      cases segment with
      | nil => cases hsegment rfl
      | cons first rest =>
        have hpaths := paths_of_segment hcommon
        by_cases hi : i = first
        · subst i
          have hsuball := (shared_nibble_subs hpaths).1
          rw [hsuball] at hsub
          cases rest with
          | nil =>
            obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
            have hchild' : patricialize hash obj (level + 1) = .ok child := by
              simpa using hchild
            have hparentFollow : [first] =
                (first :: path).take [first].length := by simp
            obtain ⟨parentBelow, hparentProof⟩ :=
              proofBelow_ok hash (budget + 2) hparent (first :: path)
            obtain ⟨parentDeep, hparentDeep, hparentConcat⟩ :=
              proofBelow_extension hparent hchild' hencode hparentFollow hparentProof
            have hdeepEq : parentDeep = below :=
              Except.ok.inj (hparentDeep.symm.trans hsub)
            have hnodes := hbelow (budget + 2) (first :: path) parentBelow hparentProof
            intro item hitem
            apply hnodes item
            rw [hparentConcat, hdeepEq]
            exact List.mem_append_right _ hitem
          | cons next restTail =>
            obtain ⟨children, hview, hchildren⟩ :=
              branchView_of_patricialize hash honest hparent
            have hchildView : children[first] =
                some (.node (.extension (next :: restTail) subnode)) := by
              simp [branchView, extensionTail] at hview
              rw [← hview.1]
              simp
            obtain ⟨n, hbuild, _, hdecoded⟩ :=
              (hchildren first).2 (.node (.extension (next :: restTail) subnode)) hchildView
            have hn := hdecoded (.extension (next :: restTail) subnode) rfl
            rw [← hn] at hbuild
            have hnode : patricialize hash obj (level + 1) =
                .ok (some (.extension (next :: restTail) subnode)) := by
              rw [hsuball] at hbuild
              simpa using hbuild
            by_cases hfollow : next :: restTail = path.take (next :: restTail).length
            · obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
              have hchild' : patricialize hash
                  obj (level + 1 + (next :: restTail).length) = .ok child := by
                have hlevel : level + 1 + (next :: restTail).length =
                    level + (first :: next :: restTail).length := by
                  simp only [List.length_cons]
                  omega
                rw [hlevel]
                exact hchild
              obtain ⟨deepBelow, hdeep, hconcat⟩ :=
                proofBelow_extension hnode hchild' hencode hfollow hsub
              have hparentFollow : first :: next :: restTail =
                  (first :: path).take (first :: next :: restTail).length := by
                calc
                  first :: next :: restTail = first :: path.take (next :: restTail).length := by
                    exact congrArg (fun xs => first :: xs) hfollow
                  _ = (first :: path).take (first :: next :: restTail).length := by
                    symm
                    simp only [List.length_cons, List.take_succ_cons]
              obtain ⟨parentBelow, hparentProof⟩ :=
                proofBelow_ok hash (budget + 1) hparent (first :: path)
              obtain ⟨parentDeep, hparentDeep, hparentConcat⟩ :=
                proofBelow_extension hparent hchild hencode hparentFollow hparentProof
              have hdeep' : proofBelow hash budget obj
                  (level + (first :: next :: restTail).length)
                  ((first :: path).drop (first :: next :: restTail).length) =
                  .ok deepBelow := by
                have hlevel : level + (first :: next :: restTail).length =
                    level + 1 + (next :: restTail).length := by
                  simp only [List.length_cons]
                  omega
                have hdrop : (first :: path).drop (first :: next :: restTail).length =
                    path.drop (next :: restTail).length := by
                  simp only [List.length_cons, List.drop_succ_cons]
                rw [hlevel, hdrop]
                exact hdeep
              have hdeepEq : parentDeep = deepBelow :=
                Except.ok.inj (hparentDeep.symm.trans hdeep')
              have hnodes := hbelow (budget + 1) (first :: path) parentBelow hparentProof
              intro item hitem
              apply hnodes item
              rw [hparentConcat, hdeepEq, ← hconcat]
              exact hitem
            · rw [proofBelow_succ, hnode] at hsub
              simp only [hfollow, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hsub
              cases hsub
              simp
        · exact hempty ((shared_nibble_subs hpaths).2.1 i hi)
    | branch subnodes hchildren value hvalue =>
      cases path with
      | nil =>
        have hsub' := hsub
        have hnil : below = [] := by
          cases hnode : patricialize hash (sub obj level i) (level + 1) with
          | error error =>
            simp only [proofBelow_succ, hnode, Bind.bind, Except.bind] at hsub'
            cases hsub'
          | ok node =>
            cases built_of_patricialize hash hnode with
            | extension segment _ _ hsegment =>
              cases segment with
              | nil => cases hsegment rfl
              | cons =>
                simp only [proofBelow_succ, hnode, Bind.bind, Except.bind, pure,
                  Except.pure] at hsub'
                exact (Except.ok.inj hsub').symm
            | _ =>
              simp only [proofBelow_succ, hnode, Bind.bind, Except.bind, pure, Except.pure] at hsub'
              exact (Except.ok.inj hsub').symm
        rw [hnil]
        simp
      | cons next rest =>
        obtain ⟨child, hchild, hsubnode⟩ := hchildren i
        obtain ⟨encoded, hencode, _⟩ := encode_of_encodeInternalNode hsubnode
        have hchild' : patricialize hash
            (obj.filter fun entry => decide (entry.1[level]? = some i)) (level + 1) =
            .ok child := by
          simpa using hchild
        have hsub' : proofBelow hash (budget + 1)
            (obj.filter fun entry => decide (entry.1[level]? = some i)) (level + 1)
            (next :: rest) = .ok below := by
          simpa [sub] using hsub
        have hparentProof :
            proofBelow hash (budget + 2) obj level (i :: next :: rest) = .ok
              ((if encoded.size < 32 then [] else [encoded]) ++ below) := by
          rw [proofBelow_succ]
          simp only [hparent, Bind.bind, Except.bind, pure, Except.pure]
          rw [hchild']
          simp [hencode, hsub']
        have hnodes := hbelow (budget + 2) (i :: next :: rest)
          ((if encoded.size < 32 then [] else [encoded]) ++ below) hparentProof
        intro item hitem
        exact hnodes item (List.mem_append_right _ hitem)

/-- Local updates of the children represent the submaps of the updated parent. -/
private theorem rebuild_children_represents (hash : ByteArray → Hash32)
    {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble}
    {oldChildren newChildren : Vector (Option Child) 16}
    (honest : Honest obj pre.length) (hpre : ∀ entry ∈ obj, pre <+: entry.1)
    (hwrites : ∀ entry ∈ writes, pre <+: entry.1)
    (hold : ∀ i : Nibble,
      Represents hash (sub obj pre.length i) (pre.length + 1) oldChildren[i]) :
    let below := fun i : Nibble => writes.filter fun entry =>
      match entry.1.drop pre.length with
      | next :: _ => next = i
      | [] => false
    (∀ i : Nibble, below i = [] → newChildren[i] = oldChildren[i]) →
    (∀ i : Nibble, below i ≠ [] →
      let updated := applyPathWrites (sub obj pre.length i) (below i)
      Represents hash updated (pre.length + 1) newChildren[i] ∧
        (newChildren[i] = oldChildren[i] → patricialize hash updated (pre.length + 1) =
          patricialize hash (sub obj pre.length i) (pre.length + 1))) →
    ∀ i : Nibble,
      let updated := sub (applyPathWrites obj writes) pre.length i
      Represents hash updated (pre.length + 1) newChildren[i] ∧
        (newChildren[i] = oldChildren[i] → patricialize hash updated (pre.length + 1) =
          patricialize hash (sub obj pre.length i) (pre.length + 1)) := by
  dsimp only
  intro hno hwrite i
  let below : Nibble → List (List Nibble × ByteArray) := fun nibble =>
    writes.filter fun entry =>
      match entry.1.drop pre.length with
      | next :: _ => next = nibble
      | [] => false
  have hnewHonest := honest_applyPathWrites hpre hwrites
  by_cases hi : below i = []
  · have hperm := sub_perm_of_no_writes i honest hpre hi
    have hnewHonest := honest_applyPathWrites hpre hwrites
    have hnewSubHonest := honest_sub hnewHonest i
    have hrep := represents_perm hash hperm.symm (honest_sub honest i).distinct (hold i)
    have hchild : newChildren[i] = oldChildren[i] := hno i hi
    refine ⟨?_, ?_⟩
    · simpa [hchild] using hrep
    · intro _
      exact (patricialize_perm hash hperm.symm (honest_sub honest i).distinct).symm
  · have hsubHonest := honest_sub honest i
    have hsubPre : ∀ entry ∈ sub obj pre.length i, pre ++ [i] <+: entry.1 :=
      prefix_sub hpre
    have hsubWrites : ∀ entry ∈ below i, pre ++ [i] <+: entry.1 := by
      simpa [below] using prefix_below hwrites
    have hupdatedHonest := honest_applyPathWrites hsubPre hsubWrites
    have hperm := applyPathWrites_sub_perm (obj := obj) (writes := writes)
      pre.length i
    have hperm' : List.Perm (sub (applyPathWrites obj writes) pre.length i)
        (applyPathWrites (sub obj pre.length i) (below i)) := by
      exact hperm
    obtain ⟨hrep, heq⟩ := hwrite i hi
    have hupdatedDistinct : Distinct (applyPathWrites (sub obj pre.length i) (below i))
        (pre.length + 1) := by
      simpa [List.length_append] using hupdatedHonest.distinct
    have hrep' := represents_perm hash hperm'.symm hupdatedDistinct hrep
    refine ⟨hrep', ?_⟩
    intro hchild
    exact (patricialize_perm hash hperm' (honest_sub hnewHonest i).distinct).trans
      (heq hchild)

/-- A fold keeps its starting value when no path ends at its level. -/
private theorem endValue_fold_no_match
    (obj : List (List Nibble × ByteArray)) (level : Nat) (start : ByteArray)
    (hno : ∀ entry ∈ obj, entry.1.length ≠ level) :
    obj.foldl (fun value (key, keyValue) => if key.length = level then keyValue else value)
      start = start := by
  induction obj generalizing start with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    simp only [hno entry (by simp), ↓reduceIte]
    exact ih start (by
      intro other hmem
      exact hno other (by simp [hmem]))

/-- A unique entry at a prefixed path gives the end value. -/
private theorem endValue_of_mem {obj : List (List Nibble × ByteArray)} {pre : List Nibble}
    {value : ByteArray} (hmem : (pre, value) ∈ obj)
    (hprefix : ∀ entry ∈ obj, pre <+: entry.1) (hdistinct : Distinct obj pre.length) :
    endValue obj pre.length = value := by
  induction obj with
  | nil => cases hmem
  | cons first rest ih =>
    cases List.mem_cons.mp hmem with
    | inl hfirst =>
      cases hfirst
      have hrestNo : ∀ entry ∈ rest, entry.1.length ≠ pre.length := by
        intro entry hentry hlength
        have hpath := ((hprefix entry (by simp [hentry])).eq_of_length hlength.symm).symm
        have hnodup := List.nodup_cons.mp hdistinct
        apply hnodup.1
        change pre.drop pre.length ∈ rest.map (fun entry => entry.1.drop pre.length)
        have hmap : entry.1.drop pre.length = pre.drop pre.length :=
          congrArg (fun path => path.drop pre.length) hpath
        exact List.mem_map.mpr ⟨entry, hentry, hmap⟩
      simp only [endValue, List.foldl_cons]
      simp only [↓reduceIte]
      exact endValue_fold_no_match rest pre.length value hrestNo
    | inr hrest =>
      have hprefixRest : ∀ entry ∈ rest, pre <+: entry.1 := by
        intro entry hentry
        exact hprefix entry (by simp [hentry])
      have hdistinctRest : Distinct rest pre.length := by
        exact List.nodup_cons.mp hdistinct |>.2
      by_cases hlength : first.1.length = pre.length
      · have hpath := ((hprefix first (by simp)).eq_of_length hlength.symm).symm
        have hnodup := List.nodup_cons.mp hdistinct
        apply False.elim
        apply hnodup.1
        change first.1.drop pre.length ∈ rest.map (fun entry => entry.1.drop pre.length)
        have hmap : pre.drop pre.length = first.1.drop pre.length := by
          simp [hpath]
        exact List.mem_map.mpr ⟨(pre, value), hrest, hmap⟩
      · simp only [endValue, List.foldl_cons]
        simp only [hlength, ↓reduceIte]
        exact ih hrest hprefixRest hdistinctRest

/-- No entry at a prefixed path gives the empty end value. -/
private theorem endValue_of_no_mem {obj : List (List Nibble × ByteArray)} {pre : List Nibble}
    (hfull : ∀ entry ∈ obj, entry.2.size ≠ 0) (hno : ∀ entry ∈ obj, entry.1 ≠ pre)
    (hprefix : ∀ entry ∈ obj, pre <+: entry.1) :
    endValue obj pre.length = ByteArray.empty :=
  (endValue_empty_iff_no_end _ fun e he h => hfull e he (by simp [h])).mpr fun e he hlen =>
    hno e he ((hprefix e he).eq_of_length hlen.symm).symm

/-- A reverse find has no result when no key matches. -/
private theorem reverseFind_none_of_no_mem {pairs : List (ByteArray × ByteArray)}
    {key : ByteArray} (hno : ∀ pair ∈ pairs, pair.1 ≠ key) :
    pairs.reverse.find? (fun pair => pair.1 == key) = none := by
  apply List.find?_eq_none.mpr
  intro pair hmem
  simpa using hno pair (List.mem_reverse.mp hmem)

/-- A write at the prefix sets its value, and writes below it leave that value unchanged. -/
theorem endValue_applyPathWrites {obj writes : List (List Nibble × ByteArray)}
    {pre : List Nibble} (honest : Honest obj pre.length) (hpre : ∀ entry ∈ obj, pre <+: entry.1)
    (hwrites : ∀ entry ∈ writes, pre <+: entry.1) (hdistinct : (writes.map Prod.fst).Nodup) :
    endValue (applyPathWrites obj writes) pre.length =
      match writes.find? (fun entry => entry.1 == pre) with
      | some (_, value) => value
      | none => endValue obj pre.length := by
  classical
  let encodePair : List Nibble × ByteArray → ByteArray × ByteArray :=
    fun entry => (nibbleListToCompact entry.1 false, entry.2)
  let pairs := (obj ++ writes).map encodePair
  let key := nibbleListToCompact pre false
  change endValue ((setPairs pairs).filterMap decodePathPair) pre.length = _
  have houtput : Honest ((setPairs pairs).filterMap decodePathPair) pre.length := by
    change Honest (applyPathWrites obj writes) pre.length
    exact honest_applyPathWrites hpre hwrites
  have houtputPrefix : ∀ entry ∈ (setPairs pairs).filterMap decodePathPair,
      pre <+: entry.1 := by
    intro entry hmem
    obtain ⟨encoded, hencoded, hdecode⟩ := List.mem_filterMap.mp hmem
    obtain ⟨source, hsource, hkey, hvalue⟩ := setPairs_origin hencoded
    obtain ⟨original, horiginal, hsourceEq⟩ := List.mem_map.mp hsource
    obtain ⟨isLeaf, hdecodeKey, hdecodeValue⟩ := decodePathPair_spec hdecode
    have horiginalPrefix : pre <+: original.1 := by
      rcases List.mem_append.mp horiginal with hobj | hwritesMem
      · exact hpre original hobj
      · exact hwrites original hwritesMem
    have hsourceKey : source.1 = nibbleListToCompact original.1 false := by
      simpa [encodePair] using (congrArg Prod.fst hsourceEq).symm
    have hcompact : nibbleListToCompact original.1 false =
        nibbleListToCompact entry.1 isLeaf := by
      exact hsourceKey.symm.trans (hkey.trans hdecodeKey)
    exact (nibbleListToCompact_injective hcompact).1 ▸ horiginalPrefix
  have hobjPaths : (obj.map Prod.fst).Nodup :=
    nodup_paths_of_distinct_prefix honest.distinct
  have hobjKeys : ((obj.map encodePair).map Prod.fst).Nodup := by
    simpa [encodePair, List.map_map, Function.comp_def] using
      nodup_map_of_injective (fun _ _ h => (nibbleListToCompact_injective h).1) hobjPaths
  have hwriteKeys : ((writes.map encodePair).map Prod.fst).Nodup := by
    simpa [encodePair, List.map_map, Function.comp_def] using
      nodup_map_of_injective (fun _ _ h => (nibbleListToCompact_injective h).1) hdistinct
  have htarget : ∀ entry ∈ (setPairs pairs).filterMap decodePathPair, entry.1 = pre →
      (key, entry.2) ∈ setPairs pairs ∧
        ((pairs.reverse.find? (fun pair => pair.1 == key)).map Prod.snd).getD .empty =
          entry.2 := by
    rintro ⟨path, value⟩ hmem rfl
    obtain ⟨encoded, hencoded, hdecode⟩ := List.mem_filterMap.mp hmem
    obtain ⟨source, hsource, hkey', hvalue'⟩ := setPairs_origin hencoded
    obtain ⟨original, horiginal, hsourceEq⟩ := List.mem_map.mp hsource
    obtain ⟨isLeaf, hdecodeKey, hdecodeValue⟩ := decodePathPair_spec hdecode
    have hsourceKey : source.1 = nibbleListToCompact original.1 false := by
      simpa [encodePair] using (congrArg Prod.fst hsourceEq).symm
    have hpath : original.1 = path :=
      (nibbleListToCompact_injective (hsourceKey.symm.trans (hkey'.trans hdecodeKey))).1
    have hencodedKey : encoded.1 = key :=
      hkey'.symm.trans (hsourceKey.trans (by simp [hpath, key]))
    have hencodedEq : encoded = (key, value) := by
      exact Prod.ext hencodedKey hdecodeValue
    constructor
    · simpa [hencodedEq] using hencoded
    · simpa [hencodedEq] using (setPairs_mem_iff_last.mp hencoded).2
  have hmemOut : ∀ value, (key, value) ∈ setPairs pairs →
      (pre, value) ∈ (setPairs pairs).filterMap decodePathPair := by
    intro value hset
    refine List.mem_filterMap.mpr ⟨(key, value), hset, ?_⟩
    unfold decodePathPair
    rw [show key = nibbleListToCompact pre false by rfl, compactToNibbleList_nibbleListToCompact]
    rfl
  cases hfind : writes.find? (fun entry => entry.1 == pre) with
  | some found =>
    obtain ⟨foundPath, foundValue⟩ := found
    have hpred := List.find?_some hfind
    have hpath : foundPath = pre := beq_iff_eq.mp (by simpa using hpred)
    have hmem : (foundPath, foundValue) ∈ writes := List.mem_of_find?_eq_some hfind
    have hwriteMem : (pre, foundValue) ∈ writes := by simpa [hpath] using hmem
    have hpairMem : (key, foundValue) ∈ writes.map encodePair := by
      apply List.mem_map.mpr
      refine ⟨(pre, foundValue), hwriteMem, ?_⟩
      rfl
    have hwriteFind : (writes.map encodePair).reverse.find?
        (fun pair => pair.1 == key) = some (key, foundValue) := by
      exact (find_reverse_eq_some_iff hwriteKeys _).mpr hpairMem
    have hfindAll : pairs.reverse.find? (fun pair => pair.1 == key) =
        some (key, foundValue) := by
      simp [pairs, List.reverse_append, hwriteFind]
    by_cases hvalue : foundValue.size = 0
    · have hno : ∀ entry ∈ (setPairs pairs).filterMap decodePathPair, entry.1 ≠ pre := by
        rintro ⟨path, value⟩ hentry hpath
        obtain ⟨hset, hlast⟩ := htarget _ hentry hpath
        have hnonempty := size_ne_zero_of_mem_setPairs hset
        apply hnonempty
        have hlast' : foundValue = value := by
          simpa [hfindAll] using hlast
        simpa [hlast'] using hvalue
      have hempty := endValue_of_no_mem (obj := (setPairs pairs).filterMap decodePathPair)
        (honest_applyPathWrites hpre hwrites).full hno houtputPrefix
      have hvempty : foundValue = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hvalue
      simpa [hfind, hvempty] using hempty
    · have hset : (key, foundValue) ∈ setPairs pairs := by
        apply setPairs_mem_iff_last.mpr
        refine ⟨hvalue, ?_⟩
        simp [hfindAll]
      simpa [hfind] using endValue_of_mem (hmemOut _ hset) houtputPrefix houtput.distinct
  | none =>
    have hwriteNo : ∀ entry ∈ writes, entry.1 ≠ pre := by
      intro entry hmem hpath
      have hpred : entry.1 == pre := by simp [hpath]
      have hnone := List.find?_eq_none.mp hfind (entry.1, entry.2) hmem
      exact hnone hpred
    cases hobjFind : obj.find? (fun entry => entry.1 == pre) with
    | some found =>
      obtain ⟨foundPath, foundValue⟩ := found
      have hpred := List.find?_some hobjFind
      have hpath : foundPath = pre := beq_iff_eq.mp (by simpa using hpred)
      have hmem : (foundPath, foundValue) ∈ obj := List.mem_of_find?_eq_some hobjFind
      have hobjMem : (pre, foundValue) ∈ obj := by simpa [hpath] using hmem
      have hpairMem : (key, foundValue) ∈ obj.map encodePair := by
        apply List.mem_map.mpr
        refine ⟨(pre, foundValue), hobjMem, ?_⟩
        rfl
      have hobjFind' : (obj.map encodePair).reverse.find?
          (fun pair => pair.1 == key) = some (key, foundValue) := by
        exact (find_reverse_eq_some_iff hobjKeys _).mpr hpairMem
      have hwriteFind : (writes.map encodePair).reverse.find?
          (fun pair => pair.1 == key) = none := by
        apply reverseFind_none_of_no_mem
        intro pair hpair heq
        obtain ⟨entry, hentry, hpairEq⟩ := List.mem_map.mp hpair
        have hpairKey : pair.1 = nibbleListToCompact entry.1 false := by
          simpa [encodePair] using (congrArg Prod.fst hpairEq).symm
        have hcompact : nibbleListToCompact entry.1 false =
            nibbleListToCompact pre false := by
          exact hpairKey.symm.trans heq
        exact hwriteNo entry hentry (nibbleListToCompact_injective hcompact).1
      have hfindAll : pairs.reverse.find? (fun pair => pair.1 == key) =
          some (key, foundValue) := by
        simp [pairs, List.reverse_append, hwriteFind, hobjFind']
      have hset : (key, foundValue) ∈ setPairs pairs := by
        apply setPairs_mem_iff_last.mpr
        refine ⟨honest.full (pre, foundValue) hobjMem, ?_⟩
        simp [hfindAll]
      have hnew := endValue_of_mem (hmemOut _ hset) houtputPrefix houtput.distinct
      have hold := endValue_of_mem hobjMem hpre honest.distinct
      exact hnew.trans hold.symm
    | none =>
      have hobjNo : ∀ entry ∈ obj, entry.1 ≠ pre := by
        intro entry hmem hpath
        have hpred : entry.1 == pre := by simp [hpath]
        have hnone := List.find?_eq_none.mp hobjFind (entry.1, entry.2) hmem
        exact hnone hpred
      have hno : ∀ entry ∈ (setPairs pairs).filterMap decodePathPair, entry.1 ≠ pre := by
        rintro ⟨path, value⟩ hentry hpath
        obtain ⟨hset, hlast⟩ := htarget _ hentry hpath
        have hnonempty := size_ne_zero_of_mem_setPairs hset
        apply hnonempty
        have hfindNone : pairs.reverse.find? (fun pair => pair.1 == key) = none := by
          apply reverseFind_none_of_no_mem
          intro pair hpair heq'
          obtain ⟨entry', hentry', hpairEq⟩ := List.mem_map.mp hpair
          have hpairKey : pair.1 = nibbleListToCompact entry'.1 false := by
            simpa [encodePair] using (congrArg Prod.fst hpairEq).symm
          have hsame := (nibbleListToCompact_injective (hpairKey.symm.trans heq')).1
          rcases List.mem_append.mp hentry' with hobjMem | hwritesMem
          · exact hobjNo entry' hobjMem hsame
          · exact hwriteNo entry' hwritesMem hsame
        rw [hfindNone] at hlast
        simpa using hlast.symm
      have hnew := endValue_of_no_mem (obj := (setPairs pairs).filterMap decodePathPair)
        (honest_applyPathWrites hpre hwrites).full hno houtputPrefix
      have hold := endValue_of_no_mem honest.full hobjNo hpre
      exact hnew.trans hold.symm

/-- Equal child results and equal values give equal parent results for honest maps. -/
private theorem patricialize_eq_of_sub_eq_of_endValue_eq (hash : ByteArray → Hash32)
    {a b : List (List Nibble × ByteArray)} {level : Nat}
    (ha : Honest a level) (hb : Honest b level)
    (hsub : ∀ i : Nibble, patricialize hash (sub a level i) (level + 1) =
      patricialize hash (sub b level i) (level + 1)) (hend : endValue a level = endValue b level) :
    patricialize hash a level = patricialize hash b level := by
  classical
  let buildA : Nibble → Except RlpError (Option InternalNode) := fun i =>
    patricialize hash (sub a level i) (level + 1)
  let buildB : Nibble → Except RlpError (Option InternalNode) := fun i =>
    patricialize hash (sub b level i) (level + 1)
  have hbuild : ∀ i : Nibble, buildA i = buildB i := by
    intro i
    exact hsub i
  have hnorm :
      ((patricialize hash a level).map (fun x => Option.map Child.node x)).mapError
          WitnessError.rlp =
        ((patricialize hash b level).map (fun x => Option.map Child.node x)).mapError
          WitnessError.rlp := by
    by_cases hall : ∀ i : Nibble, ∃ node, buildA i = .ok node
    · choose children hchildren using hall
      have hchildrenB : ∀ i : Nibble, buildB i = .ok (children i) := by
        intro i
        rw [← hbuild i, hchildren i]
      rw [← (normalize_patricialize hash [] ha).1 children hchildren,
        ← (normalize_patricialize hash [] hb).1 children hchildrenB]
      simp [hend]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hall
      cases herr : buildA i with
      | error err =>
        have herrB : buildB i = .error err := by rw [← hbuild i, herr]
        rcases (normalize_patricialize hash [] ha).2 ⟨i, err, herr⟩ with ⟨errorA, hmapA, hparentA⟩
        rcases (normalize_patricialize hash [] hb).2 ⟨i, err, herrB⟩ with ⟨errorB, hmapB, hparentB⟩
        have hmap : mapMVector (fun i => (buildA i).bind (encodeInternalNode hash))
            (List.finRange 16) =
            mapMVector (fun i => (buildB i).bind (encodeInternalNode hash)) (List.finRange 16) := by
          apply mapMVector_congr
          intro j hj
          rw [hbuild j]
        have he : errorA = errorB := by
          apply Except.error.inj
          rw [hmapA, hmapB] at hmap
          exact hmap
        rw [hparentA, hparentB, he]
      | ok node => exact (hi ⟨node, herr⟩).elim
  cases hpa : patricialize hash a level with
  | error errorA =>
    cases hpb : patricialize hash b level with
    | error errorB =>
      rw [hpa, hpb] at hnorm
      have he : WitnessError.rlp errorA = WitnessError.rlp errorB := Except.error.inj hnorm
      injection he with he'
      subst errorB
      rfl
    | ok builtB =>
      rw [hpa, hpb] at hnorm
      cases hnorm
  | ok builtA =>
    cases hpb : patricialize hash b level with
    | error errorB =>
      rw [hpa, hpb] at hnorm
      cases hnorm
    | ok builtB =>
      rw [hpa, hpb] at hnorm
      have hm : Option.map Child.node builtA = Option.map Child.node builtB :=
        Except.ok.inj hnorm
      cases builtA <;> cases builtB <;> simp_all

/-- A shared prefix can be stripped before or after applying the writes. -/
private theorem strip_liveEntries {obj writes : List (List Nibble × ByteArray)}
    {pre : List Nibble} (ho : ∀ e ∈ obj, pre <+: e.1) (hw : ∀ e ∈ writes, pre <+: e.1) :
    liveEntries (strip pre.length obj) (strip pre.length writes) =
      strip pre.length (liveEntries obj writes) := by
  have he : obj.filter (fun e => !(writes.any fun w =>
        w.1.drop pre.length == e.1.drop pre.length)) =
      obj.filter (fun e => !(writes.any fun w => w.1 == e.1)) := by
    apply List.filter_congr
    intro e h
    have hh : writes.any (fun w => w.1.drop pre.length == e.1.drop pre.length) =
        writes.any (fun w => w.1 == e.1) := by
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, List.any_eq_true]
      apply exists_congr
      intro w
      apply and_congr_right
      intro hm
      obtain ⟨a, ha⟩ := ho e h
      obtain ⟨b, hb⟩ := hw w hm
      simp [← ha, ← hb]
    rw [hh]
  simp only [liveEntries, strip, List.filter_map, List.any_map, Function.comp_def, he,
    List.map_append, List.filter_append]

/-- A direct build from stripped entries gives the node of the full updated map. -/
private theorem rebuildSmall_eq (hash : ByteArray → Hash32)
    {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble}
    (honest : Honest obj pre.length) (ho : ∀ e ∈ obj, pre <+: e.1)
    (hw : ∀ e ∈ writes, pre <+: e.1) (hd : (writes.map Prod.fst).Nodup) :
    rebuildSmall hash (strip pre.length obj) (strip pre.length writes) =
      ((patricialize hash (applyPathWrites obj writes) pre.length).map
        (·.map Child.node)).mapError WitnessError.rlp := by
  have hp := applyPathWrites_perm_liveEntries
    (nodup_paths_of_distinct_prefix honest.distinct) hd
  have hu := honest_applyPathWrites ho hw
  rw [rebuildSmall, strip_liveEntries ho hw, patricialize_strip,
    patricialize_perm hash hp hu.distinct]
  exact fun e he => hu.long e (hp.mem_iff.mpr he)

/-- A covered slot either takes a branch step or builds the updated map directly. -/
theorem rebuildAt_eq_step_or_patricialize (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (fuel : Nat)
    {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble} {slot : Option Child}
    (honest : Honest obj pre.length) (ho : ∀ e ∈ obj, pre <+: e.1)
    (hw : ∀ e ∈ writes, pre <+: e.1) (hd : (writes.map Prod.fst).Nodup)
    (hr : Represents hash obj pre.length slot) :
    let child := slot.getD (.held (.bytes .empty))
    rebuildAt hash nodes fuel child pre writes = rebuildStep hash nodes fuel child pre writes ∨
      rebuildAt hash nodes fuel child pre writes =
        ((patricialize hash (applyPathWrites obj writes) pre.length).map
          (·.map Child.node)).mapError WitnessError.rlp := by
  intro child
  cases fuel with
  | zero =>
    left
    rw [rebuildAt, rebuild, rebuildWith.eq_def]
    rfl
  | succ fuel =>
    by_cases hne : writes = []
    · subst writes
      left
      rw [rebuildAt, rebuild, rebuildWith.eq_def]
      rfl
    have hs : strip pre.length writes ≠ [] := by simpa [strip] using hne
    rw [← rebuildSmall_eq hash honest ho hw hd]
    dsimp only [child, rebuildAt]
    cases slot with
    | none =>
      have he : obj = [] := hr
      subst obj
      right
      rw [rebuild, rebuildWith.eq_def]
      simp only [List.isEmpty_iff, hs, ↓reduceIte, Option.getD_none]
      rfl
    | some c =>
      simp only [Option.getD_some]
      have hchild : c ≠ .held (.bytes .empty) := by
        rintro rfl
        obtain ⟨_, _, he⟩ := hr
        exact encodeInternalNode_some_ne_empty he rfl
      rw [← rebuildBranch_eq_step hash nodes fuel c hw hne hchild]
      cases c with
      | held item =>
        left
        obtain ⟨_, _, he⟩ := hr
        rw [rebuild, rebuildWith.eq_def]
        cases item with
        | bytes b =>
          have h : b.size ≠ 0 := fun hz => encodeInternalNode_some_ne_empty he
            (congrArg Item.bytes (ByteArray.size_eq_zero_iff.mp hz))
          simp only [List.isEmpty_iff, hs, ↓reduceIte, h]
        | list => simp only [List.isEmpty_iff, hs, ↓reduceIte]
      | node n =>
        cases n with
        | branch =>
          left
          rw [rebuild, rebuildWith.eq_def]
          simp only [List.isEmpty_iff, hs, ↓reduceIte]
        | extension => exact .inl (rebuild_extension hash nodes fuel _ _ _ hs)
        | leaf path value =>
          right
          rw [rebuild, rebuildWith.eq_def]
          simp only [List.isEmpty_iff, hs, ↓reduceIte]
          change patricialize hash obj pre.length = .ok (some (.leaf path value)) at hr
          cases built_of_patricialize hash hr with
          | leaf key v he =>
            rw [he]
            rfl

/-- A rebuild can return a held hash only if the original slot held that hash. -/
theorem rebuild_held_hash_eq_input (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) {fuel : Nat} {slot : Option Child}
    {pre : List Nibble} {writes : List (List Nibble × ByteArray)} {digest : Hash32}
    (h : rebuildAt hash nodes fuel (slot.getD (.held (.bytes .empty))) pre writes =
      .ok (some (.held (.bytes ⟨digest.toArray⟩)))) :
    slot = some (.held (.bytes ⟨digest.toArray⟩)) := by
  have he := rebuild_held hash nodes h
  cases slot with
  | some c => exact congrArg some he
  | none =>
    have hs := congrArg ByteArray.size (Item.bytes.inj (Child.held.inj he))
    simp [size_hashBytes] at hs

/-- `rebuild` represents the updated submap.

A result equal to its input preserves the node built from the submap. -/
private theorem rebuild_or_step_represents (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
    (nodes : List ByteArray) :
    ∀ (fuel : Nat) {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble}
      {slot result : Option Child}, Honest obj pre.length →
      (∀ entry ∈ obj, pre <+: entry.1) → (∀ entry ∈ writes, pre <+: entry.1) →
      (writes.map Prod.fst).Nodup → longestPath writes - pre.length < fuel →
      Represents hash obj pre.length slot → (slot ≠ none ∨ writes ≠ []) →
      HeldHashInTrie hash trie obj pre.length slot →
      (∀ budget path below, proofBelow hash budget obj pre.length path = .ok below →
        ∀ encoded ∈ below, encoded ∈ trieNodes hash trie) →
      (rebuildAt hash (readSet hash r nodes) fuel (slot.getD (.held (.bytes .empty))) pre writes =
        .ok result ∨
       rebuildStep hash (readSet hash r nodes) fuel (slot.getD (.held (.bytes .empty))) pre writes =
        .ok result) →
      (Represents hash (applyPathWrites obj writes) pre.length result ∧
        (result = slot → patricialize hash (applyPathWrites obj writes) pre.length =
          patricialize hash obj pre.length)) ∨
      WitnessCrossCollision hash trie r nodes := by
  classical
  intro fuel obj writes pre slot result honest hpre hwrites hdistinct hfuel hrep hcalled hheld
    hbelow hrebuild
  induction fuel generalizing slot result obj writes pre with
  | zero => omega
  | succ fuel ih =>
    have hcases : rebuildStep hash (readSet hash r nodes) (fuel + 1)
          (slot.getD (.held (.bytes .empty))) pre writes = .ok result ∨
        ((patricialize hash (applyPathWrites obj writes) pre.length).map
          (·.map Child.node)).mapError WitnessError.rlp = .ok result := by
      rcases hrebuild with h | h
      · rcases rebuildAt_eq_step_or_patricialize hash (readSet hash r nodes) (fuel + 1)
          honest hpre hwrites hdistinct hrep with he | he
        · exact .inl (he.symm.trans h)
        · exact .inr (he.symm.trans h)
      · exact .inl h
    rcases hcases with hrebuild | hsmall
    case inr =>
      cases hp : patricialize hash (applyPathWrites obj writes) pre.length with
      | error => rw [hp] at hsmall; cases hsmall
      | ok n =>
        rw [hp] at hsmall
        have he : result = n.map Child.node := (Except.ok.inj hsmall).symm
        subst result
        left
        have hn : Represents hash (applyPathWrites obj writes) pre.length (n.map Child.node) := by
          cases n with
          | none =>
            cases built_of_patricialize hash hp with
            | none h => exact h
          | some node => exact hp
        refine ⟨hn, ?_⟩
        rintro rfl
        cases n with
        | none =>
          have hnil : obj = [] := hrep
          rw [hnil, patricialize_nil]
        | some node => exact Eq.symm hrep
    simp only [rebuildStep] at hrebuild
    cases hwrite : writes with
    | nil =>
      subst writes
      simp at hrebuild
      have hresult : result = some (slot.getD (.held (.bytes .empty))) := by
        exact (Except.ok.inj hrebuild).symm
      have hperm := applyPathWrites_nil_perm honest.distinct honest.full
      have hnewHonest : Honest (applyPathWrites obj []) pre.length :=
        honest_applyPathWrites (writes := []) hpre (by simp)
      cases hslot : slot with
      | none =>
        simp [hslot] at hcalled
      | some child =>
        rw [hresult, hslot]
        simp only [Option.getD_some]
        exact .inl ⟨represents_perm hash hperm.symm honest.distinct (hslot ▸ hrep),
          fun _ => patricialize_perm hash hperm hnewHonest.distinct⟩
    | cons write writesTail =>
      subst writes
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hrebuild
      obtain ⟨view, hview, hnext⟩ := bind_ok_iff.mp hrebuild
      have hviewRep :
          (∃ oldChildren oldValue,
            view = (oldChildren, oldValue) ∧ oldValue = endValue obj pre.length ∧
              ∀ i : Nibble,
                Represents hash (sub obj pre.length i) (pre.length + 1) oldChildren[i]) ∨
            WitnessCrossCollision hash trie r nodes := by
        cases hslot : slot with
        | none =>
          have hrep' : Represents hash obj pre.length (none : Option Child) := by
            simpa [hslot] using hrep
          have hheld' : HeldHashInTrie hash trie obj pre.length (none : Option Child) := by
            simpa [hslot] using hheld
          exact childBranchView_represents (slot := (none : Option Item))
            hash trie r nodes honest hrep' hheld'
            (by simpa [hslot] using hview)
        | some child =>
          cases child with
          | held item =>
            have hrep' : Represents hash obj pre.length (some (.held item)) := by
              simpa [hslot] using hrep
            have hheld' : HeldHashInTrie hash trie obj pre.length (some (.held item)) := by
              simpa [hslot] using hheld
            exact childBranchView_represents (slot := (some item : Option Item))
              hash trie r nodes honest hrep' hheld'
              (by simpa [hslot] using hview)
          | node node =>
            have hrep' := hrep
            rw [hslot] at hrep'
            change patricialize hash obj pre.length = .ok (some node) at hrep'
            have hview' : branchView node = .ok view := by
              simpa [hslot, childBranchView, childBranchViewWith, readChildWith] using hview
            obtain ⟨hvalue, hchildren'⟩ := branchView_represents hash honest hrep' hview'
            exact .inl ⟨view.1, view.2, rfl, hvalue, hchildren'⟩
      cases hviewRep with
      | inr hcollision => exact .inr hcollision
      | inl hviewRep =>
        rcases hviewRep with ⟨oldChildren, oldValue, rfl, holdValue, holdChildren⟩
        let below : Nibble → List (List Nibble × ByteArray) := fun nibble =>
          (write :: writesTail).filter fun entry =>
            match entry.1.drop pre.length with
            | next :: _ => next = nibble
            | [] => false
        let newValue : ByteArray :=
          match (write :: writesTail).find? (fun entry => entry.1 == pre) with
          | some (_, value) => value
          | none => oldValue
        obtain ⟨newChildren, hmap, hresult⟩ := bind_ok_iff.mp hnext
        let typedChildren : Vector (Option Child) 16 := newChildren.cast (by simp)
        by_cases hcross : WitnessCrossCollision hash trie r nodes
        · exact .inr hcross
        apply Or.inl
        obtain ⟨parent, hparent, _⟩ := ((represents_iff hash obj pre.length slot).mp hrep).2
        have hheldChild := fun i => (heldHashInTrie_of_childBranchView hash trie r nodes
          honest hrep hheld hbelow hview i).resolve_right hcross
        have hstep : ∀ i : Nibble,
            (if (below i).isEmpty then .ok oldChildren[i] else
              rebuildAt hash (readSet hash r nodes) fuel
                (oldChildren[i].getD (.held (.bytes .empty))) (pre ++ [i]) (below i)) =
              .ok typedChildren[i] := by
          intro i
          have hi := mapMVector_ok _ hmap i.val (by simp)
          cases hc : oldChildren[i] <;>
            simpa [hc, typedChildren, below, pure, Except.pure] using! hi
        have hchildren := rebuild_children_represents hash honest hpre hwrites holdChildren
          (newChildren := typedChildren) (fun i hempty => by
            have hi := hstep i
            change below i = [] at hempty
            rw [hempty] at hi
            exact (Except.ok.inj hi).symm) (fun i hnonempty => by
            change below i ≠ [] at hnonempty
            have hi := hstep i
            simp only [List.isEmpty_iff, ite_false, hnonempty] at hi
            have hrec := ih (by simpa using honest_sub honest i)
              (prefix_sub (nibble := i) hpre) (prefix_below hwrites)
              ((List.filter_sublist.map Prod.fst).nodup hdistinct)
              (by simpa using longestPath_filter_sub_lt_fuel hwrites hnonempty hfuel)
              (by simpa using holdChildren i) (.inr hnonempty)
              (by simpa using hheldChild i) (fun budget path below hp => by
                apply proofBelow_sub_mem_trieNodes hash trie honest hparent hbelow i
                simpa using hp) (.inl hi)
            simpa using hrec.resolve_right hcross)
        have hnewHonest := honest_applyPathWrites hpre hwrites
        have hend : endValue (applyPathWrites obj (write :: writesTail)) pre.length =
            newValue := by
          simpa only [newValue, holdValue] using
            endValue_applyPathWrites honest hpre hwrites hdistinct
        simp only [Bool.and_eq_true, decide_eq_true_eq, pure, Except.pure] at hresult
        rcases ite_eq_iff.mp hresult with ⟨⟨hv', hc⟩, hresult⟩ | ⟨_, hresult⟩
        · change oldValue = newValue at hv'
          have hc' : oldChildren = typedChildren := Vector.toArray_inj.mp hc
          have hb := patricialize_eq_of_sub_eq_of_endValue_eq hash hnewHonest honest
            (fun i => (hchildren i).2 (by rw [hc'])) (hend.trans (hv'.symm.trans holdValue))
          refine ⟨?_, fun _ => hb⟩
          cases slot with
          | none =>
            have hr : none = result := Except.ok.inj hresult
            subst result
            have he : obj = [] := hrep
            have hnil : patricialize hash obj pre.length = .ok none := by
              rw [he, patricialize_nil]
            cases built_of_patricialize hash (hb.trans hnil) with
            | none h => exact h
          | some c =>
            have hr : result = some c := by
              cases c with
              | node n => exact (Except.ok.inj hresult).symm
              | held item =>
                cases item with
                | list xs => exact (Except.ok.inj hresult).symm
                | bytes bs =>
                  obtain ⟨n, _, hn⟩ := hrep
                  have hne : bs.size ≠ 0 := fun h =>
                    encodeInternalNode_some_ne_empty hn (congrArg Item.bytes
                      (ByteArray.size_eq_zero_iff.mp h))
                  simpa [hne] using hresult.symm
            subst result
            cases c with
            | node n => exact hb.trans hrep
            | held item =>
              obtain ⟨n, hp, he⟩ := hrep
              exact ⟨n, hb.trans hp, he⟩
        · change normalize hash _ typedChildren newValue = .ok result at hresult
          rw [← hend] at hresult
          have hsurvivor : ∀ i : Nibble, HeldHashInTrie hash trie
              (sub (applyPathWrites obj (write :: writesTail)) pre.length i)
              (pre.length + 1) typedChildren[i] := by
            intro i n encoded hp he hheldNew
            have hi := hstep i
            have hsame : oldChildren[i] = typedChildren[i] := by
              split at hi
              · exact Except.ok.inj hi
              · rw [hheldNew] at hi
                exact (rebuild_held_hash_eq_input hash _ hi).trans hheldNew.symm
            rw [(hchildren i).2 hsame.symm] at hp
            exact hheldChild i n encoded hp he (hsame.trans hheldNew)
          have hnew := (normalize_represents hash trie r nodes hnewHonest typedChildren
            (fun i => (hchildren i).1) (fun _ i _ => hsurvivor i) hresult).resolve_right hcross
          refine ⟨hnew, ?_⟩
          intro heq
          subst result
          cases slot with
          | none =>
            have h1 : applyPathWrites obj (write :: writesTail) = [] := hnew
            have h2 : obj = [] := hrep
            rw [h2] at h1
            rw [h2, h1]
          | some c =>
            cases c with
            | node n => exact Eq.trans hnew (Eq.symm hrep)
            | held item => exact (normalize_ne_held hash _ _ _ item hresult).elim

/-- `rebuild` represents the updated submap.

A result equal to its input preserves the node built from the submap. -/
theorem rebuild_represents_aux (hash : ByteArray → Hash32) (trie : Trie) (r : Hash32)
    (nodes : List ByteArray) :
    ∀ (fuel : Nat) {obj writes : List (List Nibble × ByteArray)} {pre : List Nibble}
      {slot result : Option Child}, Honest obj pre.length →
      (∀ entry ∈ obj, pre <+: entry.1) → (∀ entry ∈ writes, pre <+: entry.1) →
      (writes.map Prod.fst).Nodup → longestPath writes - pre.length < fuel →
      Represents hash obj pre.length slot → (slot ≠ none ∨ writes ≠ []) →
      HeldHashInTrie hash trie obj pre.length slot →
      (∀ budget path below, proofBelow hash budget obj pre.length path = .ok below →
        ∀ encoded ∈ below, encoded ∈ trieNodes hash trie) →
      rebuildAt hash (readSet hash r nodes) fuel (slot.getD (.held (.bytes .empty))) pre writes =
        .ok result →
      (Represents hash (applyPathWrites obj writes) pre.length result ∧
        (result = slot → patricialize hash (applyPathWrites obj writes) pre.length =
          patricialize hash obj pre.length)) ∨
      WitnessCrossCollision hash trie r nodes := by
  intro fuel obj writes pre slot result honest ho hw hd hf hr hc hh hb h
  exact rebuild_or_step_represents hash trie r nodes fuel honest ho hw hd hf hr hc hh hb (.inl h)

/-- Equal branch views give the same rebuild unless each walk keeps its original root. -/
private theorem rebuild_of_view_eq (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    {r : Hash32} {node : Option InternalNode} {fuel : Nat} {write : List Nibble × ByteArray}
    {rest : List (List Nibble × ByteArray)} {result : Option Child}
    (hv : childBranchView nodes (.held (.bytes ⟨r.toArray⟩)) =
      childBranchView nodes (match node with
        | none => .held (.bytes .empty)
        | some n => .node n))
    (h : rebuildStep hash nodes (fuel + 1) (.held (.bytes ⟨r.toArray⟩)) [] (write :: rest) =
      .ok result) :
    let original := match node with
      | none => Child.held (.bytes .empty)
      | some n => Child.node n
    ∃ out, rebuildStep hash nodes (fuel + 1) original [] (write :: rest) = .ok out ∧
      (out = result ∨ out = node.map Child.node ∧ result = some (.held (.bytes ⟨r.toArray⟩))) := by
  intro original
  have he : childBranchView nodes (.held (.bytes ⟨r.toArray⟩)) =
      childBranchView nodes original := by cases node <;> exact hv
  simp only [rebuildStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, he] at h ⊢
  obtain ⟨⟨children, value⟩, hview, h⟩ := bind_ok_iff.mp h
  obtain ⟨newChildren, hmap, h⟩ := bind_ok_iff.mp h
  rcases ite_eq_iff.mp h with ⟨same, h⟩ | ⟨changed, h⟩
  ·
    refine ⟨node.map Child.node, bind_ok_iff.mpr ⟨_, hview, bind_ok_iff.mpr ⟨_, hmap, ?_⟩⟩,
      .inr ⟨rfl, ?_⟩⟩
    · rw [ite_eq_left same]
      cases node <;> rfl
    · simpa [size_hashBytes, pure, Except.pure] using h.symm
  · refine ⟨result, bind_ok_iff.mpr ⟨_, hview, bind_ok_iff.mpr ⟨_, hmap, ?_⟩⟩, .inl rfl⟩
    rw [ite_eq_right changed]
    exact h

/-- Each last write belongs to the original batch. -/
theorem lastWrites_subset (writes : List (ByteArray × ByteArray)) : lastWrites writes ⊆ writes := by
  induction writes with
  | nil => exact List.Subset.refl _
  | cons first rest ih =>
    unfold lastWrites
    split
    · exact fun _ hm => List.mem_cons_of_mem _ (ih hm)
    · exact List.cons_subset_cons _ ih

/-- Keeping the last write for each key leaves distinct keys. -/
private theorem nodup_lastWrites (writes : List (ByteArray × ByteArray)) :
    ((lastWrites writes).map Prod.fst).Nodup := by
  induction writes with
  | nil => simp [lastWrites]
  | cons first rest ih =>
    by_cases hany : rest.any (fun other => sameBytes other.1 first.1)
    · simpa [lastWrites, hany] using ih
    simp only [lastWrites, hany]
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
    exact hany (List.any_eq_true.mpr
      ⟨entry, lastWrites_subset rest hentry, (sameBytes_iff _ _).mpr heq⟩)

/-- An injective path map commutes with a batch of writes up to permutation. -/
theorem path_setPairs_perm
    {base writes : List (ByteArray × ByteArray)}
    (path : ByteArray → List Nibble)
    (hinjective : ∀ a, a ∈ base.map Prod.fst ++ writes.map Prod.fst → ∀ b,
      b ∈ base.map Prod.fst ++ writes.map Prod.fst → path a = path b → a = b) :
    List.Perm
      ((setPairs (base ++ writes)).map fun entry => (path entry.1, entry.2))
      (applyPathWrites (base.map fun entry => (path entry.1, entry.2))
        ((lastWrites writes).map fun entry => (path entry.1, entry.2))) := by
  let compactKey : ByteArray → ByteArray := fun key =>
    nibbleListToCompact (path key) false
  let compactPair : ByteArray × ByteArray → ByteArray × ByteArray := fun entry =>
    (compactKey entry.1, entry.2)
  let pathPair : ByteArray × ByteArray → List Nibble × ByteArray := fun entry =>
    (path entry.1, entry.2)
  have hfindMap : ∀ (f : ByteArray → ByteArray)
      (pairs : List (ByteArray × ByteArray))
      (hinjective : ∀ a, a ∈ pairs.map Prod.fst → ∀ b, b ∈ pairs.map Prod.fst →
        f a = f b → a = b) (key : ByteArray), key ∈ pairs.map Prod.fst →
      ((pairs.map fun entry => (f entry.1, entry.2)).reverse.find?
          (fun entry => entry.1 == f key)) =
        (pairs.reverse.find? (fun entry => entry.1 == key)).map
          (fun entry => (f entry.1, entry.2)) := by
    intro f pairs hinjective key hkey
    rw [← List.map_reverse, List.find?_map]
    apply congrArg (Option.map _)
    apply List.find?_congr
    intro entry hentry
    have hmem := List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mp hentry)
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨hinjective _ hmem _ hkey, congrArg f⟩
  have hsetMap : ∀ (f : ByteArray → ByteArray)
      (pairs : List (ByteArray × ByteArray))
      (hinjective : ∀ a, a ∈ pairs.map Prod.fst → ∀ b, b ∈ pairs.map Prod.fst →
        f a = f b → a = b),
      List.Perm
        ((setPairs pairs).map fun entry => (f entry.1, entry.2))
        (setPairs (pairs.map fun entry => (f entry.1, entry.2))) := by
    intro f pairs hinjective
    have hsourceNodup : (setPairs pairs).Nodup :=
      nodup_of_map _ (nodup_keys_setPairs pairs)
    have hkeysPair : List.Pairwise (fun a b : ByteArray × ByteArray => f a.1 ≠ f b.1)
        (setPairs pairs) :=
      (List.pairwise_map.mp (nodup_keys_setPairs pairs)).imp_of_mem
        (fun {a b} ha hb hne => by
          obtain ⟨source, hsource, hkey, _⟩ := setPairs_origin ha
          have ha' : a.1 ∈ pairs.map Prod.fst :=
            List.mem_map.mpr ⟨source, hsource, hkey⟩
          obtain ⟨source, hsource, hkey, _⟩ := setPairs_origin hb
          have hb' : b.1 ∈ pairs.map Prod.fst :=
            List.mem_map.mpr ⟨source, hsource, hkey⟩
          intro h
          exact hne (hinjective _ ha' _ hb' h))
    have hmapKeys : ((setPairs pairs).map fun entry => f entry.1).Nodup :=
      List.pairwise_map.mpr hkeysPair
    have hmapNodup : ((setPairs pairs).map fun entry => (f entry.1, entry.2)).Nodup := by
      apply nodup_of_map Prod.fst
      rw [List.map_map]
      have hfun : (Prod.fst ∘ fun entry : ByteArray × ByteArray =>
          (f entry.1, entry.2)) = (fun entry => f entry.1) := by
        funext entry
        rfl
      rw [hfun]
      exact hmapKeys
    have htargetNodup : (setPairs (pairs.map fun entry => (f entry.1, entry.2))).Nodup :=
      nodup_of_map _ (nodup_keys_setPairs _)
    have hval : ∀ k ∈ pairs.map Prod.fst,
        Option.map Prod.snd ((pairs.map fun entry => (f entry.1, entry.2)).reverse.find?
          (fun entry => entry.1 == f k)) =
          Option.map Prod.snd (pairs.reverse.find? (fun entry => entry.1 == k)) := by
      intro k hk
      simpa [Option.map_map, Function.comp_def] using
        congrArg (Option.map Prod.snd) (hfindMap f pairs hinjective k hk)
    apply (List.perm_ext_iff_of_nodup hmapNodup htargetNodup).mpr
    intro entry
    constructor
    · intro hmem
      obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hmem
      have hsourceKey : source.1 ∈ pairs.map Prod.fst := by
        obtain ⟨origin, horigin, hkey, _⟩ := setPairs_origin hsource
        exact List.mem_map.mpr ⟨origin, horigin, hkey⟩
      rw [setPairs_mem_iff_last] at hsource ⊢
      refine ⟨hsource.1, ?_⟩
      rw [hval _ hsourceKey]
      exact hsource.2
    · intro hmem
      have hmemLast := setPairs_mem_iff_last.mp hmem
      obtain ⟨source, hsource, hsourceEq, -⟩ := setPairs_origin hmem
      obtain ⟨original, horiginal, hmap⟩ := List.mem_map.mp hsource
      have hentryKey : f original.1 = entry.1 :=
        (congrArg Prod.fst hmap).trans hsourceEq
      have hraw : (original.1, entry.2) ∈ setPairs pairs := by
        apply setPairs_mem_iff_last.mpr
        refine ⟨hmemLast.1, ?_⟩
        have horiginalKey : original.1 ∈ pairs.map Prod.fst :=
          List.mem_map.mpr ⟨original, horiginal, rfl⟩
        have hlast := hmemLast.2
        rw [← hentryKey, hval _ horiginalKey] at hlast
        simpa [Option.map_map, Function.comp_def] using hlast
      apply List.mem_map.mpr
      refine ⟨(original.1, entry.2), hraw, ?_⟩
      exact Prod.ext hentryKey rfl
  have hlastFind : ∀ (source : List (ByteArray × ByteArray)) (key : ByteArray),
      source.reverse.find? (fun entry => entry.1 == key) =
        (lastWrites source).reverse.find? (fun entry => entry.1 == key) := by
    intro source
    induction source with
    | nil => simp [lastWrites]
    | cons first rest ih =>
      intro key
      cases hfirst : first.1 == key with
      | false =>
        cases hany : rest.any (fun other => sameBytes other.1 first.1) <;>
          simp only [lastWrites, hany, List.reverse_cons, List.find?_append] <;>
          rw [ih key] <;> simp [hfirst]
      | true =>
        have hfirstEq := beq_iff_eq.mp hfirst
        subst key
        cases hany : rest.any (fun other => sameBytes other.1 first.1) with
        | true =>
          have hfind : rest.reverse.find? (fun entry => entry.1 == first.1) ≠ none := by
            intro hnone
            have hfalse := List.find?_eq_none.mp hnone
            obtain ⟨entry, hentry, hsame⟩ := List.any_eq_true.mp hany
            have hbad := hfalse entry (List.mem_reverse.mpr hentry)
            have heq := (sameBytes_iff _ _).mp hsame
            simp [heq] at hbad
          simp only [lastWrites, hany, List.reverse_cons, List.find?_append]
          rw [ih first.1]
          cases h : (lastWrites rest).reverse.find? (fun entry => entry.1 == first.1) with
          | none =>
            have hrest : rest.reverse.find? (fun entry => entry.1 == first.1) = none := by
              rw [ih first.1]
              exact h
            exact (hfind hrest).elim
          | some entry => simp [h]
        | false =>
          have hfind : rest.reverse.find? (fun entry => entry.1 == first.1) = none := by
            apply List.find?_eq_none.mpr
            intro entry hentry
            have hfalse := List.any_eq_false.mp hany entry (List.mem_reverse.mp hentry)
            intro hsame
            have heq := beq_iff_eq.mp hsame
            have hsame' : sameBytes entry.1 first.1 = true := (sameBytes_iff _ _).2 heq
            rw [hsame'] at hfalse
            exact hfalse rfl
          have hlast : (lastWrites rest).reverse.find?
              (fun entry => entry.1 == first.1) = none := by
            rw [← ih first.1]
            exact hfind
          simp [lastWrites, hany, List.reverse_cons, List.find?_append, hfind, hlast]
  have happendFind : ∀ (base source : List (ByteArray × ByteArray)) (key : ByteArray),
      (base ++ source).reverse.find? (fun entry => entry.1 == key) =
        (base ++ lastWrites source).reverse.find? (fun entry => entry.1 == key) := by
    intro base source key
    rw [List.reverse_append, List.reverse_append, List.find?_append, List.find?_append,
      hlastFind source key]
  have hsetLast : ∀ (base source : List (ByteArray × ByteArray)),
      List.Perm (setPairs (base ++ source)) (setPairs (base ++ lastWrites source)) := by
    intro base source
    apply (List.perm_ext_iff_of_nodup
      (nodup_of_map _ (nodup_keys_setPairs (base ++ source)))
      (nodup_of_map _ (nodup_keys_setPairs (base ++ lastWrites source)))).mpr
    intro entry
    rw [setPairs_mem_iff_last, setPairs_mem_iff_last, happendFind base source entry.1]
  have hcompactInjectiveLast : ∀ a,
      a ∈ (base ++ lastWrites writes).map Prod.fst → ∀ b,
      b ∈ (base ++ lastWrites writes).map Prod.fst → compactKey a = compactKey b → a = b := by
    have hsub : (base ++ lastWrites writes).map Prod.fst ⊆
        base.map Prod.fst ++ writes.map Prod.fst := by
      rw [List.map_append]
      exact List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.subset_append_of_subset_right _ (List.map_subset _ (lastWrites_subset _))⟩
    intro a ha b hb hab
    exact hinjective a (hsub ha) b (hsub hb) (nibbleListToCompact_injective hab).1
  have hpermCompact : List.Perm
      ((setPairs (base ++ writes)).map compactPair)
      (setPairs ((base ++ lastWrites writes).map compactPair)) := by
    have hmapLast := hsetMap compactKey (base ++ lastWrites writes) hcompactInjectiveLast
    have hlast := (hsetLast base writes).map compactPair
    exact hlast.trans hmapLast
  have hfiltered := hpermCompact.filterMap decodePathPair
  have hleft : ((setPairs (base ++ writes)).map compactPair).filterMap decodePathPair =
      (setPairs (base ++ writes)).map pathPair := by
    rw [List.filterMap_map]
    have hfun : decodePathPair ∘ compactPair = (fun entry => some (pathPair entry)) := by
      funext entry
      simp [decodePathPair, compactPair, compactKey, pathPair,
        compactToNibbleList_nibbleListToCompact, Except.toOption]
    rw [hfun]
    simp
  have hright : (setPairs ((base ++ lastWrites writes).map compactPair)).filterMap
      decodePathPair = applyPathWrites
        (base.map pathPair) ((lastWrites writes).map pathPair) := by
    unfold applyPathWrites
    dsimp
    rw [show (base.map pathPair ++ (lastWrites writes).map pathPair).map
          (fun entry => (nibbleListToCompact entry.1 false, entry.2)) =
        (base ++ lastWrites writes).map compactPair by
      simp [compactPair, compactKey, pathPair, List.map_append, List.map_map,
        Function.comp_def]]
    rfl
  rw [hleft, hright] at hfiltered
  exact hfiltered

/-- Without a key collision the old keys and the last writes each have distinct paths. -/
theorem keyPath_injOn_and_nodup_of_no_collision (hash : ByteArray → Hash32) {trie : Trie}
    {writes : List (ByteArray × ByteArray)} (hkeys : (trie.data.map Prod.fst).Nodup)
    (hpaths : trie.secured = true →
      findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = none) :
    (∀ a, a ∈ trie.data.map Prod.fst ++ writes.map Prod.fst →
      ∀ b, b ∈ trie.data.map Prod.fst ++ writes.map Prod.fst →
        keyPath hash trie.secured a = keyPath hash trie.secured b → a = b) ∧
    (trie.data.map fun entry => keyPath hash trie.secured entry.1).Nodup ∧
    (((lastWrites writes).map fun entry =>
      (keyPath hash trie.secured entry.1, entry.2)).map Prod.fst).Nodup := by
  have hinjective : ∀ a, a ∈ trie.data.map Prod.fst ++ writes.map Prod.fst →
      ∀ b, b ∈ trie.data.map Prod.fst ++ writes.map Prod.fst →
        keyPath hash trie.secured a = keyPath hash trie.secured b → a = b := by
    intro a ha b hb hpath
    by_cases hsecured : trie.secured = true
    · by_contra hne
      have hhash := hash_ne_of_findKeyCollision hash _ (hpaths hsecured) a ha b hb hne
      have hbytes : (⟨(hash a).toArray⟩ : ByteArray) = ⟨(hash b).toArray⟩ := by
        apply bytesToNibbleList_injective
        simpa [keyPath_eq, hsecured] using hpath
      exact hhash (hashBytes_injective hbytes)
    · apply bytesToNibbleList_injective
      simpa [keyPath_eq, hsecured] using hpath
  have hd : ∀ pairs : List (ByteArray × ByteArray), (pairs.map Prod.fst).Nodup →
      pairs.map Prod.fst ⊆ trie.data.map Prod.fst ++ writes.map Prod.fst →
      (pairs.map fun e => keyPath hash trie.secured e.1).Nodup := by
    intro pairs hnodup hsub
    have hp : ((pairs.map Prod.fst).map (keyPath hash trie.secured)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp_of_mem
        (fun ha hb hne h => hne (hinjective _ (hsub ha) _ (hsub hb) h)) hnodup)
    simpa [Function.comp_def] using hp
  refine ⟨hinjective, hd _ hkeys (fun _ h => List.mem_append_left _ h), ?_⟩
  have hlast := hd _ (nodup_lastWrites writes) (fun _ h =>
    List.mem_append_right _ (List.map_subset Prod.fst (lastWrites_subset writes) h))
  simpa [Function.comp_def] using hlast

/-- An accepted update gives the full post-state root.

Otherwise, it gives a cross collision or a secured-key collision. -/
theorem witnessUpdate_sound (hash : ByteArray → Hash32) {trie : Trie} {r r' : Hash32}
    {nodes : List ByteArray} {writes : List (ByteArray × ByteArray)}
    (hroot : root hash trie = .ok r) (hkeys : (trie.data.map Prod.fst).Nodup)
    (hupdate : witnessUpdate hash r trie.secured nodes writes = .ok r') :
    root hash ⟨trie.secured, setPairs (trie.data ++ writes)⟩ = .ok r' ∨
      WitnessCrossCollision hash trie r nodes ∨
      (trie.secured = true ∧ ∃ pair,
        findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = some pair ∧
        IsCollision hash pair) := by
  classical
  have hfull : ∀ entry ∈ trie.data, entry.2.size ≠ 0 := by
    intro entry hmem hsize
    have hroot' := hroot
    rw [root_emptyValue hash trie ⟨entry, hmem, hsize⟩] at hroot'
    cases hroot'
  by_cases hpaths : trie.secured = true →
      findKeyCollision hash (trie.data.map Prod.fst ++ writes.map Prod.fst) = none
  · obtain ⟨hinjective, hpathKeys, hwritePaths⟩ :=
      keyPath_injOn_and_nodup_of_no_collision hash hkeys hpaths
    obtain ⟨rootProof, hrootProof⟩ := getProof_ok hash hroot ⟨#[]⟩
    obtain ⟨rootNode, rootEncoded, rootBelow, hrootNode, hrootEncode, hrootHash,
      hrootProofEq, hrootBelow, honest, _⟩ := honest_root hroot hrootProof hpathKeys
    have hbelow' := witnessPathEntries_proofBelow_mem_trieNodes hash hroot hkeys
    let pathPair : ByteArray × ByteArray → List Nibble × ByteArray :=
      fun entry => (keyPath hash trie.secured entry.1, entry.2)
    have hpathPerm := path_setPairs_perm (base := trie.data) (writes := writes)
      (keyPath hash trie.secured) hinjective
    have htargetFull : ∀ entry ∈ setPairs (trie.data ++ writes), entry.2.size ≠ 0 := by
      intro entry hentry
      exact size_ne_zero_of_mem_setPairs hentry
    have hsourceKeyNodup :
        (List.map (fun x => keyPath hash trie.secured x.1)
          (setPairs (trie.data ++ writes))).Nodup := by
      have hsub : ∀ a ∈ (setPairs (trie.data ++ writes)).map Prod.fst,
          a ∈ trie.data.map Prod.fst ++ writes.map Prod.fst := by
        intro a ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        obtain ⟨src, hsrc, hk, _⟩ := setPairs_origin he
        rw [← List.map_append]
        exact List.mem_map.mpr ⟨src, hsrc, hk⟩
      have hp : (((setPairs (trie.data ++ writes)).map Prod.fst).map
          (keyPath hash trie.secured)).Nodup :=
        List.pairwise_map.mpr (List.Pairwise.imp_of_mem
          (fun ha hb hne h => hne (hinjective _ (hsub _ ha) _ (hsub _ hb) h))
          (nodup_keys_setPairs _))
      simpa [Function.comp_def] using hp
    have hsourceDistinct : Distinct ((setPairs (trie.data ++ writes)).map pathPair) 0 := by
      simpa [Distinct, pathPair, List.map_map, Function.comp_def] using hsourceKeyNodup
    have hpatPerm : patricialize hash
        ((setPairs (trie.data ++ writes)).map pathPair) 0 =
        patricialize hash
          (applyPathWrites (trie.data.map pathPair) ((lastWrites writes).map pathPair)) 0 :=
      patricialize_perm hash hpathPerm hsourceDistinct
    have hrootTarget := root_of_prepareData
      (trie := ⟨trie.secured, setPairs (trie.data ++ writes)⟩)
      (prepareData_eq_keyPath hash trie.secured (data := setPairs (trie.data ++ writes))
        htargetFull)
    have hrootEncodedMem : ∀ node : InternalNode, rootNode = some node →
        rootEncoded ∈ trieNodes hash trie := by
      intro node hnode
      have hrootEncodedNe : rootEncoded ≠ ⟨#[0x80]⟩ := by
        intro hzero
        subst rootNode
        have hempty : encode (.bytes .empty) = .ok (⟨#[0x80]⟩ : ByteArray) := rfl
        have hitem : unencoded (some node) = .bytes .empty := by
          apply encode_injective (unencoded (some node)) (.bytes .empty) rootEncoded
            hrootEncode (hzero ▸ hempty)
        exact unencoded_some_ne_empty node hitem
      have hrootProofMem : rootEncoded ∈ rootProof := by
        rw [hrootProofEq]
        simp
      exact (mem_trieNodes_iff hash hroot hkeys rootEncoded).mpr
        ⟨hrootEncodedNe, ⟨#[]⟩, rootProof, hrootProof, hrootProofMem⟩
    have hrootNone : rootNode = none →
        (trie.data.map fun entry => (keyPath hash trie.secured entry.1, entry.2)) = [] := by
      intro hnode
      subst rootNode
      cases built_of_patricialize hash hrootNode with
      | none hobj => exact hobj
    by_cases hwritesNil : writes = []
    · subst writes
      have hdataNodup : trie.data.Nodup := nodup_of_map Prod.fst hkeys
      have hdataPerm : List.Perm trie.data (setPairs trie.data) := by
        exact (List.perm_ext_iff_of_nodup hdataNodup
          (nodup_of_map _ (nodup_keys_setPairs trie.data))).mpr
          fun _ => (setPairs_mem_iff hkeys hfull).symm
      have hroot' : root hash ⟨trie.secured, setPairs trie.data⟩ = .ok r := by
        rw [← root_perm hash hdataPerm hpathKeys]
        exact hroot
      have hu := hupdate
      simp [witnessUpdate, lookupIndexed_witnessIndex, rebuild_root_step, rebuildStep,
        lastWrites, pure, Except.pure, Bind.bind, Except.bind] at hu
      exact .inl (by simpa using hroot'.trans (by simpa using hu))
    · have hupdate' := hupdate
      simp only [witnessUpdate, lookupIndexed_witnessIndex, rebuild_root_step,
        Bind.bind, Except.bind] at hupdate'
      have hlastNonempty : ∀ source, source ≠ [] → lastWrites source ≠ [] := by
        intro source
        induction source with
        | nil => simp
        | cons first rest ih =>
          intro hsource
          by_cases hany : rest.any (fun other => sameBytes other.1 first.1)
          · have hrest : rest ≠ [] := by
              intro hrest
              subst rest
              simp at hany
            simpa [lastWrites, hany] using ih hrest
          · simp [lastWrites, hany]
      have hwriteObjNonempty :
          (lastWrites writes).map (fun entry =>
            (keyPath hash trie.secured entry.1, entry.2)) ≠ [] := by
        intro hobj
        have hlastNil : lastWrites writes = [] := by
          simpa using hobj
        exact hlastNonempty writes hwritesNil hlastNil
      obtain ⟨write, writesTail, hwriteObj⟩ :=
        List.exists_cons_of_ne_nil hwriteObjNonempty
      cases hreb : rebuildStep hash (readSet hash r nodes)
          (longestPath ((lastWrites writes).map fun entry =>
            (keyPath hash trie.secured entry.1, entry.2)) + 1)
          (Child.held (.bytes ⟨r.toArray⟩)) []
          ((lastWrites writes).map fun entry =>
            (keyPath hash trie.secured entry.1, entry.2)) with
      | error error =>
        simp [hreb] at hupdate'
      | ok result =>
        rw [hreb] at hupdate'
        rw [hwriteObj] at hreb
        have hdistinct : (write :: writesTail).map Prod.fst |>.Nodup := by
          simpa [hwriteObj] using hwritePaths
        have hpre : ∀ entry ∈
            trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)),
            [] <+: entry.1 := by simp
        have hwrites : ∀ entry ∈ write :: writesTail, [] <+: entry.1 := by simp
        have hfuel : longestPath (write :: writesTail) < longestPath (write :: writesTail) + 1 := by
          omega
        have hfinishNone :
            emptyTrieRoot hash = r' →
            Represents hash
                (applyPathWrites
                  (trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)))
                  ((lastWrites writes).map (fun entry =>
                    (keyPath hash trie.secured entry.1, entry.2)))) 0 none →
            root hash ⟨trie.secured, setPairs (trie.data ++ writes)⟩ = .ok r' := by
          intro hr' hrepPost
          have hpostNil :
              applyPathWrites
                  (trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)))
                  ((lastWrites writes).map (fun entry =>
                    (keyPath hash trie.secured entry.1, entry.2))) = [] := hrepPost
          have hlength := hpathPerm.length_eq
          rw [hpostNil] at hlength
          have htargetNil :
              (setPairs (trie.data ++ writes)).map (fun entry =>
                (keyPath hash trie.secured entry.1, entry.2)) = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [pathPair] using hlength)
          rw [hrootTarget]
          have htargetNil' : patricialize hash
              ((setPairs (trie.data ++ writes)).map (fun entry =>
                (keyPath hash trie.secured entry.1, entry.2))) 0 = .ok none := by
            rw [htargetNil, patricialize_nil]
          rw [htargetNil']
          simp only [Except.mapError, Except.bind, Bind.bind, pure, Except.pure]
          have hemptyEncode : encode (unencoded none) =
              .ok (⟨#[0x80]⟩ : ByteArray) := rfl
          rw [hemptyEncode]
          exact congrArg (fun x => (.ok x : Except TrieError Hash32))
            (by simpa [emptyTrieRoot] using hr')
        have hfinishSome : ∀ child, (match child with
              | .held _ => (.ok r : Except WitnessError Hash32)
              | .node n => (encode (unencoded (some n))).map hash |>.mapError .rlp) = .ok r' →
            (∀ item, child = .held item → item = .bytes ⟨r.toArray⟩) →
            Represents hash
                (applyPathWrites
                  (trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)))
                  ((lastWrites writes).map (fun entry =>
                    (keyPath hash trie.secured entry.1, entry.2)))) 0 (some child) →
            root hash ⟨trie.secured, setPairs (trie.data ++ writes)⟩ = .ok r' := by
          intro child hrootHash' hheldRoot hrepPost
          cases child with
          | node node =>
            change patricialize hash
                (applyPathWrites
                  (trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)))
                  ((lastWrites writes).map (fun entry =>
                    (keyPath hash trie.secured entry.1, entry.2)))) 0 = .ok (some node) at hrepPost
            have htargetPat := hpatPerm.trans hrepPost
            have htargetPat' : patricialize hash
                ((setPairs (trie.data ++ writes)).map (fun entry =>
                  (keyPath hash trie.secured entry.1, entry.2))) 0 = .ok (some node) := by
              simpa [pathPair] using htargetPat
            cases henc : encode (unencoded (some node)) with
            | error error =>
              simp only [henc] at hrootHash'
              cases hrootHash'
            | ok encoded =>
              have hr : hash encoded = r' := by
                simp only [henc] at hrootHash'
                exact Except.ok.inj hrootHash'
              rw [hrootTarget]
              rw [htargetPat']
              simp only [Except.mapError, Except.bind, Bind.bind, pure, Except.pure]
              rw [henc]
              simp [hr]
          | held item =>
            change ∃ node, patricialize hash
                (applyPathWrites
                  (trie.data.map (fun entry => (keyPath hash trie.secured entry.1, entry.2)))
                  ((lastWrites writes).map (fun entry =>
                    (keyPath hash trie.secured entry.1, entry.2)))) 0 = .ok (some node) ∧
                encodeInternalNode hash (some node) = .ok item at hrepPost
            obtain ⟨node, hpat, hencode⟩ := hrepPost
            have htargetPat := hpatPerm.trans hpat
            have htargetPat' : patricialize hash
                ((setPairs (trie.data ++ writes)).map (fun entry =>
                  (keyPath hash trie.secured entry.1, entry.2))) 0 = .ok (some node) := by
              simpa [pathPair] using htargetPat
            obtain ⟨encoded, hencodeBytes, hitem⟩ := encode_of_encodeInternalNode hencode
            have hitemRoot := hheldRoot item rfl
            have hr : hash encoded = r' := by
              by_cases hshort : encoded.size < 32
              · have hitem' : item = unencoded (some node) := by simpa [hshort] using hitem
                obtain ⟨items, hunencoded⟩ : ∃ items, unencoded (some node) = .list items := by
                  cases node <;> simp [unencoded]
                rw [hitemRoot, hunencoded] at hitem'
                cases hitem'
              · have hitem' : item = .bytes ⟨(hash encoded).toArray⟩ := by
                  simpa [hshort] using hitem
                rw [hitemRoot] at hitem'
                have harray : r.toArray = (hash encoded).toArray := by
                  injection hitem' with hbytes
                  injection hbytes
                exact (Vector.toArray_inj.mp harray).symm.trans (Except.ok.inj hrootHash')
            rw [hrootTarget]
            rw [htargetPat']
            simp [hencodeBytes, Except.mapError, Except.bind, Bind.bind, pure,
              Except.pure, hr]
        have hview : childBranchView (readSet hash r nodes) (.held (.bytes ⟨r.toArray⟩)) =
            childBranchView (readSet hash r nodes) (match rootNode with
              | none => .held (.bytes .empty)
              | some n => .node n) ∨ WitnessCrossCollision hash trie r nodes := by
          cases hrootEq : rootNode with
          | none =>
            have hdataNil : trie.data = [] := List.map_eq_nil_iff.mp (hrootNone hrootEq)
            have hrEmpty : r = emptyTrieRoot hash := by
              have hh : root hash ⟨trie.secured, []⟩ = .ok r := by
                have hh' := hroot
                change root hash ⟨trie.secured, trie.data⟩ = .ok r at hh'
                rw [hdataNil] at hh'
                exact hh'
              rw [root_empty] at hh
              exact (Except.ok.inj hh).symm
            have hdecodeEmpty : decode (⟨#[0x80]⟩ : ByteArray) =
                .ok (.bytes .empty) := (decode_eq_ok_iff _ _).mpr (by rfl)
            have hlookupEmpty :
                lookupNode (readSet hash (emptyTrieRoot hash) nodes)
                    (.bytes ⟨(emptyTrieRoot hash).toArray⟩) = .ok (.bytes .empty) := by
              rw [show readSet hash (emptyTrieRoot hash) nodes =
                  (⟨#[0x80]⟩ :: nodes).map (fun encoded => (hash encoded, encoded)) by
                simp [readSet, emptyTrieRoot]]
              simp only [lookupNode, size_hashBytes, Nat.succ_ne_zero, ↓reduceIte]
              simp only [List.map_cons, List.find?_cons, Vector.toList]
              simp only [emptyTrieRoot, beq_self_eq_true]
              rw [hdecodeEmpty]
              rfl
            have hlookupRoot :
                lookupNode (readSet hash r nodes)
                    (.bytes ⟨r.toArray⟩) = .ok (.bytes .empty) := by
              simpa [hrEmpty] using hlookupEmpty
            have hzero : lookupNode (readSet hash r nodes) (.bytes .empty) =
                .ok (.bytes .empty) := by simp [lookupNode]
            exact .inl (by simp only [childBranchView, childBranchViewWith,
              readChildWith, hlookupRoot, hzero])
          | some rootNode' =>
            have hdecodeRootNode :=
              decodeNode_unencoded_of_patricialize hash (hrootEq ▸ hrootNode)
            cases hfind : findCrossCollision hash (trieNodes hash trie)
                ((readSet hash r nodes).map Prod.snd) with
            | some pair =>
              exact .inr ⟨pair, hfind, findCrossCollision_valid hash hfind⟩
            | none =>
              have hcross := (findCrossCollision_eq_none_iff hash).mp hfind
              have hnodeMem := hrootEncodedMem rootNode' hrootEq
              have hdecodeRoot : decode rootEncoded = .ok (unencoded (some rootNode')) :=
                (decode_eq_ok_iff _ _).mpr (by simpa [hrootEq] using hrootEncode)
              cases hlookup : lookupNode (readSet hash r nodes)
                  (.bytes ⟨r.toArray⟩) with
              | error error =>
                simp only [rebuildStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  childBranchView, childBranchViewWith, readChildWith, hlookup,
                    Except.mapError, Except.bind,
                  Bind.bind] at hreb
                cases hreb
              | ok actual =>
                have hlookup' : lookupNode (readSet hash r nodes)
                    (.bytes ⟨(hash rootEncoded).toArray⟩) = .ok actual := by
                  simpa [hrootHash] using hlookup
                have hactual := lookupNode_readSet_eq hash r nodes
                  (trieNodes hash trie) (unencoded (some rootNode')) hnodeMem hcross
                  hdecodeRoot hlookup'
                have hunencodedList : ∃ items, unencoded (some rootNode') = .list items := by
                  cases rootNode' <;> simp [unencoded]
                obtain ⟨items, hunencoded⟩ := hunencodedList
                have hdecodeItems : decodeNode (.list items) = .ok rootNode' := by
                  simpa [hunencoded] using hdecodeRootNode
                have hreadNode : readChild (readSet hash r nodes)
                    (.held (.bytes ⟨r.toArray⟩)) = .ok (some rootNode') := by
                  simp [readChild, readChildWith, hlookup, hactual, hunencoded,
                    hdecodeItems, Except.mapError,
                    Except.bind, Bind.bind, pure, Except.pure]
                have hviewHeld : childBranchView (readSet hash r nodes)
                    (.held (.bytes ⟨r.toArray⟩)) = branchView rootNode' := by
                  simp [childBranchView, childBranchViewWith, hreadNode, Except.bind, Bind.bind]
                have hviewNode : childBranchView (readSet hash r nodes)
                    (.node rootNode') = branchView rootNode' := by
                  simp [childBranchView, childBranchViewWith, readChildWith, Except.bind, Bind.bind,
                    pure, Except.pure]
                exact .inl (hviewHeld.trans hviewNode.symm)
        rcases hview with hv | hcross
        · obtain ⟨out, hout, heq⟩ := rebuild_of_view_eq hash _ hv hreb
          have hrep : Represents hash (trie.data.map pathPair) 0 (rootNode.map Child.node) := by
            cases h : rootNode with
            | none => exact hrootNone h
            | some n => rw [h] at hrootNode; exact hrootNode
          have hheld : HeldHashInTrie hash trie (trie.data.map pathPair) 0
              (rootNode.map Child.node) := by
            intro _ _ _ _ h
            cases rootNode <;> cases h
          have hrepResult := rebuild_or_step_represents hash trie r nodes _ honest hpre hwrites
            hdistinct hfuel hrep (.inr (by simp)) hheld hbelow' (result := out)
            (.inr (by cases rootNode <;> exact hout))
          rcases hrepResult with ⟨hrepResult, _⟩ | hcross
          · have hfinal : (match out with
                | none => (.ok (emptyTrieRoot hash) : Except WitnessError Hash32)
                | some (.held _) => .ok r
                | some (.node n) => (encode (unencoded (some n))).map hash |>.mapError .rlp) =
                  .ok r' := by
              rcases heq with ho | ⟨ho, hr⟩
              · subst result; cases out with
                | none => exact hupdate'
                | some c => cases c <;> exact hupdate'
              subst out result
              have hr : r = r' := by
                simpa [pure, Except.pure] using hupdate'
              rw [← hr, hrootHash]
              cases rootNode with
              | none =>
                have he : (⟨#[0x80]⟩ : ByteArray) = rootEncoded := Except.ok.inj
                  ((show encode (unencoded none) = .ok (⟨#[0x80]⟩ : ByteArray) from rfl).symm.trans
                    hrootEncode)
                rw [← he]
                rfl
              | some n =>
                simp [hrootEncode, Except.mapError, Except.map]
            cases out with
            | none =>
              exact .inl (hfinishNone (Except.ok.inj hfinal)
                (by simpa [hwriteObj] using hrepResult))
            | some c =>
              refine .inl (hfinishSome c (by cases c <;> exact hfinal) ?_
                (by simpa [hwriteObj] using hrepResult))
              rintro item rfl
              rcases heq with ho | ⟨ho, -⟩
              · subst ho
                cases rebuild_held hash _ ((rebuild_root_step hash _ _ r _).trans hreb)
                rfl
              · cases rootNode <;> cases ho
          · exact .inr (.inl hcross)
        · exact .inr (.inl hcross)
  · obtain ⟨hs, hn⟩ := Classical.not_imp.mp hpaths
    obtain ⟨pair, hpair⟩ := Option.ne_none_iff_exists'.mp hn
    exact .inr (.inr ⟨hs, pair, hpair, findKeyCollision_valid hash _ hpair⟩)

end EthLib.Execution.Trie
