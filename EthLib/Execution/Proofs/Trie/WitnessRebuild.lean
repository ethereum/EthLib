module

public import EthLib.Execution.Proofs.Trie.Normalize
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Nodup

/-!
# Rebuilding a trie over a shared path
-/

@[expose] public section

namespace EthLib.Execution.Trie

open EthLib.Base
open EthLib.Serialization.Rlp

/-- Normalization never returns a child held by a hash. -/
theorem normalize_ne_held (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    (children : Vector (Option Child) 16) (value : ByteArray) (item : Item) :
    normalize hash nodes children value ≠ .ok (some (.held item)) := by
  intro h
  simp only [normalize, normalizeWith] at h
  split at h
  · split at h <;> cases h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
      cases h
    · split at h
      · obtain ⟨node, _, h⟩ := bind_ok_iff.mp h
        rcases node with _ | (_ | _ | _)
        all_goals simp only [prependPath] at h
        all_goals try cases h
        obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
        cases h
      · cases h
  · obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
    cases h

/-- A held reference returned by a rebuild is the input reference. -/
theorem rebuild_held (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    {fuel : Nat} {child : Child} {writes : List (List Nibble × ByteArray)} {ref : Item}
    (h : rebuild hash nodes fuel child writes = .ok (some (.held ref))) :
    child = .held ref := by
  have small (old : List (List Nibble × ByteArray)) :
      rebuildSmall hash old writes ≠ .ok (some (.held ref)) := by
    unfold rebuildSmall
    cases patricialize hash (liveEntries old writes) 0 with
    | error => simp [Except.mapError, Except.map]
    | ok node => cases node <;> simp [Except.mapError, Except.map]
  have skip (segment : List Nibble) (result : Option Child) :
      prependPath hash segment result ≠ .ok (some (.held ref)) := by
    intro hp
    cases result with
    | none => cases hp
    | some c =>
      cases c with
      | held => cases hp
      | node n =>
        cases n with
        | leaf | extension => cases hp
        | branch =>
          rw [prependPath] at hp
          obtain ⟨_, _, h⟩ := bind_ok_iff.mp hp
          cases h
  have branch (f : Child → List (List Nibble × ByteArray) → Except WitnessError (Option Child))
      (c : Child) (hb : rebuildBranch hash nodes f c writes = .ok (some (.held ref))) :
      c = .held ref := by
    unfold rebuildBranch rebuildBranchWith at hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_iff.mp hb
    obtain ⟨_, _, hb⟩ := bind_ok_iff.mp hb
    rcases ite_eq_iff.mp hb with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact Option.some.inj (Except.ok.inj hb)
    · exact (normalize_ne_held _ _ _ _ _ hb).elim
  rw [rebuild, rebuildWith.eq_def] at h
  split at h
  · cases h
  split at h
  · exact Option.some.inj (Except.ok.inj h)
  dsimp only at h
  split at h
  · split at h
    · exact (small _ h).elim
    · exact branch _ _ h
  · exact (small _ h).elim
  · split at h
    · exact branch _ _ h
    · obtain ⟨_, _, hp⟩ := bind_ok_iff.mp h
      exact (skip _ _ hp).elim
  · exact branch _ _ h

/-- Putting two segments back gives the same node as putting back their concatenation. -/
private theorem prependPath_append (hash : ByteArray → Hash32)
    (front rest : List Nibble) (result : Option Child) :
    (prependPath hash rest result >>= prependPath hash front) =
      prependPath hash (front ++ rest) result := by
  cases result with
  | none => rfl
  | some c =>
    cases c with
    | held => rfl
    | node n =>
      cases n with
      | branch cs v =>
        simp only [prependPath]
        cases encodeChild hash (.node (.branch cs v)) <;> rfl
      | leaf | extension =>
        simp [prependPath, Bind.bind, Except.bind, List.append_assoc]

/-- Stripping paths twice consumes the sum of the two lengths. -/
theorem strip_strip (d k : Nat) (obj : List (List Nibble × ByteArray)) :
    strip k (strip d obj) = strip (d + k) obj := by
  simp [strip, List.map_map, Function.comp_def, List.drop_drop]

/-- A shared first nibble contributes one to the length of the run. -/
private theorem extensionRun_cons (i : Nibble) (rest : List Nibble)
    (writes : List (List Nibble × ByteArray)) (h : ∀ e ∈ writes, e.1.head? = some i) :
    extensionRun (i :: rest) writes = extensionRun rest (strip 1 writes) + 1 := by
  unfold extensionRun
  rw [List.length_cons]
  generalize rest.length = n
  induction writes generalizing n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨path, hp⟩ := List.head?_eq_some_iff.mp (h e (by simp))
    simp only [strip, List.map_cons, List.foldl_cons, hp, commonPrefixLength, ↓reduceIte,
      show ∀ x y : Nat, min (x + 1) (y + 1) = min x y + 1 by intros; omega,
      List.drop_succ_cons, List.drop_zero]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

/-- Every write follows the first nibble of a nonempty run. -/
private theorem head_eq_of_extensionRun_pos {i : Nibble} {rest : List Nibble}
    {writes : List (List Nibble × ByteArray)} (h : 0 < extensionRun (i :: rest) writes) :
    ∀ e ∈ writes, e.1.head? = some i := by
  unfold extensionRun at h
  generalize (i :: rest).length = n at h
  induction writes generalizing n with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have hmin := Nat.lt_of_lt_of_le h (foldl_min_le es
        (fun e => commonPrefixLength (i :: rest) e.1) _)
      cases hp : a.1 with
      | nil => simp [hp, commonPrefixLength] at hmin
      | cons j js =>
        by_cases hij : i = j
        · simp [hij]
        · simp [hp, commonPrefixLength, hij] at hmin
    · exact ih _ h a ha

/-- The walk on a shared run is the walk on the tail followed by one prepend. -/
private theorem rebuild_shared (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (fuel : Nat) (i : Nibble) (rest : List Nibble)
    (ref : Item) (writes : List (List Nibble × ByteArray)) (hne : writes ≠ [])
    (h : ∀ e ∈ writes, e.1.head? = some i) :
    rebuild hash nodes (fuel + 1) (.node (.extension (i :: rest) ref)) writes =
      (rebuild hash nodes fuel (extensionTail rest ref) (strip 1 writes) >>=
        prependPath hash [i]) := by
  rw [rebuild, rebuildWith.eq_def]
  simp only [List.isEmpty_iff, hne, ↓reduceIte, extensionRun_cons i rest writes h,
    List.drop_succ_cons, List.take_succ_cons]
  cases hr : extensionRun rest (strip 1 writes) with
  | zero => simp [List.take_zero, List.drop_zero]
  | succ k =>
    cases rest with
    | nil =>
      have hle := foldl_min_le (strip 1 writes) (fun e => commonPrefixLength [] e.1) 0
      change extensionRun [] _ ≤ 0 at hle
      omega
    | cons j js =>
      cases fuel with
      | zero =>
        simp only [Nat.zero_sub, rebuildWith.eq_def, Bind.bind, Except.bind]
      | succ fuel =>
        have hs : strip 1 writes ≠ [] := by simpa [strip] using hne
        rw [show extensionTail (j :: js) ref = .node (.extension (j :: js) ref) from rfl]
        conv => rhs; lhs; rw [rebuildWith.eq_def]
        simp only [List.isEmpty_iff, hs, ↓reduceIte, hr, Nat.succ_sub_succ_eq_sub,
          strip_strip, Nat.add_comm 1 (k + 1)]
        generalize rebuildWith hash (lookupNode nodes) (fuel - k) _ _ = result
        cases result with
        | error => rfl
        | ok c => exact (prependPath_append hash [i] _ c).symm

/-- The vector with only the given slot possibly occupied. -/
private def oneSlot (i : Nibble) (c : Option Child) : Vector (Option Child) 16 :=
  (Vector.replicate 16 none).set i c

/-- A single written slot gives the same result as a direct call on that slot. -/
private theorem mapMVector_oneSlot (f : Nibble → Except WitnessError (Option Child))
    (i : Nibble) (h : ∀ j, j ≠ i → f j = .ok none) :
    mapMVector f (List.finRange 16) = (f i).map (oneSlot i) := by
  cases hi : f i with
  | error e =>
    apply mapMVector_error_of_mem f (List.mem_finRange i) hi
    exact fun j _ hji => ⟨none, h j hji⟩
  | ok c =>
    apply mapMVector_finRange16_of_ok f (oneSlot i c)
    intro j
    by_cases hji : j = i
    · subst j
      simp [oneSlot, hi]
    · have hne : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
      rw [h j hji]
      simp only [oneSlot, Fin.getElem_fin, Vector.getElem_set_ne i.isLt j.isLt hne,
        Vector.getElem_replicate]

/-- An unchanged slot restores the extension, while a changed slot absorbs its nibble. -/
private theorem oneSlot_prependPath (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (i : Nibble) (rest : List Nibble) (ref : Item)
    (out : Option Child) (held : ∀ r, out = some (.held r) → extensionTail rest ref = .held r) :
    (if (oneSlot i (some (extensionTail rest ref))).toArray = (oneSlot i out).toArray then
      .ok (some (.node (.extension (i :: rest) ref)))
    else normalize hash nodes (oneSlot i out) .empty) =
      prependPath hash [i] out := by
  split
  next he =>
    have heq : oneSlot i (some (extensionTail rest ref)) = oneSlot i out := Vector.toArray_inj.mp he
    have hc := congrArg (fun v : Vector (Option Child) 16 => v[i]) heq
    simp [oneSlot] at hc
    rw [← hc]
    cases rest <;> simp [extensionTail, prependPath]
  next he =>
    cases out with
    | none =>
      have hn : oneSlot i none = Vector.replicate 16 none := by
        ext j hj
        simp [oneSlot]
      rw [hn]
      simp [normalize, normalizeWith, prependPath, pure, Except.pure]
    | some c =>
      cases c with
      | held r => exact (he (by rw [held r rfl])).elim
      | node n =>
        unfold oneSlot normalize normalizeWith
        rw [occupied_set_node]
        cases n <;> simp [prependPath, readChildWith, encodeChild]

/-- A branch step down a shared extension reduces to a single child call. -/
private theorem rebuildBranch_shared (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (fuel : Nat) (i : Nibble) (rest : List Nibble)
    (ref : Item) (writes : List (List Nibble × ByteArray)) (hne : writes ≠ [])
    (h : ∀ e ∈ writes, e.1.head? = some i) :
    rebuildBranch hash nodes (rebuild hash nodes fuel)
        (.node (.extension (i :: rest) ref)) writes =
      (rebuild hash nodes fuel (extensionTail rest ref) (strip 1 writes) >>=
        prependPath hash [i]) := by
  have hfind : writes.find? (fun e => e.1 == []) = none := by
    apply List.find?_eq_none.mpr
    intro e he
    have hi := h e he
    simp only [beq_iff_eq]
    intro hn
    simp [hn] at hi
  let old := oneSlot i (some (extensionTail rest ref))
  have hv : childBranchView nodes (.node (.extension (i :: rest) ref)) = .ok (old, .empty) := rfl
  unfold rebuildBranch rebuildBranchWith
  unfold childBranchView at hv
  rw [hv]
  simp only [pure, Except.pure, Bind.bind, Except.bind, hfind, decide_true,
    Bool.true_and, decide_eq_true_eq]
  let f : Nibble → Except WitnessError (Option Child) := fun j =>
    let below := writes.filter fun e => e.1.head? == some j
    if below.isEmpty then .ok old[j]
    else rebuild hash nodes fuel
      (old[j].getD (.held (.bytes .empty))) (strip 1 below)
  have hi : f i = rebuild hash nodes fuel (extensionTail rest ref) (strip 1 writes) := by
    have he : writes.filter (fun e => e.1.head? == some i) = writes :=
      List.filter_eq_self.mpr fun e he => by simp [h e he]
    simp [f, he, hne, old, oneSlot]
  have hj : ∀ j, j ≠ i → f j = .ok none := by
    intro j hji
    have he : writes.filter (fun e => e.1.head? == some j) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simp [h e he, Ne.symm hji]
    have hne' : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
    simp only [f, he, List.isEmpty_nil, ↓reduceIte, old, oneSlot, Fin.getElem_fin,
      Vector.getElem_set_ne i.isLt j.isLt hne', Vector.getElem_replicate]
  have hm := mapMVector_oneSlot f i hj
  rw [hi] at hm
  unfold f at hm
  erw [hm]
  cases hr : rebuild hash nodes fuel (extensionTail rest ref) (strip 1 writes) with
  | error => rfl
  | ok out =>
    exact oneSlot_prependPath hash nodes i rest ref out fun r he =>
      rebuild_held hash nodes (hr.trans (congrArg Except.ok he))

/-- Skipping the shared run gives the branch equation even when the writes split it. -/
theorem rebuild_extension (hash : ByteArray → Hash32)
    (nodes : List (Hash32 × ByteArray)) (fuel : Nat) (segment : List Nibble)
    (ref : Item) (writes : List (List Nibble × ByteArray)) (hne : writes ≠ []) :
    rebuild hash nodes (fuel + 1) (.node (.extension segment ref)) writes =
      rebuildBranch hash nodes (rebuild hash nodes fuel)
        (.node (.extension segment ref)) writes := by
  by_cases hz : extensionRun segment writes = 0
  · rw [rebuild, rebuildWith.eq_def]
    simp only [List.isEmpty_iff, hne, ↓reduceIte, hz]
  cases segment with
  | nil =>
    have hle := foldl_min_le writes (fun e => commonPrefixLength [] e.1) 0
    exact (hz (Nat.eq_zero_of_le_zero hle)).elim
  | cons i rest =>
    have h := head_eq_of_extensionRun_pos (Nat.pos_of_ne_zero hz)
    rw [rebuild_shared hash nodes fuel i rest ref writes hne h,
      rebuildBranch_shared hash nodes fuel i rest ref writes hne h]

/-- Removing the consumed prefix commutes with one step of trie construction. -/
private theorem patricializeStep_strip (hash : ByteArray → Hash32)
    (rec : List (List Nibble × ByteArray) → Nat → Except RlpError (Option InternalNode))
    (d : Nat) (ih : ∀ obj l, (∀ e ∈ obj, d ≤ e.1.length) →
      rec (strip d obj) l = rec obj (d + l))
    (obj : List (List Nibble × ByteArray)) (l : Nat)
    (hlen : ∀ e ∈ obj, d ≤ e.1.length) :
    patricializeStep hash rec (strip d obj) l = patricializeStep hash rec obj (d + l) := by
  match obj with
  | [] => rfl
  | [e] =>
    change Except.ok (some (InternalNode.leaf ((e.1.drop d).drop l) e.2)) =
      (Except.ok (some (InternalNode.leaf (e.1.drop (d + l)) e.2)) : Except RlpError _)
    rw [List.drop_drop]
  | a :: b :: xs =>
    let obj := a :: b :: xs
    have hval : (strip d obj).foldl (fun v e => if e.1.length = l then e.2 else v)
        ByteArray.empty =
        obj.foldl (fun v e => if e.1.length = d + l then e.2 else v) ByteArray.empty := by
      rw [strip, List.foldl_map]
      have hl : ∀ e ∈ obj, d ≤ e.1.length := hlen
      generalize ByteArray.empty = v
      clear_value obj
      induction obj generalizing v with
      | nil => rfl
      | cons e es ih =>
        have := hl e (by simp)
        simp only [List.foldl_cons, show (e.1.drop d).length = e.1.length - d from List.length_drop,
          show e.1.length - d = l ↔ e.1.length = d + l by omega]
        exact ih (fun a ha => hl a (List.mem_cons_of_mem e ha)) _
    have hf (i : Nibble) :
        (strip d obj).filter (fun e => e.1[l]? = some i) =
          strip d (obj.filter fun e => e.1[d + l]? = some i) := by
      simp only [strip, List.filter_map, Function.comp_def, List.getElem?_drop]
    have hr : (strip d obj).foldl
          (fun n e => min n (commonPrefixLength (a.1.drop (d + l)) (e.1.drop l)))
          (a.1.drop (d + l)).length =
        obj.foldl (fun n e => min n (commonPrefixLength (a.1.drop (d + l)) (e.1.drop (d + l))))
          (a.1.drop (d + l)).length := by
      simp only [strip, List.foldl_map, List.drop_drop]
    have hext := fun l => ih obj l hlen
    have hsub := fun (i : Nibble) l => ih (obj.filter fun e => e.1[d + l]? = some i) (l + 1)
      (fun e he => hlen e (List.mem_filter.mp he).1)
    rw [show strip d (a :: b :: xs) =
        (a.1.drop d, a.2) :: (b.1.drop d, b.2) :: strip d xs from rfl,
      patricializeStep_cons_cons, patricializeStep_cons_cons]
    simp only [List.drop_drop, show (a.1.drop d, a.2) :: (b.1.drop d, b.2) :: strip d xs =
      strip d obj from rfl, hr, hf, hval, hext, hsub, Nat.add_assoc]
    rfl

/-- Constructing a trie from suffixes gives the same node as starting at their depth. -/
theorem patricialize_strip (hash : ByteArray → Hash32)
    (obj : List (List Nibble × ByteArray)) (d : Nat) (hlen : ∀ e ∈ obj, d ≤ e.1.length) :
    patricialize hash (strip d obj) 0 = patricialize hash obj d := by
  have aux (fuel : Nat) (entries : List (List Nibble × ByteArray)) (l : Nat)
      (hl : ∀ e ∈ entries, d ≤ e.1.length) :
      patricializeAux hash fuel (strip d entries) l =
        patricializeAux hash fuel entries (d + l) := by
    induction fuel generalizing entries l with
    | zero =>
      rw [patricializeAux_zero, patricializeAux_zero]
      exact patricializeStep_strip hash _ d (fun _ _ _ => rfl) entries l hl
    | succ fuel ih =>
      rw [patricializeAux_add_one, patricializeAux_add_one]
      apply patricializeStep_strip hash _ d _ entries l hl
      exact ih
  let fuel := longestPath obj + longestPath (strip d obj) + 1
  rw [← patricializeAux_eq_patricialize hash (fuel := fuel) (by unfold fuel; omega),
    aux fuel obj 0 hlen]
  exact patricializeAux_eq_patricialize hash (by unfold fuel; omega)

/-- Run the suffix walk at the depth of a full-path submap. -/
abbrev rebuildAt (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    (fuel : Nat) (child : Child) (pre : List Nibble) (writes : List (List Nibble × ByteArray)) :=
  rebuild hash nodes fuel child (strip pre.length writes)

/-- One branch step on full paths with recursive calls on the remaining paths. -/
def rebuildStep (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray)) :
    Nat → Child → List Nibble → List (List Nibble × ByteArray) →
    Except WitnessError (Option Child)
  | 0, _, _, _ => .error (.proof (.missingNode none))
  | fuel + 1, child, pre, writes => do
    -- No write below this child leaves the parent's held item unchanged.
    if writes.isEmpty then return some child
    -- A write below this path requires the node's branch view.
    let (oldChildren, oldValue) ← childBranchView nodes child
    -- Rebuild only the child groups that contain a write.
    let newChildren ← mapMVector (fun nibble => do
      let below := writes.filter fun entry =>
        match entry.1.drop pre.length with
        | next :: _ => next = nibble
        | [] => false
      if below.isEmpty then return oldChildren[nibble]
      let original := oldChildren[nibble].getD (.held (.bytes .empty))
      rebuildAt hash nodes fuel original (pre ++ [nibble]) below) (List.finRange 16)
    -- The write at this path sets or removes the branch value.
    let newValue := match writes.find? fun entry => entry.1 == pre with
      | some (_, value) => value
      | none => oldValue
    -- An unchanged value and child vector keep the original child and require no extra read.
    if decide (oldValue = newValue) && decide (oldChildren.toArray = newChildren.toArray) then
      match child with
      | .held (.bytes data) => if data.size = 0 then return none else return some child
      | _ => return some child
    -- A changed value or child vector is normalized after the affected children are rebuilt.
    normalize hash nodes newChildren newValue

/-- Selecting a child and consuming its nibble commutes with stripping the prefix. -/
private theorem strip_filter_head (pre : List Nibble) (writes : List (List Nibble × ByteArray))
    (i : Nibble) :
    (strip pre.length writes).filter (fun e => e.1.head? == some i) =
      strip pre.length (writes.filter fun e => match e.1.drop pre.length with
        | next :: _ => next = i
        | [] => false) := by
  rw [strip, List.filter_map, strip]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  cases e.1.drop pre.length <;> simp

/-- The write with no remaining path is the write at the prefix. -/
private theorem find_strip_nil {pre : List Nibble} {writes : List (List Nibble × ByteArray)}
    (hw : ∀ e ∈ writes, pre <+: e.1) :
    (strip pre.length writes).find? (fun e => e.1 == []) =
      (writes.find? (fun e => e.1 == pre)).map (fun e => (e.1.drop pre.length, e.2)) := by
  rw [strip, List.find?_map]
  have he : writes.find? ((fun e : List Nibble × ByteArray => e.1 == []) ∘
      fun e => (e.1.drop pre.length, e.2)) = writes.find? (fun e => e.1 == pre) := by
    apply List.find?_congr
    intro e he
    obtain ⟨a, ha⟩ := hw e he
    apply Bool.eq_iff_iff.mpr
    simp [← ha]
  rw [he]

/-- A branch step on suffixes selects the full-path groups of the same branch. -/
theorem rebuildBranch_eq_step (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    (fuel : Nat) (child : Child) {pre : List Nibble} {writes : List (List Nibble × ByteArray)}
    (hw : ∀ e ∈ writes, pre <+: e.1) (hne : writes ≠ []) (hchild : child ≠ .held (.bytes .empty)) :
    rebuildBranch hash nodes (rebuild hash nodes fuel) child (strip pre.length writes) =
      rebuildStep hash nodes (fuel + 1) child pre writes := by
  simp only [rebuildBranch, rebuildBranchWith, rebuildStep, List.isEmpty_iff, hne, ↓reduceIte,
    strip_filter_head, find_strip_nil hw, strip_strip, rebuildAt, List.length_append,
    List.length_singleton]
  have he (es : List (List Nibble × ByteArray)) : strip pre.length es = [] ↔ es = [] := by
    simp [strip]
  simp only [he]
  cases child with
  | node => cases writes.find? (fun e => e.1 == pre) <;> rfl
  | held item =>
    cases item with
    | list => cases writes.find? (fun e => e.1 == pre) <;> rfl
    | bytes data =>
      have hsize : ¬data.size = 0 := fun hz =>
        hchild (congrArg (Child.held ∘ Item.bytes) (ByteArray.size_eq_zero_iff.mp hz))
      simp only [hsize, ↓reduceIte]
      cases writes.find? (fun e => e.1 == pre) <;> rfl

/-- The root hash always takes the branch step when the batch is nonempty. -/
theorem rebuild_root_step (hash : ByteArray → Hash32) (nodes : List (Hash32 × ByteArray))
    (fuel : Nat) (r : Hash32) (writes : List (List Nibble × ByteArray)) :
    rebuild hash nodes (fuel + 1) (.held (.bytes ⟨r.toArray⟩)) writes =
      rebuildStep hash nodes (fuel + 1) (.held (.bytes ⟨r.toArray⟩)) [] writes := by
  rw [rebuild, rebuildWith.eq_def]
  by_cases h : writes = []
  · subst writes
    rfl
  simp only [List.isEmpty_iff, h, ↓reduceIte, size_hashBytes, Nat.succ_ne_zero]
  rw [← rebuildBranch_eq_step hash nodes fuel _ (by simp) h (fun he => by
    have hsize := congrArg (fun c => match c with | .held (.bytes d) => d.size | _ => 0) he
    simp [size_hashBytes] at hsize)]
  simp [strip]

end EthLib.Execution.Trie
