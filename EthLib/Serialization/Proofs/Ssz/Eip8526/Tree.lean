module

public import EthLib.Serialization.Proofs.Ssz.Codec.Binding
public import EthLib.Serialization.Proofs.Ssz.Codec.LengthBinding
public import EthLib.Serialization.Proofs.Ssz.Eip8526.Packing
public import EthLib.Serialization.Ssz.Eip8526.Root

/-!
# Proofs: EIP-8526 40-byte commitment trees

Finite 40-byte commitment trees, collision search, and binding lemmas for `shake256_320`.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

open CommitmentTree

/-- Polymorphic identity-monad reduction for `combineM`, avoiding concrete hash unfolding. -/
private theorem combineM_id (h : ByteArray → ByteArray) (left right : Bytes) :
    (combineM (m := Id) h left right).run = h (left ++ right) := rfl

/-- Reduction of `CommitmentTree.root` on a fork under `shake256_320` to `combine40`. -/
@[simp] theorem root_fork_shake256_320 (left right : CommitmentTree) :
    (CommitmentTree.fork left right).root shake256_320 =
      combine40 (left.root shake256_320) (right.root shake256_320) := by
  rw [CommitmentTree.root, combineM_id]
  rfl

/-- Every leaf in a commitment tree is a complete 40-byte node. -/
def Complete40 : CommitmentTree → Prop
  | .leaf node => node.size = bytesPerChunk40
  | .fork left right => Complete40 left ∧ Complete40 right

/-- Two distinct 80-byte inputs with equal SHAKE256/320 digests. -/
def MessageCollision40 (a b : Bytes) : Prop :=
  a.size = 2 * bytesPerChunk40 ∧ b.size = 2 * bytesPerChunk40 ∧ a ≠ b ∧
    shake256_320 a = shake256_320 b

instance (a b : Bytes) : Decidable (MessageCollision40 a b) := by
  unfold MessageCollision40
  infer_instance

/-- First 80-byte SHAKE256/320 collision between two message lists, if any. -/
def findMessageCollision40 (left right : List Bytes) : Option (Bytes × Bytes) :=
  match left with
  | [] => none
  | a :: rest =>
    match right.find? fun b => decide (MessageCollision40 a b) with
    | some b => some (a, b)
    | none => findMessageCollision40 rest right

/-- When `findMessageCollision40` succeeds, it returns a valid 80-byte collision. -/
theorem findMessageCollision40_valid :
    ∀ {left right : List Bytes} {a b : Bytes}, findMessageCollision40 left right = some (a, b) →
      a ∈ left ∧ b ∈ right ∧ MessageCollision40 a b
  | [], _, _, _, found => by cases found
  | c :: left, right, a, b, found => by
    unfold findMessageCollision40 at found
    split at found
    · rename_i other hfind
      cases found
      have hother := List.find?_some hfind
      exact ⟨List.mem_cons_self, List.mem_of_find?_eq_some hfind, of_decide_eq_true hother⟩
    · obtain ⟨member, rest⟩ := findMessageCollision40_valid found
      exact ⟨List.mem_cons_of_mem _ member, rest⟩

/-- `findMessageCollision40` returns `none` iff no two messages from the two lists collide. -/
theorem findMessageCollision40_eq_none_iff :
    ∀ {left right : List Bytes}, findMessageCollision40 left right = none ↔
      ∀ a ∈ left, ∀ b ∈ right, ¬ MessageCollision40 a b
  | [], _ => by simp [findMessageCollision40]
  | c :: left, right => by
    unfold findMessageCollision40
    split
    · rename_i other hfind
      have hother := List.find?_some hfind
      simp only [reduceCtorEq, false_iff]
      exact fun clean => clean c List.mem_cons_self other (List.mem_of_find?_eq_some hfind)
        (of_decide_eq_true hother)
    · rename_i hfind
      rw [findMessageCollision40_eq_none_iff]
      simp only [List.mem_cons, forall_eq_or_imp, iff_and_self]
      intro _ b member
      simpa using List.find?_eq_none.mp hfind b member

/-- Every 40-byte complete tree has a 40-byte root under `shake256_320`. -/
@[simp] theorem root40_size (tree : CommitmentTree) (complete : Complete40 tree) :
    (tree.root shake256_320).size = bytesPerChunk40 := by
  cases tree with
  | leaf node => exact complete
  | fork left right =>
    rw [root_fork_shake256_320]
    exact combine40_size _ _

/-- Every compression input in a 40-byte complete tree is 80 bytes wide. -/
theorem messages_size40 (tree : CommitmentTree) (complete : Complete40 tree) :
    ∀ message ∈ tree.messages shake256_320, message.size = 2 * bytesPerChunk40 := by
  induction tree with
  | leaf _ => simp [messages]
  | fork left right ihL ihR =>
    intro message member
    simp only [messages, List.mem_cons, List.mem_append] at member
    rcases member with rfl | member | member
    · rw [ByteArray.size_append, root40_size left complete.1, root40_size right complete.2,
        Nat.two_mul]
    · exact ihL complete.1 _ member
    · exact ihR complete.2 _ member

/-- Absence of a SHAKE256/320 collision between two commitment trees. -/
def NoCollision40 (left right : CommitmentTree) : Prop :=
  ¬ Collision left right shake256_320

/-- Equal parent roots of 40-byte complete trees preserve both children or expose a collision. -/
theorem fork_binding40 {left right otherLeft otherRight : CommitmentTree}
    (complete : Complete40 (.fork left right))
    (otherComplete : Complete40 (.fork otherLeft otherRight))
    (same : (CommitmentTree.fork left right).root shake256_320 =
      (CommitmentTree.fork otherLeft otherRight).root shake256_320) :
    (left.root shake256_320 = otherLeft.root shake256_320 ∧
      right.root shake256_320 = otherRight.root shake256_320) ∨
      Collision (.fork left right) (.fork otherLeft otherRight) shake256_320 := by
  by_cases inputs : left.root shake256_320 ++ right.root shake256_320 =
      otherLeft.root shake256_320 ++ otherRight.root shake256_320
  · have joined := congrArg ByteArray.data inputs
    rw [ByteArray.data_append, ByteArray.data_append] at joined
    obtain ⟨lEq, rEq⟩ := Array.append_inj joined
      ((root40_size _ complete.1).trans (root40_size _ otherComplete.1).symm)
    exact .inl ⟨ByteArray.ext lEq, ByteArray.ext rEq⟩
  · have hsame : shake256_320 (left.root shake256_320 ++ right.root shake256_320) =
        shake256_320 (otherLeft.root shake256_320 ++ otherRight.root shake256_320) := by
      simpa [root_fork_shake256_320, combine40] using same
    exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, inputs, hsame⟩

/-- Two 40-byte complete trees with the same shape and equal roots are equal or collide. -/
theorem binding40 (left right : CommitmentTree)
    (complete : Complete40 left) (otherComplete : Complete40 right)
    (shape : SameShape left right)
    (same : left.root shake256_320 = right.root shake256_320) :
    left = right ∨ Collision left right shake256_320 := by
  induction left generalizing right with
  | leaf node =>
    cases right with
    | leaf other => exact .inl (congrArg leaf same)
    | fork _ _ => exact False.elim shape
  | fork a b ihA ihB =>
    cases right with
    | leaf _ => exact False.elim shape
    | fork c d =>
      rcases fork_binding40 complete otherComplete same with equal | collision
      · rcases ihA c complete.1 otherComplete.1 shape.1 equal.1 with rfl | collision
        · rcases ihB d complete.2 otherComplete.2 shape.2 equal.2 with rfl | collision
          · exact .inl rfl
          · exact .inr (collision.right a a)
        · exact .inr (collision.left b d)
      · exact .inr collision

/-- Pad an array of 40-byte child commitment trees with zero 40-byte leaves. -/
def paddedTrees40 (trees : Array CommitmentTree) (index : Nat) : CommitmentTree :=
  trees[index]?.getD (.leaf zeroChunk40)

/-- Perfect binary commitment tree of `depth` over child trees starting at `offset`. -/
def perfectTrees40 : Nat → (Nat → CommitmentTree) → CommitmentTree
  | 0, leaves => leaves 0
  | depth + 1, leaves =>
    .fork (perfectTrees40 depth leaves) (perfectTrees40 depth fun i => leaves (i + 2 ^ depth))

/-- Bounded 40-byte commitment tree for `trees` at declared `capacity`. -/
def boundedTree40 (trees : Array CommitmentTree) (capacity : Nat) : CommitmentTree :=
  perfectTrees40 (depthFor capacity) (paddedTrees40 trees)

/-- Progressive 40-byte commitment tree spine matching `merkleizeProgressiveUnchecked40`. -/
def progressiveTree40 (trees : List CommitmentTree) (level : Nat := 0) : CommitmentTree :=
  ((progressiveWindows trees level).map fun (window, windowLevel) =>
    perfectTrees40 (depthFor (4 ^ windowLevel)) (paddedTrees40 window.toArray)).foldr
      .fork (.leaf zeroChunk40)

/-- Optional mix-in fork wrapping a contents commitment tree. -/
def withMixin40 (tree : CommitmentTree) : Option Bytes → CommitmentTree
  | none => tree
  | some word => .fork tree (.leaf word)

/-- Materialize the child commitment trees of a 40-byte layout under a budget. -/
def layoutTrees40With (build : Desc → Value → Except Err CommitmentTree)
    (layout : MerkleLayout) : Except Err (Array CommitmentTree) :=
  match layout.leaves with
  | .packed chunks => .ok (chunks.map .leaf)
  | .nested values => do
    let trees ← values.mapM fun slot =>
      match slot with
      | none => pure (.leaf zeroChunk40)
      | some (shape, value) => build shape value
    return trees.toArray

/-- Finite 40-byte commitment tree of a value's EIP-8526 root computation under a budget. -/
def valueTree40At : Nat → Desc → Value → Except Err CommitmentTree
  | 0, _, _ => throw .proofIncomplete
  | budget + 1, shape, value => do
    let layout ← merkleLayout8526 shape value
    let trees ← layoutTrees40With (valueTree40At budget) layout
    let content ← match layout.limit with
      | none => pure (progressiveTree40 trees.toList)
      | some capacity =>
        if capacity < trees.size then throw (.merkleizeLimit capacity trees.size)
        else pure (boundedTree40 trees capacity)
    return withMixin40 content layout.mixin
termination_by structural budget _ _ => budget

/-- Finite 40-byte commitment tree of `hashTreeRoot8526 shape value`. -/
def valueTree40 (shape : Desc) (value : Value) : Except Err CommitmentTree :=
  valueTree40At shape.nesting shape value

/-- `perfectTrees40` preserves completeness. -/
theorem perfectTrees40_complete (depth : Nat) (leaves : Nat → CommitmentTree)
    (all : ∀ i, i < 2 ^ depth → Complete40 (leaves i)) :
    Complete40 (perfectTrees40 depth leaves) := by
  induction depth generalizing leaves with
  | zero => exact all 0 (by decide)
  | succ d ih =>
    refine ⟨ih leaves (fun i hi => all i (by rw [Nat.pow_succ]; omega)),
      ih (fun i => leaves (i + 2 ^ d))
        (fun i hi => all (i + 2 ^ d) (by rw [Nat.pow_succ]; omega))⟩

/-- `perfectTrees40`'s root equals `subtreeRoot combine40` over the child roots. -/
theorem perfectTrees40_root (depth : Nat) (leaves : Nat → CommitmentTree) :
    (perfectTrees40 depth leaves).root shake256_320 =
      subtreeRoot combine40 depth (fun i => (leaves i).root shake256_320) := by
  induction depth generalizing leaves with
  | zero => rw [subtreeRoot_zero]; rfl
  | succ d ih =>
    rw [perfectTrees40, root_fork_shake256_320, subtreeRoot_halves, ih leaves,
      ih (fun i => leaves (i + 2 ^ d))]

/-- Root of `boundedTree40` equals `subtreeAt40` over the child roots. -/
theorem boundedTree40_root (trees : Array CommitmentTree) (capacity : Nat) :
    (boundedTree40 trees capacity).root shake256_320 =
      subtreeAt40 (trees.map (CommitmentTree.root · shake256_320)) (depthFor capacity) 0 := by
  rw [boundedTree40, perfectTrees40_root, subtreeAt40_eq]
  apply subtreeRoot_congr
  intro i _
  unfold paddedTrees40 padded
  simp only [Nat.zero_add, Array.getElem?_map]
  cases trees[i]? with
  | none => rfl
  | some t => rfl

/-- Unfolding `progressiveWindows` on a non-empty list. -/
theorem progressiveWindows_cons {α : Type} (hd : α) (tl : List α) (level : Nat) :
    progressiveWindows (hd :: tl) level =
      ((hd :: tl).take (4 ^ level), level) ::
        progressiveWindows ((hd :: tl).drop (4 ^ level)) (level + 1) := by
  rw [progressiveWindows]
  rfl

/-- `progressiveWindows` commutes with `List.map`. -/
private theorem progressiveWindows_map {α β : Type} (f : α → β) (xs : List α) (level : Nat) :
    progressiveWindows (xs.map f) level =
      (progressiveWindows xs level).map fun (w, k) => (w.map f, k) := by
  induction xs, level using progressiveWindows.induct with
  | case1 xs level hempty =>
    have hnil : xs = [] := List.isEmpty_iff.mp hempty
    subst hnil
    simp [progressiveWindows]
  | case2 xs level hne ih =>
    cases xs with
    | nil => simp at hne
    | cons hd tl =>
      rw [List.map_cons, progressiveWindows_cons, progressiveWindows_cons, List.map_cons]
      have htake : (f hd :: tl.map f).take (4 ^ level) = ((hd :: tl).take (4 ^ level)).map f := by
        simp [List.map_cons]
      have hdrop : (f hd :: tl.map f).drop (4 ^ level) = ((hd :: tl).drop (4 ^ level)).map f := by
        simp [List.map_cons]
      rw [htake, hdrop, ih]

/-- Identity-monad `spineM` matches plain `foldr`, stated polymorphically to avoid unfolding. -/
private theorem spineM_id {α : Type} (f : α → α → α) (z : α) (xs : List α) :
    (spineM (m := Id) f z xs).run = xs.foldr f z := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [spineM, List.foldrM_cons, List.foldr_cons]
    exact congrArg (f hd) ih

/-- Root of `progressiveTree40` equals `merkleizeProgressiveUnchecked40` over the child roots. -/
theorem progressiveTree40_root (trees : List CommitmentTree) :
    (progressiveTree40 trees).root shake256_320 =
      merkleizeProgressiveUnchecked40 (trees.map (CommitmentTree.root · shake256_320)) := by
  unfold progressiveTree40 merkleizeProgressiveUnchecked40 spine
  rw [progressiveWindows_map, spineM_id]
  simp only [List.map_map]
  generalize progressiveWindows trees 0 = windows
  induction windows with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨w, lvl⟩ := hd
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply, root_fork_shake256_320]
    rw [ih]
    have hmap : (w.map (CommitmentTree.root · shake256_320)).toArray =
        w.toArray.map (CommitmentTree.root · shake256_320) := by simp
    have hbd : (perfectTrees40 (depthFor (4 ^ lvl)) (paddedTrees40 w.toArray)).root shake256_320 =
        subtreeAt40 (w.map (CommitmentTree.root · shake256_320)).toArray
          (depthFor (4 ^ lvl)) 0 := by
      rw [hmap]
      exact boundedTree40_root w.toArray (4 ^ lvl)
    exact congrArg (combine40 · _) hbd

/-- `lengthWord40` always yields a 40-byte word. -/
theorem lengthWord40_size {n : Nat} {word : Bytes} (h : lengthWord40 n = .ok word) :
    word.size = bytesPerChunk40 := by
  unfold lengthWord40 at h
  cases hw : lengthWord n with
  | error _ => simp [hw, Functor.map, Except.map] at h
  | ok w =>
    simp only [hw, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact extendWord40_size (lengthWord_size hw)

/-- `lengthWord40` is injective. -/
theorem lengthWord40_injective {a b : Nat} {word : Bytes}
    (ha : lengthWord40 a = .ok word) (hb : lengthWord40 b = .ok word) : a = b := by
  unfold lengthWord40 at ha hb
  cases hwa : lengthWord a with
  | error _ => simp [hwa, Functor.map, Except.map] at ha
  | ok wa =>
    cases hwb : lengthWord b with
    | error _ => simp [hwb, Functor.map, Except.map] at hb
    | ok wb =>
      simp only [hwa, Functor.map, Except.map, Except.ok.injEq] at ha
      simp only [hwb, Functor.map, Except.map, Except.ok.injEq] at hb
      have hweq : wa = wb :=
        extendWord40_injective ((lengthWord_size hwa).trans (lengthWord_size hwb).symm)
          (ha.trans hb.symm)
      subst hweq
      exact lengthWord_injective hwa hwb

/-- `selectorWord40` always yields a 40-byte word. -/
theorem selectorWord40_size {sel : Nat} {word : Bytes} (h : selectorWord40 sel = .ok word) :
    word.size = bytesPerChunk40 := by
  unfold selectorWord40 at h
  cases hw : selectorWord sel with
  | error _ => simp [hw, Functor.map, Except.map] at h
  | ok w =>
    simp only [hw, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    unfold selectorWord at hw
    cases hc : checkSelector sel with
    | error _ => simp [hc, bind, Except.bind] at hw
    | ok _ =>
      simp only [hc, bind, Except.bind] at hw
      exact extendWord40_size (lengthWord_size hw)

/-- `selectorWord40` is injective. -/
theorem selectorWord40_injective {a b : Nat} {word : Bytes}
    (ha : selectorWord40 a = .ok word) (hb : selectorWord40 b = .ok word) : a = b := by
  unfold selectorWord40 at ha hb
  cases hwa : selectorWord a with
  | error _ => simp [hwa, Functor.map, Except.map] at ha
  | ok wa =>
    cases hwb : selectorWord b with
    | error _ => simp [hwb, Functor.map, Except.map] at hb
    | ok wb =>
      simp only [hwa, Functor.map, Except.map, Except.ok.injEq] at ha
      simp only [hwb, Functor.map, Except.map, Except.ok.injEq] at hb
      unfold selectorWord at hwa hwb
      cases hca : checkSelector a with
      | error _ => simp [hca, bind, Except.bind] at hwa
      | ok _ =>
        cases hcb : checkSelector b with
        | error _ => simp [hcb, bind, Except.bind] at hwb
        | ok _ =>
          simp only [hca, bind, Except.bind] at hwa
          simp only [hcb, bind, Except.bind] at hwb
          have hweq : wa = wb :=
            extendWord40_injective ((lengthWord_size hwa).trans (lengthWord_size hwb).symm)
              (ha.trans hb.symm)
          subst hweq
          exact lengthWord_injective hwa hwb

/-- `activeFieldsWord40` always yields a 40-byte word. -/
theorem activeFieldsWord40_size {active : List Bool} {word : Bytes}
    (h : activeFieldsWord40 active = .ok word) : word.size = bytesPerChunk40 := by
  unfold activeFieldsWord40 at h
  cases hw : activeFieldsWord active with
  | error _ => simp [hw, Functor.map, Except.map] at h
  | ok w =>
    simp only [hw, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact extendWord40_size (activeFieldsWord_size hw)

/-- Comparing two `withMixin40` trees with equal roots and no collision preserves both parts. -/
theorem withMixin40_comparison {a b : CommitmentTree} {ma mb : Option Bytes}
    (sameKind : ma.isSome = mb.isSome)
    (compA : Complete40 (withMixin40 a ma)) (compB : Complete40 (withMixin40 b mb))
    (clean : NoCollision40 (withMixin40 a ma) (withMixin40 b mb))
    (same : (withMixin40 a ma).root shake256_320 = (withMixin40 b mb).root shake256_320) :
    ma = mb ∧ a.root shake256_320 = b.root shake256_320 := by
  cases ma with
  | none =>
    cases mb with
    | none => exact ⟨rfl, same⟩
    | some _ => simp at sameKind
  | some wa =>
    cases mb with
    | none => simp at sameKind
    | some wb =>
      rcases fork_binding40 compA compB same with ⟨hc, hw⟩ | col
      · exact ⟨congrArg some hw, hc⟩
      · exact False.elim (clean col)

/-- Restricting `NoCollision40` from `withMixin40` to the inner content tree. -/
theorem noCollision40_of_withMixin {a b : CommitmentTree} {ma mb : Option Bytes}
    (clean : NoCollision40 (withMixin40 a ma) (withMixin40 b mb)) : NoCollision40 a b := by
  cases ma <;> cases mb
  · exact clean
  · intro col
    obtain ⟨x, hx, y, hy, r⟩ := col
    exact clean ⟨x, hx, y, by simp [withMixin40, messages, hy], r⟩
  · intro col
    obtain ⟨x, hx, y, hy, r⟩ := col
    exact clean ⟨x, by simp [withMixin40, messages, hx], y, hy, r⟩
  · intro col
    exact clean (col.left _ _)

/-- Equal `perfectTrees40` roots without collisions determine all leaf trees in range. -/
theorem perfectTrees40_eq_of_noCollision (depth : Nat)
    {f g : Nat → CommitmentTree}
    (compF : Complete40 (perfectTrees40 depth f))
    (compG : Complete40 (perfectTrees40 depth g))
    (clean : NoCollision40 (perfectTrees40 depth f) (perfectTrees40 depth g))
    (same : (perfectTrees40 depth f).root shake256_320 =
      (perfectTrees40 depth g).root shake256_320) :
    ∀ i < 2 ^ depth, (f i).root shake256_320 = (g i).root shake256_320 ∧
      NoCollision40 (f i) (g i) := by
  induction depth generalizing f g with
  | zero =>
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    exact ⟨same, clean⟩
  | succ d ih =>
    rcases fork_binding40 compF compG same with ⟨hl, hr⟩ | col
    · intro i hi
      by_cases hleft : i < 2 ^ d
      · exact ih compF.1 compG.1 (fun c => clean (c.left _ _)) hl i hleft
      · have hright : i - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
        have heq : (i - 2 ^ d) + 2 ^ d = i := by omega
        simpa [heq] using ih compF.2 compG.2 (fun c => clean (c.right _ _)) hr (i - 2 ^ d) hright
    · exact False.elim (clean col)

/-- Equal `progressiveTree40` roots without collisions preserve every leaf of equal-length lists. -/
theorem progressiveTree40_eq_of_noCollision {xs ys : List CommitmentTree}
    (sameLen : xs.length = ys.length)
    (compX : Complete40 (progressiveTree40 xs))
    (compY : Complete40 (progressiveTree40 ys))
    (clean : NoCollision40 (progressiveTree40 xs) (progressiveTree40 ys))
    (same : (progressiveTree40 xs).root shake256_320 = (progressiveTree40 ys).root shake256_320) :
    ∀ i (h1 : i < xs.length) (h2 : i < ys.length),
      (xs[i]'h1).root shake256_320 = (ys[i]'h2).root shake256_320 ∧
      NoCollision40 (xs[i]'h1) (ys[i]'h2) := by
  have haux : ∀ (a b : List CommitmentTree) (lvl : Nat),
      a.length = b.length →
      Complete40 (progressiveTree40 a lvl) →
      Complete40 (progressiveTree40 b lvl) →
      NoCollision40 (progressiveTree40 a lvl) (progressiveTree40 b lvl) →
      (progressiveTree40 a lvl).root shake256_320 = (progressiveTree40 b lvl).root shake256_320 →
      ∀ i (h1 : i < a.length) (h2 : i < b.length),
        (a[i]'h1).root shake256_320 = (b[i]'h2).root shake256_320 ∧
        NoCollision40 (a[i]'h1) (b[i]'h2) := by
    intro a
    induction a using WellFounded.induction (measure List.length).wf with
    | h a ih =>
      intro b lvl hlen cA cB cl sm i h1 h2
      cases a with
      | nil => simp at h1
      | cons ah at_ =>
        cases b with
        | nil => simp at h2
        | cons bh bt_ =>
          have hA : progressiveTree40 (ah :: at_) lvl =
              .fork (perfectTrees40 (depthFor (4 ^ lvl))
                  (paddedTrees40 ((ah :: at_).take (4 ^ lvl)).toArray))
                (progressiveTree40 ((ah :: at_).drop (4 ^ lvl)) (lvl + 1)) := by
            unfold progressiveTree40
            rw [progressiveWindows_cons]
            rfl
          have hB : progressiveTree40 (bh :: bt_) lvl =
              .fork (perfectTrees40 (depthFor (4 ^ lvl))
                  (paddedTrees40 ((bh :: bt_).take (4 ^ lvl)).toArray))
                (progressiveTree40 ((bh :: bt_).drop (4 ^ lvl)) (lvl + 1)) := by
            unfold progressiveTree40
            rw [progressiveWindows_cons]
            rfl
          rw [hA] at cA cl sm
          rw [hB] at cB cl sm
          rcases fork_binding40 cA cB sm with ⟨hwEq, htailEq⟩ | col
          · have hwClean : NoCollision40
                (perfectTrees40 (depthFor (4 ^ lvl))
                  (paddedTrees40 ((ah :: at_).take (4 ^ lvl)).toArray))
                (perfectTrees40 (depthFor (4 ^ lvl))
                  (paddedTrees40 ((bh :: bt_).take (4 ^ lvl)).toArray)) :=
              fun c => cl (c.left _ _)
            by_cases hin : i < 4 ^ lvl
            · have hlt2 : i < 2 ^ depthFor (4 ^ lvl) :=
                Nat.lt_of_lt_of_le hin (le_two_pow_depthFor (4 ^ lvl))
              have hleaf := perfectTrees40_eq_of_noCollision (depthFor (4 ^ lvl)) cA.1 cB.1
                hwClean hwEq i hlt2
              have hta : ((ah :: at_).take (4 ^ lvl)).toArray[i]? = some ((ah :: at_)[i]'h1) := by
                have hti : i < ((ah :: at_).take (4 ^ lvl)).length := by
                  rw [List.length_take]; omega
                rw [Array.getElem?_eq_getElem (by simpa using hti)]
                simp [List.getElem_take]
              have htb : ((bh :: bt_).take (4 ^ lvl)).toArray[i]? = some ((bh :: bt_)[i]'h2) := by
                have hti : i < ((bh :: bt_).take (4 ^ lvl)).length := by
                  rw [List.length_take]; omega
                rw [Array.getElem?_eq_getElem (by simpa using hti)]
                simp [List.getElem_take]
              simpa [paddedTrees40, hta, htb] using hleaf
            · have hpos : 0 < 4 ^ lvl := Nat.pos_of_neZero _
              have hdropLt : ((ah :: at_).drop (4 ^ lvl)).length < (ah :: at_).length := by
                simp; omega
              have hdropLen : ((ah :: at_).drop (4 ^ lvl)).length =
                  ((bh :: bt_).drop (4 ^ lvl)).length := by
                simp [hlen]
              have h1d : i - 4 ^ lvl < ((ah :: at_).drop (4 ^ lvl)).length := by
                rw [List.length_drop]; omega
              have h2d : i - 4 ^ lvl < ((bh :: bt_).drop (4 ^ lvl)).length := by
                rw [List.length_drop]; omega
              have htail := ih ((ah :: at_).drop (4 ^ lvl)) hdropLt ((bh :: bt_).drop (4 ^ lvl))
                (lvl + 1) hdropLen cA.2 cB.2 (fun c => cl (c.right _ _)) htailEq
                (i - 4 ^ lvl) h1d h2d
              have heqA : ((ah :: at_).drop (4 ^ lvl))[i - 4 ^ lvl]'h1d =
                  (ah :: at_)[i]'h1 := by
                simp [List.getElem_drop, show 4 ^ lvl + (i - 4 ^ lvl) = i by omega]
              have heqB : ((bh :: bt_).drop (4 ^ lvl))[i - 4 ^ lvl]'h2d =
                  (bh :: bt_)[i]'h2 := by
                simp [List.getElem_drop, show 4 ^ lvl + (i - 4 ^ lvl) = i by omega]
              simpa [heqA, heqB] using htail
          · exact False.elim (cl col)
  exact haux xs ys 0 sameLen compX compY clean same

end EthLib.Serialization.Ssz.Eip8526
