module

public import EthLib.Consensus.DepositTree
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Transition.Genesis
public import EthLib.Serialization.Proofs.Ssz.Merkle.Tree
public import EthLib.Serialization.Proofs.Ssz.Typed.RootedList
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Serialization.Proofs.Ssz.Merkle.Branch

/-!
# Proofs: the deposit tree computes the SSZ deposit root

Pushing deposits one at a time builds the tree that holds them all from the left.

Its root is the SSZ root of the list of their data, which the chain votes on.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

namespace DepositMerkleTree

/-! ## The hashes are those of SSZ -/

/-- The parent of two nodes is the SSZ parent of their bytes. -/
@[simp] theorem toArray_hashPair (left right : Root) :
    ⟨(hashPair left right).toArray⟩ = combine ⟨left.toArray⟩ ⟨right.toArray⟩ :=
  rfl

/-- The root of an empty subtree is the SSZ root of the zero subtree of that height. -/
@[simp] theorem toArray_zeroNode (height : Nat) :
    ⟨(zeroNode height).toArray⟩ = zeroSubtree height := by
  -- Two nodes are equal when the arrays that hold their bytes are.
  apply ByteArray.ext
  apply Array.ext
  · simp [zeroNode, zeroSubtree_size, bytesPerChunk]
  · intro i _ within
    simp only [zeroNode, Vector.getElem_toArray, Vector.getElem_ofFn,
      Base.byteArray_getElem?_eq_data, Array.getElem?_eq_getElem within, Option.getD_some]

/-- The empty subtree of height zero is the zero leaf. -/
@[simp] theorem zeroNode_zero : zeroNode 0 = Vector.replicate 32 0 := by
  apply Vector.toArray_inj.mp
  apply ByteArray.mk.inj
  rw [toArray_zeroNode, zeroSubtree_eq]
  rfl

/-- An empty subtree one level up is the parent of two empty subtrees one level down. -/
theorem zeroNode_succ (height : Nat) :
    zeroNode (height + 1) = hashPair (zeroNode height) (zeroNode height) := by
  apply Vector.toArray_inj.mp
  apply ByteArray.mk.inj
  rw [toArray_hashPair, toArray_zeroNode, toArray_zeroNode, zeroSubtree_eq, zeroSubtree_eq]
  rfl

/-- An empty subtree is the zero subtree of the deposit node hash. -/
theorem zeroNode_eq (height : Nat) :
    zeroNode height = zeroRoot hashPair (Vector.replicate 32 0) height := by
  induction height with
  | zero => rw [zeroNode_zero]; rfl
  | succ height ih => rw [zeroNode_succ, zeroRoot_succ, ih]

/-- A count below 2^256 has its word: the count in 32 little-endian bytes. -/
theorem countWord_of_lt {count : Nat} (fits : count < 2 ^ 256) :
    ∃ word, countWord count = .ok word ∧ ⟨word.toArray⟩ = uintBytes bytesPerChunk count := by
  unfold countWord
  -- The length word is 32 bytes wide, so the word holds its bytes as they are.
  simp only [lengthWord_of_lt fits, uintBytes_size, ↓reduceDIte]
  exact ⟨_, rfl, rfl⟩

/-- A count below 2^256 mixes in: the SSZ root with that length mixed in. -/
theorem mixInCount_eq_ok (root : Root) {count : Nat} (fits : count < 2 ^ 256) :
    ∃ mixed, mixInCount root count = .ok mixed ∧
      ⟨mixed.toArray⟩ = mixIn ⟨root.toArray⟩ (uintBytes bytesPerChunk count) := by
  obtain ⟨word, made, bytes⟩ := countWord_of_lt fits
  refine ⟨hashPair root word, by simp [mixInCount, made, bind, Except.bind, pure, Except.pure],
    ?_⟩
  rw [toArray_hashPair, bytes]
  rfl

/-! ## Pushing builds the tree of all leaves -/

/-- A subtree above the leaves with some leaves splits them between its two halves. -/
theorem create_succ_of_ne_nil {leaves : List Root} (nonempty : leaves ≠ []) (height : Nat) :
    create leaves (height + 1)
      = .node (create (leaves.take (min (2 ^ height) leaves.length)) height)
          (create (leaves.drop (min (2 ^ height) leaves.length)) height) := by
  cases leaves with
  | nil => exact absurd rfl nonempty
  | cons first rest => rfl

/-- The subtree of some leaves is full exactly when they fill all its leaves. -/
theorem isFull_create (leaves : List Root) (height : Nat) (fits : leaves.length ≤ 2 ^ height) :
    (create leaves height).isFull = decide (leaves.length = 2 ^ height) := by
  induction height generalizing leaves with
  | zero =>
    match leaves, fits with
    | [], _ => rfl
    | [_], _ => rfl
  | succ height ih =>
    by_cases empty : leaves = []
    · subst empty
      simp [create, isFull, Nat.ne_of_lt (Nat.two_pow_pos (height + 1))]
    · have nonempty := empty
      rw [create_succ_of_ne_nil nonempty, isFull, ih _ (by simp; omega)]
      simp only [List.length_drop, Nat.pow_succ] at fits ⊢
      grind

/-- Pushing into the subtree of some leaves gives the subtree of those leaves and one more. -/
theorem pushLeaf_create (leaf : Root) (leaves : List Root) (height : Nat)
    (room : leaves.length < 2 ^ height) :
    (create leaves height).pushLeaf leaf = some (create (leaves ++ [leaf]) height) := by
  induction height generalizing leaves with
  | zero =>
    match leaves, room with
    | [], _ => rfl
  | succ height ih =>
    by_cases empty : leaves = []
    · subst empty
      rfl
    · have more : leaves ++ [leaf] ≠ [] := by simp
      rw [create_succ_of_ne_nil empty, create_succ_of_ne_nil more, pushLeaf]
      simp only [Nat.pow_succ] at room
      by_cases half : leaves.length < 2 ^ height
      · rw [isFull_create _ _ (by simp; omega)]
        have split : min (2 ^ height) leaves.length = leaves.length := by omega
        have split' : min (2 ^ height) (leaves.length + 1) = leaves.length + 1 := by omega
        simp only [List.length_append, List.length_singleton, split, split']
        have whole : (leaves ++ [leaf]).take (leaves.length + 1) = leaves ++ [leaf] :=
          List.take_of_length_le (by simp)
        simp [Nat.ne_of_lt half, ih leaves half, whole]
      · rw [isFull_create _ _ (by simp; omega)]
        have split : min (2 ^ height) leaves.length = 2 ^ height := by omega
        have split' : min (2 ^ height) (leaves.length + 1) = 2 ^ height := by omega
        have rest : (leaves.drop (2 ^ height)).length < 2 ^ height := by simp; omega
        simp only [List.length_append, List.length_singleton, split, split']
        simp [split, ih _ rest, List.take_append_of_le_length (Nat.le_of_not_lt half),
          List.drop_append_of_le_length (Nat.le_of_not_lt half)]

/-- The root of the subtree of leaves that fit is their Merkle root, padded with zero leaves. -/
theorem root_create (leaves : List Root) (height : Nat) (fits : leaves.length ≤ 2 ^ height) :
    (create leaves height).root
      = subtreeRoot hashPair height (padded (Vector.replicate 32 0) leaves.toArray) := by
  induction height generalizing leaves with
  | zero =>
    match leaves, fits with
    | [], _ => simp [create, root, subtreeRoot_zero, padded]
    | [_], _ => rfl
  | succ height ih =>
    by_cases empty : leaves = []
    · -- No leaf: the root of a tree of zero leaves.
      subst empty
      rw [create, root, zeroNode_eq]
      exact (subtreeRoot_const_zero hashPair _ (height + 1)).symm
    · -- Each half of the split is the matching half of the padded leaves.
      simp only [Nat.pow_succ] at fits
      rw [create_succ_of_ne_nil empty, root, ih _ (by simp; omega), ih _ (by simp; omega),
        subtreeRoot_halves]
      congr 1
      · apply subtreeRoot_congr
        intro i below
        simp only [padded, List.getElem?_toArray, List.getElem?_take]
        grind
      · apply subtreeRoot_congr
        intro i below
        simp only [padded, List.getElem?_toArray, List.getElem?_drop]
        grind

/-- A Merkle root over roots, read as bytes, is the Merkle root over their bytes. -/
theorem toArray_subtreeRoot (height : Nat) (leaves : Nat → Root) :
    ⟨(subtreeRoot hashPair height leaves).toArray⟩
      = subtreeRoot combine height fun i => ⟨(leaves i).toArray⟩ := by
  induction height generalizing leaves with
  | zero => rfl
  | succ height ih => rw [subtreeRoot_halves, subtreeRoot_halves, toArray_hashPair, ih, ih]

/-- The root of the subtree of some leaves is the SSZ root of those leaves, padded with zeros. -/
theorem toArray_root_create (leaves : List Root) (height : Nat)
    (fits : leaves.length ≤ 2 ^ height) :
    ⟨(create leaves height).root.toArray⟩
      = subtreeAt (leaves.map fun leaf => ⟨leaf.toArray⟩).toArray height 0 := by
  rw [root_create leaves height fits, toArray_subtreeRoot, subtreeAt_eq_subtreeRoot]
  congr 1
  funext i
  simp only [padded, Nat.zero_add, List.getElem?_toArray, List.getElem?_map]
  cases leaves[i]? <;> rfl

/-- Finalization keeps the root of every subtree. -/
@[simp] theorem root_finalize (tree : DepositMerkleTree) (count height : Nat) :
    (tree.finalize count height).root = tree.root := by
  induction tree generalizing count height with
  | node left right ihl ihr =>
    cases height with
    | zero => rfl
    | succ height =>
      rw [finalize]
      split
      · rfl
      · simp only [root, ihl]
        split <;> simp [ihr]
  | _ => cases height <;> rfl

/-- Two halves of leaves, the right one empty unless the left one is full, make one subtree. -/
theorem root_create_append {left right : List Root} {height : Nat}
    (leftFits : left.length ≤ 2 ^ height) (rightFits : right.length ≤ 2 ^ height)
    (packed : right = [] ∨ left.length = 2 ^ height) :
    (create (left ++ right) (height + 1)).root
      = hashPair (create left height).root (create right height).root := by
  by_cases empty : left ++ right = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp empty
    simp [create, root, zeroNode_succ]
  · have split : min (2 ^ height) (left ++ right).length = left.length := by
      rcases packed with rfl | full <;> simp <;> omega
    rw [create_succ_of_ne_nil empty, root, split]
    simp

/--
A sparse subtree of a height that stands for some leaves.

A finalized subtree keeps only the root of its leaves, and a zero subtree has none.

Its leaves fill from the left, so a right half has leaves only when the left half is full.
-/
inductive Holds : Nat → DepositMerkleTree → List Root → Prop where
  /-- An empty subtree holds no leaf. -/
  | zero (height : Nat) : Holds height (.zero height) []
  /-- A leaf holds itself. -/
  | leaf (hash : Root) : Holds 0 (.leaf hash) [hash]
  /-- A finalized subtree holds the leaves that fill it and give its root. -/
  | finalized {height : Nat} {leaves : List Root} (full : leaves.length = 2 ^ height) :
      Holds height (.finalized (2 ^ height) (create leaves height).root) leaves
  /-- A node holds the leaves of its left half, then those of its right half. -/
  | node {height : Nat} {left right : DepositMerkleTree} {leftLeaves rightLeaves : List Root} :
      Holds height left leftLeaves → Holds height right rightLeaves →
      (rightLeaves = [] ∨ leftLeaves.length = 2 ^ height) →
      Holds (height + 1) (.node left right) (leftLeaves ++ rightLeaves)

/-- The right half of a split of leaves is empty unless the left half is full. -/
theorem packed_split (leaves : List Root) (height : Nat) :
    leaves.drop (min (2 ^ height) leaves.length) = []
      ∨ (leaves.take (min (2 ^ height) leaves.length)).length = 2 ^ height := by
  by_cases short : leaves.length ≤ 2 ^ height
  · left
    simp
    omega
  · right
    simp
    omega

/-- The full subtree of some leaves holds them. -/
theorem holds_create (leaves : List Root) (height : Nat) (fits : leaves.length ≤ 2 ^ height) :
    Holds height (create leaves height) leaves := by
  induction height generalizing leaves with
  | zero =>
    match leaves, fits with
    | [], _ => exact .zero 0
    | [hash], _ => exact .leaf hash
  | succ height ih =>
    by_cases empty : leaves = []
    · subst empty
      exact .zero _
    · simp only [Nat.pow_succ] at fits
      have holds := Holds.node (ih _ (by simp; omega)) (ih _ (by simp; omega))
        (packed_split leaves height)
      rwa [List.take_append_drop, ← create_succ_of_ne_nil empty] at holds

namespace Holds

/-- A subtree holds at most as many leaves as its height leaves room for. -/
theorem length_le {height : Nat} {tree : DepositMerkleTree} {leaves : List Root}
    (holds : Holds height tree leaves) : leaves.length ≤ 2 ^ height := by
  induction holds with
  | zero => simp
  | leaf => simp
  | finalized full => omega
  | node _ _ packed ihl ihr =>
    simp only [List.length_append, Nat.pow_succ]
    rcases packed with rfl | full
    · simp only [List.length_nil, Nat.add_zero]
      omega
    · omega

/-- A subtree has the root of the full subtree of the leaves it holds. -/
theorem root_eq {height : Nat} {tree : DepositMerkleTree} {leaves : List Root}
    (holds : Holds height tree leaves) : tree.root = (create leaves height).root := by
  induction holds with
  | zero => simp [create, root]
  | leaf => rfl
  | finalized => rfl
  | node hl hr packed ihl ihr =>
    rw [root, ihl, ihr, root_create_append hl.length_le hr.length_le packed]

/-- A sparse subtree has the Merkle root of the leaves it holds, padded with zero leaves. -/
theorem root_eq_subtreeRoot {height : Nat} {tree : DepositMerkleTree} {leaves : List Root}
    (holds : Holds height tree leaves) :
    tree.root = subtreeRoot hashPair height (padded (Vector.replicate 32 0) leaves.toArray) :=
  holds.root_eq.trans (root_create leaves height holds.length_le)

/-- A subtree is full exactly when it holds as many leaves as it has room for. -/
theorem isFull_eq {height : Nat} {tree : DepositMerkleTree} {leaves : List Root}
    (holds : Holds height tree leaves) : tree.isFull = decide (leaves.length = 2 ^ height) := by
  induction holds with
  | zero height => simp [isFull, Nat.ne_of_lt (Nat.two_pow_pos height)]
  | leaf => rfl
  | finalized full => simp [isFull, full]
  | @node h _ _ _ _ hl hr packed ihl ihr =>
    rw [isFull, ihr]
    have := hl.length_le
    have := hr.length_le
    simp only [List.length_append, Nat.pow_succ]
    rcases packed with rfl | full
    · have := Nat.two_pow_pos h
      simp only [List.length_nil, Nat.add_zero, decide_eq_decide]
      omega
    · simp [full]
      omega

/-- Pushing into a subtree with room holds one more leaf. -/
theorem pushLeaf {height : Nat} {tree : DepositMerkleTree} {leaves : List Root}
    (holds : Holds height tree leaves) (leaf : Root) (room : leaves.length < 2 ^ height) :
    ∃ pushed, tree.pushLeaf leaf = some pushed ∧ Holds height pushed (leaves ++ [leaf]) := by
  induction holds with
  | zero height =>
    exact ⟨_, rfl, holds_create _ _ (by simp; exact Nat.two_pow_pos height)⟩
  | leaf => simp at room
  | finalized full => omega
  | @node h left right leftLeaves rightLeaves hl hr packed ihl ihr =>
    have := hl.length_le
    have := hr.length_le
    simp only [List.length_append, Nat.pow_succ] at room
    rw [DepositMerkleTree.pushLeaf, hl.isFull_eq]
    by_cases full : leftLeaves.length = 2 ^ h
    · obtain ⟨pushed, pushes, holds⟩ := ihr (by omega)
      refine ⟨.node left pushed, by simp [full, pushes], ?_⟩
      rw [List.append_assoc]
      exact .node hl holds (.inr full)
    · obtain rfl : rightLeaves = [] := packed.resolve_right full
      obtain ⟨pushed, pushes, holds⟩ := ihl (by simp at room; omega)
      refine ⟨.node pushed right, by simp [full, pushes], ?_⟩
      simpa using Holds.node holds hr (.inl rfl)

end Holds

/-- The full subtree of some leaves has no finalized subtree. -/
@[simp] theorem getFinalized_create (leaves : List Root) (height : Nat) :
    (create leaves height).getFinalized = ([], 0) := by
  induction height generalizing leaves with
  | zero =>
    cases leaves <;> rfl
  | succ height ih =>
    by_cases empty : leaves = []
    · subst empty
      rfl
    · rw [create_succ_of_ne_nil empty]
      simp [getFinalized, ih]

/-- Finalizing all the leaves of a full subtree replaces it by its root. -/
theorem finalize_create_full (leaves : List Root) (height count : Nat)
    (full : leaves.length = 2 ^ height) (covers : 2 ^ height ≤ count) :
    (create leaves height).finalize count height
      = .finalized (2 ^ height) (create leaves height).root := by
  cases height with
  | zero =>
    match leaves, full with
    | [_], _ => rfl
  | succ height =>
    have empty : leaves ≠ [] := by
      intro empty
      subst empty
      have := Nat.two_pow_pos (height + 1)
      simp at full
      omega
    rw [create_succ_of_ne_nil empty, finalize, ite_eq_left covers]

/--
Finalizing the first deposits of a full subtree keeps its leaves and counts the finalized ones.

Its finalized roots rebuild a subtree that holds exactly the finalized leaves.
-/
theorem finalize_create (leaves : List Root) (height count : Nat)
    (fits : leaves.length ≤ 2 ^ height) (positive : 0 < count) (within : count ≤ leaves.length) :
    Holds height ((create leaves height).finalize count height) leaves
      ∧ ((create leaves height).finalize count height).getFinalized.2 = count
      ∧ ((create leaves height).finalize count height).getFinalized.1 ≠ []
      ∧ ∃ rebuilt,
          fromSnapshotParts ((create leaves height).finalize count height).getFinalized.1 count
            height = some rebuilt
          ∧ Holds height rebuilt (leaves.take count) := by
  induction height generalizing leaves count with
  | zero =>
    match leaves, fits with
    | [], _ =>
      simp at within
      omega
    | [hash], _ =>
      obtain rfl : count = 1 := by simp at within; omega
      have leaf : (create [hash] 0).finalize 1 0 = .finalized 1 hash := rfl
      rw [leaf]
      exact ⟨.finalized (leaves := [hash]) rfl, rfl, by simp [getFinalized],
        .finalized 1 hash, by simp [getFinalized, fromSnapshotParts],
        .finalized (leaves := [hash]) rfl⟩
  | succ height ih =>
    have empty : leaves ≠ [] := by
      intro empty
      subst empty
      simp at within
      omega
    have packed := packed_split leaves height
    simp only [Nat.pow_succ] at fits
    by_cases all : 2 ^ (height + 1) ≤ count
    · have whole : leaves.length = 2 ^ (height + 1) := by simp only [Nat.pow_succ] at all ⊢; omega
      obtain rfl : count = 2 ^ (height + 1) := by simp only [Nat.pow_succ] at all ⊢; omega
      rw [finalize_create_full leaves (height + 1) _ whole (Nat.le_refl _)]
      refine ⟨.finalized whole, rfl, by simp [getFinalized],
        .finalized (2 ^ (height + 1)) (create leaves (height + 1)).root,
        by simp [getFinalized, fromSnapshotParts], ?_⟩
      rw [List.take_of_length_le (by omega)]
      exact .finalized whole
    · have below : count < 2 ^ height * 2 := by rw [← Nat.pow_succ]; omega
      rw [create_succ_of_ne_nil empty, finalize, ite_eq_right all]
      dsimp only
      by_cases half : 2 ^ height < count
      · rw [ite_eq_left half]
        have split : min (2 ^ height) leaves.length = 2 ^ height := by omega
        rw [split] at packed ⊢
        have full : (leaves.take (2 ^ height)).length = 2 ^ height := by simp; omega
        rw [finalize_create_full _ _ _ full (Nat.le_of_lt half)]
        obtain ⟨holds, counted, nonempty, rebuilt, parts, rebuiltHolds⟩ :=
          ih (leaves.drop (2 ^ height)) (count - 2 ^ height) (by simp; omega) (by omega)
            (by simp; omega)
        have notAll : count ≠ 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
        have notPast : ¬2 ^ (height + 1) < count := by rw [Nat.pow_succ]; omega
        have notLeft : ¬count ≤ 2 ^ height := by omega
        refine ⟨?_, ?_, by simp [getFinalized],
          .node (.finalized (2 ^ height) (create (leaves.take (2 ^ height)) height).root) rebuilt,
          ?_, ?_⟩
        · have := Holds.node (.finalized full) holds (.inr full)
          rwa [List.take_append_drop] at this
        · simp [getFinalized, counted]
          omega
        · simp [getFinalized, fromSnapshotParts, notAll, notPast, notLeft, Nat.ne_of_gt positive,
            parts]
        · have := Holds.node (.finalized full) rebuiltHolds (.inr full)
          rwa [← List.take_add, Nat.add_sub_cancel' (Nat.le_of_lt half)] at this
      · rw [ite_eq_right half]
        have inLeft : count ≤ min (2 ^ height) leaves.length := by omega
        obtain ⟨holds, counted, nonempty, rebuilt, parts, rebuiltHolds⟩ :=
          ih (leaves.take (min (2 ^ height) leaves.length)) count (by simp; omega) positive
            (by simp; omega)
        obtain ⟨first, rest, listed⟩ := List.exists_cons_of_ne_nil nonempty
        have notAll : count ≠ 2 ^ (height + 1) := by rw [Nat.pow_succ]; omega
        have notPast : ¬2 ^ (height + 1) < count := by rw [Nat.pow_succ]; omega
        have inHalf : count ≤ 2 ^ height := by omega
        refine ⟨?_, ?_, by simp [getFinalized, nonempty], .node rebuilt (.zero height), ?_, ?_⟩
        · have := Holds.node holds (holds_create _ _ (by simp; omega)) packed
          rwa [List.take_append_drop] at this
        · simp [getFinalized, counted]
        · rw [listed] at parts
          simp [getFinalized, listed, fromSnapshotParts, notAll, notPast, inHalf,
            Nat.ne_of_gt positive, parts]
        · have := Holds.node rebuiltHolds (.zero height) (.inl rfl)
          simpa [List.take_take, Nat.min_eq_left inLeft] using this


end DepositMerkleTree

namespace DepositTreeSnapshot

open DepositMerkleTree

/-- A climb across no level stays at its node, and fails unless every root was used. -/
theorem climbFinalized_zero (pending : List Root) (size : Nat) (root : Root) (level : Nat) :
    climbFinalized pending size root level 0
      = if pending.isEmpty then .ok root else .error (.extraFinalized pending.length) := by
  simp only [climbFinalized, finalizedSiblings]
  split <;> rfl

/--
A climb across one more level hashes its node with the sibling of that level, then climbs on.
-/
theorem climbFinalized_succ (pending : List Root) (size : Nat) (root : Root)
    (level levels : Nat) :
    climbFinalized pending size root level (levels + 1)
      = if size.testBit level then
          match pending with
          | [] => .error (.missingFinalized level)
          | last :: earlier => climbFinalized earlier size (hashPair last root) (level + 1) levels
        else climbFinalized pending size (hashPair root (zeroNode level)) (level + 1) levels := by
  have parent : (⟨level, size >>> level⟩ : Cryptography.Merkle.Position).parent
      = ⟨level + 1, size >>> (level + 1)⟩ := by
    simp [Cryptography.Merkle.Position.parent, Nat.shiftRight_succ]
  have side : (⟨level, size >>> level⟩ : Cryptography.Merkle.Position).isLeft
      = !size.testBit level := by
    simp only [Cryptography.Merkle.Position.isLeft, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    cases Nat.mod_two_eq_zero_or_one (size / 2 ^ level) <;> simp [*]
  simp only [climbFinalized, finalizedSiblings]
  split
  · cases pending with
    | nil => rfl
    | cons last earlier =>
      simp [Cryptography.Merkle.climb, Cryptography.Merkle.ordered, *]
      rfl
  · simp [Cryptography.Merkle.climb, Cryptography.Merkle.ordered, *]
    rfl

/-- The climb reads only the bits of the count at the levels it crosses. -/
theorem climbFinalized_congr {size other : Nat} (pending : List Root) (root : Root)
    (level levels : Nat)
    (same : ∀ i, level ≤ i → i < level + levels → size.testBit i = other.testBit i) :
    climbFinalized pending size root level levels
      = climbFinalized pending other root level levels := by
  induction levels generalizing pending root level with
  | zero => simp only [climbFinalized_zero]
  | succ levels ih =>
    have next : ∀ i, level + 1 ≤ i → i < level + 1 + levels →
        size.testBit i = other.testBit i := fun i low high => same i (by omega) (by omega)
    simp only [climbFinalized_succ, same level (Nat.le_refl _) (by omega)]
    split
    · split <;> simp [ih _ _ _ next]
    · exact ih _ _ _ next

/-- A climb that succeeds splits its roots between its lower levels and its upper levels. -/
theorem exists_of_climbFinalized_add {pending : List Root} {size : Nat} {root result : Root}
    {level levels more : Nat}
    (climbed : climbFinalized pending size root level (levels + more) = .ok result) :
    ∃ lower upper middle, pending = lower ++ upper
      ∧ climbFinalized lower size root level levels = .ok middle
      ∧ climbFinalized upper size middle (level + levels) more = .ok result := by
  induction levels generalizing pending root level with
  | zero => exact ⟨[], pending, root, rfl, rfl, by simpa using climbed⟩
  | succ levels ih =>
    rw [show levels + 1 + more = levels + more + 1 by omega] at climbed
    rw [climbFinalized_succ] at climbed
    split at climbed
    · rename_i bit
      match pending, climbed with
      | last :: earlier, climbed =>
        obtain ⟨lower, upper, middle, split, low, high⟩ := ih climbed
        refine ⟨last :: lower, upper, middle, by simp [split], ?_, ?_⟩
        · simp [climbFinalized_succ, bit, low]
        · rwa [Nat.add_right_comm, Nat.add_assoc] at high
    · rename_i bit
      obtain ⟨lower, upper, middle, split, low, high⟩ := ih climbed
      refine ⟨lower, upper, middle, split, ?_, ?_⟩
      · simp [climbFinalized_succ, bit, low]
      · rwa [Nat.add_right_comm, Nat.add_assoc] at high

/-! ## The result computed from finalized roots -/

private theorem popcount_step (size n : Nat) :
    ((List.range (n + 1)).filter size.testBit).length
      = ((List.range n).filter size.testBit).length + (if size.testBit n then 1 else 0) := by
  have hsingle : (List.filter size.testBit [n]).length
      = if size.testBit n then 1 else 0 := by
    by_cases h : size.testBit n = true
    · rw [List.filter_cons_of_pos h]
      simp [h]
    · rw [List.filter_cons_of_neg h]
      simp [h]
  rw [List.range_succ, List.filter_append, List.length_append, hsingle]

private theorem popcount_mono {size a b : Nat} (h : a ≤ b) :
    ((List.range a).filter size.testBit).length
      ≤ ((List.range b).filter size.testBit).length := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha
      exact Nat.le_refl _
    · have hab : a ≤ b := by omega
      have hle := ih hab
      rw [popcount_step]
      split
      · omega
      · omega

private theorem popcount_lt_of_testBit {size level bound : Nat} (low : level < bound)
    (bit : size.testBit level = true) :
    ((List.range level).filter size.testBit).length <
      ((List.range bound).filter size.testBit).length := by
  have next := popcount_step size level
  simp only [bit, ↓reduceIte] at next
  have more := popcount_mono (size := size) (show level + 1 ≤ bound by omega)
  omega

private theorem climbFinalized_trichotomy (pending : List Root) (size : Nat) (root : Root)
    (level levels : Nat) :
    (∃ l, level ≤ l ∧ l < level + levels ∧ size.testBit l = true ∧
      ((List.range l).filter size.testBit).length
        - ((List.range level).filter size.testBit).length = pending.length ∧
      climbFinalized pending size root level levels = .error (.missingFinalized l))
    ∨ (∃ r, climbFinalized pending size root level levels = .ok r ∧
        pending.length = ((List.range (level + levels)).filter size.testBit).length
          - ((List.range level).filter size.testBit).length)
    ∨ (((List.range (level + levels)).filter size.testBit).length
          - ((List.range level).filter size.testBit).length < pending.length ∧
        climbFinalized pending size root level levels
          = .error (.extraFinalized (pending.length
            - (((List.range (level + levels)).filter size.testBit).length
              - ((List.range level).filter size.testBit).length)))) := by
  induction levels generalizing pending root level with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, Nat.sub_zero]
    cases pending with
    | nil =>
      refine Or.inr (Or.inl ⟨root, by simp [climbFinalized_zero], rfl⟩)
    | cons x xs =>
      refine Or.inr (Or.inr ⟨by simp, by simp [climbFinalized_zero]⟩)
  | succ levels ih =>
    have hnorm : level + (levels + 1) = level + 1 + levels := by omega
    rw [hnorm]
    have hstep : ((List.range (level + 1)).filter size.testBit).length
        = ((List.range level).filter size.testBit).length
          + (if size.testBit level then 1 else 0) := popcount_step size level
    rw [climbFinalized_succ]
    by_cases hbit : size.testBit level = true
    · have hstep' : ((List.range (level + 1)).filter size.testBit).length
          = ((List.range level).filter size.testBit).length + 1 := by
        simp only [hstep, hbit, ↓reduceIte]
      simp only [hbit, ↓reduceIte]
      cases pending with
      | nil =>
        refine Or.inl ⟨level, Nat.le_refl _, by omega, hbit, ?_, rfl⟩
        simp
      | cons last earlier =>
        have hlen : (last :: earlier).length = earlier.length + 1 := rfl
        obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ | ⟨r, hr1, hr2⟩ | ⟨hlt, hextra⟩ :=
          ih earlier (hashPair last root) (level + 1)
        · have hmono : ((List.range (level + 1)).filter size.testBit).length
              ≤ ((List.range l).filter size.testBit).length :=
            popcount_mono (by omega)
          refine Or.inl ⟨l, by omega, by omega, hl3, by omega, hl5⟩
        · have hmono : ((List.range (level + 1)).filter size.testBit).length
              ≤ ((List.range (level + 1 + levels)).filter size.testBit).length :=
            popcount_mono (by omega)
          refine Or.inr (Or.inl ⟨r, hr1, by omega⟩)
        · have hmono : ((List.range (level + 1)).filter size.testBit).length
              ≤ ((List.range (level + 1 + levels)).filter size.testBit).length :=
            popcount_mono (by omega)
          have hpay : (last :: earlier).length
              - (((List.range (level + 1 + levels)).filter size.testBit).length
                - ((List.range level).filter size.testBit).length)
              = earlier.length
              - (((List.range (level + 1 + levels)).filter size.testBit).length
                - ((List.range (level + 1)).filter size.testBit).length) := by
            simp only [List.length_cons]
            omega
          refine Or.inr (Or.inr ⟨by omega, by rwa [hpay]⟩)
    · have hbitf : size.testBit level = false := by
        cases hb : size.testBit level with
        | true => exact (hbit hb).elim
        | false => rfl
      have hstep' : ((List.range (level + 1)).filter size.testBit).length
          = ((List.range level).filter size.testBit).length := by
        simp only [hstep, hbitf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      simp only [hbitf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨l, hl1, hl2, hl3, hl4, hl5⟩ | ⟨r, hr1, hr2⟩ | ⟨hlt, hextra⟩ :=
        ih pending (hashPair root (zeroNode level)) (level + 1)
      · have hmono : ((List.range (level + 1)).filter size.testBit).length
            ≤ ((List.range l).filter size.testBit).length :=
          popcount_mono (by omega)
        refine Or.inl ⟨l, by omega, by omega, hl3, by omega, hl5⟩
      · have hmono : ((List.range (level + 1)).filter size.testBit).length
            ≤ ((List.range (level + 1 + levels)).filter size.testBit).length :=
          popcount_mono (by omega)
        refine Or.inr (Or.inl ⟨r, hr1, by omega⟩)
      · have hmono : ((List.range (level + 1)).filter size.testBit).length
            ≤ ((List.range (level + 1 + levels)).filter size.testBit).length :=
          popcount_mono (by omega)
        have hpay : pending.length
            - (((List.range (level + 1 + levels)).filter size.testBit).length
              - ((List.range level).filter size.testBit).length)
            = pending.length
            - (((List.range (level + 1 + levels)).filter size.testBit).length
              - ((List.range (level + 1)).filter size.testBit).length) := by
          omega
        refine Or.inr (Or.inr ⟨by omega, by rwa [hpay]⟩)

private theorem calculateRootOf_of_lt_capacity (finalized : List Root) {count : Nat}
    (fits : count < 2 ^ 32) :
    calculateRootOf finalized count =
      (climbFinalized finalized.reverse count (zeroNode 0) 0 32).bind
        (fun root => mixInCount root count) := by
  have depth : DEPOSIT_CONTRACT_TREE_DEPTH.toNat = 32 := rfl
  have below := Nat.not_le.mpr fits
  simp only [calculateRootOf, bind, Except.bind, depth, below, ↓reduceIte]

private theorem calculateRootOf_trichotomy (finalized : List Root) {count : Nat}
    (fits : count < 2 ^ 32) :
    (∃ level, level < 32 ∧ count.testBit level = true ∧
      ((List.range level).filter count.testBit).length = finalized.length ∧
      calculateRootOf finalized count = .error (.missingFinalized level))
    ∨ (∃ root, finalized.length = ((List.range 32).filter count.testBit).length ∧
        calculateRootOf finalized count = .ok root)
    ∨ (((List.range 32).filter count.testBit).length < finalized.length ∧
        calculateRootOf finalized count = .error (.extraFinalized
          (finalized.length - ((List.range 32).filter count.testBit).length))) := by
  have outcome := climbFinalized_trichotomy finalized.reverse count (zeroNode 0) 0 32
  simp only [Nat.zero_add, List.range_zero, List.filter_nil, List.length_nil, Nat.sub_zero,
    List.length_reverse] at outcome
  rw [calculateRootOf_of_lt_capacity finalized fits]
  obtain ⟨level, _, low, bit, used, failed⟩ | ⟨root, climbed, length⟩ | ⟨extra, failed⟩ := outcome
  · exact Or.inl ⟨level, low, bit, used, by simp only [failed, Except.bind]⟩
  · obtain ⟨mixed, mixedOk, _⟩ := mixInCount_eq_ok root (by omega : count < 2 ^ 256)
    exact Or.inr (Or.inl ⟨mixed, length, by simpa only [climbed, Except.bind] using mixedOk⟩)
  · exact Or.inr (Or.inr ⟨extra, by simp only [failed, Except.bind]⟩)

/-- The capacity error occurs exactly at counts of at least `2^32`. -/
theorem calculateRootOf_countBeyondCapacity_iff (finalized : List Root) (count : Nat) :
    calculateRootOf finalized count = .error (.countBeyondCapacity count) ↔ 2 ^ 32 ≤ count := by
  have depth : DEPOSIT_CONTRACT_TREE_DEPTH.toNat = 32 := rfl
  by_cases full : 2 ^ 32 ≤ count
  · simp only [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      depth, full, ↓reduceIte]
  · have fits := Nat.lt_of_not_ge full
    obtain ⟨_, _, _, _, failed⟩ | ⟨_, _, ok⟩ | ⟨_, failed⟩ :=
      calculateRootOf_trichotomy finalized fits
    · simp [failed, full]
    · simp [ok, full]
    · simp [failed, full]

/-- Below capacity, one finalized root per set bit gives a deposit root. -/
theorem exists_calculateRootOf_ok_iff (finalized : List Root) {count : Nat}
    (fits : count < 2 ^ 32) :
    (∃ root, calculateRootOf finalized count = .ok root) ↔
      finalized.length = ((List.range 32).filter count.testBit).length := by
  obtain ⟨level, low, bit, used, failed⟩ | ⟨root, length, ok⟩ | ⟨extra, failed⟩ :=
    calculateRootOf_trichotomy finalized fits
  · have next := popcount_step count level
    simp only [bit, ↓reduceIte] at next
    have more := popcount_mono (size := count) (show level + 1 ≤ 32 by omega)
    constructor
    · rintro ⟨root, ok⟩
      rw [failed] at ok
      cases ok
    · omega
  · exact ⟨fun _ => length, fun _ => ⟨root, ok⟩⟩
  · constructor
    · rintro ⟨root, ok⟩
      rw [failed] at ok
      cases ok
    · omega

/-- Below capacity, extra roots give an error with the number left over. -/
theorem calculateRootOf_extraFinalized_iff (finalized : List Root) {count extra : Nat}
    (fits : count < 2 ^ 32) :
    calculateRootOf finalized count = .error (.extraFinalized extra) ↔
      ((List.range 32).filter count.testBit).length < finalized.length ∧
      extra = finalized.length - ((List.range 32).filter count.testBit).length := by
  obtain ⟨level, low, bit, used, failed⟩ | ⟨_, length, ok⟩ | ⟨more, failed⟩ :=
    calculateRootOf_trichotomy finalized fits
  · have next := popcount_step count level
    simp only [bit, ↓reduceIte] at next
    have bound := popcount_mono (size := count) (show level + 1 ≤ 32 by omega)
    constructor
    · intro error
      rw [failed] at error
      cases error
    · omega
  · simp [ok, length]
  · simp [failed, more, eq_comm]

/-- Below capacity, too few roots give an error at the first set bit with no root left. -/
theorem exists_calculateRootOf_missingFinalized_iff (finalized : List Root) {count : Nat}
    (fits : count < 2 ^ 32) :
    (∃ level, level < 32 ∧ count.testBit level = true ∧
      ((List.range level).filter count.testBit).length = finalized.length ∧
      calculateRootOf finalized count = .error (.missingFinalized level)) ↔
      finalized.length < ((List.range 32).filter count.testBit).length := by
  constructor
  · rintro ⟨level, low, bit, used, _⟩
    have fewer := popcount_lt_of_testBit low bit
    omega
  · intro short
    obtain missing | ⟨_, length, _⟩ | ⟨extra, _⟩ := calculateRootOf_trichotomy finalized fits
    · exact missing
    · omega
    · omega

end DepositTreeSnapshot

namespace DepositMerkleTree

open DepositTreeSnapshot

/--
A subtree rebuilt from finalized roots and a count below its capacity has the root of the climb.

It also gives back those roots and that count.
-/
private theorem fromSnapshotParts_spec {roots : List Root} {count height : Nat}
    {tree : DepositMerkleTree} {result : Root} (below : count < 2 ^ height)
    (climbed : climbFinalized roots.reverse count (zeroNode 0) 0 height = .ok result)
    (parts : fromSnapshotParts roots count height = some tree) :
    tree.root = result ∧ tree.getFinalized = (roots, count) := by
  induction height generalizing roots count tree result with
  | zero =>
    obtain rfl : count = 0 := by simpa using below
    cases roots with
    | nil =>
      simp only [fromSnapshotParts, Option.some.injEq] at parts
      subst parts
      simp only [List.reverse_nil, climbFinalized_zero, List.isEmpty_nil, ite_true,
        Except.ok.injEq] at climbed
      rw [← climbed]
      exact ⟨rfl, rfl⟩
    | cons first rest => simp [climbFinalized_zero] at climbed
  | succ height ih =>
    obtain ⟨lower, upper, middle, split, low, high⟩ :=
      exists_of_climbFinalized_add (more := 1) climbed
    rw [Nat.zero_add] at high
    -- A count with no bit below the height rebuilds the empty subtree.
    have empty : ∀ {count : Nat} (rest : List Root), count < 2 ^ height →
        count % 2 ^ height = 0 → fromSnapshotParts rest count height = some (.zero height) := by
      intro count rest fits zero
      rw [Nat.mod_eq_of_lt fits] at zero
      subst zero
      cases rest <;> rw [fromSnapshotParts.eq_def] <;> simp
    by_cases bit : count.testBit height
    · match upper, high with
      | [last], high =>
        simp only [climbFinalized_succ, climbFinalized_zero, bit, List.isEmpty_nil, ite_true,
          Except.ok.injEq] at high
        subst high
        obtain rfl : roots = last :: lower.reverse := by
          simpa using congrArg List.reverse split
        have atLeast := Nat.ge_two_pow_of_testBit bit
        have rem : count % 2 ^ height = count - 2 ^ height := by
          rw [Nat.mod_eq_sub_mod atLeast, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at below; omega)]
        have low' : climbFinalized lower.reverse.reverse (count % 2 ^ height) (zeroNode 0) 0 height
            = .ok middle := by
          rw [List.reverse_reverse, climbFinalized_congr]
          · exact low
          · intro i _ high
            simp [Nat.testBit_mod_two_pow, show i < height by omega]
        have notAll : count ≠ 2 ^ (height + 1) := Nat.ne_of_lt below
        have notPast : ¬2 ^ (height + 1) < count := Nat.not_lt_of_lt below
        have notZero : count ≠ 0 := by have := Nat.two_pow_pos height; omega
        simp only [fromSnapshotParts, notZero, notAll, notPast, ite_false] at parts
        by_cases exact : count = 2 ^ height
        · subst exact
          have whole : fromSnapshotParts (last :: lower.reverse) (2 ^ height) height
              = some (.finalized (2 ^ height) last) := by
            rw [fromSnapshotParts.eq_def]
            simp
          simp only [Nat.le_refl, ite_true, whole, Option.map_eq_map, Option.map_some,
            Option.some.injEq] at parts
          subst parts
          obtain ⟨rootEq, finalized⟩ := ih (Nat.mod_lt _ (Nat.two_pow_pos height)) low'
            (empty _ (Nat.mod_lt _ (Nat.two_pow_pos height)) (Nat.mod_mod _ _ ▸ by simp))
          -- The empty right half leaves no root after the first.
          simp only [getFinalized, Prod.mk.injEq] at finalized
          simp [root, ← rootEq, getFinalized, ← finalized.1]
        · simp only [show ¬count ≤ 2 ^ height by omega, ite_false, Option.map_eq_map,
            Option.map_eq_some_iff] at parts
          obtain ⟨right, rebuilt, rfl⟩ := parts
          rw [rem] at low'
          obtain ⟨rootEq, finalized⟩ := ih (by omega) low' rebuilt
          simp [root, rootEq, getFinalized, finalized]
          omega
      | [], high => simp [climbFinalized_succ, bit] at high
      | _ :: _ :: _, high => simp [climbFinalized_succ, climbFinalized_zero, bit] at high
    · have half : count < 2 ^ height := Nat.lt_of_not_le fun over =>
        bit (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt over below)
      cases upper with
      | cons _ _ => simp [climbFinalized_succ, climbFinalized_zero, bit] at high
      | nil =>
      simp only [climbFinalized_succ, climbFinalized_zero, bit, Bool.false_eq_true,
        List.isEmpty_nil, ite_true, ite_false, Except.ok.injEq] at high
      subst high
      rw [List.append_nil] at split
      rw [← split] at low
      have notAll : count ≠ 2 ^ (height + 1) := Nat.ne_of_lt below
      have notPast : ¬2 ^ (height + 1) < count := Nat.not_lt_of_lt below
      cases roots with
      | nil =>
        simp only [fromSnapshotParts, Option.some.injEq] at parts
        subst parts
        obtain ⟨rootEq, finalized⟩ := ih half low (by rw [fromSnapshotParts.eq_def])
        -- No root left means a count with no bit set.
        simp only [getFinalized, Prod.mk.injEq] at finalized
        simp [root, zeroNode_succ, ← rootEq, getFinalized, ← finalized.2]
      | cons first rest =>
        by_cases zero : count = 0
        · simp only [fromSnapshotParts, zero, ite_true, Option.some.injEq] at parts
          subst parts
          subst zero
          -- With a count of zero, a leftover root fails the climb.
          have finalized := (ih half low (empty _ half (by simp))).2
          simp [getFinalized] at finalized
        · simp only [fromSnapshotParts, zero, notAll, notPast, Nat.le_of_lt half, ite_true,
            ite_false, Option.map_eq_map, Option.map_eq_some_iff] at parts
          obtain ⟨left, rebuilt, rfl⟩ := parts
          obtain ⟨rootEq, finalized⟩ := ih half low rebuilt
          simp [root, rootEq, getFinalized, finalized]

/--
A subtree rebuilt from finalized roots and a count below its capacity has the root of the climb.
-/
theorem root_fromSnapshotParts {roots : List Root} {count height : Nat}
    {tree : DepositMerkleTree} {result : Root} (below : count < 2 ^ height)
    (climbed : climbFinalized roots.reverse count (zeroNode 0) 0 height = .ok result)
    (parts : fromSnapshotParts roots count height = some tree) :
    tree.root = result :=
  (fromSnapshotParts_spec below climbed parts).1

/-- A subtree rebuilt from finalized roots and a count below its capacity gives them back.

The roots are one per bit set in the count, which the climb from them checks. -/
theorem getFinalized_fromSnapshotParts {roots : List Root} {count height : Nat}
    {tree : DepositMerkleTree} {result : Root} (below : count < 2 ^ height)
    (climbed : climbFinalized roots.reverse count (zeroNode 0) 0 height = .ok result)
    (parts : fromSnapshotParts roots count height = some tree) :
    tree.getFinalized = (roots, count) :=
  (fromSnapshotParts_spec below climbed parts).2

/--
A walk down to a leaf gives a branch that climbs back to the root of the subtree.

The rest of a longer branch then climbs on from that root.
-/
private theorem climbBranch_generateProof {index : Nat} :
    ∀ {height : Nat} {tree : DepositMerkleTree} {reached : Root} {branch : Vector Root height},
      tree.generateProof index height = some (reached, branch) → ∀ rest : List Bytes,
        climbBranch index 0 ⟨reached.toArray⟩
            (branch.toList.map (fun node => ⟨node.toArray⟩) ++ rest)
          = climbBranch index height ⟨tree.root.toArray⟩ rest
  | 0, tree, reached, branch, walked, rest => by
    simp only [generateProof, Option.some.injEq, Prod.mk.injEq] at walked
    obtain ⟨rfl, rfl⟩ := walked
    simp
  | height + 1, .node left right, reached, branch, walked, rest => by
    simp only [generateProof] at walked
    generalize picked : (if index.testBit height then (right, left) else (left, right)) = pair
      at walked
    obtain ⟨below, sibling⟩ := pair
    cases walkedBelow : below.generateProof index height with
    | none => simp [walkedBelow] at walked
    | some found =>
      obtain ⟨found, belowBranch⟩ := found
      simp only [walkedBelow] at walked
      obtain ⟨rfl, rfl⟩ := walked
      simp only [Vector.toList_push, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      rw [climbBranch_generateProof walkedBelow, climbBranch_cons]
      cases bit : index.testBit height <;> simp only [bit] at picked <;> cases picked <;>
        simp [gindexBit, bit, root]
  | _ + 1, .zero _, _, _, walked, _ | _ + 1, .leaf _, _, _, walked, _
  | _ + 1, .finalized .., _, _, walked, _ => by simp [generateProof] at walked

/--
A walk down to a leaf finds the leaf that the subtree holds at the index modulo `2^height`.

The walk reads only the bits of the index below the height.
-/
theorem Holds.getElem?_generateProof {height : Nat} {tree : DepositMerkleTree}
    {leaves : List Root} (holds : Holds height tree leaves) {index : Nat} {leaf : Root}
    {branch : Vector Root height} (walked : tree.generateProof index height = some (leaf, branch))
    (inside : index % 2 ^ height < leaves.length) :
    leaves[index % 2 ^ height]? = some leaf := by
  induction holds generalizing index leaf with
  | zero => simp at inside
  | leaf hash =>
    simp only [generateProof, Option.some.injEq, Prod.mk.injEq] at walked
    simp [← walked.1, root]
    rw [Nat.mod_one]
    rfl
  | @finalized h leaves full =>
    cases h with
    | zero =>
      have one : leaves.length = 1 := by simpa using full
      match leaves, one with
      | [hash], _ =>
        simp only [generateProof, Option.some.injEq, Prod.mk.injEq] at walked
        have := walked.1
        simp [create, root] at this
        simp [← this]
        rw [Nat.mod_one]
        rfl
    | succ h => simp [generateProof] at walked
  | @node h left right leftLeaves rightLeaves hl hr packed ihl ihr =>
    have split : index % 2 ^ (h + 1) = index % 2 ^ h + 2 ^ h * (index / 2 ^ h % 2) := by
      simpa using Nat.mod_pow_succ (x := index) (b := 2) (k := h)
    have bit : index.testBit h = decide (index / 2 ^ h % 2 = 1) := by
      simp [Nat.testBit_eq_decide_div_mod_eq]
    have lt := Nat.mod_lt index (Nat.two_pow_pos h)
    have lenl := hl.length_le
    have lenr := hr.length_le
    simp only [List.length_append] at inside
    cases hb : index.testBit h
    · simp only [generateProof, hb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at walked
      obtain ⟨_, _, w, rfl, -⟩ := walked
      have zero : index / 2 ^ h % 2 = 0 := by
        rw [hb] at bit; simpa using bit
      rw [split, zero, Nat.mul_zero, Nat.add_zero] at inside ⊢
      have : index % 2 ^ h < leftLeaves.length := by
        rcases packed with rfl | full
        · simp at inside; omega
        · omega
      rw [List.getElem?_append_left this]
      exact ihl w this
    · simp only [generateProof, hb, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at walked
      obtain ⟨_, _, w, rfl, -⟩ := walked
      have one : index / 2 ^ h % 2 = 1 := by
        rw [hb] at bit; simpa using bit
      rw [split, one, Nat.mul_one] at inside ⊢
      have full : leftLeaves.length = 2 ^ h := by
        rcases packed with rfl | full
        · simp at inside; omega
        · exact full
      rw [Nat.add_comm, List.getElem?_append_right (by omega)]
      have e : 2 ^ h + index % 2 ^ h - leftLeaves.length = index % 2 ^ h := by omega
      rw [e]
      exact ihr w (by omega)

/-- Flipping the low bit of a number gives its neighbour in the pair that shares its parent. -/
private theorem xor_one_eq (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  -- The low bit flips and the higher bits stay.
  apply Nat.eq_of_testBit_eq
  intro i
  rcases i with _ | i
  · split <;> simp <;> omega
  · rw [Nat.testBit_xor]
    split
    · rw [show (x + 1).testBit (i + 1) = (x / 2).testBit i by
        rw [Nat.testBit_succ]; congr 1; omega]
      simp [Nat.testBit_succ]
    · rw [show (x - 1).testBit (i + 1) = (x / 2).testBit i by
        rw [Nat.testBit_succ]; congr 1; omega]
      simp [Nat.testBit_succ]

/-- Flipping the low bit of a number commutes with adding an even number. -/
private theorem xor_one_add_two_mul (x c : Nat) : (x + 2 * c) ^^^ 1 = (x ^^^ 1) + 2 * c := by
  -- An even shift keeps the parity.
  rw [xor_one_eq, xor_one_eq]
  split <;> split <;> omega

/-- Two leaf supplies that agree on the block under a node give the same node. -/
private theorem node_hashPair_congr (k q : Nat) {f g : Nat → Root}
    (agree : ∀ t, t < 2 ^ k → f (q * 2 ^ k + t) = g (q * 2 ^ k + t)) :
    (Cryptography.Merkle.node (m := Id) (fun _ => hashPair) f ⟨k, q⟩).run
      = (Cryptography.Merkle.node (m := Id) (fun _ => hashPair) g ⟨k, q⟩).run := by
  rw [Cryptography.Merkle.node_const_shift hashPair k f q,
    Cryptography.Merkle.node_const_shift hashPair k g q]
  exact subtreeRoot_congr hashPair k agree

/--
A node past the first `2^h` leaves is a node of the tree over the leaves shifted by that width.
-/
private theorem node_hashPair_shift {k h : Nat} (le : k ≤ h) (q : Nat) (f : Nat → Root) :
    (Cryptography.Merkle.node (m := Id) (fun _ => hashPair) f ⟨k, q + 2 ^ (h - k)⟩).run
      = (Cryptography.Merkle.node (m := Id) (fun _ => hashPair) (fun u => f (2 ^ h + u))
          ⟨k, q⟩).run := by
  rw [Cryptography.Merkle.node_const_shift hashPair k f (q + 2 ^ (h - k)),
    Cryptography.Merkle.node_const_shift hashPair k (fun u => f (2 ^ h + u)) q]
  have start : (q + 2 ^ (h - k)) * 2 ^ k = 2 ^ h + q * 2 ^ k := by
    rw [Nat.add_mul, ← Nat.pow_add, Nat.sub_add_cancel le, Nat.add_comm]
  simp only [start, Nat.add_assoc]

/-- Padding the leaves of a left half and a right half reads the left half below the split. -/
private theorem padded_append_left {left right : List Root} {h : Nat}
    (packed : right = [] ∨ left.length = 2 ^ h) {i : Nat} (inside : i < 2 ^ h) :
    padded (Vector.replicate 32 0) (left ++ right).toArray i
      = padded (Vector.replicate 32 0) left.toArray i := by
  simp only [padded, List.getElem?_toArray]
  by_cases short : i < left.length
  · rw [List.getElem?_append_left short]
  · -- Past the left half, the right half is empty.
    have : right = [] := by
      rcases packed with rfl | full
      · rfl
      · omega
    subst this
    simp

/-- Padding the leaves of a left half and a right half reads the right half from the split. -/
private theorem padded_append_right {left right : List Root} {h : Nat}
    (fits : left.length ≤ 2 ^ h) (packed : right = [] ∨ left.length = 2 ^ h) (u : Nat) :
    padded (Vector.replicate 32 0) (left ++ right).toArray (2 ^ h + u)
      = padded (Vector.replicate 32 0) right.toArray u := by
  simp only [padded, List.getElem?_toArray]
  rcases packed with rfl | full
  · rw [List.append_nil, List.getElem?_eq_none (by omega)]
    simp
  · rw [List.getElem?_append_right (by omega)]
    congr 3
    omega

/-- The block under the sibling of a node below the height lies below the height. -/
private theorem sibling_block_lt {k h m : Nat} (le : k < h) (inside : m < 2 ^ h) {t : Nat}
    (bound : t < 2 ^ k) : ((m / 2 ^ k) ^^^ 1) * 2 ^ k + t < 2 ^ h := by
  -- The level has an even number of nodes, so flipping a low bit stays inside it.
  have pos : 2 ^ (h - k) = 2 * 2 ^ (h - k - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have split : 2 ^ h = 2 ^ (h - k) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have div : m / 2 ^ k < 2 ^ (h - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← split]
    exact inside
  have flip : (m / 2 ^ k) ^^^ 1 < 2 ^ (h - k) :=
    Nat.xor_lt_two_pow div (by have := Nat.two_pow_pos (h - k - 1); omega)
  have : (((m / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ 2 ^ (h - k) * 2 ^ k :=
    Nat.mul_le_mul_right _ flip
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/--
A walk down to a leaf lists the siblings of the leaf, from the leaf up, in the tree of the leaves.
-/
private theorem toList_generateProof {height : Nat} {tree : DepositMerkleTree}
    {leaves : List Root} (holds : Holds height tree leaves) {index : Nat} {leaf : Root}
    {branch : Vector Root height} (walked : tree.generateProof index height = some (leaf, branch)) :
    branch.toList = List.ofFn fun k : Fin height =>
      (Cryptography.Merkle.node (m := Id) (fun _ => hashPair)
        (padded (Vector.replicate 32 0) leaves.toArray)
        ⟨k, ((index % 2 ^ height) / 2 ^ k.val) ^^^ 1⟩).run := by
  induction holds generalizing index leaf with
  | zero h =>
    cases h with
    | zero => simp
    | succ h => simp [generateProof] at walked
  | leaf hash => simp
  | @finalized h leaves full =>
    cases h with
    | zero => simp
    | succ h => simp [generateProof] at walked
  | @node h left right leftLeaves rightLeaves hl hr packed ihl ihr =>
    have fitsl := hl.length_le
    have fitsr := hr.length_le
    have split : index % 2 ^ (h + 1) = index % 2 ^ h + 2 ^ h * (index / 2 ^ h % 2) := by
      simpa using Nat.mod_pow_succ (x := index) (b := 2) (k := h)
    have top : index % 2 ^ (h + 1) / 2 ^ h = index / 2 ^ h % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
    have bit : index.testBit h = decide (index / 2 ^ h % 2 = 1) := by
      simp [Nat.testBit_eq_decide_div_mod_eq]
    have lt := Nat.mod_lt index (Nat.two_pow_pos h)
    -- Split off the top sibling, which the walk pushes last.
    rw [List.ofFn_succ_last]
    cases hb : index.testBit h
    · simp only [generateProof, hb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at walked
      obtain ⟨_, bb, w, rfl, rfl⟩ := walked
      have zero : index / 2 ^ h % 2 = 0 := by
        rw [hb] at bit; simpa using bit
      rw [Vector.toList_push, ihl w]
      refine (congrArg (· ++ _) ?_).trans (congrArg (_ ++ [·]) ?_)
      · -- Below the height the walk reads the left half.
        congr 1
        funext k
        simp only [Fin.val_castSucc, split, zero, Nat.mul_zero, Nat.add_zero]
        apply node_hashPair_congr
        intro t bound
        symm
        exact padded_append_left packed (sibling_block_lt k.isLt lt bound)
      · -- The last sibling is the root of the right half.
        simp only [Fin.val_last, top, zero, Nat.zero_xor]
        rw [Holds.root_eq_subtreeRoot hr]
        have := node_hashPair_shift (k := h) (h := h) (Nat.le_refl h) 0
          (padded (Vector.replicate 32 0) (leftLeaves ++ rightLeaves).toArray)
        rw [Nat.sub_self, Nat.pow_zero, Nat.zero_add] at this
        rw [this]
        exact (subtreeRoot_congr hashPair h fun u _ => padded_append_right fitsl packed u).symm
    · simp only [generateProof, hb, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at walked
      obtain ⟨_, bb, w, rfl, rfl⟩ := walked
      have one : index / 2 ^ h % 2 = 1 := by
        rw [hb] at bit; simpa using bit
      rw [Vector.toList_push, ihr w]
      refine (congrArg (· ++ _) ?_).trans (congrArg (_ ++ [·]) ?_)
      · -- Below the height the walk reads the right half, shifted.
        congr 1
        funext k
        rw [split, one, Nat.mul_one]
        simp only [Fin.val_castSucc]
        have le : k.val < h := k.isLt
        have div : (index % 2 ^ h + 2 ^ h) / 2 ^ k.val
            = index % 2 ^ h / 2 ^ k.val + 2 ^ (h - k.val) := by
          rw [show 2 ^ h = 2 ^ (h - k.val) * 2 ^ k.val by
            rw [← Nat.pow_add]; congr 1; omega]
          exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)
        have pos : 2 ^ (h - k.val) = 2 * 2 ^ (h - k.val - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [div, pos, xor_one_add_two_mul, ← pos]
        rw [node_hashPair_shift (Nat.le_of_lt le)]
        apply node_hashPair_congr
        intro t bound
        exact (padded_append_right fitsl packed _).symm
      · -- The last sibling is the root of the left half.
        simp only [Fin.val_last, top, one, Nat.xor_self]
        rw [Holds.root_eq_subtreeRoot hl]
        exact (subtreeRoot_congr hashPair h fun u inside => padded_append_left packed inside).symm

/-- A walk down to a leaf gives the generic Merkle path of that leaf among the held leaves. -/
theorem Holds.generateProof_eq_path {height : Nat} {tree : DepositMerkleTree}
    {leaves : List Root} (holds : Holds height tree leaves) {index : Nat} {leaf : Root}
    {branch : Vector Root height} (walked : tree.generateProof index height = some (leaf, branch))
    (below : index < 2 ^ height) :
    branch = (Cryptography.Merkle.path (m := Id) (fun _ => hashPair)
      (padded (Vector.replicate 32 0) leaves.toArray) height index).run := by
  apply Vector.toList_inj.mp
  rw [toList_generateProof holds walked, Nat.mod_eq_of_lt below, Cryptography.Merkle.path,
    ← Cryptography.Merkle.ofFn_take_siblings (fun _ => hashPair)
      (padded (Vector.replicate 32 0) leaves.toArray) ⟨0, index⟩ height height (Nat.le_refl height),
    List.take_of_length_le (by simp)]
  simp [Cryptography.Merkle.Position.ancestor, Cryptography.Merkle.Position.sibling]

end DepositMerkleTree

namespace DepositTree

open DepositMerkleTree

/-- A tree has the deposit root of the leaves it holds, with their count mixed in. -/
theorem getRoot_eq {tree : DepositTree} {held : List Root}
    (holds : Holds DEPOSIT_CONTRACT_TREE_DEPTH.toNat tree.tree held)
    (counted : tree.mixInLength = held.length) :
    tree.getRoot = mixInCount (create held DEPOSIT_CONTRACT_TREE_DEPTH.toNat).root held.length := by
  rw [getRoot, holds.root_eq, counted]

/--
Pushing deposits into a tree gives the deposit root of all its leaves.

It refuses them when they are more than the deposit contract accepts.

Its error then holds that limit, `2^32 - 1`.
-/
theorem map_getRoot_pushLeaves {tree : DepositTree} {held : List Root}
    (holds : Holds DEPOSIT_CONTRACT_TREE_DEPTH.toNat tree.tree held)
    (counted : tree.mixInLength = held.length)
    (room : held.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1) (leaves : List Root) :
    (tree.pushLeaves leaves).map getRoot
      = if (held ++ leaves).length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 then
          .ok (mixInCount (create (held ++ leaves) DEPOSIT_CONTRACT_TREE_DEPTH.toNat).root
            (held ++ leaves).length)
        else .error (.treeFull (2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1)) := by
  induction leaves generalizing tree held with
  | nil =>
    simp only [List.append_nil, room, ite_true, ← getRoot_eq holds counted]
    rfl
  | cons leaf rest ih =>
    have := Nat.two_pow_pos DEPOSIT_CONTRACT_TREE_DEPTH.toNat
    rw [pushLeaves, List.foldlM_cons]
    by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 ≤ tree.mixInLength
    · have over : ¬(held ++ leaf :: rest).length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 := by
        simp
        omega
      rw [ite_eq_right over]
      -- The tree holds no more than the cap, so a full tree holds exactly the cap.
      have atCap : tree.mixInLength = 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 := by omega
      simp [pushLeaf, atCap]
      rfl
    · obtain ⟨pushed, pushes, pushedHolds⟩ := holds.pushLeaf leaf (by omega)
      have step : tree.pushLeaf leaf
          = .ok { tree with tree := pushed, mixInLength := tree.mixInLength + 1 } := by
        simp [pushLeaf, full, pushes]
      rw [step]
      have := ih (tree := { tree with tree := pushed, mixInLength := tree.mixInLength + 1 })
        pushedHolds (by simp [counted]) (by simp; omega)
      simp only [pushLeaves, List.append_assoc, List.singleton_append] at this
      exact this

/--
Pushing up to `2^32 - 1` deposits into the empty tree succeeds.

The tree holds them all from the left, counts them, and has no finalized block.
-/
theorem pushLeaves_new (leaves : List Root)
    (bound : leaves.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1) :
    DepositTree.new.pushLeaves leaves
      = .ok ⟨create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat, leaves.length, none⟩ := by
  have := Nat.two_pow_pos DEPOSIT_CONTRACT_TREE_DEPTH.toNat
  suffices grows : ∀ held : List Root,
      (held ++ leaves).length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 →
      pushLeaves ⟨create held DEPOSIT_CONTRACT_TREE_DEPTH.toNat, held.length, none⟩ leaves
        = .ok ⟨create (held ++ leaves) DEPOSIT_CONTRACT_TREE_DEPTH.toNat,
          (held ++ leaves).length, none⟩ from
    grows [] bound
  clear bound
  induction leaves with
  | nil =>
    intro held _
    simp
    rfl
  | cons leaf rest ih =>
    intro held fits
    simp only [List.length_append, List.length_cons] at fits
    have room : ¬2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 ≤ held.length := by omega
    have step := pushLeaf_create leaf held DEPOSIT_CONTRACT_TREE_DEPTH.toNat (by omega)
    have next := ih (held ++ [leaf]) (by simp; omega)
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at next
    rw [pushLeaves, List.foldlM_cons]
    simp only [pushLeaf, room, step, ite_false]
    exact next.trans (by simp)

/-- Pushes into the empty tree that succeed build the full subtree of their leaves. -/
theorem new_pushLeaves_ok {leaves : List Root} {tree : DepositTree}
    (pushed : DepositTree.new.pushLeaves leaves = .ok tree) :
    leaves.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1
      ∧ tree = ⟨create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat, leaves.length, none⟩ := by
  by_cases bound : leaves.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1
  · rw [pushLeaves_new leaves bound] at pushed
    cases pushed
    exact ⟨bound, rfl⟩
  · have refused := map_getRoot_pushLeaves (tree := DepositTree.new) (held := [])
      (.zero _) rfl (Nat.zero_le _) leaves
    rw [pushed, List.nil_append, ite_eq_right bound] at refused
    cases refused

/-- Elements whose roots are some roots have those roots as their leaves. -/
theorem map_toArray_of_mapM_hashTreeRoot {α : Type} [SszType α] [LawfulSszType α]
    {items : List α} {roots : List Root}
    (rooted : items.mapM SszType.hashTreeRoot = .ok roots) :
    roots.map (fun root => ⟨root.toArray⟩) = items.map leafRoot := by
  induction items generalizing roots with
  | nil =>
    cases rooted
    rfl
  | cons item rest ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at rooted
    split at rooted
    · cases rooted
    rename_i root itemRooted
    split at rooted
    · cases rooted
    rename_i others restRooted
    cases rooted
    have same := (SszType.hashTreeRoot_ok_iff.mp itemRooted)
    rw [← LawfulSszType.root_eq] at same
    simp [ih restRooted, leafRoot, same]

/--
After pushing the roots of some deposit data, the deposit root is the SSZ root of their list.

The list has the limit of the deposit contract, as in the deposit root of the chain.
-/
theorem hashTreeRoot_eq_getRoot_pushLeaves (deposits : Array DepositData)
    (bound : deposits.size ≤ DEPOSIT_CONTRACT_LIMIT) (roots : List Root)
    (rooted : deposits.toList.mapM SszType.hashTreeRoot = .ok roots)
    {tree : DepositTree} (pushed : DepositTree.new.pushLeaves roots = .ok tree) :
    ∃ root, tree.getRoot = .ok root ∧
      SszType.hashTreeRoot (⟨deposits, bound⟩ : SszList DepositData DEPOSIT_CONTRACT_LIMIT)
        = .ok root := by
  obtain ⟨fits, rfl⟩ := new_pushLeaves_ok pushed
  have leaves := map_toArray_of_mapM_hashTreeRoot rooted
  have count : roots.length = deposits.size := by
    simpa using congrArg List.length leaves
  have width : roots.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat :=
    Nat.le_trans fits (Nat.sub_le _ _)
  -- At most `2^32` deposits, so the count has its length word.
  have below : roots.length < 2 ^ 256 :=
    Nat.lt_of_le_of_lt width (by decide)
  obtain ⟨mixed, made, bytes⟩ :=
    mixInCount_eq_ok (create roots DEPOSIT_CONTRACT_TREE_DEPTH.toNat).root below
  refine ⟨mixed, made, ?_⟩
  rw [SszType.hashTreeRoot_ok_iff]
  refine (hashTreeRoot_list_leafRoots (α := DepositData) rfl deposits bound).trans ?_
  rw [lengthWord_of_lt (count ▸ below)]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [bytes, toArray_root_create _ _ width, leaves, count,
    leafRoots_eq_map, DEPOSIT_CONTRACT_LIMIT, depthFor_pow]
  simp [← Array.toList_map]

/--
A finalization that succeeds counts at most the deposits of the tree, and at least those finalized.

The finalized roots and their count compute the root of the deposit data.

The tree keeps its count, prunes the finalized deposits and records the block.
-/
theorem finalize_ok {tree finalized : DepositTree} {eth1Data : Eth1Data} {height : UInt64}
    (done : tree.finalize eth1Data height = .ok finalized) :
    let count := eth1Data.depositCount.toNat
    let sparse :=
      if count = 0 then tree.tree else tree.tree.finalize count DEPOSIT_CONTRACT_TREE_DEPTH.toNat
    count ≤ tree.mixInLength ∧ tree.tree.getFinalized.2 ≤ count
      ∧ DepositTreeSnapshot.calculateRootOf sparse.getFinalized.1 sparse.getFinalized.2
        = .ok eth1Data.depositRoot
      ∧ finalized = { tree with
          tree := sparse
          finalizedExecutionBlock := some (eth1Data.blockHash, height) } := by
  simp only [DepositTree.finalize, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure] at done
  split at done
  · cases done
  split at done
  · cases done
  split at done
  · cases done
  rename_i rooted
  split at done
  · cases done
  rename_i same
  cases done
  refine ⟨by omega, by omega, ?_, rfl⟩
  rw [rooted]
  simpa using same

/-- Finalization keeps the deposit root. -/
theorem getRoot_finalize {tree finalized : DepositTree} {eth1Data : Eth1Data} {height : UInt64}
    (done : tree.finalize eth1Data height = .ok finalized) :
    finalized.getRoot = tree.getRoot := by
  obtain ⟨-, -, -, rfl⟩ := finalize_ok done
  simp only [getRoot]
  split <;> simp

/--
A snapshot rebuilds a tree that agrees with the finalized tree on every later root.

The finalized tree holds some deposits and is finalized once.

The rebuilt tree takes the deposits after the finalized ones, then any further deposits.

Both trees then have the same deposit root, or both refuse the further deposits.
-/
theorem getRoot_fromSnapshot (leaves more : List Root) {tree finalized : DepositTree}
    {snapshot : DepositTreeSnapshot} {eth1Data : Eth1Data} {height : UInt64}
    (pushed : DepositTree.new.pushLeaves leaves = .ok tree)
    (done : tree.finalize eth1Data height = .ok finalized)
    (taken : finalized.getSnapshot = .ok snapshot) :
    ((DepositTree.fromSnapshot snapshot).bind fun rebuilt =>
        rebuilt.pushLeaves (leaves.drop eth1Data.depositCount.toNat ++ more)).map getRoot
      = (finalized.pushLeaves more).map getRoot := by
  obtain ⟨fits, rfl⟩ := new_pushLeaves_ok pushed
  obtain ⟨within, -, computed, rfl⟩ := finalize_ok done
  have countFits : eth1Data.depositCount.toNat ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 :=
    Nat.le_trans within fits
  have leavesFit : leaves.length ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat :=
    Nat.le_trans fits (Nat.sub_le _ _)
  have key : ∀ sparse,
      sparse = (if eth1Data.depositCount.toNat = 0 then
          create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat
        else (create leaves DEPOSIT_CONTRACT_TREE_DEPTH.toNat).finalize eth1Data.depositCount.toNat
          DEPOSIT_CONTRACT_TREE_DEPTH.toNat) →
      Holds DEPOSIT_CONTRACT_TREE_DEPTH.toNat sparse leaves
        ∧ sparse.getFinalized.2 = eth1Data.depositCount.toNat
        ∧ ∃ rebuilt, fromSnapshotParts sparse.getFinalized.1 eth1Data.depositCount.toNat
            DEPOSIT_CONTRACT_TREE_DEPTH.toNat = some rebuilt
          ∧ Holds DEPOSIT_CONTRACT_TREE_DEPTH.toNat rebuilt
            (leaves.take eth1Data.depositCount.toNat) := by
    intro sparse defined
    by_cases none : eth1Data.depositCount.toNat = 0
    · rw [ite_eq_left none] at defined
      subst defined
      rw [none, getFinalized_create]
      exact ⟨holds_create _ _ leavesFit, rfl, _, rfl, .zero _⟩
    · rw [ite_eq_right none] at defined
      subst defined
      obtain ⟨holds, counted, -, rest⟩ :=
        finalize_create leaves _ _ leavesFit (Nat.pos_of_ne_zero none) within
      exact ⟨holds, counted, rest⟩
  generalize defined : (if eth1Data.depositCount.toNat = 0 then _ else _) = sparse at computed taken
  obtain ⟨sparseHolds, counted, rebuilt, parts, rebuiltHolds⟩ := key sparse defined.symm
  rw [map_getRoot_pushLeaves (held := leaves) sparseHolds rfl fits]
  simp only [getSnapshot] at taken
  rw [counted] at computed
  generalize sparse.getFinalized = split at counted computed parts taken
  obtain ⟨roots, count⟩ := split
  simp only at counted computed parts taken
  subst counted
  simp only [DepositTreeSnapshot.fromTreeParts, bind, Except.bind, computed, pure,
    Except.pure] at taken
  split at taken
  · cases taken
    have exact : eth1Data.depositCount.toNat.toUInt64.toNat = eth1Data.depositCount.toNat := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt eth1Data.depositCount.toNat_lt]
    have below : eth1Data.depositCount.toNat ≤ leaves.length := within
    have rebuiltCount :
        eth1Data.depositCount.toNat = (leaves.take eth1Data.depositCount.toNat).length := by
      rw [List.length_take]
      omega
    simp only [fromSnapshot, DepositTreeSnapshot.calculateRoot, exact, computed, parts, bind,
      Except.bind, pure, Except.pure, ne_eq, not_true_eq_false, ite_false]
    rw [map_getRoot_pushLeaves (held := leaves.take eth1Data.depositCount.toNat) rebuiltHolds
      rebuiltCount (rebuiltCount ▸ countFits), ← List.append_assoc, List.take_append_drop]
  · cases taken

/--
Up to `2^32 - 1` deposit data push, and the deposit root is then the SSZ root of their list.
-/
theorem hashTreeRoot_eq_getRoot_new (deposits : Array DepositData)
    (bound : deposits.size ≤ 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1) :
    ∃ roots tree, deposits.toList.mapM SszType.hashTreeRoot = .ok roots ∧
      DepositTree.new.pushLeaves roots = .ok tree ∧
      ∃ root, tree.getRoot = .ok root ∧
        SszType.hashTreeRoot
            (⟨deposits, Nat.le_trans bound (Nat.sub_le _ _)⟩ :
              SszList DepositData DEPOSIT_CONTRACT_LIMIT)
          = .ok root := by
  obtain ⟨roots, rooted⟩ := mapM_exists_ok fun item (_ : item ∈ deposits.toList) =>
    SszType.hashTreeRoot_total (SszType.AlwaysSized.sized item)
  have count : roots.length = deposits.size := by
    simpa using congrArg List.length (map_toArray_of_mapM_hashTreeRoot rooted)
  have pushed := pushLeaves_new roots (count ▸ bound)
  exact ⟨roots, _, rooted, pushed,
    hashTreeRoot_eq_getRoot_pushLeaves deposits _ roots rooted pushed⟩

/-- A tree rebuilt from a snapshot has the deposit root that the snapshot states. -/
theorem getRoot_fromSnapshot_eq {snapshot : DepositTreeSnapshot} {rebuilt : DepositTree}
    (built : DepositTree.fromSnapshot snapshot = .ok rebuilt) :
    rebuilt.getRoot = .ok snapshot.depositRoot := by
  simp only [fromSnapshot, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at built
  split at built
  · cases built
  rename_i computed calculated
  simp only [DepositTreeSnapshot.calculateRoot, DepositTreeSnapshot.calculateRootOf, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw] at calculated
  split at calculated
  · cases calculated
  rename_i fits
  split at calculated
  · cases calculated
  rename_i result climbed
  split at built
  · cases built
  rename_i same
  split at built
  · rename_i sparse parts
    cases built
    rw [getRoot, root_fromSnapshotParts (Nat.lt_of_not_le fits) climbed parts]
    exact calculated.trans (congrArg Except.ok (Decidable.of_not_not same).symm)
  · cases built

/-! ## The proof of a deposit -/

/--
A proof that the tree gives is at an index past its finalized deposits and below its count.

The count is below `2^32`, the number of leaves of the tree.

Its nodes are the siblings on the walk down to that index, from the leaf up, then the count word.
-/
theorem getProof_ok {tree : DepositTree} {index : Nat} {leaf : Root}
    {proof : Vector Root (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)}
    (proved : tree.getProof index = .ok (leaf, proof)) :
    tree.mixInLength < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat
      ∧ tree.tree.getFinalized.2 ≤ index ∧ index < tree.mixInLength
      ∧ ∃ branch word, tree.tree.generateProof index DEPOSIT_CONTRACT_TREE_DEPTH.toNat
          = some (leaf, branch) ∧ countWord tree.mixInLength = .ok word ∧
        proof = branch.push word := by
  simp only [getProof, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at proved
  split at proved
  · cases proved
  split at proved
  · cases proved
  split at proved
  · cases proved
  split at proved
  · cases proved
  rename_i word worded
  split at proved
  · rename_i found branch walked
    simp only [Except.ok.injEq, Prod.mk.injEq] at proved
    obtain ⟨rfl, rfl⟩ := proved
    exact ⟨by omega, by omega, by omega, branch, word, walked, worded, rfl⟩
  · cases proved

/-- A proof that the tree gives passes the Merkle check of a deposit against its deposit root.

The tree gives a proof only while it holds fewer than `2^32` deposits. -/
theorem isValidMerkleBranch_getProof {tree : DepositTree} {index : Nat} {leaf : Root}
    {proof : Vector Root (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)}
    (proved : tree.getProof index = .ok (leaf, proof)) :
    ∃ root, tree.getRoot = .ok root ∧
      isValidMerkleBranch leaf proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1) index root =
        true := by
  obtain ⟨fits, -, below, branch, word, walked, worded, rfl⟩ := getProof_ok proved
  -- The proof ends with the word that the root mixes in.
  refine ⟨hashPair tree.tree.root word,
    by simp [getRoot, mixInCount, worded, bind, Except.bind, pure, Except.pure], ?_⟩
  rw [isValidMerkleBranch_eq_true_iff]
  refine ⟨by simp, ?_⟩
  rw [Vector.toList_push, List.map_append, climbBranch_generateProof walked]
  -- The index is below `2^32`, so the count joins on the right at the top.
  have top : index.testBit DEPOSIT_CONTRACT_TREE_DEPTH.toNat = false :=
    Nat.testBit_lt_two_pow (Nat.lt_trans below fits)
  simp [climbBranch_cons, gindexBit, top]

/--
The leaf of a proof that the tree gives is the deposit at that index.

The tree must hold its deposits in order and count them.
-/
theorem getProof_leaf {tree : DepositTree} {held : List Root} {index : Nat} {leaf : Root}
    {proof : Vector Root (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)}
    (holds : Holds DEPOSIT_CONTRACT_TREE_DEPTH.toNat tree.tree held)
    (counted : tree.mixInLength = held.length)
    (proved : tree.getProof index = .ok (leaf, proof)) :
    held[index]? = some leaf := by
  obtain ⟨fits, -, below, branch, -, walked, -⟩ := getProof_ok proved
  have inside : index % 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat < held.length := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans below fits)]
    omega
  have := holds.getElem?_generateProof walked inside
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans below fits)] at this

/-- A tree rebuilt from a snapshot gives back that same snapshot.

So a node that restarts from a snapshot serves a peer the snapshot it stored. -/
theorem getSnapshot_fromSnapshot {snapshot : DepositTreeSnapshot} {rebuilt : DepositTree}
    (built : DepositTree.fromSnapshot snapshot = .ok rebuilt) :
    rebuilt.getSnapshot = .ok snapshot := by
  simp only [fromSnapshot, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at built
  split at built
  · cases built
  rename_i computed calculated
  split at built
  · cases built
  rename_i same
  split at built
  · rename_i sparse parts
    cases built
    have climb := calculated
    simp only [DepositTreeSnapshot.calculateRoot, DepositTreeSnapshot.calculateRootOf, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at climb
    split at climb
    · cases climb
    rename_i fits
    split at climb
    · cases climb
    rename_i result climbed
    have got := getFinalized_fromSnapshotParts (Nat.lt_of_not_le fits) climbed parts
    simp only [getSnapshot, got, DepositTreeSnapshot.fromTreeParts]
    rw [show DepositTreeSnapshot.calculateRootOf _ _ = _ from calculated]
    obtain ⟨⟨data, bound⟩, root, count, hash, height⟩ := snapshot
    simp only [ne_eq, Decidable.not_not] at same
    subst same
    simp [bind, Except.bind, pure, Except.pure, bound]
  · cases built

end DepositTree

end EthLib.Consensus
