module

public import EthLib.Serialization.Proofs.Ssz.Codec.BindingTrace

/-! Collision-free computations preserve the roots at every aligned subtree position. -/

@[expose] public section

namespace EthLib.Serialization.Ssz.CommitmentTree

/-- The two finite computations contain no conflicting equal hash outputs. -/
def NoCollision (left right : CommitmentTree)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) : Prop :=
  ¬ Collision left right hash

/-- Every compression input of one computation occurs in another. -/
def Included (small large : CommitmentTree)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) : Prop :=
  ∀ input ∈ small.messages hash, input ∈ large.messages hash

/-- Every computation contains its own hash inputs. -/
theorem Included.refl (tree : CommitmentTree)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) : Included tree tree hash :=
  fun _ h => h

/-- Inclusion of hash inputs composes through nested computations. -/
theorem Included.trans {hash : ByteArray → ByteArray} {a b c : CommitmentTree}
    (ab : Included a b hash) (bc : Included b c hash) : Included a c hash :=
  fun input member => bc input (ab input member)

/-- A parent computation contains every input from its left subtree. -/
theorem Included.fork_left (left right : CommitmentTree)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included left (.fork left right) hash :=
  fun _ member => List.mem_cons_of_mem _ (List.mem_append_left _ member)

/-- A parent computation contains every input from its right subtree. -/
theorem Included.fork_right (left right : CommitmentTree)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included right (.fork left right) hash :=
  fun _ member => List.mem_cons_of_mem _ (List.mem_append_right _ member)

/-- Subcomputations inherit the absence of conflicting equal hash outputs. -/
theorem NoCollision.restrict {hash : ByteArray → ByteArray}
    {left right smallLeft smallRight : CommitmentTree}
    (clean : NoCollision left right hash) (first : Included smallLeft left hash)
    (second : Included smallRight right hash) : NoCollision smallLeft smallRight hash := by
  -- A collision inside the two subcomputations would also be a collision between the enclosing computations.
  rintro ⟨a, memberA, b, memberB, different, same⟩
  exact clean ⟨a, first a memberA, b, second b memberB, different, same⟩

/-- A collision-free equal parent pair has equal left children and equal right children. -/
theorem NoCollision.fork_roots {hash : ByteArray → ByteArray} {a b c d : CommitmentTree}
    (clean : NoCollision (.fork a b) (.fork c d) hash)
    (first : (fork a b).Complete) (second : (fork c d).Complete)
    (same : (fork a b).root hash = (fork c d).root hash)
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    a.root hash = c.root hash ∧ b.root hash = d.root hash :=
  -- Two 32-byte children form an unambiguous 64-byte input, so the parent preserves both.
  (fork_binding first second same width).resolve_right clean

/-- Every leaf computation occurs in the expanded perfect tree above that position. -/
theorem perfectTrees_included (depth : Nat) (leaves : Nat → CommitmentTree)
    (i : Nat) (within : i < 2 ^ depth)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included (leaves i) (perfectTrees depth leaves) hash := by
  -- Follow the selected position through successive equal-width halves of the perfect tree.
  induction depth generalizing leaves i with
  | zero =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp within
    exact Included.refl _ hash
  | succ depth ih =>
    by_cases before : i < 2 ^ depth
    · exact (ih leaves i before).trans (Included.fork_left _ _ hash)
    -- Positions in the right half are translated by subtracting the left half's width.
    · have shifted := ih (fun i => leaves (i + 2 ^ depth)) (i - 2 ^ depth)
        (by rw [Nat.pow_succ] at within; omega)
      simp only [Nat.sub_add_cancel (Nat.le_of_not_gt before)] at shifted
      exact shifted.trans (Included.fork_right _ _ hash)

/-- Equal perfect-tree roots preserve each bottom root unless one of their hashes collides. -/
theorem perfectTrees_roots {hash : ByteArray → ByteArray} (depth : Nat)
    -- `left` and `right` give the bottom computations of the two perfect trees of depth `depth`.
    (left right : Nat → CommitmentTree)
    -- Every leaf of the left perfect tree is a 32-byte node.
    (first : (perfectTrees depth left).Complete)
    -- Every leaf of the right perfect tree is a 32-byte node.
    (second : (perfectTrees depth right).Complete)
    -- No message hashed in the left tree collides with a message hashed in the right tree.
    (clean : NoCollision (perfectTrees depth left) (perfectTrees depth right) hash)
    -- The two perfect trees have one root.
    (same : (perfectTrees depth left).root hash = (perfectTrees depth right).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- At every bottom position less than `2 ^ depth`, the two computations have one root.
    ∀ i, i < 2 ^ depth → (left i).root hash = (right i).root hash := by
  -- Authenticate both child roots at every fork before descending toward the requested position.
  induction depth generalizing left right with
  | zero =>
    intro i within
    obtain rfl : i = 0 := Nat.lt_one_iff.mp within
    exact same
  | succ depth ih =>
    have both := clean.fork_roots first second same width
    -- Every hash of a half-tree stays in the whole computation, so no collision descends.
    have leftClean := clean.restrict (Included.fork_left _ _ hash) (Included.fork_left _ _ hash)
    have rightClean := clean.restrict (Included.fork_right _ _ hash) (Included.fork_right _ _ hash)
    intro i within
    -- The half-width determines whether to keep the position or translate it to the right.
    by_cases before : i < 2 ^ depth
    · exact ih left right first.1 second.1 leftClean both.1 i before
    · have shifted := ih (fun i => left (i + 2 ^ depth)) (fun i => right (i + 2 ^ depth))
        first.2 second.2 rightClean both.2 (i - 2 ^ depth)
        (by rw [Nat.pow_succ] at within; omega)
      simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt before)] using shifted

/-- A bounded tree commits to the root at every declared leaf position. -/
theorem bounded_roots {hash : ByteArray → ByteArray} (left right : Array CommitmentTree)
    -- `capacity` is the declared capacity of both trees.
    (capacity : Nat)
    -- Every leaf of the left bounded tree is a 32-byte node.
    (first : (bounded left capacity).Complete)
    -- Every leaf of the right bounded tree is a 32-byte node.
    (second : (bounded right capacity).Complete)
    -- No message hashed in the left tree collides with a message hashed in the right tree.
    (clean : NoCollision (bounded left capacity) (bounded right capacity) hash)
    -- The two bounded trees have one root.
    (same : (bounded left capacity).root hash = (bounded right capacity).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- At every position less than `capacity`, the two computations, zero-padded, have one root.
    ∀ i, i < capacity → (paddedTrees left i).root hash = (paddedTrees right i).root hash := by
  -- Every declared position lies within the rounded-up perfect-tree width.
  intro i within
  exact perfectTrees_roots _ _ _ first second clean same width i
    (Nat.lt_of_lt_of_le within (le_two_pow_depthFor _))

/-- Every materialized leaf computation occurs in a bounded tree with sufficient capacity. -/
theorem bounded_included (trees : Array CommitmentTree) (capacity : Nat)
    (room : trees.size ≤ capacity) (i : Nat) (within : i < trees.size)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included trees[i] (bounded trees capacity) hash := by
  -- A sufficient capacity puts every stored child inside the expanded perfect tree.
  have included := perfectTrees_included (depthFor capacity) (paddedTrees trees) i
    (Nat.lt_of_lt_of_le within (Nat.le_trans room (le_two_pow_depthFor _))) hash
  -- A stored position selects its child computation rather than the implicit zero padding.
  simpa only [bounded, paddedTrees, Array.getElem?_eq_getElem within, Option.getD_some] using included

/-- Each stored position occurs in its progressive computation, without a global capacity. -/
theorem progressive_included (trees : List CommitmentTree) (level i : Nat)
    (within : i < trees.length)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included trees[i] (progressive trees level) hash := by
  -- Follow the same prefix-and-suffix decomposition as the progressive spine.
  induction trees, level using progressive.induct generalizing i with
  | case1 trees level empty =>
    -- An empty suffix contains no stored position, so the assumed position cannot lie here.
    obtain rfl := List.isEmpty_iff.mp empty
    simp at within
  | case2 trees level nonempty ih =>
    rw [progressive, ite_eq_right nonempty]
    -- Prefix capacities grow as 1, 4, 16, and so on, while later positions continue down the right spine.
    by_cases before : i < 4 ^ level
    · have member : i < (trees.take (4 ^ level)).toArray.size := by simp; omega
      -- A position in the current prefix occurs in its bounded left subtree and therefore in the whole fork.
      have included := bounded_included (trees.take (4 ^ level)).toArray (4 ^ level)
        (by simp only [List.size_toArray, List.length_take]; omega) i member hash
      simp only [List.getElem_toArray, List.getElem_take] at included
      exact included.trans (Included.fork_left _ _ hash)
    -- A later position is translated past the current prefix before following the spine.
    · have included := ih (i - 4 ^ level) (by simp; omega)
      simp only [List.getElem_drop, Nat.add_sub_cancel' (Nat.le_of_not_gt before)] at included
      exact included.trans (Included.fork_right _ _ hash)

/-- Equal-length progressive trees preserve every stored root unless their hashes collide. -/
theorem progressive_roots {hash : ByteArray → ByteArray} (left right : List CommitmentTree)
    -- Both progressive spines start at level `level`.
    (level : Nat)
    -- The two lists have one length.
    (lengths : left.length = right.length)
    -- Every leaf of the left progressive tree is a 32-byte node.
    (first : (progressive left level).Complete)
    -- Every leaf of the right progressive tree is a 32-byte node.
    (second : (progressive right level).Complete)
    -- No message hashed in the left tree collides with a message hashed in the right tree.
    (clean : NoCollision (progressive left level) (progressive right level) hash)
    -- The two progressive trees have one root.
    (same : (progressive left level).root hash = (progressive right level).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- At every position of `left`, the two stored computations have one root.
    ∀ i (within : i < left.length), left[i].root hash = right[i].root hash := by
  -- Equal leaf counts make both progressive spines end at the same level.
  induction left, level using progressive.induct generalizing right with
  | case1 left level empty =>
    obtain rfl := List.isEmpty_iff.mp empty
    simp
  | case2 left level nonempty ih =>
    -- If one suffix is nonempty, the equal count forces the other suffix to be nonempty too.
    have otherNonempty : ¬ right.isEmpty = true := by
      simp_all [List.isEmpty_iff, ← List.length_eq_zero_iff]
    rw [progressive.eq_def left level, ite_eq_right nonempty] at first clean same
    rw [progressive.eq_def right level, ite_eq_right otherNonempty] at second clean same
    -- The enclosing hash authenticates both the bounded prefix root and the remaining spine root.
    have both := clean.fork_roots first second same width
    -- The collision-free assumption applies separately to each pair of subcomputations.
    have firstClean := clean.restrict (Included.fork_left _ _ hash) (Included.fork_left _ _ hash)
    have restClean := clean.restrict (Included.fork_right _ _ hash) (Included.fork_right _ _ hash)
    intro i within
    by_cases before : i < 4 ^ level
    -- Positions inside the current prefix are authenticated by its perfect-tree root.
    · have equal := bounded_roots _ _ _ first.1 second.1 firstClean both.1 width i before
      have lbound : i < (left.take (4 ^ level)).toArray.size := by simp; omega
      have rbound : i < (right.take (4 ^ level)).toArray.size := by simp; omega
      simpa only [paddedTrees, Array.getElem?_eq_getElem lbound,
        Array.getElem?_eq_getElem rbound, Option.getD_some, List.getElem_toArray,
        List.getElem_take] using equal
    -- Later positions are authenticated recursively after removing the equal-sized prefixes.
    · have equal := ih (right.drop (4 ^ level)) (by simp [lengths]) first.2 second.2 restClean
        both.2 (i - 4 ^ level) (by simp; omega)
      simpa only [List.getElem_drop, Nat.add_sub_cancel' (Nat.le_of_not_gt before)] using equal

/-- Every materialized position is committed by the selected layout tree. -/
theorem content_roots {hash : ByteArray → ByteArray} (left right : Array CommitmentTree)
    -- `limit` is the capacity of the layout, or none for a progressive layout.
    (limit : Option Nat)
    -- The two arrays have one size.
    (lengths : left.size = right.size)
    -- With a capacity, the left array has at most that many computations.
    (room : ∀ capacity, limit = some capacity → left.size ≤ capacity)
    -- Every leaf of the left contents tree is a 32-byte node.
    (first : (content left limit).Complete)
    -- Every leaf of the right contents tree is a 32-byte node.
    (second : (content right limit).Complete)
    -- No message hashed in the left tree collides with a message hashed in the right tree.
    (clean : NoCollision (content left limit) (content right limit) hash)
    -- The two contents trees have one root.
    (same : (content left limit).root hash = (content right limit).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- At every position of `left`, the two stored computations have one root.
    ∀ i (within : i < left.size), left[i].root hash = right[i].root hash := by
  -- Use the selected tree shape while preserving the common number of stored positions.
  cases limit with
  | none =>
    -- Equal counts align the two progressive spines from their first level.
    have equal := progressive_roots left.toList right.toList 0 (by simpa)
      first second clean same width
    simpa only [Array.length_toList, Array.getElem_toList] using equal
  | some capacity =>
    intro i within
    -- The declared capacity includes the selected position in both bounded trees.
    have equal := bounded_roots left right capacity first second clean same width i
      (Nat.lt_of_lt_of_le within (room capacity rfl))
    simpa only [paddedTrees, Array.getElem?_eq_getElem within,
      Array.getElem?_eq_getElem (show i < right.size by omega), Option.getD_some] using equal

/-- Each leaf's own hashes occur inside the selected layout tree. -/
theorem content_included (trees : Array CommitmentTree) (limit : Option Nat)
    (room : ∀ capacity, limit = some capacity → trees.size ≤ capacity)
    (i : Nat) (within : i < trees.size)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included trees[i] (content trees limit) hash := by
  -- Both tree shapes retain every stored child computation when their capacities hold.
  cases limit with
  | none => exact progressive_included trees.toList 0 i (by simpa) hash
  | some capacity => exact bounded_included trees capacity (room capacity rfl) i within hash

/-- A layout's mixing word is authenticated before its variable tree shape is inspected. -/
theorem withMixin_roots {hash : ByteArray → ByteArray} {left right : CommitmentTree}
    -- `a` and `b` are the two mixing words.
    {a b : Bytes}
    -- Every leaf of the left tree with the word `a` mixed in is a 32-byte node.
    (first : (left.withMixin (some a)).Complete)
    -- Every leaf of the right tree with the word `b` mixed in is a 32-byte node.
    (second : (right.withMixin (some b)).Complete)
    -- No message hashed in the left mixed tree collides with a message hashed in the right one.
    (clean : NoCollision (left.withMixin (some a)) (right.withMixin (some b)) hash)
    -- The two mixed trees have one root.
    (same : (left.withMixin (some a)).root hash = (right.withMixin (some b)).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- The two trees under the words have one root.
    left.root hash = right.root hash ∧
      -- The two words are equal.
      a = b := clean.fork_roots first second same width

/-- Hashes of the contents remain present after an optional mixing word is attached. -/
theorem withMixin_included (tree : CommitmentTree) (mixin : Option Bytes)
    (hash : ByteArray → ByteArray := Cryptography.Hash.Sha256.hash) :
    Included tree (tree.withMixin mixin) hash := by
  -- Attaching metadata either leaves the computation alone or places it under the left child.
  cases mixin with
  | none => exact Included.refl _ hash
  | some word => exact Included.fork_left _ _ hash

/-- Removing an optional mixing word preserves completeness of the contents. -/
theorem withMixin_complete {tree : CommitmentTree} {mixin : Option Bytes}
    (complete : (tree.withMixin mixin).Complete) : tree.Complete := by
  -- A complete final fork includes a complete contents subtree on its left.
  cases mixin with
  | none => exact complete
  | some word => exact complete.1

/-- Equal mixin presence authenticates the complete word and the contents separately. -/
theorem withMixin_comparison {hash : ByteArray → ByteArray} {left right : CommitmentTree}
    -- `a` and `b` are the two optional mixing words.
    {a b : Option Bytes}
    -- Both trees have a mixing word, or neither has one.
    (presence : a.isSome = b.isSome)
    -- Every leaf of the left tree with its optional word mixed in is a 32-byte node.
    (first : (left.withMixin a).Complete)
    -- Every leaf of the right tree with its optional word mixed in is a 32-byte node.
    (second : (right.withMixin b).Complete)
    -- No message hashed in the left mixed tree collides with a message hashed in the right one.
    (clean : NoCollision (left.withMixin a) (right.withMixin b) hash)
    -- The two mixed trees have one root.
    (same : (left.withMixin a).root hash = (right.withMixin b).root hash)
    -- Every digest of the hash has 32 bytes, as SHA-256 gives by default.
    (width : ∀ x, (hash x).size = 32 := by exact EthLib.Cryptography.Hash.Sha256.hash_size) :
    -- The two optional words are equal.
    a = b ∧
      -- The two trees under the words have one root.
      left.root hash = right.root hash := by
  -- Equal metadata presence excludes comparing a mixed root with an unmixed root.
  cases a <;> cases b <;> simp at presence
  · exact ⟨rfl, same⟩
  -- With metadata on both sides, the final hash authenticates the contents root and the word separately.
  · have both := withMixin_roots first second clean same width

    exact ⟨congrArg some both.2, both.1⟩

end EthLib.Serialization.Ssz.CommitmentTree
