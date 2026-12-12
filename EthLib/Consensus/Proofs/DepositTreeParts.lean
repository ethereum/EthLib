module

public import EthLib.Consensus.DepositTree
public import EthLib.Consensus.Proofs.DepositTree
public import EthLib.Consensus.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Block

/-!
# Proofs: pushes and snapshots of the deposit tree, and the genesis deposit root

A push adds one deposit to a tree with room for it, below the limit of the deposit contract.

A sparse subtree that holds some leaves takes a push exactly when it is not full.

At each level, the climb of a snapshot takes a finalized root for a set bit, else a zero subtree.

A snapshot made from finalized roots and a count carries the root they compute.

So it passes its own root check.

A snapshot computes a root exactly when its count and its roots fit the tree.

The root is then that climb, with the count mixed in.

The genesis root of the first deposits is the SSZ root of their list, within its limit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- A push succeeds exactly when the tree holds fewer than `2^32 - 1` deposits.

Its sparse tree must also take the leaf.

The tree then has that sparse tree and one more deposit, and keeps its finalized block. -/
theorem DepositTree.pushLeaf_eq_ok_iff {tree pushed : DepositTree} {leaf : Root} :
    tree.pushLeaf leaf = .ok pushed ↔
      tree.mixInLength < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 ∧
        ∃ sparse, tree.tree.pushLeaf leaf = some sparse ∧
          pushed = { tree with tree := sparse, mixInLength := tree.mixInLength + 1 } := by
  unfold DepositTree.pushLeaf
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat - 1 ≤ tree.mixInLength
  · simp only [full, ↓reduceIte]
    exact ⟨nofun, fun ⟨below, _⟩ => absurd full (Nat.not_le_of_lt below)⟩
  · simp only [full, ↓reduceIte]
    cases took : tree.tree.pushLeaf leaf with
    | none => exact ⟨nofun, fun ⟨_, sparse, isNone, _⟩ => nomatch isNone⟩
    | some sparse =>
      simp only [Except.ok.injEq, Option.some.injEq, exists_eq_left']
      exact ⟨fun made => ⟨Nat.lt_of_not_le full, made.symm⟩, fun ⟨_, made⟩ => made.symm⟩

/-- A subtree that takes a push has room for one more leaf. -/
private theorem DepositMerkleTree.Holds.lt_of_isSome_pushLeaf {height : Nat}
    {tree : DepositMerkleTree} {leaves : List Root}
    (holds : DepositMerkleTree.Holds height tree leaves) (leaf : Root)
    (took : (tree.pushLeaf leaf).isSome) : leaves.length < 2 ^ height := by
  induction holds with
  | zero height => simp [Nat.two_pow_pos]
  | leaf => simp [DepositMerkleTree.pushLeaf] at took
  | finalized => simp [DepositMerkleTree.pushLeaf] at took
  | @node h left right leftLeaves rightLeaves hl hr packed ihl ihr =>
    have := hl.length_le
    rw [DepositMerkleTree.pushLeaf, hl.isFull_eq] at took
    simp only [List.length_append, Nat.pow_succ]
    by_cases full : leftLeaves.length = 2 ^ h
    · simp only [full, decide_true, ite_true, Option.map_eq_map, Option.isSome_map] at took
      have := ihr took
      omega
    · simp only [full, decide_false, Bool.false_eq_true, ite_false, Option.map_eq_map,
        Option.isSome_map] at took
      obtain rfl : rightLeaves = [] := packed.resolve_right full
      have := ihl took
      simp only [List.length_nil]
      omega

/-- A subtree that holds some leaves takes a push exactly when it has room for one more. -/
theorem DepositMerkleTree.Holds.isSome_pushLeaf_iff {height : Nat} {tree : DepositMerkleTree}
    {leaves : List Root} (holds : DepositMerkleTree.Holds height tree leaves) (leaf : Root) :
    (tree.pushLeaf leaf).isSome ↔ leaves.length < 2 ^ height := by
  refine ⟨holds.lt_of_isSome_pushLeaf leaf, fun room => ?_⟩
  obtain ⟨_, pushes, _⟩ := holds.pushLeaf leaf room
  simp [pushes]

/-- What a push into a subtree that holds some leaves gives holds them and the new leaf. -/
theorem DepositMerkleTree.Holds.of_pushLeaf_eq_some {height : Nat} {tree pushed : DepositMerkleTree}
    {leaves : List Root} (holds : DepositMerkleTree.Holds height tree leaves) {leaf : Root}
    (took : tree.pushLeaf leaf = some pushed) :
    DepositMerkleTree.Holds height pushed (leaves ++ [leaf]) := by
  obtain ⟨other, pushes, held⟩ :=
    holds.pushLeaf leaf (holds.lt_of_isSome_pushLeaf leaf (by simp [took]))
  rw [took, Option.some.injEq] at pushes
  rwa [pushes]

/-- A root put in front of a computed list is computed exactly when the list is. -/
private theorem cons_map_eq_ok_iff {head : Root} {rest : Except DepositTreeError (List Root)}
    {result : List Root} :
    (List.cons head <$> rest) = .ok result ↔ ∃ tail, rest = .ok tail ∧ result = head :: tail := by
  cases rest <;> simp [Functor.map, Except.map, eq_comm]

/-- The siblings of a climb across some levels from a level, in full.

The unused roots must number the set bits of the count at those levels.

For a set bit, the sibling of a level is the next unused root, in list order.

For a clear bit, it is the zero subtree of that level.

Each set bit indexes a root below their number, so the default root is never read. -/
theorem DepositTreeSnapshot.finalizedSiblings_eq_ok_iff {pending siblings : List Root}
    {size level levels : Nat} :
    DepositTreeSnapshot.finalizedSiblings pending size level levels = .ok siblings ↔
      pending.length = ((List.range levels).filter fun i => size.testBit (level + i)).length ∧
        siblings = (List.range levels).map fun i =>
          if size.testBit (level + i) then
            pending.getD ((List.range i).filter fun j => size.testBit (level + j)).length
              (DepositMerkleTree.zeroNode 0)
          else DepositMerkleTree.zeroNode (level + i) := by
  induction levels generalizing pending siblings level with
  | zero => cases pending <;> simp [DepositTreeSnapshot.finalizedSiblings]
  | succ levels ih =>
    have shift : ∀ i, level + 1 + i = level + (i + 1) := fun i => by omega
    have next := fun pending siblings => @ih pending siblings (level + 1)
    simp only [shift] at next
    simp only [DepositTreeSnapshot.finalizedSiblings, List.range_succ_eq_map, List.filter_cons,
      List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, List.filter_map]
    by_cases bit : size.testBit level
    · cases pending with
      | nil => simp [bit]
      | cons last earlier =>
        simp [bit, cons_map_eq_ok_iff, next]
        exact ⟨fun ⟨_, ⟨len, tail⟩, sibs⟩ => ⟨len, tail ▸ sibs⟩,
          fun ⟨len, sibs⟩ => ⟨_, ⟨len, rfl⟩, sibs⟩⟩
    · simp [bit, cons_map_eq_ok_iff, next]
      exact ⟨fun ⟨_, ⟨len, tail⟩, sibs⟩ => ⟨len, tail ▸ sibs⟩,
        fun ⟨len, sibs⟩ => ⟨_, ⟨len, rfl⟩, sibs⟩⟩

/-- Roots and a count that compute a root have a count below the capacity, and at most 32 roots.
-/
private theorem DepositTreeSnapshot.bounds_of_calculateRootOf {finalized : List Root}
    {count : Nat} {root : Root}
    (computed : DepositTreeSnapshot.calculateRootOf finalized count = .ok root) :
    count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧
      finalized.length ≤ DEPOSIT_CONTRACT_TREE_DEPTH.toNat := by
  simp only [DepositTreeSnapshot.calculateRootOf, DepositTreeSnapshot.climbFinalized, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw] at computed
  split at computed
  · cases computed
  rename_i fits
  split at computed
  · cases computed
  rename_i climbed
  split at climbed
  · cases climbed
  rename_i siblings found
  have counted := (DepositTreeSnapshot.finalizedSiblings_eq_ok_iff.mp found).1
  refine ⟨Nat.lt_of_not_le fits, ?_⟩
  rw [← List.length_reverse, counted]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- A snapshot is made from finalized roots and a count exactly when they compute a root.

It holds those roots, that root, the count, and the hash and the height of the block. -/
theorem DepositTreeSnapshot.fromTreeParts_eq_ok_iff {finalized : List Root} {count : Nat}
    {block : Hash32 × UInt64} {snapshot : DepositTreeSnapshot} :
    DepositTreeSnapshot.fromTreeParts finalized count block = .ok snapshot ↔
      ∃ root, DepositTreeSnapshot.calculateRootOf finalized count = .ok root ∧
        snapshot.finalized.data.toList = finalized ∧ snapshot.depositRoot = root ∧
        snapshot.depositCount.toNat = count ∧ snapshot.executionBlockHash = block.1 ∧
        snapshot.executionBlockHeight = block.2 := by
  have depth : DEPOSIT_CONTRACT_TREE_DEPTH.toNat = 32 := rfl
  constructor
  · intro made
    simp only [DepositTreeSnapshot.fromTreeParts, bind, Except.bind] at made
    split at made
    · cases made
    rename_i root computed
    obtain ⟨fits, short⟩ := DepositTreeSnapshot.bounds_of_calculateRootOf computed
    split at made
    · cases made
      refine ⟨root, computed, by simp, rfl, ?_, rfl, rfl⟩
      rw [depth] at fits
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      omega
    · rename_i over
      exact absurd (by simpa using short) over
  · rintro ⟨root, computed, held, rooted, counted, hashed, high⟩
    obtain ⟨fits, short⟩ := DepositTreeSnapshot.bounds_of_calculateRootOf computed
    obtain ⟨⟨data, bound⟩, depositRoot, depositCount, hash, height⟩ := snapshot
    simp only at held rooted counted hashed high
    subst held rooted counted hashed high
    simp [DepositTreeSnapshot.fromTreeParts, computed, bind, Except.bind, pure, Except.pure,
      bound]

/-- A snapshot made from finalized roots and a count passes its own root check. -/
theorem DepositTreeSnapshot.calculateRoot_of_fromTreeParts {finalized : List Root} {count : Nat}
    {block : Hash32 × UInt64} {snapshot : DepositTreeSnapshot}
    (made : DepositTreeSnapshot.fromTreeParts finalized count block = .ok snapshot) :
    snapshot.calculateRoot = .ok snapshot.depositRoot := by
  obtain ⟨root, computed, held, rooted, counted, -, -⟩ :=
    DepositTreeSnapshot.fromTreeParts_eq_ok_iff.mp made
  rw [DepositTreeSnapshot.calculateRoot, held, counted, computed, rooted]

/-- A snapshot computes a root exactly when two conditions hold.

Its count is below the number of leaves of the tree.

Its finalized roots number the set bits of the count among the levels of the tree.

The root then mixes the count, as a 32-byte little-endian word, into the climb from the zero leaf.

For a set bit, a level of the climb takes the next finalized root, from the last one.

For a clear bit, it takes the zero subtree of that level. -/
theorem DepositTreeSnapshot.calculateRoot_eq_ok_iff {snapshot : DepositTreeSnapshot}
    {root : Root} :
    snapshot.calculateRoot = .ok root ↔
      let count := snapshot.depositCount.toNat
      let depth := DEPOSIT_CONTRACT_TREE_DEPTH.toNat
      let pending := snapshot.finalized.data.toList.reverse
      count < 2 ^ depth ∧
        pending.length = ((List.range depth).filter count.testBit).length ∧
        (⟨root.toArray⟩ : ByteArray) = mixIn
          ⟨(Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
            ⟨0, count⟩ (DepositMerkleTree.zeroNode 0)
            ((List.range depth).map fun i =>
              if count.testBit i then
                pending.getD ((List.range i).filter count.testBit).length
                  (DepositMerkleTree.zeroNode 0)
              else DepositMerkleTree.zeroNode i)).run.toArray⟩
          (uintBytes bytesPerChunk count) := by
  have depth : DEPOSIT_CONTRACT_TREE_DEPTH.toNat = 32 := rfl
  -- Below the capacity, the count mixes in, and the root is fixed by its bytes.
  have mixes : ∀ top : Root, snapshot.depositCount.toNat < 2 ^ 256 →
      (DepositMerkleTree.mixInCount top snapshot.depositCount.toNat = .ok root ↔
        (⟨root.toArray⟩ : ByteArray) =
          mixIn ⟨top.toArray⟩ (uintBytes bytesPerChunk snapshot.depositCount.toNat)) := by
    intro top small
    obtain ⟨mixed, made, bytes⟩ := DepositMerkleTree.mixInCount_eq_ok top small
    rw [made, Except.ok.injEq, ← bytes]
    exact ⟨fun same => same ▸ rfl,
      fun same => (Vector.toArray_inj.mp (congrArg ByteArray.data same)).symm⟩
  simp only [DepositTreeSnapshot.calculateRoot, DepositTreeSnapshot.calculateRootOf,
    DepositTreeSnapshot.climbFinalized, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, pure, Except.pure]
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ snapshot.depositCount.toNat
  · simp only [full, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    exact fun below => absurd full (Nat.not_le_of_lt below)
  · simp only [full, ↓reduceIte, Nat.lt_of_not_le full, true_and]
    have small : snapshot.depositCount.toNat < 2 ^ 256 := by
      rw [depth] at full
      omega
    cases found : DepositTreeSnapshot.finalizedSiblings snapshot.finalized.data.toList.reverse
        snapshot.depositCount.toNat 0 DEPOSIT_CONTRACT_TREE_DEPTH.toNat with
    | error error =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro counted
      have computed := (DepositTreeSnapshot.finalizedSiblings_eq_ok_iff
        (pending := snapshot.finalized.data.toList.reverse) (size := snapshot.depositCount.toNat)
        (level := 0) (levels := DEPOSIT_CONTRACT_TREE_DEPTH.toNat)).mpr
        ⟨by simpa only [Nat.zero_add] using counted, rfl⟩
      rw [found] at computed
      cases computed
    | ok siblings =>
      obtain ⟨counted, rfl⟩ := DepositTreeSnapshot.finalizedSiblings_eq_ok_iff.mp found
      simp only [Nat.zero_add] at counted
      simp only [mixes _ small, counted, true_and, Nat.shiftRight_zero, Nat.zero_add]

/-- The genesis root of the first deposits is the SSZ root of their list.

The list holds the first deposits up to the count.

Its limit is two to the depth of the deposit tree, and more deposits than that have no root. -/
theorem depositRootOf_eq_ok_iff {leaves : Array DepositData} {count : Nat} {root : Root} :
    depositRootOf leaves count = .ok root ↔
      ∃ bound : (leaves.extract 0 count).size ≤ DEPOSIT_CONTRACT_LIMIT,
        SszType.hashTreeRoot
          (⟨leaves.extract 0 count, bound⟩ : SszList DepositData DEPOSIT_CONTRACT_LIMIT) =
          .ok root := by
  simp only [depositRootOf]
  split
  · rename_i bound
    rw [liftSsz_ok]
    exact ⟨fun rooted => ⟨bound, rooted⟩, fun ⟨_, rooted⟩ => rooted⟩
  · rename_i over
    exact ⟨nofun, fun ⟨bound, _⟩ => absurd bound over⟩

end EthLib.Consensus
