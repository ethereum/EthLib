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
      tree.mixInLength < MAX_DEPOSIT_COUNT ∧
        ∃ sparse, tree.tree.pushLeaf leaf = some sparse ∧
          pushed = { tree with tree := sparse, mixInLength := tree.mixInLength + 1 } := by
  unfold DepositTree.pushLeaf
  by_cases full : MAX_DEPOSIT_COUNT ≤ tree.mixInLength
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

/-- A root put in front of a computed list fails exactly when the list does. -/
private theorem cons_map_eq_error_iff {head : Root} {rest : Except DepositTreeError (List Root)}
    {fault : DepositTreeError} :
    (List.cons head <$> rest) = .error fault ↔ rest = .error fault := by
  cases rest <;> simp [Functor.map, Except.map]

/-- The levels below `n + 1` that pass a test: the first level, then the others shifted by one.
-/
private theorem length_filter_range_succ (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      (if f 0 then 1 else 0) + ((List.range n).filter fun i => f (i + 1)).length := by
  simp only [List.range_succ_eq_map, List.filter_cons, List.filter_map, Function.comp_def]
  split <;> simp
  omega

/-- The siblings of a climb across some levels from a level, in full. -/
theorem DepositTreeSnapshot.finalizedSiblings_eq_ok_iff {pending siblings : List Root}
    {size level levels : Nat} :
    -- The siblings come out exactly when the two facts below hold.
    DepositTreeSnapshot.finalizedSiblings pending size level levels = .ok siblings ↔
      -- The unused roots number the set bits of the count at those levels.
      pending.length = ((List.range levels).filter fun i => size.testBit (level + i)).length ∧
        -- The siblings hold one root per level, in order.
        siblings = (List.range levels).map fun i =>
          -- For a set bit, the sibling of a level is the next unused root, in list order.
          if size.testBit (level + i) then
            -- Each set bit indexes a root below their number, so the default root is never read.
            pending.getD ((List.range i).filter fun j => size.testBit (level + j)).length
              (DepositMerkleTree.zeroNode 0)
          -- For a clear bit, it is the zero subtree of that level.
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

namespace DepositTreeSnapshot

/-- The siblings lack a root exactly at a set bit whose earlier set bits use every root.

That level lies among the levels of the climb. -/
theorem finalizedSiblings_eq_error_missingFinalized_iff {pending : List Root}
    {size level levels missing : Nat} :
    finalizedSiblings pending size level levels = .error (.missingFinalized missing) ↔
      level ≤ missing ∧ missing < level + levels ∧ size.testBit missing = true ∧
        ((List.range (missing - level)).filter fun i => size.testBit (level + i)).length =
          pending.length := by
  induction levels generalizing pending level with
  | zero => cases pending <;> simp [finalizedSiblings] <;> omega
  | succ levels ih =>
    simp only [finalizedSiblings]
    by_cases first : missing = level
    · subst first
      by_cases bit : size.testBit missing <;> cases pending <;>
        simp [bit, cons_map_eq_error_iff, ih]
      all_goals omega
    · by_cases low : level ≤ missing
      · -- The first level counts apart, and the others are those of the climb one level up.
        have split : missing - level = missing - (level + 1) + 1 := by omega
        have shifted : (fun i => size.testBit (level + (i + 1))) =
            fun i => size.testBit (level + 1 + i) := funext fun i => by rw [Nat.add_right_comm]; rfl
        rw [split, length_filter_range_succ, shifted]
        by_cases bit : size.testBit level <;> by_cases found : size.testBit missing <;>
          cases pending <;>
          simp only [bit, found, ↓reduceIte, Bool.false_eq_true, cons_map_eq_error_iff, ih,
            Except.error.injEq, DepositTreeError.missingFinalized.injEq, List.length_cons,
            List.length_nil, Nat.add_zero, true_and, false_and, and_false, iff_false] <;> omega
      · have above : ¬level + 1 ≤ missing := by omega
        by_cases bit : size.testBit level <;> cases pending <;>
          simp [bit, cons_map_eq_error_iff, ih, low, above, Ne.symm first]

/-- The siblings have roots left over exactly when the roots outnumber the set bits.

The error counts the roots left over. -/
theorem finalizedSiblings_eq_error_extraFinalized_iff {pending : List Root}
    {size level levels extra : Nat} :
    finalizedSiblings pending size level levels = .error (.extraFinalized extra) ↔
      ((List.range levels).filter fun i => size.testBit (level + i)).length < pending.length ∧
        extra = pending.length -
          ((List.range levels).filter fun i => size.testBit (level + i)).length := by
  induction levels generalizing pending level with
  | zero => cases pending <;> simp [finalizedSiblings, eq_comm]
  | succ levels ih =>
    have shifted : (fun i => size.testBit (level + (i + 1))) =
        fun i => size.testBit (level + 1 + i) := funext fun i => by rw [Nat.add_right_comm]; rfl
    rw [length_filter_range_succ, shifted]
    simp only [finalizedSiblings]
    by_cases bit : size.testBit level <;> cases pending <;>
      simp only [bit, ↓reduceIte, Bool.false_eq_true, cons_map_eq_error_iff, ih, reduceCtorEq,
        Except.error.injEq, List.length_cons, List.length_nil, Nat.add_zero, false_iff] <;> omega

/-- The siblings fail only by a missing root or by roots left over. -/
theorem finalizedSiblings_eq_error {pending : List Root} {size level levels : Nat}
    {fault : DepositTreeError}
    (failed : finalizedSiblings pending size level levels = .error fault) :
    (∃ missing, fault = .missingFinalized missing) ∨ ∃ extra, fault = .extraFinalized extra := by
  induction levels generalizing pending level with
  | zero =>
    cases pending <;> simp [finalizedSiblings] at failed
    exact .inr ⟨_, failed.symm⟩
  | succ levels ih =>
    simp only [finalizedSiblings] at failed
    split at failed
    · cases pending with
      | nil => exact .inl ⟨_, (Except.error.inj failed).symm⟩
      | cons => exact ih (cons_map_eq_error_iff.mp failed)
    · exact ih (cons_map_eq_error_iff.mp failed)

end DepositTreeSnapshot

/-- Roots and a count that compute a root have a count below the capacity, and at most 32 roots.

The Phase 0 deposit contract specification sets the depth 32, §Constants. -/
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
    {block : FinalizedExecutionBlock} {snapshot : DepositTreeSnapshot} :
    DepositTreeSnapshot.fromTreeParts finalized count block = .ok snapshot ↔
      ∃ root, DepositTreeSnapshot.calculateRootOf finalized count = .ok root ∧
        snapshot.finalized.data.toList = finalized ∧ snapshot.depositRoot = root ∧
        snapshot.depositCount.toNat = count ∧ snapshot.executionBlockHash = block.hash ∧
        snapshot.executionBlockHeight = block.height := by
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
    {block : FinalizedExecutionBlock} {snapshot : DepositTreeSnapshot}
    (made : DepositTreeSnapshot.fromTreeParts finalized count block = .ok snapshot) :
    snapshot.calculateRoot = .ok snapshot.depositRoot := by
  obtain ⟨root, computed, held, rooted, counted, -, -⟩ :=
    DepositTreeSnapshot.fromTreeParts_eq_ok_iff.mp made
  rw [DepositTreeSnapshot.calculateRoot, held, counted, computed, rooted]

/-- A snapshot computes a root exactly when two conditions hold. -/
theorem DepositTreeSnapshot.calculateRoot_eq_ok_iff {snapshot : DepositTreeSnapshot}
    -- The root that the snapshot may compute.
    {root : Root} :
    -- The root comes out exactly when the facts below hold.
    snapshot.calculateRoot = .ok root ↔
      -- The count of deposits in the snapshot.
      let count := snapshot.depositCount.toNat
      -- The depth of the deposit tree.
      let depth := DEPOSIT_CONTRACT_TREE_DEPTH.toNat
      -- The finalized roots, read from the last.
      let pending := snapshot.finalized.data.toList.reverse
      -- The count is below the number of leaves of the tree.
      count < 2 ^ depth ∧
        -- The finalized roots number the set bits of the count among the levels of the tree.
        pending.length = ((List.range depth).filter count.testBit).length ∧
        -- The root mixes the count, as 32 little-endian bytes, into the climb from the zero leaf.
        (⟨root.toArray⟩ : ByteArray) = mixIn
          ⟨(Cryptography.Merkle.climb (m := Id) (fun _ => DepositMerkleTree.hashPair)
            ⟨0, count⟩ (DepositMerkleTree.zeroNode 0)
            ((List.range depth).map fun i =>
              -- For a set bit, the level takes the next finalized root, counting from the last.
              if count.testBit i then
                pending.getD ((List.range i).filter count.testBit).length
                  (DepositMerkleTree.zeroNode 0)
              -- For a clear bit, it takes the zero subtree of that level.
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

namespace DepositTreeSnapshot

/-- Below the capacity, the root fails exactly as its siblings do. -/
private theorem calculateRootOf_eq_error_iff_of_lt {finalized : List Root} {count : Nat}
    (fits : count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat) {fault : DepositTreeError} :
    calculateRootOf finalized count = .error fault ↔
      finalizedSiblings finalized.reverse count 0 DEPOSIT_CONTRACT_TREE_DEPTH.toNat =
        .error fault := by
  have small : count < 2 ^ 256 :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [calculateRootOf, climbFinalized, bind, Except.bind,
    Nat.not_le.mpr fits, ↓reduceIte]
  -- Below the capacity, mixing in the count never fails.
  have mixes : ∀ top, DepositMerkleTree.mixInCount top count ≠ .error fault := fun top failed => by
    obtain ⟨_, mixed, _⟩ := DepositMerkleTree.mixInCount_eq_ok top small
    rw [mixed] at failed
    cases failed
  cases finalizedSiblings finalized.reverse count 0 DEPOSIT_CONTRACT_TREE_DEPTH.toNat <;>
    simp [pure, Except.pure, mixes]

/-- Computing the root fails on the capacity exactly for a count of at least `2^32`.

The error then carries that count. -/
theorem calculateRootOf_eq_error_countBeyondCapacity_iff {finalized : List Root}
    {count carried : Nat} :
    calculateRootOf finalized count = .error (.countBeyondCapacity carried) ↔
      2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count ∧ carried = count := by
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count
  · simp [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, full, eq_comm]
  · rw [calculateRootOf_eq_error_iff_of_lt (Nat.lt_of_not_le full)]
    simp only [full, false_and, iff_false]
    intro failed
    rcases finalizedSiblings_eq_error failed with ⟨_, wrong⟩ | ⟨_, wrong⟩ <;>
      cases wrong

/-- Computing the root fails only on the capacity, by a missing root, or by roots left over. -/
theorem calculateRootOf_eq_error {finalized : List Root} {count : Nat} {fault : DepositTreeError}
    (failed : calculateRootOf finalized count = .error fault) :
    fault = .countBeyondCapacity count ∨ (∃ missing, fault = .missingFinalized missing) ∨
      ∃ extra, fault = .extraFinalized extra := by
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count
  · simp only [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, full,
      ↓reduceIte, Except.error.injEq] at failed
    exact .inl failed.symm
  · exact .inr (finalizedSiblings_eq_error
      ((calculateRootOf_eq_error_iff_of_lt (Nat.lt_of_not_le full)).mp failed))

/-- Computing the root misses a finalized root exactly at a set bit of a count that fits.

The set bits below that level must number the roots. -/
theorem calculateRootOf_eq_error_missingFinalized_iff {finalized : List Root}
    {count missing : Nat} :
    calculateRootOf finalized count = .error (.missingFinalized missing) ↔
      count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧ missing < DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧
        count.testBit missing = true ∧
          ((List.range missing).filter count.testBit).length = finalized.length := by
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count
  · simp [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, full,
      Nat.not_lt.mpr full]
  · have fits := Nat.lt_of_not_le full
    rw [calculateRootOf_eq_error_iff_of_lt fits,
      finalizedSiblings_eq_error_missingFinalized_iff]
    simp [fits]

/-- Finalized roots are left over exactly when they outnumber the set bits of a count that fits. -/
theorem calculateRootOf_eq_error_extraFinalized_iff {finalized : List Root}
    {count extra : Nat} :
    -- The root fails on extra roots exactly when the three facts below hold.
    calculateRootOf finalized count = .error (.extraFinalized extra) ↔
      -- The count fits the leaves of the tree.
      count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧
        -- The roots outnumber the set bits of the count among the levels of the tree.
        ((List.range DEPOSIT_CONTRACT_TREE_DEPTH.toNat).filter count.testBit).length <
          finalized.length ∧
        -- The error counts the roots left over.
        extra = finalized.length -
          ((List.range DEPOSIT_CONTRACT_TREE_DEPTH.toNat).filter count.testBit).length := by
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count
  · simp [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, full,
      Nat.not_lt.mpr full]
  · have fits := Nat.lt_of_not_le full
    rw [calculateRootOf_eq_error_iff_of_lt fits,
      finalizedSiblings_eq_error_extraFinalized_iff]
    simp [fits]

/-- Finalized roots and a count give a root exactly when the count fits the tree.

The roots must number the set bits of the count among the levels of the tree. -/
theorem exists_calculateRootOf_eq_ok_iff {finalized : List Root} {count : Nat} :
    (∃ root, calculateRootOf finalized count = .ok root) ↔
      count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧
        finalized.length =
          ((List.range DEPOSIT_CONTRACT_TREE_DEPTH.toNat).filter count.testBit).length := by
  by_cases full : 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ≤ count
  · simp [calculateRootOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, full,
      Nat.not_lt.mpr full]
  have fits := Nat.lt_of_not_le full
  have small : count < 2 ^ 256 :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by decide))
  simp only [calculateRootOf, climbFinalized, bind, Except.bind, full,
    ↓reduceIte, fits, true_and]
  cases found : finalizedSiblings finalized.reverse count 0 DEPOSIT_CONTRACT_TREE_DEPTH.toNat with
  | error =>
    simp only [reduceCtorEq, exists_false, false_iff]
    intro counted
    have := (finalizedSiblings_eq_ok_iff (pending := finalized.reverse)
      (size := count) (level := 0) (levels := DEPOSIT_CONTRACT_TREE_DEPTH.toNat)).mpr
      ⟨by simpa using counted, rfl⟩
    simp [found] at this
  | ok =>
    simp only [pure, Except.pure]
    exact ⟨fun _ => by simpa using (finalizedSiblings_eq_ok_iff.mp found).1,
      fun _ => (DepositMerkleTree.mixInCount_eq_ok _ small).imp fun _ made => made.1⟩

/-- A finalized root is missing at some level exactly when the roots are too few.

The count must fit the tree. -/
theorem exists_calculateRootOf_eq_error_missingFinalized_iff {finalized : List Root}
    {count : Nat} :
    (∃ missing, calculateRootOf finalized count = .error (.missingFinalized missing)) ↔
      count < 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat ∧
        finalized.length <
          ((List.range DEPOSIT_CONTRACT_TREE_DEPTH.toNat).filter count.testBit).length := by
  constructor
  · rintro ⟨missing, failed⟩
    obtain ⟨fits, inside, bit, counted⟩ :=
      calculateRootOf_eq_error_missingFinalized_iff.mp failed
    -- The set bit at the missing level counts below the depth, but not below that level.
    have next : ((List.range (missing + 1)).filter count.testBit).length =
        ((List.range missing).filter count.testBit).length + 1 := by
      simp [List.range_succ, List.filter_append, bit]
    have within : ((List.range (missing + 1)).filter count.testBit).length ≤
        ((List.range DEPOSIT_CONTRACT_TREE_DEPTH.toNat).filter count.testBit).length :=
      ((List.range_sublist.mpr inside).filter _).length_le
    exact ⟨fits, by omega⟩
  · rintro ⟨fits, short⟩
    cases computed : calculateRootOf finalized count with
    | ok root =>
      have := (exists_calculateRootOf_eq_ok_iff.mp ⟨root, computed⟩).2
      omega
    | error fault =>
      rcases finalizedSiblings_eq_error
          ((calculateRootOf_eq_error_iff_of_lt fits).mp computed)
        with ⟨missing, rfl⟩ | ⟨extra, rfl⟩
      · exact ⟨missing, rfl⟩
      · have := (calculateRootOf_eq_error_extraFinalized_iff.mp computed).2.1
        omega

end DepositTreeSnapshot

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
