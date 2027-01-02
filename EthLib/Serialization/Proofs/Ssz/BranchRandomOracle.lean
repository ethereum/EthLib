module

public import EthLib.Serialization.Proofs.Ssz.RandomOracle
public import EthLib.Serialization.Proofs.Ssz.Merkle.Branch
public import EthLib.Serialization.Proofs.Ssz.Typed.FieldRoots
public import EthLib.Serialization.Ssz.Typed.Basic
public import EthLib.Cryptography.Proofs.Merkle.QueryBound

/-!
# Proofs: two branches of one root in the random oracle model

This module bounds the probability that an adversary finds two different leaves with one root.

The two leaves sit at one index.

It computes the roots of lists and vectors of 48 bytes.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2, "Oracles".

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.RandomOracle

open EthLib.Base
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Merkle.RandomOracle (Collision experimentWith experimentWith_queryBound
  prEvent_experimentWith_le)

/-- What the adversary outputs: one index, and two leaves with a branch each. -/
structure BranchClaim where
  /-- The index of both leaves among the nodes of their depth. -/
  index : Nat
  /-- The first leaf. -/
  firstLeaf : Vector UInt8 32
  /-- The nodes of the first branch, from the leaf up. -/
  firstBranch : List (Vector UInt8 32)
  /-- The second leaf. -/
  secondLeaf : Vector UInt8 32
  /-- The nodes of the second branch, from the leaf up. -/
  secondBranch : List (Vector UInt8 32)

/-- What the branch experiment reports: the claim and the roots of its two branches. -/
structure BranchOutcome where
  /-- The index, leaves and branches of the adversary. -/
  claim : BranchClaim
  /-- The root that the first branch climbs to, as a node. -/
  firstRoot : Except Err (Vector UInt8 32)
  /-- The root that the second branch climbs to, as a node. -/
  secondRoot : Except Err (Vector UInt8 32)

/-- The extraction for branches, with a node hash in any monad.

It climbs the first `depth` nodes of each branch from its leaf, as the branch check does.

The experiment runs it with the oracle. -/
def extractBranches {m : Type → Type} [Monad m] (hash : ByteArray → m ByteArray) (depth : Nat)
    (claim : BranchClaim) : m BranchOutcome := do
  let firstRoot ← climbBranchM hash claim.index 0 ⟨claim.firstLeaf.toArray⟩
    ((claim.firstBranch.take depth).map fun node => ⟨node.toArray⟩)
  let secondRoot ← climbBranchM hash claim.index 0 ⟨claim.secondLeaf.toArray⟩
    ((claim.secondBranch.take depth).map fun node => ⟨node.toArray⟩)
  return ⟨claim, toChunk firstRoot, toChunk secondRoot⟩

/-- The adversary wins: two different leaves at one index climb to one root.

A win also needs both branches to have `depth` nodes.

The depth is fixed before the run. -/
def BranchWins (depth : Nat) (outcome : BranchOutcome) : Prop :=
  outcome.claim.firstLeaf ≠ outcome.claim.secondLeaf ∧
    outcome.claim.firstBranch.length = depth ∧ outcome.claim.secondBranch.length = depth ∧
    ∃ root, outcome.firstRoot = .ok root ∧ outcome.secondRoot = .ok root

/-- A climb, run against a full answer table, is the climb with that table. -/
theorem evalWithAnswerFn_climbBranchM (f : QueryImpl HashOracle Id) (index level : Nat)
    (node : Bytes) (branch : List Bytes) :
    evalWithAnswerFn f (climbBranchM queryHash index level node branch) =
      (climbBranchM (m := Id) (tableHash f) index level node branch).run := by
  unfold climbBranchM
  rw [Cryptography.Merkle.climb_map_monad (fun _ => combineM queryHash)
    (fun {β} (x : OracleComp HashOracle β) => (evalWithAnswerFn f x : Id β))
    (fun _ => rfl) (fun _ _ => evalWithAnswerFn_bind _ _ _)]
  exact congrArg (fun hash => Cryptography.Merkle.climb hash ⟨level, index >>> level⟩ node branch)
    (by funext _ left right; exact evalWithAnswerFn_combineM f left right)

/-- A replayed climb caches every message it hashes, with the answer of the table.

It needs the table to agree with the cache. -/
theorem cached_of_climbBranchM {cache : HashOracle.QueryCache} {f : QueryImpl HashOracle Id}
    (hf : cache.AgreesWithFn f) {index level : Nat} {node root : Bytes} {branch : List Bytes}
    (hrun : simulateQ cache.toPartialImpl (climbBranchM queryHash index level node branch) =
      some root) :
    ∀ x ∈ branchMessages index level node branch (tableHash f),
      cache x = some (f x) := by
  -- Each level queries its pair, and the levels above climb from the parent of the table.
  have climbed := Cryptography.Merkle.RandomOracle.climbPairs_of_replay
    (impl := cache.toPartialImpl) (hash := fun _ => combineM queryHash)
    (table := fun _ => combineM (m := Id) (tableHash f))
    (P := fun a b => cache (a ++ b) = some (f (a ++ b))) fun _ a b parent hparent => by
      -- The replayed parent is the parent with the table, which agrees with the cache.
      have heval := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hparent
      rw [evalWithAnswerFn_combineM] at heval
      -- This level queried its pair, so the cache holds the answer of the table.
      simp only [combineM] at hparent
      obtain ⟨digest, hdigest⟩ := cached_of_queryHash hparent
      exact ⟨by rw [hdigest, hf hdigest], heval.symm⟩
  intro x hx
  simp only [branchMessages, List.mem_map] at hx
  obtain ⟨pair, hpair, rfl⟩ := hx
  exact climbed branch ⟨level, index >>> level⟩ node hrun pair hpair

/-- A replayed winning branch extraction exposes a collision of the cache.

The search over the two climbs finds it, run with a table that extends the cache. -/
theorem collision_of_extractBranches {depth : Nat} {cache : HashOracle.QueryCache}
    {claim : BranchClaim} {outcome : BranchOutcome}
    (hrun : simulateQ cache.toPartialImpl (extractBranches queryHash depth claim) = some outcome)
    (hwins : BranchWins depth outcome) : Collision cache := by
  -- A table that extends the cache fixes the value of every replayed climb.
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  have hout := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hrun
  simp only [extractBranches, evalWithAnswerFn_bind, evalWithAnswerFn_climbBranchM,
    evalWithAnswerFn_pure] at hout
  subst hout
  obtain ⟨hleaves, hfirst, hsecond, root, hroot₁, hroot₂⟩ := hwins
  dsimp only at hleaves hfirst hsecond hroot₁ hroot₂
  rw [toChunk_ok_iff] at hroot₁ hroot₂
  -- Under the table, the leaves are equal, or the search over the two climbs finds a collision.
  rcases climbBranchM_binding (tableHash f) (by simp [hfirst, hsecond])
      (hroot₁.trans hroot₂.symm) with hsame | hfound
  · exact absurd (Vector.toArray_inj.mp (ByteArray.mk.inj hsame)) hleaves
  · obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hfound
    -- Every leaf and every branch node is a 32-byte vector.
    have widths : ∀ (nodes : List (Vector UInt8 32)),
        ∀ node ∈ nodes.map fun node => (⟨node.toArray⟩ : Bytes), node.size = bytesPerChunk := by
      intro nodes node member
      obtain ⟨vector, -, rfl⟩ := List.mem_map.mp member
      exact vector.size_toArray
    obtain ⟨-, -, hdistinct, hequal⟩ := findBranchCollision_valid_of_width (tableHash f)
      (tableHash_size f) (by simp) (by simp) (widths _) (widths _) hab
    obtain ⟨ha, hb⟩ := findBranchCollision_mem hab
    -- Both climbs were replayed, so the cache gives their messages the answers of the table.
    simp only [extractBranches, simulateQ_bind] at hrun
    obtain ⟨_, hrun₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨_, hrun₂, -⟩ := Option.bind_eq_some_iff.mp hrun
    exact collision_of_cached hdistinct hequal (cached_of_climbBranchM hf hrun₁ a ha)
      (cached_of_climbBranchM hf hrun₂ b hb)

/-- The extraction makes at most `2 * depth` oracle calls, one per climbed node.

It climbs at most `depth` nodes of each branch. -/
theorem extractBranches_queryBound (depth : Nat) (claim : BranchClaim) :
    IsQueryBoundP (extractBranches queryHash depth claim) (fun _ => True) (2 * depth) := by
  -- Each climb takes at most `depth` branch nodes, with one call per node.
  have climbs : ∀ (leaf : Vector UInt8 32) (branch : List (Vector UInt8 32)),
      IsQueryBoundP (climbBranchM queryHash claim.index 0 ⟨leaf.toArray⟩
        ((branch.take depth).map fun node => ⟨node.toArray⟩)) (fun _ => True) depth := fun _ _ =>
    (Cryptography.Merkle.isQueryBoundP_climb (hash := fun _ => combineM queryHash)
      (fun _ left right => combineM_queryBound left right) _ _ _).mono (by simp)
  exact (isQueryBoundP_bind (climbs _ _) fun _ _ =>
    isQueryBoundP_bind (climbs _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- The experiment makes the adversary's oracle calls and at most one call per climbed node.

The extraction climbs at most `depth` nodes of each branch. -/
theorem experimentWith_extractBranches_queryBound (depth : Nat)
    {adversary : OracleComp (unifSpec + HashOracle) BranchClaim} {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    IsQueryBoundP (experimentWith (extractBranches queryHash depth) adversary)
      (fun t => t.isRight = true) (q + 2 * depth) :=
  experimentWith_queryBound hq (extractBranches_queryBound depth)

/-- Two different leaves at one index with one root, at probability at most `Q^2 / (2N)`. -/
theorem prEvent_branchWins_le [SampleableType Hash32] (depth : Nat)
    -- `adversary` is any adversary, and `Q` counts calls to the hash oracle, not its sampling.
    (adversary : OracleComp (unifSpec + HashOracle) BranchClaim) {Q : Nat}
    -- The experiment makes at most `Q` calls to the hash oracle, repeats included.
    (hQ : IsQueryBoundP (experimentWith (extractBranches queryHash depth) adversary)
      (fun t => t.isRight = true) Q) :
    -- The oracle cache starts empty, and the roots are computed with the oracle as the node hash.
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (extractBranches queryHash depth) adversary)).run ∅}[BranchWins depth z.1] ≤
      -- A win, with branches of `depth` nodes, has probability at most `Q^2 / (2N)` (`N` digests).
      (Q : ℝ≥0∞) ^ 2 / (2 * Nat.card Hash32) :=
  -- Each win exposes two different queried inputs with one answer, so the birthday bound applies.
  prEvent_experimentWith_le (extractBranches queryHash depth) (BranchWins depth)
    collision_of_extractBranches adversary hQ

/-- The same bound for 32 uniform bytes per answer: probability at most `Q^2 / (2 * 2^256)`. -/
theorem prEvent_branchWins_le_two_pow (depth : Nat)
    (adversary : OracleComp (unifSpec + HashOracle) BranchClaim) {Q : Nat}
    (hQ : IsQueryBoundP (experimentWith (extractBranches queryHash depth) adversary)
      (fun t => t.isRight = true) Q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (extractBranches queryHash depth) adversary)).run ∅}[BranchWins depth z.1] ≤
      (Q : ℝ≥0∞) ^ 2 / (2 * 2 ^ 256) := by
  have bound := prEvent_branchWins_le depth adversary hQ
  rw [Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

/-- The same bound with the adversary's oracle calls `q` counted alone.

A win has probability at most `(q + 2 * depth)^2 / (2 * 2^256)`. -/
theorem prEvent_branchWins_le_of_adversary (depth : Nat)
    (adversary : OracleComp (unifSpec + HashOracle) BranchClaim) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (extractBranches queryHash depth) adversary)).run ∅}[BranchWins depth z.1] ≤
      ((q + 2 * depth : Nat) : ℝ≥0∞) ^ 2 / (2 * 2 ^ 256) :=
  prEvent_branchWins_le_two_pow depth adversary
    (experimentWith_extractBranches_queryBound depth hq)

/-- With SHA-256 in the identity monad, the extraction climbs as the branch check does. -/
theorem extractBranches_sha256 (depth : Nat) (claim : BranchClaim) :
    (extractBranches (m := Id) Cryptography.Hash.Sha256.hash depth claim).run =
      ⟨claim, toChunk (climbBranch claim.index 0 ⟨claim.firstLeaf.toArray⟩
          ((claim.firstBranch.take depth).map fun node => ⟨node.toArray⟩)),
        toChunk (climbBranch claim.index 0 ⟨claim.secondLeaf.toArray⟩
          ((claim.secondBranch.take depth).map fun node => ⟨node.toArray⟩))⟩ :=
  rfl

/-- With SHA-256 as the node hash, a win is two valid branches of two different leaves.

The two branches have one depth, one index and one root.

The roots of the outcome are then computed with SHA-256, not with the oracle.

The step from SHA-256 to the oracle is the idealisation of the model, not a theorem. -/
theorem branchWins_sha256_iff {depth : Nat} {claim : BranchClaim} :
    BranchWins depth (extractBranches (m := Id) Cryptography.Hash.Sha256.hash depth claim).run ↔
      claim.firstLeaf ≠ claim.secondLeaf ∧ ∃ root,
        isValidMerkleBranch claim.firstLeaf claim.firstBranch depth claim.index root = true ∧
        isValidMerkleBranch claim.secondLeaf claim.secondBranch depth claim.index root = true := by
  rw [extractBranches_sha256]
  simp only [BranchWins, isValidMerkleBranch_eq_true_iff, toChunk_ok_iff]
  -- A branch of `depth` nodes keeps all of them, so the extraction climbs the whole branch.
  constructor
  · rintro ⟨differ, firstCount, secondCount, root, firstClimbed, secondClimbed⟩
    rw [List.take_of_length_le firstCount.le] at firstClimbed
    rw [List.take_of_length_le secondCount.le] at secondClimbed
    exact ⟨differ, root, ⟨firstCount, firstClimbed⟩, secondCount, secondClimbed⟩
  · rintro ⟨differ, root, ⟨firstCount, firstClimbed⟩, secondCount, secondClimbed⟩
    refine ⟨differ, firstCount, secondCount, root, ?_, ?_⟩
    · rw [List.take_of_length_le firstCount.le]
      exact firstClimbed
    · rw [List.take_of_length_le secondCount.le]
      exact secondClimbed

/-- The claim of two normalized branches at a generalized index.

Each branch keeps its last nodes, one per level on the path from the index to the root. -/
def normalizedClaim (gindex : Nat) (firstLeaf : Vector UInt8 32)
    (firstBranch : List (Vector UInt8 32)) (secondLeaf : Vector UInt8 32)
    (secondBranch : List (Vector UInt8 32)) : BranchClaim :=
  ⟨gindex % 2 ^ Nat.log2 gindex, firstLeaf,
    firstBranch.drop (firstBranch.length - Nat.log2 gindex), secondLeaf,
    secondBranch.drop (secondBranch.length - Nat.log2 gindex)⟩

/-- Two different leaves whose normalized branches pass at one index and one root win. -/
theorem branchWins_of_isValidNormalizedMerkleBranch {gindex : Nat}
    -- The generalized index is at least 2, so it is not the root.
    (named : 2 ≤ gindex)
    -- `firstLeaf`, `secondLeaf` and `root` are 32-byte nodes, and the two branches are node lists.
    {firstLeaf secondLeaf root : Vector UInt8 32}
    {firstBranch secondBranch : List (Vector UInt8 32)}
    -- The two leaves differ.
    (differ : firstLeaf ≠ secondLeaf)
    -- The normalized branch of the first leaf passes at `gindex` against `root`.
    (first : isValidNormalizedMerkleBranch firstLeaf firstBranch gindex root = .ok true)
    -- The normalized branch of the second leaf passes at `gindex` against `root`.
    (second : isValidNormalizedMerkleBranch secondLeaf secondBranch gindex root = .ok true) :
    -- The normalized claim wins at the depth of the index, with roots computed with SHA-256.
    BranchWins (Nat.log2 gindex) (extractBranches (m := Id) Cryptography.Hash.Sha256.hash
      (Nat.log2 gindex)
      (normalizedClaim gindex firstLeaf firstBranch secondLeaf secondBranch)).run :=
  branchWins_sha256_iff.mpr ⟨differ, root,
    isValidMerkleBranch_of_isValidNormalizedMerkleBranch named first,
    isValidMerkleBranch_of_isValidNormalizedMerkleBranch named second⟩

/-- The root of 48 bytes, the size of a commitment or a public key, makes one oracle call. -/
theorem hashTreeRootM_bytes48_queryBound (bytes : Vector UInt8 48) :
    IsQueryBoundP (hashTreeRootM (Hasher.ofHash queryHash) (SszType.desc (Vector UInt8 48))
      (SszType.toValue bytes)).run (fun _ => True) 1 :=
  hashTreeRootAtM_queryBound _ _ _ (by decide +kernel)

/-- A replayed root of 48 bytes caches its message, and is the answer of the table to it. -/
theorem cached_of_hashTreeRootM_bytes48 {cache : HashOracle.QueryCache}
    -- `f` is a full answer table for the hash oracle.
    {f : QueryImpl HashOracle Id}
    -- The table agrees with the cache on every cached query.
    (hf : cache.AgreesWithFn f)
    -- `bytes` are the 48 bytes, and `root` is the result of their root.
    {bytes : Vector UInt8 48}
    {root : Except Err Bytes}
    -- Replayed on the cache, with the oracle as the hash, the root of `bytes` gives `root`.
    (hrun : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (SszType.desc (Vector UInt8 48)) (SszType.toValue bytes)).run = some root) :
    -- The cache holds the bytes padded with 16 zero bytes, with the answer of the table.
    cache ⟨bytes.toArray ++ Array.replicate 16 0⟩ =
        some (f ⟨bytes.toArray ++ Array.replicate 16 0⟩) ∧
      -- The result is the answer of the table to that message, as a node.
      root = .ok (tableHash f ⟨bytes.toArray ++ Array.replicate 16 0⟩) := by
  have heval := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hrun
  rw [hashTreeRootM_bytes48] at hrun heval
  simp only [Hasher.ofHash, evalWithAnswerFn_bind, evalWithAnswerFn_queryHash,
    evalWithAnswerFn_pure] at heval
  simp only [Hasher.ofHash, simulateQ_bind] at hrun
  obtain ⟨_, hquery, -⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨digest, hdigest⟩ := cached_of_queryHash hquery
  exact ⟨by rw [hdigest, hf hdigest], heval.symm⟩

/-- The elements of a sequence of 48-byte vectors are rooted with one hash each, and never fail. -/
private theorem mapM_hashTreeRootAtM_bytes48 {m : Type → Type} [Monad m] [LawfulMonad m]
    (hasher : Hasher m) (list : List (Vector UInt8 48)) :
    (list.mapM fun bytes => hashTreeRootAtM hasher 1 (.byteVector 48)
      (SszType.toValue bytes)).run =
      Except.ok <$> list.mapM fun bytes => hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩ := by
  induction list with
  | nil => simp
  | cons bytes rest ih =>
    have root : (hashTreeRootAtM hasher 1 (.byteVector 48) (SszType.toValue bytes)).run =
        (do return .ok (← hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩)) :=
      hashTreeRootM_bytes48 hasher bytes
    simp only [List.mapM_cons, ExceptT.run_bind, root, ih, bind_assoc, pure_bind, map_bind,
      bind_map_left, map_pure, ExceptT.run_pure]

/-- The root of a list of 48-byte vectors is the tree over their roots, with the count mixed in. -/
theorem hashTreeRootM_bytes48List {m : Type → Type} [Monad m] [LawfulMonad m]
    -- The hasher runs in any lawful monad, `limit` limits the list, and `vectors` are its elements.
    (hasher : Hasher m) (limit : Nat) (vectors : List (Vector UInt8 48)) :
    -- The root of the list of vectors is the program below.
    (hashTreeRootM hasher (.list (SszType.desc (Vector UInt8 48)) limit)
        (.seq (vectors.map SszType.toValue))).run =
      -- A list with more vectors than its limit fails.
      if limit < vectors.length then pure (.error (.overLimit limit vectors.length)) else
        -- Otherwise the count of vectors is turned into a 32-byte length word.
        match lengthWord vectors.length with
        -- A count with no length word fails before any hash.
        | .error fault => pure (.error fault)
        -- A count with the length word `word` goes on with the three steps below.
        | .ok word => do
          -- Each vector is rooted with one hash, of its 48 bytes and 16 zero bytes.
          let roots ← vectors.mapM fun bytes =>
            hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩
          -- The roots are the leaves of a tree with room for `limit` leaves.
          let root ← subtreeAtM hasher roots.toArray (depthFor limit) 0
          -- The result is the hash of that tree's root and the length word.
          return .ok (← mixInM hasher root word) := by
  show (hashTreeRootAtM hasher 2 (.list (.byteVector 48) limit)
    (.seq (vectors.map SszType.toValue))).run = _
  have lift : ∀ {α : Type} (x : Except Err α),
      (liftM x : ExceptT Err m α) = ExceptT.mk (pure x) := fun _ => rfl
  by_cases over : limit < vectors.length
  · simp only [hashTreeRootAtM, merkleLayout, List.length_map, gt_iff_lt, over, ↓reduceIte]
    rw [lift]
    simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind]
    rfl
  · simp only [over, ↓reduceIte]
    cases made : lengthWord vectors.length with
    | error fault =>
      have refused : merkleLayout (.list (.byteVector 48) limit)
          (.seq (vectors.map SszType.toValue)) = .error fault := by
        simp [merkleLayout, over, made, bind, Except.bind]
      simp only [hashTreeRootAtM, refused]
      rw [lift]
      simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind]
    | ok word =>
    have layout : sequenceLayout (.byteVector 48) (vectors.map SszType.toValue) (some limit)
        (some word) =
      .ok (.nesting ((vectors.map SszType.toValue).map fun value => some (.byteVector 48, value))
        (some limit) (some word)) := rfl
    have laid : merkleLayout (.list (.byteVector 48) limit) (.seq (vectors.map SszType.toValue))
        = .ok (.nesting ((vectors.map SszType.toValue).map fun value =>
          some (.byteVector 48, value)) (some limit) (some word)) := by
      simp only [merkleLayout, List.length_map, gt_iff_lt, over, ↓reduceIte, made]
      exact layout
    rw [hashTreeRootAtM_succ]
    simp only [laid]
    rw [lift]
    simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind]
    simp only [layoutChunksAtM, layoutChunksWithM, MerkleLayout.nesting, Option.getD_none,
      Leaves.count, List.length_map, List.drop_zero, Nat.sub_zero, merkleizeBoundedUncheckedM]
    rw [List.take_of_length_le (by simp)]
    simp only [List.mapM_map, Function.comp_def, ExceptT.run_bind, mapM_hashTreeRootAtM_bytes48,
      bind_map_left, bind_assoc, pure_bind, ExceptT.run_pure]
    -- The rest of the root reads the count of the roots only, which is the count of the vectors.
    refine mapM_bind_congr_length _ vectors fun roots count => ?_
    simp only [List.size_toArray, count, over, ↓reduceIte, ExceptT.run_lift, bind_map_left,
      bind_pure_comp]

/-- The root of a vector of 48-byte vectors is the tree over their roots. -/
theorem hashTreeRootM_bytes48Vector {m : Type → Type} [Monad m] [LawfulMonad m]
    -- The hasher, over any lawful monad, the length and the sequence of 48-byte vectors are any.
    (hasher : Hasher m) {length : Nat} {vectors : List (Vector UInt8 48)}
    -- The sequence has the length of the vector.
    (count : vectors.length = length) :
    -- The root of the sequence as that vector is the tree over its roots, with no count mixed in.
    (hashTreeRootM hasher (.vector (SszType.desc (Vector UInt8 48)) length)
        (.seq (vectors.map SszType.toValue))).run = (do
      -- Each vector is rooted with one hash.
      let roots ← vectors.mapM fun bytes => hasher.hash ⟨bytes.toArray ++ Array.replicate 16 0⟩
      -- The width of the tree is the least power of two at least the length.
      return .ok (← subtreeAtM hasher roots.toArray (depthFor length) 0)) := by
  subst count
  show (hashTreeRootAtM hasher 2 (.vector (.byteVector 48) vectors.length)
    (.seq (vectors.map SszType.toValue))).run = _
  have lift : ∀ {α : Type} (x : Except Err α),
      (liftM x : ExceptT Err m α) = ExceptT.mk (pure x) := fun _ => rfl
  have layout : sequenceLayout (.byteVector 48) (vectors.map SszType.toValue)
      (some vectors.length) = .ok (.nesting ((vectors.map SszType.toValue).map fun value =>
        some (.byteVector 48, value)) (some vectors.length)) := rfl
  rw [hashTreeRootAtM_succ]
  simp only [merkleLayout, List.length_map, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, layout]
  rw [lift]
  simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind]
  simp only [layoutChunksAtM, layoutChunksWithM, MerkleLayout.nesting, Option.getD_none,
    Leaves.count, List.length_map, List.drop_zero, Nat.sub_zero, merkleizeBoundedUncheckedM]
  rw [List.take_of_length_le (by simp)]
  simp only [List.mapM_map, Function.comp_def, ExceptT.run_bind, mapM_hashTreeRootAtM_bytes48,
    bind_map_left, bind_assoc, pure_bind, ExceptT.run_pure]
  refine mapM_bind_congr_length _ vectors fun roots count => ?_
  simp only [List.size_toArray, count, Nat.lt_irrefl, ↓reduceIte, ExceptT.run_lift,
    bind_map_left, bind_pure_comp]

/-- A sequence of 48-byte vectors takes one hash per position and per inner node of its tree.

A list takes one more for its length. -/
private theorem hashBound_bytes48Sequence (positions : Nat) :
    (Desc.list (SszType.desc (Vector UInt8 48)) positions).hashBound =
        some (boundedCalls positions + positions * 1 + 1) ∧
      (Desc.vector (SszType.desc (Vector UInt8 48)) positions).hashBound =
        some (boundedCalls positions + positions * 1) := by
  have own : (SszType.desc (Vector UInt8 48)).hashBound = some 1 := by decide +kernel
  constructor <;> rw [Desc.hashBound] <;>
    simp only [show (SszType.desc (Vector UInt8 48)).isBasic = false from rfl, own] <;> rfl

/-- The root of a list of 48-byte vectors makes at most `limit + width` oracle calls.

The tree of the list has `width` leaves, the least power of two at least `limit`.

It makes one call per vector, at most one per inner node of the tree, and one for the count.

So the count grows with the limit, not with the vectors that the list holds. -/
theorem hashTreeRootM_bytes48List_queryBound (limit : Nat) (vectors : List (Vector UInt8 48)) :
    IsQueryBoundP (hashTreeRootM (Hasher.ofHash queryHash)
      (.list (SszType.desc (Vector UInt8 48)) limit) (.seq (vectors.map SszType.toValue))).run
      (fun _ => True) (limit + 2 ^ depthFor limit) :=
  (hashTreeRootAtM_queryBound _ _ _ (hashBound_bytes48Sequence limit).1).mono (by
    have tree := Nat.one_le_two_pow (n := depthFor limit)
    simp only [boundedCalls]
    omega)

/-- The root of a vector of 48-byte vectors makes one call per vector and per inner node at most. -/
theorem hashTreeRootM_bytes48Vector_queryBound (length : Nat) (vectors : List (Vector UInt8 48)) :
    IsQueryBoundP (hashTreeRootM (Hasher.ofHash queryHash)
      (.vector (SszType.desc (Vector UInt8 48)) length) (.seq (vectors.map SszType.toValue))).run
      -- Its tree has as many leaves as the least power of two at least `length`.
      (fun _ => True) (length + 2 ^ depthFor length - 1) :=
  -- The bound of the type covers every sequence: one of another length is refused before any call.
  (hashTreeRootAtM_queryBound _ _ _ (hashBound_bytes48Sequence length).2).mono (by
    have tree := Nat.one_le_two_pow (n := depthFor length)
    simp only [boundedCalls]
    omega)

/-- Two sequences of 48-byte vectors with one replayed root are equal, or the cache collides. -/
private theorem collision_or_eq_of_subtreeAtM_bytes48 {cache : HashOracle.QueryCache}
    -- `depth` is the depth of both trees, and `first` and `second` are lists of 48-byte vectors.
    {depth : Nat} {first second : List (Vector UInt8 48)}
    -- The two sequences have one length.
    (sameLength : first.length = second.length)
    -- That length is at most `2 ^ depth`, the width of the trees.
    (fits : first.length ≤ 2 ^ depth)
    -- `firstRoots` and `secondRoots` hold the roots of the vectors, and `node` is the common root.
    {firstRoots secondRoots : List Bytes} {node : Bytes}
    -- Replayed on the cache, the 16-byte-padded vectors of `first` hash to the list `firstRoots`.
    (hfirstRoots : simulateQ cache.toPartialImpl (first.mapM fun bytes =>
      (Hasher.ofHash queryHash).hash ⟨bytes.toArray ++ Array.replicate 16 0⟩) =
        some firstRoots)
    -- Replayed on the cache, the tree of depth `depth` over `firstRoots` has the root `node`.
    (hfirst : simulateQ cache.toPartialImpl
      (subtreeAtM (Hasher.ofHash queryHash) firstRoots.toArray depth 0) = some node)
    -- Replayed on the cache, the 16-byte-padded vectors of `second` hash to the list `secondRoots`.
    (hsecondRoots : simulateQ cache.toPartialImpl (second.mapM fun bytes =>
      (Hasher.ofHash queryHash).hash ⟨bytes.toArray ++ Array.replicate 16 0⟩) =
        some secondRoots)
    -- Replayed on the cache, the tree of depth `depth` over `secondRoots` has the root `node`.
    (hsecond : simulateQ cache.toPartialImpl
      (subtreeAtM (Hasher.ofHash queryHash) secondRoots.toArray depth 0) = some node) :
    -- The cache has a collision, or the two sequences are equal.
    Collision cache ∨ first = second := by
  -- A table that extends the cache fixes the value of every replayed computation.
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  -- Each digest is the replayed root of one vector, so the lemma of one vector applies to it.
  have elements : ∀ {list : List (Vector UInt8 48)} {roots : List Bytes},
      simulateQ cache.toPartialImpl (list.mapM fun bytes =>
        (Hasher.ofHash queryHash).hash ⟨bytes.toArray ++ Array.replicate 16 0⟩) =
          some roots →
      roots = list.map (fun bytes => tableHash f ⟨bytes.toArray ++ Array.replicate 16 0⟩) ∧
        ∀ bytes ∈ list, cache ⟨bytes.toArray ++ Array.replicate 16 0⟩ =
          some (f ⟨bytes.toArray ++ Array.replicate 16 0⟩) := by
    intro list
    induction list with
    | nil =>
      intro roots hroots
      simp only [List.mapM_nil, simulateQ_pure] at hroots
      cases hroots
      simp
    | cons bytes rest ih =>
      intro roots hroots
      rw [List.mapM_cons, simulateQ_bind] at hroots
      obtain ⟨digest, hdigest, hroots⟩ := Option.bind_eq_some_iff.mp hroots
      rw [simulateQ_bind] at hroots
      obtain ⟨others, hothers, hroots⟩ := Option.bind_eq_some_iff.mp hroots
      simp only [simulateQ_pure] at hroots
      cases hroots
      simp only [Hasher.ofHash] at hdigest
      have hroot : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
          (SszType.desc (Vector UInt8 48)) (SszType.toValue bytes)).run =
            some (.ok digest) := by
        rw [hashTreeRootM_bytes48]
        simp only [Hasher.ofHash, simulateQ_bind, simulateQ_pure, hdigest]
        rfl
      obtain ⟨cachedRoot, rooted⟩ := cached_of_hashTreeRootM_bytes48 hf hroot
      obtain ⟨rfl, cached⟩ := ih hothers
      refine ⟨by rw [Except.ok.inj rooted]; rfl, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact cachedRoot
      · exact cached other member
  obtain ⟨rfl, firstElements⟩ := elements hfirstRoots
  obtain ⟨rfl, secondElements⟩ := elements hsecondRoots
  -- Each tree is the perfect tree over the roots, and its replay caches all its messages.
  have rooted : ∀ {roots : Array Bytes}, simulateQ cache.toPartialImpl
      (subtreeAtM (Hasher.ofHash queryHash) roots depth 0) = some node →
      (CommitmentTree.perfect depth fun i => padded zeroChunk roots (0 + i)).root
        (tableHash f) = node := fun hnode => by
    rw [CommitmentTree.perfect_subtreeAtM, ← evalWithAnswerFn_subtreeAtM]
    exact cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hnode
  -- Every leaf of both trees is a digest of the table, so both trees are complete.
  have complete : ∀ list : List (Vector UInt8 48),
      (CommitmentTree.perfect depth fun i => padded zeroChunk
        (list.map fun bytes =>
          tableHash f ⟨bytes.toArray ++ Array.replicate 16 0⟩).toArray (0 + i)).Complete :=
    fun list => CommitmentTree.perfect_complete _ _ fun _ _ =>
      padded_size _ (fun chunk member => by
        obtain ⟨bytes, -, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp member)
        exact (f _).size_toArray) _
  -- One root of two perfect trees of one depth: equal leaves, or a collision inside the trees.
  rcases CommitmentTree.binding _ _ (complete first) (complete second)
      (CommitmentTree.perfect_shape _ _ _) ((rooted hfirst).trans (rooted hsecond).symm)
      (tableHash_size f) with same | ⟨a, ha, b, hb, hab, hequal⟩
  · -- Equal leaves give a position where the vectors differ and their digests agree.
    have leaves := CommitmentTree.perfect_injective _ same
    have read : ∀ (list : List (Vector UInt8 48)) (i : Nat) (inside : i < list.length),
        padded zeroChunk (list.map fun bytes =>
          tableHash f ⟨bytes.toArray ++ Array.replicate 16 0⟩).toArray (0 + i) =
          tableHash f ⟨list[i].toArray ++ Array.replicate 16 0⟩ := by
      intro list i inside
      simp [padded, inside]
    by_cases equal : ∀ i (inFirst : i < first.length) (inSecond : i < second.length),
        first[i] = second[i]
    · exact .inr (List.ext_getElem sameLength equal)
    · simp only [not_forall] at equal
      obtain ⟨i, inFirst, inSecond, unequal⟩ := equal
      have digest := (read first i inFirst).symm.trans
        ((leaves i (Nat.lt_of_lt_of_le inFirst fits)).trans (read second i inSecond))
      exact .inl (collision_of_cached (fun same => unequal (Vector.toArray_inj.mp
        (Array.append_inj (ByteArray.mk.inj same) (by simp)).1)) digest
        (firstElements _ (by simp)) (secondElements _ (by simp)))
  · exact .inl (collision_of_cached hab hequal (cached_of_subtreeAtM hf hfirst a ha)
      (cached_of_subtreeAtM hf hsecond b hb))

/-- Two different lists of 48-byte vectors with one root under the oracle expose a collision. -/
theorem collision_of_hashTreeRootM_bytes48List {cache : HashOracle.QueryCache} {limit : Nat}
    -- The limit is below `2^256`, so that the count mixed into the root is exact.
    (fits : limit < 2 ^ 256)
    -- `first` and `second` are two lists of 48-byte vectors.
    {first second : List (Vector UInt8 48)}
    -- The two lists differ.
    (differ : first ≠ second)
    -- `root` is the common root of the two lists.
    {root : Bytes}
    -- Replayed on the cache, the root of `first` as a list of limit `limit` is `root`.
    (hfirst : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (.list (SszType.desc (Vector UInt8 48)) limit) (.seq (first.map SszType.toValue))).run =
        some (.ok root))
    -- Replayed on the cache, the root of `second` as a list of limit `limit` is `root`.
    (hsecond : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (.list (SszType.desc (Vector UInt8 48)) limit) (.seq (second.map SszType.toValue))).run =
        some (.ok root)) :
    -- The cache has a collision.
    Collision cache := by
  rw [hashTreeRootM_bytes48List] at hfirst hsecond
  by_cases firstOver : limit < first.length
  · simp [firstOver] at hfirst
  by_cases secondOver : limit < second.length
  · simp [secondOver] at hsecond
  -- Both counts are within a limit below 2^256, so both have their length words.
  rw [lengthWord_of_lt (by omega)] at hfirst
  rw [lengthWord_of_lt (by omega)] at hsecond
  simp only [firstOver, secondOver, ↓reduceIte, simulateQ_bind, simulateQ_pure] at hfirst hsecond
  obtain ⟨firstRoots, hfirstRoots, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨firstNode, hfirstNode, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨firstMixed, hfirstMixed, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨secondRoots, hsecondRoots, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨secondNode, hsecondNode, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨secondMixed, hsecondMixed, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  simp only [mixInM, Hasher.ofHash, combineM] at hfirstMixed hsecondMixed
  -- Two different mixed messages with one root already collide.
  refine (collision_or_eq_of_queryHash hfirstMixed hsecondMixed (congrArg ByteArray.data
    (Except.ok.inj (Option.some.inj (hfirst.trans hsecond.symm))))).elim id fun sameMix => ?_
  -- One mixed message: one node of the trees, and one count, since counts fit the word.
  rw [ByteArray.data_append, ByteArray.data_append] at sameMix
  obtain ⟨sameNode, sameWord⟩ := Array.append_inj' sameMix (by simp [uintBytes_size])
  obtain rfl : firstNode = secondNode := ByteArray.ext sameNode
  have sameLength : first.length = second.length :=
    uintBytes_injective (width := bytesPerChunk) (by simp [bytesPerChunk]; omega)
      (by simp [bytesPerChunk]; omega) (ByteArray.ext sameWord)
  exact (collision_or_eq_of_subtreeAtM_bytes48 sameLength
    (Nat.le_trans (by omega) (le_two_pow_depthFor limit)) hfirstRoots hfirstNode hsecondRoots
    hsecondNode).elim id fun same => absurd same differ

/-- Two vectors of 48-byte vectors with one replayed root are equal, or the cache collides. -/
theorem collision_or_eq_of_hashTreeRootM_bytes48Vector {cache : HashOracle.QueryCache}
    -- `length` is any vector length, and `first` and `second` are lists of 48-byte vectors.
    {length : Nat} {first second : List (Vector UInt8 48)}
    -- The first sequence has the length of the vector.
    (firstCount : first.length = length)
    -- The second sequence has the length of the vector.
    (secondCount : second.length = length)
    -- `root` is the common result of the two roots.
    {root : Except Err Bytes}
    -- Replayed on the cache, the root of `first` as a vector of length `length` gives `root`.
    (hfirst : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (.vector (SszType.desc (Vector UInt8 48)) length) (.seq (first.map SszType.toValue))).run =
        some root)
    -- Replayed on the cache, the root of `second` as a vector of length `length` gives `root`.
    (hsecond : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (.vector (SszType.desc (Vector UInt8 48)) length) (.seq (second.map SszType.toValue))).run =
        some root) :
    -- The cache has a collision, or the two sequences are equal.
    Collision cache ∨ first = second := by
  rw [hashTreeRootM_bytes48Vector _ firstCount] at hfirst
  rw [hashTreeRootM_bytes48Vector _ secondCount] at hsecond
  simp only [simulateQ_bind, simulateQ_pure] at hfirst hsecond
  obtain ⟨firstRoots, hfirstRoots, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨firstNode, hfirstNode, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨secondRoots, hsecondRoots, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨secondNode, hsecondNode, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain rfl : firstNode = secondNode :=
    Except.ok.inj (Option.some.inj (hfirst.trans hsecond.symm))
  exact collision_or_eq_of_subtreeAtM_bytes48 (firstCount.trans secondCount.symm)
    (firstCount ▸ le_two_pow_depthFor length) hfirstRoots hfirstNode hsecondRoots hsecondNode

end EthLib.Serialization.Ssz.RandomOracle
