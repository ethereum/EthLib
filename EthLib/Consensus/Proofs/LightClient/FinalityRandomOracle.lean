module

public import EthLib.Consensus.LightClient.Sync
public import EthLib.Serialization.Proofs.Ssz.BranchRandomOracle
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.LightClient.Authenticate

/-!
# Proofs: two finalized headers of one state root in the random oracle model

An update proves its finalized header by a branch against the attested state root.

The generalized index of the branches is fixed before the run.

The adversary wins with two different headers, if both branches pass the check at that index.

Every hash of the experiment is an oracle call.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2, "Oracles".

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal
open Cryptography.Merkle.RandomOracle (Collision experimentWith experimentWith_queryBound
  prEvent_experimentWith_le)

variable {preset : Preset}

/-- What the adversary outputs: one state root, and two finalized headers with a branch each.

Each header comes with the flag that the check reads: zero is its leaf when set.

The game does not tie a flag to its header, which only helps the adversary. -/
structure FinalityClaim where
  /-- The state root that both branches must reach. -/
  root : Root
  /-- The first finalized header. -/
  first : BeaconBlockHeader
  /-- The flag of the first header: when set, its leaf is zero. -/
  firstEmpty : Bool
  /-- The nodes of the branch of the first header, from its leaf up. -/
  firstBranch : List Bytes32
  /-- The second finalized header. -/
  second : BeaconBlockHeader
  /-- The flag of the second header: when set, its leaf is zero. -/
  secondEmpty : Bool
  /-- The nodes of the branch of the second header, from its leaf up. -/
  secondBranch : List Bytes32

/-- What the finality experiment reports: the claim, and the climbs of both branches.

The climbs are absent when the index names no node, or a leaf cannot be read. -/
structure FinalityOutcome where
  /-- The state root, the two headers and their branches. -/
  claim : FinalityClaim
  /-- The subtree index, the two leaves, the climbed nodes and their roots. -/
  climbs : Option BranchOutcome

/-- The leaf of a finalized header as the finality check reads it, with a node hash in any monad.

It is zero bytes for the empty light client header, and the root of the header otherwise. -/
def finalizedLeafM {m : Type → Type} [Monad m] (hash : ByteArray → m ByteArray) (empty : Bool)
    (header : BeaconBlockHeader) : m (Except Err Bytes) :=
  if empty then pure (.ok ⟨ZERO_HASH.toArray⟩)
  else (hashTreeRootM (Hasher.ofHash hash) (SszType.desc BeaconBlockHeader)
    (SszType.toValue header)).run

/-- The extraction for finalized headers, with a node hash in any monad.

It reads both leaves, then climbs the last nodes of each branch, as many as the depth.

The depth is the base-2 logarithm of the index, as in the check of a normalized branch. -/
def extractFinality {m : Type → Type} [Monad m] (hash : ByteArray → m ByteArray)
    (gindex : Nat) (claim : FinalityClaim) : m FinalityOutcome := do
  let firstRoot ← finalizedLeafM hash claim.firstEmpty claim.first
  let secondRoot ← finalizedLeafM hash claim.secondEmpty claim.second
  let climbs ← (match getSubtreeIndex gindex, firstRoot >>= toChunk, secondRoot >>= toChunk with
    | .ok index, .ok firstLeaf, .ok secondLeaf => do
      let climbs ← extractBranches hash (Nat.log2 gindex)
        { index
          firstLeaf
          firstBranch := claim.firstBranch.drop (claim.firstBranch.length - Nat.log2 gindex)
          secondLeaf
          secondBranch := claim.secondBranch.drop (claim.secondBranch.length - Nat.log2 gindex) }
      pure (some climbs)
    | _, _, _ => pure none)
  return { claim, climbs }

/-- The adversary wins: two different headers whose branches climb to the claimed state root.

Each branch needs at least as many nodes as the depth, and zero nodes in front of that many.

The two leaves must differ, unless neither light client header is the empty one. -/
def FinalityWins (gindex : Nat) (outcome : FinalityOutcome) : Prop :=
  outcome.claim.first ≠ outcome.claim.second ∧
    Nat.log2 gindex ≤ outcome.claim.firstBranch.length ∧
    Nat.log2 gindex ≤ outcome.claim.secondBranch.length ∧
    (∀ node ∈ outcome.claim.firstBranch.take
      (outcome.claim.firstBranch.length - Nat.log2 gindex), node = Vector.replicate 32 0) ∧
    (∀ node ∈ outcome.claim.secondBranch.take
      (outcome.claim.secondBranch.length - Nat.log2 gindex), node = Vector.replicate 32 0) ∧
    ∃ climbs, outcome.climbs = some climbs ∧
      (climbs.claim.firstLeaf ≠ climbs.claim.secondLeaf ∨
        outcome.claim.firstEmpty = false ∧ outcome.claim.secondEmpty = false) ∧
      climbs.firstRoot = .ok outcome.claim.root ∧ climbs.secondRoot = .ok outcome.claim.root

/-- The root of a beacon block header is seven hashes, for a hash in any lawful monad.

The Phase 0 beacon chain specification makes the slot and the proposer index 8 bytes, §Types.
-/
theorem hashTreeRootM_beaconBlockHeader {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : ByteArray → m ByteArray) (header : BeaconBlockHeader) :
    -- Run with that hash, the root of the header is the computation below.
    (hashTreeRootM (Hasher.ofHash hash) (SszType.desc BeaconBlockHeader)
      (SszType.toValue header)).run = (do
      -- The slot and the proposer index are their 8 bytes and 24 zero bytes, and share one hash.
      let indices ← hash (uintBytes 8 header.slot.toNat ++ ⟨Array.replicate 24 0⟩ ++
        (uintBytes 8 header.proposerIndex.toNat ++ ⟨Array.replicate 24 0⟩))
      -- The parent and state roots share one hash.
      let roots ← hash ⟨header.parentRoot.toArray ++ header.stateRoot.toArray⟩
      -- A first join hashes those two digests into the left half.
      let left ← hash (indices ++ roots)
      -- The body root takes one hash with a zero node.
      let body ← hash (⟨header.bodyRoot.toArray⟩ ++ zeroChunk)
      -- One hash joins two zero nodes.
      let zero ← hash (zeroChunk ++ zeroChunk)
      -- A second join hashes those two digests into the right half.
      let right ← hash (body ++ zero)
      -- A third join hashes the two halves into the root, so three hashes join the other four.
      let root ← hash (left ++ right)
      -- The run gives that root.
      return .ok root) := by
  -- The roots of the five fields, each stated for its SSZ shape.
  have slot : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.uint 8)
      (.uint header.slot.toNat)).run = _ :=
    hashTreeRootM_uint64 (Hasher.ofHash hash) header.slot
  have proposer : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.uint 8)
      (.uint header.proposerIndex.toNat)).run = _ :=
    hashTreeRootM_uint64 (Hasher.ofHash hash) header.proposerIndex
  have parent : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 32)
      (.bytes ⟨header.parentRoot.toArray⟩)).run = _ :=
    hashTreeRootM_bytes32 (Hasher.ofHash hash) header.parentRoot
  have state : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 32)
      (.bytes ⟨header.stateRoot.toArray⟩)).run = _ :=
    hashTreeRootM_bytes32 (Hasher.ofHash hash) header.stateRoot
  have body : (hashTreeRootAtM (Hasher.ofHash hash) 1 (.byteVector 32)
      (.bytes ⟨header.bodyRoot.toArray⟩)).run = _ :=
    hashTreeRootM_bytes32 (Hasher.ofHash hash) header.bodyRoot
  show (hashTreeRootAtM (Hasher.ofHash hash) 2 (.container ["slot", "proposer_index",
    "parent_root", "state_root", "body_root"] [.uint 8, .uint 8, .byteVector 32, .byteVector 32,
    .byteVector 32]) (.seq [.uint header.slot.toNat, .uint header.proposerIndex.toNat,
      .bytes ⟨header.parentRoot.toArray⟩, .bytes ⟨header.stateRoot.toArray⟩,
      .bytes ⟨header.bodyRoot.toArray⟩])).run = _
  unfold hashTreeRootAtM
  simp only [merkleLayout, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, liftM_pure, pure_bind, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, MerkleLayout.nesting, layoutChunksWithM, Leaves.count,
    Option.getD_none, List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero,
    List.mapM_cons, List.mapM_nil]
  simp only [ExceptT.run_bind, ExceptT.run_pure, bind_assoc, slot, proposer, parent, state, body,
    pure_bind]
  simp only [merkleizeBoundedUncheckedM, List.size_toArray, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.lt_irrefl, ↓reduceIte, ExceptT.run_lift,
    show depthFor 5 = 3 by simp [depthFor, Nat.ceilDiv]]
  simp [subtreeAtM, combineM, padded, Hasher.ofHash, zeroRootM]
  rfl

/-- Two equal replayed roots of beacon headers come from equal headers, or the cache collides.

The chase runs from the root down, since two hashes with one answer have one message or collide. -/
private theorem collision_or_eq_of_hashTreeRootM_beaconBlockHeader
    {cache : HashOracle.QueryCache} {first second : BeaconBlockHeader} {root : Except Err Bytes}
    (hfirst : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (SszType.desc BeaconBlockHeader) (SszType.toValue first)).run = some root)
    (hsecond : simulateQ cache.toPartialImpl (hashTreeRootM (Hasher.ofHash queryHash)
      (SszType.desc BeaconBlockHeader) (SszType.toValue second)).run = some root) :
    Collision cache ∨ first = second := by
  obtain ⟨slot₁, proposer₁, parent₁, state₁, body₁⟩ := first
  obtain ⟨slot₂, proposer₂, parent₂, state₂, body₂⟩ := second
  rw [hashTreeRootM_beaconBlockHeader] at hfirst hsecond
  simp only [simulateQ_bind, simulateQ_pure] at hfirst hsecond
  obtain ⟨indices₁, hindices₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨roots₁, hroots₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨left₁, hleft₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨bodyRoot₁, hbody₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨zero₁, -, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨right₁, hright₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨top₁, htop₁, hfirst⟩ := Option.bind_eq_some_iff.mp hfirst
  obtain ⟨indices₂, hindices₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨roots₂, hroots₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨left₂, hleft₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨bodyRoot₂, hbody₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨zero₂, -, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨right₂, hright₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  obtain ⟨top₂, htop₂, hsecond⟩ := Option.bind_eq_some_iff.mp hsecond
  -- Each step: one answer of two hashes gives one message, or a collision of the cache.
  refine (collision_or_eq_of_queryHash htop₁ htop₂ (congrArg ByteArray.data
    (Except.ok.inj (Option.some.inj (hfirst.trans hsecond.symm))))).elim .inl fun top => ?_
  -- A message is two nodes joined, so its array is the arrays of the two joined.
  simp only [ByteArray.data_append] at top
  obtain ⟨sameLeft, sameRight⟩ := Array.append_inj top
    ((size_of_queryHash hleft₁).trans (size_of_queryHash hleft₂).symm)
  refine (collision_or_eq_of_queryHash hleft₁ hleft₂ sameLeft).elim .inl fun left => ?_
  simp only [ByteArray.data_append] at left
  obtain ⟨sameIndices, sameRoots⟩ := Array.append_inj left
    ((size_of_queryHash hindices₁).trans (size_of_queryHash hindices₂).symm)
  refine (collision_or_eq_of_queryHash hindices₁ hindices₂ sameIndices).elim .inl
    fun indices => ?_
  refine (collision_or_eq_of_queryHash hroots₁ hroots₂ sameRoots).elim .inl fun roots => ?_
  refine (collision_or_eq_of_queryHash hright₁ hright₂ sameRight).elim .inl fun right => ?_
  simp only [ByteArray.data_append] at right
  obtain ⟨sameBody, -⟩ := Array.append_inj right
    ((size_of_queryHash hbody₁).trans (size_of_queryHash hbody₂).symm)
  refine (collision_or_eq_of_queryHash hbody₁ hbody₂ sameBody).elim .inl fun body => ?_
  -- No step collides, so every field of the two headers is equal.
  refine .inr ?_
  simp only [ByteArray.data_append] at indices body
  obtain ⟨sameSlot, sameProposer⟩ := Array.append_inj indices (by simp [uintBytes_size])
  obtain ⟨sameParent, sameState⟩ := Array.append_inj roots (by simp)
  have slots := uintBytes_injective (by simpa using slot₁.toNat_lt)
    (by simpa using slot₂.toNat_lt) (ByteArray.ext ((Array.append_left_inj _).mp sameSlot))
  have proposers := uintBytes_injective (by simpa using proposer₁.toNat_lt)
    (by simpa using proposer₂.toNat_lt) (ByteArray.ext ((Array.append_left_inj _).mp sameProposer))
  simp only [BeaconBlockHeader.mk.injEq]
  exact ⟨UInt64.toNat_inj.mp slots, UInt64.toNat_inj.mp proposers,
    Vector.toArray_inj.mp sameParent, Vector.toArray_inj.mp sameState,
    Vector.toArray_inj.mp ((Array.append_left_inj _).mp body)⟩

/-- A replayed winning finality extraction exposes a collision of the cache.

Two different leaves that climb to one state root give the collision of the two climbs.

One leaf for two different headers comes from two roots, which collide below that leaf. -/
theorem collision_of_extractFinality {gindex : Nat} {cache : HashOracle.QueryCache}
    {claim : FinalityClaim} {outcome : FinalityOutcome}
    (hrun : simulateQ cache.toPartialImpl (extractFinality queryHash gindex claim) =
      some outcome)
    (hwins : FinalityWins gindex outcome) : Collision cache := by
  -- A table that extends the cache fixes the value of every replayed computation.
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  simp only [extractFinality, simulateQ_bind] at hrun
  obtain ⟨firstRoot, hfirst, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨secondRoot, hsecond, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨climbs, hclimbs, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  simp only [simulateQ_pure] at hrun
  cases hrun
  obtain ⟨differ, firstLong, secondLong, -, -, climbed, present, leaves, firstClimbed,
    secondClimbed⟩ := hwins
  dsimp only at differ firstLong secondLong present leaves firstClimbed secondClimbed
  subst present
  split at hclimbs
  · rename_i index firstLeaf secondLeaf _ hfirstLeaf hsecondLeaf
    simp only [simulateQ_bind, simulateQ_pure] at hclimbs
    obtain ⟨_, hbranches, hclimbs⟩ := Option.bind_eq_some_iff.mp hclimbs
    cases hclimbs
    -- The replayed climbs start from the two leaves that the extraction read.
    have hout := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hbranches
    simp only [extractBranches, evalWithAnswerFn_bind, evalWithAnswerFn_climbBranchM,
      evalWithAnswerFn_pure] at hout
    subst hout
    by_cases sameLeaf : firstLeaf = secondLeaf
    · -- One leaf, so neither light client header is empty, and the leaf roots both headers.
      subst sameLeaf
      obtain ⟨firstLater, secondLater⟩ := leaves.resolve_left (not_not.mpr rfl)
      rw [eq_ok_of_bind_toChunk hfirstLeaf] at hfirst
      rw [eq_ok_of_bind_toChunk hsecondLeaf] at hsecond
      unfold finalizedLeafM at hfirst hsecond
      simp only [firstLater, secondLater, Bool.false_eq_true, ↓reduceIte] at hfirst hsecond
      exact (collision_or_eq_of_hashTreeRootM_beaconBlockHeader hfirst hsecond).elim id
        fun same => absurd same differ
    · -- Two different leaves climb to one state root, so the climbs collide.
      exact collision_of_extractBranches hbranches ⟨sameLeaf, by simp; omega, by simp; omega, _,
        firstClimbed, secondClimbed⟩
  · simp only [simulateQ_pure] at hclimbs
    cases hclimbs

/-- The leaf of a finalized header makes at most seven oracle calls, and none when empty. -/
private theorem finalizedLeafM_queryBound (empty : Bool) (header : BeaconBlockHeader) :
    IsQueryBoundP (finalizedLeafM queryHash empty header) (fun _ => True) 7 := by
  unfold finalizedLeafM
  split
  · exact isQueryBoundP_pure _ _ _
  · rw [hashTreeRootM_beaconBlockHeader]
    simp [queryHash]

/-- The extraction makes at most `14 + 2 * depth` oracle calls, where `depth` is that of the index.

Each leaf takes at most seven calls, and each climb one call per climbed node.

The count grows with the depth of the index alone. -/
theorem extractFinality_queryBound (gindex : Nat) (claim : FinalityClaim) :
    IsQueryBoundP (extractFinality queryHash gindex claim) (fun _ => True)
      (14 + 2 * Nat.log2 gindex) := by
  unfold extractFinality
  refine (isQueryBoundP_bind (finalizedLeafM_queryBound _ _) fun _ _ =>
    isQueryBoundP_bind (finalizedLeafM_queryBound _ _) fun _ _ =>
      isQueryBoundP_bind (n := 2 * Nat.log2 gindex) (m := 0) ?_
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  split
  · exact (isQueryBoundP_bind (extractBranches_queryBound _ _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)
  · exact isQueryBoundP_pure _ _ _

/-- The experiment makes at most `q + 14 + 2 * depth` oracle calls.

It needs the adversary to make at most `q` oracle calls. -/
theorem experimentWith_extractFinality_queryBound (gindex : Nat)
    {adversary : OracleComp (unifSpec + HashOracle) FinalityClaim} {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    IsQueryBoundP (experimentWith (extractFinality queryHash gindex) adversary)
      (fun t => t.isRight = true) (q + 14 + 2 * Nat.log2 gindex) :=
  (experimentWith_queryBound hq (extractFinality_queryBound gindex)).mono (by omega)

/-- An adversary that outputs two finalized headers wins with probability at most `Q^2 / N`. -/
theorem prEvent_finalityWins_le [SampleableType Hash32] (gindex : Nat)
    -- An adversary that outputs a finality claim.
    (adversary : OracleComp (unifSpec + HashOracle) FinalityClaim) {Q : Nat}
    -- `Q` bounds the oracle calls of the whole experiment, repeats included.
    (hQ : IsQueryBoundP (experimentWith (extractFinality queryHash gindex) adversary)
      (fun t => t.isRight = true) Q) :
    -- The oracle cache starts empty, and the adversary's private sampling is not counted.
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (extractFinality queryHash gindex) adversary)).run ∅}[
        -- The event is that the adversary wins, in the sense of the finality game.
        FinalityWins gindex z.1] ≤
      -- Its probability is at most `Q^2 / N`, where `N` counts the digests.
      Q * ((Q : ℝ≥0∞) / Nat.card Hash32) :=
  -- Each win exposes two different queried inputs with one answer, so the birthday bound applies.
  prEvent_experimentWith_le (extractFinality queryHash gindex) (FinalityWins gindex)
    collision_of_extractFinality adversary hQ

/-- The same bound for an adversary of `q` oracle calls and 32 uniform bytes per answer.

The Altair, Electra and Gloas light client sync protocols set the finalized root, §Constants.

It is node 105, 169 or 735, at depth 6, 7 or 9. -/
theorem prEvent_finalityWins_le_of_adversary
    -- Any index, where the finalized root has depth 6 before Electra, 7 from Electra, 9 from Gloas.
    (gindex : Nat)
    -- An adversary that outputs a finality claim.
    (adversary : OracleComp (unifSpec + HashOracle) FinalityClaim) {q : Nat}
    -- The adversary makes at most `q` oracle calls, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and each answer is 32 uniform bytes.
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (extractFinality queryHash gindex) adversary)).run ∅}[
        -- A win has probability at most `(q + 14 + 2 * depth)^2 / 2^256`.
        FinalityWins gindex z.1] ≤
      -- Here the depth is log2(gindex).
      (q + 14 + 2 * Nat.log2 gindex : Nat) *
        (((q + 14 + 2 * Nat.log2 gindex : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_finalityWins_le gindex adversary
    (experimentWith_extractFinality_queryBound gindex hq)
  rw [Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

/-- With SHA-256, the extraction reads each leaf and the index as the finality check does. -/
theorem extractFinality_sha256 (gindex : Nat) (claim : FinalityClaim) :
    -- With SHA-256, the extraction keeps the claim and gives the outcome below.
    (extractFinality (m := Id) Cryptography.Hash.Sha256.hash gindex claim).run =
      { claim
        -- It reads the subtree index of `gindex`, as the finality check does.
        climbs :=
          match getSubtreeIndex gindex,
              -- The first leaf is zero bytes for the empty header, and its root otherwise.
              (if claim.firstEmpty then .ok ZERO_HASH else SszType.hashTreeRoot claim.first),
              -- The second leaf is read the same way.
              (if claim.secondEmpty then .ok ZERO_HASH else SszType.hashTreeRoot claim.second) with
          -- When all three read, it climbs the last log2(gindex) nodes of each branch.
          | .ok index, .ok firstLeaf, .ok secondLeaf =>
            some (extractBranches (m := Id) Cryptography.Hash.Sha256.hash (Nat.log2 gindex)
              { index
                firstLeaf
                firstBranch :=
                  claim.firstBranch.drop (claim.firstBranch.length - Nat.log2 gindex)
                secondLeaf
                secondBranch :=
                  claim.secondBranch.drop (claim.secondBranch.length - Nat.log2 gindex) }).run
          -- Otherwise it gives nothing.
          | _, _, _ => none } := by
  have read : ∀ (empty : Bool) (header : BeaconBlockHeader),
      (finalizedLeafM (m := Id) Cryptography.Hash.Sha256.hash empty header).run >>= toChunk =
        if empty then .ok ZERO_HASH else SszType.hashTreeRoot header := by
    intro empty header
    unfold finalizedLeafM
    split
    · show toChunk ⟨ZERO_HASH.toArray⟩ = .ok ZERO_HASH
      exact toChunk_ok_iff.mpr rfl
    · simp only [ofHash_sha256, SszType.hashTreeRoot_eq]
      rfl
  simp only [extractFinality, ← read]
  rfl

/-- With SHA-256 as the node hash, a win is two different headers whose branches are accepted. -/
theorem finalityWins_sha256_iff {gindex : Nat} {claim : FinalityClaim} :
    -- With SHA-256 as the node hash, a win means the following.
    FinalityWins gindex
        (extractFinality (m := Id) Cryptography.Hash.Sha256.hash gindex claim).run ↔
      -- The two headers differ.
      claim.first ≠ claim.second ∧
      -- The first leaf is zero bytes for the empty header, and the root of the header otherwise.
      ∃ firstLeaf secondLeaf,
        (if claim.firstEmpty then .ok ZERO_HASH else SszType.hashTreeRoot claim.first) =
          .ok firstLeaf ∧
        -- The second leaf is read the same way.
        (if claim.secondEmpty then .ok ZERO_HASH else SszType.hashTreeRoot claim.second) =
          .ok secondLeaf ∧
        -- The two leaves differ, unless neither light client header is the empty one.
        (firstLeaf ≠ secondLeaf ∨ claim.firstEmpty = false ∧ claim.secondEmpty = false) ∧
        -- The first branch proves the first leaf at the index against the state root.
        isValidNormalizedMerkleBranch firstLeaf claim.firstBranch gindex claim.root = .ok true ∧
        -- The second branch proves the second leaf there.
        isValidNormalizedMerkleBranch secondLeaf claim.secondBranch gindex claim.root =
          .ok true := by
  rw [extractFinality_sha256]
  simp only [FinalityWins]
  refine and_congr_right fun _ => ?_
  -- The climbs keep every node after the front, since that rest has at most the depth.
  have whole : ∀ branch : List Bytes32,
      (branch.drop (branch.length - Nat.log2 gindex)).take (Nat.log2 gindex) =
        branch.drop (branch.length - Nat.log2 gindex) :=
    fun _ => List.take_of_length_le (by simp only [List.length_drop]; omega)
  have long : ∀ length : Nat, length - (length - Nat.log2 gindex) = Nat.log2 gindex ↔
      Nat.log2 gindex ≤ length := fun _ => by omega
  generalize (if claim.firstEmpty then (.ok ZERO_HASH : Except Err Bytes32)
    else SszType.hashTreeRoot claim.first) = first
  generalize (if claim.secondEmpty then (.ok ZERO_HASH : Except Err Bytes32)
    else SszType.hashTreeRoot claim.second) = second
  by_cases zero : gindex = 0
  · subst zero
    simp [getSubtreeIndex, gindexDepth, isValidNormalizedMerkleBranch, bind, Except.bind]
  · have depthIs : gindexDepth gindex = .ok (Nat.log2 gindex) := by
      simp [gindexDepth]
      omega
    cases first <;> cases second <;>
      simp [getSubtreeIndex, depthIs, isValidNormalizedMerkleBranch, bind, Except.bind, pure,
        Except.pure, extractBranches_sha256, whole, isValidMerkleBranch_eq_true_iff,
        toChunk_ok_iff, long]
    exact ⟨fun ⟨a, b, c, d, e, g, h⟩ => ⟨e, ⟨c, a, g⟩, d, b, h⟩,
      fun ⟨e, ⟨c, a, g⟩, d, b, h⟩ => ⟨a, b, c, d, e, g, h⟩⟩

/-- Two updates with one attested state root and slot, and different finalized headers, win. -/
theorem finalityWins_of_validateFinality {fork : Fork} {config : Config}
    -- Two updates of one fork.
    {first second : LightClientUpdate preset fork}
    -- The first update passes the finality check.
    (firstAccepted : validateFinality config first = .ok ())
    -- The second update passes the finality check.
    (secondAccepted : validateFinality config second = .ok ())
    -- The first update proves finality.
    (firstFinality : first.isFinalityUpdate = true)
    -- The second update proves finality.
    (secondFinality : second.isFinalityUpdate = true)
    -- Their attested headers have one state root.
    (sameRoot : first.attestedHeader.beacon.stateRoot = second.attestedHeader.beacon.stateRoot)
    -- Their attested headers have one slot.
    (sameSlot : first.attestedHeader.beacon.slot = second.attestedHeader.beacon.slot)
    -- Their finalized beacon headers differ.
    (differ : first.finalizedHeader.beacon ≠ second.finalizedHeader.beacon)
    -- The root of the first finalized header is not zero bytes, the leaf of the empty header.
    (firstNonzero : SszType.hashTreeRoot first.finalizedHeader.beacon ≠ .ok ZERO_HASH)
    -- The root of the second finalized header is not zero bytes.
    (secondNonzero : SszType.hashTreeRoot second.finalizedHeader.beacon ≠ .ok ZERO_HASH) :
    -- The index of the finalized root at that slot is `gindex`.
    ∃ gindex, finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
        first.attestedHeader.beacon.slot = .ok gindex ∧
      -- With SHA-256 as the node hash, the claim of the two updates wins at that index.
      FinalityWins gindex (extractFinality (m := Id) Cryptography.Hash.Sha256.hash gindex
        { root := first.attestedHeader.beacon.stateRoot
          first := first.finalizedHeader.beacon
          firstEmpty := sameSszValue first.finalizedHeader (LightClientHeader.empty preset fork)
          firstBranch := first.finalityBranch.toList
          second := second.finalizedHeader.beacon
          secondEmpty := sameSszValue second.finalizedHeader (LightClientHeader.empty preset fork)
          secondBranch := second.finalityBranch.toList }).run := by
  obtain ⟨gindex, firstLeaf, indexed, firstRead, firstValid⟩ :=
    validateFinality_proves firstAccepted firstFinality
  obtain ⟨other, secondLeaf, otherIndexed, secondRead, secondValid⟩ :=
    validateFinality_proves secondAccepted secondFinality
  rw [← sameSlot, indexed, Except.ok.injEq] at otherIndexed
  subst otherIndexed
  rw [← sameRoot] at secondValid
  refine ⟨gindex, indexed, finalityWins_sha256_iff.mpr ⟨differ, firstLeaf, secondLeaf, ?_, ?_, ?_,
    firstValid, secondValid⟩⟩
  · rcases firstRead with ⟨empty, rfl⟩ | ⟨later, rooted⟩
    · simp [empty]
    · simp [later, rooted]
  · rcases secondRead with ⟨empty, rfl⟩ | ⟨later, rooted⟩
    · simp [empty]
    · simp [later, rooted]
  -- One leaf with an empty header needs a zero root, or the two empty headers.
  rcases firstRead with ⟨firstEmpty, rfl⟩ | ⟨firstLater, firstRooted⟩ <;>
    rcases secondRead with ⟨secondEmpty, rfl⟩ | ⟨secondLater, secondRooted⟩
  · exact absurd ((LightClientHeader.beacon_eq_of_sameSszValue firstEmpty).trans
      (LightClientHeader.beacon_eq_of_sameSszValue secondEmpty).symm) differ
  · exact .inl fun same => secondNonzero (same ▸ secondRooted)
  · exact .inl fun same => firstNonzero (same.symm ▸ firstRooted)
  · exact .inr ⟨firstLater, secondLater⟩

end EthLib.Consensus
