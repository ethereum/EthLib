module

public import EthLib.Base.Hash32
public import EthLib.Serialization.Proofs.Ssz.Codec.Binding
public import EthLib.Serialization.Proofs.Ssz.HashBound
import EthLib.Serialization.Proofs.Ssz.Codec.RootHasher
public import EthLib.Cryptography.Proofs.Merkle.RandomOracle.Collision
public import EthLib.Cryptography.Proofs.ExceptTAnswers
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Proofs: the SSZ root in the random oracle model

The node hash of SSZ is modelled as one random oracle with 32-byte answers.

This module bounds the probability of two different values of one type with one root.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2.

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.RandomOracle

open EthLib.Base
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography (evalWithAnswerFn_exceptT_bind evalWithAnswerFn_exceptT_pure
  evalWithAnswerFn_exceptT_throw evalWithAnswerFn_exceptT_lift evalWithAnswerFn_exceptT_liftExcept
  evalWithAnswerFn_exceptT_mapM)
open EthLib.Cryptography.Merkle.RandomOracle (Collision experimentWith prEvent_experimentWith_le
  experimentWith_queryBound)

/-- The node hash as one oracle from byte strings to 32-byte digests. -/
abbrev HashOracle : OracleSpec ByteArray := ByteArray →ₒ Hash32

/-- One call to the node hash oracle, with its digest as bytes. -/
def queryHash (x : ByteArray) : OracleComp HashOracle ByteArray := do
  let digest ← liftM (HashOracle.query x)
  return ⟨digest.toArray⟩

/-- The hasher of the oracle: every hash and every zero root is computed with oracle calls. -/
def oracleHasher : Hasher (OracleComp HashOracle) :=
  Hasher.ofHash queryHash

/-- The root and the hash inputs of an expanded computation, with each node hashed again. -/
def rehash : CommitmentTree → OracleComp HashOracle (Bytes × List Bytes)
  | .leaf node => pure (node, [])
  | .fork left right => do
    let (leftRoot, leftMessages) ← rehash left
    let (rightRoot, rightMessages) ← rehash right
    let parent ← combineM queryHash leftRoot rightRoot
    return (parent, (leftRoot ++ rightRoot) :: (leftMessages ++ rightMessages))

/-- What the experiment reports: the two values and their roots under the oracle. -/
structure Outcome where
  /-- The first value of the adversary. -/
  first : Value
  /-- The second value of the adversary. -/
  second : Value
  /-- The root of the first value under the oracle. -/
  firstRoot : Except Err Bytes
  /-- The root of the second value under the oracle. -/
  secondRoot : Except Err Bytes

/-- The part of the experiment after the adversary, which only calls the oracle.

It computes both roots, then hashes every node of both expanded computations again. -/
def extract (shape : Desc) (first second : Value) : OracleComp HashOracle Outcome := do
  let firstRoot ← (hashTreeRootM oracleHasher shape first).run
  let secondRoot ← (hashTreeRootM oracleHasher shape second).run
  match valueTree shape first, valueTree shape second with
  | .ok firstTree, .ok secondTree => do
    let _ ← rehash firstTree
    let _ ← rehash secondTree
  | _, _ => pure ()
  return { first, second, firstRoot, secondRoot }

/-- The experiment: the adversary picks two values of the type, then the extraction runs. -/
def experiment (shape : Desc) (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) :
    OracleComp (unifSpec + HashOracle) Outcome :=
  experimentWith (fun pair => extract shape pair.1 pair.2) adversary

/-- The adversary wins: two different values that fit one well-formed type have one root.

Every variable-size count must fit the 256-bit word mixed into its root. -/
def Wins (shape : Desc) (outcome : Outcome) : Prop :=
  shape.wellFormed = .ok () ∧ Fits shape outcome.first ∧ Fits shape outcome.second ∧
    CommitmentSized shape outcome.first ∧ CommitmentSized shape outcome.second ∧
    outcome.first ≠ outcome.second ∧
    ∃ root, outcome.firstRoot = .ok root ∧ outcome.secondRoot = .ok root

/-- The node hash that a full answer table gives, with its digests as bytes. -/
def tableHash (f : QueryImpl HashOracle Id) (x : ByteArray) : ByteArray :=
  ⟨(f x).toArray⟩

/-- Every digest of a full answer table is 32 bytes. -/
theorem tableHash_size (f : QueryImpl HashOracle Id) (x : ByteArray) : (tableHash f x).size = 32 :=
  (f x).size_toArray

/-- The answers of SHA-256, as a full table of the oracle. -/
def sha256Answers : QueryImpl HashOracle Id where
  toFun x := ⟨(Cryptography.Hash.Sha256.hash x).data, Cryptography.Hash.Sha256.hash_size x⟩

/-- The node hash of the SHA-256 table is SHA-256. -/
theorem tableHash_sha256Answers : tableHash sha256Answers = Cryptography.Hash.Sha256.hash :=
  funext fun _ => rfl

/-- One query, run against a full answer table, is the table's digest as bytes. -/
theorem evalWithAnswerFn_queryHash (f : QueryImpl HashOracle Id) (x : ByteArray) :
    evalWithAnswerFn f (queryHash x) = tableHash f x := by
  simp [queryHash, tableHash]

/-- A parent fold, run against a full answer table, is the fold with that table. -/
theorem evalWithAnswerFn_combineM (f : QueryImpl HashOracle Id) (left right : Bytes) :
    evalWithAnswerFn f (combineM queryHash left right) =
      (combineM (m := Id) (tableHash f) left right).run := by
  simp [combineM, evalWithAnswerFn_queryHash]
  rfl

/-- A zero root, run against a full answer table, is the zero root with that table. -/
theorem evalWithAnswerFn_zeroRootM (f : QueryImpl HashOracle Id) (depth : Nat) :
    evalWithAnswerFn f (zeroRootM (combineM queryHash) zeroChunk depth) =
      (zeroRootM (m := Id) (combineM (tableHash f)) zeroChunk depth).run := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    simp only [zeroRootM, evalWithAnswerFn_bind, ih, evalWithAnswerFn_combineM]
    rfl

/-- A perfect subtree, run against a full answer table, is the subtree with that table. -/
theorem evalWithAnswerFn_subtreeAtM (f : QueryImpl HashOracle Id) (chunks : Array Bytes)
    (depth start : Nat) :
    evalWithAnswerFn f (subtreeAtM oracleHasher chunks depth start) =
      (subtreeAtM (Hasher.ofHash (m := Id) (tableHash f)) chunks depth start).run := by
  induction depth generalizing start with
  | zero =>
    unfold subtreeAtM
    split
    · exact evalWithAnswerFn_zeroRootM f 0
    · rfl
  | succ depth ih =>
    unfold subtreeAtM
    split
    · exact evalWithAnswerFn_zeroRootM f _
    · simp only [oracleHasher, Hasher.ofHash] at ih
      simp only [evalWithAnswerFn_bind, ih, oracleHasher, Hasher.ofHash, evalWithAnswerFn_combineM]
      rfl

/-- A progressive spine, run against a full answer table, is the spine with that table. -/
theorem evalWithAnswerFn_merkleizeProgressiveUncheckedM (f : QueryImpl HashOracle Id)
    (chunks : List Bytes) (level : Nat) :
    evalWithAnswerFn f (merkleizeProgressiveUncheckedM oracleHasher chunks level) =
      (merkleizeProgressiveUncheckedM (Hasher.ofHash (m := Id) (tableHash f)) chunks
        level).run := by
  rw [merkleizeProgressiveUncheckedM_unfold oracleHasher chunks level,
    merkleizeProgressiveUncheckedM_unfold (Hasher.ofHash (m := Id) (tableHash f)) chunks level]
  split
  · rfl
  · rename_i hempty
    have hlen : (chunks.drop (4 ^ level)).length < chunks.length := by
      have : 0 < 4 ^ level := Nat.pos_of_neZero (4 ^ level)
      have : 0 < chunks.length := by
        cases chunks with
        | nil => simp at hempty
        | cons _ _ => simp
      simp only [List.length_drop]
      omega
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_subtreeAtM,
      evalWithAnswerFn_merkleizeProgressiveUncheckedM f (chunks.drop (4 ^ level)) (level + 1)]
    simp only [oracleHasher, Hasher.ofHash, evalWithAnswerFn_combineM]
    rfl
termination_by chunks.length

/-- A bounded tree, run against a full answer table, is the tree with that table. -/
theorem evalWithAnswerFn_merkleizeBoundedUncheckedM (f : QueryImpl HashOracle Id)
    (chunks : Array Bytes) (limit : Option Nat) :
    evalWithAnswerFn f (merkleizeBoundedUncheckedM oracleHasher chunks limit).run =
      (merkleizeBoundedUncheckedM (Hasher.ofHash (m := Id) (tableHash f)) chunks limit).run := by
  cases limit with
  | none =>
    simp only [merkleizeBoundedUncheckedM, evalWithAnswerFn_exceptT_lift,
      evalWithAnswerFn_subtreeAtM]
    rfl
  | some capacity =>
    simp only [merkleizeBoundedUncheckedM]
    split
    · rfl
    · simp only [evalWithAnswerFn_exceptT_lift, evalWithAnswerFn_subtreeAtM]
      rfl

/-- The leaves of a layout, run against a full answer table, are the leaves with that table.

The nested roots must run to the nested roots with the table. -/
theorem evalWithAnswerFn_layoutChunksAtM (f : QueryImpl HashOracle Id) (budget : Nat)
    (hroot : ∀ shape value,
      evalWithAnswerFn f (hashTreeRootAtM oracleHasher budget shape value).run =
        (hashTreeRootAtM (Hasher.ofHash (m := Id) (tableHash f)) budget shape value).run)
    (layout : MerkleLayout) (start : Nat) (stop : Option Nat) :
    evalWithAnswerFn f (layoutChunksAtM oracleHasher budget layout start stop).run =
      (layoutChunksAtM (Hasher.ofHash (m := Id) (tableHash f)) budget layout start stop).run := by
  rw [layoutChunksAtM_id_eq]
  simp only [layoutChunksAtM, layoutChunksWithM]
  cases layout.leaves with
  | packed chunks => rfl
  | nested values =>
    simp only [evalWithAnswerFn_exceptT_bind, evalWithAnswerFn_exceptT_mapM,
      evalWithAnswerFn_exceptT_pure]
    show Except.bind _ _ = Except.bind _ _
    congr 2
    funext slot
    rcases slot with _ | ⟨shape, value⟩
    · rfl
    · exact hroot shape value

/-- The root with a budget, run against a full answer table, is the root with that table. -/
theorem evalWithAnswerFn_hashTreeRootAtM (f : QueryImpl HashOracle Id) (budget : Nat)
    (shape : Desc) (value : Value) :
    evalWithAnswerFn f (hashTreeRootAtM oracleHasher budget shape value).run =
      (hashTreeRootAtM (Hasher.ofHash (m := Id) (tableHash f)) budget shape value).run := by
  induction budget generalizing shape value with
  | zero =>
    rw [hashTreeRootAtM_id_zero]
    simp only [hashTreeRootAtM]
    exact evalWithAnswerFn_exceptT_throw f _
  | succ budget ih =>
    rw [hashTreeRootAtM_id_succ]
    simp only [hashTreeRootAtM_succ, evalWithAnswerFn_exceptT_bind,
      evalWithAnswerFn_exceptT_liftExcept, evalWithAnswerFn_layoutChunksAtM f budget ih]
    show Except.bind _ _ = Except.bind _ _
    congr 1
    funext layout
    show Except.bind _ _ = Except.bind _ _
    congr 1
    funext chunks
    cases layout.limit <;> cases layout.mixin <;>
      simp only [evalWithAnswerFn_exceptT_bind, evalWithAnswerFn_exceptT_lift,
        evalWithAnswerFn_exceptT_pure, evalWithAnswerFn_merkleizeProgressiveUncheckedM,
        evalWithAnswerFn_merkleizeBoundedUncheckedM] <;>
      simp only [mixInM, oracleHasher, Hasher.ofHash, evalWithAnswerFn_combineM] <;>
      rfl

/-- The root under the oracle, run against a full answer table, is the root with that table. -/
theorem evalWithAnswerFn_hashTreeRootM (f : QueryImpl HashOracle Id) (shape : Desc)
    (value : Value) :
    evalWithAnswerFn f (hashTreeRootM oracleHasher shape value).run =
      (hashTreeRootM (Hasher.ofHash (m := Id) (tableHash f)) shape value).run :=
  evalWithAnswerFn_hashTreeRootAtM f shape.nesting shape value

/-- The rehash of a computation, run against a full answer table, gives its root and inputs. -/
theorem evalWithAnswerFn_rehash (f : QueryImpl HashOracle Id) (tree : CommitmentTree) :
    evalWithAnswerFn f (rehash tree) = (tree.root (tableHash f), tree.messages (tableHash f)) := by
  induction tree with
  | leaf node => rfl
  | fork left right ihLeft ihRight =>
    simp only [rehash, evalWithAnswerFn_bind, ihLeft, ihRight, evalWithAnswerFn_combineM,
      evalWithAnswerFn_pure, CommitmentTree.root, CommitmentTree.messages]

/-- A replayed query caches its input. -/
theorem cached_of_queryHash {cache : HashOracle.QueryCache} {x digest : ByteArray}
    (hrun : simulateQ cache.toPartialImpl (queryHash x) = some digest) :
    ∃ answer, cache x = some answer := by
  simp only [queryHash, simulateQ_bind, simulateQ_spec_query,
    QueryCache.toPartialImpl_apply] at hrun
  obtain ⟨answer, hanswer, -⟩ := Option.bind_eq_some_iff.mp hrun
  exact ⟨answer, hanswer⟩

/-- The answer of a replayed query is 32 bytes. -/
theorem size_of_queryHash {cache : HashOracle.QueryCache} {x digest : ByteArray}
    (hrun : simulateQ cache.toPartialImpl (queryHash x) = some digest) :
    digest.data.size = 32 := by
  simp only [queryHash, simulateQ_bind, simulateQ_spec_query,
    QueryCache.toPartialImpl_apply] at hrun
  obtain ⟨answer, -, hanswer⟩ := Option.bind_eq_some_iff.mp hrun
  simp at hanswer
  subst hanswer
  exact answer.size_toArray

/-- A replayed rehash caches every hash input of the computation. -/
theorem cached_of_rehash {cache : HashOracle.QueryCache} {tree : CommitmentTree}
    {result : Bytes × List Bytes}
    (hrun : simulateQ cache.toPartialImpl (rehash tree) = some result) :
    ∀ x ∈ result.2, ∃ digest, cache x = some digest := by
  induction tree generalizing result with
  | leaf node =>
    simp only [rehash, simulateQ_pure] at hrun
    cases hrun
    simp
  | fork left right ihLeft ihRight =>
    simp only [rehash, simulateQ_bind] at hrun
    obtain ⟨leftResult, hleft, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨rightResult, hright, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨parent, hparent, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    simp only [simulateQ_pure] at hrun
    cases hrun
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [combineM] at hparent
      exact cached_of_queryHash hparent
    · rcases List.mem_append.mp hx with hx | hx
      · exact ihLeft hleft x hx
      · exact ihRight hright x hx

/-- A fold of two nodes makes one oracle call. -/
theorem combineM_queryBound (left right : Bytes) :
    IsQueryBoundP (combineM queryHash left right) (fun _ => True) 1 := by
  simp [combineM, queryHash]

/-- The root of an all-zero subtree makes one oracle call per level. -/
theorem zeroRootM_queryBound (depth : Nat) :
    IsQueryBoundP (zeroRootM (combineM queryHash) zeroChunk depth) (fun _ => True) depth := by
  induction depth with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ depth ih => exact isQueryBoundP_bind ih fun below _ => combineM_queryBound below below

/-- The root of a perfect subtree makes at most one oracle call per inner node.

A half past the data is an all-zero subtree, whose one call per level is within that count. -/
theorem subtreeAtM_queryBound (chunks : Array Bytes) (depth start : Nat) :
    IsQueryBoundP (subtreeAtM oracleHasher chunks depth start) (fun _ => True)
      (2 ^ depth - 1) := by
  induction depth generalizing start with
  | zero =>
    unfold subtreeAtM
    split
    · exact zeroRootM_queryBound 0
    · exact isQueryBoundP_pure _ _ _
  | succ depth ih =>
    have below : depth + 1 < 2 ^ (depth + 1) := Nat.lt_two_pow_self
    have half : 1 ≤ 2 ^ depth := Nat.one_le_two_pow
    unfold subtreeAtM
    split
    · exact (zeroRootM_queryBound (depth + 1)).mono (by omega)
    · refine (isQueryBoundP_bind (ih start) fun _ _ =>
        isQueryBoundP_bind (ih (start + 2 ^ depth)) fun _ _ =>
          combineM_queryBound _ _).mono ?_
      rw [Nat.pow_succ]
      omega

/-- An `ExceptT` bind makes the calls of its first step, then those of its continuation. -/
private theorem isQueryBoundP_exceptT_bind {α β : Type}
    {first : ExceptT Err (OracleComp HashOracle) α}
    {next : α → ExceptT Err (OracleComp HashOracle) β} {n m : Nat}
    (head : IsQueryBoundP first.run (fun _ => True) n)
    (tail : ∀ a, Except.ok a ∈ support first.run → IsQueryBoundP (next a).run (fun _ => True) m) :
    IsQueryBoundP (first >>= next).run (fun _ => True) (n + m) := by
  rw [ExceptT.run_bind]
  refine isQueryBoundP_bind head fun result member => ?_
  cases result with
  | error => exact isQueryBoundP_pure _ _ _
  | ok a => exact tail a member

/-- From level 0, the root of a progressive tree over `k` nodes makes at most `4 * k` oracle calls.

From a later level, the first subtree may hold more leaves than nodes remain.

The bound then adds the leaves of that level less one. -/
theorem merkleizeProgressiveUncheckedM_queryBound (chunks : List Bytes) (level : Nat) :
    IsQueryBoundP (merkleizeProgressiveUncheckedM oracleHasher chunks level) (fun _ => True)
      (4 * chunks.length + 4 ^ level - 1) := by
  induction chunks, level using progressiveWindows.induct with
  | case1 chunks level empty =>
    rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_left (by simpa using empty)]
    exact isQueryBoundP_pure _ _ _
  | case2 chunks level nonempty ih =>
    rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_right (by simpa using nonempty)]
    have positive : 0 < chunks.length := by cases chunks <;> simp_all
    have here := (subtreeAtM_queryBound (chunks.take (4 ^ level)).toArray (depthFor (4 ^ level))
      0)
    rw [← boundedCalls, boundedCalls_four_pow] at here
    by_cases rest : (chunks.drop (4 ^ level)).isEmpty
    · have none : IsQueryBoundP
          (merkleizeProgressiveUncheckedM oracleHasher (chunks.drop (4 ^ level)) (level + 1))
          (fun _ => True) 0 := by
        rw [merkleizeProgressiveUncheckedM_unfold, ite_eq_left rest]
        exact isQueryBoundP_pure _ _ _
      refine (isQueryBoundP_bind here fun _ _ => isQueryBoundP_bind none fun _ _ =>
        combineM_queryBound _ _).mono ?_
      have : 1 ≤ 4 ^ level := Nat.one_le_pow _ _ (by decide)
      omega
    · have long : 4 ^ level < chunks.length := by
        simp only [List.isEmpty_iff, List.drop_eq_nil_iff, Nat.not_le] at rest
        exact rest
      refine (isQueryBoundP_bind here fun _ _ => isQueryBoundP_bind ih fun _ _ =>
        combineM_queryBound _ _).mono ?_
      simp only [List.length_drop, Nat.pow_succ]
      have : 1 ≤ 4 ^ level := Nat.one_le_pow _ _ (by decide)
      omega

/-- A list rooted in `ExceptT` that succeeds has one root per entry. -/
private theorem length_of_ok_mem_support_mapM {β γ : Type}
    (g : β → ExceptT Err (OracleComp HashOracle) γ) :
    ∀ (entries : List β) (out : List γ), Except.ok out ∈ support (entries.mapM g).run →
      out.length = entries.length
  | [], out, member => by
    simp only [List.mapM_nil, ExceptT.run_pure, support_pure, Set.mem_singleton_iff,
      Except.ok.injEq] at member
    simp [member]
  | entry :: entries, out, member => by
    rw [List.mapM_cons, ExceptT.run_bind] at member
    simp only [mem_support_bind_iff] at member
    obtain ⟨first, _, member⟩ := member
    cases first with
    | error => simp at member
    | ok root =>
      simp only [ExceptT.run_bind, mem_support_bind_iff] at member
      obtain ⟨rest, restMember, member⟩ := member
      cases rest with
      | error => simp at member
      | ok roots =>
        simp only [ExceptT.run_pure, support_pure, Set.mem_singleton_iff, Except.ok.injEq]
          at member
        subst out
        simp [length_of_ok_mem_support_mapM g entries roots restMember]

/-- The positions of a layout make at most the counts of their types in oracle calls. -/
private theorem mapM_slots_queryBound
    -- `budget` is the budget of nesting for the rooting.
    (budget : Nat)
    -- At this budget, the root of a value makes at most the count of its type in oracle calls.
    (ih : ∀ (shape : Desc) (value : Value) (calls : Nat), shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls) :
    -- Take any positions of a layout, each empty or holding a value with its type.
    ∀ (slots : List (Option (Desc × Value))),
      -- The type of each value held in a position has a count.
      (∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) →
      -- Rooting the positions, with a zero chunk for an empty one, calls at most the sum of counts.
      IsQueryBoundP (slots.mapM fun slot => match slot with
          | none => pure zeroChunk
          | some (shape, value) => hashTreeRootAtM oracleHasher budget shape value).run
        (fun _ => True) (slots.map slotHashBound).sum
  | [], _ => by
    simp only [List.mapM_nil, ExceptT.run_pure]
    exact isQueryBoundP_pure _ _ _
  | slot :: slots, each => by
    rw [List.mapM_cons]
    have rest := mapM_slots_queryBound budget ih slots fun child inner member =>
      each child inner (List.mem_cons_of_mem _ member)
    have first : IsQueryBoundP (ExceptT.run (match slot with
        | none => (pure zeroChunk : ExceptT Err (OracleComp HashOracle) Bytes)
        | some (shape, value) => hashTreeRootAtM oracleHasher budget shape value))
        (fun _ => True) (slotHashBound slot) := by
      rcases slot with _ | ⟨shape, value⟩
      · exact isQueryBoundP_pure _ _ _
      · obtain ⟨calls, own⟩ := Option.isSome_iff_exists.mp (each shape value List.mem_cons_self)
        simpa [slotHashBound, own] using ih shape value calls own
    refine (isQueryBoundP_exceptT_bind first fun _ _ =>
      isQueryBoundP_exceptT_bind rest fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp [Nat.add_comm])

/-- The leaves of a layout make at most the counts of their nested types in oracle calls. -/
private theorem layoutChunksAtM_queryBound
    -- `budget` is the budget of nesting for the rooting.
    (budget : Nat)
    -- At this budget, the root of a value makes at most the count of its type in oracle calls.
    (ih : ∀ (shape : Desc) (value : Value) (calls : Nat), shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls)
    -- `layout` is any layout.
    (layout : MerkleLayout)
    -- If the leaves are nested values, the type of each value held in a position has a count.
    (each : ∀ slots, layout.leaves = .nested slots →
      ∀ child inner, some (child, inner) ∈ slots → child.hashBound.isSome) :
    -- The chunks of the leaves take at most the counts of the nested values in oracle calls.
    IsQueryBoundP (layoutChunksAtM oracleHasher budget layout).run (fun _ => True)
        layout.leaves.nestedCalls ∧
      -- Chunks that the computation can succeed with hold one node per leaf.
      ∀ chunks, Except.ok chunks ∈ support (layoutChunksAtM oracleHasher budget layout).run →
        chunks.size = layout.leaves.count := by
  obtain ⟨leaves, limit, mixin⟩ := layout
  cases leaves with
  | packed chunks =>
    simp only [layoutChunksAtM, layoutChunksWithM, Leaves.count, Option.getD_none,
      ExceptT.run_pure]
    refine ⟨isQueryBoundP_pure _ _ _, fun found member => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff, Except.ok.injEq] at member
    simp [member]
  | nested slots =>
    simp only [layoutChunksAtM, layoutChunksWithM, Leaves.count, Option.getD_none,
      List.drop_zero, Nat.sub_zero, List.take_length]
    have roots := mapM_slots_queryBound budget ih slots (each slots rfl)
    refine ⟨(isQueryBoundP_exceptT_bind roots fun _ _ => isQueryBoundP_pure _ _ 0).mono
      (by simp [Leaves.nestedCalls]), fun found member => ?_⟩
    rw [ExceptT.run_bind] at member
    simp only [mem_support_bind_iff] at member
    obtain ⟨result, inner, member⟩ := member
    cases result with
    | error => simp at member
    | ok roots =>
      simp only [ExceptT.run_pure, support_pure, Set.mem_singleton_iff, Except.ok.injEq]
        at member
      subst found
      simp [length_of_ok_mem_support_mapM _ slots roots inner]

/-- The root of a value under the oracle makes at most the count of its type in oracle calls.

It assumes that the type has a count.

It holds for every budget and every value, also a value that does not fit the type. -/
theorem hashTreeRootAtM_queryBound :
    ∀ (budget : Nat) (shape : Desc) (value : Value) {calls : Nat}, shape.hashBound = some calls →
      IsQueryBoundP (hashTreeRootAtM oracleHasher budget shape value).run (fun _ => True) calls
  | 0, _, _, _, _ => isQueryBoundP_pure _ _ _
  | budget + 1, shape, value, calls, counted => by
    rw [hashTreeRootAtM_succ]
    cases laid : merkleLayout shape value with
    | error => exact isQueryBoundP_pure _ _ _
    | ok layout =>
    have le := merkleLayout_hashBound counted laid
    have each := merkleLayout_nested_hashBound_isSome counted laid
    obtain ⟨roots, sized⟩ := layoutChunksAtM_queryBound budget
      (fun shape value _ own => hashTreeRootAtM_queryBound budget shape value own) layout each
    have lifted : ∀ {α : Type} (x : Except Err α),
        (liftM x : ExceptT Err (OracleComp HashOracle) α) = ExceptT.mk (pure x) := fun _ => rfl
    rw [lifted, ExceptT.run_bind, ExceptT.run_mk, pure_bind]
    dsimp only
    refine (isQueryBoundP_exceptT_bind roots fun chunks member => ?_).mono
      (le.trans' (by rw [Nat.add_comm]))
    have size := sized chunks member
    obtain ⟨leaves, limit, mixin⟩ := layout
    have mixed : ∀ root, IsQueryBoundP (ExceptT.run (match mixin with
        | none => (pure root : ExceptT Err (OracleComp HashOracle) Bytes)
        | some word => ExceptT.lift (mixInM oracleHasher root word))) (fun _ => True)
        mixin.isSome.toNat := by
      intro root
      cases mixin with
      | none => exact isQueryBoundP_pure _ _ _
      | some word =>
        simp only [ExceptT.run_lift, Option.isSome_some, Bool.toNat_true, isQueryBoundP_map_iff]
        exact combineM_queryBound _ _
    cases limit with
    | none =>
      have tree := merkleizeProgressiveUncheckedM_queryBound chunks.toList 0
      simp only [Array.length_toList, size, pow_zero, Nat.add_sub_cancel] at tree
      refine (isQueryBoundP_exceptT_bind (n := 4 * leaves.count) ?_ fun root _ => mixed root).mono
        (by simp [MerkleLayout.ownCalls])
      simpa only [ExceptT.run_lift, isQueryBoundP_map_iff] using tree
    | some capacity =>
      refine (isQueryBoundP_exceptT_bind (n := boundedCalls capacity) ?_ fun root _ =>
        mixed root).mono (by simp [MerkleLayout.ownCalls])
      simp only [merkleizeBoundedUncheckedM]
      split
      · exact isQueryBoundP_pure _ _ _
      · simpa only [ExceptT.run_lift, isQueryBoundP_map_iff, boundedCalls] using
          subtreeAtM_queryBound chunks (depthFor capacity) 0

/-- The rehash of an expanded computation makes one oracle call per hash input. -/
theorem rehash_queryBound (tree : CommitmentTree) :
    IsQueryBoundP (rehash tree) (fun _ => True) tree.messages.length := by
  induction tree with
  | leaf => exact isQueryBoundP_pure _ _ _
  | fork left right leftBound rightBound =>
    rw [rehash, CommitmentTree.messages_length_fork]
    refine (isQueryBoundP_bind (m := right.messages.length + 1) leftBound fun pair _ => ?_).mono
      (by omega)
    obtain ⟨leftRoot, leftMessages⟩ := pair
    refine (isQueryBoundP_bind (m := 1) rightBound fun pair _ => ?_).mono le_rfl
    obtain ⟨rightRoot, rightMessages⟩ := pair
    exact (isQueryBoundP_bind (combineM_queryBound _ _) fun _ _ => isQueryBoundP_pure _ _ 0).mono
      le_rfl

/-- A replayed subtree root caches every message of its perfect tree, with the answer of the table.

It needs the table to agree with the cache. -/
theorem cached_of_subtreeAtM {cache : HashOracle.QueryCache} {f : QueryImpl HashOracle Id}
    (hf : cache.AgreesWithFn f) {chunks : Array Bytes} {depth start : Nat} {root : Bytes}
    (hrun : simulateQ cache.toPartialImpl (subtreeAtM oracleHasher chunks depth start) =
      some root) :
    ∀ x ∈ (CommitmentTree.perfect depth fun i => padded zeroChunk chunks (start + i)).messages
        (tableHash f),
      cache x = some (f x) := by
  induction depth generalizing start root with
  | zero => simp [CommitmentTree.perfect, CommitmentTree.messages]
  | succ depth ih =>
    -- Both halves are replayed, and the parent hashes their two roots.
    obtain ⟨left, right, hleft, hright, hparent⟩ : ∃ left right,
        simulateQ cache.toPartialImpl (subtreeAtM oracleHasher chunks depth start) = some left ∧
        simulateQ cache.toPartialImpl (subtreeAtM oracleHasher chunks depth (start + 2 ^ depth)) =
          some right ∧
        simulateQ cache.toPartialImpl (combineM queryHash left right) = some root := by
      unfold subtreeAtM at hrun
      split at hrun
      · rename_i past
        -- Past the data, both halves are the all-zero subtree one level below.
        have zero : ∀ position, position ≥ chunks.size →
            subtreeAtM oracleHasher chunks depth position
              = zeroRootM (combineM queryHash) zeroChunk depth := by
          intro position beyond
          unfold subtreeAtM
          rw [ite_eq_left_of_eq_true _ _ (eq_true beyond)]
          rfl
        simp only [oracleHasher, Hasher.ofHash, zeroRootM, simulateQ_bind] at hrun
        obtain ⟨below, hbelow, hroot⟩ := Option.bind_eq_some_iff.mp hrun
        exact ⟨below, below, by rw [zero start past]; exact hbelow,
          by rw [zero _ (Nat.le_add_right_of_le past)]; exact hbelow, hroot⟩
      · simp only [simulateQ_bind] at hrun
        obtain ⟨left, hleft, hrun⟩ := Option.bind_eq_some_iff.mp hrun
        obtain ⟨right, hright, hroot⟩ := Option.bind_eq_some_iff.mp hrun
        exact ⟨left, right, hleft, hright, hroot⟩
    -- Each replayed half is the root of its perfect tree under the table.
    have rooted : ∀ {position : Nat} {node : Bytes},
        simulateQ cache.toPartialImpl (subtreeAtM oracleHasher chunks depth position) =
          some node →
        (CommitmentTree.perfect depth fun i => padded zeroChunk chunks (position + i)).root
          (tableHash f) = node := by
      intro position node hnode
      rw [CommitmentTree.perfect_subtreeAtM, ← evalWithAnswerFn_subtreeAtM]
      exact cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hnode
    intro x hx
    simp only [CommitmentTree.perfect, CommitmentTree.messages, List.mem_cons, List.mem_append,
      show ∀ i, start + (i + 2 ^ depth) = start + 2 ^ depth + i from fun i => by omega] at hx
    rcases hx with rfl | hx | hx
    · rw [rooted hleft, rooted hright]
      simp only [combineM] at hparent
      obtain ⟨digest, hdigest⟩ := cached_of_queryHash hparent
      rw [hdigest, hf hdigest]
    · exact ih hleft x hx
    · exact ih hright x hx

/-- Two different inputs with one digest of a table collide in a cache.

The cache must give both inputs the answers of the table. -/
theorem collision_of_cached {cache : HashOracle.QueryCache} {f : QueryImpl HashOracle Id}
    {a b : Bytes} (hdistinct : a ≠ b)
    (hequal : tableHash f a = tableHash f b)
    (ha : cache a = some (f a))
    (hb : cache b = some (f b)) : Collision cache :=
  -- Equal bytes of two digests are equal digests.
  Cryptography.Merkle.RandomOracle.collision_of_cached hdistinct
    (Vector.toArray_inj.mp (ByteArray.mk.inj hequal)) ha hb

/-- Two replayed queries with one answer have one input, or the cache has a collision. -/
theorem collision_or_eq_of_queryHash {cache : HashOracle.QueryCache}
    {x y first second : ByteArray}
    (hx : simulateQ cache.toPartialImpl (queryHash x) = some first)
    (hy : simulateQ cache.toPartialImpl (queryHash y) = some second)
    (same : first.data = second.data) : Collision cache ∨ x.data = y.data := by
  simp only [queryHash, simulateQ_bind, simulateQ_spec_query,
    QueryCache.toPartialImpl_apply] at hx hy
  obtain ⟨firstAnswer, hfirst, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨secondAnswer, hsecond, hy⟩ := Option.bind_eq_some_iff.mp hy
  simp at hx hy
  subst hx hy
  by_cases equal : x = y
  · exact .inr (congrArg ByteArray.data equal)
  · refine .inl ⟨x, y, firstAnswer, equal, hfirst, ?_⟩
    rw [hsecond]
    exact congrArg some (Vector.toArray_inj.mp same).symm

/-- The extraction, run against a full answer table, reports both values and their roots.

The roots are computed with that table, and the rehash of each computation is dropped. -/
theorem evalWithAnswerFn_extract (f : QueryImpl HashOracle Id) (shape : Desc)
    (first second : Value) :
    -- The extraction run against the table `f` gives this outcome.
    evalWithAnswerFn f (extract shape first second) =
      -- It reports both values.
      { first
        second
        -- It reports the root of each value, computed with the table.
        firstRoot := (hashTreeRootM (Hasher.ofHash (m := Id) (tableHash f)) shape first).run
        secondRoot :=
          (hashTreeRootM (Hasher.ofHash (m := Id) (tableHash f)) shape second).run } := by
  simp only [extract, evalWithAnswerFn_bind, evalWithAnswerFn_hashTreeRootM]
  split <;> simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- A replayed winning extraction exposes a collision of the cache.

The binding search of SSZ finds it, run with a table that extends the cache. -/
theorem collision_of_extract {cache : HashOracle.QueryCache} {shape : Desc} {first second : Value}
    {outcome : Outcome}
    (hrun : simulateQ cache.toPartialImpl (extract shape first second) = some outcome)
    (hwins : Wins shape outcome) : Collision cache := by
  -- A table that extends the cache fixes the value of every replayed computation.
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  have hout := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hrun
  simp only [extract, evalWithAnswerFn_bind, evalWithAnswerFn_hashTreeRootM] at hout
  split at hout
  · rename_i firstTree secondTree hfirstTree hsecondTree
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hout
    subst hout
    obtain ⟨hsound, hfits₁, hfits₂, hsized₁, hsized₂, hne, root, hroot₁, hroot₂⟩ := hwins
    dsimp only at hfits₁ hfits₂ hsized₁ hsized₂ hne hroot₁ hroot₂
    obtain ⟨tree₁, htree₁, hsame₁, hcomplete₁⟩ :=
      valueTree_of_hashTreeRootM (tableHash f) shape first root hroot₁
    obtain ⟨tree₂, htree₂, hsame₂, hcomplete₂⟩ :=
      valueTree_of_hashTreeRootM (tableHash f) shape second root hroot₂
    rw [hfirstTree, Except.ok.injEq] at htree₁
    rw [hsecondTree, Except.ok.injEq] at htree₂
    subst htree₁ htree₂
    -- The replay rehashes both computations, so it caches every one of their hash inputs.
    simp only [extract, simulateQ_bind] at hrun
    obtain ⟨_, -, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨_, -, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    simp only [hfirstTree, hsecondTree, simulateQ_bind] at hrun
    obtain ⟨result₁, hresult₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨result₂, hresult₂, -⟩ := Option.bind_eq_some_iff.mp hrun
    have hcached : ∀ {tree : CommitmentTree} {result : Bytes × List Bytes},
        simulateQ cache.toPartialImpl (rehash tree) = some result →
        ∀ x ∈ tree.messages (tableHash f), cache x = some (f x) := by
      intro tree result hreplay x hx
      have heval := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hreplay
      rw [evalWithAnswerFn_rehash] at heval
      subst heval
      obtain ⟨digest, hdigest⟩ := cached_of_rehash hreplay x hx
      rw [hdigest, hf hdigest]
    have hwidth := tableHash_size f
    -- A collision between the two expanded computations is a collision of the cache.
    cases hsearch : findMessageCollision (firstTree.messages (tableHash f))
        (secondTree.messages (tableHash f)) (tableHash f) with
    | some pair =>
      obtain ⟨hmem₁, hmem₂, -, -, hdistinct, hequal⟩ := findMessageCollision_valid hsearch
      exact collision_of_cached hdistinct hequal (hcached hresult₁ _ hmem₁)
        (hcached hresult₂ _ hmem₂)
    | none =>
      -- With no collision, the two values are equal, against the win.
      have hclean : CommitmentTree.NoCollision firstTree secondTree (tableHash f) := by
        rintro ⟨a, ha, b, hb, hab, hequal⟩
        exact findMessageCollision_eq_none_iff.mp hsearch a ha b hb
          ⟨CommitmentTree.messages_size_of_width _ hwidth _ hcomplete₁ a ha,
            CommitmentTree.messages_size_of_width _ hwidth _ hcomplete₂ b hb, hab, hequal⟩
      exact absurd (valueTreeAt_eq_of_noCollision shape.nesting le_rfl hsound hfits₁ hfits₂
        hsized₁ hsized₂ hfirstTree hsecondTree hclean (hsame₁.trans hsame₂.symm) hwidth) hne
  · rename_i hnot
    simp only [evalWithAnswerFn_pure] at hout
    subst hout
    -- Both roots exist, so both expanded computations exist.
    obtain ⟨-, -, -, -, -, -, root, hroot₁, hroot₂⟩ := hwins
    obtain ⟨tree₁, htree₁, -⟩ := valueTree_of_hashTreeRootM (tableHash f) shape first root hroot₁
    obtain ⟨tree₂, htree₂, -⟩ := valueTree_of_hashTreeRootM (tableHash f) shape second root hroot₂
    exact (hnot tree₁ tree₂ htree₁ htree₂).elim

/-- Two different values of one type with one root, at probability at most `Q^2 / (2N)`. -/
theorem prEvent_wins_le [SampleableType Hash32]
    -- Fix a type, an adversary that picks two values, and a bound `Q`.
    (shape : Desc) (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {Q : Nat}
    -- The experiment makes at most `Q` hash oracle calls, repeats included, sampling not counted.
    (hQ : IsQueryBoundP (experiment shape adversary) (fun t => t.isRight = true) Q) :
    -- From an empty oracle cache, a win has probability at most `Q^2 / (2N)`, with `N` digests.
    Pr{let z ← (simulateQ HashOracle.romImpl (experiment shape adversary)).run ∅}[Wins shape z.1] ≤
      (Q : ℝ≥0∞) ^ 2 / (2 * Nat.card Hash32) :=
  -- Each win exposes two different queried inputs with one answer, found by the binding search.
  --
  -- So the birthday bound of the oracle bounds the probability of a win.
  --
  -- The extraction hashes whole padded trees, so `Q` grows with list capacity, not value lengths.
  prEvent_experimentWith_le (fun pair : Value × Value => extract shape pair.1 pair.2) (Wins shape)
    (fun {_} {claim} {_} hrun hwins =>
      collision_of_extract (first := claim.1) (second := claim.2) hrun hwins) adversary hQ

/-- The same bound for 32 uniform bytes per answer: probability at most `Q^2 / (2 * 2^256)`. -/
theorem prEvent_wins_le_two_pow (shape : Desc)
    (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {Q : Nat}
    (hQ : IsQueryBoundP (experiment shape adversary) (fun t => t.isRight = true) Q) :
    Pr{let z ← (simulateQ HashOracle.romImpl (experiment shape adversary)).run ∅}[Wins shape z.1] ≤
      (Q : ℝ≥0∞) ^ 2 / (2 * 2 ^ 256) := by
  have bound := prEvent_wins_le shape adversary hQ
  rw [Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

/-- A second value with the root of an honest value fixed before the run.

The honest root is computed with the same oracle inside the experiment.

The bound is the same birthday bound, `Q^2 / (2 * 2^256)`. -/
theorem prEvent_secondValue_le_two_pow (shape : Desc) (honest : Value)
    (adversary : OracleComp (unifSpec + HashOracle) Value) {Q : Nat}
    (hQ : IsQueryBoundP (experiment shape (Prod.mk honest <$> adversary))
      (fun t => t.isRight = true) Q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experiment shape (Prod.mk honest <$> adversary))).run ∅}[Wins shape z.1] ≤
      (Q : ℝ≥0∞) ^ 2 / (2 * 2 ^ 256) :=
  prEvent_wins_le_two_pow shape _ hQ

/-- The extraction of the whole-value bound makes at most four times the count of the type.

It roots each value, then rehashes each expanded computation.

It holds for every two values, also values that do not fit the type. -/
theorem extract_queryBound {shape : Desc} {calls : Nat} (counted : shape.hashBound = some calls)
    (first second : Value) :
    IsQueryBoundP (extract shape first second) (fun _ => True) (4 * calls) := by
  unfold extract
  rw [show 4 * calls = calls + (calls + (calls + (calls + 0))) by omega]
  refine isQueryBoundP_bind (hashTreeRootAtM_queryBound _ shape first counted) fun _ _ =>
    isQueryBoundP_bind (hashTreeRootAtM_queryBound _ shape second counted) fun _ _ => ?_
  dsimp only
  split
  · rename_i firstTree secondTree firstBuilt secondBuilt
    exact isQueryBoundP_bind ((rehash_queryBound firstTree).mono
      (valueTreeAt_messages_length _ shape first counted firstBuilt)) fun _ _ =>
        isQueryBoundP_bind ((rehash_queryBound secondTree).mono
          (valueTreeAt_messages_length _ shape second counted secondBuilt)) fun _ _ =>
            isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_pure _ _ _

/-- The whole-value bound for an adversary of `q` oracle calls, on a type of count `calls`.

A win has probability at most `(q + 4 * calls)^2 / (2 * 2^256)`. -/
theorem prEvent_wins_le_of_adversary {shape : Desc} {calls : Nat}
    (counted : shape.hashBound = some calls)
    (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl (experiment shape adversary)).run ∅}[Wins shape z.1] ≤
      ((q + 4 * calls : Nat) : ℝ≥0∞) ^ 2 / (2 * 2 ^ 256) :=
  prEvent_wins_le_two_pow shape adversary
    (experimentWith_queryBound hq fun pair => extract_queryBound counted pair.1 pair.2)

end EthLib.Serialization.Ssz.RandomOracle
