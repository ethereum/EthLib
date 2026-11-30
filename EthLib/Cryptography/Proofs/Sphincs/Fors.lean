module

public import EthLib.Cryptography.Sphincs.Fors
public import EthLib.Cryptography.Proofs.Sphincs.Tree
public import EthLib.Cryptography.Proofs.Merkle.Build
public import EthLib.Cryptography.Proofs.HashSig

/-!
# Proofs: FORS

An honest FORS opening leads back to the instance's FORS public key.

Each step specializes a statement proved for every Merkle tree.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs

open EthLib.Cryptography.Sphincs.Constants

/-! ## Unfolding, in any monad -/

section Monad

variable {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))
  {pkSeed : PkSeed} {prf : Prf m} {idx : Nat} {kappa : Fin FORS_TREES}

/-- Leaf `s` of tree `kappa` hashes its secret at `ADRS_fors(idx, 0, kappa 2^a + s)`. -/
theorem forsLeafHash_eq_th (s : Nat) (secret : Digest) :
    forsLeafHash H pkSeed idx kappa s secret
      = th H pkSeed (adrsFors idx 0 (forsTreeIndex kappa 0 s)) (packBytes secret) :=
  rfl

/-- A FORS node hashes its two children, left first, at `ADRS_fors(idx, z, kappa 2^(a-z) + j)`. -/
theorem forsNodeHash_eq_th (p : Merkle.Position) (left right : Digest) :
    forsNodeHash H pkSeed idx kappa p left right
      = th H pkSeed (adrsFors idx p.level (forsTreeIndex kappa p.level p.index))
          (packBytes left ++ packBytes right) :=
  rfl

/-- The FORS public key hashes the 24 roots, tree 0 first, at `ADRS_roots(idx)`. -/
theorem forsPkFromRoots_eq_th (roots : Vector Digest FORS_TREES) :
    forsPkFromRoots H pkSeed idx roots = th H pkSeed (adrsRoots idx) (packDigests roots) :=
  rfl

/-- Every FORS node above height 0 hashes its two children, the left subtree first. -/
theorem forsNode_succ (z j : Nat) :
    forsNode H pkSeed prf idx kappa (z + 1) j = (do
      let left ← forsNode H pkSeed prf idx kappa z (2 * j)
      let right ← forsNode H pkSeed prf idx kappa z (2 * j + 1)
      forsNodeHash H pkSeed idx kappa ⟨z + 1, j⟩ left right) :=
  rfl

/-- A node at height `z` is the same with any node hash that agrees on heights 1 to `z`. -/
theorem forsNode_eq_of_agree (hash' : Merkle.Position → Digest → Digest → m Digest) {z : Nat}
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level ≤ z →
      forsNodeHash H pkSeed idx kappa q = hash' q) (j : Nat) :
    forsNode H pkSeed prf idx kappa z j
      = Merkle.node hash' (forsLeaves H pkSeed prf idx kappa) ⟨z, j⟩ :=
  Merkle.node_congr _ hash' _ ⟨z, j⟩ agree

/-- A tree's root is the same with any node hash that agrees on heights 1 to 10.

A FORS tree hashes only at heights 1 to 10, so only those node hashes matter. -/
theorem forsRoot_eq_of_agree (hash' : Merkle.Position → Digest → Digest → m Digest)
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level ≤ FORS_HEIGHT →
      forsNodeHash H pkSeed idx kappa q = hash' q) :
    forsRoot H pkSeed prf idx kappa
      = Merkle.root hash' (forsLeaves H pkSeed prf idx kappa) FORS_HEIGHT :=
  Merkle.node_congr _ hash' _ _ agree

/-- The leaf an opening reveals hashes to the honest node at height 0. -/
theorem forsLeafHash_forsSecret (s : Nat) :
    (forsSecret prf idx kappa s >>= forsLeafHash H pkSeed idx kappa s)
      = forsNode H pkSeed prf idx kappa 0 s :=
  rfl

/-- The tree's root is its one node at height 10. -/
theorem forsRoot_eq_forsNode :
    forsRoot H pkSeed prf idx kappa = forsNode H pkSeed prf idx kappa FORS_HEIGHT 0 :=
  rfl

end Monad

/-! ## The values computed -/

-- From here on, the statements hold for every hash function `f`, run in the identity monad.
variable {f : ByteArray → Vector UInt8 32} {pkSeed : PkSeed} {prf : Prf Id} {idx : Nat}
  {kappa : Fin FORS_TREES}

/-- What an opening computes: the leaf's secret and the leaf's path, then the tree's root.

The path and the root are read from one build of the tree. -/
theorem treeOpen_run (s : Fin (2 ^ FORS_HEIGHT)) :
    (treeOpen (pureHash f) pkSeed prf idx kappa s).run
      = ({ secret := (forsSecret prf idx kappa s.val).run
           path := (Merkle.path (forsNodeHash (pureHash f) pkSeed idx kappa)
             (forsLeaves (pureHash f) pkSeed prf idx kappa) FORS_HEIGHT s.val).run },
        (forsRoot (pureHash f) pkSeed prf idx kappa).run) := by
  -- The leaf's ancestor at height 10 is the root, node 0.
  have hpath := Merkle.path_build_run (forsNodeHash (pureHash f) pkSeed idx kappa)
    (forsLeaves (pureHash f) pkSeed prf idx kappa) FORS_HEIGHT s.val
  rw [Nat.div_eq_of_lt s.isLt] at hpath
  rw [treeOpen, Id.run_bind, Id.run_bind, Id.run_pure, forsBuild, hpath, Merkle.value_build_run]
  rfl

/-- An opening's path is the same with any node hash that agrees on heights 1 to 9.

The path holds nodes below height 10, so the hash at height 10 plays no part. -/
theorem treeOpen_path_eq_of_agree (hash' : Merkle.Position → Digest → Digest → Id Digest)
    (agree : ∀ q : Merkle.Position, 1 ≤ q.level → q.level < FORS_HEIGHT →
      forsNodeHash (pureHash f) pkSeed idx kappa q = hash' q)
    (s : Fin (2 ^ FORS_HEIGHT)) :
    (treeOpen (pureHash f) pkSeed prf idx kappa s).run.1.path
      = (Merkle.path hash' (forsLeaves (pureHash f) pkSeed prf idx kappa) FORS_HEIGHT s).run := by
  rw [treeOpen_run, Merkle.path_congr _ hash' _ _ _ agree]

/-- What the FORS public key computes: `T_k` over the 24 roots, tree 0 first. -/
theorem forsKey_run :
    (forsKey (pureHash f) pkSeed prf idx).run
      = (forsPkFromRoots (pureHash f) pkSeed idx
          (Vector.ofFn fun kappa => (forsRoot (pureHash f) pkSeed prf idx kappa).run)).run := by
  rw [forsKey, Id.run_bind, HashSig.ofFnInOrder_run]

/-- What recovering one tree computes: the leaf of the revealed secret, climbed up the path. -/
theorem treeRecover_run (s : Fin (2 ^ FORS_HEIGHT)) (opening : TreeOpening) :
    (treeRecover (pureHash f) pkSeed idx kappa s opening).run
      = (Merkle.climb (forsNodeHash (pureHash f) pkSeed idx kappa) ⟨0, s.val⟩
          (forsLeafHash (pureHash f) pkSeed idx kappa s.val opening.secret).run
          opening.path.toList).run :=
  rfl

/-- Recovering a tree with its path given entry by entry climbs the list of those entries. -/
theorem treeRecover_ofFn (s : Fin (2 ^ FORS_HEIGHT)) (secret : Digest) (path : Nat → Digest) :
    (treeRecover (pureHash f) pkSeed idx kappa s
        ⟨secret, Vector.ofFn fun k : Fin FORS_HEIGHT => path k.val⟩).run
      = (Merkle.climb (forsNodeHash (pureHash f) pkSeed idx kappa) ⟨0, s.val⟩
          (forsLeafHash (pureHash f) pkSeed idx kappa s.val secret).run
          (List.ofFn fun k : Fin FORS_HEIGHT => path k.val)).run := by
  rw [treeRecover_run, Vector.toList_ofFn]

/-- What recovering the FORS public key computes: `T_k` over the 24 recovered roots. -/
theorem forsRecover_run (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES)
    (openings : Vector TreeOpening FORS_TREES) :
    (forsRecover (pureHash f) pkSeed idx leaves openings).run
      = (forsPkFromRoots (pureHash f) pkSeed idx (Vector.ofFn fun kappa =>
          (treeRecover (pureHash f) pkSeed idx kappa leaves[kappa] openings[kappa]).run)).run := by
  rw [forsRecover, Id.run_bind, HashSig.ofFnInOrder_run]

/-- The FORS public key, from the root each opening leads to, each named. -/
theorem forsRecover_eq {leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES}
    {openings : Vector TreeOpening FORS_TREES} {roots : Vector Digest FORS_TREES}
    (hroots : ∀ kappa : Fin FORS_TREES,
      (treeRecover (pureHash f) pkSeed idx kappa leaves[kappa] openings[kappa]).run
        = roots[kappa]) :
    (forsRecover (pureHash f) pkSeed idx leaves openings).run
      = (forsPkFromRoots (pureHash f) pkSeed idx roots).run := by
  -- The recovered roots are the stated ones, tree by tree.
  have hv : (Vector.ofFn fun kappa =>
      (treeRecover (pureHash f) pkSeed idx kappa leaves[kappa] openings[kappa]).run) = roots :=
    Vector.ext fun i hi => by simpa using hroots ⟨i, hi⟩
  rw [forsRecover_run, hv]

/-- What the FORS signer computes: the opening of each tree, then the FORS public key. -/
theorem forsSign_run (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES) :
    (forsSign (pureHash f) pkSeed prf idx leaves).run
      = (Vector.ofFn fun kappa => (treeOpen (pureHash f) pkSeed prf idx kappa leaves[kappa]).run.1,
          (forsKey (pureHash f) pkSeed prf idx).run) := by
  rw [forsSign, Id.run_bind, HashSig.ofFnInOrder_run, Id.run_bind, Id.run_pure, forsKey_run]
  -- Each tree's build gives its root, so the key hashes the 24 roots.
  have hroots : (Vector.ofFn fun kappa =>
      (treeOpen (pureHash f) pkSeed prf idx kappa leaves[kappa]).run).map Prod.snd
      = Vector.ofFn fun kappa => (forsRoot (pureHash f) pkSeed prf idx kappa).run :=
    Vector.ext fun i hi => by simp [treeOpen_run]
  rw [hroots]
  exact Prod.ext (Vector.ext fun i hi => by simp) rfl

/-! ## An honest opening leads to the FORS public key -/

/-- An honest opening of one tree recovers the tree's root. -/
theorem treeRecover_treeOpen (s : Fin (2 ^ FORS_HEIGHT)) :
    (treeRecover (pureHash f) pkSeed idx kappa s
        (treeOpen (pureHash f) pkSeed prf idx kappa s).run.1).run
      = (forsRoot (pureHash f) pkSeed prf idx kappa).run := by
  rw [treeOpen_run]
  -- The revealed secret hashes to the honest leaf, and the honest path climbs to the root.
  --
  -- Climbing all 10 heights from leaf `s` with its path reaches the tree's root `Y_{10,0}`.
  exact Merkle.climb_path_root (forsNodeHash (pureHash f) pkSeed idx kappa)
    (forsLeaves (pureHash f) pkSeed prf idx kappa) s.isLt

/-- Honest openings of every tree recover the instance's FORS public key. -/
theorem forsRecover_forsSign (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES) :
    (forsRecover (pureHash f) pkSeed idx leaves
        (forsSign (pureHash f) pkSeed prf idx leaves).run.1).run
      = (forsKey (pureHash f) pkSeed prf idx).run := by
  rw [forsRecover_run, forsKey_run, forsSign_run]
  -- Tree by tree, the opening recovers the tree's root.
  --
  -- The 24 roots, hashed by `T_k`, are the FORS public key.
  refine congrArg (fun roots => (forsPkFromRoots (pureHash f) pkSeed idx roots).run)
    (congrArg Vector.ofFn (funext fun kappa => ?_))
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact treeRecover_treeOpen _

/-- The FORS signer gives the instance's FORS public key. -/
theorem forsSign_run_snd (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES) :
    (forsSign (pureHash f) pkSeed prf idx leaves).run.2
      = (forsKey (pureHash f) pkSeed prf idx).run := by
  rw [forsSign_run]

end EthLib.Cryptography.Sphincs
