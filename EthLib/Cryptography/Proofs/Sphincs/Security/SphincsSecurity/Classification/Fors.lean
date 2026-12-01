module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Classification.Chain

/-!
# Extraction from a FORS opening

Take an opening whose FORS public key is the canonical one.

Then every tree opens at its canonical secret and path, or a verifier query hits a canonical value.

A finer form keeps the canonical path when only the secret differs.

No collision resistance or other assumption on the hash function is used.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security

variable [Params]
open Concrete
open EthLib.Cryptography

namespace Fors

/--
The hash domain of a FORS node, from its height and position.

Outside the hashed heights `1` to `a`, it is the domain of `T_k`, which no fold over a tree uses.
-/
def forsDomain (index : Index) (κ : FTree) (height position : Nat) : HashDomain :=
  if hheight : 0 < height ∧ height ≤ forsHeight then
    .forsNode index κ ⟨height - 1, by omega⟩
      ⟨position % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else .forsRoots index

/-- Over at most `a` levels, the climb with the FORS node addresses is the FORS fold.

So the classification of Merkle climbs applies to FORS openings. -/
theorem climb_forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) (levels : Nat) (hlevels : levels ≤ forsHeight)
    (value : Digest) :
    Merkle.climb (merkleHash parameter (forsDomain index κ)) ⟨0, leaf.val⟩ value
        (List.ofFn fun level : Fin levels => extendPath path level.val) =
      (forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest) := by
  refine Merkle.climb_congr _ _ _ _ _ fun q hlow hhigh => ?_
  -- The climb hashes at levels `1` to `levels`, where both hashes address the same FORS node.
  obtain ⟨level, node⟩ := q
  obtain _ | level := level
  · exact absurd hlow (by simp)
  simp only [List.length_ofFn, Nat.zero_add] at hhigh
  have hl : level < forsHeight := by omega
  funext left right
  rw [merkleHash, forsHash, dite_eq_left hl, forsDomain, dite_eq_left ⟨Nat.succ_pos _, hl⟩]
  rfl

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)
  (seed : MasterSeed)

/-- The canonical path of a leaf. -/
def canonicalPath (leaf : FLeaf) (level : Fin forsHeight) : Digest :=
  Completeness.forsNodeValue f parameter index κ seed level.val
      (Nat.xor (leaf.val / 2 ^ level.val) 1)

/-- The leaf that a secret hashes to. -/
def leafValue (leaf : FLeaf) (secret : Digest) : Digest :=
  evalWithAnswerFn f (forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest)

/-- The root an opening reaches: its leaf folded through all `a` levels. -/
def recoveredRoot (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest) : Digest :=
  evalWithAnswerFn f (forsFold parameter index κ leaf path forsHeight
    (leafValue f parameter index κ leaf secret) : OracleComp HashSpec Digest)

theorem leafValue_canonical (leaf : FLeaf) :
    leafValue f parameter index κ leaf
        (Completeness.forsSecretValue f parameter index κ seed leaf) =
      Completeness.forsNodeValue f parameter index κ seed 0 leaf.val := by
  rw [Completeness.forsNodeValue_zero, leafValue, forsLeafHash, Completeness.eval_tweakableHash]
  rfl

theorem canonical_root (leaf : FLeaf) :
    recoveredRoot f parameter index κ leaf
        (Completeness.forsSecretValue f parameter index κ seed leaf)
        (canonicalPath f parameter index κ seed leaf) =
      Completeness.rootValue f parameter index seed κ := by
  rw [recoveredRoot, leafValue_canonical]
  have h := Completeness.eval_forsFold_path f parameter index κ seed leaf
    (canonicalPath f parameter index κ seed leaf) forsHeight le_rfl (fun _ _ _ => rfl)
  rw [Nat.div_eq_of_lt leaf.isLt] at h
  exact h

/-- A secret other than the canonical one whose leaf hash is the canonical leaf. -/
def LeafMatch (leaf : FLeaf) (secret : Digest) : Prop :=
  secret ≠ Completeness.forsSecretValue f parameter index κ seed leaf ∧
  leafValue f parameter index κ leaf secret =
    leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)

/-- A node query of the opening hits the canonical value at the same tree position. -/
def NodeMatch (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (level : Nat) : Prop :=
  MerkleMatch f parameter (forsDomain index κ) leaf.val leaf.val (extendPath path)
    (extendPath (canonicalPath f parameter index κ seed leaf))
    (leafValue f parameter index κ leaf secret)
    (leafValue f parameter index κ leaf
      (Completeness.forsSecretValue f parameter index κ seed leaf)) level

/-- An opening of one tree that reaches the canonical root is classified with its path kept.

Its path is canonical and its secret is canonical or a leaf match.

Otherwise a node query hits a canonical value. -/
theorem tree_refined (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (hroot : recoveredRoot f parameter index κ leaf secret path =
      Completeness.rootValue f parameter index seed κ) :
    (path = canonicalPath f parameter index κ seed leaf ∧
      (secret = Completeness.forsSecretValue f parameter index κ seed leaf ∨
        LeafMatch f parameter index κ seed leaf secret)) ∨
    ∃ level, level < forsHeight ∧ NodeMatch f parameter index κ seed leaf secret path level := by
  have hfold : merkleValue f parameter (forsDomain index κ) leaf.val (extendPath path)
      (leafValue f parameter index κ leaf secret) forsHeight =
    merkleValue f parameter (forsDomain index κ) leaf.val
      (extendPath (canonicalPath f parameter index κ seed leaf))
      (leafValue f parameter index κ leaf
        (Completeness.forsSecretValue f parameter index κ seed leaf))
      forsHeight := by
    simp only [merkleValue, climb_forsFold _ _ _ _ _ _ le_rfl]
    exact hroot.trans (canonical_root f parameter index κ seed leaf).symm
  rcases merkleValue_same_index f parameter _ leaf.val _ _ _ _ forsHeight hfold with
    ⟨hleaf, hpath⟩ | hmatch
  · refine Or.inl ⟨?_, ?_⟩
    · funext level
      simpa only [extendPath, dite_eq_left level.isLt] using hpath level.val level.isLt
    · by_cases hsecret : secret = Completeness.forsSecretValue f parameter index κ seed leaf
      · exact Or.inl hsecret
      · exact Or.inr ⟨hsecret, hleaf⟩
  · exact Or.inr hmatch

/--
Take a tree whose opening reaches the canonical root.

Then the opening is canonical, or it has a leaf match or a node match at a hashed level.
-/
theorem tree_classification (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (hroot : recoveredRoot f parameter index κ leaf secret path =
      Completeness.rootValue f parameter index seed κ) :
    (secret = Completeness.forsSecretValue f parameter index κ seed leaf ∧
      path = canonicalPath f parameter index κ seed leaf) ∨
    LeafMatch f parameter index κ seed leaf secret ∨
    ∃ level, level < forsHeight ∧ NodeMatch f parameter index κ seed leaf secret path level := by
  rcases tree_refined f parameter index κ seed leaf secret path hroot with
    ⟨hpath, hsecret | hleaf⟩ | hnode
  · exact Or.inl ⟨hsecret, hpath⟩
  · exact Or.inr (Or.inl hleaf)
  · exact Or.inr (Or.inr hnode)

end Tree

section Key

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index)
    (seed : MasterSeed)

/-- The `k` roots that an opening reaches, which `T_k` compresses to its FORS public key. -/
def roots (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : ForsKey :=
  fun κ => recoveredRoot f parameter index κ (leaves κ) (opening κ).secret (opening κ).path

/-- Every selected secret and path is canonical. -/
def Opening (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  ∀ κ, (opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∧
    (opening κ).path = canonicalPath f parameter index κ seed (leaves κ)

/-- Roots other than the canonical ones whose `T_k` hash is the canonical FORS public key. -/
def RootsMatch (roots : ForsKey) : Prop :=
  roots ≠ (fun κ => Completeness.rootValue f parameter index seed κ) ∧
  evalWithAnswerFn f (forsPublicKey parameter index roots : OracleComp HashSpec Digest) =
    evalWithAnswerFn f (forsPublicKey parameter index
      (fun κ => Completeness.rootValue f parameter index seed κ) : OracleComp HashSpec Digest)

/-- A leaf match or a node match at a hashed level in some tree, or a roots match.

The hit is from an input other than the canonical one.

It is at a leaf, at a node of a level from `1` to `a`, or at the input of `T_k`.

The root of a tree is at level `a`. -/
def Exception (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  (∃ κ, LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) ∨
  (∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level) ∨
  RootsMatch f parameter index seed (roots f parameter index leaves opening)

theorem eval_forsRecover (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      roots f parameter index leaves opening := by
  simp only [forsRecover, treeRecover, evalWithAnswerFn_bind, Completeness.eval_sequenceFin]
  rfl

/-- The node exception of recovered roots: a node match at a hashed level.

There, a hash input other than the canonical one reaches a canonical node, as in a roots match.

A leaf match stays in the refined classification, since it touches a hidden secret. -/
def NodeException (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  ∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level

/-- **Tree-by-tree classification of recovered roots with the canonical FORS public key.** -/
theorem recovered_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsPublicKey parameter index
        (evalWithAnswerFn f
          (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey))
        : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest)) :
    NodeException f parameter index seed leaves opening ∨
    RootsMatch f parameter index seed (roots f parameter index leaves opening) ∨
    ∀ κ, (opening κ).path = canonicalPath f parameter index κ seed (leaves κ) ∧
      ((opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∨
        LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) := by
  classical
  by_cases hroots : roots f parameter index leaves opening =
      fun κ => Completeness.rootValue f parameter index seed κ
  · by_cases hN : NodeException f parameter index seed leaves opening
    · exact Or.inl hN
    refine Or.inr (Or.inr fun κ => ?_)
    rcases tree_refined f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path
      (congrFun hroots κ) with h | ⟨level, hlevel, hnode⟩
    · exact h
    · exact absurd ⟨κ, level, hlevel, hnode⟩ hN
  · refine Or.inr (Or.inl ⟨hroots, ?_⟩)
    rw [← eval_forsRecover, hrecover, Completeness.forsKey_eq]

/--
Take an opening whose FORS public key is the canonical one.

Then the opening is canonical, or it has a leaf match, a node match or a roots match.
-/
theorem recover_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsPublicKey parameter index
        (evalWithAnswerFn f
          (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey))
        : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest)) :
    Opening f parameter index seed leaves opening ∨
      Exception f parameter index seed leaves opening := by
  classical
  rcases recovered_classification f parameter index seed leaves opening hrecover with
    hnode | hroots | htrees
  · exact Or.inr (Or.inr (Or.inl hnode))
  · exact Or.inr (Or.inr (Or.inr hroots))
  · by_cases hall : ∀ κ, (opening κ).secret =
        Completeness.forsSecretValue f parameter index κ seed (leaves κ)
    · exact Or.inl fun κ => ⟨hall κ, (htrees κ).1⟩
    · obtain ⟨κ, hsecret⟩ := Classical.not_forall.mp hall
      exact Or.inr (Or.inl ⟨κ, (htrees κ).2.resolve_left hsecret⟩)

/-- Recovery hashes every selected secret. -/
theorem leafInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree) :
    tweakableHashInput parameter (.forsLeaf index κ (leaves κ)) (bytesLE 16 (opening κ).secret) ∈
      queriedInputs f
        (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_sequenceFin_component f _ κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_left
  simp only [forsLeafHash, queriedInputs_tweakableHash, List.mem_singleton]

theorem nodeInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree)
    (level : Nat) (hlevel : level < forsHeight) :
    merkleInput f parameter (forsDomain index κ) (leaves κ).val (extendPath (opening κ).path)
      (leafValue f parameter index κ (leaves κ) (opening κ).secret) level ∈
        queriedInputs f
          (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_sequenceFin_component f _ κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_right
  rw [← climb_forsFold _ _ _ _ _ _ le_rfl]
  exact merkleInput_mem f parameter _ _ _ _ _ _ hlevel

/-- The `T_k` input over the recovered roots is hashed after recovery. -/
theorem rootsInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    tweakableHashInput parameter (.forsRoots index)
        (rootsPayload (roots f parameter index leaves opening)) ∈
      queriedInputs f (forsRecover parameter index leaves opening >>= forsPublicKey parameter index
        : OracleComp HashSpec Digest) := by
  apply queriedInputs_mono_bind_right
  rw [eval_forsRecover]
  simp only [forsPublicKey, queriedInputs_tweakableHash, List.mem_singleton]

/--
An exception gives a queried input and another canonical input with equal truncated hashes.

The queried input belongs to the FORS recovery or to the `T_k` hash that follows it.
-/
theorem Exception.queried_output_match (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hexception : Exception f parameter index seed leaves opening) :
    ∃ input canonicalInput : HashInput,
      input ∈ queriedInputs f (forsRecover parameter index leaves opening >>=
          forsPublicKey parameter index : OracleComp HashSpec Digest) ∧
      input ≠ canonicalInput ∧ truncateHash (f input) = truncateHash (f canonicalInput) := by
  rcases hexception with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, hnode⟩ | ⟨hne, heq⟩
  · refine ⟨tweakableHashInput parameter (.forsLeaf index κ (leaves κ))
      (bytesLE 16 (opening κ).secret),
      tweakableHashInput parameter (.forsLeaf index κ (leaves κ))
        (bytesLE 16 (Completeness.forsSecretValue f parameter index κ seed (leaves κ))),
      queriedInputs_mono_bind_left f _ _ (leafInput_mem f parameter index leaves opening κ), ?_, ?_⟩
    · intro hinput
      exact hne (bytesLE_injective (List.append_cancel_left hinput))
    · simpa only [leafValue, forsLeafHash, Completeness.eval_tweakableHash] using heq
  · refine ⟨_, _, queriedInputs_mono_bind_left f _ _
      (nodeInput_mem f parameter index leaves opening κ level hlevel), hnode.2.1, ?_⟩
    exact hnode.2.2.trans (merkleValue_succ f parameter _ _ _ _ level)
  · refine ⟨tweakableHashInput parameter (.forsRoots index)
      (rootsPayload (roots f parameter index leaves opening)),
      tweakableHashInput parameter (.forsRoots index)
        (rootsPayload fun κ => Completeness.rootValue f parameter index seed κ),
      rootsInput_mem f parameter index leaves opening, ?_, ?_⟩
    · intro hinput
      exact hne (rootsPayload_injective (List.append_cancel_left hinput))
    · simpa only [Completeness.eval_forsPublicKey] using heq

end Key

end Fors
end SphincsSecurity.Security
