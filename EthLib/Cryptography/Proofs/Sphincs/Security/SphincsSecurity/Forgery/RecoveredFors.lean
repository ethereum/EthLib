module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Forgery.Accepted

/-!
# Classifying recovered FORS roots tree by tree

Take an opening whose recovered roots have the canonical FORS public key as their `T_k` hash.

Roots other than the canonical roots are a roots match, a first-order hit at the `T_k` input.

Canonical roots can have a node match at a hashed level, also a first-order hit.

Otherwise every tree has the canonical path, and a secret that is canonical or a leaf match.

The classification of one FORS tree gives this, with the canonical path kept in the leaf branch.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.SignatureWitness

variable [Params]
open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode


/-- A recovered opening whose FORS part is the canonical opening is a canonical opening. -/
theorem RecoveredOpening.canonical {f : QueryImpl HashSpec Id} {pk : PublicKey} {seed : MasterSeed}
    {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter)
    (hopening : Fors.Opening f pk.parameter (index f pk message signature) seed
      (digestLeaves (verificationDigest f pk message signature)) signature.fors) :
    CanonicalOpening f pk seed message signature counter
      (chosenWord f pk.parameter seed (index f pk message signature)) :=
  ⟨h.1, h.2.1, hopening⟩

/-- The FORS part of a recovered opening has a node exception or a roots match.

Otherwise every tree has the canonical path, and a secret that is canonical or a leaf match. -/
theorem RecoveredOpening.fors_classification {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {seed : MasterSeed} {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter) :
    Fors.NodeException f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors ∨
    Fors.RootsMatch f pk.parameter (index f pk message signature) seed
        (Fors.roots f pk.parameter (index f pk message signature)
          (digestLeaves (verificationDigest f pk message signature)) signature.fors) ∨
    ∀ κ, (signature.fors κ).path =
        Fors.canonicalPath f pk.parameter (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) ∧
      ((signature.fors κ).secret = Completeness.forsSecretValue f pk.parameter
          (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) ∨
        Fors.LeafMatch f pk.parameter (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) (signature.fors κ).secret) :=
  Fors.recovered_classification f pk.parameter (index f pk message signature) seed
    (digestLeaves (verificationDigest f pk message signature)) signature.fors
    (h.2.2.trans (Completeness.forsKey_eq f pk.parameter (index f pk message signature) seed).symm)

end SphincsSecurity.Security.SignatureWitness
