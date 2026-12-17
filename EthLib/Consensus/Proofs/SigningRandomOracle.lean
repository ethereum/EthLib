module

public import EthLib.Consensus.Proofs.Signing
public import EthLib.Serialization.Proofs.Ssz.RandomOracle

/-!
# Proofs: a collision of the signing root in the random oracle model

A signing root is also the root of the signing data whose first field holds the object itself.

So a collision of the signing root is two different such values with one root.

With the node hash a random oracle, finding one has probability at most `Q^2 / 2^256`.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2.

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz SszType Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal

/-- The signing data of two objects, each with its domain. -/
def signingValues (pair : (Value × Domain) × (Value × Domain)) : Value × Value :=
  (signingValue pair.1.1 pair.1.2, signingValue pair.2.1 pair.2.2)

/-- A win on the signing data of two objects is a collision of its root. -/
theorem wins_signingValue_iff {shape : Desc} {first second : Value}
    {firstDomain secondDomain : Domain} {firstRoot secondRoot : Except Err Bytes} :
    -- The pair of signing data, each object with its domain, and two roots win.
    Wins (signingShape shape)
        ⟨signingValue first firstDomain, signingValue second secondDomain, firstRoot, secondRoot⟩ ↔
      -- The type is well formed.
      shape.wellFormed = .ok () ∧
        -- Both objects fit the type.
        Fits shape first ∧ Fits shape second ∧
        -- Every variable-size count in both objects fits its 256-bit word.
        CommitmentSized shape first ∧ CommitmentSized shape second ∧
        -- The two objects with their domains differ.
        (first, firstDomain) ≠ (second, secondDomain) ∧
        -- The two roots are computed and agree.
        ∃ root, firstRoot = .ok root ∧ secondRoot = .ok root := by
  simp only [Wins, wellFormed_signingShape_iff, fits_signingValue_iff,
    commitmentSized_signingValue_iff, ne_eq, signingValue_inj, Prod.mk.injEq]

/-- A collision of the signing root, at probability at most `Q^2 / 2^256`.

The adversary outputs two objects of one type, each with a domain, and the domains may differ.

It wins when the two pairs differ, both objects fit the type, and their signing values share a root.
-/
theorem prEvent_signingRoot_le_two_pow (shape : Desc)
    (adversary : OracleComp (unifSpec + HashOracle) ((Value × Domain) × (Value × Domain)))
    {Q : Nat}
    -- `Q` bounds the calls to the node hash in the whole experiment, repeats included.
    --
    -- It counts the calls of the adversary and those of the extraction.
    --
    -- The extraction hashes every node of the padded tree of each value.
    --
    -- So for a type with a list, `Q` grows with the capacity of the list.
    (budget : IsQueryBoundP (experiment (signingShape shape) (signingValues <$> adversary))
      (fun t => t.isRight = true) Q) :
    -- The root is computed with the oracle as the node hash.
    Pr{let z ← (simulateQ HashOracle.romImpl
        (experiment (signingShape shape) (signingValues <$> adversary))).run ∅}[
      -- A win also needs every variable-size count in the two objects to fit its 256-bit word.
      Wins (signingShape shape) z.1] ≤ Q * ((Q : ℝ≥0∞) / 2 ^ 256) :=
  prEvent_wins_le_two_pow _ _ budget

/-- Two messages of a lawful type with one signing root give a win on their signing values. -/
theorem wins_of_computeSigningRoot_eq {α : Type} [SszType α] [LawfulSszType α]
    {first second : α} {firstDomain secondDomain : Domain} {root : Root}
    -- Every variable-size count in both messages must fit its 256-bit word.
    (firstSized : CommitmentSized (desc α) (toValue first))
    (secondSized : CommitmentSized (desc α) (toValue second))
    -- The two pairs must differ.
    (differ : (first, firstDomain) ≠ (second, secondDomain))
    -- The signing root of the first message in its domain is `root`.
    (firstSigned : computeSigningRoot first firstDomain = .ok root)
    -- The signing root of the second message in its domain is `root` too.
    (secondSigned : computeSigningRoot second secondDomain = .ok root) :
    -- The signing values of the two messages, each with its domain.
    let values := signingValues ((toValue first, firstDomain), (toValue second, secondDomain))
    -- They win, with roots computed with SHA-256, not with the oracle.
    Wins (signingShape (desc α)) ⟨values.1, values.2,
      -- The step from SHA-256 to the oracle is the idealisation of the model, not a theorem.
      Serialization.Ssz.hashTreeRoot (signingShape (desc α)) values.1,
      Serialization.Ssz.hashTreeRoot (signingShape (desc α)) values.2⟩ := by
  -- The bound reads each pair of the adversary as its signing value.
  show Wins (signingShape (desc α))
    ⟨signingValue (toValue first) firstDomain, signingValue (toValue second) secondDomain,
      Serialization.Ssz.hashTreeRoot (signingShape (desc α))
        (signingValue (toValue first) firstDomain),
      Serialization.Ssz.hashTreeRoot (signingShape (desc α))
        (signingValue (toValue second) secondDomain)⟩
  obtain ⟨valuesDiffer, firstRooted, secondRooted⟩ :=
    signingValues_of_computeSigningRoot_eq differ firstSigned secondSigned
  refine wins_signingValue_iff.mpr ⟨LawfulSszType.wellFormed, LawfulSszType.fits first,
    LawfulSszType.fits second, firstSized, secondSized, ?_, ⟨root.toArray⟩, firstRooted,
    secondRooted⟩
  -- Equal pairs of values give equal signing values.
  intro same
  obtain ⟨valued, domained⟩ := Prod.mk.inj same
  exact valuesDiffer (by rw [valued, domained])

end EthLib.Consensus
