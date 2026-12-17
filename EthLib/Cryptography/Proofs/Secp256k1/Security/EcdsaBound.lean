module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.Refinement

/-!
# Proofs: the bound on a chosen-message forger of secp256k1 ECDSA

The bound on a chosen-message forger of the game applies to EthLib's ECDSA.

Applying it assumes the identity is a bijective random oracle.

Source: [Fersch, Kiltz, Poettering][fkp], §3.1, §4, Theorems 1 and 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open Secp256k1.Ecdsa Point OracleComp OracleSpec ENNReal

variable {M : Type} (H : M → Vector UInt8 32) [DecidableEq M]

/-- **The bound on a chosen-message forger of secp256k1 ECDSA.**

It is the bound of the game, with each hypothesis on the scheme proved for secp256k1.

The forger asks for `Π` or its inverse at most `q_Π` times, and for signatures at most `q_S` times.

The test of the inverse solver must agree with the search over the nonzero multiples of `g`.

That search is itself such a test, but not an efficient one.

It reaches EthLib's verification only if the identity behaves as a bijective random oracle.

The source notes in §1 that this heuristic fails at the bit level. -/
theorem forgeAdvantage_ecdsaScheme_le [UniformAnswerMeasure (Unit →ₒ Bits256)]
    {inImage : Bits256 → Bool} (hImage : ∀ α, inImage α = encodesPoint (ecdsaScheme H) α)
    (fuel : ℕ) (adversary : Adversary Scalar curve.Point Bits256 M) {qPerm qSign : ℕ}
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    let scheme := ecdsaScheme H
    let forger := keylessForger scheme fuel adversary
    forgeAdvantage scheme fuel adversary ≤
      ((qPerm + 1).choose 2 : ℝ≥0∞) / FinEnum.card Bits256 +
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g
            (inverseSolver scheme inImage forger)}[b = true] +
        (qPerm + 1 : ℝ≥0∞) / FinEnum.card Bits256 +
        ((qPerm + 1 : ℝ≥0∞) *
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme forger qPerm)}[
              b = true] +
            (qPerm + 1) * divisionAdvantage scheme (divisionReduction scheme forger qPerm))) ^
          (2⁻¹ : ℝ) +
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        conflictBound Scalar Bits256 fuel qPerm qSign :=
  forgeAdvantage_curveScheme_le laws Fp.modulus_lt_two_pow.le _ (ecdsaScheme_normalizeSign H)
    _ (by decide) toPoint_surjective hImage fuel adversary hPerm hSign

end EthLib.Cryptography.Secp256k1.Security
