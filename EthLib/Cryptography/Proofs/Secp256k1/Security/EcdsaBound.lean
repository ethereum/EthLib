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

/-- **The bound on a chosen-message forger of secp256k1 ECDSA.** -/
theorem forgeAdvantage_ecdsaScheme_le [UniformAnswerMeasure (Unit →ₒ Bits256)]
    -- The test of the inverse solver agrees with the search over the nonzero multiples of `g`.
    {inImage : Bits256 → Bool} (hImage : ∀ α, inImage α = encodesPoint (ecdsaScheme H) α)
    -- The signer tries at most `fuel` nonces per message.
    (fuel : ℕ)
    -- The forger, and its two query bounds `q_Π` and `q_S`.
    (adversary : Adversary Scalar curve.Point Bits256 M) {qPerm qSign : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q_Π` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, it asks for signatures at most `q_S` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- ECDSA over secp256k1 with the hash `H`, as a scheme of the game.
    let scheme := ecdsaScheme H
    -- The key-only forger built from the forger, which the next two solvers and the reduction use.
    let forger := keylessForger scheme fuel adversary
    -- With `Π` drawn uniformly, the advantage of the forger is at most the following sum.
    forgeAdvantage scheme fuel adversary ≤
      -- The key-only forger's bound adds `C(q_Π + 1, 2) / |A|`.
      ((qPerm + 1).choose 2 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- It adds the advantage of the inverse solver of the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g
            (inverseSolver scheme inImage forger)}[b = true] +
        -- It adds `(q_Π + 1) / |A|`.
        (qPerm + 1 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- It adds the square root of `q_Π + 1` times a sum of two terms.
        ((qPerm + 1 : ℝ≥0∞) *
          -- The advantage of the forward solver of the discrete logarithm, which works from a fork.
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme forger qPerm)}[
              b = true] +
            -- And `q_Π + 1` times the advantage of the reduction to division resistance.
            (qPerm + 1) * divisionAdvantage scheme (divisionReduction scheme forger qPerm))) ^
          (2⁻¹ : ℝ) +
        -- The advantage of the solver of the discrete logarithm built from the forger.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        -- The advantage of the collision finder built from the forger.
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        -- The bound on a conflict in the cache of `Π`.
        conflictBound Scalar Bits256 fuel qPerm qSign :=
  -- It is the bound of the game, with each hypothesis on the scheme proved for secp256k1.
  --
  -- The search over the nonzero multiples of `g` is itself such a test, but not an efficient one.
  --
  -- It reaches EthLib's verification only if the identity behaves as a bijective random oracle.
  --
  -- The source notes in §1 that this heuristic fails at the bit level.
  forgeAdvantage_curveScheme_le laws Fp.modulus_lt_two_pow.le _ (ecdsaScheme_normalizeSign H)
    _ (by decide) toPoint_surjective hImage fuel adversary hPerm hSign

end EthLib.Cryptography.Secp256k1.Security
