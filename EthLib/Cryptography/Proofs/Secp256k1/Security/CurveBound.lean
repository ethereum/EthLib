module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.ChosenMessageBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme

/-!
# Proofs: the bound on a chosen-message forger of ECDSA over a curve

The bound on a chosen-message forger of the game applies to ECDSA over a curve that meets the laws.

Each curve brings its laws, the normal form of `s` that its signing applies, and a prime order.

It also brings a field of at most `2^256` elements and an order above 2.

Each group element is the image of a point of the curve.

Source: [Fersch, Kiltz, Poettering][fkp], §3.1, §4, Theorems 1 and 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open Cryptography.Ecdsa ShortWeierstrass OracleComp OracleSpec ENNReal

/-- **The bound on a chosen-message forger of ECDSA over a curve.** -/
theorem forgeAdvantage_curveScheme_le
    -- The field size `p`, the prime order `n`, the group `E` and the messages `M`.
    {p n : Nat} [NeZero p] [Fact n.Prime] [Params (Fin p)]
    {E M : Type} [AddCommGroup E] [Module (ZMod n) E] [DecidableEq E] [DecidableEq M]
    [UniformAnswerMeasure (Unit →ₒ Bits256)]
    -- The curve, the map of its points to the group, and the reading of its scalars.
    {C : Curve p n} {toPoint : Point (Fin p) → E} {toZMod : Fin n ≃+* ZMod n}
    -- The curve meets its laws through these maps.
    (hC : C.Laws toPoint toZMod)
    -- The field has at most `2^256` elements.
    (hp : p ≤ 2 ^ 256)
    -- The function `normalize` is the normal form of `s` that signing applies.
    (normalize : ZMod n → ZMod n)
    -- The normal form keeps or negates `s`.
    (hnorm : ∀ s, normalize s = s ∨ normalize s = -s)
    -- The function `H` hashes a message to an integer.
    (H : M → Nat)
    -- The order is above 2.
    (h2 : 2 < n)
    -- Each group element is the image of a point of the curve.
    (hsurj : ∀ X : E, ∃ P : Point (Fin p), P.isOnCurve = true ∧ toPoint P = X)
    -- The function `inImage` is the test of the inverse solver.
    {inImage : Bits256 → Bool}
    -- The test agrees with the search over the nonzero multiples of `g`, an inefficient test.
    (hImage : ∀ α, inImage α = encodesPoint (curveScheme C toPoint hp normalize H) α)
    -- The signer tries at most `fuel` nonces per message.
    (fuel : ℕ)
    -- The forger, and its two query bounds `q_Π` and `q_S`.
    (adversary : Adversary (ZMod n) E Bits256 M) {qPerm qSign : ℕ}
    -- On every key, it asks for `Π` or its inverse at most `q_Π` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, it asks for signatures at most `q_S` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- ECDSA over the curve, as a scheme of the game.
    let scheme := curveScheme C toPoint hp normalize H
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
        conflictBound (ZMod n) Bits256 fuel qPerm qSign := by
  -- `2` is nonzero mod `n`, as `n` is above `2`.
  have h2' : (2 : ZMod n) ≠ 0 := by
    intro h
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  -- It is the bound of the game, with each hypothesis on the scheme proved from the curve's laws.
  exact forgeAdvantage_le hImage (curveScheme_g_ne_zero hC hp normalize H) h2'
    (curveScheme_semiInjective hC hp normalize H hsurj) (curveScheme_encodeNeg hC hp normalize H)
    hnorm fuel adversary hPerm hSign

end EthLib.Cryptography.Secp256k1.Security
