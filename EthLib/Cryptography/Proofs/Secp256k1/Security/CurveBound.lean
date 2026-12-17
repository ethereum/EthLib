module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.ChosenMessageBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme

/-!
# Proofs: the bound on a chosen-message forger of ECDSA over a curve

The bound on a chosen-message forger of the game applies to ECDSA over a curve that meets the laws.

Each curve brings its laws, the normal form of `s` that its signing applies, and a prime order.

It also brings a field below `2^256`, an order above 2, and a curve point for each group element.

Source: [Fersch, Kiltz, Poettering][fkp], §3.1, §4, Theorems 1 and 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open Cryptography.Ecdsa ShortWeierstrass OracleComp OracleSpec ENNReal

/-- **The bound on a chosen-message forger of ECDSA over a curve.**

It is the bound of the game, with each hypothesis on the scheme proved from the laws of the curve.

The curve needs a field below `2^256`, an order above 2, and a point for each group element.

The test of the image must still agree with the search over the nonzero multiples of `g`.

That search is itself such a test, but not an efficient one.

The bound holds in the bijective random oracle model, where `Π` is drawn uniformly. -/
theorem forgeAdvantage_curveScheme_le {p n : Nat} [NeZero p] [Fact n.Prime] [Params (Fin p)]
    {E M : Type} [AddCommGroup E] [Module (ZMod n) E] [DecidableEq E] [DecidableEq M]
    [UniformAnswerMeasure (Unit →ₒ Bits256)]
    {C : Curve p n} {toPoint : Point (Fin p) → E} {toZMod : Fin n ≃+* ZMod n}
    (hC : C.Laws toPoint toZMod) (hp : p ≤ 2 ^ 256) (normalize : ZMod n → ZMod n)
    (hnorm : ∀ s, normalize s = s ∨ normalize s = -s) (H : M → Nat) (h2 : 2 < n)
    (hsurj : ∀ X : E, ∃ P : Point (Fin p), P.isOnCurve = true ∧ toPoint P = X)
    {inImage : Bits256 → Bool}
    (hImage : ∀ α, inImage α = encodesPoint (curveScheme C toPoint hp normalize H) α) (fuel : ℕ)
    (adversary : Adversary (ZMod n) E Bits256 M) {qPerm qSign : ℕ}
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    let scheme := curveScheme C toPoint hp normalize H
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
        conflictBound (ZMod n) Bits256 fuel qPerm qSign := by
  -- `2` is nonzero mod `n`, as `n` is above `2`.
  have h2' : (2 : ZMod n) ≠ 0 := by
    intro h
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  exact forgeAdvantage_le hImage (curveScheme_g_ne_zero hC hp normalize H) h2'
    (curveScheme_semiInjective hC hp normalize H hsurj) (curveScheme_encodeNeg hC hp normalize H)
    hnorm fuel adversary hPerm hSign

end EthLib.Cryptography.Secp256k1.Security
