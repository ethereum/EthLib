module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme
public import EthLib.Cryptography.Proofs.Secp256r1.Sign

/-!
# Proofs: the security of ECDSA over P-256

P-256 ECDSA is a GenDSA scheme, for messages that a hash maps to 32 bytes.

With `Π` the identity, its verification is the game's, for `r` and `s` below `n`.

The bound on a chosen-message forger of the game holds for it, with the image test as a hypothesis.

It reaches EthLib only if the identity behaves as a bijective random oracle.

P-256 has no low-s rule, so the normal form of `s` is the identity.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], §3.1, §4, Theorems 1 and 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256r1.Security

open Secp256k1.Security OracleComp OracleSpec ENNReal Point

variable {M : Type}

/-- P-256 ECDSA as a GenDSA scheme, for messages that `H` hashes to 32 bytes.

A message is what `H` hashes, such as the signed data of a WebAuthn assertion.

TLS 1.3 signs one in its CertificateVerify message ([RFC 8446 §4.4.3][rfc8446]).

With `H` the identity on digests, forging needs no signature.

[rfc8446]: https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3 -/
noncomputable def ecdsaScheme (H : M → Vector UInt8 32) :
    Scheme (ZMod Fn.modulus) curve.Point Bits256 M :=
  -- The hash is read as a big-endian integer, as signing and verification read it.
  --
  -- P-256 has no low-s rule, so the normal form of `s` is the identity.
  curveScheme domain toPoint (by decide) id fun m => Base.ByteOrder.ofBE (H m).toList

variable (H : M → Vector UInt8 32)

/-- The base point is not the identity. -/
theorem ecdsaScheme_g_ne_zero : (ecdsaScheme H).g ≠ 0 :=
  curveScheme_g_ne_zero laws _ _ _

/-- Opposite points have the same `x` coordinate. -/
theorem ecdsaScheme_encodeNeg : (ecdsaScheme H).EncodeNeg :=
  curveScheme_encodeNeg laws _ _ _

/-- Two nonzero points with the same `x` coordinate are equal or opposite. -/
theorem ecdsaScheme_semiInjective : (ecdsaScheme H).SemiInjective :=
  curveScheme_semiInjective laws _ _ _ toPoint_surjective

/-- The normal form keeps `s`. -/
theorem ecdsaScheme_normalizeSign : (ecdsaScheme H).NormalizeSign :=
  fun _ => Or.inl rfl

/-- EthLib's verification is the game's, with `Π` the identity, when `r` and `s` are below `n`.

The key is any pair: one off the curve maps to the identity, which both reject. -/
theorem verify_eq_verify_ecdsaScheme (q : Point) (m : M) (r s : Nat) :
    Secp256r1.verify q (Base.ByteOrder.ofBE (H m).toList) r s =
      (decide (r < Fn.modulus ∧ s < Fn.modulus) &&
        Secp256k1.Security.verify (ecdsaScheme H) (Equiv.refl Bits256) (toPoint q) m r s) := by
  -- The game draws `Π` uniformly, so a bound on it says nothing provable about `Π` the identity.
  --
  -- Applying it to EthLib assumes that the identity behaves as a bijective random oracle.
  unfold ecdsaScheme
  exact curve_verify_eq_verify_curveScheme laws _ id (fun m => Base.ByteOrder.ofBE (H m).toList)
    (fun _ hq => ShortWeierstrass.Point.toPoint_eq_zero_of_isOnCurve_eq_false embedding hq)
    q m r s

/-- Every signature from EthLib's signing is the game's signature from some nonzero nonce.

EthLib draws the nonce by [RFC 6979 §3.2][rfc6979].

The game draws it uniformly.

The theorem does not say which nonce, and says nothing about how the nonces are drawn.

[rfc6979]: https://www.rfc-editor.org/rfc/rfc6979#section-3.2 -/
theorem exists_signNonce_of_sign {d r s : Fn} {m : M} (h : Ecdsa.sign d (H m) = some (r, s)) :
    ∃ k : ZMod Fn.modulus, k ≠ 0 ∧
      signNonce (ecdsaScheme H) (Equiv.refl Bits256) (Fn.toZMod d) m k =
        some (Fn.toZMod r, Fn.toZMod s) := by
  -- Signing runs the generic loop, whose result exposes the nonce it used.
  unfold Ecdsa.sign at h
  split at h
  · cases h
  obtain ⟨k, x, y, hk, hR, hr, hr0, hs, hs0⟩ := Ecdsa.signWith_spec h
  refine ⟨Fn.toZMod k, fun h0 => hk (Fn.toZMod.injective (h0.trans (map_zero _).symm)), ?_⟩
  exact signNonce_curveScheme laws _ _ _ hk hR hr hr0 hs hs0
    (EthLib.Cryptography.Ecdsa.Curve.toZMod_ofNat Fn.toZMod _).symm

variable [DecidableEq M]

/-- **The bound on a chosen-message forger of P-256 ECDSA.**

It is the bound of the game, with each hypothesis on the scheme proved for P-256.

The search over the nonzero multiples of `g` is a test of the image, but not an efficient one.

It reaches EthLib's verification only if the identity behaves as a bijective random oracle.

The source notes in §1 that this heuristic fails at the bit level. -/
theorem forgeAdvantage_ecdsaScheme_le [UniformAnswerMeasure (Unit →ₒ Bits256)]
    -- The test of the inverse solver agrees with the search over the nonzero multiples of `g`.
    {inImage : Bits256 → Bool} (hImage : ∀ α, inImage α = encodesPoint (ecdsaScheme H) α)
    -- The bound on the nonces that one signing query tries.
    (fuel : ℕ)
    -- The forger, and its two query bounds.
    (adversary : Adversary (ZMod Fn.modulus) curve.Point Bits256 M) {qPerm qSign : ℕ}
    -- On every key, the forger asks for `Π` or its inverse at most `qPerm` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, the forger asks for signatures at most `qSign` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- The scheme is P-256 ECDSA with the hash `H`.
    let scheme := ecdsaScheme H
    -- The key-only forger is built from the chosen-message forger.
    let forger := keylessForger scheme fuel adversary
    -- The advantage of the chosen-message forger is at most the sum of the terms below.
    forgeAdvantage scheme fuel adversary ≤
      -- The first term is `C(qPerm + 1, 2) / 2^256`.
      ((qPerm + 1).choose 2 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- Add the chance that the inverse solver finds the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g
            (inverseSolver scheme inImage forger)}[b = true] +
        -- Add `(qPerm + 1) / 2^256`.
        (qPerm + 1 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- Add the square root of the product of `qPerm + 1` and the sum of two terms.
        ((qPerm + 1 : ℝ≥0∞) *
          -- The first term is the chance that the forward solver finds the discrete logarithm.
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme forger qPerm)}[
              b = true] +
            -- The second term is `qPerm + 1` times the advantage of the reduction to division.
            (qPerm + 1) * divisionAdvantage scheme (divisionReduction scheme forger qPerm))) ^
          (2⁻¹ : ℝ) +
        -- Add the chance that the keyless solver finds the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        -- Add the advantage of the finder of hash collisions.
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        -- Add the bound on a conflict with a programmed value of `Π`.
        conflictBound (ZMod Fn.modulus) Bits256 fuel qPerm qSign :=
  forgeAdvantage_curveScheme_le laws (by decide) id (ecdsaScheme_normalizeSign H) _ (by decide)
    toPoint_surjective hImage fuel adversary hPerm hSign

end EthLib.Cryptography.Secp256r1.Security
