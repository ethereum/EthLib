module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme
public import EthLib.Cryptography.Proofs.Secp256k1.Sign

/-!
# Proofs: EthLib's ECDSA verification is the verification of the game

EthLib's ECDSA is a GenDSA scheme.

With `Π` the identity, its verification is the game's, for `r` and `s` below `n`.

Applying a bound on the game to EthLib assumes the identity is a bijective random oracle.

Source: [Fersch, Kiltz, Poettering][fkp], §1, §3.1 (ECDSA as GenDSA), Definition 2 (b), Lemma 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256k1.Security

open Secp256k1.Ecdsa Point

/-- The scalars: the integers mod `n`, the prime order of the group of the curve. -/
abbrev Scalar := ZMod Fn.modulus

variable {M : Type}

/-- EthLib's ECDSA as a GenDSA scheme, for messages that `H` hashes to 32 bytes.

A message is what `H` hashes, such as a transaction.

With `H` the identity on digests, forging needs no signature.

Pick `a` and `b`, and let `t` be the conversion of `a g + b X`.

If `b`, `t` and `a g + b X` are nonzero, `(t, t / b)` is valid on each digest read as `a t / b`. -/
noncomputable def ecdsaScheme (H : M → Vector UInt8 32) : Scheme Scalar curve.Point Bits256 M :=
  -- The normal form of `s` is the low-s rule of [EIP-2](https://eips.ethereum.org/EIPS/eip-2).
  --
  -- GenDSA does not have it.
  --
  -- It is harmless: anyone can negate `s`, and the negation keeps a signature valid.
  --
  -- Opposite points share their `x` coordinate.
  --
  -- So negating `s` keeps a signature valid in the game too.
  --
  -- A message is hashed to 32 bytes, which are read big-endian as an integer mod `n`.
  curveScheme domain toPoint Fp.modulus_lt_two_pow.le (fun s => if isLowS s.val then s else -s)
    fun m => hashToInt (H m)

variable (H : M → Vector UInt8 32)

/-- The base point is not the identity. -/
theorem ecdsaScheme_g_ne_zero : (ecdsaScheme H).g ≠ 0 :=
  toPoint_generator_ne_zero

/-- Opposite points have the same `x` coordinate. -/
theorem ecdsaScheme_encodeNeg : (ecdsaScheme H).EncodeNeg := by
  exact curveScheme_encodeNeg laws _ _ _

/-- Two nonzero points with the same `x` coordinate are equal or opposite.

That is part (b) of Definition 2 of the source, which their Lemma 2 proves. -/
theorem ecdsaScheme_semiInjective : (ecdsaScheme H).SemiInjective := by
  exact curveScheme_semiInjective laws _ _ _ toPoint_surjective

/-- The low-s rule keeps `s` or negates it. -/
theorem ecdsaScheme_normalizeSign : (ecdsaScheme H).NormalizeSign := by
  intro s
  simp only [ecdsaScheme, curveScheme]
  split_ifs <;> simp

/-- EthLib's verification is the game's, with `Π` the identity, when `r` and `s` are below `n`.

The key is any pair: one off the curve maps to the identity, which both reject. -/
theorem ecdsa_verify_eq_verify_ecdsaScheme (q : Point) (m : M) (r s : Nat) :
    Ecdsa.verify q (H m) r s = (decide (r < Fn.modulus ∧ s < Fn.modulus) &&
      verify (ecdsaScheme H) (Equiv.refl Bits256) (toPoint q) m r s) := by
  -- The game draws `Π` uniformly, so a bound on it says nothing provable about `Π` the identity.
  --
  -- Applying it to EthLib assumes that the identity behaves as a bijective random oracle.
  --
  -- That is the heuristic of the source, which notes in §1 that it fails at the bit level.
  exact curve_verify_eq_verify_curveScheme laws Fp.modulus_lt_two_pow.le
    (fun s : Scalar => if isLowS s.val then s else -s) (fun m => hashToInt (H m))
    (fun _ hq => toPoint_eq_zero_of_isOnCurve_eq_false hq) q m r s

/-- EthLib's verification against the key of `sk` is the game's against the key `sk g`. -/
theorem ecdsa_verify_mul_generator_eq_verify_ecdsaScheme (sk : Fn) (m : M) (r s : Nat) :
    Ecdsa.verify (mul sk generator) (H m) r s = (decide (r < Fn.modulus ∧ s < Fn.modulus) &&
      verify (ecdsaScheme H) (Equiv.refl Bits256) (Fn.toZMod sk • (ecdsaScheme H).g) m r s) := by
  rw [ecdsa_verify_eq_verify_ecdsaScheme, toPoint_mul' _ isOnCurve_generator]
  rfl

/-- Every signature from EthLib's signing is the game's signature from some nonzero nonce.

EthLib draws the nonce by [RFC 6979](https://www.rfc-editor.org/rfc/rfc6979#section-3.2).

The game draws it uniformly.

The theorem does not say which nonce, and drops the recovery bit, which the game has no use for.

Any valid low-s signature has such a nonce, so this is correctness of signing in the game's terms.

It says nothing about how the nonces are drawn. -/
theorem exists_signNonce_of_sign {sk r s : Fn} {odd : Bool} {m : M}
    (h : Ecdsa.sign sk (H m) = .ok (r, s, odd)) :
    ∃ k : Scalar, k ≠ 0 ∧ signNonce (ecdsaScheme H) (Equiv.refl Bits256) (Fn.toZMod sk) m k =
      some (Fn.toZMod r, Fn.toZMod s) := by
  obtain ⟨-, s0, odd0, hw, hs⟩ := sign_spec h
  obtain ⟨k, x, y, hk, hR, -, hr, hr0, hs', hs0, -⟩ := signWith_spec hw
  refine ⟨Fn.toZMod k, toZMod_ne_zero hk, ?_⟩
  -- The signing of the curve is the game's signature of the same nonce, up to the low-s rule.
  have hsig := signNonce_curveScheme laws Fp.modulus_lt_two_pow.le
    (fun s : Scalar => if isLowS s.val then s else -s) (fun m => hashToInt (H m)) hk hR hr hr0 hs'
    hs0 (e := Fin.ofNat _ (hashToInt (H m))) (m := m) (d := sk)
    (toZMod_ofNat _).symm
  unfold ecdsaScheme
  rw [hsig]
  -- The low-s rule keeps `s0` when it is low, and negates it otherwise, as signing does.
  rcases hs with ⟨hl, hs1, -⟩ | ⟨hl, hs1, -⟩
  · have hl' : isLowS (Fn.toZMod s0).val = true := hl
    rw [hs1, ite_eq_left_of_eq_true _ _ (eq_true hl')]
  · have hl' : isLowS (Fn.toZMod s0).val = false := hl
    rw [hs1, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hl']; decide)), Fn.toZMod_neg]

end EthLib.Cryptography.Secp256k1.Security
