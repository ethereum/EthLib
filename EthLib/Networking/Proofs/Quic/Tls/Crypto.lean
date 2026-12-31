module

public import EthLib.Base.Proofs.Except
public import EthLib.Networking.Quic.Tls.Crypto
public import EthLib.Base.Proofs.Bytes
public import EthLib.Cryptography.Proofs.X25519.Agreement
public import EthLib.Cryptography.Proofs.Secp256r1.Encoding
public import EthLib.Cryptography.Proofs.Secp256r1.Sign
public import EthLib.Serialization.Proofs.Der

/-!
# Proofs: handshake cryptographic checks

X25519 and P-256 exchanges agree, and never fail between two honest key shares.

X25519 rejects an all-zero result, as RFC 9846 §7.4.2 requires.

No theorem here proves that the handshake is unforgeable.

CertificateVerify uses the certificate's key and the advertised P-256/SHA-256 scheme.
-/

@[expose] public section

namespace EthLib.Networking.Quic.Tls.Crypto

open EthLib.Base
open EthLib.Cryptography
open EthLib.Serialization

/-- A parsed private scalar is nonzero and retains its exact input integer. -/
theorem readScalar_eq_ok_iff (bytes : Vector UInt8 32) (error : Error) (scalar : Secp256r1.Fn) :
    readScalar bytes error = .ok scalar ↔
      scalar.val = ByteOrder.ofBE bytes.toList ∧ scalar ≠ 0 := by
  unfold readScalar
  dsimp only
  split
  · rename_i h
    simp only [Except.ok.injEq]
    constructor
    · intro he
      subst scalar
      constructor
      · rfl
      · intro hz
        have := congrArg Fin.val hz
        simp at this
        omega
    · rintro ⟨hv, _⟩
      exact Fin.ext hv.symm
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro ⟨hv, hn⟩
    have positive : 0 < scalar.val := Nat.pos_of_ne_zero fun hz => hn (Fin.ext hz)
    exact h ⟨by omega, by simp [← hv]⟩

/-- X25519 accepts exactly its nonzero shared output, without rewriting its bytes. -/
theorem sharedSecret_x25519_eq_ok_iff (privateKey peer output : Vector UInt8 32) :
    sharedSecret 0x001d privateKey (bytesOfVector peer) = .ok output ↔
      X25519.x25519 privateKey peer = output ∧ output ≠ Vector.replicate 32 0 := by
  simp [sharedSecret, bind_ok_iff, ensure_ok_iff, pure, Except.pure]
  constructor
  · rintro ⟨nonzero, rfl⟩
    exact ⟨rfl, nonzero⟩
  · rintro ⟨rfl, nonzero⟩
    exact ⟨nonzero, rfl⟩

/-- The all-zero X25519 output is never accepted, RFC 9846 §7.4.2. -/
theorem sharedSecret_x25519_nonzero (privateKey peer output : Vector UInt8 32)
    (accepted : sharedSecret 0x001d privateKey (bytesOfVector peer) = .ok output) :
    output ≠ Vector.replicate 32 0 :=
  (sharedSecret_x25519_eq_ok_iff privateKey peer output).mp accepted |>.2

/-- Two honest X25519 public shares give the same accepted result or the same rejection. -/
theorem sharedSecret_x25519_agree (a b : Vector UInt8 32) :
    sharedSecret 0x001d a (bytesOfVector (X25519.publicKey b)) =
      sharedSecret 0x001d b (bytesOfVector (X25519.publicKey a)) := by
  simp [sharedSecret, X25519.x25519_agree a b, bind, Except.bind]

/-- A P-256 key share is the uncompressed encoding of `d G`, for the scalar `d` of the key. -/
theorem keyShare_p256_eq_ok_iff (privateKey : Vector UInt8 32) (share : ByteArray) :
    keyShare 0x0017 privateKey = .ok share ↔
      ∃ (d : Secp256r1.Fn) (x y : Secp256r1.Fp), readScalar privateKey .privateKey = .ok d ∧
        Secp256r1.Point.mul d .generator = .affine x y ∧
        share = (Secp256r1.Point.affine x y).encodeUncompressed := by
  simp only [keyShare, show (0x0017 : Wire.CodePoint).val = 0x0017 from rfl,
    show (0x0017 : Nat) ≠ 0x001d from by decide, ↓reduceIte, bind_ok_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    split at h
    · cases h
    · rename_i x y hxy
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨d, x, y, hd, hxy, h.symm⟩
  · rintro ⟨d, x, y, hd, hxy, rfl⟩
    exact ⟨d, hd, by rw [hxy]; rfl⟩

/-- A P-256 key share succeeds for every key in `[1, n - 1]`, since `d G` is then not `O`. -/
theorem keyShare_p256_eq_ok_of_valid {privateKey : Vector UInt8 32} {d : Secp256r1.Fn}
    (hd : readScalar privateKey .privateKey = .ok d) :
    ∃ x y : Secp256r1.Fp, Secp256r1.Point.mul d .generator = .affine x y ∧
      keyShare 0x0017 privateKey = .ok (Secp256r1.Point.affine x y).encodeUncompressed := by
  obtain ⟨x, y, hxy⟩ :=
    Secp256r1.Point.exists_mul_generator_eq_affine ((readScalar_eq_ok_iff _ _ _).mp hd).2
  exact ⟨x, y, hxy, (keyShare_p256_eq_ok_iff _ _).mpr ⟨d, x, y, hd, hxy, rfl⟩⟩

/-- P-256 ECDHE returns the secret of SEC 1 v2 §3.3.1 exactly when these hold.

The key reads as a big-endian scalar `d` in `[1, n - 1]`, for the order `n` of the generator.

The share decodes to an uncompressed point `Q` of the curve.

The point `d Q` is not the point at infinity, and the output is its x-coordinate in 32 octets. -/
theorem sharedSecret_p256_eq_ok_iff (privateKey : Vector UInt8 32) (peer : ByteArray)
    (output : Vector UInt8 32) :
    sharedSecret 0x0017 privateKey peer = .ok output ↔
      ∃ (d : Secp256r1.Fn) (q : Secp256r1.Point) (x y : Secp256r1.Fp),
        readScalar privateKey .privateKey = .ok d ∧
        Secp256r1.Point.decodeUncompressed peer = some q ∧
        Secp256r1.Point.mul d q = .affine x y ∧ output = coordinate x := by
  simp only [sharedSecret, show (0x0017 : Wire.CodePoint).val = 0x0017 from rfl,
    show (0x0017 : Nat) ≠ 0x001d from by decide, ↓reduceIte, bind_ok_iff, readP256Share]
  constructor
  · rintro ⟨d, hd, q, hq, h⟩
    split at hq
    · rename_i q' hq'
      simp only [Except.ok.injEq] at hq
      subst hq
      split at h
      · cases h
      · rename_i x y hxy
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨d, q', x, y, hd, hq', hxy, h.symm⟩
    · cases hq
  · rintro ⟨d, q, x, y, hd, hq, hxy, rfl⟩
    exact ⟨d, hd, q, by rw [hq], by rw [hxy]; rfl⟩

/-- P-256 ECDHE succeeds for every key in `[1, n - 1]` and every share that decodes.

The point `d Q` is then never the point at infinity, since the cofactor is 1 and `n` is prime. -/
theorem sharedSecret_p256_eq_ok_of_valid {privateKey : Vector UInt8 32} {peer : ByteArray}
    {d : Secp256r1.Fn} {q : Secp256r1.Point} (hd : readScalar privateKey .privateKey = .ok d)
    (hq : Secp256r1.Point.decodeUncompressed peer = some q) :
    ∃ x y : Secp256r1.Fp, Secp256r1.Point.mul d q = .affine x y ∧
      sharedSecret 0x0017 privateKey peer = .ok (coordinate x) := by
  obtain ⟨qx, qy, rfl, on, -⟩ := Secp256r1.Point.decodeUncompressed_eq_some_iff.mp hq
  cases hm : Secp256r1.Point.mul d (.affine qx qy) with
  | infinity =>
    exact absurd hm (Secp256r1.Point.mul_ne_infinity ((readScalar_eq_ok_iff _ _ _).mp hd).2 on
      (by simp))
  | affine x y =>
    exact ⟨x, y, rfl, (sharedSecret_p256_eq_ok_iff _ _ _).mpr ⟨d, _, x, y, hd, hq, hm, rfl⟩⟩

/-- Two honest P-256 key shares give both peers the same accepted shared secret.

It is the x-coordinate of `(d e) G`, for the scalars `d` and `e` of the two keys. -/
theorem sharedSecret_p256_agree {a b : Vector UInt8 32} {shareA shareB : ByteArray}
    (madeA : keyShare 0x0017 a = .ok shareA) (madeB : keyShare 0x0017 b = .ok shareB) :
    ∃ (d e : Secp256r1.Fn) (x y : Secp256r1.Fp),
      readScalar a .privateKey = .ok d ∧ readScalar b .privateKey = .ok e ∧
      Secp256r1.Point.mul (d * e) .generator = .affine x y ∧
      sharedSecret 0x0017 a shareB = .ok (coordinate x) ∧
      sharedSecret 0x0017 b shareA = .ok (coordinate x) := by
  obtain ⟨d, xa, ya, hd, ha, rfl⟩ := (keyShare_p256_eq_ok_iff a shareA).mp madeA
  obtain ⟨e, xb, yb, he, hb, rfl⟩ := (keyShare_p256_eq_ok_iff b shareB).mp madeB
  have onA := Secp256r1.Point.isOnCurve_mul d Secp256r1.Point.isOnCurve_generator
  have onB := Secp256r1.Point.isOnCurve_mul e Secp256r1.Point.isOnCurve_generator
  -- Each share decodes to the point it encodes.
  have decodedA := Secp256r1.Point.decodeUncompressed_encodeUncompressed (ha ▸ onA)
  have decodedB := Secp256r1.Point.decodeUncompressed_encodeUncompressed (hb ▸ onB)
  -- Both peers compute `(d e) G`, which is not the point at infinity, since `d e ≠ 0`.
  have nonzero : d * e ≠ 0 := by
    have inj := Secp256r1.Fn.toZMod.injective
    rw [Ne, ← map_eq_zero_iff _ inj, map_mul]
    exact mul_ne_zero ((map_ne_zero_iff _ inj).mpr ((readScalar_eq_ok_iff a _ d).mp hd).2)
      ((map_ne_zero_iff _ inj).mpr ((readScalar_eq_ok_iff b _ e).mp he).2)
  obtain ⟨x, y, hxy⟩ := Secp256r1.Point.exists_mul_generator_eq_affine nonzero
  have sideA : Secp256r1.Point.mul d (.affine xb yb) = .affine x y := by
    rw [← hb, Secp256r1.Point.mul_mul d e Secp256r1.Point.isOnCurve_generator, hxy]
  have sideB : Secp256r1.Point.mul e (.affine xa ya) = .affine x y := by
    rw [← ha, Secp256r1.Point.mul_mul e d Secp256r1.Point.isOnCurve_generator, mul_comm, hxy]
  exact ⟨d, e, x, y, hd, he, hxy,
    (sharedSecret_p256_eq_ok_iff a _ _).mpr ⟨d, _, x, y, hd, decodedB, sideA, rfl⟩,
    (sharedSecret_p256_eq_ok_iff b _ _).mpr ⟨e, _, x, y, he, decodedA, sideB, rfl⟩⟩

/-- An X25519 key share is the public key, for every secret, RFC 9846 §4.3.8.2. -/
theorem keyShare_x25519_eq_ok (secret : Vector UInt8 32) :
    keyShare 0x001d secret = .ok (bytesOfVector (X25519.publicKey secret)) :=
  rfl

/-- Only X25519 and P-256 give a key share. -/
private theorem group_eq_of_keyShare {group : Wire.CodePoint} {secret : Vector UInt8 32}
    {share : ByteArray} (made : keyShare group secret = .ok share) :
    group = 0x001d ∨ group = 0x0017 := by
  by_cases x25519 : group.val = 0x001d
  · exact .inl (Fin.ext x25519)
  by_cases p256 : group.val = 0x0017
  · exact .inr (Fin.ext p256)
  · simp [keyShare, x25519, p256] at made

/-- A key share has 32 bytes for X25519 and 65 for P-256. -/
theorem size_keyShare {group : Wire.CodePoint} {secret : Vector UInt8 32} {share : ByteArray}
    (made : keyShare group secret = .ok share) :
    share.size = if group = 0x001d then 32 else 65 := by
  rcases group_eq_of_keyShare made with rfl | rfl
  · rw [keyShare_x25519_eq_ok, Except.ok.injEq] at made
    exact made ▸ size_bytesOfVector _
  · obtain ⟨_, x, y, _, _, rfl⟩ := (keyShare_p256_eq_ok_iff _ _).mp made
    exact Secp256r1.Point.size_encodeUncompressed x y

/-- Two honest key shares of one group give both peers the same accepted shared secret.

So ECDHE never fails between two honest peers, for X25519 as for P-256. -/
theorem sharedSecret_agree {group : Wire.CodePoint} {a b : Vector UInt8 32}
    {shareA shareB : ByteArray} (madeA : keyShare group a = .ok shareA)
    (madeB : keyShare group b = .ok shareB) :
    ∃ shared, sharedSecret group a shareB = .ok shared ∧
      sharedSecret group b shareA = .ok shared := by
  rcases group_eq_of_keyShare madeA with rfl | rfl
  · rw [keyShare_x25519_eq_ok, Except.ok.injEq] at madeA madeB
    subst madeA madeB
    -- X25519 rejects only the all-zero output, which an honest public key never gives.
    simp only [← sharedSecret_x25519_agree a b, and_self]
    exact ⟨_, (sharedSecret_x25519_eq_ok_iff ..).mpr ⟨rfl, X25519.x25519_publicKey_ne_zero a b⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, resultA, resultB⟩ := sharedSecret_p256_agree madeA madeB
    exact ⟨_, resultA, resultB⟩

/-- The 32-octet coordinate encoding is injective on P-256 field elements. -/
private theorem coordinate_inj {u v : Secp256r1.Fp} (same : coordinate u = coordinate v) :
    u = v :=
  -- A field element is below `p`, and `p < 256 ^ 32`, so its 32 big-endian octets determine it.
  Fin.ext (ByteOrder.toBE_inj (Nat.lt_trans u.isLt (by decide))
    (Nat.lt_trans v.isLt (by decide)) same)

/-- Under a valid key, a share gives the secret of a curve point `P` exactly when it encodes ±P. -/
theorem sharedSecret_p256_eq_iff {a : Vector UInt8 32} {d : Secp256r1.Fn}
    {x y : Secp256r1.Fp} {peer : ByteArray}
    -- The private key reads as a valid nonzero scalar.
    (key : readScalar a .privateKey = .ok d)
    -- The reference point lies on the P-256 curve.
    (onCurve : (Secp256r1.Point.affine x y).isOnCurve = true) :
    -- The peer share yields the same shared secret as the reference point.
    sharedSecret 0x0017 a peer =
      sharedSecret 0x0017 a (Secp256r1.Point.affine x y).encodeUncompressed ↔
      -- Either the peer sends the same uncompressed point,
      peer = (Secp256r1.Point.affine x y).encodeUncompressed ∨
      -- or it sends the negated point with the same x-coordinate.
      peer = (Secp256r1.Point.affine x (-y)).encodeUncompressed := by
  have nonzero : d ≠ 0 := ((readScalar_eq_ok_iff a _ d).mp key).2
  have onNeg : (Secp256r1.Point.affine x (-y)).isOnCurve = true :=
    Secp256r1.laws.isOnCurve_neg onCurve
  obtain ⟨X, Y, mulRef, honest⟩ := sharedSecret_p256_eq_ok_of_valid key
    (Secp256r1.Point.decodeUncompressed_encodeUncompressed onCurve)
  -- The negated point gives the negated product: `d (-P) = -(d P)`.
  have mulNeg : Secp256r1.Point.mul d (.affine x (-y)) = .affine X (-Y) := by
    have step : Secp256r1.Point.mul d (.affine x (-y)) = -Secp256r1.Point.mul d (.affine x y) :=
      Secp256r1.Point.mul_neg_eq_neg_mul d onCurve
    rw [mulRef] at step
    exact step
  rw [honest]
  constructor
  · intro same
    obtain ⟨d', q, x', y', key', decoded, mulPeer, coordEq⟩ :=
      (sharedSecret_p256_eq_ok_iff a peer (coordinate X)).mp same
    rw [key] at key'
    cases key'
    -- Equal coordinate octets give the two products one x-coordinate `X`.
    obtain rfl : X = x' := coordinate_inj coordEq
    obtain ⟨qx, qy, rfl, onQ, peerEq⟩ := Secp256r1.Point.decodeUncompressed_eq_some_iff.mp decoded
    have mulRefOn : (Secp256r1.Point.affine X Y).isOnCurve = true :=
      mulRef ▸ Secp256r1.Point.isOnCurve_mul d onCurve
    have mulPeerOn : (Secp256r1.Point.affine X y').isOnCurve = true :=
      mulPeer ▸ Secp256r1.Point.isOnCurve_mul d onQ
    -- Two curve points with one x-coordinate have y-coordinates equal up to sign.
    rcases Secp256r1.laws.y_eq_or_eq_neg mulRefOn mulPeerOn with rfl | rfl
    -- A nonzero scalar is injective on the curve, so the peer point is `P` or `-P`.
    · exact Or.inl (peerEq.trans (congrArg Secp256r1.Point.encodeUncompressed
        ((Secp256r1.Point.mul_inj nonzero onQ onCurve).mp (mulPeer.trans mulRef.symm))))
    · exact Or.inr (peerEq.trans (congrArg Secp256r1.Point.encodeUncompressed
        ((Secp256r1.Point.mul_inj nonzero onQ onNeg).mp (mulPeer.trans mulNeg.symm))))
  · rintro (rfl | rfl)
    · exact honest
    · exact (sharedSecret_p256_eq_ok_iff a _ (coordinate X)).mpr
        ⟨d, Secp256r1.Point.affine x (-y), X, -Y, key,
          Secp256r1.Point.decodeUncompressed_encodeUncompressed onNeg, mulNeg, rfl⟩

/-- CertificateVerify checks both the P-256/SHA-256 identifier and its strict DER signature. -/
theorem verifyCertificateVerify_eq_true_iff (algorithm : Wire.CodePoint)
    (spki content signature : ByteArray) :
    verifyCertificateVerify algorithm spki content signature = true ↔
      algorithm.val = 0x0403 ∧ Libp2p.Tls.verifyP256 spki content signature = true := by
  simp [verifyCertificateVerify]

/-- With a key in range, signing returns the DER signature, or fails when no nonce is usable. -/
theorem signCertificateVerify_eq_of_readScalar {privateKey : Vector UInt8 32}
    {secret : Secp256r1.Fn} (content : ByteArray)
    (key : readScalar privateKey .privateKey = .ok secret) :
    signCertificateVerify 0x0403 privateKey content =
      match Secp256r1.Ecdsa.sign secret (Hash.Sha256.hash32 content) with
      | none => .error .nonce
      | some (r, s) => .ok (Der.encodeEcdsaSignature r.val s.val) := by
  simp only [signCertificateVerify, ensure, show (0x0403 : Wire.CodePoint).val = 0x0403 from rfl,
    ↓reduceIte, key, ok_bind]
  rfl

/-- A generated CertificateVerify verifies under the matching P-256 certificate key. -/
theorem verifyCertificateVerify_signCertificateVerify (privateKey : Vector UInt8 32)
    (content signature spki : ByteArray) (secret : Secp256r1.Fn)
    (key : readScalar privateKey .privateKey = .ok secret)
    (publicKey : Libp2p.Tls.readP256 spki = .ok (Secp256r1.Point.mul secret .generator))
    (signed : signCertificateVerify 0x0403 privateKey content = .ok signature) :
    verifyCertificateVerify 0x0403 spki content signature = true := by
  cases hs : Secp256r1.Ecdsa.sign secret (Hash.Sha256.hash32 content) with
  | none =>
    simp [signCertificateVerify, ensure, key, hs, bind, Except.bind] at signed
  | some rs =>
    obtain ⟨r, s⟩ := rs
    have sig : Der.encodeEcdsaSignature r.val s.val = signature := by
      simpa [signCertificateVerify, ensure, key, hs, bind, Except.bind, pure, Except.pure] using
        signed
    subst signature
    have verified := Secp256r1.Ecdsa.verify_sign_of_sign hs
    -- Signing returns nonzero scalars, so the DER sequence decodes back to them.
    have hd := ((readScalar_eq_ok_iff privateKey .privateKey secret).mp key).2
    simp only [Secp256r1.Ecdsa.sign, hd, ↓reduceIte] at hs
    obtain ⟨k, x, y, -, -, rfl, hr0, -, hs0⟩ := Secp256r1.Ecdsa.signWith_spec hs
    have decoded :=
      EthLib.Serialization.Proofs.Der.decodeEcdsaScalars_eq_some_iff.mpr
        ⟨Nat.pos_of_ne_zero (fun hz => hr0 (Fin.ext hz)), Nat.lt_trans (Fin.isLt _) (by decide),
          Nat.pos_of_ne_zero (fun hz => hs0 (Fin.ext hz)), Nat.lt_trans (Fin.isLt _) (by decide),
          rfl⟩
    simp only [verifyCertificateVerify, show (0x0403 : Wire.CodePoint).val = 0x0403 from rfl,
      beq_self_eq_true, Bool.true_and, Libp2p.Tls.verifyP256, publicKey, decoded]
    exact verified

end EthLib.Networking.Quic.Tls.Crypto
