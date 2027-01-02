module

public import EthLib.Cryptography.Proofs.Secp256r1.Ecdsa
public import EthLib.Networking.Proofs.Libp2p.Tls
import EthLib.Cryptography.Proofs.Secp256r1.Encoding
import EthLib.Cryptography.Proofs.Secp256r1.Order
import EthLib.Serialization.Proofs.Der

/-!
# Proofs: libp2p TLS authentication completeness

Every pair of nonzero P-256 secret scalars admits a certificate that libp2p TLS accepts.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.Tls

open EthLib.Networking.Libp2p.Tls EthLib.Networking.Proofs.Libp2p.Tls
open EthLib.Serialization EthLib.Serialization.Proofs.Der EthLib.Base
open EthLib.Cryptography.Secp256r1 EthLib.Cryptography.Secp256r1.Point

/-! ## A DER writer for the proof -/

/-- The length octets of X.690 §§8.1.3.4, 8.1.3.5 and 10.1, for a length below `2 ^ 16`. -/
private def hd (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The encoding of a value: its tag, its length, its content. -/
private def tlv (t : UInt8) (c : List UInt8) : List UInt8 := t :: (hd c.length ++ c)

/-- The value that the reader returns for `tlv t c`. -/
private def val (t : UInt8) (c : List UInt8) : Der.Value :=
  { tag := t, content := ⟨c.toArray⟩, encoded := ⟨(tlv t c).toArray⟩ }

/-- The encodings of a list of values, one after the other. -/
private def cat (l : List (UInt8 × List UInt8)) : List UInt8 := l.flatMap fun p => tlv p.1 p.2

/-- A tag that the reader takes, and a content short enough for `hd`. -/
private def Good (p : UInt8 × List UInt8) : Prop :=
  p.1.toNat % 32 ≠ 31 ∧ p.1 ≠ 0 ∧ p.2.length < 65536

private theorem hd_length_le (n : Nat) : (hd n).length ≤ 3 := by
  unfold hd; split_ifs <;> simp

private theorem tlv_length_le (t : UInt8) (c : List UInt8) : (tlv t c).length ≤ c.length + 4 := by
  have := hd_length_le c.length
  simp only [tlv, List.length_cons, List.length_append]; omega

private theorem tlv_length_ge (t : UInt8) (c : List UInt8) : c.length + 2 ≤ (tlv t c).length := by
  have : 1 ≤ (hd c.length).length := by unfold hd; split_ifs <;> simp
  simp only [tlv, List.length_cons, List.length_append]; omega

private theorem toBE_one (n : Nat) :
    (EthLib.Base.ByteOrder.toBE 1 n).toList = [UInt8.ofNat n] := rfl

private theorem toBE_two (n : Nat) :
    (EthLib.Base.ByteOrder.toBE 2 n).toList = [UInt8.ofNat (n / 256), UInt8.ofNat n] := rfl

private theorem read_tlv {t : UInt8} {c rest : List UInt8} (low : t.toNat % 32 ≠ 31) (nz : t ≠ 0)
    (small : c.length < 65536) :
    Der.read ⟨(tlv t c ++ rest).toArray⟩ = .ok (val t c, ⟨rest.toArray⟩) := by
  refine read_ok_iff.mpr ⟨low, nz, by simp [val], ?_⟩
  have hsz : (val t c).content.size = c.length := by simp [val, ByteArray.size]
  rw [hsz]
  by_cases h1 : c.length < 128
  · exact .inl ⟨h1, by simp [val, tlv, hd, h1]⟩
  by_cases h2 : c.length < 256
  · exact .inr ⟨0, by omega, by omega, by omega, by omega, by
      rw [toBE_one]; simp [val, tlv, hd, h1, h2]⟩
  · exact .inr ⟨1, by omega, by omega, by omega, by omega, by
      rw [toBE_two]; simp [val, tlv, hd, h1, h2]⟩

private theorem children_cat (l : List (UInt8 × List UInt8)) (h : ∀ p ∈ l, Good p) :
    Der.children ⟨(cat l).toArray⟩ = .ok (l.map fun p => val p.1 p.2) := by
  induction l with
  | nil => exact children_empty
  | cons p l ih =>
    obtain ⟨low, nz, small⟩ := h p (by simp)
    have hr := read_tlv (rest := cat l) low nz small
    have hc : cat (p :: l) = tlv p.1 p.2 ++ cat l := by simp [cat]
    rw [hc, List.map_cons]
    exact children_eq_ok_cons_of_read hr (ih fun q hq => h q (by simp [hq]))

private theorem exact_tlv {t : UInt8} {c : List UInt8} (low : t.toNat % 32 ≠ 31) (nz : t ≠ 0)
    (small : c.length < 65536) : Der.exact t ⟨(tlv t c).toArray⟩ = .ok (val t c) := by
  have hr := read_tlv (rest := []) low nz small
  rw [List.append_nil] at hr
  exact exact_ok_iff.mpr ⟨⟨#[]⟩, readTag_ok_iff.mpr ⟨hr, rfl⟩, rfl⟩

private theorem fields_val (t : UInt8) (l : List (UInt8 × List UInt8)) (h : ∀ p ∈ l, Good p) :
    fields t (val t (cat l)) = .ok (l.map fun p => val p.1 p.2) := by
  have hc := children_cat l h
  delta fields
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr rfl, ?_⟩
  show liftDerError (Der.children ⟨(cat l).toArray⟩) = _
  rw [hc]
  rfl
/-! ## Signatures: every nonzero key signs every hash -/

private theorem mul_zero_generator : mul 0 generator = infinity :=
  (toPoint_eq_zero (isOnCurve_mul 0 isOnCurve_generator)).mp
    (by rw [toPoint_mul 0 isOnCurve_generator]; exact zero_nsmul _)

/-- A point on the curve other than `O` is `k G` for a nonzero `k`: a nonce that gives it. -/
private theorem exists_nonce {x y : Fp} (hp : (affine x y).isOnCurve = true) :
    ∃ k : Fn, k ≠ 0 ∧ mul k generator = affine x y := by
  obtain ⟨k, hk⟩ := exists_eq_mul_generator hp
  refine ⟨k, ?_, hk.symm⟩
  rintro rfl
  rw [mul_zero_generator] at hk
  cases hk

private theorem eq_zero_of_toZMod {z : Fn} (h : Fn.toZMod z = 0) : z = 0 :=
  Fn.toZMod.injective (h.trans (map_zero _).symm)

private theorem inv_mul_eq_zero {k z : Fn} (hk : k ≠ 0) (h : Fn.inv k * z = 0) : z = 0 := by
  have h' := congrArg Fn.toZMod h
  rw [map_mul, Fn.toZMod_inv, map_zero] at h'
  have hk' : Fn.toZMod k ≠ 0 := fun h0 => hk (eq_zero_of_toZMod h0)
  exact eq_zero_of_toZMod ((mul_eq_zero.mp h').resolve_left (inv_ne_zero hk'))

/-- Under every nonzero key, some pair `(r, s)` in range verifies on `e`.

Either the nonce of `G` or that of `2 G` yields a nonzero `s`. -/
private theorem exists_signature {d : Fn} (hd : d ≠ 0) (e : Nat) :
    ∃ r s : Nat, 0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧
      verify (mul d generator) e r s = true := by
  have fin : ∀ {x y : Fp} {k : Fn}, mul k generator = affine x y → x.val % Fn.modulus ≠ 0 →
      Fn.inv k * (Fin.ofNat _ e + Fin.ofNat _ (x.val % Fn.modulus) * d) ≠ 0 →
      ∃ r s : Nat, 0 < r ∧ r < 2 ^ 256 ∧ 0 < s ∧ s < 2 ^ 256 ∧
        verify (mul d generator) e r s = true := by
    intro x y k hR hr hs
    refine ⟨_, _, Nat.pos_of_ne_zero hr, ?_, ?_, ?_, verify_sign d k e hd hR hr hs⟩
    · exact lt_of_lt_of_le (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)
    · exact Nat.pos_of_ne_zero fun h0 => hs (Fin.ext h0)
    · exact lt_of_lt_of_le (Fin.isLt _) (by decide +kernel)
  obtain ⟨k1, hk1, hR1⟩ := exists_nonce
    (x := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296)
    (y := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5) isOnCurve_generator
  obtain ⟨k2, hk2, hR2⟩ := exists_nonce
    (x := 0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978)
    (y := 0x07775510DB8ED040293D9AC69F7430DBBA7DADE63CE982299E04B79D227873D1)
    (by decide +kernel)
  by_cases h1 : Fn.inv k1 * (Fin.ofNat _ e + Fin.ofNat _
      ((0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 : Fp).val
        % Fn.modulus) * d) = 0
  · by_cases h2 : Fn.inv k2 * (Fin.ofNat _ e + Fin.ofNat _
        ((0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978 : Fp).val
          % Fn.modulus) * d) = 0
    · exfalso
      have e1 := inv_mul_eq_zero hk1 h1
      have e2 := inv_mul_eq_zero hk2 h2
      have t1 := congrArg Fn.toZMod e1
      have t2 := congrArg Fn.toZMod e2
      rw [map_add, map_mul, map_zero] at t1 t2
      have h' : (Fn.toZMod (Fin.ofNat _
          ((0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 : Fp).val
            % Fn.modulus)) - Fn.toZMod (Fin.ofNat _
          ((0x7CF27B188D034F7E8A52380304B51AC3C08969E277F21B35A60B48FC47669978 : Fp).val
            % Fn.modulus))) * Fn.toZMod d = 0 := by
        linear_combination t1 - t2
      rcases mul_eq_zero.mp h' with h0 | h0
      · exact absurd (Fn.toZMod.injective (sub_eq_zero.mp h0)) (by decide +kernel)
      · exact hd (eq_zero_of_toZMod h0)
    · exact fin hR2 (by decide +kernel) h2
  · exact fin hR1 (by decide +kernel) h1

/-- The 26 octets before the point in the SubjectPublicKeyInfo of a P-256 key (RFC 5480). -/
private def pre26 : List UInt8 :=
  [0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
   0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00]

private theorem mk_toList (b : ByteArray) : (⟨b.data.toList.toArray⟩ : ByteArray) = b := by
  cases b; simp

private theorem readP256_pre {x y : Fp} (hp : (affine x y).isOnCurve = true) :
    readP256 ⟨(pre26 ++ (affine x y).encodeUncompressed.data.toList).toArray⟩
      = .ok (affine x y) :=
  readP256_eq_ok_iff.mpr ⟨_, decodeUncompressed_encodeUncompressed hp, by simp [pre26]⟩

private theorem sig_size {r s : Nat} {sig : ByteArray}
    (h : Der.decodeEcdsaScalars sig = some (r, s)) : sig.data.toList.length ≤ 72 := by
  obtain ⟨rb, sb, hr, hs, rfl⟩ := decodeEcdsaScalars_eq_some_iff_isEcdsaSignature.mp h
  have h1 := hr.2.2.2.2.1
  have h2 := hs.2.2.2.2.1
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.length_cons,
    List.length_append]
  omega

/-- Every nonzero key has a DER signature of every message that `verifyP256` accepts. -/
private theorem exists_sig {d : Fn} (hd : d ≠ 0) {x y : Fp} (hq : mul d generator = affine x y)
    (msg : ByteArray) : ∃ sig : ByteArray, sig.data.toList.length ≤ 72 ∧
      verifyP256 ⟨(pre26 ++ (affine x y).encodeUncompressed.data.toList).toArray⟩ msg sig
        = true := by
  obtain ⟨r, s, hr, hr', hs, hs', hv⟩ := exists_signature hd
    (EthLib.Base.ByteOrder.ofBE (EthLib.Cryptography.Hash.Sha256.hash32 msg).toList)
  have hdec : Der.decodeEcdsaScalars (Der.encodeEcdsaSignature r s) = some (r, s) :=
    decodeEcdsaScalars_eq_some_iff.mpr ⟨hr, hr', hs, hs', rfl⟩
  have hp : (affine x y).isOnCurve = true := hq ▸ isOnCurve_mul d isOnCurve_generator
  refine ⟨Der.encodeEcdsaSignature r s, sig_size hdec, ?_⟩
  delta verifyP256
  rw [readP256_pre hp, hdec]
  rw [hq] at hv
  exact hv
/-! ## The certificate -/

private def oidSig : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]
private def oidKey : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
private def oidCurve : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
private def oidCn : List UInt8 := [0x55, 0x04, 0x03]
private def oidLibp2p : List UInt8 := [0x2b, 0x06, 0x01, 0x04, 0x01, 0x83, 0xa2, 0x5a, 0x01, 0x01]
/-- The PrintableString `libp2p`. -/
private def cn : List UInt8 := [0x6c, 0x69, 0x62, 0x70, 0x32, 0x70]

/-- AlgorithmIdentifier of ecdsa-with-SHA256, parameters omitted (RFC 5758 §3.2). -/
private def algC : List UInt8 := cat [(6, oidSig)]
private def atvC : List UInt8 := cat [(6, oidCn), (0x13, cn)]
private def rdnC : List UInt8 := cat [(0x30, atvC)]
/-- The Name `CN=libp2p`. -/
private def nameC : List UInt8 := cat [(0x31, rdnC)]
private def t0 : List UInt8 := decimalBytes 2 (1970 % 100) ++ timeBytes 1 1 0 0 0
private def t1 : List UInt8 := decimalBytes 2 (2049 % 100) ++ timeBytes 12 31 23 59 59
/-- From `700101000000Z` through `491231235959Z`, the range of UTCTime (RFC 5280 §4.1.2.5.1). -/
private def validityC : List UInt8 := cat [(0x17, t0), (0x17, t1)]
private def keyAlgC : List UInt8 := cat [(6, oidKey), (6, oidCurve)]
private def spkiC (key : List UInt8) : List UInt8 := cat [(0x30, keyAlgC), (3, 0 :: key)]
/-- SignedKey of the libp2p Public Key Extension. -/
private def skC (hostKey hostSig : List UInt8) : List UInt8 := cat [(4, hostKey), (4, hostSig)]
private def extC (hostKey hostSig : List UInt8) : List UInt8 :=
  cat [(6, oidLibp2p), (1, [0xff]), (4, tlv 0x30 (skC hostKey hostSig))]
private def extsC (hostKey hostSig : List UInt8) : List UInt8 := cat [(0x30, extC hostKey hostSig)]
private def tbsC (key hostKey hostSig : List UInt8) : List UInt8 :=
  cat [(0xa0, tlv 2 [2]), (2, [1]), (0x30, algC), (0x30, nameC), (0x30, validityC),
    (0x30, nameC), (0x30, spkiC key), (0xa3, tlv 0x30 (extsC hostKey hostSig))]
private def certC (key hostKey hostSig certSig : List UInt8) : List UInt8 :=
  cat [(0x30, tbsC key hostKey hostSig), (0x30, algC), (3, 0 :: certSig)]

/-- The certificate that the reader returns. -/
private def certOf (key hostKey hostSig certSig : List UInt8) : Certificate :=
  { tbs := ⟨(tlv 0x30 (tbsC key hostKey hostSig)).toArray⟩
    spki := ⟨(tlv 0x30 (spkiC key)).toArray⟩
    issuer := ⟨(tlv 0x30 nameC).toArray⟩
    subject := ⟨(tlv 0x30 nameC).toArray⟩
    notBefore := 0
    notAfter := 2524607999
    extensions :=
      [{ oid := ⟨oidLibp2p.toArray⟩, critical := true
         value := ⟨(tlv 0x30 (skC hostKey hostSig)).toArray⟩ }]
    signatureAlgorithm := ⟨oidSig.toArray⟩
    signatureParameters := .empty
    signature := ⟨certSig.toArray⟩
    issuerUniqueId := false
    subjectUniqueId := false }

private theorem spki_eq {key : List UInt8} (hk : key.length = 65) :
    tlv 0x30 (spkiC key) = pre26 ++ key := by
  simp [spkiC, keyAlgC, cat, tlv, hd, hk, pre26, oidKey, oidCurve]

private theorem cat_one (t : UInt8) (c : List UInt8) : cat [(t, c)] = tlv t c := by simp [cat]

/-- An explicit list of non-empty base-128 arcs proves DER OID validity. -/
private theorem oidParts_ok {bytes : List UInt8} (parts : List (List UInt8))
    (hne : parts ≠ []) (hflat : bytes = parts.flatten)
    (hparts : ∀ p ∈ parts, p.head? ≠ some 128 ∧
      ∃ init last, p = init ++ [last] ∧ (∀ b ∈ init, 128 ≤ b.toNat) ∧ last.toNat < 128) :
    Der.oid (val 6 bytes) = .ok ⟨bytes.toArray⟩ :=
  oid_ok_iff.mpr ⟨rfl, rfl, parts, hne, hflat, hparts⟩

private theorem oidCn_ok : Der.oid (val 6 oidCn) = .ok ⟨oidCn.toArray⟩ :=
  oidParts_ok [[0x55], [0x04], [0x03]] (by decide) rfl (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, [], _, rfl, by simp, by decide⟩)

private theorem oidKey_ok : Der.oid (val 6 oidKey) = .ok ⟨oidKey.toArray⟩ :=
  oidParts_ok [[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x02], [0x01]] (by decide) rfl (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x02, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩)

private theorem oidLibp2p_ok : Der.oid (val 6 oidLibp2p) = .ok ⟨oidLibp2p.toArray⟩ :=
  oidParts_ok [[0x2b], [0x06], [0x01], [0x04], [0x01], [0x83, 0xa2, 0x5a], [0x01], [0x01]]
    (by decide) rfl (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, [], 0x2b, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x06, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x04, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0x83, 0xa2], 0x5a, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩)

private theorem oidSig_ok : Der.oid (val 6 oidSig) = .ok ⟨oidSig.toArray⟩ :=
  oidParts_ok [[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x04], [0x03], [0x02]] (by decide) rfl (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x04, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x03, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x02, rfl, by simp, by decide⟩)

private theorem oidCurve_valid : Der.validate (val 6 oidCurve) = .ok () :=
  (validate_oid_ok_iff rfl).mpr ⟨[[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x03], [0x01], [0x07]],
    by decide, rfl, by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x03, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x07, rfl, by simp, by decide⟩⟩
private theorem oidEq : ((⟨oidLibp2p.toArray⟩ : ByteArray) == libp2pOid) = true := by decide

private theorem alg_ok : readAlgorithm (val 0x30 algC) = .ok (⟨oidSig.toArray⟩, .empty) :=
  readAlgorithm_eq_ok_iff.mpr ⟨val 6 oidSig, oidSig_ok,
    .inl ⟨fields_val 0x30 [(6, oidSig)] 
      (by simp [Good]; decide), rfl⟩⟩

private theorem name_ok : readName (val 0x30 nameC) = .ok () := by
  refine readName_eq_ok_iff.mpr ⟨[val 0x31 rdnC], fields_val 0x30 [(0x31, rdnC)] 
      (by simp [Good]; decide), ?_⟩
  intro rdn hrdn
  rw [List.mem_singleton] at hrdn
  subst hrdn
  refine ⟨[val 0x30 atvC], fields_val 0x31 [(0x30, atvC)] 
      (by simp [Good]; decide), by simp, by simp, ?_⟩
  intro item hitem
  rw [List.mem_singleton] at hitem
  subst hitem
  exact ⟨val 6 oidCn, val 0x13 cn, fields_val 0x30 [(6, oidCn), (0x13, cn)] 
      (by simp [Good]; decide),
    ⟨_, oidCn_ok⟩, (validate_printableString_ok_iff rfl).mpr (by decide)⟩

private theorem t0_ok : readTime (val 0x17 t0) = .ok 0 := by
  refine readTime_eq_ok_iff.mpr ⟨1970, 1, 1, 0, 0, 0, .inl ⟨rfl, by decide, by decide, rfl⟩, ?_⟩
  decide +kernel

private theorem t1_ok : readTime (val 0x17 t1) = .ok 2524607999 := by
  refine readTime_eq_ok_iff.mpr ⟨2049, 12, 31, 23, 59, 59,
    .inl ⟨rfl, by decide, by decide, rfl⟩, ?_⟩
  decide +kernel

private theorem validity_ok : readValidity (val 0x30 validityC) = .ok (0, 2524607999) :=
  readValidity_eq_ok_iff.mpr ⟨val 0x17 t0, val 0x17 t1,
    fields_val 0x30 [(0x17, t0), (0x17, t1)] 
      (by simp [Good]; decide), t0_ok, t1_ok, by decide⟩

private theorem keyAlg_ok : ∃ a, readAlgorithm (val 0x30 keyAlgC) = .ok a :=
  ⟨_, readAlgorithm_eq_ok_iff.mpr ⟨val 6 oidKey, oidKey_ok,
    .inr ⟨val 6 oidCurve, fields_val 0x30 [(6, oidKey), (6, oidCurve)] 
      (by simp [Good]; decide),
      oidCurve_valid, rfl⟩⟩⟩

private theorem bits_ok (l : List UInt8) : Der.bitString (val 3 (0 :: l)) = .ok ⟨l.toArray⟩ :=
  bitString_ok_iff.mpr ⟨rfl, rfl⟩

private theorem ext_ok {hostKey hostSig : List UInt8} (h1 : hostKey.length = 95)
    (h2 : hostSig.length ≤ 72) :
    readExtension (val 0x30 (extC hostKey hostSig)) =
      .ok { oid := ⟨oidLibp2p.toArray⟩, critical := true
            value := ⟨(tlv 0x30 (skC hostKey hostSig)).toArray⟩ } := by
  have a1 := tlv_length_le 4 hostKey
  have a2 := tlv_length_le 4 hostSig
  have a3 : (skC hostKey hostSig).length ≤ 175 := by
    simp only [skC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]; omega
  have a4 := tlv_length_le 0x30 (skC hostKey hostSig)
  exact readExtension_eq_ok_iff.mpr ⟨val 6 oidLibp2p, val 4 (tlv 0x30 (skC hostKey hostSig)),
    oidLibp2p_ok, rfl, rfl, .inr ⟨val 1 [0xff],
      fields_val 0x30 [(6, oidLibp2p), (1, [0xff]), (4, tlv 0x30 (skC hostKey hostSig))]
        
      (by simp [Good]; exact ⟨by decide, by omega⟩), rfl, rfl, rfl⟩⟩

private theorem extC_len {hostKey hostSig : List UInt8} (h1 : hostKey.length = 95)
    (h2 : hostSig.length ≤ 72) : (extC hostKey hostSig).length ≤ 220 := by
  have a1 := tlv_length_le 4 hostKey
  have a2 := tlv_length_le 4 hostSig
  have a3 : (skC hostKey hostSig).length ≤ 175 := by
    simp only [skC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]; omega
  have a4 := tlv_length_le 0x30 (skC hostKey hostSig)
  have a5 := tlv_length_le 4 (tlv 0x30 (skC hostKey hostSig))
  have a6 := tlv_length_le 6 oidLibp2p
  have a7 := tlv_length_le 1 [0xff]
  have a8 : oidLibp2p.length = 10 := rfl
  simp only [extC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  simp only [List.length_cons, List.length_nil] at a7
  omega

private theorem tail_ok {hostKey hostSig : List UInt8} (h1 : hostKey.length = 95)
    (h2 : hostSig.length ≤ 72) :
    readTail 2 [val 0xa3 (tlv 0x30 (extsC hostKey hostSig))] = .ok (false, false,
      [{ oid := ⟨oidLibp2p.toArray⟩, critical := true
         value := ⟨(tlv 0x30 (skC hostKey hostSig)).toArray⟩ }]) := by
  have b1 := extC_len h1 h2
  have b2 := tlv_length_le 0x30 (extC hostKey hostSig)
  have b3 : (extsC hostKey hostSig).length ≤ 224 := by rw [extsC, cat_one]; omega
  refine readTail_eq_ok_iff.mpr ⟨[], [], [val 0xa3 (tlv 0x30 (extsC hostKey hostSig))], rfl,
    .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨_, val 0x30 (extsC hostKey hostSig),
      [val 0x30 (extC hostKey hostSig)], rfl, rfl, rfl,
      exact_tlv (by decide) (by decide) (by omega),
      fields_val 0x30 [(0x30, extC hostKey hostSig)] 
      (by simp [Good]; omega), by simp, ?_, by simp⟩⟩
  rw [List.mapM_cons, ext_ok h1 h2]
  rfl

private theorem tbsC_len {key hostKey hostSig : List UInt8} (hk : key.length = 65)
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    (tbsC key hostKey hostSig).length ≤ 600 ∧ (spkiC key).length = 89 ∧
      (tlv 0x30 (extsC hostKey hostSig)).length ≤ 228 := by
  have b1 := extC_len h1 h2
  have b2 := tlv_length_le 0x30 (extC hostKey hostSig)
  have b3 : (extsC hostKey hostSig).length ≤ 224 := by rw [extsC, cat_one]; omega
  have b4 := tlv_length_le 0x30 (extsC hostKey hostSig)
  have b5 := tlv_length_le 0xa3 (tlv 0x30 (extsC hostKey hostSig))
  have b6 : (spkiC key).length = 89 := by
    simp [spkiC, keyAlgC, cat, tlv, hd, hk, oidKey, oidCurve]
  have b7 := tlv_length_le 0x30 (spkiC key)
  have b8 : (tlv 0xa0 (tlv 2 [2])).length + (tlv 2 [1]).length + (tlv 0x30 algC).length
      + (tlv 0x30 nameC).length + (tlv 0x30 validityC).length + (tlv 0x30 nameC).length
      ≤ 200 := by decide
  refine ⟨?_, b6, by omega⟩
  simp only [tbsC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  omega

private theorem read_ok {key hostKey hostSig certSig : List UInt8} (hk : key.length = 65)
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) (h3 : certSig.length ≤ 72) :
    readCertificate ⟨(tlv 0x30 (certC key hostKey hostSig certSig)).toArray⟩
      = .ok (certOf key hostKey hostSig certSig) := by
  obtain ⟨c1, c2, c3⟩ := tbsC_len hk h1 h2
  have c4 := tlv_length_le 0x30 (tbsC key hostKey hostSig)
  have c5 := tlv_length_le 0x30 algC
  have c6 : algC.length = 10 := by decide
  have c7 := tlv_length_le 3 (0 :: certSig)
  have c8 : (certC key hostKey hostSig certSig).length ≤ 800 := by
    simp only [certC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    simp only [List.length_cons] at c7
    omega
  refine readCertificate_eq_ok_iff.mpr ⟨val 0x30 (certC key hostKey hostSig certSig),
    val 0x30 (tbsC key hostKey hostSig), val 0x30 algC, val 3 (0 :: certSig),
    [val 0xa0 (tlv 2 [2]), val 2 [1], val 0x30 algC, val 0x30 nameC, val 0x30 validityC,
      val 0x30 nameC, val 0x30 (spkiC key), val 0xa3 (tlv 0x30 (extsC hostKey hostSig))],
    2,
    [val 2 [1], val 0x30 algC, val 0x30 nameC, val 0x30 validityC,
      val 0x30 nameC, val 0x30 (spkiC key), val 0xa3 (tlv 0x30 (extsC hostKey hostSig))],
    val 2 [1], val 0x30 algC, val 0x30 nameC, val 0x30 validityC, val 0x30 nameC,
    val 0x30 (spkiC key), [val 0xa3 (tlv 0x30 (extsC hostKey hostSig))],
    val 0x30 keyAlgC, val 3 (0 :: key),
    exact_tlv (by decide) (by decide) (by omega),
    fields_val 0x30 [(0x30, tbsC key hostKey hostSig), (0x30, algC), (3, 0 :: certSig)]
      
      (by simp [Good]; exact ⟨by omega, by decide, by omega⟩),
    alg_ok, bits_ok certSig,
    fields_val 0x30 [(0xa0, tlv 2 [2]), (2, [1]), (0x30, algC), (0x30, nameC),
      (0x30, validityC), (0x30, nameC), (0x30, spkiC key),
      (0xa3, tlv 0x30 (extsC hostKey hostSig))] 
      (by simp [Good]
          exact ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩),
    ⟨_, _, rfl, .inl ⟨rfl, ⟨val 2 [2], exact_tlv (by decide) (by decide) (by decide),
      natural_ok_iff.mpr ⟨rfl, 0, by decide, by simp, rfl⟩⟩, .inr rfl, rfl⟩⟩,
    rfl, ⟨1, integer_ok_iff.mpr ⟨rfl, 0, by decide, by decide, by simp, rfl⟩⟩,
    ⟨_, alg_ok⟩, rfl, name_ok, name_ok, validity_ok,
    fields_val 0x30 [(0x30, keyAlgC), (3, 0 :: key)] 
      (by simp [Good]; exact ⟨by decide, by omega⟩),
    keyAlg_ok, ⟨_, bits_ok key⟩, tail_ok h1 h2, rfl, rfl, rfl, rfl⟩

private theorem signedKey_ok {key hostKey hostSig certSig : List UInt8} (h1 : hostKey.length = 95)
    (h2 : hostSig.length ≤ 72) :
    signedKey (certOf key hostKey hostSig certSig)
      = .ok (⟨hostKey.toArray⟩, ⟨hostSig.toArray⟩) := by
  have a1 := tlv_length_le 4 hostKey
  have a2 := tlv_length_le 4 hostSig
  have a3 : (skC hostKey hostSig).length ≤ 175 := by
    simp only [skC, cat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]; omega
  have hf : (certOf key hostKey hostSig certSig).extensions.filter
      (fun ext => ext.oid == libp2pOid)
      = [⟨⟨oidLibp2p.toArray⟩, true, ⟨(tlv 0x30 (skC hostKey hostSig)).toArray⟩⟩] := by
    simp [certOf, oidEq]
  delta signedKey
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr (by simp [certOf, oidEq]), ?_⟩
  rw [hf]
  show readSignedKey _ = _
  refine readSignedKey_eq_ok_iff.mpr ⟨val 0x30 (skC hostKey hostSig), val 4 hostKey,
    val 4 hostSig, ?_, fields_val 0x30 [(4, hostKey), (4, hostSig)] 
      (by simp [Good]; omega),
    rfl, rfl, rfl, rfl⟩
  show liftDerError (Der.exact 0x30 ⟨(tlv 0x30 (skC hostKey hostSig)).toArray⟩) = _
  rw [exact_tlv (by decide) (by decide) (by omega)]
  rfl

/-- Host authentication accepts a valid P-256 host key and signature. -/
private theorem host_ok {policy : Policy} {spki sig : ByteArray} {l : List UInt8}
    {point : EthLib.Cryptography.Secp256r1.Point}
    -- The policy enables P-256 host keys.
    (hp : HostAlgorithm.p256 ∈ policy.hostAlgorithms)
    -- The encoded SPKI has 91 bytes.
    (hl : l.length = 91)
    -- The SPKI decodes to a P-256 point.
    (hr : readP256 ⟨l.toArray⟩ = .ok point)
    -- The signature verifies over the host message.
    (hv : verifyP256 ⟨l.toArray⟩ (hostMessage spki) sig = true) :
    -- Host authentication succeeds with the SHA-256 multihash peer identifier.
    authenticateHost policy spki ⟨(8 :: 3 :: 18 :: 91 :: l).toArray⟩ sig
      = .ok (⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash
          ⟨(8 :: 3 :: 18 :: 91 :: l).toArray⟩) := by
  delta authenticateHost
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr hp, ?_⟩
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr hl, ?_⟩
  refine bind_ok_iff.mpr ⟨point, hr, ?_⟩
  exact bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr hv, rfl⟩

/-- Every pair of nonzero P-256 secret scalars admits a certificate accepted by libp2p TLS.

The certificate carries the certificate public key and authenticates the host peer identifier. -/
theorem exists_authenticate_of_p256
    -- Secret scalars for the certificate key and the host key.
    (dc dh : Fn)
    -- The certificate secret scalar is nonzero.
    (hc : dc ≠ 0)
    -- The host secret scalar is nonzero.
    (hh : dh ≠ 0) :
    -- There exist DER bytes, encoded host key, host SPKI and parsed certificate.
    ∃ (bytes hostKey hostSpki : ByteArray) (certificate : Certificate),
      -- The DER bytes decode to the certificate.
      readCertificate bytes = .ok certificate ∧
      -- The validity window spans the full UTCTime range.
      certificate.notBefore = 0 ∧ certificate.notAfter = 2524607999 ∧
      -- The certificate SPKI decodes to `dc` times the generator.
      readP256 certificate.spki = .ok (mul dc generator) ∧
      -- The protobuf host key wraps the host SPKI.
      hostKey = ⟨#[8, 3, 18, 91]⟩ ++ hostSpki ∧
      -- The host SPKI decodes to `dh` times the generator.
      readP256 hostSpki = .ok (mul dh generator) ∧
      -- Under every matching policy and valid time, authentication succeeds with the host peer ID.
      ∀ (policy : Policy) (now : Nat), HostAlgorithm.p256 ∈ policy.hostAlgorithms →
        CertificateAlgorithm.p256Sha256 ∈ policy.certificateAlgorithms → now ≤ 2524607999 →
        authenticate policy now [bytes] = .ok
          { peerId := ⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash hostKey
            certificate := certificate } ∧
        authenticatePeer policy now
          (⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash hostKey) [bytes] = .ok
          { peerId := ⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash hostKey
            certificate := certificate } := by
  obtain ⟨xc, yc, hqc⟩ := exists_mul_generator_eq_affine hc
  obtain ⟨xh, yh, hqh⟩ := exists_mul_generator_eq_affine hh
  have hpc : (affine xc yc).isOnCurve = true := hqc ▸ isOnCurve_mul dc isOnCurve_generator
  have hph : (affine xh yh).isOnCurve = true := hqh ▸ isOnCurve_mul dh isOnCurve_generator
  have lk : (affine xc yc).encodeUncompressed.data.toList.length = 65 := by
    rw [Array.length_toList]; exact size_encodeUncompressed xc yc
  have lh : (pre26 ++ (affine xh yh).encodeUncompressed.data.toList).length = 91 := by
    rw [List.length_append, Array.length_toList]
    exact congrArg (26 + ·) (size_encodeUncompressed xh yh)
  have hrc : readP256 ⟨(pre26 ++ (affine xc yc).encodeUncompressed.data.toList).toArray⟩
      = .ok (mul dc generator) := by rw [hqc]; exact readP256_pre hpc
  have hrh : readP256 ⟨(pre26 ++ (affine xh yh).encodeUncompressed.data.toList).toArray⟩
      = .ok (mul dh generator) := by rw [hqh]; exact readP256_pre hph
  have sigc := fun msg => exists_sig hc hqc msg
  have sigh := fun msg => exists_sig hh hqh msg
  generalize (affine xc yc).encodeUncompressed.data.toList = key at lk hrc sigc
  generalize pre26 ++ (affine xh yh).encodeUncompressed.data.toList = hostL at lh hrh sigh
  obtain ⟨hs, hsl, hsv⟩ := sigh (hostMessage ⟨(pre26 ++ key).toArray⟩)
  obtain ⟨cs, csl, csv⟩ := sigc
    ⟨(tlv 0x30 (tbsC key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList)).toArray⟩
  have lhk : (8 :: 3 :: 18 :: 91 :: hostL).length = 95 := by
    simp only [List.length_cons, lh]
  have hread := read_ok (key := key) (hostKey := 8 :: 3 :: 18 :: 91 :: hostL)
    (hostSig := hs.data.toList) (certSig := cs.data.toList) lk lhk hsl csl
  refine ⟨_, ⟨(8 :: 3 :: 18 :: 91 :: hostL).toArray⟩, ⟨hostL.toArray⟩, _, hread, rfl, rfl,
    ?_, ?_, hrh, ?_⟩
  · show readP256 ⟨(tlv 0x30 (spkiC key)).toArray⟩ = _
    rw [spki_eq lk]
    exact hrc
  · apply ByteArray.ext
    simp
  · intro policy now hp1 hp2 hnow
    have hauth : authenticate policy now
        [⟨(tlv 0x30 (certC key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList
          cs.data.toList)).toArray⟩] = .ok
          { peerId := ⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash
              ⟨(8 :: 3 :: 18 :: 91 :: hostL).toArray⟩
            certificate :=
              certOf key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList cs.data.toList } := by
      refine authenticate_ok_iff.mpr ⟨_, _, rfl, hread, authenticateCertificate_ok_iff.mpr
        ⟨?_, ?_, .inr ⟨rfl, rfl⟩, ⟨hp2, rfl, rfl⟩, ?_,
          ⟨(8 :: 3 :: 18 :: 91 :: hostL).toArray⟩, ⟨hs.data.toList.toArray⟩, _,
          signedKey_ok lhk hsl, ?_, rfl⟩⟩
      · show (0 : Int) ≤ (now : Int)
        omega
      · show (now : Int) ≤ 2524607999
        omega
      · show verifyP256 ⟨(tlv 0x30 (spkiC key)).toArray⟩
          ⟨(tlv 0x30 (tbsC key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList)).toArray⟩
          ⟨cs.data.toList.toArray⟩ = true
        rw [spki_eq lk, mk_toList]
        exact csv
      · refine host_ok hp1 lh hrh ?_
        show verifyP256 ⟨hostL.toArray⟩ (hostMessage ⟨(tlv 0x30 (spkiC key)).toArray⟩)
          ⟨hs.data.toList.toArray⟩ = true
        rw [spki_eq lk, mk_toList]
        exact hsv
    refine ⟨hauth, ?_⟩
    delta authenticatePeer
    refine bind_ok_iff.mpr ⟨_, hauth, ?_⟩
    exact bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr rfl, rfl⟩

end EthLib.Networking.Proofs.Libp2p.Tls
