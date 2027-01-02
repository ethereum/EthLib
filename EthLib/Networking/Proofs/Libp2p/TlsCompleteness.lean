module

public import EthLib.Networking.Libp2p.Tls
import EthLib.Cryptography.Proofs.Secp256r1.Ecdsa
import EthLib.Cryptography.Proofs.Secp256r1.Encoding
import EthLib.Networking.Proofs.Libp2p.Tls

/-!
# Proofs: libp2p TLS authentication completeness

Every pair of nonzero P-256 secret scalars admits a certificate that libp2p TLS accepts.

The certificate follows RFC 5280 §4.1, and its extension follows [libp2p TLS][extension].

[extension]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/tls/tls.md#libp2p-public-key-extension
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Libp2p.Tls

open EthLib.Networking.Libp2p.Tls EthLib.Networking.Proofs.Libp2p.Tls
open EthLib.Serialization EthLib.Serialization.Proofs.Der EthLib.Base
open EthLib.Cryptography.Secp256r1 EthLib.Cryptography.Secp256r1.Point

/-! ## A DER writer for the proof -/

/-- The length octets of X.690 §§8.1.3.4, 8.1.3.5 and 10.1, for a length below `2 ^ 16`. -/
private def derLength (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The encoding of a value: its tag, its length, its content. -/
private def derEncode (tag : UInt8) (content : List UInt8) : List UInt8 :=
  tag :: (derLength content.length ++ content)

/-- The value that the reader returns for the encoding of a tag and a content. -/
private def derValue (tag : UInt8) (content : List UInt8) : Der.Value :=
  { tag, content := ⟨content.toArray⟩, encoded := ⟨(derEncode tag content).toArray⟩ }

/-- The encodings of a list of values, one after the other. -/
private def derEncodeAll (values : List (UInt8 × List UInt8)) : List UInt8 :=
  values.flatMap fun value => derEncode value.1 value.2

/-- A tag that the reader takes, and a content short enough for the length writer. -/
private def Encodable (value : UInt8 × List UInt8) : Prop :=
  value.1.toNat % 32 ≠ 31 ∧ value.1 ≠ 0 ∧ value.2.length < 65536

private theorem length_derEncode_le (tag : UInt8) (content : List UInt8) :
    (derEncode tag content).length ≤ content.length + 4 := by
  have : (derLength content.length).length ≤ 3 := by unfold derLength; split_ifs <;> simp
  simp only [derEncode, List.length_cons, List.length_append]; omega

private theorem read_derEncode_append {tag : UInt8} {content rest : List UInt8}
    (low : tag.toNat % 32 ≠ 31) (nonzero : tag ≠ 0) (small : content.length < 65536) :
    Der.read ⟨(derEncode tag content ++ rest).toArray⟩
      = .ok (derValue tag content, ⟨rest.toArray⟩) := by
  refine read_ok_iff.mpr ⟨low, nonzero, by simp [derValue], ?_⟩
  have hsize : (derValue tag content).content.size = content.length := by
    simp [derValue, ByteArray.size]
  rw [hsize]
  by_cases h1 : content.length < 128
  · exact .inl ⟨h1, by simp [derValue, derEncode, derLength, h1]⟩
  by_cases h2 : content.length < 256
  · exact .inr ⟨0, by omega, by omega, by omega, by omega, by
      rw [show (ByteOrder.toBE (0 + 1) content.length).toList = [UInt8.ofNat content.length]
        from rfl]
      simp [derValue, derEncode, derLength, h1, h2]⟩
  · exact .inr ⟨1, by omega, by omega, by omega, by omega, by
      rw [show (ByteOrder.toBE (1 + 1) content.length).toList
        = [UInt8.ofNat (content.length / 256), UInt8.ofNat content.length] from rfl]
      simp [derValue, derEncode, derLength, h1, h2]⟩

private theorem exact_derEncode {tag : UInt8} {content : List UInt8}
    (low : tag.toNat % 32 ≠ 31) (nonzero : tag ≠ 0) (small : content.length < 65536) :
    Der.exact tag ⟨(derEncode tag content).toArray⟩ = .ok (derValue tag content) := by
  have hread := read_derEncode_append (rest := []) low nonzero small
  rw [List.append_nil] at hread
  exact exact_ok_iff.mpr ⟨⟨#[]⟩, readTag_ok_iff.mpr ⟨hread, rfl⟩, rfl⟩

private theorem fields_derValue (tag : UInt8) (values : List (UInt8 × List UInt8))
    (encodable : ∀ value ∈ values, Encodable value) :
    fields tag (derValue tag (derEncodeAll values))
      = .ok (values.map fun value => derValue value.1 value.2) := by
  refine fields_ok_iff.mpr ⟨rfl, ?_⟩
  show Der.children ⟨(derEncodeAll values).toArray⟩ = _
  induction values with
  | nil => exact children_empty
  | cons value values ih =>
    obtain ⟨low, nonzero, small⟩ := encodable value (by simp)
    have hsplit :
        derEncodeAll (value :: values) = derEncode value.1 value.2 ++ derEncodeAll values := by
      simp [derEncodeAll]
    rw [hsplit, List.map_cons]
    exact children_eq_ok_cons_of_read (read_derEncode_append low nonzero small)
      (ih fun other hother => encodable other (by simp [hother]))

/-! ## Keys and signatures -/

/-- The 26 octets before the point in a P-256 SubjectPublicKeyInfo (RFC 5480 §§2.1.1, 2.2). -/
private def p256SpkiPrefix : List UInt8 :=
  [0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
   0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00]

private theorem readP256_prefix {x y : Fp} (hp : (affine x y).isOnCurve = true) :
    readP256 ⟨(p256SpkiPrefix ++ (affine x y).encodeUncompressed.data.toList).toArray⟩
      = .ok (affine x y) :=
  readP256_eq_ok_iff.mpr ⟨_, decodeUncompressed_encodeUncompressed hp, by simp [p256SpkiPrefix]⟩

/-- Every nonzero key has a DER signature of at most 72 octets of every message. -/
private theorem exists_verifyP256 {d : Fn} (hd : d ≠ 0) {x y : Fp}
    (hq : mul d generator = affine x y) (msg : ByteArray) :
    ∃ signature : ByteArray, signature.data.toList.length ≤ 72 ∧
      verifyP256 ⟨(p256SpkiPrefix ++ (affine x y).encodeUncompressed.data.toList).toArray⟩ msg
        signature = true := by
  obtain ⟨r, s, hv⟩ := exists_verify hd
    (EthLib.Base.ByteOrder.ofBE (EthLib.Cryptography.Hash.Sha256.hash32 msg).toList)
  obtain ⟨⟨hr, hr'⟩, ⟨hs, hs'⟩, -⟩ := verify_rebuilt hv
  have hr256 : r < 2 ^ 256 := lt_of_lt_of_le hr' (by decide)
  have hs256 : s < 2 ^ 256 := lt_of_lt_of_le hs' (by decide)
  have hdec : Der.decodeEcdsaScalars (Der.encodeEcdsaSignature r s) = some (r, s) :=
    decodeEcdsaScalars_eq_some_iff.mpr ⟨hr, hr256, hs, hs256, rfl⟩
  refine ⟨Der.encodeEcdsaSignature r s, ?_, ?_⟩
  · rw [Array.length_toList]
    exact size_encodeEcdsaSignature_le hr256 hs256
  · have hp : (affine x y).isOnCurve = true := hq ▸ isOnCurve_mul d isOnCurve_generator
    delta verifyP256
    rw [readP256_prefix hp, hdec, ← hq]
    exact hv

/-! ## The certificate -/

/-- The OID id-at-commonName, `2.5.4.3` (RFC 5280 Appendix A.1). -/
private def commonNameOid : List UInt8 := [0x55, 0x04, 0x03]

/-- The PrintableString `libp2p`. -/
private def commonName : List UInt8 := [0x6c, 0x69, 0x62, 0x70, 0x32, 0x70]

/-- The AlgorithmIdentifier of ecdsa-with-SHA256, with no parameters (RFC 5758 §3.2). -/
private def signatureAlgorithmContent : List UInt8 := derEncodeAll [(6, ecdsaSha256Oid.data.toList)]

/-- The AttributeTypeAndValue `CN=libp2p`. -/
private def attributeContent : List UInt8 := derEncodeAll [(6, commonNameOid), (0x13, commonName)]

/-- The RelativeDistinguishedName of that one attribute. -/
private def rdnContent : List UInt8 := derEncodeAll [(0x30, attributeContent)]

/-- The Name `CN=libp2p`. -/
private def nameContent : List UInt8 := derEncodeAll [(0x31, rdnContent)]

/-- The UTCTime `700101000000Z`, time 0 (RFC 5280 §4.1.2.5.1). -/
private def notBeforeContent : List UInt8 := decimalBytes 2 70 ++ timeBytes 1 1 0 0 0

/-- The GeneralizedTime `99991231235959Z`, for no well-defined expiration (RFC 5280 §4.1.2.5). -/
private def notAfterContent : List UInt8 := decimalBytes 4 9999 ++ timeBytes 12 31 23 59 59

/-- The Validity from time 0 through the end of year 9999. -/
private def validityContent : List UInt8 :=
  derEncodeAll [(0x17, notBeforeContent), (0x18, notAfterContent)]

/-- The AlgorithmIdentifier of id-ecPublicKey on secp256r1 (RFC 5480 §2.1.1). -/
private def keyAlgorithmContent : List UInt8 :=
  derEncodeAll [(6, ecPublicKeyOid.data.toList), (6, p256Oid.data.toList)]

/-- The SubjectPublicKeyInfo of an encoded point. -/
private def spkiContent (key : List UInt8) : List UInt8 :=
  derEncodeAll [(0x30, keyAlgorithmContent), (3, 0 :: key)]

/-- The SignedKey of the libp2p Public Key Extension, the host key and its signature. -/
private def signedKeyContent (hostKey hostSig : List UInt8) : List UInt8 :=
  derEncodeAll [(4, hostKey), (4, hostSig)]

/-- The critical libp2p extension. -/
private def extensionContent (hostKey hostSig : List UInt8) : List UInt8 :=
  derEncodeAll [(6, libp2pOid.data.toList), (1, [0xff]),
    (4, derEncode 0x30 (signedKeyContent hostKey hostSig))]

/-- The Extensions, with that one extension. -/
private def extensionsContent (hostKey hostSig : List UInt8) : List UInt8 :=
  derEncodeAll [(0x30, extensionContent hostKey hostSig)]

/-- The TBSCertificate: version 3, serial number 1, issuer and subject `CN=libp2p`. -/
private def tbsContent (key hostKey hostSig : List UInt8) : List UInt8 :=
  derEncodeAll [(0xa0, derEncode 2 [2]), (2, [1]), (0x30, signatureAlgorithmContent),
    (0x30, nameContent), (0x30, validityContent), (0x30, nameContent), (0x30, spkiContent key),
    (0xa3, derEncode 0x30 (extensionsContent hostKey hostSig))]

/-- The Certificate: the TBSCertificate, its algorithm and its signature. -/
private def certificateContent (key hostKey hostSig certSig : List UInt8) : List UInt8 :=
  derEncodeAll [(0x30, tbsContent key hostKey hostSig), (0x30, signatureAlgorithmContent),
    (3, 0 :: certSig)]

/-- The last second of year 9999, as seconds since the epoch. -/
private abbrev lastTime : Int := 253402300799

/-- The certificate that the reader returns. -/
private def expectedCertificate (key hostKey hostSig certSig : List UInt8) : Certificate :=
  { tbs := ⟨(derEncode 0x30 (tbsContent key hostKey hostSig)).toArray⟩
    spki := ⟨(derEncode 0x30 (spkiContent key)).toArray⟩
    issuer := ⟨(derEncode 0x30 nameContent).toArray⟩
    subject := ⟨(derEncode 0x30 nameContent).toArray⟩
    notBefore := 0
    notAfter := lastTime
    extensions :=
      [{ oid := libp2pOid, critical := true
         value := ⟨(derEncode 0x30 (signedKeyContent hostKey hostSig)).toArray⟩ }]
    signatureAlgorithm := ecdsaSha256Oid
    signatureParameters := .empty
    signature := ⟨certSig.toArray⟩
    issuerUniqueId := false
    subjectUniqueId := false }

private theorem derEncode_spkiContent {key : List UInt8} (hk : key.length = 65) :
    derEncode 0x30 (spkiContent key) = p256SpkiPrefix ++ key := by
  simp [spkiContent, keyAlgorithmContent, derEncodeAll, derEncode, derLength, hk,
    p256SpkiPrefix, ecPublicKeyOid, p256Oid]

/-- A split into minimal base-128 subidentifiers (X.690 §8.19.2) makes the content an OID. -/
private theorem oid_derValue {bytes : List UInt8} (arcs : List (List UInt8))
    (hne : arcs ≠ []) (hflat : bytes = arcs.flatten)
    (harcs : ∀ arc ∈ arcs, arc.head? ≠ some 128 ∧
      ∃ init last, arc = init ++ [last] ∧ (∀ b ∈ init, 128 ≤ b.toNat) ∧ last.toNat < 128) :
    Der.oid (derValue 6 bytes) = .ok ⟨bytes.toArray⟩ :=
  oid_ok_iff.mpr ⟨rfl, rfl, arcs, hne, hflat, harcs⟩

private theorem oid_commonNameOid :
    Der.oid (derValue 6 commonNameOid) = .ok ⟨commonNameOid.toArray⟩ :=
  oid_derValue [[0x55], [0x04], [0x03]] (by decide) rfl (by
    intro arc harc; simp only [List.mem_cons, List.not_mem_nil, or_false] at harc
    rcases harc with rfl | rfl | rfl <;> exact ⟨by decide, [], _, rfl, by simp, by decide⟩)

private theorem oid_ecPublicKeyOid :
    Der.oid (derValue 6 ecPublicKeyOid.data.toList) = .ok ecPublicKeyOid :=
  oid_derValue [[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x02], [0x01]] (by decide) rfl (by
    intro arc harc; simp only [List.mem_cons, List.not_mem_nil, or_false] at harc
    rcases harc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x02, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩)

private theorem oid_libp2pOid : Der.oid (derValue 6 libp2pOid.data.toList) = .ok libp2pOid :=
  oid_derValue [[0x2b], [0x06], [0x01], [0x04], [0x01], [0x83, 0xa2, 0x5a], [0x01], [0x01]]
    (by decide) rfl (by
      intro arc harc; simp only [List.mem_cons, List.not_mem_nil, or_false] at harc
      rcases harc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, [], 0x2b, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x06, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x04, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0x83, 0xa2], 0x5a, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩)

private theorem oid_ecdsaSha256Oid :
    Der.oid (derValue 6 ecdsaSha256Oid.data.toList) = .ok ecdsaSha256Oid :=
  oid_derValue [[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x04], [0x03], [0x02]] (by decide) rfl (by
    intro arc harc; simp only [List.mem_cons, List.not_mem_nil, or_false] at harc
    rcases harc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
    · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x04, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x03, rfl, by simp, by decide⟩
    · exact ⟨by decide, [], 0x02, rfl, by simp, by decide⟩)

private theorem validate_p256Oid : Der.validate (derValue 6 p256Oid.data.toList) = .ok () :=
  (validate_oid_ok_iff rfl).mpr ⟨[[0x2a], [0x86, 0x48], [0xce, 0x3d], [0x03], [0x01], [0x07]],
    by decide, rfl, by
      intro arc harc; simp only [List.mem_cons, List.not_mem_nil, or_false] at harc
      rcases harc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, [], 0x2a, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0x86], 0x48, rfl, by simp, by decide⟩
      · exact ⟨by decide, [0xce], 0x3d, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x03, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x01, rfl, by simp, by decide⟩
      · exact ⟨by decide, [], 0x07, rfl, by simp, by decide⟩⟩

private theorem readAlgorithm_signatureAlgorithm :
    readAlgorithm (derValue 0x30 signatureAlgorithmContent) = .ok (ecdsaSha256Oid, .empty) :=
  readAlgorithm_eq_ok_iff.mpr ⟨derValue 6 ecdsaSha256Oid.data.toList, oid_ecdsaSha256Oid,
    .inl ⟨fields_derValue 0x30 [(6, ecdsaSha256Oid.data.toList)] (by simp [Encodable]; decide),
      rfl⟩⟩

private theorem readName_name : readName (derValue 0x30 nameContent) = .ok () := by
  refine readName_eq_ok_iff.mpr ⟨[derValue 0x31 rdnContent],
    fields_derValue 0x30 [(0x31, rdnContent)] (by simp [Encodable]; decide), ?_⟩
  intro rdn hrdn
  rw [List.mem_singleton] at hrdn
  subst hrdn
  refine ⟨[derValue 0x30 attributeContent],
    fields_derValue 0x31 [(0x30, attributeContent)] (by simp [Encodable]; decide),
    by simp, by simp, ?_⟩
  intro item hitem
  rw [List.mem_singleton] at hitem
  subst hitem
  exact ⟨derValue 6 commonNameOid, derValue 0x13 commonName,
    fields_derValue 0x30 [(6, commonNameOid), (0x13, commonName)] (by simp [Encodable]; decide),
    ⟨_, oid_commonNameOid⟩, (validate_printableString_ok_iff rfl).mpr (by decide)⟩

private theorem readValidity_validity :
    readValidity (derValue 0x30 validityContent) = .ok (0, lastTime) :=
  readValidity_eq_ok_iff.mpr ⟨derValue 0x17 notBeforeContent, derValue 0x18 notAfterContent,
    fields_derValue 0x30 [(0x17, notBeforeContent), (0x18, notAfterContent)]
      (by simp [Encodable]; decide),
    readTime_eq_ok_iff.mpr ⟨1970, 1, 1, 0, 0, 0, .inl ⟨rfl, by decide, by decide, rfl⟩,
      by decide +kernel⟩,
    readTime_eq_ok_iff.mpr ⟨9999, 12, 31, 23, 59, 59, .inr ⟨rfl, by decide, by decide, rfl⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
        -- January 1 of 9999 comes from the closed form, not from a sum over 8029 years.
        rw [dayNumber, yearStart_eq 9998]
        decide +kernel⟩,
    by decide⟩

private theorem readAlgorithm_keyAlgorithm :
    ∃ algorithm, readAlgorithm (derValue 0x30 keyAlgorithmContent) = .ok algorithm :=
  ⟨_, readAlgorithm_eq_ok_iff.mpr ⟨derValue 6 ecPublicKeyOid.data.toList, oid_ecPublicKeyOid,
    .inr ⟨derValue 6 p256Oid.data.toList,
      fields_derValue 0x30 [(6, ecPublicKeyOid.data.toList), (6, p256Oid.data.toList)]
        (by simp [Encodable]; decide),
      validate_p256Oid, rfl⟩⟩⟩

private theorem bitString_derValue (bytes : List UInt8) :
    Der.bitString (derValue 3 (0 :: bytes)) = .ok ⟨bytes.toArray⟩ :=
  bitString_ok_iff.mpr ⟨rfl, rfl⟩

private theorem length_signedKeyContent_le {hostKey hostSig : List UInt8}
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    (signedKeyContent hostKey hostSig).length ≤ 175 := by
  have a1 := length_derEncode_le 4 hostKey
  have a2 := length_derEncode_le 4 hostSig
  simp only [signedKeyContent, derEncodeAll, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]
  omega

private theorem readExtension_extension {hostKey hostSig : List UInt8}
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    readExtension (derValue 0x30 (extensionContent hostKey hostSig)) =
      .ok { oid := libp2pOid, critical := true
            value := ⟨(derEncode 0x30 (signedKeyContent hostKey hostSig)).toArray⟩ } := by
  have a3 := length_signedKeyContent_le h1 h2
  have a4 := length_derEncode_le 0x30 (signedKeyContent hostKey hostSig)
  exact readExtension_eq_ok_iff.mpr ⟨derValue 6 libp2pOid.data.toList,
    derValue 4 (derEncode 0x30 (signedKeyContent hostKey hostSig)),
    oid_libp2pOid, rfl, rfl, .inr ⟨derValue 1 [0xff],
      fields_derValue 0x30 [(6, libp2pOid.data.toList), (1, [0xff]),
        (4, derEncode 0x30 (signedKeyContent hostKey hostSig))]
        (by simp [Encodable]; exact ⟨by decide, by omega⟩), rfl, rfl, rfl⟩⟩

private theorem length_extensionsContent_le {hostKey hostSig : List UInt8}
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    (extensionContent hostKey hostSig).length ≤ 220 ∧
      (extensionsContent hostKey hostSig).length ≤ 224 := by
  have a3 := length_signedKeyContent_le h1 h2
  have a4 := length_derEncode_le 0x30 (signedKeyContent hostKey hostSig)
  have a5 := length_derEncode_le 4 (derEncode 0x30 (signedKeyContent hostKey hostSig))
  have a6 := length_derEncode_le 6 libp2pOid.data.toList
  have a7 := length_derEncode_le 1 [0xff]
  have a8 : libp2pOid.data.toList.length = 10 := rfl
  have hext : (extensionContent hostKey hostSig).length ≤ 220 := by
    simp only [extensionContent, derEncodeAll, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    simp only [List.length_cons, List.length_nil] at a7
    omega
  have a9 := length_derEncode_le 0x30 (extensionContent hostKey hostSig)
  refine ⟨hext, ?_⟩
  simp only [extensionsContent, derEncodeAll, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  omega

private theorem readTail_extensions {hostKey hostSig : List UInt8} (h1 : hostKey.length = 95)
    (h2 : hostSig.length ≤ 72) :
    readTail 2 [derValue 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))] =
      .ok (false, false,
        [{ oid := libp2pOid, critical := true
           value := ⟨(derEncode 0x30 (signedKeyContent hostKey hostSig)).toArray⟩ }]) := by
  obtain ⟨b1, b3⟩ := length_extensionsContent_le h1 h2
  refine readTail_eq_ok_iff.mpr ⟨[], [],
    [derValue 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))], rfl,
    .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨_, derValue 0x30 (extensionsContent hostKey hostSig),
      [derValue 0x30 (extensionContent hostKey hostSig)], rfl, rfl, rfl,
      exact_derEncode (by decide) (by decide) (by omega),
      fields_derValue 0x30 [(0x30, extensionContent hostKey hostSig)]
        (by simp [Encodable]; omega), by simp, ?_, by simp⟩⟩
  rw [List.mapM_cons, readExtension_extension h1 h2]
  rfl

private theorem length_spkiContent {key : List UInt8} (hk : key.length = 65) :
    (spkiContent key).length = 89 := by
  simp [spkiContent, keyAlgorithmContent, derEncodeAll, derEncode, derLength, hk,
    ecPublicKeyOid, p256Oid]

private theorem length_tbsContent_le {key hostKey hostSig : List UInt8} (hk : key.length = 65)
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    (tbsContent key hostKey hostSig).length ≤ 600 := by
  obtain ⟨-, b3⟩ := length_extensionsContent_le h1 h2
  have b4 := length_derEncode_le 0x30 (extensionsContent hostKey hostSig)
  have b5 := length_derEncode_le 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))
  have b6 := length_spkiContent hk
  have b7 := length_derEncode_le 0x30 (spkiContent key)
  have b8 : (derEncode 0xa0 (derEncode 2 [2])).length + (derEncode 2 [1]).length
      + (derEncode 0x30 signatureAlgorithmContent).length + (derEncode 0x30 nameContent).length
      + (derEncode 0x30 validityContent).length + (derEncode 0x30 nameContent).length
      ≤ 200 := by decide
  simp only [tbsContent, derEncodeAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]
  omega

private theorem readCertificate_certificateContent {key hostKey hostSig certSig : List UInt8}
    (hk : key.length = 65) (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72)
    (h3 : certSig.length ≤ 72) :
    readCertificate ⟨(derEncode 0x30 (certificateContent key hostKey hostSig certSig)).toArray⟩
      = .ok (expectedCertificate key hostKey hostSig certSig) := by
  have c1 := length_tbsContent_le hk h1 h2
  have c2 := length_spkiContent hk
  obtain ⟨-, c3⟩ := length_extensionsContent_le h1 h2
  have c3' := length_derEncode_le 0x30 (extensionsContent hostKey hostSig)
  have c4 := length_derEncode_le 0x30 (tbsContent key hostKey hostSig)
  have c5 := length_derEncode_le 0x30 signatureAlgorithmContent
  have c6 : signatureAlgorithmContent.length = 10 := by decide
  have c7 := length_derEncode_le 3 (0 :: certSig)
  have c8 : (certificateContent key hostKey hostSig certSig).length ≤ 800 := by
    simp only [certificateContent, derEncodeAll, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    simp only [List.length_cons] at c7
    omega
  refine readCertificate_eq_ok_iff.mpr
    ⟨derValue 0x30 (certificateContent key hostKey hostSig certSig),
    derValue 0x30 (tbsContent key hostKey hostSig), derValue 0x30 signatureAlgorithmContent,
    derValue 3 (0 :: certSig),
    [derValue 0xa0 (derEncode 2 [2]), derValue 2 [1], derValue 0x30 signatureAlgorithmContent,
      derValue 0x30 nameContent, derValue 0x30 validityContent, derValue 0x30 nameContent,
      derValue 0x30 (spkiContent key),
      derValue 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))],
    2,
    [derValue 2 [1], derValue 0x30 signatureAlgorithmContent, derValue 0x30 nameContent,
      derValue 0x30 validityContent, derValue 0x30 nameContent, derValue 0x30 (spkiContent key),
      derValue 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))],
    derValue 2 [1], derValue 0x30 signatureAlgorithmContent, derValue 0x30 nameContent,
    derValue 0x30 validityContent, derValue 0x30 nameContent, derValue 0x30 (spkiContent key),
    [derValue 0xa3 (derEncode 0x30 (extensionsContent hostKey hostSig))],
    derValue 0x30 keyAlgorithmContent, derValue 3 (0 :: key),
    exact_derEncode (by decide) (by decide) (by omega),
    fields_derValue 0x30 [(0x30, tbsContent key hostKey hostSig),
      (0x30, signatureAlgorithmContent), (3, 0 :: certSig)]
      (by simp [Encodable]; exact ⟨by omega, by decide, by omega⟩),
    readAlgorithm_signatureAlgorithm, bitString_derValue certSig,
    fields_derValue 0x30 [(0xa0, derEncode 2 [2]), (2, [1]), (0x30, signatureAlgorithmContent),
      (0x30, nameContent), (0x30, validityContent), (0x30, nameContent),
      (0x30, spkiContent key), (0xa3, derEncode 0x30 (extensionsContent hostKey hostSig))]
      (by simp [Encodable]
          exact ⟨by decide, by decide, by decide, by decide, by decide, by omega, by omega⟩),
    ⟨_, _, rfl, .inl ⟨rfl, ⟨derValue 2 [2], exact_derEncode (by decide) (by decide) (by decide),
      natural_ok_iff.mpr ⟨rfl, 0, by decide, by simp, rfl⟩⟩, .inr rfl, rfl⟩⟩,
    rfl, ⟨1, integer_ok_iff.mpr ⟨rfl, 0, by decide, by decide, by simp, rfl⟩⟩,
    ⟨_, readAlgorithm_signatureAlgorithm⟩, rfl, readName_name, readName_name,
    readValidity_validity,
    fields_derValue 0x30 [(0x30, keyAlgorithmContent), (3, 0 :: key)]
      (by simp [Encodable]; exact ⟨by decide, by omega⟩),
    readAlgorithm_keyAlgorithm, ⟨_, bitString_derValue key⟩, readTail_extensions h1 h2,
    rfl, rfl, rfl, rfl⟩

private theorem signedKey_expectedCertificate {key hostKey hostSig certSig : List UInt8}
    (h1 : hostKey.length = 95) (h2 : hostSig.length ≤ 72) :
    signedKey (expectedCertificate key hostKey hostSig certSig)
      = .ok (⟨hostKey.toArray⟩, ⟨hostSig.toArray⟩) := by
  have a3 := length_signedKeyContent_le h1 h2
  have hlibp2p : (libp2pOid == libp2pOid) = true := by decide
  delta signedKey
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr (by simp [expectedCertificate]), ?_⟩
  simp only [expectedCertificate, List.filter_cons, hlibp2p, List.filter_nil, ↓reduceIte]
  show readSignedKey _ = _
  refine readSignedKey_eq_ok_iff.mpr ⟨derValue 0x30 (signedKeyContent hostKey hostSig),
    derValue 4 hostKey, derValue 4 hostSig, ?_,
    fields_derValue 0x30 [(4, hostKey), (4, hostSig)] (by simp [Encodable]; omega),
    rfl, rfl, rfl, rfl⟩
  show liftDerError (Der.exact 0x30 ⟨(derEncode 0x30 (signedKeyContent hostKey hostSig)).toArray⟩)
    = _
  rw [exact_derEncode (by decide) (by decide) (by omega)]
  rfl

/-- Host authentication accepts a P-256 host key that reads and signs the host message. -/
private theorem authenticateHost_p256 {policy : Policy} {spki sig : ByteArray} {l : List UInt8}
    {point : Point}
    -- The policy enables P-256 host keys.
    (allowed : HostAlgorithm.p256 ∈ policy.hostAlgorithms)
    -- The SPKI decodes to a P-256 point.
    (decoded : readP256 ⟨l.toArray⟩ = .ok point)
    -- The signature verifies over the host message.
    (verified : verifyP256 ⟨l.toArray⟩ (hostMessage spki) sig = true) :
    -- Host authentication succeeds with the SHA-256 multihash peer identifier.
    authenticateHost policy spki ⟨(8 :: 3 :: 18 :: 91 :: l).toArray⟩ sig
      = .ok (⟨#[0x12, 0x20]⟩ ++ EthLib.Cryptography.Hash.Sha256.hash
          ⟨(8 :: 3 :: 18 :: 91 :: l).toArray⟩) := by
  have hl : l.length = 91 := by simpa [ByteArray.size] using size_of_readP256_eq_ok decoded
  delta authenticateHost
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr allowed, ?_⟩
  refine bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr hl, ?_⟩
  refine bind_ok_iff.mpr ⟨point, decoded, ?_⟩
  exact bind_unit_ok_iff.mpr ⟨ensure_ok_iff.mpr verified, rfl⟩

/-- Every pair of nonzero P-256 secret scalars has a certificate that libp2p TLS accepts.

Its key is the certificate key, its extension holds the host key, and it is valid through 9999.

The host key is the ECDSA protobuf of libp2p peer IDs, with its SPKI as the data. -/
theorem exists_authenticate_eq_ok_of_ne_zero
    -- Secret scalars for the certificate key and the host key.
    (dc dh : Fn)
    -- The certificate secret scalar is nonzero.
    (hc : dc ≠ 0)
    -- The host secret scalar is nonzero.
    (hh : dh ≠ 0) :
    -- There exist DER bytes, a host SPKI and the certificate that the bytes encode.
    ∃ (bytes hostSpki : ByteArray) (certificate : Certificate),
      -- The DER bytes decode to the certificate.
      readCertificate bytes = .ok certificate ∧
      -- The certificate SPKI decodes to `dc` times the generator.
      readP256 certificate.spki = .ok (mul dc generator) ∧
      -- The host SPKI decodes to `dh` times the generator.
      readP256 hostSpki = .ok (mul dh generator) ∧
      -- For every policy and every time:
      ∀ (policy : Policy) (now : Nat),
        -- The policy enables P-256 host keys.
        HostAlgorithm.p256 ∈ policy.hostAlgorithms →
        -- The policy enables ECDSA with SHA-256 on P-256 for the certificate.
        CertificateAlgorithm.p256Sha256 ∈ policy.certificateAlgorithms →
        -- The time is at most 9999-12-31T23:59:59Z, the last that a certificate can hold.
        now ≤ 253402300799 →
        -- Authentication succeeds with the SHA-256 multihash peer ID of the host key protobuf.
        authenticate policy now [bytes] = .ok
          { peerId := ⟨#[0x12, 0x20]⟩ ++
              EthLib.Cryptography.Hash.Sha256.hash (⟨#[8, 3, 18, 91]⟩ ++ hostSpki)
            certificate := certificate } := by
  obtain ⟨xc, yc, hqc⟩ := exists_mul_generator_eq_affine hc
  obtain ⟨xh, yh, hqh⟩ := exists_mul_generator_eq_affine hh
  have hpc : (affine xc yc).isOnCurve = true := hqc ▸ isOnCurve_mul dc isOnCurve_generator
  have hph : (affine xh yh).isOnCurve = true := hqh ▸ isOnCurve_mul dh isOnCurve_generator
  have lk : (affine xc yc).encodeUncompressed.data.toList.length = 65 := by
    rw [Array.length_toList]; exact size_encodeUncompressed xc yc
  have hrc : readP256 ⟨(p256SpkiPrefix ++ (affine xc yc).encodeUncompressed.data.toList).toArray⟩
      = .ok (mul dc generator) := by rw [hqc]; exact readP256_prefix hpc
  have hrh : readP256 ⟨(p256SpkiPrefix ++ (affine xh yh).encodeUncompressed.data.toList).toArray⟩
      = .ok (mul dh generator) := by rw [hqh]; exact readP256_prefix hph
  have lh : (p256SpkiPrefix ++ (affine xh yh).encodeUncompressed.data.toList).length = 91 := by
    rw [List.length_append, Array.length_toList]
    exact congrArg (26 + ·) (size_encodeUncompressed xh yh)
  have sigc := fun msg => exists_verifyP256 hc hqc msg
  have sigh := fun msg => exists_verifyP256 hh hqh msg
  generalize (affine xc yc).encodeUncompressed.data.toList = key at lk hrc sigc
  generalize p256SpkiPrefix ++ (affine xh yh).encodeUncompressed.data.toList = hostL
    at lh hrh sigh
  -- The host key signs the certificate's SPKI, then the certificate key signs the TBS.
  obtain ⟨hs, hsl, hsv⟩ := sigh (hostMessage ⟨(p256SpkiPrefix ++ key).toArray⟩)
  obtain ⟨cs, csl, csv⟩ := sigc
    ⟨(derEncode 0x30 (tbsContent key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList)).toArray⟩
  have lhk : (8 :: 3 :: 18 :: 91 :: hostL).length = 95 := by
    simp only [List.length_cons, lh]
  have hread := readCertificate_certificateContent (key := key)
    (hostKey := 8 :: 3 :: 18 :: 91 :: hostL) (hostSig := hs.data.toList)
    (certSig := cs.data.toList) lk lhk hsl csl
  have hostKey : (⟨#[8, 3, 18, 91]⟩ ++ ⟨hostL.toArray⟩ : ByteArray)
      = ⟨(8 :: 3 :: 18 :: 91 :: hostL).toArray⟩ := by
    apply ByteArray.ext
    simp
  refine ⟨_, ⟨hostL.toArray⟩, _, hread, ?_, hrh, ?_⟩
  · show readP256 ⟨(derEncode 0x30 (spkiContent key)).toArray⟩ = _
    rw [derEncode_spkiContent lk]
    exact hrc
  · intro policy now hp1 hp2 hnow
    rw [hostKey]
    refine authenticate_ok_iff.mpr ⟨_, _, rfl, hread, authenticateCertificate_ok_iff.mpr
      ⟨?_, ?_, .inr ⟨rfl, rfl⟩, ⟨hp2, rfl, rfl⟩, ?_,
        ⟨(8 :: 3 :: 18 :: 91 :: hostL).toArray⟩, ⟨hs.data.toList.toArray⟩, _,
        signedKey_expectedCertificate lhk hsl, ?_, rfl⟩⟩
    · show (0 : Int) ≤ (now : Int)
      omega
    · show (now : Int) ≤ 253402300799
      omega
    · show verifyP256 ⟨(derEncode 0x30 (spkiContent key)).toArray⟩
        ⟨(derEncode 0x30 (tbsContent key (8 :: 3 :: 18 :: 91 :: hostL) hs.data.toList)).toArray⟩
        ⟨cs.data.toList.toArray⟩ = true
      rw [derEncode_spkiContent lk, byteArray_mk_toArray_toList]
      exact csv
    · refine authenticateHost_p256 hp1 hrh ?_
      show verifyP256 ⟨hostL.toArray⟩ (hostMessage ⟨(derEncode 0x30 (spkiContent key)).toArray⟩)
        ⟨hs.data.toList.toArray⟩ = true
      rw [derEncode_spkiContent lk, byteArray_mk_toArray_toList]
      exact hsv

end EthLib.Networking.Proofs.Libp2p.Tls
