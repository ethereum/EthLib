module

public import EthLib.Cryptography.Proofs.HashSignatures
public import EthLib.Cryptography.Exports.LeanXmss
import LeanXmss.Codec
public import Mathlib.Logic.Function.Defs

/-!
# Proofs: the leanXMSS checks, through leanVM

A key, a message and a signature here hold the same bytes as leanVM's values.

`Exports.LeanXmss` defines these values and the checks, which the consensus bindings pass.

leanVM's scheme reads the fields of a key and of a signature from those bytes.

leanVM's proofs of its codecs then place each field at its offset in leanXMSS's layout.

The signature check with leanVM's verification runs leanVM's verification on the bytes.

leanVM gives no check of proof bytes yet, so the check of proofs stays an argument.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base Cryptography.HashSignatures

/-! ## The bytes as leanVM's values -/

/-- leanVM's message holds the bytes of the message. -/
@[simp] theorem xmssMessageOf_bytes (message : Bytes36) :
    (xmssMessageOf message).bytes = message :=
  rfl

/-- leanVM's key holds the bytes of the key. -/
@[simp] theorem XMSSPubkey.toLeanVM_bytes (key : XMSSPubkey) : key.toLeanVM.bytes = key.bytes :=
  rfl

/-- leanVM's signature holds the bytes of the signature, in order. -/
@[simp] theorem XMSSSignature.toLeanVM_bytes (signature : XMSSSignature) :
    signature.toLeanVM.bytes.toList = signature.toList :=
  rfl

/-- Two messages that read as the same leanVM message are the same message. -/
theorem xmssMessageOf_injective : Function.Injective xmssMessageOf :=
  fun _ _ same => congrArg HashSig.Message.bytes same

/-- Two keys that read as the same leanVM key are the same key. -/
theorem XMSSPubkey.toLeanVM_injective : Function.Injective XMSSPubkey.toLeanVM := by
  intro a b same
  cases a; cases b
  exact congrArg XMSSPubkey.mk (congrArg LeanXmss.PublicKey.bytes same)

/-- Two signatures that read as the same leanVM signature are the same signature. -/
theorem XMSSSignature.toLeanVM_injective : Function.Injective XMSSSignature.toLeanVM := by
  intro a b same
  have bytes := congrArg
    (fun signature : EthLib.Cryptography.HashSignatures.Xmss.Signature =>
      signature.bytes.toList) same
  simpa [Vector.toList_inj] using bytes

/-! ## The layout of a key, through leanVM's codecs

A theorem that names an offset breaks when the order or the offsets of the [layout][layout] change.

[layout]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/doc/lean_xmss/main.tex#L175
-/

section Layout

open HashSig LeanXmss

/-- Written back with leanVM's encoder, leanVM's fields of a key give the bytes of the key. -/
theorem XMSSPubkey.toBytes_fields_toLeanVM (key : XMSSPubkey) :
    key.toLeanVM.fields.toBytes = key.bytes.toList :=
  PublicKey.fields_toBytes key.toLeanVM

/-- Bytes 0 to 17 of a key are leanVM's encoding of its Merkle root. -/
theorem XMSSPubkey.littleEndianBytes_root_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 18 key.toLeanVM.fields.root = key.bytes.toList.take 18 := by
  rw [← key.toBytes_fields_toLeanVM, PublicKeyFields.toBytes,
    List.take_left' (length_littleEndianBytes_digest _)]

/-- Bytes 18 to 35 of a key are leanVM's encoding of its public parameter. -/
theorem XMSSPubkey.littleEndianBytes_parameter_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 18 key.toLeanVM.fields.parameter = key.bytes.toList.drop 18 := by
  rw [← key.toBytes_fields_toLeanVM, PublicKeyFields.toBytes,
    List.drop_left' (length_littleEndianBytes_digest _)]

/-- Written back with leanVM's encoder, leanVM's fields of a key give leanVM's key. -/
theorem XMSSPubkey.toPublicKey_fields_toLeanVM (key : XMSSPubkey) :
    key.toLeanVM.fields.toPublicKey = key.toLeanVM :=
  PublicKey.fields_toPublicKey key.toLeanVM

/-- Each value of leanVM's fields of a key is read from exactly one key. -/
theorem XMSSPubkey.fields_toLeanVM_bijective :
    Function.Bijective fun key : XMSSPubkey => key.toLeanVM.fields := by
  refine ⟨fun a b same => XMSSPubkey.toLeanVM_injective ?_, fun fields => ?_⟩
  · -- The fields determine the key that leanVM's encoder writes.
    have keys := congrArg PublicKeyFields.toPublicKey same
    simpa only [XMSSPubkey.toPublicKey_fields_toLeanVM] using keys
  · -- The key that holds the bytes of leanVM's encoding of the fields.
    exact ⟨⟨fields.toPublicKey.bytes⟩, PublicKeyFields.toPublicKey_fields fields⟩

/-! ## The layout of a signature, through leanVM's codecs -/

/-- Written back with leanVM's encoder, leanVM's fields of a signature give its bytes. -/
theorem XMSSSignature.toBytes_fields_toLeanVM (signature : XMSSSignature) :
    signature.toLeanVM.fields.toBytes = signature.toList :=
  Signature.fields_toBytes signature.toLeanVM

/-- Bytes 0 to 3 of a signature are leanVM's encoding of its leaf index. -/
theorem XMSSSignature.littleEndianBytes_leafIndex_toLeanVM (signature : XMSSSignature) :
    littleEndianBytes 4 (BitVec.ofNat 32 signature.toLeanVM.fields.leafIndex.val) =
      signature.toList.take 4 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, List.take_left' (length_littleEndianBytes 4 _)]

/-- Bytes 4 to 21 of a signature are leanVM's encoding of its randomizer. -/
theorem XMSSSignature.littleEndianBytes_randomizer_toLeanVM (signature : XMSSSignature) :
    littleEndianBytes 18 signature.toLeanVM.fields.randomizer =
      (signature.toList.drop 4).take 18 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, List.drop_left' (length_littleEndianBytes 4 _),
    List.take_left' (length_littleEndianBytes_digest _)]

/-- Bytes 22 to 1317 of a signature are leanVM's payload of its 72 chain values. -/
theorem XMSSSignature.digestsPayload_chainValues_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.chainValues =
      (signature.toList.drop 22).take 1296 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 18),
    List.drop_left' (length_littleEndianBytes 4 _),
    List.drop_left' (length_littleEndianBytes_digest _)]
  exact (List.take_left' (digestsPayload_length _)).symm

/-- Bytes 1318 to 1893 of a signature are leanVM's payload of its 32 path nodes. -/
theorem XMSSSignature.digestsPayload_authenticationPath_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.authenticationPath = signature.toList.drop 1318 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 1314),
    ← List.drop_drop (j := 18) (i := 1296),
    List.drop_left' (length_littleEndianBytes 4 _),
    List.drop_left' (length_littleEndianBytes_digest _)]
  -- The 72 chain values take `18 * 72 = 1296` bytes.
  have length : (digestsPayload signature.toLeanVM.fields.chainValues).length = 1296 :=
    digestsPayload_length _
  exact (List.drop_left' length).symm

/-- Written back with leanVM's encoder, leanVM's fields of a signature give leanVM's signature. -/
theorem XMSSSignature.toSignature_fields_toLeanVM (signature : XMSSSignature) :
    signature.toLeanVM.fields.toSignature = signature.toLeanVM :=
  Signature.fields_toSignature signature.toLeanVM

/-- Each value of leanVM's fields of a signature is read from exactly one signature. -/
theorem XMSSSignature.fields_toLeanVM_bijective :
    Function.Bijective fun signature : XMSSSignature => signature.toLeanVM.fields := by
  refine ⟨fun a b same => XMSSSignature.toLeanVM_injective ?_, fun fields => ?_⟩
  · -- The fields determine the signature that leanVM's encoder writes.
    have signatures := congrArg SignatureFields.toSignature same
    simpa only [XMSSSignature.toSignature_fields_toLeanVM] using signatures
  · -- The signature that holds the bytes of leanVM's encoding of the fields.
    refine ⟨fields.toSignature.bytes.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount.symm, ?_⟩
    have same : XMSSSignature.toLeanVM
        (fields.toSignature.bytes.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount.symm) =
          fields.toSignature := by
      simp only [XMSSSignature.toLeanVM, Vector.cast_cast, Vector.cast_rfl]
    simp only [same, SignatureFields.toSignature_fields]

/-! ## Each byte, as bits of its field

They break when the byte order of a field or the order of the digests changes. -/

/-- Byte `i` of a key, for `i < 18`, holds bits `8 i` to `8 i + 7` of leanVM's root. -/
theorem XMSSPubkey.getElem?_root_toLeanVM (key : XMSSPubkey) (i : Fin 18) :
    key.bytes.toList[i.val]? =
      some (UInt8.ofBitVec (key.toLeanVM.fields.root.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_take_of_lt (j := 18) i.isLt, ← key.littleEndianBytes_root_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 18` bits, which the encoder takes.
  rfl

/-- Byte `18 + i` of a key holds bits `8 i` to `8 i + 7` of leanVM's public parameter. -/
theorem XMSSPubkey.getElem?_parameter_toLeanVM (key : XMSSPubkey) (i : Fin 18) :
    key.bytes.toList[18 + i.val]? =
      some (UInt8.ofBitVec (key.toLeanVM.fields.parameter.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← key.littleEndianBytes_parameter_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]

/-- Byte `i` of a signature, for `i < 4`, holds bits `8 i` to `8 i + 7` of leanVM's leaf index. -/
theorem XMSSSignature.getElem?_leafIndex_toLeanVM (signature : XMSSSignature) (i : Fin 4) :
    signature.toList[i.val]? = some (UInt8.ofBitVec
      ((BitVec.ofNat 32 signature.toLeanVM.fields.leafIndex.val).extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_take_of_lt (j := 4) i.isLt,
    ← signature.littleEndianBytes_leafIndex_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]

/-- Byte `4 + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's randomizer. -/
theorem XMSSSignature.getElem?_randomizer_toLeanVM (signature : XMSSSignature) (i : Fin 18) :
    signature.toList[4 + i.val]? =
      some (UInt8.ofBitVec (signature.toLeanVM.fields.randomizer.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 18) i.isLt,
    ← signature.littleEndianBytes_randomizer_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 18` bits, which the encoder takes.
  rfl

/-- Digest `j` of a payload is its 18 bytes from byte `18 j`. -/
private theorem chunk_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n) :
    ((digestsPayload digests).drop (18 * j.val)).take 18 = littleEndianBytes 18 (digests j) := by
  have flat :
      digestsPayload digests = (List.ofFn fun j => littleEndianBytes 18 (digests j)).flatten :=
    congrArg List.flatten List.map_ofFn
  rw [flat]
  exact chunk_flatten_ofFn_const _ (fun _ => length_littleEndianBytes_digest _) j

/-- Byte `i` of digest `j` of a payload holds bits `8 i` to `8 i + 7` of the digest. -/
private theorem getElem?_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n)
    (i : Fin 18) :
    (digestsPayload digests)[18 * j.val + i.val]? =
      some (UInt8.ofBitVec ((digests j).extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 18) i.isLt, chunk_digestsPayload]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 18` bits, which the encoder takes.
  rfl

/-- Byte `22 + 18 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's chain value `j`.
-/
theorem XMSSSignature.getElem?_chainValues_toLeanVM (signature : XMSSSignature)
    (j : Fin 72) (i : Fin 18) :
    signature.toList[22 + 18 * j.val + i.val]? =
      some (UInt8.ofBitVec
        ((signature.toLeanVM.fields.chainValues j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop,
    ← List.getElem?_take_of_lt (j := 1296) (by omega),
    ← signature.digestsPayload_chainValues_toLeanVM]
  exact getElem?_digestsPayload _ j i

/-- Byte `1318 + 18 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's path node `j`.
-/
theorem XMSSSignature.getElem?_authenticationPath_toLeanVM (signature : XMSSSignature)
    (j : Fin 32) (i : Fin 18) :
    signature.toList[1318 + 18 * j.val + i.val]? = some (UInt8.ofBitVec
      ((signature.toLeanVM.fields.authenticationPath j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop, ← signature.digestsPayload_authenticationPath_toLeanVM]
  exact getElem?_digestsPayload _ j i

end Layout

/-! ## The checks with leanVM's verification -/

/-- The signature check with leanVM's verification is leanVM's verification of the same bytes. -/
theorem XMSSChecks.leanVM_verify
    (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) (key : XMSSPubkey)
    (message : Bytes36) (signature : XMSSSignature) :
    (XMSSChecks.leanVM verifyAggregates).verify key message signature =
      EthLib.Cryptography.HashSignatures.Xmss.verify key.toLeanVM (xmssMessageOf message)
        signature.toLeanVM := by
  -- Unfold the checks only: reducing the verification itself would evaluate the scheme.
  simp only [XMSSChecks.leanVM]

/-- A key signed a message under leanVM's leanXMSS: some signature of it verifies. -/
def LeanXmssSigned (key : XMSSPubkey) (message : Bytes36) : Prop :=
  ∃ signature : EthLib.Cryptography.HashSignatures.Xmss.Signature,
    EthLib.Cryptography.HashSignatures.Xmss.verify key.toLeanVM (xmssMessageOf message)
      signature = true

end EthLib.Cryptography.Xmss
