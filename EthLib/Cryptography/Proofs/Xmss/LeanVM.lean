module

public import EthLib.Cryptography.Proofs.HashSignatures
public import EthLib.Cryptography.Xmss.Checks
public import Common.LeanXmss.Codec
public import Mathlib.Logic.Function.Defs
import EthLib.Cryptography.Proofs.Hash.Keccak.LeanVM

/-!
# Proofs: the leanXMSS checks, through leanVM

A key, a message and a signature here hold the same bytes as leanVM's values.

leanVM's proofs of its codecs place each field at its offset in leanXMSS's layout.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base Cryptography.HashSignatures

/-! ## The bytes as leanVM's values -/

/-- leanVM's message holds the bytes of the message. -/
@[simp] theorem xmssMessageOf_bytes (message : Bytes40) :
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

[layout]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean
-/

section Layout

open HashSig LeanXmss

/-- Written back with leanVM's encoder, leanVM's fields of a key give the bytes of the key. -/
theorem XMSSPubkey.toBytes_fields_toLeanVM (key : XMSSPubkey) :
    key.toLeanVM.fields.toBytes = key.bytes.toList :=
  PublicKey.fields_toBytes key.toLeanVM

/-- Bytes 0 to 19 of a key are leanVM's encoding of its parameter. -/
theorem XMSSPubkey.littleEndianBytes_parameter_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 20 key.toLeanVM.fields.parameter = key.bytes.toList.take 20 := by
  rw [← key.toBytes_fields_toLeanVM, PublicKeyFields.toBytes,
    List.take_left' (length_littleEndianBytes 20 key.toLeanVM.fields.parameter)]

/-- Bytes 20 to 39 of a key are leanVM's encoding of its Merkle root. -/
theorem XMSSPubkey.littleEndianBytes_root_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 20 key.toLeanVM.fields.root = key.bytes.toList.drop 20 := by
  rw [← key.toBytes_fields_toLeanVM, PublicKeyFields.toBytes,
    List.drop_left' (length_littleEndianBytes 20 key.toLeanVM.fields.parameter)]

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
theorem XMSSSignature.bigEndianBytes_leafIndex_toLeanVM (signature : XMSSSignature) :
    (littleEndianBytes 4 (BitVec.ofNat 32 signature.toLeanVM.fields.leafIndex.val)).reverse =
      signature.toList.take 4 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, List.take_left' (List.length_reverse.trans (length_littleEndianBytes 4 _))]

/-- Bytes 4 to 23 of a signature are leanVM's encoding of its randomizer. -/
theorem XMSSSignature.littleEndianBytes_randomizer_toLeanVM (signature : XMSSSignature) :
    littleEndianBytes 20 signature.toLeanVM.fields.randomizer =
      (signature.toList.drop 4).take 20 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, List.drop_left' (List.length_reverse.trans (length_littleEndianBytes 4 _)),
    List.take_left' (length_littleEndianBytes_digest _)]

/-- Bytes 24 to 1623 of a signature are leanVM's payload of its 80 chain values. -/
theorem XMSSSignature.digestsPayload_chainValues_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.chainValues =
      (signature.toList.drop 24).take 1600 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 20),
    List.drop_left' (List.length_reverse.trans (length_littleEndianBytes 4 _)),
    List.drop_left' (length_littleEndianBytes_digest _)]
  exact (List.take_left' (digestsPayload_length _)).symm

/-- Bytes 1624 to 2263 of a signature are leanVM's payload of its 32 path nodes. -/
theorem XMSSSignature.digestsPayload_authenticationPath_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.authenticationPath = signature.toList.drop 1624 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 1620),
    ← List.drop_drop (j := 20) (i := 1600),
    List.drop_left' (List.length_reverse.trans (length_littleEndianBytes 4 _)),
    List.drop_left' (length_littleEndianBytes_digest _)]
  -- The 80 chain values take `20 * 80 = 1600` bytes.
  have length : (digestsPayload signature.toLeanVM.fields.chainValues).length = 1600 :=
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

/-- Byte `i` of a key, for `i < 20`, holds bits `8 i` to `8 i + 7` of leanVM's public parameter. -/
theorem XMSSPubkey.getElem?_parameter_toLeanVM (key : XMSSPubkey) (i : Fin 20) :
    key.bytes.toList[i.val]? =
      some (UInt8.ofBitVec (key.toLeanVM.fields.parameter.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_take_of_lt (j := 20) i.isLt, ← key.littleEndianBytes_parameter_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]

/-- Byte `20 + i` of a key holds bits `8 i` to `8 i + 7` of leanVM's Merkle root. -/
theorem XMSSPubkey.getElem?_root_toLeanVM (key : XMSSPubkey) (i : Fin 20) :
    key.bytes.toList[20 + i.val]? =
      some (UInt8.ofBitVec (key.toLeanVM.fields.root.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← key.littleEndianBytes_root_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 20` bits, which the encoder takes.
  rfl

/-- Byte `i` of a signature holds byte `3 - i` of the leaf index, counting from its low end. -/
theorem XMSSSignature.getElem?_leafIndex_toLeanVM (signature : XMSSSignature) (i : Fin 4) :
    signature.toList[i.val]? = some (UInt8.ofBitVec
      ((BitVec.ofNat 32 signature.toLeanVM.fields.leafIndex.val).extractLsb'
        (8 * (3 - i.val)) 8)) := by
  rw [← List.getElem?_take_of_lt (j := 4) i.isLt,
    ← signature.bigEndianBytes_leafIndex_toLeanVM,
    List.getElem?_reverse' (j := 3 - i.val) (by rw [length_littleEndianBytes]; omega)]
  have inside : 3 - i.val < 4 := by omega
  simp only [littleEndianBytes, List.getElem?_ofFn, inside, ↓reduceDIte]

/-- Byte `4 + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's randomizer. -/
theorem XMSSSignature.getElem?_randomizer_toLeanVM (signature : XMSSSignature) (i : Fin 20) :
    signature.toList[4 + i.val]? =
      some (UInt8.ofBitVec (signature.toLeanVM.fields.randomizer.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 20) i.isLt,
    ← signature.littleEndianBytes_randomizer_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 20` bits, which the encoder takes.
  rfl

/-- Digest `j` of a payload is its 20 bytes from byte `20 j`. -/
private theorem chunk_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n) :
    ((digestsPayload digests).drop (20 * j.val)).take 20 = littleEndianBytes 20 (digests j) := by
  have flat :
      digestsPayload digests = (List.ofFn fun j => littleEndianBytes 20 (digests j)).flatten :=
    congrArg List.flatten List.map_ofFn
  rw [flat]
  exact chunk_flatten_ofFn_const _ (fun _ => length_littleEndianBytes_digest _) j

/-- Byte `i` of digest `j` of a payload holds bits `8 i` to `8 i + 7` of the digest. -/
private theorem getElem?_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n)
    (i : Fin 20) :
    (digestsPayload digests)[20 * j.val + i.val]? =
      some (UInt8.ofBitVec ((digests j).extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 20) i.isLt, chunk_digestsPayload]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 20` bits, which the encoder takes.
  rfl

/-- Byte `24 + 20 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's chain value `j`.
-/
theorem XMSSSignature.getElem?_chainValues_toLeanVM (signature : XMSSSignature)
    (j : Fin 80) (i : Fin 20) :
    signature.toList[24 + 20 * j.val + i.val]? =
      some (UInt8.ofBitVec
        ((signature.toLeanVM.fields.chainValues j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop,
    ← List.getElem?_take_of_lt (j := 1600) (by omega),
    ← signature.digestsPayload_chainValues_toLeanVM]
  exact getElem?_digestsPayload _ j i

/-- Byte `1624 + 20 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's path node `j`.
-/
theorem XMSSSignature.getElem?_authenticationPath_toLeanVM (signature : XMSSSignature)
    (j : Fin 32) (i : Fin 20) :
    signature.toList[1624 + 20 * j.val + i.val]? = some (UInt8.ofBitVec
      ((signature.toLeanVM.fields.authenticationPath j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop, ← signature.digestsPayload_authenticationPath_toLeanVM]
  exact getElem?_digestsPayload _ j i

end Layout

/-! ## Verification with EthLib's Keccak-256 -/

private theorem hash_eq_keccak (input : HashSig.Bytes) :
    Internal.hash input = HashSig.keccak input := by
  rw [Internal.hash, Hash.Keccak.toList_keccak256_eq_digestBytes]
  simp only [HashSig.keccak]

private theorem th_eq_th : Internal.th = HashSig.th := by
  funext parameter addr value
  rw [Internal.th, hash_eq_keccak, HashSig.th]

/-- Pairing values with digits visits the same chains as indexing the digits in leanVM. -/
private theorem leaf_eq_wotsLeaf (parameter : HashSig.Bytes) (signature : LeanXmss.Signature)
    (digits : List Nat) (size : digits.length = LeanXmss.chainCount) :
    Internal.leaf parameter signature digits size =
      HashSig.wotsLeaf parameter 0 0 signature.leafIndex LeanXmss.chainLength digits
        signature.chainValues := by
  have values : signature.chainValues.length = LeanXmss.chainCount := by
    simp [LeanXmss.Signature.chainValues, HashSig.chunks]
  simp only [Internal.leaf, th_eq_th, HashSig.wotsLeaf, HashSig.chain]
  -- The two lists have the same length, so every chain has a digit.
  congr 2
  apply List.ext_getElem (by simp [values, size])
  intro i _ h
  have hi : i < digits.length := by simpa [values, size] using h
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- On every key, message and signature the optimized verifier gives leanVM's verdict. -/
theorem verify_eq_leanVM (key : XMSSPubkey) (message : Bytes40) (signature : XMSSSignature) :
    verify key message signature =
      LeanXmss.verify key.toLeanVM (xmssMessageOf message) signature.toLeanVM := by
  -- Replace the digest, chain ends and tree hashes. Both sides use the same path fold.
  simp only [verify, hash_eq_keccak, th_eq_th, leaf_eq_wotsLeaf, LeanXmss.verify]
  rfl

/-! ## The checks with leanVM's verification -/

/-- The leanXMSS check agrees with leanVM on the same bytes for any check of aggregate proofs. -/
theorem XMSSChecks.leanVM_verify
    (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) (key : XMSSPubkey)
    (message : Bytes40) (signature : XMSSSignature) :
    (XMSSChecks.leanVM verifyAggregates).verify key message signature =
      EthLib.Cryptography.HashSignatures.Xmss.verify key.toLeanVM (xmssMessageOf message)
        signature.toLeanVM := by
  simp only [XMSSChecks.leanVM, XMSSChecks.verify, verify_eq_leanVM,
    EthLib.Cryptography.HashSignatures.Xmss.verify]

/-- A key signed a message under leanVM's leanXMSS: some signature of it verifies. -/
def LeanXmssSigned (key : XMSSPubkey) (message : Bytes40) : Prop :=
  ∃ signature : EthLib.Cryptography.HashSignatures.Xmss.Signature,
    EthLib.Cryptography.HashSignatures.Xmss.verify key.toLeanVM (xmssMessageOf message)
      signature = true

end EthLib.Cryptography.Xmss
