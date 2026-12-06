module

public import EthLib.Consensus.Xmss
public import EthLib.Cryptography.Proofs.HashSignatures
import LeanXmss.Codec

/-!
# Proofs: the leanXMSS checks of the beacon chain, through leanVM

A key, a message and a signature of the beacon chain hold the same bytes as leanVM's values.

leanVM's scheme reads the fields of a key and of a signature from those bytes.

leanVM's proofs of its codecs then place each field at its offset in leanXMSS's layout.

The signature check with leanVM's verification runs leanVM's verification on the bytes.

leanVM gives no check of proof bytes yet, so the check of proofs stays an argument.

An assumption then says that a check of proofs accepts only signed statements.

It has content: the checks that accept every proof fail it, whenever some key did not sign.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.HashSignatures

/-! ## The bytes as leanVM's values -/

/-- A message of the beacon chain as leanVM's message: the same 32 bytes. -/
def xmssMessageOf (message : Bytes32) : Message :=
  ⟨message⟩

/-- A key as leanVM's key: the same 32 bytes. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : Xmss.PublicKey :=
  ⟨key.bytes⟩

/-- A signature of the beacon chain has as many bytes as a signature of leanVM. -/
theorem XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount :
    XMSS_SIGNATURE_SIZE.toNat = LeanXmss.signatureByteCount := by
  decide

/-- A signature as leanVM's signature: the same 1556 bytes. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : Xmss.Signature :=
  ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩

/-- leanVM's message holds the bytes of the message. -/
@[simp] theorem xmssMessageOf_bytes (message : Bytes32) :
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
  have bytes := congrArg (fun signature : Xmss.Signature => signature.bytes.toList) same
  simpa [Vector.toList_inj] using bytes

/-! ## The layout of a key, through leanVM's codecs

A theorem that names an offset breaks when the order or the offsets of the [layout][layout] change.

[layout]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/doc/lean_xmss/main.tex#L228
-/

section Layout

open HashSig LeanXmss

/-- Written back with leanVM's encoder, leanVM's fields of a key give the bytes of the key. -/
theorem XMSSPubkey.toBytes_fields_toLeanVM (key : XMSSPubkey) :
    key.toLeanVM.fields.toBytes = key.bytes.toList :=
  PublicKey.fields_toBytes key.toLeanVM

/-- Bytes 0 to 15 of a key are leanVM's encoding of its Merkle root. -/
theorem XMSSPubkey.littleEndianBytes_root_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 16 key.toLeanVM.fields.root = key.bytes.toList.take 16 := by
  rw [← key.toBytes_fields_toLeanVM, PublicKeyFields.toBytes,
    List.take_left' (length_littleEndianBytes_digest _)]

/-- Bytes 16 to 31 of a key are leanVM's encoding of its public parameter. -/
theorem XMSSPubkey.littleEndianBytes_parameter_toLeanVM (key : XMSSPubkey) :
    littleEndianBytes 16 key.toLeanVM.fields.parameter = key.bytes.toList.drop 16 := by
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

/-- Bytes 4 to 19 of a signature are leanVM's encoding of its randomizer. -/
theorem XMSSSignature.littleEndianBytes_randomizer_toLeanVM (signature : XMSSSignature) :
    littleEndianBytes 16 signature.toLeanVM.fields.randomizer =
      (signature.toList.drop 4).take 16 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, List.drop_left' (length_littleEndianBytes 4 _),
    List.take_left' (length_littleEndianBytes_digest _)]

/-- Bytes 20 to 1043 of a signature are leanVM's payload of its 64 chain values. -/
theorem XMSSSignature.digestsPayload_chainValues_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.chainValues =
      (signature.toList.drop 20).take 1024 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 16),
    List.drop_left' (length_littleEndianBytes 4 _),
    List.drop_left' (length_littleEndianBytes_digest _)]
  exact (List.take_left' (digestsPayload_length _)).symm

/-- Bytes 1044 to 1555 of a signature are leanVM's payload of its 32 path nodes. -/
theorem XMSSSignature.digestsPayload_authenticationPath_toLeanVM (signature : XMSSSignature) :
    digestsPayload signature.toLeanVM.fields.authenticationPath = signature.toList.drop 1044 := by
  rw [← signature.toBytes_fields_toLeanVM, SignatureFields.toBytes, List.append_assoc,
    List.append_assoc, ← List.drop_drop (j := 4) (i := 1040),
    ← List.drop_drop (j := 16) (i := 1024),
    List.drop_left' (length_littleEndianBytes 4 _),
    List.drop_left' (length_littleEndianBytes_digest _)]
  -- The 64 chain values take `16 * 64 = 1024` bytes.
  have length : (digestsPayload signature.toLeanVM.fields.chainValues).length = 1024 :=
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

/-- Byte `i` of a key, for `i < 16`, holds bits `8 i` to `8 i + 7` of leanVM's root. -/
theorem XMSSPubkey.getElem?_root_toLeanVM (key : XMSSPubkey) (i : Fin 16) :
    key.bytes.toList[i.val]? =
      some (UInt8.ofBitVec (key.toLeanVM.fields.root.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_take_of_lt (j := 16) i.isLt, ← key.littleEndianBytes_root_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 16` bits, which the encoder takes.
  rfl

/-- Byte `16 + i` of a key holds bits `8 i` to `8 i + 7` of leanVM's public parameter. -/
theorem XMSSPubkey.getElem?_parameter_toLeanVM (key : XMSSPubkey) (i : Fin 16) :
    key.bytes.toList[16 + i.val]? =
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
theorem XMSSSignature.getElem?_randomizer_toLeanVM (signature : XMSSSignature) (i : Fin 16) :
    signature.toList[4 + i.val]? =
      some (UInt8.ofBitVec (signature.toLeanVM.fields.randomizer.extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 16) i.isLt,
    ← signature.littleEndianBytes_randomizer_toLeanVM]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 16` bits, which the encoder takes.
  rfl

/-- Digest `j` of a payload is its 16 bytes from byte `16 j`. -/
private theorem chunk_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n) :
    ((digestsPayload digests).drop (16 * j.val)).take 16 = littleEndianBytes 16 (digests j) := by
  have flat :
      digestsPayload digests = (List.ofFn fun j => littleEndianBytes 16 (digests j)).flatten :=
    congrArg List.flatten List.map_ofFn
  rw [flat]
  exact chunk_flatten_ofFn_const _ (fun _ => length_littleEndianBytes_digest _) j

/-- Byte `i` of digest `j` of a payload holds bits `8 i` to `8 i + 7` of the digest. -/
private theorem getElem?_digestsPayload {n : Nat} (digests : Fin n → Digest) (j : Fin n)
    (i : Fin 16) :
    (digestsPayload digests)[16 * j.val + i.val]? =
      some (UInt8.ofBitVec ((digests j).extractLsb' (8 * i.val) 8)) := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (j := 16) i.isLt, chunk_digestsPayload]
  simp only [littleEndianBytes, List.getElem?_ofFn, i.isLt, ↓reduceDIte]
  -- A digest is a bit vector of `8 * 16` bits, which the encoder takes.
  rfl

/-- Byte `20 + 16 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's chain value `j`.
-/
theorem XMSSSignature.getElem?_chainValues_toLeanVM (signature : XMSSSignature)
    (j : Fin 64) (i : Fin 16) :
    signature.toList[20 + 16 * j.val + i.val]? =
      some (UInt8.ofBitVec
        ((signature.toLeanVM.fields.chainValues j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop,
    ← List.getElem?_take_of_lt (j := 1024) (by omega),
    ← signature.digestsPayload_chainValues_toLeanVM]
  exact getElem?_digestsPayload _ j i

/-- Byte `1044 + 16 j + i` of a signature holds bits `8 i` to `8 i + 7` of leanVM's path node `j`.
-/
theorem XMSSSignature.getElem?_authenticationPath_toLeanVM (signature : XMSSSignature)
    (j : Fin 32) (i : Fin 16) :
    signature.toList[1044 + 16 * j.val + i.val]? = some (UInt8.ofBitVec
      ((signature.toLeanVM.fields.authenticationPath j).extractLsb' (8 * i.val) 8)) := by
  rw [Nat.add_assoc, ← List.getElem?_drop, ← signature.digestsPayload_authenticationPath_toLeanVM]
  exact getElem?_digestsPayload _ j i

end Layout

/-! ## The checks with leanVM's verification -/

/-- The checks with leanVM's leanXMSS verification of signatures, and a given check of proofs. -/
def XMSSChecks.leanVM (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) :
    XMSSChecks where
  verify key message signature :=
    Xmss.verify key.toLeanVM (xmssMessageOf message) signature.toLeanVM
  verifyAggregates := verifyAggregates

/-- The signature check with leanVM's verification is leanVM's verification of the same bytes. -/
theorem XMSSChecks.leanVM_verify
    (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) (key : XMSSPubkey)
    (message : Bytes32) (signature : XMSSSignature) :
    (XMSSChecks.leanVM verifyAggregates).verify key message signature =
      Xmss.verify key.toLeanVM (xmssMessageOf message) signature.toLeanVM := by
  -- Unfold the checks only: reducing the verification itself would evaluate the scheme.
  simp only [XMSSChecks.leanVM]

/-- A key signed a message under leanVM's leanXMSS: some signature of it verifies. -/
def LeanXmssSigned (key : XMSSPubkey) (message : Bytes32) : Prop :=
  ∃ signature : Xmss.Signature, Xmss.verify key.toLeanVM (xmssMessageOf message) signature = true

/-! ## The assumption on the check of proofs -/

/-- The assumption on a check of proofs, for a given set of calls only.

If a call of the set accepts, each key of each statement signed the message of its statement.

With the relation of leanVM's signatures, it says that no accepted call of the set is a forgery.

A set of calls without keys makes it hold for any check, so a use names calls with keys. -/
def XMSSChecks.AggregateSoundOn (checks : XMSSChecks)
    -- Each call holds the statements and the bytes of the proof.
    --
    -- The set can be the calls that a run made.
    (calls : Array XMSSAggregateStatement × ByteArray → Prop)
    (signed : XMSSPubkey → Bytes32 → Prop) : Prop :=
  ∀ statements proof, calls (statements, proof) →
    checks.verifyAggregates statements proof = true →
      ∀ statement ∈ statements, ∀ key ∈ statement.pubkeys, signed key statement.message

/-- The assumption has content: the checks that accept every proof fail it.

This holds for every relation under which some key did not sign some message. -/
theorem XMSSChecks.not_aggregateSoundOn_acceptAll (signed : XMSSPubkey → Bytes32 → Prop)
    (key : XMSSPubkey) (message : Bytes32) (unsigned : ¬signed key message) :
    ¬XMSSChecks.acceptAll.AggregateSoundOn (fun _ => True) signed :=
  -- The checks accept a proof of the one statement that this key signed this message.
  fun sound =>
    unsigned (sound #[⟨#[key], message⟩] .empty trivial rfl ⟨#[key], message⟩ (by simp) key
      (by simp))

/-! ## The assumption on the check of signatures -/

/-- The assumption on the check of one leanXMSS signature, for a given set of calls only.

If a call of the set accepts, its key signed its message.

The relation must exclude forgeries, such as a log of the messages that a signing oracle signed.

A relation that some signature verifies holds for every accepted call, so it says nothing.

An empty set of calls makes it hold for any check, so a use names the calls that a run made. -/
def XMSSChecks.VerifySoundOn (checks : XMSSChecks)
    -- Each call holds the key, the message and the signature.
    (calls : XMSSPubkey × Bytes32 × XMSSSignature → Prop)
    (signed : XMSSPubkey → Bytes32 → Prop) : Prop :=
  ∀ key message signature, calls (key, message, signature) →
    checks.verify key message signature = true → signed key message

/-- The assumption has content: the checks that accept every signature fail it.

The set holds one call, and its key did not sign its message under the relation. -/
theorem XMSSChecks.not_verifySoundOn_acceptAll (signed : XMSSPubkey → Bytes32 → Prop)
    (key : XMSSPubkey) (message : Bytes32) (signature : XMSSSignature)
    (unsigned : ¬signed key message) :
    ¬XMSSChecks.acceptAll.VerifySoundOn (· = (key, message, signature)) signed :=
  fun sound => unsigned (sound key message signature rfl rfl)

/-- The checks that reject every signature meet the assumption, for any calls and relation. -/
theorem XMSSChecks.rejectAll_verifySoundOn
    (calls : XMSSPubkey × Bytes32 × XMSSSignature → Prop)
    (signed : XMSSPubkey → Bytes32 → Prop) : XMSSChecks.rejectAll.VerifySoundOn calls signed :=
  fun _ _ _ _ accepted => absurd accepted Bool.false_ne_true

end EthLib.Consensus
