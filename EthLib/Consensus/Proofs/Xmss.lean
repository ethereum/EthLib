module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Consensus.Xmss
public import EthLib.Cryptography.Proofs.HashSignatures

/-!
# Proofs: the leanXMSS checks of the beacon chain, read through leanVM

A key, a message and a signature of the beacon chain read as leanVM's values, little-endian.

Written back with leanVM's encoding, a decoded key gives its own 32 bytes.

The signature check with leanVM's verification runs leanVM's verification on the decoded values.

leanVM gives no check of proof bytes yet, so the check of proofs stays an argument.

An assumption then says that a check of proofs accepts only signed statements.

It has content: the checks that accept every proof fail it, whenever some key did not sign.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.HashSignatures

/-! ## Reading bytes as leanVM's values -/

/-- The 16 bytes from an offset as a digest of leanVM, little-endian.

A byte past the end reads as zero, and no reader below goes past the end. -/
def xmssDigestAt {n : Nat} (bytes : Vector UInt8 n) (offset : Nat) : HashSig.Digest :=
  BitVec.ofNat 128
    (ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 => bytes.toArray.getD (offset + i) 0))

/-- A message of the beacon chain as leanVM's message: its 32 bytes, little-endian. -/
def xmssMessageOf (message : Bytes32) : Message :=
  BitVec.ofNat 256 (ByteOrder.ofLE message)

/-- A key as leanVM's key: the root from the first 16 bytes, the parameter from the last 16. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : Xmss.PublicKey where
  root := xmssDigestAt key.bytes 0
  parameter := xmssDigestAt key.bytes 16

/-- A signature as leanVM's signature, field by field in the order of its bytes. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : Xmss.Signature where
  -- Bytes 0 to 3: the leaf index, little-endian, below `256^4 = 2^32`.
  leafIndex :=
    ⟨ByteOrder.ofLE (Vector.ofFn fun i : Fin 4 => signature.toArray.getD i 0),
      by simpa [LeanXmss.lifetime, LeanXmss.logLifetime] using ByteOrder.ofLE_lt _⟩
  -- Bytes 4 to 19: the randomizer.
  randomizer := xmssDigestAt signature 4
  -- From byte `4 + 16`: the 64 chain values, 16 bytes each.
  chainValues i := xmssDigestAt signature (4 + 16 + 16 * i.val)
  -- From byte `4 + 16 + 64 * 16`: the 32 path nodes from the leaf up, 16 bytes each.
  authenticationPath i := xmssDigestAt signature (4 + 16 + 64 * 16 + 16 * i.val)

/-! ## The decoding reads back leanVM's encoding -/

/-- Below `k` bytes, reducing modulo `256^k` keeps byte `i`. -/
private theorem byte_mod_pow (x : Nat) {i k : Nat} (hi : i < k) :
    x % 256 ^ k / 256 ^ i % 256 = x / 256 ^ i % 256 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + d + 1 = i + (d + 1) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (Nat.succ_ne_zero d))]

/-- Reading `k` bytes as a little-endian number and writing it back with leanVM gives them. -/
theorem littleEndianBytes_ofLE {k : Nat} (v : Vector UInt8 k) :
    HashSig.littleEndianBytes k (BitVec.ofNat (8 * k) (ByteOrder.ofLE v)) = v.toList := by
  have h := ByteOrder.toLE_ofLE v
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro i h1 h2
  have hi : i < k := by simpa using h2
  have hv : v[i] = (ByteOrder.toLE k (ByteOrder.ofLE v))[i] := by rw [h]
  rw [Vector.getElem_toList, hv, ByteOrder.toLE_eq_div, Vector.getElem_ofFn]
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact byte_mod_pow _ hi

/-- A digest read at an offset encodes back as the 16 bytes from that offset. -/
theorem littleEndianBytes_xmssDigestAt {n : Nat} (bytes : Vector UInt8 n) (offset : Nat) :
    HashSig.littleEndianBytes 16 (xmssDigestAt bytes offset) =
      List.ofFn fun i : Fin 16 => bytes.toArray.getD (offset + i) 0 := by
  have h := littleEndianBytes_ofLE
    (Vector.ofFn fun i : Fin 16 => bytes.toArray.getD (offset + i) 0)
  rw [Vector.toList_ofFn] at h
  exact h

/-- A key, read as leanVM's key, encodes back under leanVM's encoding as its own bytes. -/
theorem XMSSPubkey.toLeanVM_toBytes (key : XMSSPubkey) :
    key.toLeanVM.toBytes = key.bytes.toList := by
  unfold XMSSPubkey.toLeanVM HashSig.PublicKey.toBytes
  simp only [littleEndianBytes_xmssDigestAt]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have h32 : i < 32 := by simpa using h2
  rw [List.getElem_append]
  split_ifs with hlt
  · rw [List.getElem_ofFn, Vector.getElem_toList]
    simp [Array.getD_eq_getD_getElem?]
    rw [getElem?_pos key.bytes i h32]
    rfl
  · rw [List.getElem_ofFn, Vector.getElem_toList]
    simp only [List.length_ofFn] at hlt ⊢
    simp [Array.getD_eq_getD_getElem?]
    rw [show 16 + (i - 16) = i by omega, getElem?_pos key.bytes i h32]
    rfl

/-- Two keys that read as the same leanVM key are the same key. -/
theorem XMSSPubkey.toLeanVM_injective : Function.Injective XMSSPubkey.toLeanVM := by
  intro a b same
  have bytes := congrArg HashSig.PublicKey.toBytes same
  rw [XMSSPubkey.toLeanVM_toBytes, XMSSPubkey.toLeanVM_toBytes] at bytes
  cases a; cases b
  simpa [Vector.toList_inj] using bytes

/-! ## The checks with leanVM's verification -/

/-- The checks with leanVM's leanXMSS verification of signatures, and a given check of proofs. -/
def XMSSChecks.leanVM (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool) :
    XMSSChecks where
  verify key message signature :=
    Xmss.verify key.toLeanVM (xmssMessageOf message) signature.toLeanVM
  verifyAggregates := verifyAggregates

/-- The signature check with leanVM's verification is leanVM's verification of the decoded values.
-/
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
