module

public import EthLib.Consensus.Xmss
public import EthLib.Cryptography.Proofs.HashSignatures

/-!
# Proofs: the leanXMSS checks of the beacon chain, through leanVM

A key, a message and a signature of the beacon chain hold the same bytes as leanVM's values.

leanVM's scheme reads the fields of a key and of a signature from those bytes.

So the layout of the fields in the bytes is leanVM's, by definition.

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
