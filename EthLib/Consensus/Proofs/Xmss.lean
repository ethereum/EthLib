module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Consensus.Xmss
public import EthLib.Cryptography.Proofs.HashSignatures

/-!
# Proofs: the leanXMSS checks of the beacon chain, read through leanVM

A key, a message and a signature of the beacon chain read as leanVM's values, little-endian.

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

end EthLib.Consensus
