module

public import EthLib.Cryptography.Xmss.Checks
public import EthLib.Cryptography.Xmss.Leaves
public import Mathlib.Data.List.Forall2

/-!
# Proofs: the assumptions on leanXMSS checks and provers

A check of proofs accepts only signed statements, and a check of signatures only signed messages.

A prover proves the signatures that it is given, and it merges proofs into a proof of their claims.

Each assumption has content: some checks fail it.

The message of a root is the root, then four zero bytes, so two roots never share one.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-! ## The message of a root -/

/-- The first 32 bytes of the message of a root are the root. -/
theorem getElem_padToMessage_of_lt (root : Bytes32) {i : Nat} (lt : i < 32) :
    (padToMessage root)[i] = root[i] := by
  rw [padToMessage, Vector.getElem_append]
  simp [lt]

/-- The last four bytes of the message of a root are zero. -/
theorem getElem_padToMessage_of_le (root : Bytes32) {i : Nat} (le : 32 ≤ i) (lt : i < 36) :
    (padToMessage root)[i] = 0 := by
  rw [padToMessage, Vector.getElem_append]
  simp [Nat.not_lt.mpr le]

/-- Two roots with one message are equal, so a signature on a message signs one root. -/
theorem padToMessage_injective : Function.Injective padToMessage := by
  intro root other same
  ext i lt
  rw [← getElem_padToMessage_of_lt root lt, ← getElem_padToMessage_of_lt other lt, same]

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
    (signed : XMSSPubkey → Bytes36 → Prop) : Prop :=
  ∀ statements proof, calls (statements, proof) →
    checks.verifyAggregates statements proof = true →
      ∀ statement ∈ statements, ∀ key ∈ statement.pubkeys, signed key statement.message

/-- The assumption has content: the checks that accept every proof fail it.

This holds for every relation under which some key did not sign some message. -/
theorem XMSSChecks.not_aggregateSoundOn_acceptAll (signed : XMSSPubkey → Bytes36 → Prop)
    (key : XMSSPubkey) (message : Bytes36) (unsigned : ¬signed key message) :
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
    (calls : XMSSPubkey × Bytes36 × XMSSSignature → Prop)
    (signed : XMSSPubkey → Bytes36 → Prop) : Prop :=
  ∀ key message signature, calls (key, message, signature) →
    checks.verify key message signature = true → signed key message

/-- The assumption has content: the checks that accept every signature fail it.

The set holds one call, and its key did not sign its message under the relation. -/
theorem XMSSChecks.not_verifySoundOn_acceptAll (signed : XMSSPubkey → Bytes36 → Prop)
    (key : XMSSPubkey) (message : Bytes36) (signature : XMSSSignature)
    (unsigned : ¬signed key message) :
    ¬XMSSChecks.acceptAll.VerifySoundOn (· = (key, message, signature)) signed :=
  fun sound => unsigned (sound key message signature rfl rfl)

/-- The checks that reject every signature meet the assumption, for any calls and relation. -/
theorem XMSSChecks.rejectAll_verifySoundOn
    (calls : XMSSPubkey × Bytes36 × XMSSSignature → Prop)
    (signed : XMSSPubkey → Bytes36 → Prop) : XMSSChecks.rejectAll.VerifySoundOn calls signed :=
  fun _ _ _ _ accepted => absurd accepted Bool.false_ne_true

/-! ## The assumption on a key pair -/

/-- The assumption on a key pair: the checks accept what the secret key signs at a leaf of the key.

The prover signs, and the checks verify under the public key.

The secret key is a seed; the assumption is the only link between it and the public key.

The assumption holds for one key pair, so it says nothing of a public key that an attacker chose. -/
def XMSSChecks.KeyPairOn (checks : XMSSChecks) (prover : XMSSProver) (key : Bytes32)
    (pubkey : XMSSPubkey) : Prop :=
  ∀ leaf root, leaf < XMSS_KEY_LEAVES → checks.verify pubkey root (prover.sign key leaf root) = true

/-- The assumption has content: the checks that reject every signature fail it, for any key pair.

The key has a leaf. -/
theorem XMSSChecks.not_keyPairOn_rejectAll (prover : XMSSProver) (key : Bytes32)
    (pubkey : XMSSPubkey) : ¬XMSSChecks.rejectAll.KeyPairOn prover key pubkey :=
  fun pair => Bool.false_ne_true (pair 0 default (by decide))

/-- The assumption can hold: the checks that accept every signature meet it, for any key pair. -/
theorem XMSSChecks.acceptAll_keyPairOn (prover : XMSSProver) (key : Bytes32)
    (pubkey : XMSSPubkey) : XMSSChecks.acceptAll.KeyPairOn prover key pubkey :=
  fun _ _ _ => rfl

/-! ## The assumptions on a prover -/

/-- The assumption on the proofs of a prover: it proves the signatures that it is given.

There is a statement, and each statement has a key.

A STARK cannot prove an empty set of claims.

The signatures of each statement are one for each key, in order, that the checks accept.

The checks then accept the proof for the statements.

The assumption is on the prover, not on the checks: it says the prover is complete. -/
def XMSSProver.ProveCompleteWith (verify : XMSSPubkey → Bytes36 → XMSSSignature → Bool)
    (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool)
    (prover : XMSSProver) : Prop :=
  ∀ statements signatures, statements ≠ #[] → (∀ statement ∈ statements, statement.pubkeys ≠ #[]) →
    List.Forall₂ (fun statement signed => List.Forall₂
        (fun pubkey signature => verify pubkey statement.message signature = true)
        statement.pubkeys.toList signed.toList) statements.toList signatures.toList →
      verifyAggregates statements (prover.proveAggregates statements signatures) = true

/-- The prover proves the signatures that the selected checks accept. -/
def XMSSProver.ProveCompleteOn (checks : XMSSChecks) (prover : XMSSProver) : Prop :=
  prover.ProveCompleteWith checks.verify checks.verifyAggregates

/-- The assumption has content: every prover fails it against checks that reject every proof.

The checks accept every signature, so one statement with one key and its signature is enough. -/
theorem XMSSProver.not_proveCompleteOn_rejectProofs (prover : XMSSProver) :
    ¬prover.ProveCompleteOn ⟨.acceptAll, fun _ _ => false⟩ :=
  fun proves => Bool.false_ne_true (proves #[⟨#[default], default⟩] #[#[default]] (by simp)
    (by simp) (.cons (.cons rfl .nil) .nil))

/-- The assumption on the merge of STARK proofs: the merge proves the claims of its parts.

Each part pairs statements with a proof that the checks accept for them.

The checks then accept the merged proof for the statements of the parts, one after another.

The statements of the parts keep their order and repeats, and they hold the union of the claims.

There is at least one part, since a STARK cannot prove an empty set of claims. -/
def XMSSProver.MergeSoundWith (verifyAggregates : Array XMSSAggregateStatement → ByteArray → Bool)
    (prover : XMSSProver) : Prop :=
  ∀ parts : Array (Array XMSSAggregateStatement × ByteArray), parts ≠ #[] →
    (∀ part ∈ parts, verifyAggregates part.1 part.2 = true) →
      verifyAggregates (parts.flatMap (·.1)) (prover.mergeProofs (parts.map (·.2))) = true

/-- The prover merges the proofs that the selected checks accept. -/
def XMSSProver.MergeSoundOn (checks : XMSSChecks) (prover : XMSSProver) : Prop :=
  prover.MergeSoundWith checks.verifyAggregates

/-- The assumption has content: every prover fails it against checks of one statement per proof.

The checks accept a proof exactly when it is for one statement, and reject every signature.

Two parts each hold the one statement, and the merge must prove both. -/
theorem XMSSProver.not_mergeSoundOn_oneStatement (prover : XMSSProver) :
    ¬prover.MergeSoundOn ⟨.rejectAll, fun statements _ => statements.size == 1⟩ := by
  intro merges
  -- Each part is one statement with one key, and an empty proof.
  let part : Array XMSSAggregateStatement × ByteArray := (#[⟨#[default], default⟩], .empty)
  have accepted := merges #[part, part] (by simp) (by simp [part])
  simp [part] at accepted

end EthLib.Cryptography.Xmss
