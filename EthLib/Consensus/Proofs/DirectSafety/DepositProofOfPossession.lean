module

public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Cryptography.Proofs.Bls.Security.Refinement
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: a deposit signature is a proof of possession at its signing root

Ethereum registers a validator key with a deposit signature.

It does not use the proof of possession of the BLS draft, §3.3.3.

A deposit signature signs the root of a deposit message under the deposit domain.

The message holds the key.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3>

This module reads that check in the random oracle model.

With the hash to `G2` modeled as the oracle, the deposit check is the proof-of-possession test.

It is a signature that verifies under the key on the hash of the deposit signing root.

So an honest key's deposit signature plays the role of its proof of possession.

Such a signature exists and passes the check.

A separate module shows that the deposit domain separates this hash from other message hashes.

No deposit signing root is the signing root of an attestation, a block or a sync message.

That holds unless the node hash collides.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Cryptography.Bls.Security Cryptography.Bls.Signatures

variable {config : Config}

/-- The deposit check reads as a verification of the signing root of the deposit message.

The domain and the signing root are those that the check computes. -/
theorem isValidDepositMessageSignature_bls_eq (domainType : DomainType) (pubkey : BLSPubkey)
    (wc : Bytes32) (amount : Gwei) (sig : BLSSignature) {domain : Domain} {signingRoot : Root}
    (hd : computeDomain config domainType = .ok domain)
    (hr : computeSigningRoot (⟨pubkey, wc, amount⟩ : DepositMessage) domain = .ok signingRoot) :
    isValidDepositMessageSignature config SignatureChecks.bls domainType pubkey wc amount sig =
      .ok (verify pubkey (packBytes signingRoot) sig) := by
  simp only [isValidDepositMessageSignature, hd, hr, liftSsz, Except.mapError, bind, Except.bind,
    pure, Except.pure, SignatureChecks.bls]

/-- In the random oracle model, the deposit check is the proof-of-possession test.

The test accepts the signature under the key on the oracle's hash of the deposit signing root. -/
theorem isValidDepositMessageSignature_bls_oracle (domainType : DomainType) (pubkey : BLSPubkey)
    (wc : Bytes32) (amount : Gwei) (sig : BLSSignature) {domain : Domain} {signingRoot : Root}
    (hd : computeDomain config domainType = .ok domain)
    (hr : computeSigningRoot (⟨pubkey, wc, amount⟩ : DepositMessage) domain = .ok signingRoot) :
    isValidDepositMessageSignature config SignatureChecks.bls domainType pubkey wc amount sig =
      .ok (byteVerify (packBytes pubkey.bytes) (packBytes sig)
        (hashPoint (packBytes signingRoot))) := by
  rw [isValidDepositMessageSignature_bls_eq domainType pubkey wc amount sig hd hr,
    byteVerify_hashPoint pubkey (packBytes signingRoot) sig]

/-- The validator deposit check is the proof-of-possession test under the deposit domain.

The deposit domain is that of the deposit domain type, at the genesis version and a zero root. -/
theorem isValidDepositSignature_bls_oracle (pubkey : BLSPubkey) (wc : Bytes32) (amount : Gwei)
    (sig : BLSSignature) {domain : Domain} {signingRoot : Root}
    (hd : computeDomain config DOMAIN_DEPOSIT = .ok domain)
    (hr : computeSigningRoot (⟨pubkey, wc, amount⟩ : DepositMessage) domain = .ok signingRoot) :
    isValidDepositSignature config SignatureChecks.bls pubkey wc amount sig =
      .ok (byteVerify (packBytes pubkey.bytes) (packBytes sig)
        (hashPoint (packBytes signingRoot))) :=
  isValidDepositMessageSignature_bls_oracle DOMAIN_DEPOSIT pubkey wc amount sig hd hr

/-- An honest key's deposit signature exists and passes the deposit check.

The key signs the signing root of its own deposit message, which the check recomputes.

So the proof-of-possession test has content: the honest proof is a signature of the key. -/
theorem exists_sign_isValidDepositSignature (sk : SecretKey) (wc : Bytes32) (amount : Gwei)
    {domain : Domain} {signingRoot : Root}
    (hd : computeDomain config DOMAIN_DEPOSIT = .ok domain)
    (hr : computeSigningRoot (⟨skToPk sk, wc, amount⟩ : DepositMessage) domain = .ok signingRoot) :
    ∃ sig, sign sk (packBytes signingRoot) = .ok sig ∧
      isValidDepositSignature config SignatureChecks.bls (skToPk sk) wc amount sig = .ok true := by
  obtain ⟨sig, hsig, hver⟩ := verify_sign sk (packBytes signingRoot)
  exact ⟨sig, hsig, by
    rw [isValidDepositSignature,
      isValidDepositMessageSignature_bls_eq DOMAIN_DEPOSIT (skToPk sk) wc amount sig hd hr, hver]⟩

end EthLib.Consensus.DirectSafety
