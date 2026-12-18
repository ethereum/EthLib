module

public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Cryptography.Proofs.Bls.Security.Refinement
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: a deposit signature is a proof of possession at its signing root

Ethereum registers a validator key with a deposit signature.

This is not the proof of possession of the BLS draft, §3.3.3.

A deposit signature signs the root of a deposit message, which holds the key, under its domain.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3>

This module reads that check in the random oracle model.

With the hash to `G2` modeled as the oracle, the deposit check is the proof-of-possession test.

It verifies a signature under the key on the hash of the deposit signing root.

So an honest key's deposit signature plays the role of its proof of possession.

Such a signature exists and passes the check.

A separate module shows that the deposit domain separates this hash from those of other messages.

No deposit signing root is the signing root of an attestation, a block or a sync message.

The exception is a collision of the node hash.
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
    (hr : computeSigningRoot ({ pubkey, withdrawalCredentials := wc, amount } : DepositMessage)
        domain = .ok signingRoot) :
    isValidDepositMessageSignature config SignatureChecks.bls domainType pubkey wc amount sig =
      .ok (verify pubkey (bytesOfVector signingRoot) sig) := by
  simp only [isValidDepositMessageSignature, hd, hr, liftSsz, Except.mapError, bind, Except.bind,
    pure, Except.pure, SignatureChecks.bls]

/-- In the random oracle model, the deposit check is the proof-of-possession test.

The test accepts the signature under the key on the oracle's hash of the deposit signing root. -/
theorem isValidDepositMessageSignature_bls_oracle (domainType : DomainType) (pubkey : BLSPubkey)
    (wc : Bytes32) (amount : Gwei) (sig : BLSSignature) {domain : Domain} {signingRoot : Root}
    -- The domain computed for the domain type is `domain`.
    (hd : computeDomain config domainType = .ok domain)
    -- The signing root of the deposit message of `pubkey`, `wc` and `amount` is `signingRoot`.
    (hr : computeSigningRoot ({ pubkey, withdrawalCredentials := wc, amount } : DepositMessage)
        domain = .ok signingRoot) :
    -- The deposit message check with BLS signatures gives the result below.
    isValidDepositMessageSignature config SignatureChecks.bls domainType pubkey wc amount sig =
      -- It is the test of the signature under the key on the oracle's hash of the signing root.
      .ok (byteVerify (bytesOfVector pubkey.bytes) (bytesOfVector sig)
        (hashPoint (bytesOfVector signingRoot))) := by
  rw [isValidDepositMessageSignature_bls_eq domainType pubkey wc amount sig hd hr,
    byteVerify_hashPoint pubkey (bytesOfVector signingRoot) sig]

/-- The validator deposit check is the proof-of-possession test under the deposit domain.

The deposit domain is that of the deposit domain type, at the genesis version and a zero root. -/
theorem isValidDepositSignature_bls_oracle (pubkey : BLSPubkey) (wc : Bytes32) (amount : Gwei)
    (sig : BLSSignature) {domain : Domain} {signingRoot : Root}
    -- The domain computed for the deposit domain type is `domain`.
    (hd : computeDomain config DOMAIN_DEPOSIT = .ok domain)
    -- The signing root of the deposit message of `pubkey`, `wc` and `amount` is `signingRoot`.
    (hr : computeSigningRoot ({ pubkey, withdrawalCredentials := wc, amount } : DepositMessage)
        domain = .ok signingRoot) :
    -- The validator deposit check with BLS signatures gives the result below.
    isValidDepositSignature config SignatureChecks.bls pubkey wc amount sig =
      -- It is the test of the signature under the key on the oracle's hash of the signing root.
      .ok (byteVerify (bytesOfVector pubkey.bytes) (bytesOfVector sig)
        (hashPoint (bytesOfVector signingRoot))) :=
  isValidDepositMessageSignature_bls_oracle DOMAIN_DEPOSIT pubkey wc amount sig hd hr

/-- An honest key's deposit signature exists and passes the deposit check.

The key signs the signing root of its own deposit message, which the check recomputes.

So the proof-of-possession test has content: the honest proof is a signature of the key. -/
theorem exists_sign_isValidDepositSignature (sk : SecretKey) (wc : Bytes32) (amount : Gwei)
    {domain : Domain} {signingRoot : Root}
    (hd : computeDomain config DOMAIN_DEPOSIT = .ok domain)
    (hr : computeSigningRoot ({ pubkey := skToPk sk, withdrawalCredentials := wc, amount } :
        DepositMessage) domain = .ok signingRoot) :
    ∃ sig, sign sk (bytesOfVector signingRoot) = .ok sig ∧
      isValidDepositSignature config SignatureChecks.bls (skToPk sk) wc amount sig = .ok true := by
  obtain ⟨sig, hsig, hver⟩ := verify_sign sk (bytesOfVector signingRoot)
  exact ⟨sig, hsig, by
    rw [isValidDepositSignature,
      isValidDepositMessageSignature_bls_eq DOMAIN_DEPOSIT (skToPk sk) wc amount sig hd hr, hver]⟩

end EthLib.Consensus.DirectSafety
