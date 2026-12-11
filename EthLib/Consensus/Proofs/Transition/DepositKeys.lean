module

public import EthLib.Consensus.Transition.BuilderRequests
import EthLib.Cryptography.Proofs.Bls.SignaturesUnique

/-!
# Proofs: a deposit check accepts only a valid key

With the BLS checks, the deposit message check accepts a signature only under a valid key.

This holds under any domain, so for the deposits of validators and of builders.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {config : Config}

/-- With the BLS checks, the deposit message check under any domain accepts only a valid key. -/
theorem keyValidatePoint_of_isValidDepositMessageSignature {domainType : DomainType}
    {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature}
    (accepted : isValidDepositMessageSignature config .bls domainType pubkey withdrawalCredentials
      amount signature = .ok true) :
    ∃ point, G1.keyValidatePoint pubkey.bytes = .ok point := by
  -- The check accepts only when a signature verifies under the key.
  unfold isValidDepositMessageSignature at accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨_, -, _, -, verified⟩ := accepted
  simp only [pure, Except.pure, Except.ok.injEq] at verified
  exact Signatures.keyValidatePoint_of_verify verified

/-- With the BLS checks, the key of a deposit that the deposit check accepts passes validation. -/
theorem keyValidatePoint_of_isValidDepositSignature {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (accepted : isValidDepositSignature config .bls pubkey withdrawalCredentials amount signature =
      .ok true) :
    ∃ point, G1.keyValidatePoint pubkey.bytes = .ok point :=
  keyValidatePoint_of_isValidDepositMessageSignature accepted

end EthLib.Consensus
