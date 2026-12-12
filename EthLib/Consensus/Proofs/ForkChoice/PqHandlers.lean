module

public import EthLib.Consensus.Proofs.ForkChoice.Handlers

/-!
# Proofs: the checks that the fork choice adds at PQ

From PQ an attestation from a block counts only if the block and its target share a shuffling.

From PQ a vote of the payload committee carries a leanXMSS signature of its member.

[EIP-8530, Attestation Proofs][proofs] has one proof cover the committees of a block.

[EIP-8530, Keys and Signatures][keys] has validators sign with leanXMSS.

[proofs]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
[keys]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

namespace Store

open Base

variable {preset : Preset} {fork : Fork} (config : Config) (store : Store preset)

/-- The shuffling check passes exactly in three cases.

- The attestation is from the wire.
- The fork is before PQ.
- The block and the target have dependent roots for the target epoch, and the two are equal. -/
theorem validateBlockShuffling_eq_ok_iff {attestation : Attestation preset fork}
    {source : AttestationSource fork} :
    store.validateBlockShuffling attestation source = .ok () ↔
      source = .wire ∨ fork < .pq ∨
        ∃ (pq : .pq ≤ fork) (root : Since .pq fork Root) (dependent : Root),
          source = .block root ∧
          store.getShufflingDependentRoot fork (root pq) attestation.data.target.epoch =
            .ok dependent ∧
          store.getShufflingDependentRoot fork attestation.data.target.root
            attestation.data.target.epoch = .ok dependent := by
  cases source with
  | wire =>
    simp only [validateBlockShuffling, true_or]
    exact iff_of_true rfl trivial
  | block root =>
    by_cases pq : .pq ≤ fork
    · have notBefore : ¬fork < .pq := Nat.not_lt.mpr pq
      simp only [validateBlockShuffling, pq, ↓reduceDIte, bind_ok_iff]
      constructor
      · rintro ⟨blockRoot, blockOk, targetRoot, targetOk, checked⟩
        by_cases same : blockRoot = targetRoot
        · subst same
          exact .inr (.inr ⟨trivial, root, blockRoot, rfl, blockOk, targetOk⟩)
        · simp [same] at checked
      · rintro (wire | before | ⟨_, root', dependent, same, blockOk, targetOk⟩)
        · cases wire
        · exact absurd before notBefore
        · cases same
          exact ⟨dependent, blockOk, dependent, targetOk, by simp; rfl⟩
    · have before : fork < .pq := Nat.lt_of_not_le pq
      simp only [validateBlockShuffling, pq, ↓reduceDIte, before, true_or, or_true]
      exact iff_of_true rfl trivial

/-- From PQ, a vote of the payload committee passes exactly in one case.

It is for the current slot, and the validator at its index signed it with leanXMSS.

The signature is under `DOMAIN_PTC_ATTESTER` at the epoch of the slot of the vote.

Its message is the signing root padded to 36 bytes. -/
theorem validatePtcMessage_eq_ok_iff_of_pq (pq : .pq ≤ fork) {checks : SignatureChecks}
    {stateFork : Fork} {state : BeaconState preset stateFork}
    {message : PayloadAttestationMessage fork} {bound : 0 < (ptcSize preset stateFork).toNat} :
    store.validatePtcMessage config checks state message bound = .ok () ↔
      store.getCurrentSlot config = .ok message.data.slot ∧
        ∃ validator domain signingRoot,
          getValidator state message.validatorIndex = .ok validator ∧
          getDomain config state DOMAIN_PTC_ATTESTER
              (some (computeEpochAtSlot preset message.data.slot)) = .ok domain ∧
          computeSigningRoot message.data domain = .ok signingRoot ∧
          checks.xmss.verify validator.xmssPubkey (Cryptography.Xmss.padToMessage signingRoot)
            (message.xmssSignature pq) = true := by
  have notBefore : ¬fork < .pq := Nat.not_lt.mpr pq
  simp only [validatePtcMessage, notBefore, ↓reduceDIte, bind_ok_iff,
    SignatureChecks.verifyAt, pure_bind]
  constructor
  · rintro ⟨current, currentOk, checked⟩
    by_cases same : message.data.slot = current
    · subst same
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at checked
      obtain ⟨validator, validatorOk, domain, domainOk, signingRoot, rootOk, valid⟩ := checked
      refine ⟨currentOk, validator, domain, signingRoot, validatorOk, domainOk, rootOk, ?_⟩
      by_cases verified : checks.xmss.verify validator.xmssPubkey
          (Cryptography.Xmss.padToMessage signingRoot)
          (message.xmssSignature pq) = true
      · exact verified
      · simp [verified, throw, throwThe, MonadExceptOf.throw] at valid
    · simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  · rintro ⟨currentOk, validator, domain, signingRoot, validatorOk, domainOk, rootOk, verified⟩
    refine ⟨message.data.slot, currentOk, ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind_ok_iff, mapError_ok_iff]
    exact ⟨validator, validatorOk, domain, domainOk, signingRoot, rootOk, by simp [verified]; rfl⟩

end Store

end EthLib.Consensus
