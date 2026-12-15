module

public import EthLib.Consensus.HonestBuilder
public import EthLib.Consensus.HonestValidator
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.Block

/-!
# Proofs: the BLS signatures of envelopes and preferences, and the leanXMSS key of a builder

Before PQ a builder signs its envelope with BLS, under the builder domain of the current epoch.

A proposer signs its preferences with BLS, under the preferences domain of the proposal epoch.

From PQ a builder that a BLS key registers gets the last 36 bytes of that key as its leanXMSS key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork}

/-- The envelope signature is the BLS signature of the signing root of the envelope.

The root is under the builder domain at the current epoch of the state.

Builders sign with BLS before PQ only, but the rule itself takes no fork. -/
theorem getExecutionPayloadEnvelopeSignature_eq_ok_iff {config : Config}
    {state : BeaconState preset fork} {envelope : ExecutionPayloadEnvelope preset fork}
    {key : Signatures.SecretKey} {signature : BLSSignature} :
    getExecutionPayloadEnvelopeSignature config state envelope key = .ok signature ↔
      ∃ domain root, getDomain config state DOMAIN_BEACON_BUILDER = .ok domain ∧
        computeSigningRoot envelope domain = .ok root ∧
        Signatures.sign key (bytesOfVector root) = .ok signature := by
  unfold getExecutionPayloadEnvelopeSignature builderSigningRoot
  simp only [bind_ok_iff, mapError_ok_iff, liftAccessor_ok, liftSsz_ok]
  constructor
  · rintro ⟨root, ⟨domain, domained, rooted⟩, signed⟩
    exact ⟨domain, root, domained, rooted, signed⟩
  · rintro ⟨domain, root, domained, rooted, signed⟩
    exact ⟨root, ⟨domain, domained, rooted⟩, signed⟩

/-- The signature of preferences is the BLS signature of their signing root.

The root is under the preferences domain, at the fork version of the epoch of the proposal slot.

The domain reads the root of the genesis validators of the state.

Proposers sign with BLS before PQ only, but the rule itself takes no fork. -/
theorem getProposerPreferencesSignature_eq_ok_iff {config : Config}
    {state : BeaconState preset fork} {preferences : ProposerPreferences}
    {key : Signatures.SecretKey} {signature : BLSSignature} :
    getProposerPreferencesSignature config state preferences key = .ok signature ↔
      ∃ domain root, computeDomain config DOMAIN_PROPOSER_PREFERENCES
          (config.computeForkVersion (computeEpochAtSlot preset preferences.proposalSlot))
          state.genesisValidatorsRoot = .ok domain ∧
        computeSigningRoot preferences domain = .ok root ∧
        Signatures.sign key (bytesOfVector root) = .ok signature := by
  unfold getProposerPreferencesSignature proposerPreferencesSigningRoot
  simp only [bind_ok_iff, mapError_ok_iff]
  constructor
  · rintro ⟨root, ⟨domain, domained, rooted⟩, signed⟩
    exact ⟨domain, root, domained, rooted, signed⟩
  · rintro ⟨domain, root, domained, rooted, signed⟩
    exact ⟨root, ⟨domain, domained, rooted⟩, signed⟩

/-- From PQ the leanXMSS key of a builder with a BLS key is the last 36 of its 48 bytes. -/
theorem Builder.xmssPubkeyAt_of_pq (pq : .pq ≤ fork) (pubkey : BLSPubkey) :
    Builder.xmssPubkeyAt fork pubkey = ⟨pubkey.bytes.extract 12 48⟩ := by
  simp only [Builder.xmssPubkeyAt, pq, ↓reduceIte]

/-- Before PQ the leanXMSS key of a builder is the zero key. -/
theorem Builder.xmssPubkeyAt_of_lt_pq (before : fork < .pq) (pubkey : BLSPubkey) :
    Builder.xmssPubkeyAt fork pubkey = Validator.zeroXmssPubkey := by
  have later : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [Builder.xmssPubkeyAt, later, ↓reduceIte]

end EthLib.Consensus
