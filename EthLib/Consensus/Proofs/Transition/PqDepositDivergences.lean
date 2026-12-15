module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.UpgradePq.DepositKeys
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.DepositVrfRoot
public import EthLib.Consensus.Proofs.Signing
public import EthLib.Cryptography.Proofs.Bls.Signatures

/-!
# Proofs: two deposits that the PQ rules treat apart from the rules around them

Both follow the rules as they stand, and `SOUNDNESS.md` records each one.

- A Heze deposit whose key field starts with the zero prefix fails the BLS check at Heze.
  The upgrade keeps it, and at PQ it adds a validator with no signature check.
- A legacy deposit meets the preregistration of its derived key through its signature field.
  Its validator still takes the derived VRF root, so the preregistered root is not used.

[EIP-8530, Execution Requests][requests] specifies the key formats and the VRF root.

[EIP-8205, Consensus Layer][prereg] specifies the preregistrations.

[requests]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
[prereg]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## A key field with the zero prefix -/

/-- The first byte of a key in request form is zero. -/
theorem requestPubkey_head (key : XMSSPubkey) : (requestPubkey key).bytes[0] = 0 := by
  simp only [requestPubkey, XMSS_DEPOSIT_PREFIX]
  rw [Vector.getElem_append_left (by decide)]
  simp

/-- No BLS signature verifies under a key in request form.

Its first byte clears the compression bit, so key validation rejects it. -/
theorem verify_requestPubkey (key : XMSSPubkey) (msg : ByteArray) (sig : BLSSignature) :
    Signatures.verify (requestPubkey key) msg sig = false := by
  have head := requestPubkey_head key
  have rejected : G1.keyValidatePoint (requestPubkey key).bytes = .error .invalidG1Point := by
    unfold G1.keyValidatePoint G1.uncompress
    simp [head, bind, Except.bind]
  unfold Signatures.verify Signatures.coreVerify
  rw [exactBytes?_bytesOfVector]
  dsimp only
  split
  · rfl
  · rw [exactBytes?_bytesOfVector]
    dsimp only
    rw [rejected]
    simp

/-- The deposit check of a real chain rejects every deposit to a key in request form. -/
theorem isValidDepositSignature_requestPubkey (key : XMSSPubkey) (credentials : Bytes32)
    (amount : Gwei) (signature : BLSSignature) :
    isValidDepositSignature config .bls (requestPubkey key) credentials amount signature =
      .ok false := by
  obtain ⟨domain, domained⟩ := computeDomain_total config DOMAIN_DEPOSIT
    config.GENESIS_FORK_VERSION (Vector.replicate 32 0)
  obtain ⟨root, rooted⟩ := computeSigningRoot_total
    (⟨requestPubkey key, credentials, amount⟩ : DepositMessage)
    (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  simp only [isValidDepositSignature, isValidDepositMessageSignature, liftSsz, domained, rooted,
    bind, Except.bind, Except.mapError, pure, Except.pure, SignatureChecks.bls,
    verify_requestPubkey]

/-- Before PQ, a deposit to a new key in request form changes nothing on a real chain.

From Heze BLS credentials are refused.

Any other credentials, and every credential before Heze, fail the BLS check. -/
theorem applyPendingDeposit_requestPubkey_of_lt_pq (before : fork < .pq)
    {state : BeaconState preset fork}
    {deposit : PendingDeposit} {key : XMSSPubkey} (named : deposit.pubkey = requestPubkey key)
    (new : ∀ validator ∈ state.validators.data, validator.pubkey ≠ deposit.pubkey) :
    applyPendingDeposit config .bls state deposit = .ok state := by
  have absent : state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork deposit.pubkey) = none := by
    rw [depositRegistryKey_of_lt_pq before, Array.findIdx?_eq_none_iff]
    exact fun validator member => by simpa using new validator member
  obtain ⟨pubkey, credentials, amount, signature, slot⟩ := deposit
  subst named
  simp only [applyPendingDeposit, absent,
    depositSignatureAccepted_of_lt_pq before,
    isValidDepositSignature_requestPubkey, bind, Except.bind, pure, Except.pure]
  split <;> simp

/-- From PQ, a deposit to a new key in request form adds a validator, under any checks.

It fails only as the addition does, when the registry is full.

The validator takes the first 36 bytes of the signature field as its VRF root.

It neither exits nor withdraws, unlike the validator of a legacy deposit.

Its credentials must not be BLS credentials. -/
theorem applyPendingDeposit_pq_requestPubkey (pq : .pq ≤ fork) {checks : SignatureChecks}
    {state : BeaconState preset fork} {deposit : PendingDeposit} {key : XMSSPubkey}
    (named : deposit.pubkey = requestPubkey key)
    (new : ∀ validator ∈ state.validators.data, validator.pubkey ≠ deposit.pubkey)
    (notBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]) :
    applyPendingDeposit config checks state deposit =
      addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials deposit.amount
        { DepositExtras.none with vrfRoot := Vector.ofFn fun i => deposit.signature[i.val] } := by
  have notLegacy : isLegacyPubkey deposit.pubkey.bytes = false := by
    rw [named]
    show isLegacyPubkey (XMSS_DEPOSIT_PREFIX ++ key.bytes) = false
    simpa using isLegacyPubkey_append_iff XMSS_DEPOSIT_PREFIX key.bytes
  have registry : depositRegistryKey fork deposit.pubkey = deposit.pubkey := by
    rw [named]
    simp only [depositRegistryKey, pq, ↓reduceIte]
    exact congrArg requestPubkey (computeDepositPubkey_prefixed key)
  have absent : state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork deposit.pubkey) = none := by
    rw [registry, Array.findIdx?_eq_none_iff]
    exact fun validator member => by simpa using new validator member
  have notBoth : ¬(.hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :=
    fun both => notBls both.2
  have checked : checkDepositExtras config state deposit = .ok () := by
    simp [checkDepositExtras, notLegacy, pure, Except.pure]
  have extras : depositExtras config state deposit =
      { DepositExtras.none with vrfRoot := Vector.ofFn fun i => deposit.signature[i.val] } := by
    simp [depositExtras, pq, notLegacy, computeDepositVrfRoot]
  simp only [applyPendingDeposit, absent, notBoth, ↓reduceIte, depositSignatureAccepted, pq,
    checked, extras, bind, Except.bind, pure, Except.pure]

/-- A pending deposit to a new key in request form is dropped at Heze and kept at PQ.

At Heze it changes nothing: BLS credentials are refused, and others fail the BLS check.

The upgrade to PQ keeps it in its place, unchanged.

At PQ, with credentials other than BLS, it adds a validator to a state with no such key.

It fails only when the registry of that state is full.

That validator takes its VRF root from the signature field, and no signature is checked.

So whether the deposit funds a validator depends on the side of the upgrade it is applied at. -/
theorem pendingDeposit_requestPubkey_diverges {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok after)
    {index : Nat} (queued : index < (pre.pendingDeposits (by decide)).data.size)
    {key : XMSSPubkey}
    (named : ((pre.pendingDeposits (by decide)).data[index]).pubkey = requestPubkey key)
    (new : ∀ validator ∈ pre.validators.data,
      validator.pubkey ≠ ((pre.pendingDeposits (by decide)).data[index]).pubkey) :
    applyPendingDeposit config .bls pre (pre.pendingDeposits (by decide)).data[index] =
        .ok pre ∧
      ∃ queued' : index < (after.pendingDeposits (by decide)).data.size,
        (after.pendingDeposits (by decide)).data[index] =
            (pre.pendingDeposits (by decide)).data[index] ∧
          ∀ (checks : SignatureChecks) (state : BeaconState preset .pq),
            (∀ validator ∈ state.validators.data,
              validator.pubkey ≠ ((after.pendingDeposits (by decide)).data[index]).pubkey) →
            ((after.pendingDeposits (by decide)).data[index]).withdrawalCredentials[0] ≠
              BLS_WITHDRAWAL_PREFIX[0] →
            applyPendingDeposit config checks state
                (after.pendingDeposits (by decide)).data[index] =
              addValidatorToRegistry state
                ((after.pendingDeposits (by decide)).data[index]).pubkey
                ((after.pendingDeposits (by decide)).data[index]).withdrawalCredentials
                ((after.pendingDeposits (by decide)).data[index]).amount
                { DepositExtras.none with vrfRoot := Vector.ofFn fun i =>
                  ((after.pendingDeposits (by decide)).data[index]).signature[i.val] } := by
  obtain ⟨queued', kept⟩ := upgradeToPq_pendingDeposit_of_new upgraded queued new
  refine ⟨applyPendingDeposit_requestPubkey_of_lt_pq (by decide) named new, queued', kept,
    fun checks state fresh notBls => ?_⟩
  exact applyPendingDeposit_pq_requestPubkey (by decide) (kept ▸ named) fresh notBls

/-! ## A legacy deposit and the preregistration of its derived key -/

/-- The first 36 bytes of a signature field that starts with a root are that root. -/
private theorem ofFn_append_prefix (root : Bytes36) (rest : Vector UInt8 60) :
    (Vector.ofFn fun i : Fin 36 => (root ++ rest)[i.val]) = root := by
  ext i inside
  simp only [Vector.getElem_ofFn]
  exact Vector.getElem_append_left inside

/-- From PQ, the validator of a legacy deposit takes the root derived from its key.

The signature field of the deposit plays no part. -/
theorem getValidatorFromDeposit_vrfRoot_legacy (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (deposit : PendingDeposit) (legacy : isLegacyPubkey deposit.pubkey.bytes = true) :
    (getValidatorFromDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
      deposit.amount (depositExtras config state deposit)).vrfRoot =
      computeLegacyVrfRoot deposit.pubkey.bytes := by
  rw [getValidatorFromDeposit_vrfRoot config state pq deposit]
  simp only [computeDepositVrfRoot, legacy, ↓reduceIte]

/-- From PQ, a legacy deposit request can use up the preregistration of its derived key.

Yet its validator does not take the preregistered root, unless that root is the derived one.

The request has the credentials of the record, and its signature field starts with its root.

The request then removes every record of its derived key.

A validator built from its pending deposit, at any later state, holds the derived root instead. -/
theorem legacyDeposit_preregistration_diverges (pq : .pq ≤ fork)
    {state later : BeaconState preset fork} {pubkey : BLSPubkey}
    {record : ValidatorPreregistration} (amount : Gwei) (rest : Vector UInt8 60)
    (index : UInt64) (slot : Slot) (legacy : isLegacyPubkey pubkey.bytes = true)
    (found : (state.validatorPreregistrations pq).data.find?
      (·.pubkey == computeDepositPubkey pubkey.bytes) = some record)
    (other : record.vrfRoot ≠ computeLegacyVrfRoot pubkey.bytes) :
    usePreregistration state
        ⟨pubkey, record.withdrawalCredentials, amount, record.vrfRoot ++ rest, index⟩ =
      some { state with validatorPreregistrations := fun _ =>
        ⟨(state.validatorPreregistrations pq).data.filter
          (·.pubkey != computeDepositPubkey pubkey.bytes)⟩ } ∧
    (getValidatorFromDeposit preset fork pubkey record.withdrawalCredentials amount
      (depositExtras config later
        ⟨pubkey, record.withdrawalCredentials, amount, record.vrfRoot ++ rest, slot⟩)).vrfRoot ≠
      record.vrfRoot := by
  refine ⟨?_, ?_⟩
  · have root := ofFn_append_prefix record.vrfRoot rest
    simp only [usePreregistration, pq, ↓reduceDIte, found]
    simp [root]
  · rw [getValidatorFromDeposit_vrfRoot_legacy (deposit :=
      ⟨pubkey, record.withdrawalCredentials, amount, record.vrfRoot ++ rest, slot⟩) pq later legacy]
    exact fun same => other same.symm

end EthLib.Consensus
