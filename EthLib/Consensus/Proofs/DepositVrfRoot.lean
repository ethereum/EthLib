module

public import EthLib.Consensus.Proofs.DepositPubkey
public import EthLib.Consensus.Proofs.HonestVrf
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.Operations
public import EthLib.Cryptography.Bls.Compress

/-!
# Proofs: the VRF root of the validator that a deposit creates

- A compressed BLS key is always legacy, so its root is derived from the key.
- A leanXMSS key in request form takes the first 40 bytes of the signature field as its root.

So the validator built from an honest leanXMSS deposit can reveal every slot of its tree.

[Draft EIP-8530, Execution Requests][eip] distinguishes legacy and XMSS keys.

The draft uses a 16-byte prefix and 32-byte values.

This PQ profile uses an 8-byte prefix and 40-byte values.

[eip]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Vrf Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- A key field whose first byte has its top bit set is legacy. -/
theorem isLegacyPubkey_of_le (key : Vector UInt8 48) (flag : 128 ≤ key[0].toNat) :
    isLegacyPubkey key = true := by
  simp only [isLegacyPubkey, bne_iff_ne, ne_eq]
  intro same
  -- Byte 0 of the zero prefix is zero, so byte 0 of the key would be zero too.
  have first := congrArg (fun v : Vector UInt8 8 => v[0]) same
  rw [Vector.getElem_extract] at first
  simp only [XMSS_DEPOSIT_PREFIX, Vector.getElem_replicate] at first
  rw [first] at flag
  exact absurd flag (by decide)

/-- Every compressed point of `G1` sets its compression bit, so it reads as a legacy key. -/
theorem isLegacyPubkey_compress (p : G1) : isLegacyPubkey (G1.compress p) = true := by
  apply isLegacyPubkey_of_le
  unfold G1.compress
  split
  · simp [G1.infinityBytes]
  · split
    simp only
    split
    all_goals simp
    -- The sign bit, if set, is ored in after the compression bit.
    · exact Nat.le_trans Nat.right_le_or (Nat.left_le_or (m := 32))
    · exact Nat.right_le_or

/-- From a BLS key, the VRF root is derived from the key, whatever the signature.

The upgrade to PQ derives the same root for a validator that did not register. -/
theorem computeDepositVrfRoot_compress (p : G1) (signature : Vector UInt8 96) :
    computeDepositVrfRoot (G1.compress p) signature = computeLegacyVrfRoot (G1.compress p) := by
  simp [computeDepositVrfRoot, isLegacyPubkey_compress]

/-- The VRF root of a deposit, by the 8-byte prefix of its key field.

Every key field and signature field splits this way, so this covers every input.

With the zero prefix it is the first 40 bytes of the signature field.

With any other prefix it is derived from the whole key field. -/
theorem computeDepositVrfRoot_append (tag : Vector UInt8 8) (payload root : Bytes40)
    (rest : Vector UInt8 56) :
    computeDepositVrfRoot (tag ++ payload) (root ++ rest) =
      if tag = XMSS_DEPOSIT_PREFIX then root else computeLegacyVrfRoot (tag ++ payload) := by
  by_cases zero : tag = XMSS_DEPOSIT_PREFIX
  · subst zero
    have notLegacy : isLegacyPubkey (XMSS_DEPOSIT_PREFIX ++ payload) = false := by
      simpa using isLegacyPubkey_append_iff XMSS_DEPOSIT_PREFIX payload
    simp only [computeDepositVrfRoot, notLegacy, ↓reduceIte, Bool.false_eq_true]
    ext i hi
    simpa using Vector.getElem_append_left (xs := root) (ys := rest) hi
  · simp [computeDepositVrfRoot, (isLegacyPubkey_append_iff tag payload).2 zero, zero]

/-- From a leanXMSS key in request form, the VRF root is the first 40 bytes of the signature.

The last 56 bytes of the signature field do not count. -/
theorem computeDepositVrfRoot_requestPubkey (key : XMSSPubkey) (root : Bytes40)
    (rest : Vector UInt8 56) :
    computeDepositVrfRoot (requestPubkey key).bytes (root ++ rest) = root := by
  exact (computeDepositVrfRoot_append XMSS_DEPOSIT_PREFIX key.bytes root rest).trans
    (ite_eq_left rfl)

/-- From PQ, the validator built from a deposit holds the VRF root of the deposit. -/
theorem validatorOfDeposit_vrfRoot (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (deposit : PendingDeposit) :
    (validatorOfDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
      deposit.amount (depositExtras config state deposit)).vrfRoot =
      computeDepositVrfRoot deposit.pubkey.bytes deposit.signature := by
  unfold validatorOfDeposit validatorOfRounded depositExtras
  simp only [pq, ↓reduceIte]
  split <;> rfl

/-- From PQ, a deposit that puts the VRF root of a seed first admits each honest reveal.

The key is in request form, and the slot is in the tree. -/
theorem isValidVrfProof_validatorOfDeposit (config : Config)
    -- A state from PQ, a leanXMSS key and the seed of a VRF tree.
    (state : BeaconState preset fork) (pq : .pq ≤ fork) (key : XMSSPubkey) (vrfSeed : Bytes32)
    -- The 56 bytes after the root in the signature field, then the other deposit fields.
    (rest : Vector UInt8 56) (withdrawalCredentials : Bytes32) (amount : Gwei) (queued : Slot)
    -- The index of the slot fits the VRF tree.
    {slot : Slot} (inTree : slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    -- The validator of the deposit accepts the reveal of the seed at that slot.
    isValidVrfProof
      (validatorOfDeposit preset fork (requestPubkey key) withdrawalCredentials amount
        (depositExtras config state
          ⟨requestPubkey key, withdrawalCredentials, amount, computeVrfRoot vrfSeed ++ rest,
            queued⟩)).vrfRoot
      slot (computeVrfProof vrfSeed slot) = true := by
  -- The validator holds the root of the deposit, which is the root of the seed.
  have held := validatorOfDeposit_vrfRoot config state pq
    ⟨requestPubkey key, withdrawalCredentials, amount, computeVrfRoot vrfSeed ++ rest, queued⟩
  dsimp only at held
  rw [held, computeDepositVrfRoot_requestPubkey]
  exact isValidVrfProof_computeVrfProof vrfSeed inTree

end EthLib.Consensus
