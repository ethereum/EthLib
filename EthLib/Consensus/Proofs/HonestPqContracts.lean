module

public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.HonestAggregation
public import EthLib.Consensus.HonestVrf
import EthLib.Consensus.Proofs.HonestVrf

/-!
# Proofs: the contracts of the PQ honest helpers

The reveal of a slot, entry by entry, and the bytes that the secret of a slot hashes.

The keys derived from a BLS key, as the bytes that they hash.

The leanXMSS signatures that an aggregator collects from single attestations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Vrf Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- The reveal of a slot, entry by entry: the secret of the slot, then the branch of its leaf.

Entry `h + 1` is the node at height `h` and index `floor(slot / 2^h) XOR 1`, for every slot. -/
theorem computeVrfProof_eq_iff {vrfSeed : Bytes32} {slot : Slot} {proof : VRFProof} :
    computeVrfProof vrfSeed slot = proof ↔
      proof[0] = computeVrfSecret vrfSeed slot ∧
        ∀ h : Fin VRF_TREE_DEPTH.toNat,
          computeVrfNode vrfSeed (UInt64.ofNat h) (UInt64.ofNat ((slot.toNat / 2 ^ h.val) ^^^ 1)) =
            .ok proof[h.val + 1] := by
  constructor
  · rintro rfl
    exact ⟨computeVrfProof_zero vrfSeed slot, computeVrfNode_branch vrfSeed slot⟩
  · rintro ⟨zero, branch⟩
    apply Vector.ext
    intro i inside
    rcases i with _ | h
    · exact (computeVrfProof_zero vrfSeed slot).trans zero.symm
    · have := (computeVrfNode_branch vrfSeed slot ⟨h, by omega⟩).symm.trans (branch ⟨h, by omega⟩)
      exact Except.ok.inj this

/-- The secret at an index hashes 50 bytes with Keccak-256.

They are `VRF_SECRET` in ASCII, then the seed, then the index in 8 little-endian bytes. -/
theorem computeVrfSecret_eq (vrfSeed : Bytes32) (index : UInt64) :
    computeVrfSecret vrfSeed index = Cryptography.Hash.Keccak.keccak256
      ⟨#[86, 82, 70, 95, 83, 69, 67, 82, 69, 84] ++ vrfSeed.toArray ++
        Array.ofFn fun k : Fin 8 => (index >>> (8 * k.val).toUInt64).toUInt8⟩ := by
  unfold computeVrfSecret
  congr 1
  apply ByteArray.ext
  simp only [ByteArray.data_append]
  congr 1

/-- The leanXMSS key derived from a BLS key hashes its 48 bytes, then the byte 0. -/
theorem computeLegacyXmssPubkey_eq (key : Vector UInt8 48) :
    computeLegacyXmssPubkey key = ⟨Cryptography.Hash.Keccak.keccak256 ⟨key.toArray.push 0⟩⟩ :=
  rfl

/-- The VRF root derived from a BLS key hashes its 48 bytes, then the byte 1. -/
theorem computeLegacyVrfRoot_eq (key : Vector UInt8 48) :
    computeLegacyVrfRoot key = Cryptography.Hash.Keccak.keccak256 ⟨key.toArray.push 1⟩ :=
  rfl

/-- From PQ, the signatures that an aggregator collects, in committee order.

They are those of the members that attest.

Each comes from the member's first single attestation with the data and the committee.

Collecting them succeeds exactly when the committee has a value. -/
theorem getAggregateXmssSignatures_eq_ok_iff {config : Config} {state : BeaconState preset fork}
    {pq : .pq ≤ fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} {signatures : Array XMSSSignature} :
    getAggregateXmssSignatures config state pq data committeeIndex singles = .ok signatures ↔
      ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
        signatures.toList = committee.toList.filterMap fun member =>
          (singles.find? fun single => single.data = data ∧
              single.committeeIndex = committeeIndex ∧ single.attesterIndex = member).map
            (·.xmssSignature pq) := by
  -- The first single attestation of the committee with the data, for a member, in one search.
  have same : ∀ member : ValidatorIndex,
      (committeeSingles data committeeIndex singles).find? (·.attesterIndex = member) =
        singles.find? fun single => single.data = data ∧
          single.committeeIndex = committeeIndex ∧ single.attesterIndex = member :=
    fun member => by
      rw [committeeSingles, List.find?_filter]
      congr 1
      funext single
      simp [and_assoc]
  unfold getAggregateXmssSignatures
  cases committeeOk : getBeaconCommittee config state data.slot committeeIndex with
  | error cause => simp [Except.mapError, bind, Except.bind]
  | ok committee =>
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq, same,
      exists_eq_left']
    constructor
    · rintro rfl
      rfl
    · intro listed
      exact Array.toList_inj.mp listed.symm

/-- From PQ, collecting the signatures fails exactly when the committee fails, with its error. -/
theorem getAggregateXmssSignatures_eq_error_iff {config : Config}
    {state : BeaconState preset fork} {pq : .pq ≤ fork} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {singles : List (SingleAttestation fork)}
    {error : ValidatorDutyError} :
    getAggregateXmssSignatures config state pq data committeeIndex singles = .error error ↔
      ∃ cause, getBeaconCommittee config state data.slot committeeIndex = .error cause ∧
        error = .accessor cause := by
  unfold getAggregateXmssSignatures
  cases committeeOk : getBeaconCommittee config state data.slot committeeIndex with
  | error cause => simp [Except.mapError, bind, Except.bind, eq_comm]
  | ok committee => simp [Except.mapError, bind, Except.bind, pure, Except.pure]

end EthLib.Consensus
