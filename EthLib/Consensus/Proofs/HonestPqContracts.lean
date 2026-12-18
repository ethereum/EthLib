module

public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.HonestAggregation
public import EthLib.Consensus.HonestVrf
import EthLib.Consensus.Proofs.HonestVrf

/-!
# Proofs: the contracts of the PQ honest helpers

The leaves and nodes of the tree of a seed, and when a node has a value.

The reveal of a slot, entry by entry, and the bytes that the secret of a slot hashes.

The keys derived from a BLS key, as the bytes that they hash.

The leanXMSS signatures that an aggregator collects from single attestations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Vrf Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- Leaf `j` of the tree of a seed commits to the secret at `j`, with `j` read as a 64-bit index.

An index from `2^64` wraps. -/
theorem vrfLeaves_eq (vrfSeed : Bytes32) (j : Nat) :
    (vrfLeaves vrfSeed j).run =
      computeVrfLeaf (computeVrfSecret vrfSeed (UInt64.ofNat j)) (UInt64.ofNat j) :=
  rfl

/-- A node of the tree of a seed hashes its two children, the same way at every position. -/
theorem vrfNodeHash_eq (position : Cryptography.Merkle.Position) (left right : Bytes40) :
    (vrfNodeHash position left right).run = hashVrfChildren left right :=
  rfl

/-- A node of the tree of a seed has a value exactly when every leaf below it is under `2^64`.

That value is the node of the tree at that position. -/
theorem computeVrfNode_eq_ok_iff {vrfSeed : Bytes32} {height index : UInt64} {value : Bytes40} :
    computeVrfNode vrfSeed height index = .ok value ↔
      (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64 ∧
        value = (Cryptography.Merkle.node vrfNodeHash (vrfLeaves vrfSeed)
          ⟨height.toNat, index.toNat⟩).run := by
  by_cases fits : (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64
  · rw [computeVrfNode_of_le fits, Except.ok.injEq]
    exact ⟨fun same => ⟨fits, same.symm⟩, fun ⟨_, same⟩ => same.symm⟩
  · simp [computeVrfNode, fits]

/-- A node of the tree of a seed fails exactly when a leaf below it is at `2^64` or more.

The error is then an overflow. -/
theorem computeVrfNode_eq_error_iff {vrfSeed : Bytes32} {height index : UInt64}
    {error : ArithError} :
    computeVrfNode vrfSeed height index = .error error ↔
      2 ^ 64 < (index.toNat + 1) * 2 ^ height.toNat ∧ error = .overflow := by
  by_cases fits : (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64
  · rw [computeVrfNode_of_le fits]
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun over => absurd fits (Nat.not_le_of_lt over)
  · simp [computeVrfNode, fits, Nat.lt_of_not_le fits, eq_comm]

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

/-- The secret at an index is 40 bytes of SHAKE256 of 50 bytes.

The hashed bytes are `VRF_SECRET` in ASCII, the seed, then `LE_8(index / 1024)`.

The secret starts at byte `40 (index mod 1024)` of the output. -/
theorem computeVrfSecret_eq (vrfSeed : Bytes32) (index : UInt64) :
    (computeVrfSecret vrfSeed index).toArray =
      (Cryptography.Hash.Keccak.shake256Vector
        ⟨#[86, 82, 70, 95, 83, 69, 67, 82, 69, 84] ++ vrfSeed.toArray ++
          Array.ofFn fun k : Fin 8 => UInt8.ofNat ((index / 1024).toNat >>> (8 * k.val))⟩
        (40 * (index % 1024).toNat + 40)).toArray.extract
        (40 * (index % 1024).toNat) (40 * (index % 1024).toNat + 40) := by
  -- The hashed bytes, written out.
  have input : (VRF_SECRET_DOMAIN ++ ⟨vrfSeed.toArray⟩ ++
      ⟨(ByteOrder.toLE 8 (index / 1024).toNat).toArray⟩ : ByteArray) =
      ⟨#[86, 82, 70, 95, 83, 69, 67, 82, 69, 84] ++ vrfSeed.toArray ++
        Array.ofFn fun k : Fin 8 => UInt8.ofNat ((index / 1024).toNat >>> (8 * k.val))⟩ := by
    apply ByteArray.ext
    simp only [ByteArray.data_append]
    rfl
  unfold computeVrfSecret
  simp only [show VRF_SECRET_BATCH_SIZE = 1024 from rfl]
  rw [input]
  simp only [Vector.toArray_cast, Vector.toArray_extract]
  rfl

/-- The leanXMSS key derived from a BLS key is the first 40 bytes of SHAKE256.

The hashed bytes are the 48 bytes of the key, then the byte 0. -/
theorem computeLegacyXmssPubkey_eq (key : Vector UInt8 48) :
    computeLegacyXmssPubkey key =
      ⟨Cryptography.Hash.Keccak.shake256Vector ⟨key.toArray.push 0⟩ 40⟩ :=
  rfl

/-- The VRF root derived from a BLS key is the first 40 bytes of SHAKE256.

The hashed bytes are the 48 bytes of the key, then the byte 1. -/
theorem computeLegacyVrfRoot_eq (key : Vector UInt8 48) :
    computeLegacyVrfRoot key =
      Cryptography.Hash.Keccak.shake256Vector ⟨key.toArray.push 1⟩ 40 :=
  rfl

/-- The first single attestation of a committee with some data that a member made, in one search.

It is the first single attestation with that data, that committee and that attester. -/
theorem committeeSingles_find? (data : AttestationData) (committeeIndex : CommitteeIndex)
    (singles : List (SingleAttestation fork)) (member : ValidatorIndex) :
    (committeeSingles data committeeIndex singles).find? (·.attesterIndex = member) =
      singles.find? fun single => single.data = data ∧
        single.committeeIndex = committeeIndex ∧ single.attesterIndex = member := by
  rw [committeeSingles, List.find?_filter]
  congr 1
  funext single
  simp [and_assoc]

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
  have same := committeeSingles_find? data committeeIndex singles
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
