module

public import EthLib.Consensus.Proofs.XmssLeaves
public import EthLib.Consensus.Proofs.SlashingProtection

/-!
# Proofs: leanXMSS leaves of votes and blocks under EIP-3076 slashing protection

A validator draws its duty leaves from one signer run and checks votes and blocks with EIP-3076.

Two of its votes at one leaf then sign one root, so they carry one signature.

Two of its blocks at one leaf also sign one root, so they carry one signature.

[EIP-8530][eip-8530] states the risk of a leaf used twice.

[EIP-3076][eip-3076] states the conditions that the record checks.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
[eip-3076]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3076.md#conditions
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- Two duties drawn from one signer run at one leaf are one duty. -/
theorem XmssDuty.eq_of_leaf_eq {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    {duty other : XmssDuty} (listed : duty ∈ duties) (otherListed : other ∈ duties)
    (same : leafOf duty = leafOf other) : duty = other :=
  Classical.byContradiction fun apart => XmssDuty.leaf_ne run drawn listed otherListed apart same

/-- From PQ, two votes at one leaf that an EIP-3076 record checks sign one root.

The two votes have one target epoch and one signature, which signs that root at the leaf.

It signs the root padded to 36 bytes.

Each vote is signed once, on a state of its own.

The record keeps, for each vote, the signing root that its signature signs. -/
theorem XmssDuty.voteSignature_eq_of_signAttestations {signer last : XmssSigner}
    {released : List UInt64} (run : XmssSignerRun signer released last)
    {duties : List XmssDuty} {leafOf : XmssDuty → UInt64}
    (drawn : (duties.map leafOf).Sublist released)
    {pubkey : BLSPubkey} {prover : XMSSProver} {key : Bytes32}
    {rootOf : AttestationData → Root} {start finish : Interchange}
    {votes : List AttestationData}
    (guard : signAttestations rootOf pubkey start votes = .ok finish)
    (duty : ∀ data ∈ votes, XmssDuty.attestation data.target.epoch ∈ duties)
    {stateOf : AttestationData → BeaconState preset fork}
    {signatureOf : AttestationData → XMSSSignature}
    (signed : ∀ data ∈ votes,
      getAttestationXmssSignature config (stateOf data) prover data key
        (leafOf (.attestation data.target.epoch)) = .ok (signatureOf data))
    (recorded : ∀ data ∈ votes, ∀ domain root,
      getDomain config (stateOf data) DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
        .ok domain →
      computeSigningRoot data domain = .ok root → root = rootOf data)
    {data1 data2 : AttestationData} (member1 : data1 ∈ votes) (member2 : data2 ∈ votes)
    (sameLeaf :
      leafOf (.attestation data1.target.epoch) = leafOf (.attestation data2.target.epoch)) :
    data1.target.epoch = data2.target.epoch ∧ rootOf data1 = rootOf data2 ∧
      signatureOf data1 = signatureOf data2 ∧
      signatureOf data1 =
        prover.sign key (leafOf (.attestation data1.target.epoch))
          (padToMessage (rootOf data1)) := by
  -- One leaf for two duties of the run means one duty, so one target epoch.
  have sameTarget : data1.target.epoch = data2.target.epoch :=
    XmssDuty.attestation.inj
      (XmssDuty.eq_of_leaf_eq run drawn (duty data1 member1) (duty data2 member2) sameLeaf)
  -- Two votes of one target are a double vote unless equal, so the record gives one root.
  have sameRoot : rootOf data1 = rootOf data2 := by
    by_cases equal : data1 = data2
    · rw [equal]
    · apply signingRoot_eq_of_signAttestations guard member1 member2
      simp [isSlashableAttestationData, equal, sameTarget]
  -- Each signature signs the recorded root at its leaf, so one root gives one signature.
  obtain ⟨domain1, root1, domained1, rooted1, signs1⟩ :=
    getAttestationXmssSignature_signsAt (signed data1 member1)
  obtain ⟨domain2, root2, domained2, rooted2, signs2⟩ :=
    getAttestationXmssSignature_signsAt (signed data2 member2)
  have held1 := recorded data1 member1 domain1 root1 domained1 rooted1
  have held2 := recorded data2 member2 domain2 root2 domained2 rooted2
  refine ⟨sameTarget, sameRoot, ?_, ?_⟩
  · rw [signs1, signs2, held1, held2, sameRoot, sameLeaf]
  · rw [signs1, held1]

/-- From PQ, two blocks at one leaf that an EIP-3076 record checks sign one root.

The two blocks are of one slot and carry one signature, which signs that root at the leaf.

It signs the root padded to 36 bytes.

Each block is signed once, on a state of its own.

The record holds a header of the slot of each block, with the root that its signature signs. -/
theorem XmssDuty.blockSignature_eq_of_signBlocks {signer last : XmssSigner}
    {released : List UInt64} (run : XmssSignerRun signer released last)
    {duties : List XmssDuty} {leafOf : XmssDuty → UInt64}
    (drawn : (duties.map leafOf).Sublist released)
    {pubkey : BLSPubkey} {prover : XMSSProver} {key : Bytes32}
    {rootOf : BeaconBlockHeader → Root} {start finish : Interchange}
    {headers : List BeaconBlockHeader}
    (guard : signBlocks rootOf pubkey start headers = .ok finish)
    {blocks : List (BeaconBlock preset fork)}
    (duty : ∀ block ∈ blocks, XmssDuty.proposal block.slot ∈ duties)
    {stateOf : BeaconBlock preset fork → BeaconState preset fork}
    {signatureOf : BeaconBlock preset fork → XMSSSignature}
    (signed : ∀ block ∈ blocks,
      getBlockXmssSignature config (stateOf block) prover block key
        (leafOf (.proposal block.slot)) = .ok (signatureOf block))
    (recorded : ∀ block ∈ blocks, ∃ header ∈ headers, header.slot = block.slot ∧
      ∀ domain root,
        getDomain config (stateOf block) DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset block.slot)) = .ok domain →
        computeSigningRoot block domain = .ok root → root = rootOf header)
    {block1 block2 : BeaconBlock preset fork} (member1 : block1 ∈ blocks)
    (member2 : block2 ∈ blocks)
    (sameLeaf : leafOf (.proposal block1.slot) = leafOf (.proposal block2.slot)) :
    block1.slot = block2.slot ∧ signatureOf block1 = signatureOf block2 ∧
      ∃ domain1 domain2 root,
        getDomain config (stateOf block1) DOMAIN_BEACON_PROPOSER
            (some (computeEpochAtSlot preset block1.slot)) = .ok domain1 ∧
          computeSigningRoot block1 domain1 = .ok root ∧
        getDomain config (stateOf block2) DOMAIN_BEACON_PROPOSER
            (some (computeEpochAtSlot preset block2.slot)) = .ok domain2 ∧
          computeSigningRoot block2 domain2 = .ok root ∧
        signatureOf block1 =
          prover.sign key (leafOf (.proposal block1.slot)) (padToMessage root) := by
  -- One leaf for two duties of the run means one duty, so one slot.
  have sameSlot : block1.slot = block2.slot :=
    XmssDuty.proposal.inj
      (XmssDuty.eq_of_leaf_eq run drawn (duty block1 member1) (duty block2 member2) sameLeaf)
  obtain ⟨header1, listed1, slot1, held1⟩ := recorded block1 member1
  obtain ⟨header2, listed2, slot2, held2⟩ := recorded block2 member2
  -- Two recorded headers of one slot have one root.
  have sameRoot : rootOf header1 = rootOf header2 :=
    signingRoot_eq_of_signBlocks guard listed1 listed2 (by rw [slot1, slot2, sameSlot])
  -- Each signature signs the recorded root at its leaf, so one root gives one signature.
  obtain ⟨domain1, root1, domained1, rooted1, signs1⟩ :=
    getBlockXmssSignature_signsAt (signed block1 member1)
  obtain ⟨domain2, root2, domained2, rooted2, signs2⟩ :=
    getBlockXmssSignature_signsAt (signed block2 member2)
  have sameComputed : root1 = root2 := by
    rw [held1 domain1 root1 domained1 rooted1, held2 domain2 root2 domained2 rooted2, sameRoot]
  refine ⟨sameSlot, ?_, domain1, domain2, root1, domained1, rooted1, domained2,
    sameComputed ▸ rooted2, signs1⟩
  rw [signs1, signs2, sameComputed, sameLeaf]

end EthLib.Consensus
