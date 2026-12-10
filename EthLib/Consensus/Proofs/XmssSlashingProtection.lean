module

public import EthLib.Consensus.Proofs.XmssLeaves
public import EthLib.Consensus.Proofs.SlashingProtection

/-!
# Proofs: a leanXMSS leaf under EIP-3076 slashing protection signs only one root

Drawing duty leaves from one signer run and guarding duties with EIP-3076 ensures single-root use.

No vote and block share a leaf under those guards.

Sources: [EIP-8530][eip-8530] and [EIP-3076][eip-3076].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#leaf-reuse
[eip-3076]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3076.md
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Cryptography.Xmss EthLib.Cryptography.Bls

/-- From PQ an honest validator signs at most one root per leanXMSS leaf under EIP-3076.

Two votes at one leaf share target, root, and signature, and two blocks share slot and signature.

No vote and block share a leaf. -/
theorem xmssLeaf_signs_one_root_of_slashingProtection
    {preset : Preset} {fork : Base.Fork} {config : Config}
    {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last)
    {duties : List XmssDuty} {leafOf : XmssDuty → UInt64}
    (drawn : (duties.map leafOf).Sublist released)
    {pubkey : BLSPubkey} {prover : XMSSProver} {key : Bytes32}
    {voteRootOf : AttestationData → Root} {voteStart voteFinish : Interchange}
    {votes : List AttestationData}
    (voteGuard : signAttestations voteRootOf pubkey voteStart votes = .ok voteFinish)
    (voteDuty : ∀ data ∈ votes, XmssDuty.attestation data.target.epoch ∈ duties)
    {voteStateOf : AttestationData → BeaconState preset fork}
    {voteSignatureOf : AttestationData → XMSSSignature}
    (voteSigned : ∀ data ∈ votes,
      getAttestationXmssSignature config (voteStateOf data) prover data key
        (leafOf (.attestation data.target.epoch)) = .ok (voteSignatureOf data))
    (voteRecorded : ∀ data ∈ votes, ∀ domain root,
      getDomain config (voteStateOf data) DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
        .ok domain →
      computeSigningRoot data domain = .ok root → root = voteRootOf data)
    {headerRootOf : BeaconBlockHeader → Root} {blockStart blockFinish : Interchange}
    {headers : List BeaconBlockHeader}
    (blockGuard : signBlocks headerRootOf pubkey blockStart headers = .ok blockFinish)
    {blocks : List (BeaconBlock preset fork)}
    (blockDuty : ∀ block ∈ blocks, XmssDuty.proposal block.slot ∈ duties)
    {blockStateOf : BeaconBlock preset fork → BeaconState preset fork}
    {blockSignatureOf : BeaconBlock preset fork → XMSSSignature}
    (blockSigned : ∀ block ∈ blocks,
      getBlockXmssSignature config (blockStateOf block) prover block key
        (leafOf (.proposal block.slot)) = .ok (blockSignatureOf block))
    (blockRecorded : ∀ block ∈ blocks, ∃ header ∈ headers, header.slot = block.slot ∧
      ∀ domain root,
        getDomain config (blockStateOf block) DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset block.slot)) = .ok domain →
        computeSigningRoot block domain = .ok root → root = headerRootOf header) :
    (∀ data1 ∈ votes, ∀ data2 ∈ votes,
      leafOf (.attestation data1.target.epoch) = leafOf (.attestation data2.target.epoch) →
        data1.target.epoch = data2.target.epoch ∧ voteRootOf data1 = voteRootOf data2 ∧
          voteSignatureOf data1 = voteSignatureOf data2 ∧
          voteSignatureOf data1 =
            prover.sign key (leafOf (.attestation data1.target.epoch)) (voteRootOf data1)) ∧
    (∀ block1 ∈ blocks, ∀ block2 ∈ blocks,
      leafOf (.proposal block1.slot) = leafOf (.proposal block2.slot) →
        block1.slot = block2.slot ∧ blockSignatureOf block1 = blockSignatureOf block2 ∧
          ∃ root,
            blockSignatureOf block1 = prover.sign key (leafOf (.proposal block1.slot)) root) ∧
    (∀ data ∈ votes, ∀ block ∈ blocks,
      leafOf (.attestation data.target.epoch) ≠ leafOf (.proposal block.slot)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro data1 member1 data2 member2 sameLeaf
    -- One leaf for two duties of the run means one duty, so one target epoch.
    have sameTarget : data1.target.epoch = data2.target.epoch := by
      apply Classical.byContradiction
      intro apart
      exact XmssDuty.leaf_ne run drawn (voteDuty data1 member1) (voteDuty data2 member2)
        (fun same => apart (XmssDuty.attestation.inj same)) sameLeaf
    -- Two votes of one target are a double vote unless equal, so the record gives one root.
    have sameRoot : voteRootOf data1 = voteRootOf data2 := by
      by_cases equal : data1 = data2
      · rw [equal]
      · apply signingRoot_eq_of_signAttestations voteGuard member1 member2
        simp [isSlashableAttestationData, equal, sameTarget]
    obtain ⟨domain1, root1, domained1, rooted1, signs1⟩ :=
      getAttestationXmssSignature_signsAt (voteSigned data1 member1)
    obtain ⟨domain2, root2, domained2, rooted2, signs2⟩ :=
      getAttestationXmssSignature_signsAt (voteSigned data2 member2)
    have held1 := voteRecorded data1 member1 domain1 root1 domained1 rooted1
    have held2 := voteRecorded data2 member2 domain2 root2 domained2 rooted2
    refine ⟨sameTarget, sameRoot, ?_, ?_⟩
    · rw [signs1, signs2, held1, held2, sameRoot, sameLeaf]
    · rw [signs1, held1]
  · intro block1 member1 block2 member2 sameLeaf
    -- One leaf for two duties of the run means one duty, so one slot.
    have sameSlot : block1.slot = block2.slot := by
      apply Classical.byContradiction
      intro apart
      exact XmssDuty.leaf_ne run drawn (blockDuty block1 member1) (blockDuty block2 member2)
        (fun same => apart (XmssDuty.proposal.inj same)) sameLeaf
    obtain ⟨header1, listed1, slot1, held1⟩ := blockRecorded block1 member1
    obtain ⟨header2, listed2, slot2, held2⟩ := blockRecorded block2 member2
    -- Two recorded headers of one slot have one root.
    have sameRoot : headerRootOf header1 = headerRootOf header2 :=
      signingRoot_eq_of_signBlocks blockGuard listed1 listed2 (by rw [slot1, slot2, sameSlot])
    obtain ⟨domain1, root1, domained1, rooted1, signs1⟩ :=
      getBlockXmssSignature_signsAt (blockSigned block1 member1)
    obtain ⟨domain2, root2, domained2, rooted2, signs2⟩ :=
      getBlockXmssSignature_signsAt (blockSigned block2 member2)
    refine ⟨sameSlot, ?_, root1, signs1⟩
    rw [signs1, signs2, held1 domain1 root1 domained1 rooted1,
      held2 domain2 root2 domained2 rooted2, sameRoot, sameLeaf]
  · intro data member block listed
    -- A vote and a block are two duties, so the run gives them two leaves.
    exact XmssDuty.leaf_ne run drawn (voteDuty data member) (blockDuty block listed)
      (fun same => XmssDuty.noConfusion same)

end EthLib.Consensus
