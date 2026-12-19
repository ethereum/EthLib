module

public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Signing
public import EthLib.Consensus.Proofs.SlashingProtection

/-!
# Proofs: a signer that follows EIP-3076 signs no slashable pair unless SHA-256 collides

Two messages that the signer signs and that its record forbids together share a signing root.

A slashable pair is two different messages with one signing root.

So two SHA-256 inputs of their trees collide.

The search over the messages of the two signing roots returns that collision.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Bls

/-- A vote that a run of the signer accounts for.

The run signed it, or its starting file records its epochs, under its signing root or no root.

Otherwise the starting file holds votes of the key, and the vote is older than each of them.

Its source is at most, and its target before, those of each such vote.
-/
def AttestationSignerCovers (signingRootOf : AttestationData → Root) (pubkey : BLSPubkey)
    (start : Interchange) (steps : List AttestationSignerStep) (old : AttestationData) : Prop :=
  .signAttestation old ∈ steps ∨
    ({ sourceEpoch := old.source.epoch
       targetEpoch := old.target.epoch
       signingRoot := some (signingRootOf old) } : SignedAttestationRecord) ∈
      start.attestationsOf pubkey ∨
    ({ sourceEpoch := old.source.epoch
       targetEpoch := old.target.epoch
       signingRoot := none } : SignedAttestationRecord) ∈
      start.attestationsOf pubkey ∨
    (start.attestationsOf pubkey ≠ [] ∧ ∀ attestation ∈ start.attestationsOf pubkey,
      old.source.epoch ≤ attestation.sourceEpoch ∧ old.target.epoch < attestation.targetEpoch)

/-- A covered vote and a signed vote are not slashable in either order, unless SHA-256 collides. -/
theorem notSlashable_or_collision_of_attestationSignerCovers
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey} {start finish : Interchange}
    {steps : List AttestationSignerStep}
    -- The signer runs the steps from the file `start`, passes every check and ends at `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {old data : AttestationData}
    -- The run accounts for the vote `old`.
    (covered : AttestationSignerCovers signingRootOf pubkey start steps old)
    -- The run has a step that signs the vote `data`.
    (member : .signAttestation data ∈ steps) {oldDomain domain : Domain}
    -- The root that the signer takes for the vote `old` is its signing root in a domain.
    (oldRooted : computeSigningRoot old oldDomain = .ok (signingRootOf old))
    -- The root that the signer takes for the vote `data` is its signing root in a domain.
    (rooted : computeSigningRoot data domain = .ok (signingRootOf data)) :
    -- Either the two votes are not slashable, in either order.
    (isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false) ∨
      -- Or the search over the messages of the two signing roots returns a pair `x` and `y`.
      ∃ x y, findMessageCollision (signingMessages old oldDomain) (signingMessages data domain) =
        some (x, y) ∧
        -- The pair is two different 64-byte messages with one SHA-256 digest.
        MessageCollision x y := by
  by_cases quiet :
      isSlashableAttestationData old data = false ∧ isSlashableAttestationData data old = false
  · exact .inl quiet
  have slashable :
      isSlashableAttestationData old data = true ∨ isSlashableAttestationData data old = true := by
    cases h1 : isSlashableAttestationData old data <;>
      cases h2 : isSlashableAttestationData data old <;> simp_all
  -- The record of the old vote gives the two votes one signing root.
  have same : signingRootOf old = signingRootOf data := by
    rcases covered with signedOld | recorded | unrooted | ⟨nonempty, older⟩
    · rcases slashable with forward | backward
      · exact signingRoot_eq_of_importAndSignAttestations signed signedOld member forward
      · exact (signingRoot_eq_of_importAndSignAttestations signed member signedOld backward).symm
    · exact signingRoot_eq_of_isSlashableWith_eq_false
        (isSlashableWith_eq_false_of_importAndSignAttestations signed recorded member) slashable
    -- A record without a root and a vote older than the file need no shared root.
    · exact absurd (isSlashableAttestationData_eq_false_of_isSlashableWith_none
        (isSlashableWith_eq_false_of_importAndSignAttestations signed unrooted member)) quiet
    · exact absurd (isSlashableAttestationData_eq_false_of_importAndSignAttestations signed
        nonempty older member) quiet
  -- A vote is never slashable with itself, so the two votes differ.
  have differ : old ≠ data := by
    rintro rfl
    rcases slashable with s | s <;> simp [isSlashableAttestationData_self] at s
  rcases computeSigningRoot_ne_or_findMessageCollision (AttestationData.commitmentSized old)
      (AttestationData.commitmentSized data) differ oldRooted rooted with distinct | found
  · exact absurd same distinct
  · exact .inr found

/-- A signer of votes signs no slashable pair, unless SHA-256 collides on their signing data. -/
theorem notSlashable_or_collision_of_importAndSignAttestations
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey} {start finish : Interchange}
    {steps : List AttestationSignerStep}
    -- The signer may import files between its votes.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    -- The two votes each have a domain, and the two domains may differ.
    {data1 data2 : AttestationData} {domain1 domain2 : Domain}
    -- The run has a step that signs the vote `data1`.
    (member1 : .signAttestation data1 ∈ steps)
    -- The run has a step that signs the vote `data2`.
    (member2 : .signAttestation data2 ∈ steps)
    -- The root that the signer takes for the vote `data1` is its signing root in its domain.
    (rooted1 : computeSigningRoot data1 domain1 = .ok (signingRootOf data1))
    -- The root that the signer takes for the vote `data2` is its signing root in its domain.
    (rooted2 : computeSigningRoot data2 domain2 = .ok (signingRootOf data2)) :
    -- Either the vote `data1` is not slashable with the vote `data2`.
    isSlashableAttestationData data1 data2 = false ∨
      -- Or the search over the messages of the two signing roots returns a pair `x` and `y`.
      ∃ x y,
      findMessageCollision (signingMessages data1 domain1) (signingMessages data2 domain2) =
        some (x, y) ∧
        -- The pair is two different 64-byte messages with one SHA-256 digest.
        MessageCollision x y :=
  (notSlashable_or_collision_of_attestationSignerCovers signed (.inl member1) member2 rooted1
    rooted2).imp And.left id

/-- A signer of blocks signs no two different headers of one slot, unless SHA-256 collides. -/
theorem eq_or_collision_of_importAndSignBlocks {signingRootOf : BeaconBlockHeader → Root}
    {pubkey : BLSPubkey} {start finish : Interchange} {steps : List BlockSignerStep}
    -- The signer may import files between its headers.
    (signed : importAndSignBlocks signingRootOf pubkey start steps = .ok finish)
    -- The two headers each have a domain, and the two domains may differ.
    {header1 header2 : BeaconBlockHeader} {domain1 domain2 : Domain}
    -- The run has a step that signs the header `header1`.
    (member1 : .signBlock header1 ∈ steps)
    -- The run has a step that signs the header `header2`.
    (member2 : .signBlock header2 ∈ steps)
    -- The two headers have one slot.
    (sameSlot : header1.slot = header2.slot)
    -- The root that the signer takes for the header `header1` is its signing root in its domain.
    (rooted1 : computeSigningRoot header1 domain1 = .ok (signingRootOf header1))
    -- The root that the signer takes for the header `header2` is its signing root in its domain.
    (rooted2 : computeSigningRoot header2 domain2 = .ok (signingRootOf header2)) :
    -- Either the two headers are equal.
    header1 = header2 ∨
      -- Or the search over the messages of the two signing roots returns a pair `x` and `y`.
      ∃ x y,
      findMessageCollision (signingMessages header1 domain1) (signingMessages header2 domain2) =
        some (x, y) ∧
        -- The pair is two different 64-byte messages with one SHA-256 digest.
        MessageCollision x y := by
  by_cases equal : header1 = header2
  · exact .inl equal
  -- The record gives the two headers of one slot one signing root.
  have same := signingRoot_eq_of_importAndSignBlocks signed member1 member2 sameSlot
  rcases computeSigningRoot_ne_or_findMessageCollision (BeaconBlockHeader.commitmentSized header1)
      (BeaconBlockHeader.commitmentSized header2) equal rooted1 rooted2 with differ | found
  · exact absurd same differ
  · exact .inr found

end EthLib.Consensus
