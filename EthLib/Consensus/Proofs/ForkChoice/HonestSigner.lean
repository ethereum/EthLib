module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.SlashingProtectionCollision

/-!
# Proofs: the slashable clause of the honest signing rule, from slashing protection

The rule asks that no vote of the validator in its view is slashable with the new vote.

A signer accounts for a vote when it signed it.

It also does when its starting file records the vote's epochs, under its signing root or no root.

It also does for a vote older than each vote of the key in a starting file that holds one.

Let the signer account for each vote of the validator in its view.

Then the clause holds, or SHA-256 collides on the signing data of the new vote and one of those.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Fork}

/-- A vote that a run of the signer signs meets the slashable clause, unless SHA-256 collides.

The signer must account for each vote of the validator in its view.

The collision is on the signing data of the new vote and of one vote of the view. -/
theorem maySign_notSlashable_or_collision_of_importAndSignAttestations
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {validator : ValidatorIndex}
    {view : Set (Message preset fork)}
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey} {start finish : Interchange}
    {steps : List AttestationSignerStep}
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    {data : AttestationData} (member : .signAttestation data ∈ steps)
    -- The signer accounts for each vote of the validator in its view.
    (covered : ∀ m ∈ view, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = validator → AttestationSignerCovers signingRootOf pubkey start steps y.2)
    -- The root that the signer takes for each vote is its signing root in a domain chosen per vote.
    (domainOf : AttestationData → Domain)
    (rooted : ∀ vote, computeSigningRoot vote (domainOf vote) = .ok (signingRootOf vote)) :
    (∀ m ∈ view, ∀ y ∈ statements config checks anchorState anchorBlock m, y.1 = validator →
      isSlashableAttestationData y.2 data = false ∧ isSlashableAttestationData data y.2 = false) ∨
    ∃ m ∈ view, ∃ y ∈ statements config checks anchorState anchorBlock m, y.1 = validator ∧
      ∃ x z, findMessageCollision (signingMessages y.2 (domainOf y.2))
        (signingMessages data (domainOf data)) = some (x, z) ∧ MessageCollision x z := by
  by_cases collides : ∃ m ∈ view, ∃ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = validator ∧ ∃ x z, findMessageCollision (signingMessages y.2 (domainOf y.2))
        (signingMessages data (domainOf data)) = some (x, z) ∧ MessageCollision x z
  · exact .inr collides
  refine .inl fun m inView y said mine => ?_
  rcases notSlashable_or_collision_of_attestationSignerCovers signed (covered m inView y said mine)
      member (rooted y.2) (rooted data) with quiet | found
  · exact quiet
  · exact absurd ⟨m, inView, y, said, mine, found⟩ collides

end EthLib.Consensus.Models.Network
