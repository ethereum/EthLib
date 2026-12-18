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

/-- A vote that a run of the signer signs meets the slashable clause, unless SHA-256 collides. -/
theorem maySign_notSlashable_or_collision_of_importAndSignAttestations
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {validator : ValidatorIndex}
    {view : Set (Message preset fork)}
    {signingRootOf : AttestationData → Root} {pubkey : BLSPubkey} {start finish : Interchange}
    {steps : List AttestationSignerStep}
    -- The signer runs the steps from the file `start` without error and ends with `finish`.
    (signed : importAndSignAttestations signingRootOf pubkey start steps = .ok finish)
    -- One of the steps signs the new vote `data`.
    {data : AttestationData} (member : .signAttestation data ∈ steps)
    -- The signer accounts for each vote of the validator in its view.
    (covered : ∀ m ∈ view, ∀ y ∈ statements config checks anchorState anchorBlock m,
      y.1 = validator → AttestationSignerCovers signingRootOf pubkey start steps y.2)
    -- A domain is chosen per vote.
    (domainOf : AttestationData → Domain)
    -- The root that the signer takes for each vote is its signing root in that domain.
    (rooted : ∀ vote, computeSigningRoot vote (domainOf vote) = .ok (signingRootOf vote)) :
    -- Each vote of the validator in its view is not slashable with the new vote, in either order.
    (∀ m ∈ view, ∀ y ∈ statements config checks anchorState anchorBlock m, y.1 = validator →
      isSlashableAttestationData y.2 data = false ∧ isSlashableAttestationData data y.2 = false) ∨
    -- Or some vote `y` of the validator is in a message `m` of its view.
    ∃ m ∈ view, ∃ y ∈ statements config checks anchorState anchorBlock m, y.1 = validator ∧
      -- SHA-256 collides on a message of the signing data of `y` and one of the new vote.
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
