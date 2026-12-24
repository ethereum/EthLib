module

public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
import EthLib.Consensus.Proofs.OnChainAggregate

/-!
# Votes that a proposer's join of aggregates keeps

[Gasper, Definition 4.2][gasper] idealizes a proposer that includes all new attestations.

Here the proposer's groups of aggregates, and their place in the body, are assumptions.

[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}

open scoped Classical in
/-- The candidates whose messages reached a validator before it chose the inputs. -/
noncomputable def receivedAttestations (view : Set (Message preset fork))
    (candidates : List (Attestation preset fork)) : List (Attestation preset fork) :=
  candidates.filter fun a => decide (.attestation a ∈ view)

/-- A candidate is received exactly when its message is in the view. -/
theorem mem_receivedAttestations {view : Set (Message preset fork)}
    {xs : List (Attestation preset fork)} {a : Attestation preset fork} :
    a ∈ receivedAttestations view xs ↔ a ∈ xs ∧ .attestation a ∈ view := by
  simp [receivedAttestations]

/-- Before Electra take the first received aggregate, and from Electra try to join the group. -/
noncomputable def proposalAttestation (view : Set (Message preset fork))
    (group : List (Attestation preset fork)) : Option (Attestation preset fork) :=
  let received := receivedAttestations view group
  if electra : .pectra ≤ fork then
    -- An unsuccessful join supplies no candidate for the body.
    match computeOnChainAggregate electra received with
    | .ok result => result
    | .error _ => none
  else received.head?

/-- Conditions for one received group to preserve its committee votes. -/
def JoinsVotes (config : Config) (state : BeaconState preset fork) (view : Set (Message preset fork))
    (group : List (Attestation preset fork)) (data : AttestationData) : Prop :=
  let received := receivedAttestations view group
  if electra : .pectra ≤ fork then
    -- An equal target alone does not give equal attestation data.
    (∀ a ∈ received, a.data = data) ∧
    -- Each aggregate names one committee and has a bit per seat.
    (∀ a ∈ received, ∃ index committee,
      getCommitteeIndices (a.committeeBits electra) = [index] ∧
      getBeaconCommittee config state data.slot index = .ok committee ∧
      a.aggregationBits.bits.size = committee.size) ∧
    -- The committees differ.
    (received.flatMap fun a => getCommitteeIndices (a.committeeBits electra)).Nodup
  else group.length = 1

/-- The proposer's result for a group holding a delivered aggregate keeps its attesters. -/
theorem JoinsVotes.includes {config : Config} {state : BeaconState preset fork}
    {view : Set (Message preset fork)} {group : List (Attestation preset fork)}
    -- The network aggregate belongs to this group.
    {network : Attestation preset fork} (selected : network ∈ group)
    -- Its message reaches the proposer.
    (received : .attestation network ∈ view)
    -- The group has the right shape.
    (joins : JoinsVotes config state view group network.data)
    -- The proposer's result for the group is `a`.
    {a : Attestation preset fork} (result : proposalAttestation view group = some a)
    {v : ValidatorIndex} {signers : List ValidatorIndex}
    -- The network aggregate has these attesters.
    (computed : getAttestingIndices config state network = .ok signers)
    -- The voter is among them.
    (member : v ∈ signers) :
    -- The result carries the same data.
    a.data = network.data ∧
      -- Its attesters include the voter.
      ∃ indices, getAttestingIndices config state a = .ok indices ∧ v ∈ indices := by
  unfold JoinsVotes at joins
  unfold proposalAttestation at result
  dsimp only at joins result
  split at joins
  · rename_i electra
    obtain ⟨same, single, distinct⟩ := joins
    rw [dite_eq_left electra] at result
    -- The join succeeded, since the proposer has a result.
    have joined : computeOnChainAggregate electra (receivedAttestations view group) =
        .ok (some a) := by
      split at result
      · rename_i _ joined
        rw [joined, result]
      · simp at result
    obtain ⟨indices, read, members⟩ :=
      mem_getAttestingIndices_computeOnChainAggregate same single distinct joined
    exact ⟨computeOnChainAggregate_data same joined, indices, read,
      (members v).mpr ⟨network, mem_receivedAttestations.mpr ⟨selected, received⟩, signers,
        computed, member⟩⟩
  · rename_i early
    obtain ⟨one, rfl⟩ := List.length_eq_one_iff.mp joins
    obtain rfl := List.mem_singleton.mp selected
    rw [dite_eq_right_of_eq_false (eq_false early)] at result
    -- The only candidate of the group is the network aggregate.
    obtain ⟨one, -⟩ := mem_receivedAttestations.mp (List.mem_of_head? result)
    obtain rfl := List.mem_singleton.mp one
    exact ⟨rfl, signers, computed, member⟩

end EthLib.Consensus.Models.Network
