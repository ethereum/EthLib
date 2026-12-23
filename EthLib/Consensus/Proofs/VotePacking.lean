module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.OnChainAggregate
public import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Votes retained by a proposer's selection of aggregates

[Gasper, Definition 4.2][gasper] idealizes a proposer that includes all new attestations.

Here the choice of candidates and the priority order of their groups are proposer assumptions.

[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}

/-- The candidates whose messages reached a validator before it chose the inputs. -/
noncomputable def receivedAttestations (view : Set (Message preset fork))
    (candidates : List (Attestation preset fork)) : List (Attestation preset fork) := by
  classical
  exact candidates.filter fun a => decide (.attestation a ∈ view)

theorem mem_receivedAttestations {view : Set (Message preset fork)}
    {xs : List (Attestation preset fork)} {a : Attestation preset fork}
    (selected : a ∈ xs) (received : .attestation a ∈ view) :
    a ∈ receivedAttestations view xs := by
  classical
  exact List.mem_filter.mpr ⟨selected, decide_eq_true received⟩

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

/-- The proposer puts successful results in order up to the fork's limit.

From Electra the limit counts joined aggregates, as in [EIP-7549][limit].

[limit]: https://eips.ethereum.org/EIPS/eip-7549#max_attestations-value
-/
def PacksAttestations (view : Set (Message preset fork))
    (groups : List (List (Attestation preset fork))) (block : BeaconBlock preset fork) : Prop :=
  block.body.attestations.data.toList =
    (groups.filterMap (proposalAttestation view)).take
      (parameters preset fork).MAX_ATTESTATIONS.toNat

/-- The number of earlier successes gives the position of a successful group. -/
theorem PacksAttestations.getElem?_eq {view : Set (Message preset fork)}
    {groups : List (List (Attestation preset fork))} {block : BeaconBlock preset fork}
    -- The block follows this order.
    (packed : PacksAttestations view groups block)
    {i : ℕ} {group : List (Attestation preset fork)} {a : Attestation preset fork}
    -- The proposer selects the group at position `i`.
    (atIndex : groups[i]? = some group)
    -- The group succeeds.
    (success : proposalAttestation view group = some a) :
    -- The result occupies this position exactly when the position is below the limit.
    let rank := ((groups.take i).filterMap (proposalAttestation view)).length
    block.body.attestations.data.toList[rank]? = some a ↔
      rank < (parameters preset fork).MAX_ATTESTATIONS.toNat := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have split := List.take_append_drop i groups
  rw [List.drop_eq_getElem_cons inside] at split
  have results := congrArg (List.filterMap (proposalAttestation view)) split
  rw [List.filterMap_append, List.filterMap_cons_some success] at results
  dsimp only
  rw [packed, List.getElem?_take, ← results, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]
  split <;> simp_all only [iff_self, reduceCtorEq]

/-- Conditions for one received group to preserve its committee votes. -/
def JoinsVotes (state : BeaconState preset fork) (view : Set (Message preset fork))
    (group : List (Attestation preset fork)) (data : AttestationData) : Prop :=
  let received := receivedAttestations view group
  if electra : .pectra ≤ fork then
    -- An equal target alone does not give equal attestation data.
    (∀ a ∈ received, a.data = data) ∧
    -- Each aggregate names one committee and has a bit per seat.
    (∀ a ∈ received, ∃ index committee,
      getCommitteeIndices (a.committeeBits electra) = [index] ∧
      getBeaconCommittee state data.slot index = .ok committee ∧
      a.aggregationBits.bits.size = committee.size) ∧
    -- The committees differ and the join returns an attestation.
    (received.flatMap fun a => getCommitteeIndices (a.committeeBits electra)).Nodup ∧
    ∃ a, computeOnChainAggregate electra received = .ok (some a)
  else group.length = 1

/-- A chosen and delivered committee aggregate contributes its attesters to the packed block. -/
theorem PacksAttestations.includes {state : BeaconState preset fork}
    {view : Set (Message preset fork)} {groups : List (List (Attestation preset fork))}
    {block : BeaconBlock preset fork}
    -- The block packs groups in order.
    (packed : PacksAttestations view groups block)
    -- The proposer selects this group.
    {i : ℕ} {group : List (Attestation preset fork)} (atIndex : groups[i]? = some group)
    -- Earlier successful groups leave room.
    (room : ((groups.take i).filterMap (proposalAttestation view)).length <
      (parameters preset fork).MAX_ATTESTATIONS.toNat)
    -- The network aggregate belongs to this group.
    {network : Attestation preset fork} (selected : network ∈ group)
    -- Its message reaches the proposer.
    (received : .attestation network ∈ view)
    -- The group has the right shape and joins successfully from Electra.
    (joins : JoinsVotes state view group network.data)
    {v : ValidatorIndex} {signers : List ValidatorIndex}
    -- The network aggregate has these attesters.
    (computed : getAttestingIndices state network = .ok signers)
    -- The voter is among them.
    (member : v ∈ signers) :
    -- The body carries the same data.
    ∃ a ∈ block.body.attestations.data, a.data = network.data ∧
      -- Its attesters include the voter.
      ∃ indices, getAttestingIndices state a = .ok indices ∧ v ∈ indices := by
  have listed : ∀ a, proposalAttestation view group = some a →
      a ∈ block.body.attestations.data := fun a success =>
    Array.mem_toList_iff.mp (List.mem_of_getElem?
      ((packed.getElem?_eq atIndex success).mpr room))
  unfold JoinsVotes at joins
  dsimp only at joins
  split at joins
  · rename_i electra
    obtain ⟨same, single, distinct, a, joined⟩ := joins
    obtain ⟨indices, read, members⟩ :=
      mem_getAttestingIndices_computeOnChainAggregate same single distinct joined
    refine ⟨a, listed a ?_, computeOnChainAggregate_data same joined, indices, read,
      (members v).mpr ⟨network, mem_receivedAttestations selected received, signers,
        computed, member⟩⟩
    simp only [proposalAttestation, dite_eq_left electra, joined]
  · rename_i early
    obtain ⟨one, rfl⟩ := List.length_eq_one_iff.mp joins
    obtain rfl := List.mem_singleton.mp selected
    refine ⟨network, listed network ?_, rfl, signers, computed, member⟩
    classical
    simp [proposalAttestation, early, receivedAttestations, received]

end EthLib.Consensus.Models.Network
