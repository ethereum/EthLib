module

public import EthLib.Consensus.Proofs.BeaconApi.Preparation
public import EthLib.Consensus.Proofs.BeaconApi.Submit
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.Preset
import EthLib.Serialization.Proofs.Ssz.Codec.HexBytes
import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws

/-!
# Proofs: cached attester duties on the voted branch

The [attester duties answer][duties] gives the root that fixes the committees of the epoch.

When the voted branch has that root, the duty gives the committee and subnet that gossip checks.

[duties]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/validator/duties/attester.yaml#L10-L21
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Distinct numbers have distinct decimal JSON strings. -/
theorem uintJson_injective : Function.Injective uintJson := by
  intro a b same
  have read := congrArg readNat same
  rw [uintJson, uintJson, readNat_str, readNat_str] at read
  exact UInt64.toNat_inj.mp (Except.ok.inj read)

/-- A row of the answer determines the duty that the node wrote there. -/
theorem AttesterDuty.toJson_injective : Function.Injective AttesterDuty.toJson := by
  intro a b same
  -- Read the same field of both objects.
  have field (name : String) (value : AttesterDuty → Lean.Json)
      (read : ∀ d : AttesterDuty, d.toJson.getObjVal? name = .ok (value d)) :
      value a = value b := by
    have eq := read a
    rw [same, read] at eq
    exact (Except.ok.inj eq).symm
  have number (name : String) (value : AttesterDuty → UInt64)
      (read : ∀ d : AttesterDuty, d.toJson.getObjVal? name = .ok (uintJson (value d))) :
      value a = value b :=
    uintJson_injective (field name (fun d => uintJson (value d)) read)
  -- The public key is hex and each of the six numbers is decimal.
  have key := field "pubkey" (fun d => pubkeyJson d.pubkey) (by
    intro d
    unfold AttesterDuty.toJson
    exact Base.Json.getObjVal?_mkObj (by simp) (by simp))
  have bytes := congrArg (parseHexBytes 48) (Lean.Json.str.inj key)
  rw [parseHexBytes_toHex, parseHexBytes_toHex] at bytes
  cases a
  cases b
  simp only [AttesterDuty.mk.injEq]
  refine ⟨congrArg Cryptography.Bls.BLSPubkey.mk (Option.some.inj bytes),
    number "validator_index" AttesterDuty.validatorIndex ?_,
    number "committee_index" AttesterDuty.committeeIndex ?_,
    number "committee_length" AttesterDuty.committeeLength ?_,
    number "committees_at_slot" AttesterDuty.committeesAtSlot ?_,
    number "validator_committee_index" AttesterDuty.validatorCommitteeIndex ?_,
    number "slot" AttesterDuty.slot ?_⟩
  all_goals
    intro d
    unfold AttesterDuty.toJson
    exact Base.Json.getObjVal?_mkObj (by simp) (by simp)

/-- The answer gives both the listed duty and the block root, with the seed still available. -/
private theorem attester_answer {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot dependent : Root}
    {envelope : ApiEnvelope} {rows : Array Lean.Json} {duty : AttesterDuty}
    -- The API returns the attester duties for the requested epoch.
    (answer : dutiesResponse config state .attester epoch indices genesisRoot = .ok envelope)
    -- The answer carries the dependent root.
    (root : envelope.dependentRoot = some dependent)
    -- The answer contains an array.
    (data : envelope.data = .arr rows)
    -- That array contains the duty.
    (listed : duty.toJson ∈ rows) :
    -- The state gives the root with a lag of one epoch.
    dependentRoot state 1 epoch genesisRoot = .ok dependent ∧
      -- The requested epoch is at most one ahead.
      epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
      -- The mix for the epoch is still in the state.
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      -- The node computed the duty it returned.
      ∃ duties, attesterDuties state epoch indices = .ok duties ∧ duty ∈ duties := by
  unfold dutiesResponse at answer
  obtain ⟨duties, made, answer⟩ := bind_ok_iff.mp answer
  obtain ⟨found, read, answer⟩ := bind_ok_iff.mp answer
  simp only [pure, Except.pure, Except.ok.injEq] at answer
  subst envelope
  obtain rfl := Option.some.inj root
  obtain rfl := Lean.Json.arr.inj data
  obtain ⟨entry, member, same⟩ := List.mem_map.mp (List.mem_toArray.mp listed)
  cases indices with
  | nil => rw [attesterDuties_nil] at made; cases made
  | cons i rest =>
    refine ⟨read, ?_, ?_, duties, made, AttesterDuty.toJson_injective same ▸ member⟩
    · by_contra! far
      rw [attesterDuties_epoch_bound far] at made
      cases made
    · by_contra! gone
      rw [attesterDuties_seed_gone gone] at made
      cases made

/-- The committee length and the position returned as 64-bit integers keep their exact values. -/
private theorem duty_position {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty} {duty : AttesterDuty}
    -- The node computed the duties.
    (made : attesterDuties state epoch indices = .ok duties)
    -- The duty is among them.
    (listed : duty ∈ duties) :
    -- The assigned committee has the reported length.
    ∃ committee, getBeaconCommittee state duty.slot duty.committeeIndex = .ok committee ∧
      duty.committeeLength.toNat = committee.size ∧
      -- The validator occupies the reported position.
      committee[duty.validatorCommitteeIndex.toNat]? = some duty.validatorIndex := by
  obtain ⟨committee, pos, read, size, position, seat⟩ := attesterDuties_committee made listed
  -- A committee has at most as many members as there are active validators.
  have small := length_getActiveValidatorIndices_lt_of_getBeaconCommittee read
  have fits : committee.size < 2 ^ 64 := by
    refine lt_of_le_of_lt (size_le_of_getBeaconCommittee read ?_) small
    have count := UInt64.le_iff_toNat_le.mp
      (one_le_getCommitteeCountPerSlot state (computeEpochAtSlot preset duty.slot))
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos count preset.slotsPerEpoch_toNat_pos)
  have inside := (Array.getElem?_eq_some_iff.mp seat).1
  refine ⟨committee, read, ?_⟩
  rw [size, position, Uint64.toNat_toUInt64 fits, Uint64.toNat_toUInt64 (lt_trans inside fits)]
  exact ⟨rfl, seat⟩

/-- A matching dependent root preserves the cached attester's position and subscription subnet. -/
theorem AttesterDuty.committee_and_voteSubnet_of_dependentRoot
    {context : SubmitContext preset fork}
    {anchorState dutyHeld dutyState voted : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {genesisRoot dutyRoot dependent : Root} {dutySlot : Slot} {envelope : ApiEnvelope}
    {rows : Array Lean.Json} {duty : AttesterDuty} {data : AttestationData}
    -- The handlers built one store with a forward clock and one setting of the checks.
    (reached : Store.ForwardReachableWith context.config context.checks anchorState anchorBlock
      context.store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state precedes the lookahead, so the API uses no genesis fallback.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- Assumed: every held block has a nonzero state root, so no held state hashes to zero.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      context.store.blocks[root]? = some block →
        block.stateRoot ≠ Vector.replicate 32 0)
    -- The seed lookahead matches the one-epoch lag of the API.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- Activity is fixed at least one epoch ahead.
    (fixed : 1 ≤ preset.MAX_SEED_LOOKAHEAD)
    -- The store still holds the state of the block used to answer the request.
    (held : context.store.blockStates[dutyRoot]? = some dutyHeld)
    -- The node may advance that state through empty slots before answering.
    (advanced : lookaheadState context.config context.checks dutyHeld dutySlot = .ok dutyState)
    -- The node returned an attester duties answer from that state.
    (answer : dutiesResponse context.config dutyState .attester epoch indices genesisRoot =
      .ok envelope)
    -- The answer carries an array of duties.
    (items : envelope.data = .arr rows)
    -- The cached duty appears in that array.
    (listed : duty.toJson ∈ rows)
    -- The answer carries a dependent root.
    (answerRoot : envelope.dependentRoot = some dependent)
    -- The voted branch has the same dependent root for the requested epoch.
    (branch : context.store.getShufflingDependentRoot data.beaconBlockRoot epoch = .ok dependent)
    -- The voted state is available, advanced to the target epoch if needed.
    (votedRead : context.store.blockStateAtEpoch context.config context.checks
      data.beaconBlockRoot epoch = .ok voted)
    -- The voted state still holds the mix for the attester seed.
    (mix : (getCurrentEpoch voted).toNat + 2 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The vote is for the duty slot.
    (voteSlot : data.slot = duty.slot)
    -- The vote targets the requested epoch.
    (voteTarget : data.target.epoch = epoch)
    -- The clock permits the vote.
    (clock : voteTimeOutcome context.config context.store data.slot context.currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok .accept)
    -- The network has at least one attestation subnet.
    (subnets : context.config.ATTESTATION_SUBNET_COUNT ≠ 0)
    -- A subscriber may also aggregate.
    (isAggregator : Bool) :
    -- The store finds the returned root on the duty branch too.
    context.store.getShufflingDependentRoot dutyRoot epoch = .ok dependent ∧
      -- The duty gives the count on the voted branch.
      duty.committeesAtSlot = getCommitteeCountPerSlot voted data.target.epoch ∧
      -- The index passes the committee count check.
      duty.committeeIndex < getCommitteeCountPerSlot voted data.target.epoch ∧
      -- The committee at that index has the reported length.
      (∃ committee, getBeaconCommittee voted data.slot duty.committeeIndex = .ok committee ∧
        duty.committeeLength.toNat = committee.size ∧
        -- The returned position indexes the validator.
        committee[duty.validatorCommitteeIndex.toNat]? = some duty.validatorIndex) ∧
      -- The subscription succeeds on the subnet that the node picks for the vote.
      ({ validatorIndex := duty.validatorIndex
         committeeIndex := duty.committeeIndex
         committeesAtSlot := duty.committeesAtSlot
         slot := duty.slot
         isAggregator } : BeaconCommitteeSubscription).subnet preset context.config =
        .ok (voteSubnet context data duty.committeeIndex) := by
  obtain ⟨read, near, retained, duties, made, member⟩ :=
    attester_answer answer answerRoot items listed
  -- The walk on the voted branch ends at a known block with the dependent root.
  obtain ⟨_, -, branchWalk⟩ := bind_ok_iff.mp branch
  obtain ⟨node, walk, rooted⟩ := map_ok_iff.mp branchWalk
  obtain ⟨_, known, -⟩ := Store.getAncestor_le walk
  -- Turn the API history read into an ancestor walk from the duty block.
  obtain ⟨query, computed, later, cached⟩ := dependentRoot_atDependentSlot lag history read
  have walked := reached.reachable.lookahead_history_ancestor anchorSlot nonzero held
    (rooted ▸ known) advanced cached later .pending
  have dutyBranch : context.store.getShufflingDependentRoot dutyRoot epoch = .ok dependent :=
    bind_ok_iff.mpr ⟨query, mapError_ok_iff.mpr computed, walked⟩
  -- The voted state has reached the target epoch even if its first slot was skipped.
  obtain ⟨base, start, found, started, votedRun⟩ :=
    Store.blockStateAtEpoch_eq_ok_iff.mp votedRead
  have late := blockStateAtEpoch_start_le_slot started votedRead
  have covers := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp late)
  rw [computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) started] at covers
  obtain ⟨kept, counts⟩ := reached.committees_of_dependentRoot anchorSlot (by rwa [lag])
    dutyBranch branch held found advanced votedRun (by simpa [lag] using near)
    (Nat.le_trans covers (Nat.le_add_right _ _)) retained (by simpa [lag, Nat.add_assoc] using mix)
  obtain ⟨inside, count, below⟩ := attesterDuties_epoch made member
  obtain ⟨committee, assigned, length, seat⟩ := duty_position made member
  have same : duty.committeesAtSlot = getCommitteeCountPerSlot voted data.target.epoch := by
    rw [voteTarget, counts, count]
  have bound : duty.committeeIndex < getCommitteeCountPerSlot voted data.target.epoch :=
    same ▸ below
  refine ⟨dutyBranch, same, bound, ⟨committee, ?_, length, seat⟩, ?_⟩
  · rw [voteSlot, kept _ _ inside, assigned]
  -- A successful voted-state read in a reachable store gives both block checks.
  obtain ⟨block, votedKnown⟩ := reached.reachable.known_of_blockState found
  have valid : votedBlockOutcome context.store data.beaconBlockRoot = .accept :=
    votedBlockOutcome_eq_accept.mpr
      ⟨Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [votedKnown]; rfl),
       Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)⟩
  -- The committee bound keeps the subnet arithmetic from failing.
  have subnet := computeSubnetForAttestation_of_lt_committeeCountOf (slot := data.slot)
    subnets bound
  have picked := voteSubnet_eq (context := context) (state := voted) valid clock
    (by rw [voteSlot, voteTarget, inside]) (by rwa [voteTarget]) subnet
  rw [picked, BeaconCommitteeSubscription.subnet]
  simp only [same, ← voteSlot]
  exact subnet

end EthLib.Consensus.BeaconApi
