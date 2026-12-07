module

public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.HonestValidator

/-!
# `Consensus.HonestAggregation`

The vote of an honest attester, and the aggregates that an honest aggregator builds from votes.

An attester builds attestation data from the head block and the state of its slot.

The data votes for the head block, and from the justified checkpoint to the start of the epoch.

Its index is the committee before Electra and zero from Electra, as [EIP-7549] specifies.

From Gloas the index of a vote on a block of an earlier slot says whether its payload is present.

That is the rule of [EIP-7732], and a vote on a block of its own slot keeps index zero.

An attester signs attestation data, and sends its vote on the subnet of its committee.

Before Electra the vote is an attestation, with the one bit of the attester's seat in its committee.

From Electra it is a single attestation, which names the committee and the attester.

An aggregator joins the votes of one committee on the same data into one attestation.

Its bits mark the seats of the attesters, and its signature is the aggregate of their signatures.

From Electra it also sets the bit of its one committee, as [EIP-7549] specifies.

From Altair, a sync aggregator joins the messages on one block root into a contribution.

Its bits mark each seat of its subcommittee whose key signed, and a key can hold several seats.

Its signature holds one signature for each seat it marks.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7732]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7732.md#state-transition

The collection of the votes from the network is not specified here.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-! ## Attestation data -/

/-- The root of the block at the first slot of the epoch of a state.

The root of the head block is given, for the case where the state is at that first slot.

It fails when that slot is out of the range of the recorded roots, or a 64-bit operation overflows.
-/
def getEpochBoundaryBlockRoot (state : BeaconState preset fork) (headRoot : Root) :
    Except ValidatorDutyError Root := do
  -- The current epoch `e` and its first slot `e * SLOTS_PER_EPOCH`.
  let epoch := getCurrentEpoch state
  let startSlot ← (computeStartSlotAtEpoch preset epoch).mapError .arith
  -- At that slot the head block is the block of the slot, whose root is given.
  if startSlot = state.slot then return headRoot
  -- Otherwise the root that the state records for that slot.
  else (getBlockRoot state epoch).mapError .accessor

/-- The index in attestation data, from the fork, the slot of the data and the head block.

From Electra the attestation names the committee itself.

From Gloas the status of the payload of the head block in the fork choice gives the index.

It fails for a pending status. -/
def attestationDataIndex (fork : Base.Fork) (slot headSlot : Slot)
    (committeeIndex : CommitteeIndex) (payloadStatus : PayloadStatus) :
    Except ValidatorDutyError CommitteeIndex :=
  if .glamsterdam ≤ fork then
    -- From Gloas, 0 for a head block of the slot of the data, as EIP-7732 specifies.
    if headSlot = slot then .ok 0
    -- For a head block of an earlier slot, 0 without its payload and 1 with it, as EIP-7732 says.
    --
    -- The fork choice says which; the source gives no index for a pending status, an error.
    else
      match payloadStatus with
      | .empty => .ok 0
      | .full => .ok 1
      | .pending => .error (.pendingPayloadStatus slot headSlot)
  -- From Electra, 0, as EIP-7549 specifies.
  else if .pectra ≤ fork then .ok 0
  -- Before Electra, the index of the committee of the attester.
  else .ok committeeIndex

/-- The attestation data of an attester, from the head block and the state at its slot.

The state of the head block goes through the empty slots up to the slot of the duty.

So the slot of the data is the slot of the state.

The fork choice gives the root of the head block.

The slot of the head block and the status of its payload are read only from Gloas.

It fails when the index fails, or the root of the block at the first slot of the epoch fails. -/
def getAttestationData (state : BeaconState preset fork) (headRoot : Root) (headSlot : Slot)
    (committeeIndex : CommitteeIndex) (payloadStatus : PayloadStatus) :
    Except ValidatorDutyError AttestationData := do
  -- The index, from the fork, the slot of the state and the head block.
  let index ← attestationDataIndex fork state.slot headSlot committeeIndex payloadStatus
  -- The root of the block at the first slot of the current epoch.
  let targetRoot ← getEpochBoundaryBlockRoot state headRoot
  -- The data at the slot of the state votes for the head block.
  --
  -- Its source is the current justified checkpoint of the state.
  --
  -- Its target is the current epoch, at that root.
  return {
    slot := state.slot, index, beaconBlockRoot := headRoot
    source := state.currentJustifiedCheckpoint
    target := { epoch := getCurrentEpoch state, root := targetRoot } }

/-! ## Attestations -/

/-- Before PQ: the aggregate of the signatures of some attestations, in order, or none at infinity.

A validator does not broadcast an aggregate without a signature.

It fails on an empty list, and on a signature that does not decode. -/
def getAggregateSignature (before : fork < .pq) (attestations : List (Attestation preset fork)) :
    Except BlsError (Option BLSSignature) :=
  -- The aggregate of their signatures, in order, or none at the point at infinity.
  blsAggregateSignatures (attestations.map (·.signature before)).toArray

/-- Before Electra: the attestation of a validator, with the one bit of its seat in its committee.

It fails when the committee has no value or does not hold the validator.

It also fails when the committee exceeds the limit of an attestation, or the signature fails. -/
def constructAttestation (config : Config) (state : BeaconState preset fork)
    (before : fork < .pectra) (data : AttestationData) (validatorIndex : ValidatorIndex)
    (key : Signatures.SecretKey) : Except ValidatorDutyError (Attestation preset fork) := do
  -- The committee `C` of the slot and the index of the data.
  let committee ← (getBeaconCommittee config state data.slot data.index).mapError .accessor
  -- The first seat `j` of the validator in `C`, which must hold it.
  let position := committee.idxOf validatorIndex
  unless position < committee.size do throw (.notInCommittee validatorIndex)
  -- One bit for each seat of `C`, set only at `j`.
  let bits := Array.ofFn fun seat : Fin committee.size => decide (seat.val = position)
  -- The bits fit the limit of an attestation.
  if bound : bits.size ≤ maxAttesters preset fork then
    -- The signature of the data at its target epoch.
    let signature ← getAttestationSignature config state data key
    return {
      aggregationBits := ⟨bits, fun _ => bound⟩, data, signature := fun _ => signature
      committeeBits := fun electra => absurd electra (Nat.not_le_of_lt before) }
  -- More bits than the limit are an error.
  else throw (.tooManyBits bits.size (maxAttesters preset fork))

/-- From Electra: the single attestation of a validator in a committee.

It fails when the signature fails.

The signature is BLS before PQ, by the BLS key, and leanXMSS from PQ, by the leanXMSS key.

From PQ it signs at the given leaf. -/
def constructSingleAttestation (config : Config) (state : BeaconState preset fork)
    (prover : XMSSProver) (data : AttestationData) (committeeIndex : CommitteeIndex)
    (validatorIndex : ValidatorIndex) (key : Until .pq fork Signatures.SecretKey)
    (xmssKey : Since .pq fork Bytes32) (leafIndex : Since .pq fork UInt64) :
    Except ValidatorDutyError (SingleAttestation fork) :=
  if before : fork < .pq then do
    -- Before PQ: the BLS signature of the data at its target epoch, and no leanXMSS signature.
    let signature ← getAttestationSignature config state data (key before)
    return {
      committeeIndex, attesterIndex := validatorIndex, data, signature := fun _ => signature
      xmssSignature := fun pq => absurd before (Nat.not_lt_of_le pq) }
  else do
    -- From PQ: the leanXMSS signature of the data at the leaf, and no BLS one.
    let pq := Nat.le_of_not_lt before
    let xmssSignature ←
      getAttestationXmssSignature config state prover data (xmssKey pq) (leafIndex pq)
    return {
      committeeIndex, attesterIndex := validatorIndex, data
      signature := fun early => absurd early before, xmssSignature := fun _ => xmssSignature }

/-- Before Electra: the aggregate of the attestations that vote for some data.

It fails when no attestation has that data.

The aggregate signature verifies only if no two attestations share a bit.

It also fails when the committee of the data has no value, and when a signature does not decode.

It fails when an attestation does not have one bit for each member of that committee.

It fails when the aggregate signature is the point at infinity. -/
def constructAggregate (config : Config) (state : BeaconState preset fork) (before : fork < .pectra)
    (data : AttestationData) (attestations : List (Attestation preset fork)) :
    Except ValidatorDutyError (Attestation preset fork) := do
  -- The attestations `A` with that data.
  match attestations.filter (·.data = data) with
  -- No such attestation is an error.
  | [] => throw (.noMessages data.slot data.beaconBlockRoot)
  | first :: rest =>
    -- The committee `C` of the slot and the index of the data.
    let committee ← (getBeaconCommittee config state data.slot data.index).mapError .accessor
    -- Each attestation of `A` has one bit for each seat of `C`.
    match found : (first :: rest).find? (·.aggregationBits.bits.size ≠ committee.size) with
    | some other => throw (.bitsLength other.aggregationBits.bits.size committee.size)
    | none =>
      -- Bit `j` of the aggregate is set when bit `j` of some attestation of `A` is.
      let bits := Array.ofFn fun seat : Fin committee.size =>
        (first :: rest).any (·.aggregationBits.bits.getD seat.val false)
      -- The bits of the first attestation have the size of the committee, within the limit.
      have bound : bits.size ≤ maxAttesters preset fork := by
        have sized := List.find?_eq_none.mp found first List.mem_cons_self
        simp only [ne_eq, decide_eq_true_eq, Decidable.not_not] at sized
        simpa [bits, ← sized] using
          first.aggregationBits.bound (Nat.lt_of_lt_of_le before (by decide))
      -- The signature is the aggregate of the signatures of `A`, in order.
      --
      -- At the point at infinity there is no aggregate.
      let some signature ←
          (getAggregateSignature (Nat.lt_trans before (by decide)) (first :: rest)).mapError .bls
        | throw .aggregateAtInfinity
      return {
        aggregationBits := ⟨bits, fun _ => bound⟩, data, signature := fun _ => signature
        committeeBits := fun electra => absurd electra (Nat.not_le_of_lt before) }

/-- From Electra: the single attestations of a committee that vote for some data, in order. -/
def committeeSingles (data : AttestationData) (committeeIndex : CommitteeIndex)
    (singles : List (SingleAttestation fork)) : List (SingleAttestation fork) :=
  singles.filter fun single => single.data = data ∧ single.committeeIndex = committeeIndex

/-- From Electra: the aggregate of the single attestations of a committee that vote for some data.

It fails when no single attestation of that committee has that data.

Before PQ the aggregate signature verifies only if no attester comes twice.

It fails when the index is not below the number of committees of a slot.

It also fails when the committee has no value, and before PQ when a signature does not decode.

It fails when an attester holds no seat in the committee.

Before Gloas it fails when the committee exceeds the limit of an attestation.

Before PQ it fails when the aggregate signature is the point at infinity.

From PQ the single attestations carry leanXMSS signatures, and an aggregate has no signature.

[EIP-8530][eip-8530] proves their signatures with a STARK proof instead.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def constructAggregateOfSingleAttestations (config : Config) (state : BeaconState preset fork)
    (data : AttestationData) (committeeIndex : CommitteeIndex)
    (singles : List (SingleAttestation fork)) :
    Except ValidatorDutyError (Attestation preset fork) := do
  -- The committee index `i` is below the most committees in a slot.
  if inside : committeeIndex < maxCommitteesPerSlot preset fork then
    -- The single attestations `S` of committee `i` with that data.
    let same := committeeSingles data committeeIndex singles
    -- No such attestation is an error.
    if same.isEmpty then throw (.noMessages data.slot data.beaconBlockRoot)
    else
      -- The committee `C` of index `i` at the slot of the data.
      let committee ← (getBeaconCommittee config state data.slot committeeIndex).mapError .accessor
      -- Each attester of `S` holds a seat of `C`.
      match same.find? (·.attesterIndex ∉ committee) with
      | some other => throw (.notInCommittee other.attesterIndex)
      | none =>
        -- Bit `j` is set when the member at seat `j` of `C` is the attester of some element of `S`.
        let bits := Array.ofFn fun seat : Fin committee.size =>
          same.any (·.attesterIndex = committee[seat])
        -- Before Gloas, the bits fit the limit of an attestation.
        if bound : fork < .glamsterdam → bits.size ≤ maxAttesters preset fork then
          -- The committee bits set only bit `i`.
          let committeeBits : Since .pectra fork _ := fun _ =>
            ⟨Vector.ofFn fun index : Fin (maxCommitteesPerSlot preset fork).toNat =>
              index.val.toUInt64 == committeeIndex⟩
          -- From PQ there is no signature: a STARK proof shows the signatures of `S`.
          if later : .pq ≤ fork then
            return {
              aggregationBits := ⟨bits, bound⟩, data, committeeBits
              signature := fun before => absurd later (Nat.not_le_of_lt before) }
          else
          -- Before PQ the signature is the aggregate of the signatures of `S`, in order.
          --
          -- At the point at infinity there is no aggregate.
          let before := Nat.lt_of_not_le later
          let some signature ← (blsAggregateSignatures
            (same.map (·.signature before)).toArray).mapError .bls | throw .aggregateAtInfinity
          return {
            aggregationBits := ⟨bits, bound⟩, data, committeeBits
            signature := fun _ => signature }
        -- More bits than the limit are an error.
        else throw (.tooManyBits bits.size (maxAttesters preset fork))
  -- An index of that many or more is an error.
  else throw (.indexOutOfRange committeeIndex (maxCommitteesPerSlot preset fork))

/-- From PQ: the leanXMSS signatures of the attesters of an aggregate of single attestations.

They come in the order of the committee, one for each member that attests.

A member's signature is that of its first single attestation of the committee with the data.

It fails when the committee has no value.

[EIP-8530][eip-8530] passes these signatures to the prover of the aggregate.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def getAggregateXmssSignatures (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (data : AttestationData) (committeeIndex : CommitteeIndex)
    (singles : List (SingleAttestation fork)) :
    Except ValidatorDutyError (Array XMSSSignature) := do
  -- The single attestations `S` of committee `i` with that data.
  let same := committeeSingles data committeeIndex singles
  -- The committee `C` of index `i` at the slot of the data.
  let committee ← (getBeaconCommittee config state data.slot committeeIndex).mapError .accessor
  -- For each member of `C` in order, the signature of its first element of `S`, if any.
  return (committee.toList.filterMap fun member =>
    (same.find? (·.attesterIndex = member)).map (·.xmssSignature pq)).toArray

/-- From PQ: the STARK proof of the signatures of the attesters of an aggregate.

The signatures come in the order of the committee of the aggregate.

A network aggregate covers one committee, so they are the signatures of its one statement.

A proof past the limit of a proof is an error.

[EIP-8530][eip-8530] replaces the aggregate signature by this proof.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def getAggregateStark (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (prover : XMSSProver) (aggregate : Attestation preset fork)
    (signatures : Array XMSSSignature) : Except ValidatorDutyError (AttestationProof preset) := do
  -- The statements that the signatures of the attesters of the aggregate prove.
  let statements ← (getAttestationStatements config state pq aggregate).mapError .transition
  -- One proof of the signatures, as those of one statement.
  let proof := prover.proveAggregates statements #[signatures]
  -- It fits in the limit of a proof.
  if fits : proof.data.size ≤ preset.MAX_STARK_PROOF_SIZE.toNat then return ⟨proof.data, fits⟩
  else throw (.proofTooLarge proof.data.size preset.MAX_STARK_PROOF_SIZE.toNat)

/-! ## Aggregators -/

/-- Whether a validator aggregates the votes of a committee at a slot.

Before PQ its selection proof of the slot decides, for the size of the committee.

From PQ it aggregates when the aggregation committee of the committee holds it, with no proof.

It fails when the committee has no value. -/
def isAggregatorOf (config : Config) (state : BeaconState preset fork) (slot : Slot)
    (index : CommitteeIndex) (validatorIndex : ValidatorIndex)
    (slotSignature : Until .pq fork BLSSignature) : Except AccessorError Bool :=
  if pq : .pq ≤ fork then do
    -- From PQ: the validator is a member of the aggregation committee.
    let members ← getAggregationCommittee state pq slot index
    return members.data.contains validatorIndex
  else do
    -- Before PQ: the selection proof selects the validator, for the size of the committee.
    let committee ← getBeaconCommittee config state slot index
    return isAggregator committee.size (slotSignature (Nat.lt_of_not_le pq))

/-- From PQ: whether an aggregator broadcasts its aggregate, given the aggregates it received.

It does unless one received aggregate with the same data and committee bits covers its bits.

Two received aggregates do not cover it together: a block holds one aggregate per committee.

Gossip ignores an aggregate whose bits an earlier aggregate covers. -/
def shouldBroadcastAggregate (pq : .pq ≤ fork) (aggregate : Attestation preset fork)
    (received : List (Attestation preset fork)) : Bool :=
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The bits of each received aggregate with the same data and committee bits.
  let receivedBits := received.filterMap fun other =>
    if other.data = aggregate.data ∧ other.committeeBits electra = aggregate.committeeBits electra
    then some other.aggregationBits.bits.toList else none
  -- None of them sets every bit that the aggregate sets.
  !isNonStrictSuperset receivedBits aggregate.aggregationBits.bits.toList

/-! ## Sync committee contributions -/

/-- From Altair: the key of a seat of a subcommittee of a sync committee.

It is the key at that seat of the slice of the subcommittee, which gossip reads too. -/
def syncSubcommitteeKey (committee : SyncCommittee preset) (subcommitteeIndex : UInt64)
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT)
    (seat : Fin (syncSubcommitteeSize preset)) : BLSPubkey :=
  -- The key at the seat in the slice of the subcommittee.
  (syncSubcommitteePubkeys committee subcommitteeIndex.toNat)[seat.val]'(by
    have below : subcommitteeIndex.toNat < Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT := by
      simpa [SYNC_COMMITTEE_SUBNET_COUNT, Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT,
        UInt64.lt_iff_toNat_lt] using inRange
    -- The slices before the last one end at most one slice before the end of the committee.
    have room : (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset ≤
        preset.SYNC_COMMITTEE_SIZE.toNat :=
      calc (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset
          ≤ Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT * syncSubcommitteeSize preset :=
            Nat.mul_le_mul_right _ below
        _ ≤ preset.SYNC_COMMITTEE_SIZE.toNat := Nat.mul_div_le _ _
    rw [Nat.succ_mul] at room
    have := seat.isLt
    simp only [syncSubcommitteePubkeys, List.length_take, List.length_drop, Vector.length_toList]
    omega)

/-- From Altair: the contribution of a subcommittee from the messages on a block root.

It fails when no message of the slot of the state is on that root.

The subcommittee is a slice of the sync committee given.

The caller gives the committee of the next slot, since gossip and the next block check that one.

The signature holds one signature for each set seat, so a key with two seats counts twice.

A seat takes the signature of the first message whose validator has its key.

It fails when the index is not below the number of subnets, and when a validator is not known.

It also fails when a signature does not decode.

It fails when the key of a signer holds no seat of the subcommittee.

It fails when the aggregate signature is the point at infinity. -/
def constructSyncCommitteeContribution (state : BeaconState preset fork)
    (committee : SyncCommittee preset) (blockRoot : Root) (subcommitteeIndex : UInt64)
    (messages : List SyncCommitteeMessage) :
    Except ValidatorDutyError (SyncCommitteeContribution preset) := do
  -- The subcommittee index `k` is below `SYNC_COMMITTEE_SUBNET_COUNT`.
  if inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT then
    -- The key at each seat of slice `k` of the committee.
    let seatKey := syncSubcommitteeKey committee subcommitteeIndex inRange
    -- The messages at the slot of the state on the block root.
    let same := messages.filter fun message =>
      message.slot = state.slot ∧ message.beaconBlockRoot = blockRoot
    -- No such message is an error.
    if same.isEmpty then throw (.noMessages state.slot blockRoot)
    else
      -- The key of the validator of each message.
      let keyed ← same.mapM fun message => do
        let validator ← (getValidator state message.validatorIndex).mapError .accessor
        return (validator.pubkey, message)
      -- Each such key is at some seat of the slice.
      match keyed.find? fun (key, _) => !(List.finRange _).any (seatKey · = key) with
      | some (_, other) => throw (.notInCommittee other.validatorIndex)
      | none =>
        -- For each seat whose key signed, the signature of the first message with that key.
        --
        -- The seats come in order.
        let signatures := (List.finRange _).filterMap fun seat =>
          (keyed.find? (·.1 = seatKey seat)).map fun (_, message) => message.signature
        -- The aggregate of those signatures; at the point at infinity there is no contribution.
        let some signature ← (blsAggregateSignatures signatures.toArray).mapError .bls
          | throw .aggregateAtInfinity
        -- The contribution is at the slot of the state, on the root, for the subcommittee `k`.
        --
        -- Bit `j` is set when the key at seat `j` signed.
        return {
          slot := state.slot, beaconBlockRoot := blockRoot, subcommitteeIndex
          aggregationBits := ⟨Vector.ofFn fun seat => keyed.any (·.1 = seatKey seat)⟩, signature }
  -- An index of `SYNC_COMMITTEE_SUBNET_COUNT` or more is an error.
  else throw (.indexOutOfRange subcommitteeIndex SYNC_COMMITTEE_SUBNET_COUNT)

end EthLib.Consensus
