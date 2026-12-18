module

public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Gossip.Topics

/-!
# Proofs: gossip at PQ

PQ keeps ten kinds of topics: the block, the aggregates, the attestations and the two slashings.

It also keeps the column sidecars and the four topics of Gloas.

It removes the exits, the two topics of the sync committee and the changes of credentials.

The light client topics and the blob sidecars are absent too.

An aggregate at PQ needs an aggregator in the aggregation committee of its committee.

Its aggregator signs the message with leanXMSS, and its proof must verify for its statements.

From PQ a state holds no sync committee.

[EIP-8530][eip-8530] specifies the aggregates at PQ.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The topics -/

/-- From PQ the topics are the block, the aggregates, the attestation subnets and the slashings.

Then come the column subnets, and the four topics of Gloas.

The attestation subnets number `ATTESTATION_SUBNET_COUNT_PQ`. -/
theorem Config.gossipTopics_of_pq (pq : .pq ≤ fork) :
    config.gossipTopics fork =
      [.beaconBlock, .beaconAggregateAndProof] ++
        subnetTopics config.ATTESTATION_SUBNET_COUNT_PQ .beaconAttestation ++
        [.proposerSlashing, .attesterSlashing] ++
        subnetTopics config.DATA_COLUMN_SIDECAR_SUBNET_COUNT .dataColumnSidecar ++
        GossipTopic.gloasTopics := by
  have fusaka : Fork.fusaka ≤ fork := Nat.le_trans (by decide) pq
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  have blobs : config.blobSidecarSubnetCount fork = 0 := by
    simp [Config.blobSidecarSubnetCount, fusaka]
  simp [Config.gossipTopics, Config.attestationSubnetCount, pq, notBefore, fusaka, gloas, blobs,
    subnetTopics]

/-- From PQ no topic carries exits, sync committee messages, contributions or credential changes.

Nor does any carry light client updates or blob sidecars. -/
theorem Config.removed_not_mem_gossipTopics_of_pq (pq : .pq ≤ fork) (topic : GossipTopic)
    (removed : topic = .voluntaryExit ∨ topic = .syncCommitteeContributionAndProof ∨
      (∃ subnet, topic = .syncCommittee subnet) ∨ topic = .blsToExecutionChange ∨
      topic = .lightClientFinalityUpdate ∨ topic = .lightClientOptimisticUpdate ∨
      ∃ subnet, topic = .blobSidecar subnet) :
    topic ∉ config.gossipTopics fork := by
  rw [Config.gossipTopics_of_pq pq]
  rcases removed with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩ <;>
    simp [subnetTopics, GossipTopic.gloasTopics]

/-! ## Sync committees -/

/-- From PQ a state holds the committee of no period. -/
theorem syncCommitteeOfPeriod_of_pq (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (altair : .altair ≤ fork) (period : UInt64) :
    syncCommitteeOfPeriod state altair period = none := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  simp [syncCommitteeOfPeriod, notBefore]

/-! ## Aggregates -/

/-- From PQ the checks of the aggregator and of the proof of an aggregate, by their values.

The aggregation committee of its committee, the aggregator and its statements are computed.

A failed check gives its reason, and the checks that follow do not change the outcome.

The theorem needs every value that the checks compute, even those that a failed check skips. -/
theorem aggregateSignaturesOutcome_of_pq (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {participants : List ValidatorIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {next : Unit → Except ForkChoiceError ValidationResult} {members : AggregationCommittee}
    {aggregator : Validator} {byAggregator : Bool} {statements : Array XMSSAggregateStatement}
    (membersOf : getAggregationCommittee state pq signed.message.aggregate.data.slot index =
      .ok members)
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    (signedOf : isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      aggregator.xmssPubkey signed.signature signed.xmssSignature = .ok byAggregator)
    (statementsOf : attestationStatementsOf config state pq signed.message.aggregate perSlot
      active shuffled = .ok statements) :
    aggregateSignaturesOutcome config checks state signed index committee participants perSlot
        active shuffled next =
      if members.data.contains signed.message.aggregatorIndex then
        if byAggregator then
          if checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ then
            next ()
          else .ok (.reject "invalid aggregate stark")
        else .ok (.reject "invalid aggregator signature")
      else .ok (.reject "validator is not selected as aggregator") := by
  simp only [aggregateSignaturesOutcome, pq, ↓reduceDIte, membersOf, getValidator, found,
    signedOf, statementsOf, bind, Except.bind, pure, Except.pure, Except.mapError,
    rejectUnless_andThenM]

/-- From PQ an aggregate passes the checks of its aggregator and of its proof exactly when:

- the aggregation committee of its committee is computed, and holds its aggregator;
- its aggregator is in the registry, and signed the message with leanXMSS;
- the statements of the aggregate are computed, and its proof verifies for them;
- and the checks that follow accept it.

No hypothesis gives a computed value; each one appears in the statement. -/
theorem aggregateSignaturesOutcome_eq_accept_iff_exists_of_pq (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {signed : SignedAggregateAndProof preset fork}
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {next : Unit → Except ForkChoiceError ValidationResult} :
    aggregateSignaturesOutcome config checks state signed index committee participants perSlot
        active shuffled next = .ok accept ↔
      (∃ members, getAggregationCommittee state pq signed.message.aggregate.data.slot index =
          .ok members ∧ signed.message.aggregatorIndex ∈ members.data) ∧
        (∃ aggregator,
          state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator ∧
          isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
            signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
            aggregator.xmssPubkey signed.signature signed.xmssSignature = .ok true) ∧
        (∃ statements, attestationStatementsOf config state pq signed.message.aggregate perSlot
            active shuffled = .ok statements ∧
          checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true) ∧
        next () = .ok accept := by
  have bindOk : ∀ {α β : Type} {x : Except ForkChoiceError α}
      {f : α → Except ForkChoiceError β} {b : β},
      x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
    intro α β x f b
    cases x <;> simp [bind, Except.bind]
  have mapOk : ∀ {ε α : Type} {x : Except ε α} {g : ε → ForkChoiceError} {a : α},
      x.mapError g = .ok a ↔ x = .ok a := by
    intro ε α x g a
    cases x <;> simp [Except.mapError]
  have validatorOk : ∀ {aggregator : Validator},
      getValidator state signed.message.aggregatorIndex = .ok aggregator ↔
        state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator := by
    intro aggregator
    unfold getValidator
    split <;> simp_all
  simp only [aggregateSignaturesOutcome, pq, ↓reduceDIte, bindOk, mapOk, validatorOk,
    ValidationResult.andThenM_eq_ok_accept, rejectUnless_eq_accept]
  constructor
  · rintro ⟨members, membersOf, mem, aggregator, found, _, signedOf, rfl, statements,
      statementsOf, verified, nextOk⟩
    exact ⟨⟨members, membersOf, by simpa using mem⟩, ⟨aggregator, found, signedOf⟩,
      ⟨statements, statementsOf, verified⟩, nextOk⟩
  · rintro ⟨⟨members, membersOf, mem⟩, ⟨aggregator, found, signedOf⟩,
      ⟨statements, statementsOf, verified⟩, nextOk⟩
    exact ⟨members, membersOf, by simpa using mem, aggregator, found, true, signedOf, rfl,
      statements, statementsOf, verified, nextOk⟩

/-- From PQ an aggregate in a committee is accepted on its topic exactly when:

- the root of its data is computed;
- no valid aggregate of the same data and committee sets every bit that it sets;
- no valid aggregate of its aggregator for its target epoch was seen;
- the block voted for is known and passed validation;
- the head state is computed, and its committee index is below the count of that state;
- the clock allows its slot, and its epoch is the current or the previous one;
- its target epoch is the epoch of its slot;
- the state of the vote is computed, and its committee index is below the count;
- the shuffle of the epoch of its slot and its committee are computed, with one bit per member;
- its participants are computed, and there is one at least;
- its aggregator is in the aggregation committee and signed with leanXMSS;
- its proof verifies for its statements;
- and the checks of the target, of the finalized checkpoint and of the payload accept it.

No hypothesis gives a computed value; each one appears in the statement. -/
theorem validateAggregateInCommittee_eq_accept_iff_exists_of_pq (pq : .pq ≤ fork)
    {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} :
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
        .ok accept ↔
      ∃ root headState state active shuffled committee participants,
        Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root ∧
        isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        store.headState config fork checks = .ok headState ∧
        index <
          getCommitteeCountPerSlot config headState signed.message.aggregate.data.target.epoch ∧
        voteTimeOutcome config fork store signed.message.aggregate.data.slot currentTimeMs
          "aggregate slot is from a future slot"
          "aggregate epoch is not current or previous epoch" = .ok accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        store.voteState config fork checks signed.message.aggregate.data.beaconBlockRoot
          signed.message.aggregate.data.target.epoch = .ok state ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        attesterShuffle state (computeEpochAtSlot preset signed.message.aggregate.data.slot) =
          .ok (active, shuffled) ∧
        beaconCommitteeOf preset signed.message.aggregate.data.slot index
          (getCommitteeCountPerSlot config state
            (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
          .ok committee ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        attestingIndicesOf signed.message.aggregate
          (getCommitteeCountPerSlot config state
            (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
          .ok participants ∧
        participants ≠ [] ∧
        (∃ members, getAggregationCommittee state pq signed.message.aggregate.data.slot index =
          .ok members ∧ signed.message.aggregatorIndex ∈ members.data) ∧
        (∃ aggregator,
          state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator ∧
          isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
            signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
            aggregator.xmssPubkey signed.signature signed.xmssSignature = .ok true) ∧
        (∃ statements, attestationStatementsOf config state pq signed.message.aggregate
            (getCommitteeCountPerSlot config state
              (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
            .ok statements ∧
          checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true) ∧
        voteOutcome fork store statuses signed.message.aggregate.data = .ok accept := by
  have bindOk : ∀ {α β : Type} {x : Except ForkChoiceError α}
      {f : α → Except ForkChoiceError β} {b : β},
      x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
    intro α β x f b
    cases x <;> simp [bind, Except.bind]
  have mapOk : ∀ {ε α : Type} {x : Except ε α} {g : ε → ForkChoiceError} {a : α},
      x.mapError g = .ok a ↔ x = .ok a := by
    intro ε α x g a
    cases x <;> simp [Except.mapError]
  simp only [validateAggregateInCommittee, bindOk, mapOk, ValidationResult.andThenM_eq_ok_accept,
    ignoreUnless_eq_accept, rejectUnless_eq_accept, votedBlockOutcome_eq_accept]
  constructor
  · rintro ⟨root, rootOf, fresh, newEpoch, ⟨known, hasState⟩, headState, headOf, inHead, _,
      clock, rfl, inEpoch, state, head, inRange, rest⟩
    rcases shuffleOf : attesterShuffle state
        (computeEpochAtSlot preset signed.message.aggregate.data.slot) with _ | ⟨active, shuffled⟩
    · simp [shuffleOf, pq, bindOk, mapOk] at rest
    · simp only [shuffleOf, pq, ↓reduceIte, bindOk, mapOk, Except.ok.injEq, exists_eq_left',
        aggregateSignaturesOutcome_eq_accept_iff_exists_of_pq pq] at rest
      obtain ⟨committee, committeeOf, size, participants, participantsOf, nonempty, rest⟩ := rest
      exact ⟨root, headState, state, active, shuffled, committee, participants, rootOf,
        by simpa using fresh, by simpa using newEpoch, known, hasState, headOf,
        by simpa using inHead, clock, by simpa using inEpoch, head, by simpa using inRange,
        shuffleOf, committeeOf, by simpa using size, participantsOf, by simpa using nonempty,
        rest⟩
  · rintro ⟨root, headState, state, active, shuffled, committee, participants, rootOf, fresh,
      newEpoch, known, hasState, headOf, inHead, clock, inEpoch, head, inRange, shuffleOf,
      committeeOf, size, participantsOf, nonempty, rest⟩
    refine ⟨root, rootOf, by simpa using fresh, by simpa using newEpoch, ⟨known, hasState⟩,
      headState, headOf, by simpa using inHead, accept, clock, rfl, by simpa using inEpoch,
      state, head, by simpa using inRange, ?_⟩
    simp only [shuffleOf, pq, ↓reduceIte, bindOk, mapOk, Except.ok.injEq, exists_eq_left',
      aggregateSignaturesOutcome_eq_accept_iff_exists_of_pq pq]
    exact ⟨committee, committeeOf, by simpa using size, participants, participantsOf,
      by simpa using nonempty, rest⟩

/-- From PQ an aggregate passes the checks of its aggregator and of its proof exactly when:

- its aggregator is in the aggregation committee of its committee;
- the aggregator signed the message with its leanXMSS key, under the aggregate and proof domain;
- the proof verifies, under the checks given, for the statements of the aggregate;
- and the checks that follow accept it.

The committee and the selection proof play no part.

The theorem needs every value that the checks compute, even those that a failed check skips. -/
theorem aggregateSignaturesOutcome_eq_accept_iff_of_pq (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {signed : SignedAggregateAndProof preset fork}
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {next : Unit → Except ForkChoiceError ValidationResult}
    {members : AggregationCommittee} {aggregator : Validator} {byAggregator : Bool}
    {statements : Array XMSSAggregateStatement}
    (membersOf : getAggregationCommittee state pq signed.message.aggregate.data.slot index =
      .ok members)
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    (signedOf : isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      aggregator.xmssPubkey signed.signature signed.xmssSignature = .ok byAggregator)
    (statementsOf : attestationStatementsOf config state pq signed.message.aggregate perSlot
      active shuffled = .ok statements) :
    aggregateSignaturesOutcome config checks state signed index committee participants perSlot
        active shuffled next = .ok accept ↔
      signed.message.aggregatorIndex ∈ members.data ∧ byAggregator = true ∧
        checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true ∧
        next () = .ok accept := by
  rw [aggregateSignaturesOutcome_eq_accept_iff_exists_of_pq pq]
  simp [membersOf, found, signedOf, statementsOf]

/-- From PQ an aggregate in a committee is accepted on its topic exactly when:

- no valid aggregate of the same data and committee sets every bit that it sets;
- no valid aggregate of its aggregator for its target epoch was seen;
- the block voted for is known and passed validation;
- its committee index is below the count of the head state, and the clock allows its slot;
- its target epoch is the epoch of its slot, and its committee index is below the count;
- it has one bit per member of its committee, and one participant at least;
- its aggregator is in the aggregation committee, and signed the message with leanXMSS;
- its proof verifies for its statements;
- and the checks of the target, of the finalized checkpoint and of the payload accept it.

Each value that the checks compute is given, as the shuffle that they share.

The theorem needs every one, even those that a failed check skips. -/
theorem validateAggregateInCommittee_eq_accept_iff_of_pq (pq : .pq ≤ fork)
    {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex} {currentTimeMs : UInt64}
    {root : Root} {headState state : BeaconState preset fork} {time ancestry : ValidationResult}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {committee : Array ValidatorIndex} {participants : List ValidatorIndex}
    {members : AggregationCommittee} {aggregator : Validator} {byAggregator : Bool}
    {statements : Array XMSSAggregateStatement}
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (headOf : store.headState config fork checks = .ok headState)
    (head : store.voteState config fork checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    (clock : voteTimeOutcome config fork store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    (shuffleOf : attesterShuffle state
      (computeEpochAtSlot preset signed.message.aggregate.data.slot) = .ok (active, shuffled))
    (committeeOf : beaconCommitteeOf preset signed.message.aggregate.data.slot index
      (getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
      .ok committee)
    (participantsOf : attestingIndicesOf signed.message.aggregate
      (getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
      .ok participants)
    (membersOf : getAggregationCommittee state pq signed.message.aggregate.data.slot index =
      .ok members)
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    (signedOf : isValidForkSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      aggregator.xmssPubkey signed.signature signed.xmssSignature = .ok byAggregator)
    (statementsOf : attestationStatementsOf config state pq signed.message.aggregate
      (getCommitteeCountPerSlot config state
        (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled =
      .ok statements)
    (ancestryOf : voteOutcome fork store statuses signed.message.aggregate.data = .ok ancestry) :
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
        .ok accept ↔
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        index <
          getCommitteeCountPerSlot config headState signed.message.aggregate.data.target.epoch ∧
        time = accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        participants ≠ [] ∧
        signed.message.aggregatorIndex ∈ members.data ∧ byAggregator = true ∧
        checks.xmss.verifyAggregates statements ⟨(signed.message.proof pq).data⟩ = true ∧
        ancestry = accept := by
  rw [validateAggregateInCommittee_eq_accept_iff_exists_of_pq pq]
  simp [rootOf, headOf, head, clock, shuffleOf, committeeOf, participantsOf, membersOf, found,
    signedOf, statementsOf, ancestryOf]

/-- From PQ an aggregate is accepted on its topic exactly when:

- the index in its data is 0 or 1;
- its committee bits name exactly one committee;
- and it is accepted in that committee. -/
theorem validateAggregateAndProof_eq_accept_iff_of_pq (pq : .pq ≤ fork)
    {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {currentTimeMs : UInt64} :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok accept ↔
      signed.message.aggregate.data.index ≤ 1 ∧
        ∃ index, getCommitteeIndices
            (signed.message.aggregate.committeeBits (Nat.le_trans (by decide) pq)) = [index] ∧
          validateAggregateInCommittee config checks seen store statuses signed index
            currentTimeMs = .ok accept := by
  rw [validateAggregateAndProof_eq_accept_iff_of_electra (Nat.le_trans (by decide) pq),
    isValidDataIndex_of_gloas (Nat.le_trans (by decide) pq)]

end EthLib.Consensus
