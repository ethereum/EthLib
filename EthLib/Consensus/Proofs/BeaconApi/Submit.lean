module

public import EthLib.Consensus.BeaconApi.Submit
public import EthLib.Consensus.Proofs.BeaconApi.Outcome
public import EthLib.Consensus.Proofs.Gossip.Message
public import EthLib.Consensus.Proofs.Gossip.Topics
public import EthLib.Consensus.Proofs.HonestValidator

/-!
# Proofs: the answer to a list submitted to a pool endpoint

An item with one message fails exactly when gossip validation does not accept that message.

Its reason is the reason of the gossip outcome, and the keys seen after it are those of gossip.

The answer lists each failed position once, in increasing order.

The entry at a position is the failure of its item, given the keys after the items before it.

So the answer is a success exactly when every item passes, each after the items before it.

Every item of a request has at least one message.

A sync committee message goes on the subnets of the seats of its validator, else on subnet 0 alone.

Its item passes only if its validator sits in the committee that signs in the slot of the message.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Networking.Gossip

variable {preset : Preset} {fork : Fork} {context : SubmitContext preset fork} {seen : Seen}
  {items : List (SubmitItem preset fork)}

/-- A run from a position names failed positions in increasing order, all within its items. -/
private theorem submitFrom_failures_sorted {position : Nat} :
    ((submitFrom context position seen items).1.map Prod.fst).Pairwise (· < ·) ∧
      ∀ failure ∈ (submitFrom context position seen items).1,
        position ≤ failure.1 ∧ failure.1 < position + items.length := by
  induction items generalizing position seen with
  | nil => simp [submitFrom]
  | cons item rest ih =>
    obtain ⟨sorted, bounds⟩ := @ih (validateItem context seen item).2 (position + 1)
    simp only [submitFrom]
    refine ⟨?_, fun entry mem => ?_⟩
    · cases (validateItem context seen item).1 with
      | none => simpa using sorted
      | some reason =>
        simp only [Option.map_some, Option.toList_some, List.singleton_append, List.map_cons,
          List.pairwise_cons, List.mem_map]
        refine ⟨?_, sorted⟩
        rintro _ ⟨entry, mem, rfl⟩
        have := bounds entry mem
        omega
    · rcases List.mem_append.mp mem with head | mem
      · cases hf : (validateItem context seen item).1 <;> simp [hf] at head
        subst head
        simp
      · have := bounds entry mem
        simp only [List.length_cons]
        omega

/-- From a position, the entry at a later position is the failure of its item. -/
private theorem submitFrom_lookup {position index : Nat} (inList : index < items.length) :
    (validateItem context (submitFrom context position seen (items.take index)).2
      items[index]).1 = (submitFrom context position seen items).1.lookup (position + index) := by
  induction items generalizing position seen index with
  | nil => simp at inList
  | cons item rest ih =>
    have bounds := (submitFrom_failures_sorted (context := context)
      (seen := (validateItem context seen item).2) (items := rest) (position := position + 1)).2
    cases index with
    | zero =>
      have absent : (submitFrom context (position + 1) (validateItem context seen item).2
          rest).1.lookup position = none :=
        List.lookup_eq_none_iff.mpr fun entry mem => by
          have := bounds entry mem
          simp
          omega
      cases h : (validateItem context seen item).1 <;> simp [submitFrom, h, absent]
    | succ index =>
      have step := @ih (validateItem context seen item).2 (position + 1) index
        (by simpa using inList)
      have shift : position + (index + 1) = position + 1 + index := by omega
      have differ : (position + 1 + index == position) = false := by simp; omega
      simp only [List.take_succ_cons, List.getElem_cons_succ, submitFrom]
      cases h : (validateItem context seen item).1 <;>
        simpa [shift, List.lookup, differ, h] using step

/-- The answer is a success exactly when the run has no failure. -/
private theorem submitList_accepted_iff_nil :
    (submitList context seen items).1 = .accepted ↔
      (submitFrom context 0 seen items).1 = [] := by
  unfold submitList
  rcases h : submitFrom context 0 seen items with ⟨failures, after⟩
  simp

/-- The failures of the answer are those of the run from the first position. -/
private theorem submitList_failures_eq :
    (submitList context seen items).1.failures = (submitFrom context 0 seen items).1 := by
  unfold submitList
  rcases h : submitFrom context 0 seen items with ⟨failures, after⟩
  simp

/-- The keys seen after the answer are those of the run from the first position. -/
private theorem submitList_snd_eq :
    (submitList context seen items).2 = (submitFrom context 0 seen items).2 := rfl

/-- A message that gossip judges fails with the reason of gossip, and the keys after it. -/
theorem messageFailure_of_ok {message : GossipMessage preset fork} {outcome : ValidationResult}
    {after : Seen}
    (gossip : validateGossipMessage context.config context.checks context.setup context.blockHashOf
        seen
      context.store context.statuses context.currentTimeMs message = .ok (outcome, after)) :
    messageFailure context seen message = (failureReason outcome, after) := by
  simp [messageFailure, gossip]

/-- An error of the fork choice on a message fails it, with the keys from before it. -/
theorem messageFailure_of_error {message : GossipMessage preset fork}
    {error : ForkChoiceError}
    (gossip : validateGossipMessage context.config context.checks context.setup context.blockHashOf
        seen
      context.store context.statuses context.currentTimeMs message = .error error) :
    messageFailure context seen message =
      (some "fork choice: the store cannot check it", seen) := by
  simp [messageFailure, gossip]

/-- An item validates its first message, then the rest after its keys.

It fails with the reason of the first message that fails. -/
theorem validateItem_cons {message : GossipMessage preset fork}
    {rest : SubmitItem preset fork} :
    validateItem context seen (message :: rest) =
      ((messageFailure context seen message).1.or
        (validateItem context (messageFailure context seen message).2 rest).1,
        (validateItem context (messageFailure context seen message).2 rest).2) := rfl

/-- An item of one message fails exactly when gossip does not accept it, with the same keys. -/
theorem validateItem_single {message : GossipMessage preset fork} :
    validateItem context seen [message] = messageFailure context seen message := by
  simp [validateItem]

/-- A failed answer names at least one item. -/
theorem submitList_failed_ne_nil {failures : List (Nat × String)}
    (failed : (submitList context seen items).1 = .failed failures) : failures ≠ [] := by
  have := submitList_failures_eq (context := context) (seen := seen) (items := items)
  rw [failed] at this
  have empty := submitList_accepted_iff_nil (context := context) (seen := seen) (items := items)
  rw [failed] at empty
  simp_all [SubmitOutcome.failures]

/-- The answer names the failed positions in increasing order, so each one once. -/
theorem submitList_failures_pairwise :
    ((submitList context seen items).1.failures.map Prod.fst).Pairwise (· < ·) := by
  rw [submitList_failures_eq]
  exact (submitFrom_failures_sorted (context := context) (seen := seen) (items := items)
    (position := 0)).1

/-- The answer names only positions within the list. -/
theorem submitList_failures_lt_length {failure : Nat × String}
    (mem : failure ∈ (submitList context seen items).1.failures) : failure.1 < items.length := by
  rw [submitList_failures_eq] at mem
  simpa using ((submitFrom_failures_sorted (context := context) (seen := seen) (items := items)
    (position := 0)).2 failure mem).2

/-- The entry of the answer at a position is the failure of its item, if any.

The item is validated with the keys seen after the items before it. -/
theorem submitList_failures {position : Nat} (inList : position < items.length) :
    (validateItem context (submitList context seen (items.take position)).2 items[position]).1 =
      (submitList context seen items).1.failures.lookup position := by
  rw [submitList_failures_eq, submitList_snd_eq]
  simpa using submitFrom_lookup (context := context) (seen := seen) (position := 0) inList

/-- The answer is a success exactly when no item fails, each after the items before it. -/
theorem submitList_accepted_iff :
    (submitList context seen items).1 = .accepted ↔
      ∀ position (inList : position < items.length),
        (validateItem context (submitList context seen (items.take position)).2
          items[position]).1 = none := by
  constructor
  · intro accepted position inList
    rw [submitList_failures inList, submitList_failures_eq,
      submitList_accepted_iff_nil.mp accepted]
    rfl
  · intro passes
    rw [submitList_accepted_iff_nil, ← submitList_failures_eq,
      List.eq_nil_iff_forall_not_mem]
    intro failure mem
    have inList := submitList_failures_lt_length mem
    have none := passes failure.1 inList
    rw [submitList_failures inList, submitList_failures_eq] at none
    rw [submitList_failures_eq] at mem
    have := List.lookup_eq_none_iff.mp none failure mem
    simp at this

/-! ## Sync committee messages -/

section Sync

variable {altair : .altair ≤ fork} {message : SyncCommitteeMessage}

/-- The subnets of a sync committee message are never empty. -/
private theorem syncSubnets_ne_nil : syncSubnets context altair message ≠ [] := by
  unfold syncSubnets
  split
  · simp
  · split <;> simp

/-- The subnets of a sync committee message come once each, in increasing order. -/
theorem syncSubnets_pairwise : (syncSubnets context altair message).Pairwise (· < ·) := by
  cases head : context.store.headState context.config with
  | error => simp [syncSubnets, head]
  | ok state =>
    cases computed :
        computeSubnetsForSyncCommittee state altair message.slot message.validatorIndex with
    | error => simp [syncSubnets, head, computed]
    | ok subnets =>
      cases subnets with
      | nil => simp [syncSubnets, head, computed]
      | cons subnet rest =>
        obtain ⟨-, -, -, -, sorted, -⟩ := computeSubnetsForSyncCommittee_ok computed
        simpa only [syncSubnets, head, computed] using sorted

/-- A validator that holds a seat gets the subnets of its seats. -/
theorem mem_syncSubnets_of_seat {state : BeaconState preset fork} {validator : Validator}
    {committee : SyncCommittee preset}
    -- The head state of the store is `state`.
    (head : context.store.headState context.config = .ok state)
    -- The validator of the message is `validator` in that state.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The sync committee that signs in the slot of the message is `committee`.
    (seats : syncCommitteeAtSlot state altair message.slot = some committee)
    -- The key of the validator holds a seat in that committee.
    (seated : validator.pubkey ∈ committee.pubkeys.toList) :
    -- A subnet is among those of the message exactly when the parts below hold.
    ∀ subnet, subnet ∈ syncSubnets context altair message ↔
        -- The key of the validator holds the seat at some position of the committee.
        ∃ position, committee.pubkeys.toList[position]? = some validator.pubkey ∧
          -- That seat falls in the subcommittee of the subnet.
          (position / syncSubcommitteeSize preset).toUInt64 = subnet := by
  generalize listed : (syncSubnetsOfPubkey committee validator.pubkey).mergeSort (· ≤ ·) =
    subnets
  have computed : computeSubnetsForSyncCommittee state altair message.slot message.validatorIndex =
      .ok subnets := by
    have known : getValidator state message.validatorIndex = .ok validator := by
      simp [getValidator, found]
    rw [computeSubnetsForSyncCommittee_of_seat seats known, listed]
  obtain ⟨committee', validator', seats', found', -, members⟩ :=
    computeSubnetsForSyncCommittee_ok computed
  rw [seats] at seats'
  cases seats'
  simp only [getValidator, found] at found'
  cases found'
  obtain ⟨position, held⟩ := List.mem_iff_getElem?.mp seated
  cases subnets with
  | nil => exact absurd ((members _).mpr ⟨position, held, rfl⟩) (by simp)
  | cons subnet rest =>
    simp only [syncSubnets, head, computed]
    exact members

/-- A message whose validator holds no seat gets subnet 0 alone.

The same holds when the head state, the validator or the sync committee cannot be read. -/
theorem syncSubnets_of_no_seat
    (unseated : ¬∃ state validator committee,
      context.store.headState context.config = .ok state ∧
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      syncCommitteeAtSlot state altair message.slot = some committee ∧
      validator.pubkey ∈ committee.pubkeys.toList) :
    syncSubnets context altair message = [0] := by
  cases head : context.store.headState context.config with
  | error => simp [syncSubnets, head]
  | ok state =>
    cases computed :
        computeSubnetsForSyncCommittee state altair message.slot message.validatorIndex with
    | error => simp [syncSubnets, head, computed]
    | ok subnets =>
      cases subnets with
      | nil => simp [syncSubnets, head, computed]
      | cons subnet rest =>
        obtain ⟨committee, validator, seats, found, -, members⟩ :=
          computeSubnetsForSyncCommittee_ok computed
        obtain ⟨position, held, -⟩ := (members subnet).mp (by simp)
        have found' : state.validators.data[message.validatorIndex.toNat]? = some validator := by
          unfold getValidator at found
          split at found <;> simp_all
        exact absurd ⟨state, validator, committee, head, found', seats,
          List.mem_of_getElem? held⟩ unseated

/-- An item of a sync committee message passes only if its validator holds a seat.

The seat is in the sync committee that signs in the slot of the message. -/
theorem validateItem_syncSubnets_seat
    (passes : (validateItem context seen ((syncSubnets context altair message).map
      (.syncCommitteeMessage altair message))).1 = none) :
    ∃ state validator committee, context.store.headState context.config = .ok state ∧
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      syncCommitteeAtSlot state altair message.slot = some committee ∧
      validator.pubkey ∈ committee.pubkeys.toList := by
  obtain ⟨subnet, rest, listed⟩ := List.exists_cons_of_ne_nil syncSubnets_ne_nil
  rw [listed, List.map_cons, validateItem_cons] at passes
  have first : (messageFailure context seen
      (.syncCommitteeMessage altair message subnet)).1 = none := by
    cases h : (messageFailure context seen (.syncCommitteeMessage altair message subnet)).1 <;>
      simp_all
  unfold messageFailure at first
  split at first
  · rename_i outcome after gossip
    cases outcome <;> simp only [failureReason, reduceCtorEq] at first
    have validated := validateGossipMessage_outcome gossip
    simp only [GossipMessage.validate] at validated
    obtain ⟨state, validator, committee, head, found, seats, mem⟩ :=
      seat_of_validateSyncCommitteeMessage_accept validated
    obtain ⟨position, held, -⟩ := mem_syncSubnetsOfPubkey.mp mem
    exact ⟨state, validator, committee, head, found, seats, List.mem_of_getElem? held⟩
  · simp at first

/-- An accepted request of sync committee messages has a seated validator for each message.

The seat is in the sync committee that signs in the slot of the message. -/
theorem submitPool_syncCommitteeMessages_seat {messages : List SyncCommitteeMessage}
    (accepted : (submitPool context seen (.syncCommitteeMessages altair messages)).1 = .accepted)
    (mem : message ∈ messages) :
    ∃ state validator committee, context.store.headState context.config = .ok state ∧
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      syncCommitteeAtSlot state altair message.slot = some committee ∧
      validator.pubkey ∈ committee.pubkeys.toList := by
  obtain ⟨position, inList, rfl⟩ := List.getElem_of_mem mem
  have passes := submitList_accepted_iff.mp accepted position (by simpa [PoolRequest.items])
  simp only [PoolRequest.items, List.getElem_map] at passes
  exact validateItem_syncSubnets_seat passes

end Sync

section Vote

/-- The subnet of a vote is below the number of attestation subnets when that count is positive. -/
theorem voteSubnet_lt {data : AttestationData} {index : CommitteeIndex}
    (positive : 0 < context.config.ATTESTATION_SUBNET_COUNT) :
    voteSubnet context data index < context.config.ATTESTATION_SUBNET_COUNT := by
  unfold voteSubnet
  cases head : context.store.headState context.config with
  | error => exact positive
  | ok state =>
    cases computed : computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state data.target.epoch) data.slot index with
    | error => simpa [computed, Except.toOption] using positive
    | ok subnet =>
      simpa [computed, Except.toOption] using
        Proofs.Gossip.Topics.computeSubnetForAttestation_lt computed

/-- An accepted pre-Electra attestation reads a head state, an in-range index and its subnet. -/
private theorem subnet_of_validateBeaconAttestation_accept {early : fork < .pectra}
    {attestation : Attestation preset fork} {subnetId : UInt64}
    -- The attestation passes gossip validation on `subnetId`.
    (accepted : validateBeaconAttestation context.config context.checks seen context.store early
      attestation context.currentTimeMs subnetId = .ok .accept) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The subnet computed from that state is `subnetId`.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.data.index = .ok subnetId := by
  unfold validateBeaconAttestation at accepted
  cases hv : votedBlockOutcome context.store attestation.data.beaconBlockRoot with
  | ignore _ | reject _ => simp [hv, ValidationResult.andThenM, pure, Except.pure] at accepted
  | accept =>
    simp only [hv, ValidationResult.andThenM, bind, Except.bind] at accepted
    cases head : context.store.headState context.config with
    | error => simp [head] at accepted
    | ok state =>
      simp only [head] at accepted
      by_cases hidx : attestation.data.index <
          getCommitteeCountPerSlot state attestation.data.target.epoch
      · simp only [hidx, rejectUnless] at accepted
        cases hsub : computeSubnetForAttestation preset context.config
            (getCommitteeCountPerSlot state attestation.data.target.epoch)
            attestation.data.slot attestation.data.index with
        | error => simp [hsub, Except.mapError] at accepted
        | ok subnet =>
          simp only [hsub, Except.mapError] at accepted
          by_cases heq : subnet = subnetId
          · exact ⟨state, rfl, hidx, heq ▸ hsub⟩
          · simp [heq, pure, Except.pure] at accepted
      · simp [hidx, rejectUnless, pure, Except.pure] at accepted

/-- An accepted single attestation reads a head state, an in-range index and its subnet. -/
private theorem subnet_of_validateSingleAttestation_accept {electra : .pectra ≤ fork}
    {attestation : SingleAttestation} {subnetId : UInt64}
    -- The single attestation passes gossip validation on `subnetId`.
    (accepted : validateSingleAttestation context.config context.checks seen context.store
      context.statuses electra attestation context.currentTimeMs subnetId = .ok .accept) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.committeeIndex < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The subnet computed from that state is `subnetId`.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.committeeIndex = .ok subnetId := by
  unfold validateSingleAttestation at accepted
  by_cases hseen : (attestation.data.target.epoch, attestation.attesterIndex) ∈
      seen.attestationValidatorEpochs
  · simp [hseen, ignoreUnless, ValidationResult.andThenM, pure, Except.pure] at accepted
  · simp only [hseen, List.contains_eq_mem, decide_false, Bool.not_false, ignoreUnless, ↓reduceIte,
      ValidationResult.andThenM] at accepted
    cases hd : dataIndexOutcome fork attestation.data.index "attestation data index is non-zero"
        "attestation data index must be 0 or 1" with
    | ignore _ | reject _ => simp [hd, pure, Except.pure] at accepted
    | accept =>
      simp only [hd] at accepted
      cases hv : votedBlockOutcome context.store attestation.data.beaconBlockRoot with
      | ignore _ | reject _ => simp [hv, pure, Except.pure] at accepted
      | accept =>
        simp only [hv, bind, Except.bind] at accepted
        cases head : context.store.headState context.config with
        | error => simp [head] at accepted
        | ok state =>
          simp only [head] at accepted
          by_cases hidx : attestation.committeeIndex <
              getCommitteeCountPerSlot state attestation.data.target.epoch
          · simp only [hidx, rejectUnless] at accepted
            cases hsub : computeSubnetForAttestation preset context.config
                (getCommitteeCountPerSlot state attestation.data.target.epoch)
                attestation.data.slot attestation.committeeIndex with
            | error => simp [hsub, Except.mapError] at accepted
            | ok subnet =>
              simp only [hsub, Except.mapError] at accepted
              by_cases heq : subnet = subnetId
              · exact ⟨state, rfl, hidx, heq ▸ hsub⟩
              · simp [heq, pure, Except.pure] at accepted
          · simp [hidx, rejectUnless, pure, Except.pure] at accepted

/-- Before Electra, an attestation item passes only when its subnet comes from the head state.

Its committee index is below the committee count of that state, not a fallback to subnet 0. -/
theorem validateItem_voteSubnet_beacon {early : fork < .pectra}
    {attestation : Attestation preset fork}
    -- The item of the attestation passes validation on its chosen subnet.
    (passes : (validateItem context seen [.beaconAttestation early attestation
      (voteSubnet context attestation.data attestation.data.index)]).1 = none) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The chosen subnet is the one computed from that state.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.data.index =
        .ok (voteSubnet context attestation.data attestation.data.index) := by
  simp only [validateItem, Option.or_none] at passes
  unfold messageFailure at passes
  split at passes
  · rename_i outcome after gossip
    cases outcome <;> simp only [failureReason, reduceCtorEq] at passes
    have validated := validateGossipMessage_outcome gossip
    simp only [GossipMessage.validate] at validated
    exact subnet_of_validateBeaconAttestation_accept validated
  · simp at passes

/-- From Electra, a single attestation item passes only when its subnet comes from the head state.

Its committee index is below the committee count of that state, not a fallback to subnet 0. -/
theorem validateItem_voteSubnet_single {electra : .pectra ≤ fork}
    {attestation : SingleAttestation}
    -- The item of the single attestation passes validation on its chosen subnet.
    (passes : (validateItem context seen [.singleAttestation electra attestation
      (voteSubnet context attestation.data attestation.committeeIndex)]).1 = none) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.committeeIndex < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The chosen subnet is the one computed from that state.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.committeeIndex =
        .ok (voteSubnet context attestation.data attestation.committeeIndex) := by
  simp only [validateItem, Option.or_none] at passes
  unfold messageFailure at passes
  split at passes
  · rename_i outcome after gossip
    cases outcome <;> simp only [failureReason, reduceCtorEq] at passes
    have validated := validateGossipMessage_outcome gossip
    simp only [GossipMessage.validate] at validated
    exact subnet_of_validateSingleAttestation_accept validated
  · simp at passes

/-- Before Electra, each attestation in an accepted request gets its subnet from the head state. -/
theorem submitPool_attestations_subnet {early : fork < .pectra}
    {attestations : List (Attestation preset fork)} {attestation : Attestation preset fork}
    -- The pool submission of the attestations succeeds.
    (accepted : (submitPool context seen (.attestations early attestations)).1 = .accepted)
    -- The attestation belongs to the submitted list.
    (mem : attestation ∈ attestations) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The chosen subnet is the one computed from that state.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.data.index =
        .ok (voteSubnet context attestation.data attestation.data.index) := by
  obtain ⟨position, inList, rfl⟩ := List.getElem_of_mem mem
  have passes := submitList_accepted_iff.mp accepted position (by simpa [PoolRequest.items])
  simp only [PoolRequest.items, List.getElem_map] at passes
  exact validateItem_voteSubnet_beacon passes

/-- From Electra, each single attestation in an accepted request gets its subnet from the head. -/
theorem submitPool_singleAttestations_subnet {electra : .pectra ≤ fork}
    {attestations : List SingleAttestation} {attestation : SingleAttestation}
    -- The pool submission of the single attestations succeeds.
    (accepted : (submitPool context seen (.singleAttestations electra attestations)).1 = .accepted)
    -- The single attestation belongs to the submitted list.
    (mem : attestation ∈ attestations) :
    -- The head state of the store can be read.
    ∃ state, context.store.headState context.config = .ok state ∧
      -- The committee index lies below the committee count of that state.
      attestation.committeeIndex < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- The chosen subnet is the one computed from that state.
      computeSubnetForAttestation preset context.config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.committeeIndex =
        .ok (voteSubnet context attestation.data attestation.committeeIndex) := by
  obtain ⟨position, inList, rfl⟩ := List.getElem_of_mem mem
  have passes := submitList_accepted_iff.mp accepted position (by simpa [PoolRequest.items])
  simp only [PoolRequest.items, List.getElem_map] at passes
  exact validateItem_voteSubnet_single passes

end Vote

/-- Every item of a request has at least one message. -/
theorem PoolRequest.ne_nil_of_mem_items {request : PoolRequest preset fork}
    {item : SubmitItem preset fork} (mem : item ∈ request.items context) : item ≠ [] := by
  cases request <;> simp only [PoolRequest.items, List.mem_map, List.mem_singleton] at mem
  all_goals first
    | (subst mem; simp)
    | (obtain ⟨_, _, rfl⟩ := mem; simp [syncSubnets_ne_nil])

end EthLib.Consensus.BeaconApi
