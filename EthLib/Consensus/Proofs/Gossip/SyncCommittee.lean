module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Gossip.SyncCommittee
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the outcomes of the sync committee topics

Each topic checks a message in a fixed order, so its outcome is a chain of checks.

Once the clock, the head state, the committee and the signatures are computed, the outcome is fixed.

It is then that chain, so it follows which messages each topic accepts and which it ignores.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {currentTimeMs : UInt64}
  {state : BeaconState preset fork} {altair : .altair ≤ fork}

/-! ## Signature domains -/

/-- The scheduled domain is a duty state's domain when it reads that version on the same chain. -/
theorem syncCommitteeDomain_eq_getDomain {dutyFork : Fork} {duty : BeaconState preset dutyFork}
    {slot : Slot} (domainType : DomainType)
    -- The duty state reads the scheduled version at the slot.
    (version : duty.forkVersions.versionAt (computeEpochAtSlot preset slot) =
      config.computeForkVersion (computeEpochAtSlot preset slot))
    -- Both states have the same genesis validators root.
    (chain : state.genesisValidatorsRoot = duty.genesisValidatorsRoot) :
    -- The receiving state, perhaps on another fork, gives the duty state's domain.
    syncCommitteeDomain config state domainType slot =
      getDomain config duty domainType (some (computeEpochAtSlot preset slot)) := by
  simp only [syncCommitteeDomain, getDomain, Option.getD_some, version, chain]

/-- The scheduled check is the check of a duty state on the same chain that reads that version. -/
theorem isValidSyncSignature_eq_isValidSignatureAtSlot {α : Type} [Serialization.Ssz.SszType α]
    {dutyFork : Fork} {duty : BeaconState preset dutyFork} {slot : Slot}
    -- The duty state reads the scheduled version at the slot.
    (version : duty.forkVersions.versionAt (computeEpochAtSlot preset slot) =
      config.computeForkVersion (computeEpochAtSlot preset slot))
    -- Both states have the same genesis validators root.
    (chain : state.genesisValidatorsRoot = duty.genesisValidatorsRoot)
    (domainType : DomainType) (object : α) (pubkey : BLSPubkey) (signature : BLSSignature) :
    -- The two checks return the same result for any signature.
    isValidSyncSignature config checks state domainType slot object pubkey signature =
      isValidSignatureAtSlot config checks duty domainType slot object pubkey signature := by
  simp only [isValidSyncSignature, isValidSignatureAtSlot, isValidSignatureAtEpoch,
    syncCommitteeDomain_eq_getDomain domainType version chain]

/-! ## Helpers

A fresh node has seen no bits, and in the minimal preset every selection proof selects.

So the checks of the seen bits and of the selection can pass, as the iffs need for an accept.
-/

/-- No earlier bits cover new bits when there are none. -/
@[simp] theorem isNonStrictSuperset_nil {bits : List Bool} : isNonStrictSuperset [] bits = false :=
  rfl

/-- Earlier bits that hold the new bits cover them. -/
theorem isNonStrictSuperset_of_mem {seenBits : List (List Bool)} {bits : List Bool}
    (mem : bits ∈ seenBits) : isNonStrictSuperset seenBits bits = true := by
  simp only [isNonStrictSuperset, List.any_eq_true]
  refine ⟨bits, mem, ?_⟩
  simp [List.all_eq_true, List.mem_iff_getElem]

/-- A selection proof selects its signer when the modulus of the selection is 1.

That is the case when a subcommittee has fewer than twice the aggregator target in members. -/
theorem isSyncCommitteeAggregator_of_small {signature : BLSSignature}
    (small : preset.SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT /
      TARGET_AGGREGATORS_PER_SYNC_SUBCOMMITTEE ≤ 1) :
    isSyncCommitteeAggregator preset signature = true := by
  have one : max 1 (preset.SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT /
      TARGET_AGGREGATORS_PER_SYNC_SUBCOMMITTEE) = 1 := by
    rw [UInt64.max_def]
    split
    · exact UInt64.le_antisymm small ‹_›
    · rfl
  simp [isSyncCommitteeAggregator, one, UInt64.mod_one]

/-- In the minimal preset, every selection proof selects its signer. -/
theorem isSyncCommitteeAggregator_minimal {signature : BLSSignature} :
    isSyncCommitteeAggregator Preset.minimal signature = true :=
  isSyncCommitteeAggregator_of_small (by decide)

/-- A key holds a subnet exactly when one of its seats falls in the subcommittee of that subnet. -/
theorem mem_syncSubnetsOfPubkey {committee : SyncCommittee preset} {pubkey : BLSPubkey}
    {subnet : UInt64} :
    subnet ∈ syncSubnetsOfPubkey committee pubkey ↔
      ∃ position, committee.pubkeys.toList[position]? = some pubkey ∧
        (position / syncSubcommitteeSize preset).toUInt64 = subnet := by
  simp only [syncSubnetsOfPubkey, List.mem_eraseDups, List.mem_filterMap,
    List.mem_zipIdx_iff_getElem?, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨key, position⟩, found, rfl, rfl⟩
    exact ⟨position, by simpa using found, rfl⟩
  · rintro ⟨position, found, rfl⟩
    exact ⟨(pubkey, position), by simpa using found, rfl, rfl⟩

/-! ## The committee that signs in a slot -/

/-- A slot and the slot after it share a period exactly when the slot after does not start one.

A period is the slots of a fixed number of epochs. -/
private theorem period_eq_iff {slot : Slot} (fits : slot.toNat + 1 < 2 ^ 64) :
    computeSyncCommitteePeriod preset (computeEpochAtSlot preset slot) =
        computeSyncCommitteePeriodAtSlot preset (slot + 1) ↔
      (slot.toNat + 1) %
        (preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) ≠ 0 := by
  simp only [computeSyncCommitteePeriodAtSlot, computeSyncCommitteePeriod, computeEpochAtSlot,
    ← UInt64.toNat_inj, UInt64.toNat_div, Uint64.toNat_add_of_lt (a := slot) (b := 1) fits,
    UInt64.toNat_one, Nat.div_div_eq_div_mul]
  generalize preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = length
  rcases Nat.eq_zero_or_pos length with zero | pos
  · simp [zero]
  · rw [Nat.succ_div, Ne, ← Nat.dvd_iff_mod_eq_zero]
    split <;> simp_all

/-- The period of the slot after a slot is one more when that slot starts a period. -/
private theorem period_succ_of_starts {slot : Slot} (fits : slot.toNat + 1 < 2 ^ 64)
    (starts : (slot.toNat + 1) %
      (preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) = 0) :
    (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat =
      (computeSyncCommitteePeriodAtSlot preset slot).toNat + 1 := by
  simp only [computeSyncCommitteePeriodAtSlot, computeSyncCommitteePeriod, computeEpochAtSlot,
    UInt64.toNat_div, Uint64.toNat_add_of_lt (a := slot) (b := 1) fits, UInt64.toNat_one,
    Nat.div_div_eq_div_mul] at starts ⊢
  generalize preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
    length at starts ⊢
  rcases Nat.eq_zero_or_pos length with zero | pos
  · simp [zero] at starts
  · simp [Nat.succ_div, Nat.dvd_of_mod_eq_zero starts]

/-- The sync committee that signs in a slot of the period of the state. -/
theorem syncCommitteeAtSlot_of_period {slot : Slot}
    -- The epoch of the state is in the period of the slot, maybe behind it after a missed slot.
    (same : computeSyncCommitteePeriod preset (getCurrentEpoch state) =
      computeSyncCommitteePeriodAtSlot preset slot) :
    -- The committee that signs in the slot is given by the cases below.
    syncCommitteeAtSlot state altair slot =
      -- When the slot after it fits in 64 bits, a committee of the state signs.
      if slot.toNat + 1 < 2 ^ 64 then
        -- A period is the slots of a fixed number of epochs.
        some (if (slot.toNat + 1) %
            (preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) = 0
          -- It is the next committee of the state when the slot after it starts a period.
          then (state.nextSyncCommittee altair).value
          -- Otherwise it is the current committee of the state.
          else (state.currentSyncCommittee altair).value)
      -- There is none when the slot is the largest 64-bit integer.
      else none := by
  unfold syncCommitteeAtSlot syncCommitteeOfPeriod
  split
  · rename_i fits
    rw [addChecked_of_lt fits, same]
    simp only [Except.toOption, bind, Option.bind]
    have iff := period_eq_iff (preset := preset) fits
    by_cases starts : (slot.toNat + 1) %
        (preset.SLOTS_PER_EPOCH.toNat * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) = 0
    · have differ : computeSyncCommitteePeriodAtSlot preset (slot + 1) ≠
          computeSyncCommitteePeriodAtSlot preset slot := fun h => iff.mp h.symm starts
      simp only [differ, period_succ_of_starts fits starts, starts, ↓reduceIte]
    · have same : computeSyncCommitteePeriodAtSlot preset (slot + 1) =
          computeSyncCommitteePeriodAtSlot preset slot := (iff.mpr starts).symm
      simp only [same, starts, ↓reduceIte]
  · rename_i over
    simp [addChecked, over, Except.toOption]

/-- The keys of a subcommittee whose index is below the number of subnets are its slice. -/
theorem getSyncSubcommitteePubkeys_eq {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64} (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT) :
    getSyncSubcommitteePubkeys committee subcommitteeIndex =
      .ok (syncSubcommitteePubkeys committee subcommitteeIndex.toNat) := by
  have below : subcommitteeIndex.toNat < 4 := by
    simpa [SYNC_COMMITTEE_SUBNET_COUNT, Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT,
      UInt64.lt_iff_toNat_lt] using inRange
  have size : syncSubcommitteeSize preset < 2 ^ 62 := by
    have := preset.SYNC_COMMITTEE_SIZE.toNat_lt
    simp only [syncSubcommitteeSize, Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT]
    omega
  have small : (syncSubcommitteeSize preset).toUInt64.toNat < 2 ^ 62 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    exact size
  have product :
      subcommitteeIndex.toNat * (syncSubcommitteeSize preset).toUInt64.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul_right (syncSubcommitteeSize preset).toUInt64.toNat
      (show subcommitteeIndex.toNat ≤ 3 by omega)
    omega
  simp [getSyncSubcommitteePubkeys, mulChecked_of_lt product, bind, Except.bind, pure,
    Except.pure]

/-- A subcommittee slice has one key for each of its seats. -/
theorem syncSubcommitteePubkeys_length {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64}
    -- The subcommittee index is below the number of subnets.
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT) :
    -- The slice has one key for each seat of a subcommittee.
    (syncSubcommitteePubkeys committee subcommitteeIndex.toNat).length =
      syncSubcommitteeSize preset := by
  have below : subcommitteeIndex.toNat < Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT := by
    simpa [SYNC_COMMITTEE_SUBNET_COUNT, Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT,
      UInt64.lt_iff_toNat_lt] using inRange
  have room : (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset ≤
      preset.SYNC_COMMITTEE_SIZE.toNat :=
    calc (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset
        ≤ Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT * syncSubcommitteeSize preset :=
          Nat.mul_le_mul_right _ below
      _ ≤ preset.SYNC_COMMITTEE_SIZE.toNat := Nat.mul_div_le _ _
  rw [Nat.succ_mul] at room
  simp only [syncSubcommitteePubkeys, List.length_take, List.length_drop, Vector.length_toList]
  omega

/-- A key with a seat on the subnet of a subcommittee is a key of that subcommittee. -/
theorem mem_syncSubcommitteePubkeys_of_subnet {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64} {pubkey : BLSPubkey}
    -- The subcommittee index is below the number of subnets.
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT)
    -- The subcommittee has a seat; a preset with fewer seats than subnets has none.
    (nonempty : syncSubcommitteePubkeys committee subcommitteeIndex.toNat ≠ [])
    -- The subnets of the key hold the index.
    (onSubnet : subcommitteeIndex ∈ syncSubnetsOfPubkey committee pubkey) :
    -- The key holds a seat of the slice of the subcommittee.
    pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
  obtain ⟨position, seat, subnet⟩ := mem_syncSubnetsOfPubkey.mp onSubnet
  have positive : 0 < syncSubcommitteeSize preset := by
    rw [← syncSubcommitteePubkeys_length (committee := committee) inRange]
    exact List.length_pos_iff.mpr nonempty
  have inside : position < preset.SYNC_COMMITTEE_SIZE.toNat := by
    simpa using (List.getElem?_eq_some_iff.mp seat).1
  have index : position / syncSubcommitteeSize preset = subcommitteeIndex.toNat := by
    have := preset.SYNC_COMMITTEE_SIZE.toNat_lt
    have := Nat.div_le_self position (syncSubcommitteeSize preset)
    rw [← subnet, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  -- The seat is at the position of its remainder in the slice.
  refine List.mem_iff_getElem?.mpr ⟨position % syncSubcommitteeSize preset, ?_⟩
  rw [syncSubcommitteePubkeys, List.getElem?_take_of_lt (Nat.mod_lt _ positive),
    List.getElem?_drop, ← index, Nat.mul_comm, Nat.div_add_mod]
  exact seat

/-! ## Sync committee messages -/

section Message

variable {message : SyncCommitteeMessage} {subnetId : UInt64} {current valid : Bool}
  {validator : Validator} {committee : SyncCommittee preset}

/-- A message whose slot, validator and subnet a valid message had already is ignored. -/
theorem validateSyncCommitteeMessage_of_seen
    (known : (message.slot, message.validatorIndex, subnetId) ∈ seen.syncMessageKeys) :
    validateSyncCommitteeMessage config checks seen store altair message currentTimeMs subnetId =
      .ok (.ignore "already seen message from this validator for this slot and subnet") := by
  simp [validateSyncCommitteeMessage, known, pure, Except.pure]

/-- A valid message records its keys, so the same message on the same subnet is then ignored. -/
theorem validateSyncCommitteeMessage_recordSyncCommitteeMessage :
    validateSyncCommitteeMessage config checks (seen.recordSyncCommitteeMessage message subnetId)
        store altair message currentTimeMs subnetId =
      .ok (.ignore "already seen message from this validator for this slot and subnet") :=
  validateSyncCommitteeMessage_of_seen (by simp [Seen.recordSyncCommitteeMessage])

/-- After the seen keys and the clock, a message naming no head-state validator is rejected. -/
theorem validateSyncCommitteeMessage_of_missing
    -- The clock gives `current`: whether it is in the slot of the message, up to the disparity.
    (clock : store.isCurrentSlot config message.slot currentTimeMs = .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the message names no validator of `state`.
    (missing : state.validators.data[message.validatorIndex.toNat]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateSyncCommitteeMessage config checks seen store altair message currentTimeMs subnetId =
      -- Ignore the message if a valid one of its validator, slot and subnet was already seen.
      .ok ((ignoreUnless
          (!seen.syncMessageKeys.contains (message.slot, message.validatorIndex, subnetId))
          "already seen message from this validator for this slot and subnet").andThen fun _ =>
        -- Ignore it unless the clock is in its slot.
        (ignoreUnless current "message is not for the current slot").andThen fun _ =>
        -- Otherwise reject it, since its validator index is out of range.
        .reject "validator index out of range") := by
  unfold validateSyncCommitteeMessage
  simp only [clock, head, missing, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- After the seen keys, the clock and the index, a message with no known committee is ignored. -/
theorem validateSyncCommitteeMessage_of_unknown_committee
    -- The clock gives `current`: whether it is in the slot of the message, up to the disparity.
    (clock : store.isCurrentSlot config message.slot currentTimeMs = .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the message names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The state `state` does not hold the sync committee that signs in the slot of the message.
    (unknown : syncCommitteeAtSlot state altair message.slot = none) :
    -- The outcome is the chain of checks below, in order.
    validateSyncCommitteeMessage config checks seen store altair message currentTimeMs subnetId =
      -- Ignore the message if a valid one of its validator, slot and subnet was already seen.
      .ok ((ignoreUnless
          (!seen.syncMessageKeys.contains (message.slot, message.validatorIndex, subnetId))
          "already seen message from this validator for this slot and subnet").andThen fun _ =>
        -- Ignore it unless the clock is in its slot.
        (ignoreUnless current "message is not for the current slot").andThen fun _ =>
        -- Otherwise ignore it, since the sync committee of its slot is not known.
        .ignore "sync committee of the message slot is not known") := by
  unfold validateSyncCommitteeMessage
  simp only [clock, head, found, unknown, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, the outcome of a sync committee message is its chain of checks. -/
theorem validateSyncCommitteeMessage_eq
    -- The clock gives `current`: whether it is in the slot of the message, up to the disparity.
    (clock : store.isCurrentSlot config message.slot currentTimeMs = .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the message names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The sync committee that signs in the slot of the message, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair message.slot = some committee)
    -- The check of the signature of the block root by `validator`, at the slot, gives `valid`.
    (signature : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE message.slot
      message.beaconBlockRoot validator.pubkey message.signature = .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateSyncCommitteeMessage config checks seen store altair message currentTimeMs subnetId =
      -- Ignore the message if a valid one of its validator, slot and subnet was already seen.
      .ok ((ignoreUnless
          (!seen.syncMessageKeys.contains (message.slot, message.validatorIndex, subnetId))
          "already seen message from this validator for this slot and subnet").andThen fun _ =>
        -- Ignore it unless the clock is in its slot.
        (ignoreUnless current "message is not for the current slot").andThen fun _ =>
        -- Reject it unless a seat of the public key of `validator` in `committee` is on the subnet.
        (rejectUnless ((syncSubnetsOfPubkey committee validator.pubkey).contains subnetId)
          "subnet_id is not valid for the validator").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid sync committee message signature") := by
  unfold validateSyncCommitteeMessage
  simp only [clock, head, found, seats, signature, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a message is ignored exactly in two cases. -/
theorem validateSyncCommitteeMessage_ignored
    -- The clock gives `current`: whether it is in the slot of the message, up to the disparity.
    (clock : store.isCurrentSlot config message.slot currentTimeMs = .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the message names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The sync committee that signs in the slot of the message, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair message.slot = some committee)
    -- The check of the signature of the block root by `validator`, at the slot, gives `valid`.
    (signature : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE message.slot
      message.beaconBlockRoot validator.pubkey message.signature = .ok valid) :
    -- The message is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateSyncCommitteeMessage config checks seen store altair message currentTimeMs
        subnetId = .ok (.ignore reason)) ↔
      -- A valid message of its validator, slot and subnet was already seen.
      (message.slot, message.validatorIndex, subnetId) ∈ seen.syncMessageKeys ∨
        -- Or the clock is not in its slot.
        current = false := by
  rw [validateSyncCommitteeMessage_eq clock head found seats signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all

/-- Once its inputs are computed, a message is valid exactly when every check passes. -/
theorem validateSyncCommitteeMessage_eq_accept
    -- The clock gives `current`: whether it is in the slot of the message, up to the disparity.
    (clock : store.isCurrentSlot config message.slot currentTimeMs = .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the message names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The sync committee that signs in the slot of the message, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair message.slot = some committee)
    -- The check of the signature of the block root by `validator`, at the slot, gives `valid`.
    (signature : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE message.slot
      message.beaconBlockRoot validator.pubkey message.signature = .ok valid) :
    -- The message is accepted exactly when all the facts below hold.
    validateSyncCommitteeMessage config checks seen store altair message currentTimeMs subnetId =
        .ok accept ↔
      -- No valid message of its validator, slot and subnet was seen yet.
      (message.slot, message.validatorIndex, subnetId) ∉ seen.syncMessageKeys ∧
        -- The clock is in its slot.
        current = true ∧
        -- A seat of the public key of `validator` in `committee` is on the subnet.
        subnetId ∈ syncSubnetsOfPubkey committee validator.pubkey ∧
        -- The signature is valid.
        valid = true := by
  rw [validateSyncCommitteeMessage_eq clock head found seats signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all

/-- A message accepted on a subnet comes from a validator with a seat in that subnet.

The seat is in the sync committee that signs in the slot of the message. -/
theorem seat_of_validateSyncCommitteeMessage_accept
    (accepted : validateSyncCommitteeMessage config checks seen store altair message currentTimeMs
      subnetId = .ok .accept) :
    ∃ state validator committee, store.headState config = .ok state ∧
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      syncCommitteeAtSlot state altair message.slot = some committee ∧
      subnetId ∈ syncSubnetsOfPubkey committee validator.pubkey := by
  unfold validateSyncCommitteeMessage at accepted
  simp only [ignoreUnless_andThenM, rejectUnless_andThenM, bind, Except.bind, pure,
    Except.pure] at accepted
  repeat' split at accepted
  all_goals first
    | exact ⟨_, _, _, ‹_›, ‹_›, ‹_›,
        by simpa using ‹(syncSubnetsOfPubkey _ _).contains subnetId = true›⟩
    | simp at accepted

end Message

/-! ## Contributions -/

section Contribution

variable {signed : SignedContributionAndProof preset} {current selected signedByAggregator
  aggregate : Bool} {aggregator : Validator} {committee : SyncCommittee preset}
  {pubkeys : List BLSPubkey}

/-- A contribution whose bits valid ones for its slot, root and subcommittee cover is ignored. -/
theorem validateContributionAndProof_of_covered
    (covered : isNonStrictSuperset (seen.contributionBits
      (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
        signed.message.contribution.subcommitteeIndex))
      signed.message.contribution.aggregationBits.bits.toList = true) :
    validateContributionAndProof config checks seen store altair signed currentTimeMs =
      .ok (.ignore "already seen contribution for this data") := by
  simp [validateContributionAndProof, covered, pure, Except.pure]

/-- A valid contribution records its bits, so the same contribution is then ignored. -/
theorem validateContributionAndProof_recordContributionAndProof :
    validateContributionAndProof config checks (seen.recordContributionAndProof signed) store
        altair signed currentTimeMs =
      .ok (.ignore "already seen contribution for this data") :=
  validateContributionAndProof_of_covered (isNonStrictSuperset_of_mem
    (by simp [Seen.recordContributionAndProof, Seen.contributionBits]))

/-- Once its inputs are computed, the outcome of a contribution is its chain of checks, in order. -/
theorem validateContributionAndProof_eq
    -- The clock gives `current`: whether it is in the contribution slot, up to the disparity.
    (clock : store.isCurrentSlot config signed.message.contribution.slot currentTimeMs =
      .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The aggregator index names `aggregator` in `state`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The sync committee that signs in the contribution slot, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair signed.message.contribution.slot = some committee)
    -- The public keys of the subcommittee of the contribution are `pubkeys`, in committee order.
    (members : getSyncSubcommitteePubkeys committee
      signed.message.contribution.subcommitteeIndex = .ok pubkeys)
    -- The check of the selection proof of `aggregator` for the subcommittee gives `selected`.
    (selection : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF
      signed.message.contribution.slot
      (SyncAggregatorSelectionData.mk signed.message.contribution.slot
        signed.message.contribution.subcommitteeIndex)
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the message by `aggregator` gives `signedByAggregator`.
    (bySigner : isValidSyncSignature config checks state DOMAIN_CONTRIBUTION_AND_PROOF
      signed.message.contribution.slot signed.message aggregator.pubkey signed.signature =
        .ok signedByAggregator)
    -- The check of the aggregate signature of the members whose bit is set gives `aggregate`.
    (participants : isValidContributionSignature config checks state pubkeys
      signed.message.contribution = .ok aggregate) :
    -- The outcome is the chain of checks below, in order.
    validateContributionAndProof config checks seen store altair signed currentTimeMs =
      -- Ignore it if a valid contribution of its slot, root and subcommittee covers its bits.
      .ok ((ignoreUnless (!isNonStrictSuperset (seen.contributionBits
          (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
            signed.message.contribution.subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList)
          "already seen contribution for this data").andThen fun _ =>
        -- Ignore it if a valid one of its aggregator, slot and subcommittee was already seen.
        (ignoreUnless (!seen.syncContributionAggregatorKeys.contains
          (signed.message.contribution.slot, signed.message.aggregatorIndex,
            signed.message.contribution.subcommitteeIndex))
          "already seen contribution from this aggregator").andThen fun _ =>
        -- Ignore it unless the clock is in its slot.
        (ignoreUnless current "contribution is not for the current slot").andThen fun _ =>
        -- Reject it unless its subcommittee index is less than the count of sync subnets.
        (rejectUnless (signed.message.contribution.subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT)
          "subcommittee index out of range").andThen fun _ =>
        -- Reject it unless one of its bits at least is set.
        (rejectUnless (signed.message.contribution.aggregationBits.bits.toList.any id)
          "contribution has no participants").andThen fun _ =>
        -- Reject it unless its selection proof selects an aggregator.
        (rejectUnless (isSyncCommitteeAggregator preset signed.message.selectionProof)
          "validator is not selected as aggregator").andThen fun _ =>
        -- Reject it unless the public key of `aggregator` is in `pubkeys`.
        (rejectUnless (pubkeys.contains aggregator.pubkey)
          "aggregator is not a member of the committee").andThen fun _ =>
        -- Reject it unless the selection proof signature is valid.
        (rejectUnless selected "invalid selection proof signature").andThen fun _ =>
        -- Reject it unless the signature of the aggregator is valid.
        (rejectUnless signedByAggregator "invalid aggregator signature").andThen fun _ =>
        -- Reject it unless the aggregate signature is valid.
        rejectUnless aggregate "invalid aggregate signature") := by
  unfold validateContributionAndProof
  simp only [clock, head, found, seats, members, selection, bySigner, participants, bind,
    Except.bind,
    pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a contribution is ignored exactly in three cases. -/
theorem validateContributionAndProof_ignored
    -- The clock gives `current`: whether it is in the contribution slot, up to the disparity.
    (clock : store.isCurrentSlot config signed.message.contribution.slot currentTimeMs =
      .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The aggregator index names `aggregator` in `state`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The sync committee that signs in the contribution slot, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair signed.message.contribution.slot = some committee)
    -- The public keys of the subcommittee of the contribution are `pubkeys`, in committee order.
    (members : getSyncSubcommitteePubkeys committee
      signed.message.contribution.subcommitteeIndex = .ok pubkeys)
    -- The check of the selection proof of `aggregator` for the subcommittee gives `selected`.
    (selection : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF
      signed.message.contribution.slot
      (SyncAggregatorSelectionData.mk signed.message.contribution.slot
        signed.message.contribution.subcommitteeIndex)
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the message by `aggregator` gives `signedByAggregator`.
    (bySigner : isValidSyncSignature config checks state DOMAIN_CONTRIBUTION_AND_PROOF
      signed.message.contribution.slot signed.message aggregator.pubkey signed.signature =
        .ok signedByAggregator)
    -- The check of the aggregate signature of the members whose bit is set gives `aggregate`.
    (participants : isValidContributionSignature config checks state pubkeys
      signed.message.contribution = .ok aggregate) :
    -- The contribution is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateContributionAndProof config checks seen store altair signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid contribution of its slot, root and subcommittee covers its bits.
      isNonStrictSuperset (seen.contributionBits
          (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
            signed.message.contribution.subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList = true ∨
        -- Or a valid contribution of its aggregator, slot and subcommittee was already seen.
        (signed.message.contribution.slot, signed.message.aggregatorIndex,
          signed.message.contribution.subcommitteeIndex) ∈ seen.syncContributionAggregatorKeys ∨
        -- Or the clock is not in its slot.
        current = false := by
  rw [validateContributionAndProof_eq clock head found seats members selection
    bySigner participants]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all

/-- Once its inputs are computed, a contribution is valid exactly when every check passes. -/
theorem validateContributionAndProof_eq_accept
    -- The clock gives `current`: whether it is in the contribution slot, up to the disparity.
    (clock : store.isCurrentSlot config signed.message.contribution.slot currentTimeMs =
      .ok current)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The aggregator index names `aggregator` in `state`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The sync committee that signs in the contribution slot, held by `state`, is `committee`.
    (seats : syncCommitteeAtSlot state altair signed.message.contribution.slot = some committee)
    -- The public keys of the subcommittee of the contribution are `pubkeys`, in committee order.
    (members : getSyncSubcommitteePubkeys committee
      signed.message.contribution.subcommitteeIndex = .ok pubkeys)
    -- The check of the selection proof of `aggregator` for the subcommittee gives `selected`.
    (selection : isValidSyncSignature config checks state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF
      signed.message.contribution.slot
      (SyncAggregatorSelectionData.mk signed.message.contribution.slot
        signed.message.contribution.subcommitteeIndex)
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the message by `aggregator` gives `signedByAggregator`.
    (bySigner : isValidSyncSignature config checks state DOMAIN_CONTRIBUTION_AND_PROOF
      signed.message.contribution.slot signed.message aggregator.pubkey signed.signature =
        .ok signedByAggregator)
    -- The check of the aggregate signature of the members whose bit is set gives `aggregate`.
    (participants : isValidContributionSignature config checks state pubkeys
      signed.message.contribution = .ok aggregate) :
    -- The contribution is accepted exactly when all the facts below hold.
    validateContributionAndProof config checks seen store altair signed currentTimeMs =
        .ok accept ↔
      -- No valid contribution of its slot, root and subcommittee covers its bits.
      isNonStrictSuperset (seen.contributionBits
          (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
            signed.message.contribution.subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList = false ∧
        -- No valid contribution of its aggregator, slot and subcommittee was seen yet.
        (signed.message.contribution.slot, signed.message.aggregatorIndex,
          signed.message.contribution.subcommitteeIndex) ∉ seen.syncContributionAggregatorKeys ∧
        -- The clock is in its slot.
        current = true ∧
        -- Its subcommittee index is less than the count of sync subnets.
        signed.message.contribution.subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT ∧
        -- One of its bits at least is set.
        signed.message.contribution.aggregationBits.bits.toList.any id = true ∧
        -- Its selection proof selects an aggregator.
        isSyncCommitteeAggregator preset signed.message.selectionProof = true ∧
        -- The public key of `aggregator` is in `pubkeys`.
        aggregator.pubkey ∈ pubkeys ∧
        -- The selection proof signature is valid.
        selected = true ∧
        -- The signature of the aggregator is valid.
        signedByAggregator = true ∧
        -- The aggregate signature is valid.
        aggregate = true := by
  rw [validateContributionAndProof_eq clock head found seats members selection
    bySigner participants]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [UInt64.lt_iff_toNat_lt]
  all_goals omega

end Contribution

end EthLib.Consensus
