module

public import EthLib.Consensus.Gossip.SyncCommittee
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Gossip.SyncCommittee
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: an honest sync committee message passes gossip under another head state

Runs from a state that holds the signing committee keep its keys until one slot after the duty.

Gossip uses the scheduled fork version even when the head is still on an earlier fork.

When the duty state reads that version, only novelty and time remain to check.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A run that ends at most one slot after a slot keeps the keys of the committee of the slot. -/
theorem Run.syncCommitteeAtSlot_map_pubkeys {common later : ForkedBeaconState preset}
    -- A run from `common` to `later`.
    (run : Run config checks common later)
    -- Both states are at Altair or later.
    {commonAltair : .altair ≤ common.fork} {altair : .altair ≤ later.fork} {slot : Slot}
    {committee : SyncCommittee preset}
    -- The state `common` holds the committee `committee` that signs in the slot.
    (held : syncCommitteeAtSlot common.state commonAltair slot = some committee)
    -- The state `later` is at most one slot after the slot.
    (atMostOneSlotAfter : later.state.slot.toNat ≤ slot.toNat + 1) :
    -- The state `later` holds a committee for the slot, with the same keys.
    (syncCommitteeAtSlot later.state altair slot).map (·.pubkeys) = some committee.pubkeys := by
  suffices ∃ kept, syncCommitteeAtSlot later.state altair slot = some kept ∧
      kept.pubkeys = committee.pubkeys by
    obtain ⟨kept, keptHeld, sameKeys⟩ := this
    simp only [keptHeld, Option.map_some, sameKeys]
  unfold syncCommitteeAtSlot at held ⊢
  cases next : addChecked slot 1 with
  | error => simp [next, Except.toOption] at held
  | ok nextSlot =>
    simp only [next, Except.toOption, Option.bind_eq_bind, Option.bind_some] at held ⊢
    have positive : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
      Nat.max_eq_right (Nat.pos_of_ne_zero fun zero =>
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero (UInt64.toNat_inj.mp zero))
    -- The period only grows along the run, up to the period of the slot after the slot.
    have low := Nat.div_le_div_right (c := preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps))
    have high : later.state.slot.toNat ≤ nextSlot.toNat := by
      rw [(addChecked_ok_iff.mp next).2]
      exact atMostOneSlotAfter
    have highPeriod := Nat.div_le_div_right
      (c := preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
      (Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) high)
    have sameCurrent := run.currentSyncCommittee_eq_of_same_period (altair := altair)
      (altair' := commonAltair)
    have sameNext := run.nextSyncCommittee_eq_of_same_period (altair := altair)
      (altair' := commonAltair)
    have rotated := run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero (altair := altair) (altair' := commonAltair)
    rw [positive] at sameCurrent sameNext rotated
    simp only [syncCommitteeOfPeriod, computeSyncCommitteePeriodAtSlot,
      computeSyncCommitteePeriod, computeEpochAtSlot, getCurrentEpoch, ← UInt64.toNat_inj,
      UInt64.toNat_div] at held low sameCurrent sameNext rotated ⊢
    -- Let `q` be the period of `later`, `p` that of `common` and `t` that of the committee.
    generalize later.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = q at *
    generalize common.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = p at *
    generalize nextSlot.toNat / preset.SLOTS_PER_EPOCH.toNat /
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = t at *
    by_cases now : t = p
    · -- The committee is the current one of `common`, and `later` is in the same period.
      rw [ite_eq_left now, Option.some.injEq] at held
      subst held
      exact ⟨_, ite_eq_left (by omega), Vector.toList_inj.mp (sameCurrent (by omega))⟩
    · rw [ite_eq_right now] at held
      by_cases ahead : t = p + 1
      · rw [ite_eq_left ahead, Option.some.injEq] at held
        subst held
        by_cases inside : q = p
        · -- The committee is still the next one of `later`.
          exact ⟨_, by rw [ite_eq_right (by omega), ite_eq_left (by omega)],
            Vector.toList_inj.mp (sameNext inside)⟩
        · -- The period of the committee has started, so it is the current one of `later`.
          exact ⟨_, ite_eq_left (by omega), Vector.toList_inj.mp (rotated (by omega))⟩
      · simp [ahead] at held

/-- A run that ends at most one slot after a slot keeps the sync subnets of a validator in it. -/
theorem Run.computeSubnetsForSyncCommittee_eq {common later : ForkedBeaconState preset}
    -- A run from `common` to `later`.
    (run : Run config checks common later)
    -- Both states are at Altair or later.
    {commonAltair : .altair ≤ common.fork} {altair : .altair ≤ later.fork} {slot : Slot}
    {index : ValidatorIndex} {validator : Validator}
    -- The validator is in the registry of `common`.
    (found : getValidator common.state index = .ok validator)
    -- The state `common` holds the committee that signs in the slot.
    (known : (syncCommitteeAtSlot common.state commonAltair slot).isSome)
    -- The state `later` is at most one slot after the slot.
    (atMostOneSlotAfter : later.state.slot.toNat ≤ slot.toNat + 1) :
    -- Both states give the validator the same subnets for the slot.
    computeSubnetsForSyncCommittee later.state altair slot index =
      computeSubnetsForSyncCommittee common.state commonAltair slot index := by
  obtain ⟨committee, held⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨kept, keptHeld, same⟩ := Option.map_eq_some_iff.mp
    (run.syncCommitteeAtSlot_map_pubkeys (altair := altair) held atMostOneSlotAfter)
  obtain ⟨after, afterFound, key⟩ :=
    map_ok_iff.mp (getValidator_pubkey_of_chainSteps run.chainSteps found)
  rw [computeSubnetsForSyncCommittee_of_seat held found,
    computeSubnetsForSyncCommittee_of_seat keptHeld afterFound]
  simp only [syncSubnetsOfPubkey, same, key]

/-- Two states that keep the signing context of one state give an object one signature. -/
theorem SigningContextKept.signAtEpoch_eq {α : Type} [SszType α]
    {common one other : BeaconState preset fork}
    -- Both states keep the signing context of `common`.
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    (domainType : DomainType) (epoch : Epoch) (object : α) (key : Signatures.SecretKey) :
    -- The signature of the object at the epoch is the same in both states.
    signAtEpoch config other domainType epoch object key =
      signAtEpoch config one domainType epoch object key :=
  signAtEpoch_eq_of_versionAt (by rw [toOther.forkVersions, toOne.forkVersions])
    (toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm)

/-- Gossip accepts an honest sync message under another head state iff it is new and timely. -/
theorem validateSyncCommitteeMessage_eq_accept_of_getSyncCommitteeMessage_of_runs
    {seen : Seen} {store : Store preset fork}
    {commonFork dutyFork : Fork}
    -- The common state already has sync committees.
    {commonAltair : .altair ≤ commonFork}
    -- The duty and the head can be on different forks from Altair on.
    {dutyAltair : .altair ≤ dutyFork} {altair : .altair ≤ fork}
    {common : BeaconState preset commonFork} {duty : BeaconState preset dutyFork}
    {head : BeaconState preset fork} {blockRoot : Root} {index : ValidatorIndex}
    {validator : Validator} {key : Signatures.SecretKey} {message : SyncCommitteeMessage}
    {subnets : List UInt64} {subnetId currentTimeMs : UInt64} {current : Bool}
    -- A run leads from `common` to the state of the duty.
    (toDuty : Run config checks ⟨commonFork, common⟩ ⟨dutyFork, duty⟩)
    -- Another leads from `common` to the head state.
    (toHead : Run config checks ⟨commonFork, common⟩ ⟨fork, head⟩)
    -- The duty state reads the scheduled fork version for its slot.
    (version : duty.forkVersions.versionAt (getCurrentEpoch duty) =
      config.computeForkVersion (getCurrentEpoch duty))
    -- The state `common` holds the committee that signs in the slot of the duty.
    (known : (syncCommitteeAtSlot common commonAltair duty.slot).isSome)
    -- The validator is in the registry of `common`.
    (found : getValidator common index = .ok validator)
    -- Its public key is that of its secret key.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The validator makes the message under the state of its duty.
    (made : getSyncCommitteeMessage config duty blockRoot index key = .ok message)
    -- Under that state, the validator has the subnets `subnets` for the slot.
    (subnetsRead : computeSubnetsForSyncCommittee duty dutyAltair duty.slot index = .ok subnets)
    -- It sends the message on one of them.
    (onSubnet : subnetId ∈ subnets)
    -- The state after the head of the receiver is `head`.
    (headRead : store.headState config = .ok head)
    -- That state is at most one slot after the message.
    (atMostOneSlotAfter : head.slot.toNat ≤ duty.slot.toNat + 1)
    -- The clock gives `current`: whether it is in the slot, up to the disparity.
    (clock : store.isCurrentSlot config duty.slot currentTimeMs = .ok current) :
    -- The topic accepts the message exactly when the checks below pass.
    validateSyncCommitteeMessage config .bls seen store altair message currentTimeMs subnetId =
        .ok .accept ↔
      -- No valid message of the validator for the slot and the subnet was seen yet.
      (duty.slot, index, subnetId) ∉ seen.syncMessageKeys ∧
        -- The clock is in the slot.
        current = true := by
  obtain ⟨committee, held⟩ := Option.isSome_iff_exists.mp known
  -- The subnets of the duty are those of the seats of the key in the committee.
  have dutySubnets := toDuty.computeSubnetsForSyncCommittee_eq (commonAltair := commonAltair)
    (altair := dutyAltair) found known (Nat.le_succ _)
  rw [subnetsRead, computeSubnetsForSyncCommittee_of_seat held found, Except.ok.injEq]
    at dutySubnets
  rw [dutySubnets, List.mem_mergeSort] at onSubnet
  -- The head state holds the committee and the validator with the same keys.
  obtain ⟨kept, keptHeld, sameKeys⟩ := Option.map_eq_some_iff.mp
    (toHead.syncCommitteeAtSlot_map_pubkeys (commonAltair := commonAltair) (altair := altair)
      held atMostOneSlotAfter)
  obtain ⟨member, memberFound, memberKey⟩ :=
    map_ok_iff.mp (getValidator_pubkey_of_chainSteps toHead.chainSteps found)
  have seated : subnetId ∈ syncSubnetsOfPubkey kept member.pubkey := by
    simpa only [syncSubnetsOfPubkey, sameKeys, memberKey] using onSubnet
  -- The message names the slot, the root and the validator, and its signature holds under `head`.
  unfold getSyncCommitteeMessage at made
  obtain ⟨signature, signs, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  obtain ⟨sameSlot, sameRoot, sameIndex, sameSignature⟩ : message.slot = duty.slot ∧
      message.beaconBlockRoot = blockRoot ∧ message.validatorIndex = index ∧
      message.signature = signature := by
    subst made
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- Upgrades preserve the genesis validators root even when the fork versions change.
  have chain : head.genesisValidatorsRoot = duty.genesisValidatorsRoot :=
    (genesisValidatorsRoot_chainSteps toHead.chainSteps).trans
      (genesisValidatorsRoot_chainSteps toDuty.chainSteps).symm
  have valid : isValidSyncSignature config .bls head DOMAIN_SYNC_COMMITTEE message.slot
      message.beaconBlockRoot member.pubkey message.signature = .ok true := by
    rw [sameSlot, sameRoot, sameSignature, memberKey, keyed,
      isValidSyncSignature_eq_of_versionAt (slot := duty.slot) version chain]
    exact isValidSignatureAtEpoch_of_signAtEpoch signs
  rw [← sameSlot] at clock keptHeld
  rw [← sameIndex] at memberFound
  rw [validateSyncCommitteeMessage_eq_accept clock headRead
    (getValidator_eq_ok_iff.mp memberFound) keptHeld valid]
  simp only [sameSlot, sameIndex, seated, and_true]

end EthLib.Consensus
