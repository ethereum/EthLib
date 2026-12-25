module

public import EthLib.Consensus.BeaconApi.Preparation
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.BuilderApi.Registration
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.HonestProposer

/-!
# Proofs: what a node keeps from duty requests and which validators count toward custody

A fee recipient holds from the epoch of its request through two more epochs, unless replaced.

A node drops exactly the registrations of unknown or exited validators.

A sync selection answer matches its request exactly when it pairs with it in order.

A duty subscription meets the gossip count check on a state reached from a shared ancestor.

Gossip computes its subnet, and on the duty state the subnets of a sync duty subscription.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork}

namespace PreparationStore

/-- The entry of an index after one insertion: the new one for its own index, else the old one. -/
theorem find?_insert (store : PreparationStore) (epoch : Epoch) (entry : ProposerPreparation)
    (index : ValidatorIndex) :
    (store.insert epoch entry).entries.find? (·.1.validatorIndex = index) =
      if entry.validatorIndex = index then some (entry, epoch)
      else store.entries.find? (·.1.validatorIndex = index) := by
  unfold insert
  by_cases same : entry.validatorIndex = index
  · simp [same]
  · simp only [List.find?_cons, same, decide_false]
    rw [List.find?_filter]
    congr 1
    funext pair
    by_cases hit : pair.1.validatorIndex = index
    · simp [hit]
      exact fun h => same h.symm
    · simp [hit]

/-- The entry of an index after a request: the last for it in the request, else the old one. -/
theorem find?_prepare (store : PreparationStore) (epoch : Epoch)
    (request : List ProposerPreparation) (index : ValidatorIndex) :
    (store.prepare epoch request).entries.find? (·.1.validatorIndex = index) =
      match request.reverse.find? (·.validatorIndex = index) with
      | some entry => some (entry, epoch)
      | none => store.entries.find? (·.1.validatorIndex = index) := by
  induction request generalizing store with
  | nil => simp [prepare]
  | cons head rest ih =>
    simp only [prepare, List.foldl_cons] at ih ⊢
    rw [ih, List.reverse_cons, List.find?_append, find?_insert]
    cases found : rest.reverse.find? (·.validatorIndex = index) with
    | some entry => simp
    | none => by_cases same : head.validatorIndex = index <;> simp [same]

/-- The fee recipient of an index after a request at an epoch. -/
theorem feeRecipient?_prepare (store : PreparationStore) (epoch : Epoch)
    (request : List ProposerPreparation) (index : ValidatorIndex) (current : Epoch) :
    -- After the request, the store answers the index at the epoch `current` as below.
    (store.prepare epoch request).feeRecipient? index current =
      match request.reverse.find? (·.validatorIndex = index) with
      -- The last entry of the request for the index holds from `epoch` through two more epochs.
      | some entry =>
        if epoch.toNat ≤ current.toNat ∧ current.toNat ≤ epoch.toNat + preparationEpochs then
          some entry.feeRecipient
        else none
      -- When the request does not name the index, the store answers as before.
      | none => store.feeRecipient? index current := by
  unfold feeRecipient?
  rw [find?_prepare]
  cases request.reverse.find? (·.validatorIndex = index) with
  | some entry =>
    by_cases holds :
        epoch.toNat ≤ current.toNat ∧ current.toNat ≤ epoch.toNat + preparationEpochs <;>
      simp [holds]
  | none => rfl

end PreparationStore

/-- A node drops a registration exactly when its key is unknown or its validator exited. -/
theorem notMem_registrationsToForward_iff {state : BeaconState preset fork}
    {registrations : List SignedValidatorRegistrationV1} {signed : SignedValidatorRegistrationV1}
    -- The registration is one of those that the node receives.
    (mem : signed ∈ registrations) :
    -- The node does not forward it exactly when one of the cases below holds, as the source asks.
    signed ∉ registrationsToForward state registrations ↔
      -- No validator of the state has the key of the registration.
      BuilderApi.validatorOfPubkey? state signed.message.pubkey = none ∨
        -- Or the first validator of the state with that key is `validator`.
        ∃ validator, BuilderApi.validatorOfPubkey? state signed.message.pubkey = some validator ∧
          -- Its activation epoch is at most the current epoch.
          validator.activationEpoch ≤ getCurrentEpoch state ∧
            -- Its exit epoch is at most the current epoch, so it exited.
            validator.exitEpoch ≤ getCurrentEpoch state := by
  simp only [registrationsToForward, List.mem_filter, mem, true_and]
  unfold BuilderApi.checkRegistrationState
  cases found : BuilderApi.validatorOfPubkey? state signed.message.pubkey with
  | none => simp [throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | some validator =>
    simp only [BuilderApi.isEligibleForRegistration, isActiveValidator,
      BuilderApi.isPendingForRegistration]
    by_cases pending : getCurrentEpoch state < validator.activationEpoch <;>
      by_cases active : getCurrentEpoch state < validator.exitEpoch <;>
      simp [pending, active, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Except.isOk, Except.toBool, pure, Except.pure, ← UInt64.not_lt]

/-- A builder on the same state refuses a registration that the node drops, with a state error. -/
theorem processRegistration_of_notMem_registrationsToForward {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork} {registry : BuilderApi.Registry}
    {registrations : List SignedValidatorRegistrationV1} {signed : SignedValidatorRegistrationV1}
    {now : UInt64} (mem : signed ∈ registrations)
    (dropped : signed ∉ registrationsToForward state registrations) :
    ∃ error, BuilderApi.checkRegistrationState state signed.message.pubkey = .error error ∧
      BuilderApi.processRegistration config checks state registry signed now = .error error := by
  simp only [registrationsToForward, List.mem_filter, mem, true_and] at dropped
  cases checked : BuilderApi.checkRegistrationState state signed.message.pubkey with
  | error error =>
    exact ⟨error, rfl, BuilderApi.processRegistration_of_checkRegistrationState checked⟩
  | ok validator => simp [checked, Except.isOk, Except.toBool] at dropped

/-- From Altair: an answer matches a sync selection request exactly when it pairs with it in order.

Each pair has the same validator, slot and subcommittee. -/
theorem syncSelectionsAnswerMatches_iff {request answer : List SyncCommitteeSelection} :
    syncSelectionsAnswerMatches request answer = true ↔
      request.length = answer.length ∧
        ∀ (index : Nat) (inRequest : index < request.length) (inAnswer : index < answer.length),
          request[index].validatorIndex = answer[index].validatorIndex ∧
            request[index].slot = answer[index].slot ∧
            request[index].subcommitteeIndex = answer[index].subcommitteeIndex := by
  induction request generalizing answer with
  | nil => cases answer <;> simp [syncSelectionsAnswerMatches]
  | cons asked rest ih =>
    cases answer with
    | nil => simp [syncSelectionsAnswerMatches]
    | cons given others =>
      have step := ih (answer := others)
      simp only [syncSelectionsAnswerMatches, List.length_cons, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff] at step ⊢
      constructor
      · rintro ⟨same, ⟨⟨index, slot⟩, subcommittee⟩, rest⟩
        refine ⟨same, ?_⟩
        intro position inRequest inAnswer
        cases position with
        | zero => exact ⟨index, slot, subcommittee⟩
        | succ position =>
          exact (step.mp ⟨same, rest⟩).2 position (by simpa using inRequest)
            (by simpa using inAnswer)
      · rintro ⟨same, all⟩
        obtain ⟨index, slot, subcommittee⟩ := all 0 (by simp) (by simp)
        have tail := step.mpr ⟨same, fun position inRequest inAnswer =>
          all (position + 1) (by simpa using inRequest) (by simpa using inAnswer)⟩
        exact ⟨same, ⟨⟨index, slot⟩, subcommittee⟩, tail.2⟩

/-- An attester duty has the committee count per slot of a related state at the duty slot epoch.

That state is any state that chain steps reach from an ancestor of the duty state.

Validator activity for the duty epoch must already be fixed at that ancestor.

Neither chain may cross into PQ, whose upgrade changes the registry and the rule of the count. -/
theorem AttesterDuty.committeesAtSlot_eq_of_chainSteps
    -- The configuration `config`, the checks `checks` and the ancestor `shared`.
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    -- The duty state `dutyState` and the other state `headState`, at their forks.
    {dutyFork headFork : Fork} {dutyState : BeaconState preset dutyFork}
    {headState : BeaconState preset headFork}
    -- The epoch `epoch`, the requested indices `requested`, the answer `duties` and `duty`.
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties config dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `headState`.
    (toHead : Relation.ReflTransGen (ChainStep config checks) shared ⟨headFork, headState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- The chain to `dutyState` does not cross into PQ.
    (dutyWithin : PqUncrossed shared.fork dutyFork)
    -- The chain to `headState` does not cross into PQ.
    (headWithin : PqUncrossed shared.fork headFork) :
    -- The count of the duty is that of `headState` at the epoch of the duty slot.
    duty.committeesAtSlot =
      getCommitteeCountPerSlot config headState (computeEpochAtSlot preset duty.slot) := by
  obtain ⟨slotEpoch, dutyCount, -⟩ := attesterDuties_epoch dutyRead listed
  -- The duty state and `headState` give the same count, since activity is fixed at `shared`.
  rw [slotEpoch,
    getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toHead dutyWithin headWithin, dutyCount]

/-- On a related state, a duty subscription meets the gossip count check and its subnet result.

That state is any state that chain steps reach from an ancestor of the duty state.

Gossip reads its head state, so the theorem applies to gossip when that head is such a state.

It also applies when gossip reads the count at the fork of the epoch of the duty slot.

Neither chain may cross into PQ. -/
theorem BeaconCommitteeSubscription.subnet_of_attesterDuties
    -- The configuration `config`, the checks `checks` and the ancestor `shared`.
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    -- The duty state `dutyState` and the other state `headState`, at their forks.
    {dutyFork headFork : Fork} {dutyState : BeaconState preset dutyFork}
    {headState : BeaconState preset headFork}
    -- The epoch `epoch`, the requested indices `requested`, the answer `duties` and `duty`.
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    -- The duty `duty`, and whether its subscription aggregates, `isAggregator`.
    {duty : AttesterDuty} {isAggregator : Bool}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties config dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `headState`.
    (toHead : Relation.ReflTransGen (ChainStep config checks) shared ⟨headFork, headState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- The chain to `dutyState` does not cross into PQ.
    (dutyWithin : PqUncrossed shared.fork dutyFork)
    -- The chain to `headState` does not cross into PQ.
    (headWithin : PqUncrossed shared.fork headFork) :
    -- The index is below the head-state count at the slot epoch, which gossip requires as target.
    duty.committeeIndex <
        getCommitteeCountPerSlot config headState (computeEpochAtSlot preset duty.slot) ∧
      -- The subscription built from `duty` has the subnet result of gossip on `headState`.
      ({ validatorIndex := duty.validatorIndex
         committeeIndex := duty.committeeIndex
         committeesAtSlot := duty.committeesAtSlot
         slot := duty.slot
         isAggregator } : BeaconCommitteeSubscription).subnet preset config =
        computeSubnetForAttestation preset config
          (config.consensusForkAtEpoch (computeEpochAtSlot preset duty.slot))
          (getCommitteeCountPerSlot config headState (computeEpochAtSlot preset duty.slot))
          duty.slot duty.committeeIndex := by
  rw [← AttesterDuty.committeesAtSlot_eq_of_chainSteps dutyRead listed toDuty toHead fixed
    dutyWithin headWithin]
  exact ⟨(attesterDuties_epoch dutyRead listed).2.2, rfl⟩

/-- The custody requirement applies the validator rule to the subscribers, each once. -/
theorem subscriptionsCustodyRequirement_eq (config : Config) (state : BeaconState preset fork)
    -- The subscriptions and a list of validator indices.
    {subscriptions : List BeaconCommitteeSubscription} {indices : List ValidatorIndex}
    -- The list of indices has no repeats.
    (distinct : indices.Nodup)
    -- It names exactly the validators that subscribed.
    (same : ∀ i, i ∈ subscriptions.map (·.validatorIndex) ↔ i ∈ indices) :
    -- The requirement from the subscriptions is read from that list.
    subscriptionsCustodyRequirement config state subscriptions =
      match indices with
      -- A node without subscriptions keeps the ordinary requirement.
      | [] => .ok config.CUSTODY_REQUIREMENT
      -- Otherwise the validator rule applies, even if every index is outside the registry.
      | _ :: _ => getValidatorsCustodyRequirement config state indices := by
  -- Both lists contain each subscribing validator once, possibly in different orders.
  have perm : (subscribedValidators subscriptions).Perm indices := by
    refine (List.perm_ext_iff_of_nodup (Base.nodup_eraseDups _) distinct).mpr ?_
    simpa only [List.mem_eraseDups] using same
  unfold subscriptionsCustodyRequirement
  generalize subscribedValidators subscriptions = attached at perm ⊢
  cases attached with
  | nil => rw [← perm.nil_eq]
  | cons i rest =>
    cases indices with
    | nil => cases perm.eq_nil
    | cons j tail => exact getValidatorsCustodyRequirement_perm config state perm

/-- The same set of subscribing validators gives the same custody count or the same error. -/
theorem subscriptionsCustodyRequirement_congr (config : Config) (state : BeaconState preset fork)
    -- Two lists of subscriptions.
    {first second : List BeaconCommitteeSubscription}
    -- A validator subscribed in the first list exactly when it subscribed in the second.
    (same : ∀ i, i ∈ first.map (·.validatorIndex) ↔ i ∈ second.map (·.validatorIndex)) :
    -- Both give the same count, or the same error.
    subscriptionsCustodyRequirement config state first =
      subscriptionsCustodyRequirement config state second := by
  -- Use the validators of the second list, each once, for both calculations.
  have distinct := Base.nodup_eraseDups (second.map (·.validatorIndex))
  rw [subscriptionsCustodyRequirement_eq config state distinct (fun i =>
    (same i).trans List.mem_eraseDups.symm),
    subscriptionsCustodyRequirement_eq config state distinct (fun _ => List.mem_eraseDups.symm)]

/-- The subnets of the seats of a key, each once, are the gossip subnets of the key, sorted. -/
private theorem eraseDups_syncSeats (committee : SyncCommittee preset) (pubkey : BLSPubkey) :
    ((syncSeats committee pubkey).map fun seat => syncSubnetOfSeat preset seat.toNat).eraseDups =
      (syncSubnetsOfPubkey committee pubkey).mergeSort (· ≤ ·) := by
  -- The entries of the committee that hold the key, each with its position.
  generalize entriesDef : (committee.pubkeys.toList.zipIdx).filter (·.1 == pubkey) = entries
  -- Each position is below the committee size, and so below `2^64`.
  have small : ∀ entry ∈ entries, entry.2 < preset.SYNC_COMMITTEE_SIZE.toNat := by
    rintro ⟨key, position⟩ inside
    rw [← entriesDef] at inside
    have := (List.mem_zipIdx' (List.mem_filter.mp inside).1).1
    simpa using this
  have bounded : preset.SYNC_COMMITTEE_SIZE.toNat < 2 ^ 64 := preset.SYNC_COMMITTEE_SIZE.toNat_lt
  -- Read back as a number, the seat of a position is that position.
  have seats : (syncSeats committee pubkey).map (fun seat => syncSubnetOfSeat preset seat.toNat) =
      entries.map fun entry => syncSubnetOfSeat preset entry.2 := by
    rw [syncSeats, entriesDef, List.map_map]
    refine List.map_congr_left fun entry inside => ?_
    have := small entry inside
    simp only [Function.comp_apply, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans this bounded)]
  -- Gossip takes the subnets of the same positions, in the same order.
  have gossip : syncSubnetsOfPubkey committee pubkey =
      (entries.map fun entry => syncSubnetOfSeat preset entry.2).eraseDups := by
    rw [syncSubnetsOfPubkey, ← entriesDef, ← List.filterMap_eq_map, List.filterMap_filter]
    congr 2
    funext ⟨key, position⟩
    by_cases same : key = pubkey <;> simp [same]
  -- The positions increase, so their subnets do not decrease.
  have sorted : (entries.map fun entry => syncSubnetOfSeat preset entry.2).Pairwise (· ≤ ·) := by
    have increasing : (committee.pubkeys.toList.zipIdx).Pairwise (·.2 < ·.2) := by
      have := List.pairwise_lt_range' (s := 0) (n := committee.pubkeys.toList.length)
      rw [← List.zipIdx_map_snd] at this
      exact List.pairwise_map.mp this
    rw [← entriesDef] at small ⊢
    refine List.pairwise_map.mpr ((increasing.sublist List.filter_sublist).imp_of_mem
      fun {a b} inA inB lt => ?_)
    have a_small := Nat.lt_trans (small a inA) bounded
    have b_small := Nat.lt_trans (small b inB) bounded
    rw [UInt64.le_iff_toNat_le]
    simp only [syncSubnetOfSeat, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a_small),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b_small)]
    exact Nat.div_le_div_right (Nat.le_of_lt lt)
  rw [seats, gossip, List.mergeSort_of_pairwise]
  exact List.Pairwise.sublist (Base.eraseDupsBy_sublist _ _) (by simpa using sorted)

/-- A subscription built from a sync duty gives the sync subnets that gossip computes. -/
theorem SyncCommitteeSubscription.subnetsAt_of_syncDuties {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The epoch `epoch`, the requested indices `requested`, the answer `duties` and `duty`.
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List SyncDuty} {duty : SyncDuty}
    -- The Beacon API returns `duties` for `epoch` on `state`.
    (dutyRead : syncDuties state altair epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- The epoch `now` is before the end epoch `untilEpoch` of the subscription.
    {untilEpoch now : Epoch} (active : now < untilEpoch)
    -- The slot `slot` has a next slot below `2^64`.
    {slot : Slot} (fits : slot.toNat + 1 < 2 ^ 64)
    -- That next slot lies in the sync committee period of `epoch`.
    (period : computeSyncCommitteePeriodAtSlot preset (slot + 1) =
      computeSyncCommitteePeriod preset epoch) :
    -- Gossip computes some subnets `subnets` for the validator of the duty at `slot`.
    ∃ subnets, computeSubnetsForSyncCommittee state altair slot duty.validatorIndex =
        .ok subnets ∧
      -- The subscription built from `duty` gives the same list at `now`, in the same order.
      ({ validatorIndex := duty.validatorIndex
         syncCommitteeIndices := duty.validatorSyncCommitteeIndices
         untilEpoch } : SyncCommitteeSubscription).subnetsAt preset now = .ok subnets := by
  obtain ⟨committee, validator, committeeOk, validatorOk, -, seated, -⟩ :=
    syncDuties_seats_eq_syncSeats dutyRead listed
  -- The committee of the duty epoch signs in the slot.
  have signs : syncCommitteeAtSlot state altair slot = some committee := by
    unfold syncCommitteeOf at committeeOk
    split at committeeOk
    · rename_i found
      cases committeeOk
      simp [syncCommitteeAtSlot, Uint64.addChecked_of_lt (b := 1) (by simpa using fits),
        Except.toOption, period, found]
    · simp at committeeOk
  refine ⟨_, computeSubnetsForSyncCommittee_of_seat signs validatorOk, ?_⟩
  -- No seat is outside the committee.
  have inside : (syncSeats committee validator.pubkey).any
      (preset.SYNC_COMMITTEE_SIZE ≤ ·) = false := by
    rw [List.any_eq_false]
    intro seat mem
    simp only [syncSeats, List.mem_map, List.mem_filter] at mem
    obtain ⟨⟨key, position⟩, ⟨within, -⟩, rfl⟩ := mem
    have below := (List.mem_zipIdx' within).1
    simp only [Vector.length_toList] at below
    have := preset.SYNC_COMMITTEE_SIZE.toNat_lt
    simp only [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', decide_eq_true_eq]
    omega
  -- The end epoch is not reached, and the seats give the sorted subnets of the key.
  simp only [SyncCommitteeSubscription.subnetsAt, seated, inside, Bool.false_eq_true, ↓reduceIte,
    UInt64.not_le.mpr active, eraseDups_syncSeats]

end EthLib.Consensus.BeaconApi
