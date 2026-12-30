module

public import EthLib.Consensus.BeaconApi.Preparation
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.BuilderApi.Registration
public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Gossip.Attestation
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

Validator activity for the duty epoch must already be fixed at that ancestor. -/
theorem AttesterDuty.committeesAtSlot_eq_of_chainSteps
    -- The configuration `config`, the checks `checks` and the ancestor `shared`.
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    -- The duty state `dutyState` and the other state `gossipState`, at their forks.
    {dutyFork gossipFork : Fork} {dutyState : BeaconState preset dutyFork}
    {gossipState : BeaconState preset gossipFork}
    -- The epoch `epoch`, the requested indices `requested`, the answer `duties` and `duty`.
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `gossipState`.
    (toGossip :
      Relation.ReflTransGen (ChainStep config checks) shared ⟨gossipFork, gossipState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state) :
    -- The count of the duty is that of `gossipState` at the epoch of the duty slot.
    duty.committeesAtSlot =
      getCommitteeCountPerSlot gossipState (computeEpochAtSlot preset duty.slot) := by
  obtain ⟨slotEpoch, dutyCount, -⟩ := attesterDuties_epoch dutyRead listed
  -- The duty state and `gossipState` give the same count, since activity is fixed at `shared`.
  rw [slotEpoch, getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toGossip, dutyCount]

/-- On a related state, a duty subscription meets the gossip count check and its subnet result.

That state is any state that chain steps reach from an ancestor of the duty state.

Gossip reads the voted block's state, advanced to the target epoch if needed.

No single theorem derives those chain steps from a store. -/
theorem BeaconCommitteeSubscription.subnet_of_attesterDuties
    -- The configuration `config`, the checks `checks` and the ancestor `shared`.
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    -- The duty state `dutyState` and the other state `gossipState`, at their forks.
    {dutyFork gossipFork : Fork} {dutyState : BeaconState preset dutyFork}
    {gossipState : BeaconState preset gossipFork}
    -- The epoch `epoch`, the requested indices `requested`, the answer `duties` and `duty`.
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    -- The duty `duty`, and whether its subscription aggregates, `isAggregator`.
    {duty : AttesterDuty} {isAggregator : Bool}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `gossipState`.
    (toGossip :
      Relation.ReflTransGen (ChainStep config checks) shared ⟨gossipFork, gossipState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state) :
    -- The index is below the committee count of the other state at the slot epoch.
    duty.committeeIndex <
        getCommitteeCountPerSlot gossipState (computeEpochAtSlot preset duty.slot) ∧
      -- The subscription built from `duty` has the subnet result of gossip on `gossipState`.
      ({ validatorIndex := duty.validatorIndex
         committeeIndex := duty.committeeIndex
         committeesAtSlot := duty.committeesAtSlot
         slot := duty.slot
         isAggregator } : BeaconCommitteeSubscription).subnet preset config =
        computeSubnetForAttestation preset config
          (getCommitteeCountPerSlot gossipState (computeEpochAtSlot preset duty.slot)) duty.slot
          duty.committeeIndex := by
  rw [← AttesterDuty.committeesAtSlot_eq_of_chainSteps dutyRead listed toDuty toGossip fixed]
  exact ⟨(attesterDuties_epoch dutyRead listed).2.2, rfl⟩

/-! ## Selecting attestation aggregators -/

/-- A duty aggregates exactly when the first selection for its validator and slot says so. -/
theorem mem_aggregatingDuties_iff {duties : List AttesterDuty}
    {selections : List BeaconCommitteeSelection} {duty : AttesterDuty} :
    -- The duty survives the selection.
    duty ∈ aggregatingDuties duties selections ↔
      -- The client has the duty.
      duty ∈ duties ∧
      -- Split the answer around the selection that decides this duty.
      ∃ earlier selection later, selections = earlier ++ selection :: later ∧
        -- No earlier selection matches both fields.
        (∀ s ∈ earlier, s.validatorIndex = duty.validatorIndex → s.slot ≠ duty.slot) ∧
        -- This one matches the validator.
        selection.validatorIndex = duty.validatorIndex ∧
        -- It also matches the slot.
        selection.slot = duty.slot ∧
        -- Its proof selects an aggregator for the size of this committee.
        isAggregator duty.committeeLength.toNat selection.selectionProof = true := by
  rw [aggregatingDuties, List.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro pass
    split at pass
    · contradiction
    · rename_i s found
      obtain ⟨matched, earlier, later, splitAt, first⟩ :=
        List.find?_eq_some_iff_append.mp found
      simp only [decide_eq_true_eq] at matched
      exact ⟨earlier, s, later, splitAt, by
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] using first,
        matched.1, matched.2, pass⟩
  · rintro ⟨earlier, s, later, splitAt, first, validator, slot, pass⟩
    have found : (selections.find? fun x =>
        x.validatorIndex = duty.validatorIndex ∧ x.slot = duty.slot) = some s :=
      List.find?_eq_some_iff_append.mpr
        ⟨by simp [validator, slot], earlier, later, splitAt, by
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] using first⟩
    rw [found]
    exact pass

/-- Code 400 if any subscription has no subnet, else the subnet and slot of each aggregator. -/
theorem aggregationSubnets_eq (preset : Preset) (config : Config)
    (subscriptions : List BeaconCommitteeSubscription) :
    -- The node checks every subnet before it selects the aggregators.
    aggregationSubnets preset config subscriptions =
      if subscriptions.all (fun s => (s.subnet preset config).isOk) then
        -- Keep the subnet and slot of each aggregator in order.
        .ok ((subscriptions.filter (·.isAggregator)).filterMap fun s =>
          (s.subnet preset config).toOption.map fun net => (net, s.slot))
      else
        -- EthLib's choice: a single failed computation rejects the entire list.
        .error { code := 400,
                 message := "the subnet of a subscription cannot be computed",
                 stacktraces := none } := by
  let read := fun s : BeaconCommitteeSubscription =>
    match s.subnet preset config with
    | .ok net => (Except.ok (net, s) : Except ErrorMessage _)
    | .error _ =>
      .error { code := 400,
               message := "the subnet of a subscription cannot be computed",
               stacktraces := none }
  change (subscriptions.mapM read >>= fun xs =>
    Except.ok ((xs.filter (·.2.isAggregator)).map fun (n, s) => (n, s.slot))) = _
  induction subscriptions with
  | nil => rfl
  | cons s rest ih =>
    cases subnet : s.subnet preset config with
    | error e =>
      simp [read, List.mapM_cons, subnet, bind, Except.bind,
        Except.isOk, Except.toBool]
    | ok net =>
      have head : read s = .ok (net, s) := by simp [read, subnet]
      rw [List.mapM_cons, head]
      cases others : rest.mapM read <;> rw [others] at ih <;>
        cases selected : s.isAggregator <;>
        simp [subnet, selected, bind, Except.bind, pure, Except.pure,
          Except.isOk] at ih ⊢ <;> split at ih <;>
        simp_all [Except.toBool, Except.toOption]

/-- With a nonzero subnet count, an index below a committee count never overflows its subnet. -/
theorem computeSubnetForAttestation_of_lt_committeeCountOf {preset : Preset} {config : Config}
    {active : UInt64} {slot : Slot} {committeeIndex : CommitteeIndex}
    -- The configuration has at least one attestation subnet.
    (nonzero : config.ATTESTATION_SUBNET_COUNT ≠ 0)
    -- The committee index is below the committee count of `active` validators.
    (inRange : committeeIndex < committeeCountOf preset active) :
    -- No overflow occurs, so the subnet is the formula of the source.
    computeSubnetForAttestation preset config (committeeCountOf preset active) slot
        committeeIndex =
      .ok ((committeeCountOf preset active * (slot % preset.SLOTS_PER_EPOCH) + committeeIndex) %
        config.ATTESTATION_SUBNET_COUNT) := by
  -- The count is one, or at most the active count over the slots of an epoch and the target size.
  have count : (committeeCountOf preset active).toNat = 1 ∨
      (committeeCountOf preset active).toNat ≤
        active.toNat / preset.SLOTS_PER_EPOCH.toNat / preset.TARGET_COMMITTEE_SIZE.toNat := by
    simp only [committeeCountOf, max, min]
    repeat' split
    all_goals simp_all [UInt64.le_iff_toNat_le, UInt64.toNat_div]
  -- The committee position `k * (slot mod SLOTS_PER_EPOCH) + c` stays below `2^64`.
  have fits : (committeeCountOf preset active).toNat * (slot % preset.SLOTS_PER_EPOCH).toNat +
      committeeIndex.toNat < 2 ^ 64 := by
    have index := UInt64.lt_iff_toNat_lt.mp inRange
    have activeBound := active.toNat_lt
    rw [UInt64.toNat_mod]
    rcases count with one | bounded
    · rw [one] at index ⊢
      have := (slot % preset.SLOTS_PER_EPOCH).toNat_lt
      rw [UInt64.toNat_mod] at this
      omega
    · -- Here the slots of an epoch are nonzero, so the offset of the slot is below them.
      have slots : 0 < preset.SLOTS_PER_EPOCH.toNat := by
        rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
        · rw [zero, Nat.div_zero, Nat.zero_div] at bounded; omega
        · exact pos
      have offset := Nat.mod_lt slot.toNat slots
      have below : (committeeCountOf preset active).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
          active.toNat :=
        calc _ ≤ active.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat :=
              Nat.mul_le_mul_right _ (le_trans bounded (Nat.div_le_self _ _))
          _ ≤ active.toNat := Nat.div_mul_le_self _ _
      have step : (committeeCountOf preset active).toNat *
            (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) ≤
          (committeeCountOf preset active).toNat * preset.SLOTS_PER_EPOCH.toNat :=
        Nat.mul_le_mul_left _ offset
      rw [Nat.mul_succ] at step
      omega
  have product : (committeeCountOf preset active).toNat * (slot % preset.SLOTS_PER_EPOCH).toNat
      < 2 ^ 64 := by omega
  have sum : (committeeCountOf preset active * (slot % preset.SLOTS_PER_EPOCH)).toNat +
      committeeIndex.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt product]; exact fits
  simp [computeSubnetForAttestation, nonzero, Uint64.mulChecked_of_lt product,
    Uint64.addChecked_of_lt sum, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- Subscriptions from attester duties give the gossip subnets of exactly the selected duties. -/
theorem aggregationSubnets_of_attesterDuties
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    {dutyFork gossipFork : Fork} {dutyState : BeaconState preset dutyFork}
    {gossipState : BeaconState preset gossipFork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    -- The node returns these duties at the requested epoch.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty state descends from a shared ancestor.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- The state used for gossip descends from the same ancestor.
    (toGossip :
      Relation.ReflTransGen (ChainStep config checks) shared ⟨gossipFork, gossipState⟩)
    -- Activity for this epoch was already fixed at that ancestor.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- The configuration has at least one attestation subnet.
    (nonzero : config.ATTESTATION_SUBNET_COUNT ≠ 0)
    -- The client receives these combined selection proofs.
    (selections : List BeaconCommitteeSelection) :
    -- Mark the duties chosen by those proofs.
    let selected := aggregatingDuties duties selections
    let subscribe := fun d : AttesterDuty =>
      { validatorIndex := d.validatorIndex, committeeIndex := d.committeeIndex,
        committeesAtSlot := d.committeesAtSlot, slot := d.slot,
        isAggregator := decide (d ∈ selected) : BeaconCommitteeSubscription }
    -- The count per slot of the state used for gossip, at the epoch of the duty slot.
    let committeesPerSlot := fun d : AttesterDuty =>
      getCommitteeCountPerSlot gossipState (computeEpochAtSlot preset d.slot)
    -- One subscription per duty: no subnet fails, and each selected duty gives its gossip subnet.
    aggregationSubnets preset config (duties.map subscribe) =
      .ok (selected.map fun d =>
        ((committeesPerSlot d * (d.slot % preset.SLOTS_PER_EPOCH) + d.committeeIndex) %
          config.ATTESTATION_SUBNET_COUNT, d.slot)) := by
  intro selected subscribe committeesPerSlot
  have same : ∀ d ∈ duties, (subscribe d).subnet preset config =
      .ok ((committeesPerSlot d * (d.slot % preset.SLOTS_PER_EPOCH) + d.committeeIndex) %
        config.ATTESTATION_SUBNET_COUNT) := by
    intro d member
    obtain ⟨inRange, subnet⟩ :=
      BeaconCommitteeSubscription.subnet_of_attesterDuties (isAggregator := decide (d ∈ selected))
        dutyRead member toDuty toGossip fixed
    rw [subnet]
    exact computeSubnetForAttestation_of_lt_committeeCountOf nonzero inRange
  have flags : duties.filter (fun d => (subscribe d).isAggregator) = selected := by
    unfold selected aggregatingDuties
    apply List.filter_congr
    intro d member
    simp [subscribe, selected, aggregatingDuties, member]
  have checked : duties.all (fun d => ((subscribe d).subnet preset config).isOk) = true := by
    rw [List.all_eq_true]
    intro d member
    rw [same d member]
    rfl
  rw [aggregationSubnets_eq, List.all_map, Function.comp_def, checked, ite_eq_left rfl,
    List.filter_map, Function.comp_def, flags, List.filterMap_map, ← List.filterMap_eq_map]
  congr 1
  apply List.filterMap_congr rfl
  intro d member
  -- A selected duty is one of the duties, so its subnet is the one gossip computes.
  simp only [Function.comp_apply, same d (List.mem_of_mem_filter member)]
  rfl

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
    refine (List.perm_ext_iff_of_nodup List.nodup_eraseDups distinct).mpr ?_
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
  have distinct := List.nodup_eraseDups (l := second.map (·.validatorIndex))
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
  exact List.Pairwise.sublist List.eraseDupsBy_sublist (by simpa using sorted)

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


/-! ## Agreement between duty committee lengths and gossip aggregation -/

/-- A beacon committee has size below `2^64` when its index is below the slot count. -/
private theorem size_lt_pow64_of_getBeaconCommittee {state : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The committee at `slot` and `index` has value `committee`.
    (computed : getBeaconCommittee state slot index = .ok committee)
    -- The committee index lies below the slot committee count.
    (inRange : index < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) :
    -- Its size fits in 64 bits.
    committee.size < 2 ^ 64 := by
  have activeLt := (getBeaconCommittee_eq_ok_iff.mp computed).2.1
  rw [size_of_getBeaconCommittee computed]
  set epoch := computeEpochAtSlot preset slot
  set n := (getActiveValidatorIndices state epoch).length
  set perSlot := (getCommitteeCountPerSlot state epoch).toNat
  set slots := preset.SLOTS_PER_EPOCH.toNat
  rcases Nat.eq_zero_or_pos (perSlot * slots) with zero | pos
  · rw [zero, Nat.div_zero, Nat.div_zero]
    omega
  · have slotsPos : 0 < slots := Nat.pos_of_ne_zero fun h => by simp [h] at pos
    have perSlotPos : 0 < perSlot := Nat.pos_of_ne_zero fun h => by simp [h] at pos
    have slotModLt : (slot % preset.SLOTS_PER_EPOCH).toNat < slots := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt slot.toNat slotsPos
    have idxLt : index.toNat < perSlot := UInt64.lt_iff_toNat_lt.mp inRange
    have placeLe :
        (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + index.toNat + 1 ≤ perSlot * slots := by
      have step1 : (slot % preset.SLOTS_PER_EPOCH).toNat + 1 ≤ slots := slotModLt
      have step2 : ((slot % preset.SLOTS_PER_EPOCH).toNat + 1) * perSlot ≤ slots * perSlot :=
        Nat.mul_le_mul_right perSlot step1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm slots perSlot] at step2
      omega
    have upper :
        n * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + index.toNat + 1) /
          (perSlot * slots) ≤ n := by
      calc
        n * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + index.toNat + 1) /
            (perSlot * slots)
          ≤ n * (perSlot * slots) / (perSlot * slots) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left n placeLe)
        _ = n := Nat.mul_div_cancel n pos
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) upper) activeLt

/-- States with the same active validators in an epoch agree on beacon committee sizes. -/
private theorem size_eq_of_active_eq {left right : BeaconState preset fork}
    {slot : Slot} {index : CommitteeIndex}
    {leftCommittee rightCommittee : Array ValidatorIndex}
    -- Both states have the same active validator list in the slot's epoch.
    (activeEq : getActiveValidatorIndices left (computeEpochAtSlot preset slot) =
      getActiveValidatorIndices right (computeEpochAtSlot preset slot))
    -- The left state computes `leftCommittee`.
    (leftRead : getBeaconCommittee left slot index = .ok leftCommittee)
    -- The right state computes `rightCommittee`.
    (rightRead : getBeaconCommittee right slot index = .ok rightCommittee) :
    -- Both committees have the same size.
    leftCommittee.size = rightCommittee.size := by
  have countEq :
      getCommitteeCountPerSlot left (computeEpochAtSlot preset slot) =
        getCommitteeCountPerSlot right (computeEpochAtSlot preset slot) := by
    unfold getCommitteeCountPerSlot
    rw [activeEq]
  rw [size_of_getBeaconCommittee leftRead, size_of_getBeaconCommittee rightRead,
    activeEq, countEq]

/-- An accepted aggregate passes the aggregator test on the store state for its vote. -/
private theorem isAggregator_of_validateAggregateInCommittee_accept
    {config : Config} {checks : SignatureChecks} {seen : Seen}
    {store : Store preset fork} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} {voteState : BeaconState preset fork}
    -- Gossip reads `voteState` for the voted block and target epoch.
    (voteRead : store.blockStateAtEpoch config checks
      signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok voteState)
    -- Gossip accepts the aggregate in committee `index`.
    (accepted : validateAggregateInCommittee config checks seen store statuses signed
      index currentTimeMs = .ok .accept) :
    -- The vote state computes the committee and its selection proof passes the aggregator test.
    ∃ committee,
      getBeaconCommittee voteState signed.message.aggregate.data.slot index = .ok committee ∧
      isAggregator committee.size signed.message.selectionProof = true := by
  rw [validateAggregateInCommittee_eq_accessors] at accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOk, accepted⟩ := bind_ok_iff.mp accepted
  rw [voteRead] at stateOk
  obtain rfl := Except.ok.inj stateOk
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨committee, committeeOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨aggOk, -⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp accepted
  simp only [Networking.Gossip.rejectUnless_eq_accept] at aggOk
  exact ⟨committee, mapError_ok_iff.mp committeeOk, aggOk⟩

/-- A returned attester duty records its committee size without 64-bit truncation. -/
theorem attesterDuties_committeeLength_toNat {dutyState : BeaconState preset fork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties) :
    -- The duty committee exists on `dutyState` and has size `duty.committeeLength.toNat`.
    ∃ committee,
      getBeaconCommittee dutyState duty.slot duty.committeeIndex = .ok committee ∧
      duty.committeeLength.toNat = committee.size := by
  obtain ⟨slotEpoch, dutyCount, dutyIndex⟩ := attesterDuties_epoch dutyRead listed
  obtain ⟨dutyCommittee, _, dutyCommitteeRead, dutyLen, _, _⟩ :=
    attesterDuties_committee dutyRead listed
  have dutyIndex' :
      duty.committeeIndex <
        getCommitteeCountPerSlot dutyState (computeEpochAtSlot preset duty.slot) := by
    rw [slotEpoch, ← dutyCount]
    exact dutyIndex
  have dutySizeLt : dutyCommittee.size < 2 ^ 64 :=
    size_lt_pow64_of_getBeaconCommittee dutyCommitteeRead dutyIndex'
  refine ⟨dutyCommittee, dutyCommitteeRead, ?_⟩
  rw [dutyLen, Nat.toUInt64_eq]
  exact UInt64.toNat_ofNat_of_lt' dutySizeLt

/-- Across chains sharing epoch activity, a duty committee length equals the vote committee size. -/
theorem attesterDuties_committeeLength_eq_size_of_chainSteps
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    {dutyState voteState : BeaconState preset fork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty} {voteCommittee : Array ValidatorIndex}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- The duty state descends from `shared`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := dutyState })
    -- The vote state also descends from `shared`.
    (toVote : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := voteState })
    -- The shared state fixes validator activity for `epoch`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- The vote state computes the committee at the duty slot and index.
    (voteCommitteeRead :
      getBeaconCommittee voteState duty.slot duty.committeeIndex = .ok voteCommittee) :
    -- The duty committee length equals the vote committee size.
    duty.committeeLength.toNat = voteCommittee.size := by
  obtain ⟨slotEpoch, -, -⟩ := attesterDuties_epoch dutyRead listed
  obtain ⟨dutyCommittee, dutyCommitteeRead, dutyLenNat⟩ :=
    attesterDuties_committeeLength_toNat dutyRead listed
  have activeEq :
      getActiveValidatorIndices dutyState (computeEpochAtSlot preset duty.slot) =
        getActiveValidatorIndices voteState (computeEpochAtSlot preset duty.slot) := by
    rw [slotEpoch]
    exact getActiveValidatorIndices_eq_of_chainSteps toDuty toVote fixed
  exact dutyLenNat.trans (size_eq_of_active_eq activeEq dutyCommitteeRead voteCommitteeRead)

/-- Across chains sharing epoch activity, aggregation selection uses the vote committee size. -/
theorem mem_aggregatingDuties_iff_of_chainSteps
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    {dutyState voteState : BeaconState preset fork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty} {selections : List BeaconCommitteeSelection}
    {voteCommittee : Array ValidatorIndex}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- The duty state descends from `shared`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := dutyState })
    -- The vote state also descends from `shared`.
    (toVote : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := voteState })
    -- The shared state fixes validator activity for `epoch`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- The vote state computes the committee at the duty slot and index.
    (voteCommitteeRead :
      getBeaconCommittee voteState duty.slot duty.committeeIndex = .ok voteCommittee) :
    -- The duty is selected to aggregate exactly when its first selection passes on `voteCommittee`.
    duty ∈ aggregatingDuties duties selections ↔
      ∃ selection,
        selections.find?
          (fun s => s.validatorIndex = duty.validatorIndex ∧ s.slot = duty.slot) =
          some selection ∧
        isAggregator voteCommittee.size selection.selectionProof = true := by
  have sizeEq := attesterDuties_committeeLength_eq_size_of_chainSteps
    dutyRead listed toDuty toVote fixed voteCommitteeRead
  simp only [aggregatingDuties, List.mem_filter, listed, true_and, sizeEq]
  cases found : selections.find?
      (fun s => s.validatorIndex = duty.validatorIndex ∧ s.slot = duty.slot) with
  | none => simp
  | some selection => simp

/-- An aggregate accepted by gossip selects the matching attester duty. -/
theorem mem_aggregatingDuties_of_validateAggregateAndProof
    {config : Config} {checks : SignatureChecks} {shared : ForkedBeaconState preset}
    {dutyState voteState : BeaconState preset fork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty} {selections : List BeaconCommitteeSelection}
    {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {currentTimeMs : UInt64}
    {selection : BeaconCommitteeSelection}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- The duty state descends from `shared`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := dutyState })
    -- The vote state also descends from `shared`.
    (toVote : Relation.ReflTransGen (ChainStep config checks) shared
      { fork := fork, state := voteState })
    -- The shared state fixes validator activity for `epoch`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- Gossip reads `voteState` for the voted block and target epoch.
    (voteRead : store.blockStateAtEpoch config checks
      signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok voteState)
    -- The aggregate is for the duty slot.
    (slotEq : signed.message.aggregate.data.slot = duty.slot)
    -- From Electra, the aggregate names only the duty committee.
    (electraCommittee : ∀ electra : .pectra ≤ fork,
      getCommitteeIndices (signed.message.aggregate.committeeBits electra) =
        [duty.committeeIndex])
    -- Before Electra, the aggregate data index is the duty committee.
    (legacyCommittee : ¬.pectra ≤ fork →
      signed.message.aggregate.data.index = duty.committeeIndex)
    -- The first matching selection in `selections` is `selection`.
    (found : selections.find?
      (fun s => s.validatorIndex = duty.validatorIndex ∧ s.slot = duty.slot) = some selection)
    -- That selection carries the same selection proof as the signed aggregate.
    (proofEq : selection.selectionProof = signed.message.selectionProof)
    -- Gossip accepts the signed aggregate and proof.
    (accepted : validateAggregateAndProof config checks seen store statuses signed
      currentTimeMs = .ok .accept) :
    -- The duty is selected to aggregate.
    duty ∈ aggregatingDuties duties selections := by
  have inCommittee :
      validateAggregateInCommittee config checks seen store statuses signed
        duty.committeeIndex currentTimeMs = .ok .accept := by
    by_cases electra : .pectra ≤ fork
    · obtain ⟨_, idx, idxEq, acc⟩ :=
        (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp accepted
      rw [electraCommittee electra] at idxEq
      obtain rfl := List.cons.inj idxEq |>.1
      exact acc
    · rw [validateAggregateAndProof_of_lt_electra electra, legacyCommittee electra] at accepted
      exact accepted
  obtain ⟨voteCommittee, voteCommitteeRead, aggTrue⟩ :=
    isAggregator_of_validateAggregateInCommittee_accept voteRead inCommittee
  rw [slotEq] at voteCommitteeRead
  rw [← proofEq] at aggTrue
  exact (mem_aggregatingDuties_iff_of_chainSteps
    dutyRead listed toDuty toVote fixed voteCommitteeRead).mpr ⟨selection, found, aggTrue⟩

end EthLib.Consensus.BeaconApi
