module

public import EthLib.Consensus.BeaconApi.Preparation
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.BuilderApi.Registration
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: what a node keeps from the requests that prepare duties

A fee recipient holds from the epoch of its request through two more epochs, unless replaced.

A node drops exactly the registrations of unknown or exited validators.

A sync selection answer matches its request exactly when it pairs with it in order.

A committee subscription built from a duty computes the same subnet as gossip on a shared chain.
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


/-- A duty subscription computes the same subnet as gossip on a state sharing epoch activity. -/
theorem BeaconCommitteeSubscription.subnet_of_attesterDuties
    {dutyFork headFork : Fork} {config : Config} {checks : SignatureChecks}
    {shared : ForkedBeaconState preset}
    {dutyState : BeaconState preset dutyFork} {headState : BeaconState preset headFork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty} {isAggregator : Bool}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `headState`.
    (toHead : Relation.ReflTransGen (ChainStep config checks) shared ⟨headFork, headState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state) :
    -- The subscription built from `duty` computes the same subnet as gossip on `headState`.
    ({ validatorIndex := duty.validatorIndex
       committeeIndex := duty.committeeIndex
       committeesAtSlot := duty.committeesAtSlot
       slot := duty.slot
       isAggregator } : BeaconCommitteeSubscription).subnet preset config =
      computeSubnetForAttestation preset config
        (getCommitteeCountPerSlot headState epoch) duty.slot duty.committeeIndex := by
  obtain ⟨-, dutyCount, -⟩ := attesterDuties_epoch dutyRead listed
  have active : getActiveValidatorIndices dutyState epoch =
      getActiveValidatorIndices headState epoch :=
    ((activeKept_of_chainSteps toDuty).getActiveValidatorIndices_eq fixed).trans
      ((activeKept_of_chainSteps toHead).getActiveValidatorIndices_eq fixed).symm
  have count : duty.committeesAtSlot = getCommitteeCountPerSlot headState epoch := by
    rw [dutyCount]
    unfold getCommitteeCountPerSlot
    rw [active]
  simp [BeaconCommitteeSubscription.subnet, count]

/-- An aggregator subscription built from an attester duty joins the gossip subnet of that slot. -/
theorem aggregationSubnets_of_attesterDuties
    {dutyFork headFork : Fork} {config : Config} {checks : SignatureChecks}
    {shared : ForkedBeaconState preset}
    {dutyState : BeaconState preset dutyFork} {headState : BeaconState preset headFork}
    {epoch : Epoch} {requested : List ValidatorIndex} {duties : List AttesterDuty}
    {duty : AttesterDuty} {subnet : Networking.Gossip.SubnetID}
    -- The Beacon API returns `duties` for `epoch` on `dutyState`.
    (dutyRead : attesterDuties dutyState epoch requested = .ok duties)
    -- The duty belongs to that answer.
    (listed : duty ∈ duties)
    -- A chain of steps leads from `shared` to `dutyState`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) shared ⟨dutyFork, dutyState⟩)
    -- A chain of steps leads from `shared` to `headState`.
    (toHead : Relation.ReflTransGen (ChainStep config checks) shared ⟨headFork, headState⟩)
    -- Validator activity for `epoch` is already fixed at `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- Gossip computes `subnet` for that duty slot and committee on `headState`.
    (gossipSubnet :
      computeSubnetForAttestation preset config
        (getCommitteeCountPerSlot headState epoch) duty.slot duty.committeeIndex = .ok subnet) :
    -- The aggregator subscription joins `subnet` at the duty slot.
    aggregationSubnets preset config [{
      validatorIndex := duty.validatorIndex
      committeeIndex := duty.committeeIndex
      committeesAtSlot := duty.committeesAtSlot
      slot := duty.slot
      isAggregator := true }] = .ok [(subnet, duty.slot)] := by
  have same := BeaconCommitteeSubscription.subnet_of_attesterDuties
    (isAggregator := true) dutyRead listed toDuty toHead fixed
  rw [gossipSubnet] at same
  simp [aggregationSubnets, same, bind, Except.bind, pure, Except.pure]

end EthLib.Consensus.BeaconApi
