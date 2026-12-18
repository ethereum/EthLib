module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Base.Proofs.MapM

/-!
# Proofs: interchange of validator and builder PQ registration batches

Validator and builder PQ registration requests read and write disjoint registries.

So a batch of one kind succeeds after a batch of the other kind exactly when it succeeds alone.

Two batches that both succeed from one state then reach one state in either order.

[EIP-8483][eip-8483] defines the two kinds of registration requests.

[eip-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
-/
@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64

variable {preset : Preset} {fork : Fork}

/-- A validator request does not inspect or overwrite builder registrations. -/
theorem processValidatorPqRegistrationRequest_with_builderRegistrations
    (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    (request : ValidatorPQRegistrationRequest)
    (registrations : During .hegota .pq fork BuilderPQRegistrations) :
    processValidatorPqRegistrationRequest
        { state with builderPqRegistrations := registrations } heze request =
      (processValidatorPqRegistrationRequest state heze request).map
        (fun after => { after with builderPqRegistrations := registrations }) := by
  unfold processValidatorPqRegistrationRequest
  -- Expose the lookup before splitting so both sides use the same array.
  dsimp only [findValidatorByPubkey, getCurrentEpoch, bind, Except.bind, pure, Except.pure]
  cases state.validators.data.findFinIdx? (·.pubkey == request.validatorPubkey) with
  | none => rfl
  | some position =>
    try dsimp only
    cases liftAccessor (liftArith (ofNatChecked position.val)) with
    | error _ => rfl
    | ok index =>
      try dsimp only
      cases (state.validators.data[position].exitEpoch == FAR_FUTURE_EPOCH) with
      | false => rfl
      | true =>
        try dsimp only
        cases hasExecutionWithdrawalCredential state.validators.data[position] with
        | false => rfl
        | true =>
          try dsimp only
          cases (credentialAddress state.validators.data[position].withdrawalCredentials ==
              request.sourceAddress) with
          | false => rfl
          | true =>
            try dsimp only
            -- The registration that the request gives reads no builder registration.
            cases validatorPqRegistration? state.validators.data
                (state.validatorPqRegistrations heze).data state.slot
                (computeEpochAtSlot preset state.slot) index request with
            | error _ => rfl
            | ok written => cases written <;> rfl

/-- A builder request does not inspect or overwrite validator registrations. -/
theorem processBuilderPqRegistrationRequest_with_validatorRegistrations
    (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    (request : BuilderPQRegistrationRequest)
    (registrations : During .hegota .pq fork ValidatorPQRegistrations) :
    processBuilderPqRegistrationRequest
        { state with validatorPqRegistrations := registrations } heze request =
      (processBuilderPqRegistrationRequest state heze request).map
        (fun after => { after with validatorPqRegistrations := registrations }) := by
  unfold processBuilderPqRegistrationRequest
  -- Expose the lookup before splitting so both sides use the same array.
  dsimp only [findBuilderByPubkey, bind, Except.bind, pure, Except.pure]
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  cases (state.builders gloas).data.findFinIdx? (·.pubkey == request.builderPubkey) with
  | none => rfl
  | some position =>
    try dsimp only
    cases liftAccessor (liftArith (ofNatChecked position.val)) with
    | error _ => rfl
    | ok index =>
      try dsimp only
      cases ((state.builders gloas).data[position].withdrawableEpoch == FAR_FUTURE_EPOCH) with
      | false => rfl
      | true =>
        try dsimp only
        cases ((state.builders gloas).data[position].executionAddress ==
            request.sourceAddress) with
        | false => rfl
        | true =>
          try dsimp only
          cases (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) <;> rfl

/-- A state update that commutes with one step commutes with folding a list of steps. -/
private theorem foldlM_map_update {S A E : Type} (step : S → A → Except E S) (update : S → S)
    (kept : ∀ state item, step (update state) item = (step state item).map update)
    (items : List A) (state : S) :
    items.foldlM step (update state) = (items.foldlM step state).map update := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, kept]
    cases step state item with
    | error _ => rfl
    | ok middle => exact ih middle

/-- A validator batch does not read or write the builder registrations.

It fails on the same request whatever the builder registrations are. -/
theorem foldlM_processValidatorPqRegistrationRequest_with_builderRegistrations
    (heze : .hegota ≤ fork ∧ fork < .pq) (requests : List ValidatorPQRegistrationRequest)
    (state : BeaconState preset fork)
    (registrations : During .hegota .pq fork BuilderPQRegistrations) :
    requests.foldlM (fun s request => processValidatorPqRegistrationRequest s heze request)
        { state with builderPqRegistrations := registrations } =
      (requests.foldlM (fun s request => processValidatorPqRegistrationRequest s heze request)
        state).map (fun after => { after with builderPqRegistrations := registrations }) :=
  foldlM_map_update (fun s request => processValidatorPqRegistrationRequest s heze request)
    (fun s => { s with builderPqRegistrations := registrations })
    (fun s request =>
      processValidatorPqRegistrationRequest_with_builderRegistrations s heze request registrations)
    requests state

/-- A builder batch does not read or write the validator registrations.

It fails on the same request whatever the validator registrations are. -/
theorem foldlM_processBuilderPqRegistrationRequest_with_validatorRegistrations
    (heze : .hegota ≤ fork ∧ fork < .pq) (requests : List BuilderPQRegistrationRequest)
    (state : BeaconState preset fork)
    (registrations : During .hegota .pq fork ValidatorPQRegistrations) :
    requests.foldlM (fun s request => processBuilderPqRegistrationRequest s heze request)
        { state with validatorPqRegistrations := registrations } =
      (requests.foldlM (fun s request => processBuilderPqRegistrationRequest s heze request)
        state).map (fun after => { after with validatorPqRegistrations := registrations }) :=
  foldlM_map_update (fun s request => processBuilderPqRegistrationRequest s heze request)
    (fun s => { s with validatorPqRegistrations := registrations })
    (fun s request =>
      processBuilderPqRegistrationRequest_with_validatorRegistrations s heze request registrations)
    requests state

/-- Two batches of the two kinds that succeed from one state reach one state in either order.

Each batch also succeeds after the other. -/
theorem foldlM_processPqRegistrationRequests_comm
    {state validatorAfter builderAfter : BeaconState preset fork}
    (heze : .hegota ≤ fork ∧ fork < .pq)
    (validatorRequests : List ValidatorPQRegistrationRequest)
    (builderRequests : List BuilderPQRegistrationRequest)
    (validatorOk : validatorRequests.foldlM
      (fun s request => processValidatorPqRegistrationRequest s heze request) state =
      .ok validatorAfter)
    (builderOk : builderRequests.foldlM
      (fun s request => processBuilderPqRegistrationRequest s heze request) state =
      .ok builderAfter) :
    ∃ after,
      builderRequests.foldlM (fun s request =>
        processBuilderPqRegistrationRequest s heze request) validatorAfter = .ok after ∧
      validatorRequests.foldlM (fun s request =>
        processValidatorPqRegistrationRequest s heze request) builderAfter = .ok after := by
  -- Each batch writes only the registrations of its kind.
  let V : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ registrations, t = { s with validatorPqRegistrations := registrations }
  let B : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ registrations, t = { s with builderPqRegistrations := registrations }
  have vFrame : V state validatorAfter :=
    foldlM_ok_rel V (fun s => ⟨s.validatorPqRegistrations, rfl⟩)
      (by rintro s t u ⟨_, rfl⟩ ⟨registrations, rfl⟩; exact ⟨registrations, rfl⟩)
      (fun _ _ _ computed => processValidatorPqRegistrationRequest_eq computed) validatorOk
  have bFrame : B state builderAfter :=
    foldlM_ok_rel B (fun s => ⟨s.builderPqRegistrations, rfl⟩)
      (by rintro s t u ⟨_, rfl⟩ ⟨registrations, rfl⟩; exact ⟨registrations, rfl⟩)
      (fun _ _ _ computed => processBuilderPqRegistrationRequest_eq computed) builderOk
  obtain ⟨validators, rfl⟩ := vFrame
  obtain ⟨builders, rfl⟩ := bFrame
  -- Each batch then runs on the other's result as it ran alone.
  let joined : BeaconState preset fork :=
    { state with validatorPqRegistrations := validators, builderPqRegistrations := builders }
  refine ⟨joined, ?_, ?_⟩
  · rw [foldlM_processBuilderPqRegistrationRequest_with_validatorRegistrations, builderOk]
    rfl
  · rw [foldlM_processValidatorPqRegistrationRequest_with_builderRegistrations, validatorOk]
    rfl

end EthLib.Consensus
