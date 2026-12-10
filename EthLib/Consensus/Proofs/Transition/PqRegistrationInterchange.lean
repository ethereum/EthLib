module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Base.Proofs.MapM

/-!
# Proofs: interchange of validator and builder PQ registration batches

Validator and builder PQ registration requests read and write disjoint registries.

Batches of both kinds therefore succeed independently and commute to the same state.

Source: [EIP-8483][eip-8483].

[eip-8483]: https://github.com/ethereum/EIPs/blob/875fcf6d084c096195fec170310514444f537133/EIPS/eip-8483.md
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
  dsimp only [findValidatorByPubkey, bind, Except.bind, pure, Except.pure]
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
            cases ((state.validatorPqRegistrations heze).data.any fun registration =>
                registration.validatorIndex != index &&
                  pqKey registration.pqData == pqKey request.pqData) <;> rfl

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

/-- Validator and builder registration batches succeed independently and commute.

Neither kind reads the registry written by the other, so both orders reach the same state. -/
theorem pqRegistration_batches_interchange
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
  let V : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ registrations, t = { s with validatorPqRegistrations := registrations }
  let B : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ registrations, t = { s with builderPqRegistrations := registrations }
  have vRefl : ∀ s, V s s := fun s => ⟨s.validatorPqRegistrations, rfl⟩
  have bRefl : ∀ s, B s s := fun s => ⟨s.builderPqRegistrations, rfl⟩
  have vTrans : ∀ {s t u}, V s t → V t u → V s u := by
    rintro s t u ⟨_, rfl⟩ ⟨registrations, rfl⟩
    exact ⟨registrations, rfl⟩
  have bTrans : ∀ {s t u}, B s t → B t u → B s u := by
    rintro s t u ⟨_, rfl⟩ ⟨registrations, rfl⟩
    exact ⟨registrations, rfl⟩
  have vFrame : V state validatorAfter :=
    foldlM_ok_rel V vRefl vTrans
      (fun _ _ _ computed => processValidatorPqRegistrationRequest_eq computed) validatorOk
  have bFrame : B state builderAfter :=
    foldlM_ok_rel B bRefl bTrans
      (fun _ _ _ computed => processBuilderPqRegistrationRequest_eq computed) builderOk
  obtain ⟨validators, rfl⟩ := vFrame
  obtain ⟨builders, rfl⟩ := bFrame
  let joined : BeaconState preset fork :=
    { state with validatorPqRegistrations := validators, builderPqRegistrations := builders }
  refine ⟨joined, ?_, ?_⟩
  · have move := foldlM_map_update
      (fun (s : BeaconState preset fork) request =>
        processBuilderPqRegistrationRequest s heze request)
      (fun s => { s with validatorPqRegistrations := validators })
      (fun s request =>
        processBuilderPqRegistrationRequest_with_validatorRegistrations s heze request validators)
      builderRequests state
    rw [move, builderOk]
    rfl
  · have move := foldlM_map_update
      (fun (s : BeaconState preset fork) request =>
        processValidatorPqRegistrationRequest s heze request)
      (fun s => { s with builderPqRegistrations := builders })
      (fun s request =>
        processValidatorPqRegistrationRequest_with_builderRegistrations s heze request builders)
      validatorRequests state
    rw [move, validatorOk]
    rfl

end EthLib.Consensus
