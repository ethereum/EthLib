module

public import EthLib.Consensus.Transition.Requests

/-!
# `Consensus.Transition.PqRegistrations`

From Heze: the post-quantum (PQ) registrations that the execution layer requests.

A validator registers 80 bytes of PQ data or consolidates into another validator; a builder, 40.

The first 40 bytes are a PQ public key, whose possession the execution layer checks.

The requests keep one registration per validator or builder, and keep the keys unique.

Consolidations hold zero data, and the Heze upgrade starts with no registration.

No other block step writes them; exits, consolidation requests and builder exits keep them.

The Heze beacon chain specification states these steps, §Block processing, Operations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- The entries with the first one that a test accepts replaced, or with a new one at the end. -/
def overwriteOrAppend {α : Type} (entries : Array α) (isOwn : α → Bool) (entry : α) :
    Array α :=
  match entries.findFinIdx? isOwn with
  | some position => entries.set position entry
  | none => entries.push entry

/-- The PQ public key in the data of a validator registration: its first 40 bytes. -/
def validatorPqKey (pqData : Vector UInt8 80) : Vector UInt8 40 :=
  -- Byte `i` of the key is byte `i` of the data.
  Vector.ofFn fun i => pqData[i.val]

/-- The target that the PQ data of a validator names, when its first 32 bytes are zero.

The target is the BLS key in the last 48 bytes. -/
def pqConsolidationTarget (pqData : Vector UInt8 80) : Option BLSPubkey :=
  if (Vector.ofFn fun i : Fin 32 => pqData[i.val]) = Vector.replicate 32 0 then
    -- Byte `i` of the key is byte `32 + i` of the data.
    some ⟨Vector.ofFn fun i => pqData[32 + i.val]⟩
  else none

/-- From Heze: the registration that a request of a validator writes, if it writes one.

Data that names no target registers for the validator itself.

Its first 40 bytes must differ from those of every other validator's registration.

A consolidation names another validator, active and not exiting, that has registered for itself.

Its sweep threshold must be zero, and it registers zero data with that validator as its target.

Both record the slot of the state. -/
def validatorPqRegistration? (state : BeaconState preset fork) (heze : .heze ≤ fork)
    (validatorIndex : ValidatorIndex) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (Option ValidatorPQRegistration) := do
  let registrations := (state.validatorPqRegistrations heze).data
  match pqConsolidationTarget request.pqData with
  | none =>
    -- No other validator has registered the same PQ public key.
    if registrations.any fun registration =>
        registration.validatorIndex != validatorIndex &&
          validatorPqKey registration.pqData == validatorPqKey request.pqData then
      return none
    -- The validator is its own target.
    return some
      { validatorIndex, pqData := request.pqData, targetIndex := validatorIndex
        sweepThreshold := request.sweepThreshold, slot := state.slot }
  | some targetPubkey =>
    -- The target is a validator.
    let some position := findValidatorByPubkey state targetPubkey | return none
    let targetIndex ← liftAccessor (liftArith (ofNatChecked position.val))
    -- The target is another validator.
    if targetIndex = validatorIndex then return none
    -- The sweep threshold is zero.
    unless request.sweepThreshold = 0 do return none
    -- The target is active, and it has not started to exit.
    let target := state.validators.data[position]
    unless isActiveValidator target (getCurrentEpoch state) do return none
    unless target.exitEpoch = FAR_FUTURE_EPOCH do return none
    -- The target has registered for itself.
    unless registrations.any (fun registration =>
        registration.validatorIndex = targetIndex && registration.targetIndex = targetIndex) do
      return none
    -- The registration holds zero data and names the target.
    return some
      { validatorIndex, pqData := Vector.replicate 80 0, targetIndex, sweepThreshold := 0
        slot := state.slot }

/-- From Heze: the state after a PQ registration request of a validator.

The validator must not have started to exit.

Its credentials must name an execution address, the source address of the request.

The registration it writes then replaces that of the validator, or joins the end of the list. -/
def processValidatorPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .heze ≤ fork) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- The BLS key is that of a validator.
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The validator has not started to exit.
  unless validator.exitEpoch = FAR_FUTURE_EPOCH do return state
  -- Its credentials have the prefix `0x01` or `0x02`, and their address is the source address.
  unless hasExecutionWithdrawalCredential validator do return state
  unless credentialAddress validator.withdrawalCredentials = request.sourceAddress do
    return state
  let some registration ← validatorPqRegistration? state heze validatorIndex request
    | return state
  let registrations := overwriteOrAppend (state.validatorPqRegistrations heze).data
    (·.validatorIndex == validatorIndex) registration
  return { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- From Heze: the state after a PQ registration request of a builder.

The builder must not have started to exit, and the request comes from its execution address.

No registration may hold the same data, not even the builder's own.

The registration then replaces that of the same BLS key, or joins the end of the list. -/
def processBuilderPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .heze ≤ fork) (request : BuilderPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  -- The BLS key is that of a builder.
  let some position := findBuilderByPubkey state gloas request.builderPubkey | return state
  -- Its position fits a builder index, as the specification casts it.
  let _ ← liftAccessor (liftArith (ofNatChecked position.val))
  let builder := (state.builders gloas).data[position]
  -- The builder has not started to exit.
  unless builder.withdrawableEpoch = FAR_FUTURE_EPOCH do return state
  -- The source address of the request is the execution address of the builder.
  unless builder.executionAddress = request.sourceAddress do return state
  -- No registration holds the same data.
  if (state.builderPqRegistrations heze).data.any (·.pqData == request.pqData) then return state
  let registration : BuilderPQRegistration :=
    { builderPubkey := request.builderPubkey, pqData := request.pqData, slot := state.slot }
  let registrations := overwriteOrAppend (state.builderPqRegistrations heze).data
    (·.builderPubkey == request.builderPubkey) registration
  return { state with builderPqRegistrations := fun _ => ⟨registrations⟩ }

end EthLib.Consensus
