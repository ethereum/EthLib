module

public import EthLib.Consensus.Transition.Requests

/-!
# `Consensus.Transition.PqRegistrations`

At Heze: the PQ registrations of validators and builders that the execution layer requests.

A request that fails one of its conditions changes nothing, and a 64-bit index overflow is an error.

[EIP-8483] defines the two requests.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The first 36 bytes of the PQ data of a validator, meant for a PQ public key. -/
def pqKey (pqData : Vector UInt8 72) : Bytes36 :=
  -- Byte `i` of the key is byte `i` of the data.
  Vector.ofFn fun i => pqData[i.val]

/-- The last 36 bytes of the PQ data of a validator, meant for a VRF root. -/
def pqVrfRoot (pqData : Vector UInt8 72) : Cryptography.Vrf.VRFRoot :=
  -- Byte `i` of the root is byte `36 + i` of the data.
  Vector.ofFn fun i => pqData[36 + i.val]

/-- At Heze: the state after a validator PQ registration request.

The validator must not have started to exit.

Its credentials must name an execution address: prefix `0x01` or `0x02`.

[EIP-8483] accepts only `0x02`; EthLib follows the later consensus rule, which takes both.

The request comes from the address of those credentials.

No other validator has registered the key of the request.

So a validator can keep its key and change the rest of its data.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#validators-without-compounding-withdrawal-credentials
-/
def processValidatorPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- The key is that of a validator.
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The validator has not started to exit.
  unless validator.exitEpoch == FAR_FUTURE_EPOCH do return state
  -- Its credentials name an execution address.
  unless hasExecutionWithdrawalCredential validator do return state
  -- Their last 20 bytes are the source address of the request.
  unless credentialAddress validator.withdrawalCredentials == request.sourceAddress do
    return state
  let registrations := (state.validatorPqRegistrations heze).data
  -- No registration of another validator has the same first 36 bytes of PQ data.
  if registrations.any fun registration =>
      registration.validatorIndex != validatorIndex &&
        pqKey registration.pqData == pqKey request.pqData then
    return state
  let registration : ValidatorPQRegistration := ⟨validatorIndex, request.pqData⟩
  -- A registration of the validator takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.validatorIndex == validatorIndex) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- At Heze: the state after a builder PQ registration request.

The builder must not have started to exit.

The request comes from the execution address of the builder, and its data is not yet registered.
-/
def processBuilderPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) (request : BuilderPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  -- The key is that of a builder.
  let some position := findBuilderByPubkey state gloas request.builderPubkey | return state
  -- The position fits a builder index, as for the other requests of builders.
  let _ ← liftAccessor (liftArith (ofNatChecked position.val))
  let builder := (state.builders gloas).data[position]
  -- The builder has not started to exit.
  unless builder.withdrawableEpoch == FAR_FUTURE_EPOCH do return state
  -- The source address of the request is the execution address of the builder.
  unless builder.executionAddress == request.sourceAddress do return state
  let registrations := (state.builderPqRegistrations heze).data
  -- No registration has the same PQ data.
  if registrations.any (·.pqData == request.pqData) then return state
  let registration : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData⟩
  -- A registration of the key takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.builderPubkey == request.builderPubkey) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with builderPqRegistrations := fun _ => ⟨registrations⟩ }

end EthLib.Consensus
