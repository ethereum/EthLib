module

public import EthLib.Consensus.Transition.Requests

/-!
# `Consensus.Transition.PqRegistrations`

At Heze: the PQ registrations of validators and builders that the execution layer requests.

A request that fails one of its conditions changes nothing, and a 64-bit index overflow is an error.

[EIP-8483] defines the two requests.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The first 36 bytes of some PQ data, for the leanXMSS key of a validator or of a builder.

The data starts with a 40-byte key slot, and a leanXMSS key here has 36 bytes. -/
def pqKey {n : Nat} (pqData : Vector UInt8 n) (long : 36 ≤ n := by decide) : Bytes36 :=
  -- Byte `i` of the key is byte `i` of the data.
  Vector.ofFn fun i => pqData[i.val]'(by omega)

/-- The 36 bytes of the PQ data of a validator after its 40-byte key slot, for a VRF root. -/
def pqVrfRoot (pqData : Vector UInt8 80) : Cryptography.Vrf.VRFRoot :=
  -- Byte `i` of the root is byte `40 + i` of the data.
  Vector.ofFn fun i => pqData[40 + i.val]

/-- The target of a consolidation, if the first 32 bytes of the PQ data are zero.

The target is the BLS key in the last 48 bytes of the data. -/
def consolidationTarget (pqData : Vector UInt8 80) : Option Cryptography.Bls.BLSPubkey :=
  if (Vector.ofFn fun i : Fin 32 => pqData[i.val]) == Vector.replicate 32 0 then
    -- Byte `i` of the key is byte `32 + i` of the data.
    some ⟨Vector.ofFn fun i => pqData[32 + i.val]⟩
  else none

/-- At Heze: the registration that a validator PQ registration request writes, if it writes one.

A request that names no target registers its data, unless another validator has its key.

A consolidation names another validator, active at the epoch, which has registered for itself.

Its sweep threshold is zero, and it registers zero data with that validator as its target.

Both record the slot. -/
def validatorPqRegistration? (validators : Array Validator)
    (registrations : Array ValidatorPQRegistration) (slot : Slot) (epoch : Epoch)
    (validatorIndex : ValidatorIndex) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (Option ValidatorPQRegistration) := do
  match consolidationTarget request.pqData with
  | none =>
    -- No registration of another validator has the same first 36 bytes of PQ data.
    --
    -- EIP-8483 compares the 40-byte key slot; the leanXMSS key here has its first 36 bytes.
    if registrations.any fun registration =>
        registration.validatorIndex != validatorIndex &&
          pqKey registration.pqData == pqKey request.pqData then
      return none
    -- The validator is its own target.
    return some ⟨validatorIndex, request.pqData, validatorIndex, request.sweepThreshold, slot⟩
  | some targetPubkey =>
    -- The target is a validator.
    let some position := validators.findFinIdx? (·.pubkey == targetPubkey) | return none
    let targetIndex ← liftAccessor (liftArith (ofNatChecked position.val))
    -- The target is another validator.
    if targetIndex == validatorIndex then return none
    -- The sweep threshold is zero.
    unless request.sweepThreshold == 0 do return none
    -- The target is active.
    unless isActiveValidator validators[position] epoch do
      return none
    -- The target has registered for itself.
    unless registrations.any (fun registration =>
        registration.validatorIndex == targetIndex &&
          registration.targetIndex == targetIndex) do
      return none
    -- The registration holds zero data and names the target.
    return some ⟨validatorIndex, Vector.replicate 80 0, targetIndex, 0, slot⟩

/-- At Heze: the state after a validator PQ registration request.

The validator must not have started to exit.

Its credentials must name an execution address: prefix `0x01` or `0x02`, as [EIP-8483] allows.

The request comes from the address of those credentials.

Then the request writes the registration above, if any, over the one of the validator.

So a validator can keep its key and change the rest of its data, or consolidate later.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#validators-without-execution-withdrawal-credentials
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
  let some registration ← validatorPqRegistration? state.validators.data registrations state.slot
    (getCurrentEpoch state) validatorIndex request | return state
  -- A registration of the validator takes the new one, and otherwise a new one joins the end.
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
  -- The registration records the current slot.
  let registration : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData, state.slot⟩
  -- A registration of the key takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.builderPubkey == request.builderPubkey) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with builderPqRegistrations := fun _ => ⟨registrations⟩ }

end EthLib.Consensus
