module

public import EthLib.Consensus.BuilderApi

/-!
# `Consensus.BuilderApi.Registration`

From Bellatrix to Fulu, a validator registers its fee recipient and gas limit with each builder.

A builder keeps a registration only when five rules hold.

The source keeps only the message of a registration, and EthLib keeps it with its signature.

The [Relay API] serves the signed registration of each upcoming proposer, so a relay needs both.

The [builder specification] gives the rules, and [`validators.yaml`] the 200 and 400 responses.

The rules hold at any fork, and the exports take them from Bellatrix to Fulu only.

[builder specification]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/bellatrix/builder.md#process_registration
[`validators.yaml`]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/apis/builder/validators.yaml
[Relay API]: https://github.com/flashbots/relay-specs/blob/a4e0a50d9d46bfe881fd74cc7e0db366371f4eed/types/responses.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- How far ahead of the builder's clock a registration may be, in seconds.

The [Bellatrix builder specification][time] sets it, §Constants, Time parameters.

[time]: https://github.com/ethereum/builder-specs/blob/fdd16ac22577b012460588fef7c9e3e5f816c320/specs/bellatrix/builder.md#time-parameters -/
def MAX_REGISTRATION_LOOKAHEAD : UInt64 := 10

/-- Whether a validator is pending in an epoch: its activation comes later.

It reads only the activation epoch, not the queue of pending deposits. -/
def isPendingForRegistration (validator : Validator) (epoch : Epoch) : Bool :=
  -- Pending in an epoch: the activation epoch is after it.
  epoch < validator.activationEpoch

/-- Whether a validator may register: active or pending in the current epoch of the state. -/
def isEligibleForRegistration (state : BeaconState preset fork) (validator : Validator) : Bool :=
  let epoch := getCurrentEpoch state
  -- Active or pending in the current epoch.
  isActiveValidator validator epoch || isPendingForRegistration validator epoch

/-- Why a builder refuses a registration. -/
inductive RegistrationError where
  /-- No validator of the state has the key that the error gives. -/
  | unknownValidator (pubkey : BLSPubkey)
  /-- The validator is neither active nor pending in the current epoch.

  The error gives the key of the validator and the current epoch. -/
  | notEligible (pubkey : BLSPubkey) (epoch : Epoch)
  /-- The builder's clock plus the lookahead does not fit in 64 bits.

  The error gives the time of the clock and the lookahead, in seconds. -/
  | clockOverflow (now lookahead : UInt64)
  /-- The time of the registration is too far ahead of the builder's clock.

  The error gives the time of the registration, the time of the clock and the lookahead. -/
  | tooFarInFuture (timestamp now lookahead : UInt64)
  /-- The time of the registration is earlier than that of the one the builder keeps.

  The error gives the time of the registration, then the time of the kept one. -/
  | olderThanPrevious (timestamp previous : UInt64)
  /-- The signature does not verify against the validator key that the error gives. -/
  | badSignature (pubkey : BLSPubkey)
  /-- The signing root cannot be computed. -/
  | rootFailed (fault : Err)
  deriving DecidableEq, Repr

/-- The signed registrations that a builder keeps, one for each key.

The source keeps only the message, and the registry keeps the signature with it. -/
structure Registry where
  /-- The signed registrations; the first one for a key is the one the builder keeps. -/
  entries : List SignedValidatorRegistrationV1 := []

namespace Registry

/-- The signed registration that the builder keeps for a key, if any. -/
def find? (registry : Registry) (pubkey : BLSPubkey) : Option SignedValidatorRegistrationV1 :=
  registry.entries.find? (·.message.pubkey = pubkey)

/-- The registry that keeps a signed registration in place of the one for the same key. -/
def insert (registry : Registry) (signed : SignedValidatorRegistrationV1) : Registry :=
  -- The new registration first, and the one kept for its key dropped.
  ⟨signed :: registry.entries.filter (·.message.pubkey ≠ signed.message.pubkey)⟩

end Registry

/-- The validator of the state with a key, the first one when several share it. -/
def validatorOfPubkey? (state : BeaconState preset fork) (pubkey : BLSPubkey) : Option Validator :=
  -- The source takes the first index of the key among the keys of the validators.
  state.validators.data.toList.find? (·.pubkey = pubkey)

/-- The validator of a key, when the state has it and it is active or pending.

These are the first two rules of a builder, the ones that read the state. -/
def checkRegistrationState (state : BeaconState preset fork) (pubkey : BLSPubkey) :
    Except RegistrationError Validator := do
  -- The key corresponds to a registered validator: a validator of the state has it.
  let some validator := validatorOfPubkey? state pubkey | throw (.unknownValidator pubkey)
  -- The validator is eligible: active or pending in the current epoch.
  unless isEligibleForRegistration state validator do
    throw (.notEligible pubkey (getCurrentEpoch state))
  return validator

/-- Whether a builder keeps a signed registration, checked at a time of its clock in seconds.

The rules run in the order of the source, so the first that fails names the error. -/
def processRegistration (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (registry : Registry)
    (signed : SignedValidatorRegistrationV1) (now : UInt64) : Except RegistrationError Unit := do
  let registration := signed.message
  -- The rules that read the state: a known key, of a validator active or pending.
  let _ ← checkRegistrationState state registration.pubkey
  -- Not a step of its own: the source adds the lookahead to the clock in 64 bits.
  --
  -- That sum fails at 2^64 or more.
  unless now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat < 2 ^ 64 do
    throw (.clockOverflow now MAX_REGISTRATION_LOOKAHEAD)
  -- The timestamp is not too far in the future: at most the clock plus the lookahead.
  unless registration.timestamp.toNat ≤ now.toNat + MAX_REGISTRATION_LOOKAHEAD.toNat do
    throw (.tooFarInFuture registration.timestamp now MAX_REGISTRATION_LOOKAHEAD)
  -- The timestamp is not less than that of the registration kept for the key, if any.
  if let some previous := registry.find? registration.pubkey then
    unless previous.message.timestamp ≤ registration.timestamp do
      throw (.olderThanPrevious registration.timestamp previous.message.timestamp)
  -- The signature of the registration verifies.
  match verifyRegistrationSignature config checks signed with
  | .error fault => throw (.rootFailed fault)
  | .ok false => throw (.badSignature registration.pubkey)
  | .ok true => pure ()

/-- The status of a request that registers one validator: 200 when kept, 400 otherwise. -/
def registerValidatorStatus (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (registry : Registry)
    (signed : SignedValidatorRegistrationV1) (now : UInt64) : Nat :=
  match processRegistration config checks state registry signed now with
  -- The API: 200 for a valid registration, and 400 for an invalid one.
  | .ok () => 200
  | .error _ => 400

end EthLib.Consensus.BuilderApi
