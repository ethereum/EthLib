module

public import EthLib.Consensus.Transition.Requests

/-!
# `Consensus.Transition.Preregistrations`

From PQ: the preregistrations of validators and builders, as [EIP-8205] adds them.

A deposit carries no signature from PQ, so the holder of a key first binds its credentials.

A deposit to a key with a record must match it, and uses it up; a record also expires.

[EIP-8205]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- From PQ: whether a pending deposit names a leanXMSS key.

A legacy deposit names the key derived from its BLS key. -/
def isPendingXmssKey (pending : Array PendingDeposit) (pubkey : XMSSPubkey) : Bool :=
  -- Some deposit of the queue names the key.
  pending.any fun deposit => computeDepositPubkey deposit.pubkey.bytes == pubkey

/-- From PQ: the state after a validator preregistration request.

Its record expires `PREREGISTRATION_EXPIRY_EPOCHS` after the current epoch.

A 64-bit overflow of that epoch is an error. -/
def processValidatorPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : ValidatorPreregistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let records := (state.validatorPreregistrations pq).data
  -- The records are below `PREREGISTRATIONS_LIMIT`.
  unless records.size < preset.PREREGISTRATIONS_LIMIT.toNat do return state
  -- The key has no record yet.
  if records.any (·.pubkey == request.pubkey) then return state
  -- No validator has the key, in the request form that the registry holds from PQ.
  if (findValidatorByPubkey state (requestPubkey request.pubkey)).isSome then return state
  -- No pending deposit names the key.
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  if isPendingXmssKey (state.pendingDeposits electra).data request.pubkey then return state
  -- The record joins the end of the list.
  let expiryEpoch ←
    liftAccessor (liftArith
      (addChecked (getCurrentEpoch state) preset.PREREGISTRATION_EXPIRY_EPOCHS))
  let record : ValidatorPreregistration :=
    ⟨request.pubkey, request.withdrawalCredentials, request.vrfRoot, expiryEpoch⟩
  return { state with validatorPreregistrations := fun _ => ⟨records.push record⟩ }

/-- From PQ: the state after a builder preregistration request.

Its record expires `PREREGISTRATION_EXPIRY_EPOCHS` after the current epoch.

A 64-bit overflow of that epoch is an error. -/
def processBuilderPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : BuilderPreregistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let records := (state.builderPreregistrations pq).data
  -- The records are below `PREREGISTRATIONS_LIMIT`.
  unless records.size < preset.PREREGISTRATIONS_LIMIT.toNat do return state
  -- The key has no record yet.
  if records.any (·.pubkey == request.pubkey) then return state
  -- No builder has the key, in the request form that the registry holds from PQ.
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  if (findBuilderByPubkey state gloas (requestPubkey request.pubkey)).isSome then return state
  -- The record joins the end of the list.
  let expiryEpoch ←
    liftAccessor (liftArith
      (addChecked (getCurrentEpoch state) preset.PREREGISTRATION_EXPIRY_EPOCHS))
  let record : BuilderPreregistration :=
    ⟨request.pubkey, request.withdrawalCredentials, expiryEpoch⟩
  return { state with builderPreregistrations := fun _ => ⟨records.push record⟩ }

/-- From PQ: the state after a validator deposit meets the preregistration of its key, if any.

A request with other credentials or another VRF root gives no state: the deposit changes nothing.

A matching request removes the preregistration; before PQ, or without one, nothing changes. -/
def usePreregistration (state : BeaconState preset fork) (request : DepositRequest) :
    Option (BeaconState preset fork) :=
  if pq : .pq ≤ fork then
    let key := computeDepositPubkey request.pubkey.bytes
    let records := (state.validatorPreregistrations pq).data
    match records.find? (·.pubkey == key) with
    | some record =>
      -- The VRF root of the request is the first 32 bytes of its signature field.
      if request.withdrawalCredentials = record.withdrawalCredentials ∧
          (Vector.ofFn fun i : Fin 32 => request.signature[i.val]) = record.vrfRoot then
        -- The other records keep their order.
        some { state with validatorPreregistrations := fun _ =>
          ⟨records.filter (·.pubkey != key)⟩ }
      else none
    | none => some state
  else some state

/-- From PQ: the state without the preregistrations that have expired.

A record holds while the epoch of the latest bid is before its expiry epoch.

The requests of the latest payload apply only in the next block, so a record outlives that payload.

Before PQ nothing changes. -/
def processPreregistrationExpiry (state : BeaconState preset fork) : BeaconState preset fork :=
  if pq : .pq ≤ fork then
    -- The epoch of the slot of the latest bid.
    have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    let epoch := computeEpochAtSlot preset (state.latestExecutionPayloadBid gloas).slot
    -- Each list keeps the records whose expiry epoch is after it, in their order.
    { state with
      validatorPreregistrations := fun _ =>
        ⟨(state.validatorPreregistrations pq).data.filter (epoch < ·.expiryEpoch)⟩
      builderPreregistrations := fun _ =>
        ⟨(state.builderPreregistrations pq).data.filter (epoch < ·.expiryEpoch)⟩ }
  else state

end EthLib.Consensus
