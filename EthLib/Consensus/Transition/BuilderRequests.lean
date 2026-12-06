module

public import EthLib.Consensus.Builders
public import EthLib.Consensus.Transition.Basic

/-!
# `Consensus.Transition.BuilderRequests`

From Gloas: the deposits and exits of builders that the execution layer requests.

A deposit to a key that no builder has registers a new builder, if its signature is valid.

A deposit to a known key adds to the balance of that builder, with no signature check.

From PQ a deposit first meets the preregistration of its key, if any: other credentials void it.

Only a deposit whose credentials carry the builder prefix counts, a top-up included.

[EIP-8282][prefix] checks the prefix before every other step.

A new builder takes the first index of a builder that has exited and been paid out, if any.

An exit request, sent from the address of a builder, starts the exit of that builder.

The builder must be active and owe nothing, or the request is ignored.

From PQ a deposit names a leanXMSS key and carries no signature that is checked.

A legacy deposit names the key derived from its BLS key, and its new builder exits at once.

A legacy deposit tops up only a builder with the execution address of its credentials.

A 64-bit overflow is an error.

[EIP-8282] adds the two requests to [EIP-7732].

[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
[prefix]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#consensus-layer-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- Whether a deposit message carries the signature of its key, under a domain type.

The domain is at the genesis version, with no validators root, so it holds at every fork. -/
def isValidDepositMessageSignature (config : Config) (checks : SignatureChecks)
    (domainType : DomainType) (pubkey : BLSPubkey) (withdrawalCredentials : Bytes32)
    (amount : Gwei) (signature : BLSSignature) : Except TransitionError Bool := do
  -- The message is the key, the withdrawal credentials and the amount.
  let message : DepositMessage := ⟨pubkey, withdrawalCredentials, amount⟩
  -- The domain at the genesis fork version, with a zero validators root.
  let domain ← liftSsz (computeDomain config domainType)
  let signingRoot ← liftSsz (computeSigningRoot message domain)
  return checks.verify pubkey (packBytes signingRoot) signature

/-- Whether a validator deposit carries the signature of its key, under the deposit domain. -/
def isValidDepositSignature (config : Config) (checks : SignatureChecks) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (signature : BLSSignature) :
    Except TransitionError Bool :=
  isValidDepositMessageSignature config checks DOMAIN_DEPOSIT pubkey withdrawalCredentials amount
    signature

/-- Whether a builder deposit carries the signature of its key, under the builder deposit domain.

Its domain type differs from the deposit domain type of validators. -/
def isValidBuilderDepositSignature (config : Config) (checks : SignatureChecks)
    (request : BuilderDepositRequest) : Except TransitionError Bool :=
  isValidDepositMessageSignature config checks DOMAIN_BUILDER_DEPOSIT request.pubkey
    request.withdrawalCredentials request.amount request.signature

/-- Whether the index of a builder may be given to a new builder. -/
def isReusableBuilder (epoch : Epoch) (builder : Builder) : Bool :=
  -- Its withdrawable epoch is at most the epoch, and its balance is 0.
  builder.withdrawableEpoch ≤ epoch && builder.balance == 0

/-- The index of a new builder: the first reusable one, or the end of the registry. -/
def getIndexForNewBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Nat :=
  -- The first builder reusable at the current epoch, else the size of the registry.
  let builders := (state.builders gloas).data
  (builders.findIdx? (isReusableBuilder (getCurrentEpoch state))).getD builders.size

/-- The state with a new builder at the index for a new builder.

A chosen position of `2^64` or more is an overflow. -/
def addBuilderToRegistry (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (pubkey : BLSPubkey) (version : UInt8) (executionAddress : ExecutionAddress) (amount : Gwei)
    (slot : Slot) : Except TransitionError (BeaconState preset fork) := do
  -- Its deposit epoch is the epoch of the slot, and its withdrawable epoch `FAR_FUTURE_EPOCH`.
  --
  -- From PQ the key is in request form, and its last 32 bytes are the leanXMSS key.
  let builder : Builder :=
    ⟨pubkey, version, executionAddress, amount, computeEpochAtSlot preset slot,
      FAR_FUTURE_EPOCH, Builder.xmssPubkeyAt fork pubkey⟩
  let builders := (state.builders gloas).data
  let index := getIndexForNewBuilder state gloas
  let _ ← liftAccessor (liftArith (ofNatChecked index))
  -- A reused index takes the new builder in place.
  if inside : index < builders.size then return state.putBuilder gloas index inside builder
  -- Else the builder is appended.
  else
    let builders : Builders fork := ⟨builders.push builder⟩
    return { state with builders := fun _ => builders }

/-- The position of the first builder with a key in the registry, if any. -/
def findBuilderByPubkey (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (pubkey : BLSPubkey) : Option (Fin (state.builders gloas).data.size) :=
  -- The first position whose builder has the key.
  (state.builders gloas).data.findFinIdx? (·.pubkey == pubkey)

/-- The address that the withdrawal credentials of a builder name: their last 20 bytes. -/
def credentialAddress (credentials : Bytes32) : ExecutionAddress :=
  -- Byte `i` of the address is byte `i + 12` of the credentials.
  Vector.ofFn fun i => credentials[i.val + 12]

/-- From PQ: the state after a builder deposit meets the preregistration of its key, if any.

A request with other credentials gives no state: the deposit changes nothing.

A matching request removes the preregistration; before PQ, or without one, nothing changes. -/
def useBuilderPreregistration (state : BeaconState preset fork) (request : BuilderDepositRequest) :
    Option (BeaconState preset fork) :=
  if pq : .pq ≤ fork then
    let key := computeDepositPubkey request.pubkey.bytes
    let records := (state.builderPreregistrations pq).data
    match records.find? (·.pubkey == key) with
    | some record =>
      if request.withdrawalCredentials = record.withdrawalCredentials then
        -- The other records keep their order.
        some { state with builderPreregistrations := fun _ =>
          ⟨records.filter (·.pubkey != key)⟩ }
      else none
    | none => some state
  else some state

/-- The state after a builder deposit with the builder prefix, once its preregistration is met.

[EIP-8282] states the registration and the top-up.

[EIP-8530] states the changes from PQ.

A change to EIP-8530 proposes the check of the address on a legacy top-up.

That change is [ethereum/EIPs#12817][pr].

[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
[pr]: https://github.com/tcoratger/EIPs/blob/12ff5c07f9b1db0d14515708a349c27758c68a13/EIPS/eip-8530.md#execution-requests
-/
def applyBuilderDeposit (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (request : BuilderDepositRequest) : Except TransitionError (BeaconState preset fork) := do
  -- The key in the form of the registry; from PQ a legacy BLS key names its derived key.
  match findBuilderByPubkey state gloas (depositRegistryKey fork request.pubkey) with
  | none =>
    -- A new key registers a payload builder if the signature is accepted, and else changes nothing.
    --
    -- Before PQ it must be valid under the builder deposit domain; from PQ none is checked.
    if ← (if .pq ≤ fork then pure true else isValidBuilderDepositSignature config checks request)
    then
      let added ← addBuilderToRegistry state gloas (depositRegistryKey fork request.pubkey)
        PAYLOAD_BUILDER_VERSION (credentialAddress request.withdrawalCredentials) request.amount
        state.slot
      -- From PQ the builder of a legacy deposit starts to exit at once, so the sweep refunds it.
      if .pq ≤ fork ∧ isLegacyPubkey request.pubkey.bytes then
        let index ← liftAccessor (liftArith (ofNatChecked (getIndexForNewBuilder state gloas)))
        liftAccessor (initiateBuilderExit config added gloas index)
      else return added
    else return state
  | some index =>
    let _ ← liftAccessor (liftArith (ofNatChecked index.val))
    let builder := (state.builders gloas).data[index]
    -- From PQ a legacy deposit tops up only a builder with the same execution address.
    if .pq ≤ fork ∧ isLegacyPubkey request.pubkey.bytes ∧
        credentialAddress request.withdrawalCredentials ≠ builder.executionAddress then
      return state
    -- Let `e` be the current epoch.
    --
    -- A builder that has exited with a balance of 0 gets the withdrawable epoch `e + D`.
    --
    -- Here `D` is `MIN_BUILDER_WITHDRAWABILITY_DELAY`.
    let withdrawableEpoch ←
      if builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH ∧ builder.balance = 0 then
        liftAccessor (liftArith
          (addChecked (getCurrentEpoch state) config.MIN_BUILDER_WITHDRAWABILITY_DELAY))
      else pure builder.withdrawableEpoch
    -- A known key adds the amount to the balance of its builder.
    let balance ← liftAccessor (liftArith (addChecked builder.balance request.amount))
    return state.putBuilder gloas index index.isLt { builder with withdrawableEpoch, balance }

/-- The state after a builder deposit.

[EIP-8282] states the deposit, and [EIP-8205] the preregistration from PQ.

[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-8205]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md
-/
def processBuilderDepositRequest (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (request : BuilderDepositRequest) : Except TransitionError (BeaconState preset fork) := do
  -- A deposit whose credentials lack the builder prefix changes nothing, a top-up included.
  if isBuilderWithdrawalCredential request.withdrawalCredentials = false then return state
  -- From PQ a preregistration of the key binds its credentials.
  --
  -- A request with other credentials changes nothing, and else it uses the preregistration up.
  let some state := useBuilderPreregistration state request | return state
  applyBuilderDeposit config checks state gloas request

/-- The state after a builder exit request, as [EIP-8282] specifies.

A request that fails one of its conditions changes nothing.

From PQ the request names the builder by the last 32 bytes of its key.

[EIP-8530] ignores legacy withdrawal and consolidation requests; it names no such rule for exits.

[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/
def processBuilderExitRequest (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (request : BuilderExitRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- The key is that of a builder; from PQ its first 16 bytes are not read, legacy or not.
  let some index := findBuilderByPubkey state gloas (builderExitRegistryKey fork request.pubkey)
    | return state
  let builderIndex ← liftAccessor (liftArith (ofNatChecked index.val))
  let builder := (state.builders gloas).data[index]
  -- The builder is active.
  unless ← liftAccessor (isActiveBuilder state gloas builderIndex) do return state
  -- The source address of the request is the execution address of the builder.
  unless builder.executionAddress = request.sourceAddress do return state
  -- The builder owes nothing.
  unless (← liftAccessor (getPendingBalanceToWithdrawForBuilder state gloas builderIndex)) = 0 do
    return state
  -- It then starts to exit.
  liftAccessor (initiateBuilderExit config state gloas builderIndex)

end EthLib.Consensus
