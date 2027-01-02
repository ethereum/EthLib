module

public import EthLib.Base.ChainConfig.Basic
public import EthLib.Engine.Block
public import EthLib.Engine.Json
public import EthLib.Engine.TransitionConfiguration
public import EthLib.Execution.Blocks.Transition

/-!
# `Engine.NewPayload`

The checks of `engine_newPayload`, versions 1 to 5, and the status that each payload gets.

Sources, at commit `074c220` of execution-apis:

- versions [1][v1], [2][v2], [3][v3], [4][v4] and [5][v5] of the method
- the updates of earlier versions by [Cancun][cancun], [Prague][prague] and [Osaka][osaka]
- the update of version 4 by [Amsterdam][amsterdam]

The Engine API's [Bogota file][bogota] holds EIP-7805 and ends Amsterdam's versions at Bogota.

Heze holds no EIP-7805: the Hegotá meta EIP [schedules][eip-8081] EIP-8015, EIP-8365 and EIP-8483.

The [heze-devnet-0 note][devnet] activates Heze at Bogota's time and keeps Amsterdam's versions.

EthLib follows the note: version 5 takes Heze.

The note reads "The Engine API stays at Amsterdam's versions", naming versions 5 and 4.

[v1]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_newpayloadv1
[v2]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/shanghai.md#engine_newpayloadv2
[cancun]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/cancun.md#update-the-methods-of-previous-forks
[v3]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/cancun.md#engine_newpayloadv3
[prague]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/prague.md#update-the-methods-of-previous-forks
[v4]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/prague.md#engine_newpayloadv4
[osaka]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/osaka.md#prague-api
[amsterdam]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#update-the-methods-of-previous-forks
[v5]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_newpayloadv5
[devnet]: https://notes.ethereum.org/@ethpandaops/heze-devnet-0
[bogota]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/bogota.md#amsterdam-api
[eip-8081]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8081.md#eips-scheduled-for-inclusion
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Engine.Json
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Rpc (withdrawal versionedHash versionedHashJson)
open EthLib.Cryptography.Kzg (VersionedHash)

/-- Whether a version of the method takes payloads of a fork. -/
def acceptsNewPayloadFork (version : Nat) (fork : Fork) : Bool :=
  -- A step names the version of the method, as in version 3, step 2.
  --
  -- The Engine API calls the execution side of Glamsterdam by the name Amsterdam.
  match version with
  -- Version 1 states no range of forks for the execution layer.
  --
  -- Version 2, step 3 binds only the consensus layer: from Shanghai it calls version 2 instead.
  --
  -- EthLib takes that window, Paris only, and its answer outside it, `-38005`, is EthLib's choice.
  | 1 => fork == .paris
  -- Version 2: the forks before Cancun, by the update in `cancun.md`, here Paris and Shapella.
  --
  -- Version 2, step 3 moves payloads from Shanghai on to version 2.
  | 2 => fork == .paris || fork == .shapella
  -- Version 3, step 2: the time frame of Cancun, here Dencun.
  | 3 => fork == .dencun
  -- Version 4, step 1: the time frame of Prague, here Pectra.
  --
  -- The update by Osaka widens step 1 to the time frame of Prague or Osaka, here Fusaka too.
  --
  -- The update by Amsterdam rejects payloads from Amsterdam on.
  --
  -- So here it takes every fork from Pectra before Glamsterdam, BPO1 to BPO5 included.
  | 4 => decide (.pectra ≤ fork) && decide (fork < .glamsterdam)
  -- Version 5, step 1: the time frame of Amsterdam, here Glamsterdam.
  --
  -- The heze-devnet-0 note keeps version 5 for Heze, despite the bound of the Bogota file.
  --
  -- No source names a later fork, so the version stops at Heze.
  | 5 => decide (.glamsterdam ≤ fork) && decide (fork ≤ .heze)
  -- No other version of the method exists.
  | _ => false

/-- The number of parameters of a version of the method. -/
def newPayloadParamCount (version : Nat) : Nat :=
  -- Versions 4 and 5 take four parameters, and version 3 three.
  --
  -- Versions 1 and 2 take one, the payload.
  if version ≥ 4 then 4 else if version = 3 then 3 else 1

/-- Whether a version of the method takes a version of the payload structure.

Version 5 reads its structure, version 4, with its own decoder. -/
def acceptsNewPayloadStructure (version layout : Nat) : Bool :=
  match version with
  -- Version 1 takes `ExecutionPayloadV1`.
  | 1 => layout == 1
  -- Version 2 takes `ExecutionPayloadV1` or `ExecutionPayloadV2`.
  --
  -- Which of the two the fork needs is checked once the fork is known.
  | 2 => layout == 1 || layout == 2
  -- Versions 3 and 4 take `ExecutionPayloadV3`, and another version fails the fork check later.
  | _ => layout == 3

/-- The payload of a version of the method, with its access list and its slot from version 5. -/
def payloadParam (version : Nat) (j : Json) :
    Decode (AnyPayload × Option (ByteArray × UInt64)) := do
  if version ≥ 5 then
    -- Version 5 takes `ExecutionPayloadV4`, which appends `blockAccessList` and `slotNumber`.
    --
    -- Version 5, step 2: a missing `blockAccessList` is an invalid parameter, `-32602`.
    --
    -- A missing `slotNumber` is `-32602` too, by the strict match of version 3, step 1.
    let (any, blockAccessList, slotNumber) ← payloadV4 j
    return (any, some (blockAccessList, slotNumber))
  else
    let any ← anyPayload j
    -- Another structure than the version takes is an invalid parameter, `-32602`.
    --
    -- Version 2 and step 1 of version 3 state that code, and EthLib gives it for version 1 too.
    unless acceptsNewPayloadStructure version any.version do
      invalid s!"payload: version {any.version} of the structure"
    return (any, none)

/-- The parameters of a version of the method, each decoded. -/
def newPayloadParams (version : Nat) (params : Json) :
    Decode (AnyPayload × Option (ByteArray × UInt64) × Option (List VersionedHash) ×
      Option Hash32 × Option (List ByteArray)) := do
  -- Version 3, step 1: the parameters strictly match those of the version, or `-32602`.
  --
  -- A `null` value counts as not provided, so it fails the match too.
  --
  -- Versions 1 and 2 state no such step, and EthLib checks them the same way.
  let params ← match params with
    | .arr items => pure items.toList
    | _ => invalid "params: not an array"
  unless params.length == newPayloadParamCount version ∧ params.all (!·.isNull) do
    invalid s!"params: not {newPayloadParamCount version} values"
  let param (i : Nat) : Except EngineError Json :=
    match params[i]? with
    | some j => pure j
    | none => invalid s!"params: no value {i}"
  -- Parameter 1: the payload, with its access list and its slot from version 5.
  let (any, amsterdam) ← payloadParam version (← param 0)
  -- Parameter 2, from version 3: `expectedBlobVersionedHashes`, an array of 32-byte data.
  let hashes ← if version ≥ 3 then
    some <$> array "expectedBlobVersionedHashes"
      (versionedHash "versioned hash" (upper := true)) (← param 1)
    else pure none
  -- Parameter 3, from version 3: `parentBeaconBlockRoot`, 32 bytes of data.
  let beaconRoot ← if version ≥ 3 then
    some <$> fixedBytes "parentBeaconBlockRoot" 32 (← param 2) (upper := true) else pure none
  -- Parameter 4, from version 4: `executionRequests`, an array of data.
  let requests ← if version ≥ 4 then
    some <$> array "executionRequests" (bytes "request" (upper := true)) (← param 3)
    else pure none
  return (any, amsterdam, hashes, beaconRoot, requests)

/-- The parameters of a version of the method as JSON, in the order that the version takes. -/
def newPayloadParamsJson {fork : Fork} (version : Nat) (payload : ExecutionPayload fork)
    (amsterdam : Option (ByteArray × UInt64)) (hashes : List VersionedHash) (beaconRoot : Hash32)
    (requests : List ByteArray) : Json :=
  -- The consensus layer writes the parameters of each version as JSON, in this order.
  --
  -- A valid request has a version that takes the fork of the payload.
  --
  -- It gives the access list and the slot exactly from version 5.
  --
  -- Parameter 1: `ExecutionPayloadV4` with a list and a slot, else the structure of the fork.
  let payload := match amsterdam with
    | some (accessList, slot) => executionPayloadV4Json payload accessList slot
    | none => executionPayloadJson payload
  -- Parameters 2 and 3 from version 3, then parameter 4 from version 4.
  .arr ([payload] ++
    (if 3 ≤ version then [listJson versionedHashJson hashes, dataJson beaconRoot.toList]
      else []) ++
    (if 4 ≤ version then [listJson (dataJson ·.data.toList) requests] else [])).toArray

/-- Whether request lists have more than one byte each, with strictly increasing types. -/
def validRequests : List ByteArray → Bool
  -- Version 4, parameter 4: with no element, the array is `[]`.
  | [] => true
  -- Version 4, step 3: an element of 1 byte or shorter is an invalid parameter.
  | [r] => r.size > 1
  | r :: s :: rest =>
    match r[0]?, s[0]? with
    -- Each element is longer than 1 byte, and its first byte is its type.
    --
    -- The types strictly increase, so no element is out of order and no two share a type.
    | some a, some b => r.size > 1 && s.size > 1 && a < b && validRequests (s :: rest)
    -- An empty element has no type, and is too short.
    | _, _ => false

/-- A payload that passed the checks of a version of the method: the block at its fork. -/
structure CheckedBlock (version : Nat) where
  /-- The fork of the payload. -/
  fork : Fork
  /-- The version takes payloads of the fork. -/
  accepted : acceptsNewPayloadFork version fork = true
  /-- The block of the payload. -/
  block : Block fork Transaction

/-- A payload that the checks before execution reject: its status and the reason. -/
structure RejectedPayload where
  /-- The payload status, `INVALID` or `INVALID_BLOCK_HASH`. -/
  payloadStatus : PayloadStatus
  /-- Why the payload is invalid. -/
  reason : PayloadError
  deriving DecidableEq, Repr

/-- The answer of `engine_newPayload`: the payload status, and why the payload is invalid. -/
structure NewPayloadAnswer where
  /-- The payload status. -/
  payloadStatus : PayloadStatus
  /-- Why the payload is invalid, when a check gives a reason. -/
  reason : Option PayloadError
  deriving DecidableEq, Repr

/-- A valid payload that a chain imports: its block, and the state after it. -/
structure ImportedPayload where
  /-- The block of the payload, as the new last recent block of the chain. -/
  block : RecentBlock
  /-- The state after the block. -/
  postState : Execution.State.State

/-- The answer of `engine_newPayload` on a chain, with the payload that it imports. -/
structure NewPayloadOnChainAnswer where
  /-- The payload status. -/
  payloadStatus : PayloadStatus
  /-- Why the payload is invalid, when a check gives a reason. -/
  reason : Option PayloadError
  /-- The payload that the chain imports, when it is valid. -/
  imported : Option ImportedPayload

/-- The status and the reason of an answer on a chain, without the payload that it imports. -/
def NewPayloadOnChainAnswer.toAnswer (answer : NewPayloadOnChainAnswer) : NewPayloadAnswer :=
  { payloadStatus := answer.payloadStatus, reason := answer.reason }

/-- The checks of a version of the method, under a chain configuration, before execution.

The result is a JSON-RPC error, the invalid status with its reason, or the block of the payload. -/
def checkNewPayload (config : ChainConfig) (version : Nat) (params : Json) :
    Except EngineError (Except RejectedPayload (CheckedBlock version)) := do
  -- The parameters of the version, or `-32602`.
  let (any, amsterdam, hashes, beaconRoot, requests) ← newPayloadParams version params
  -- Version 4, step 3: an element out of order, too short or of a repeated type is `-32602`.
  --
  -- Version 5 follows the specification of version 4, so the rule holds for it too.
  if let some requests := requests then
    unless validRequests requests do invalid "executionRequests: out of order or too short"
  -- The fork of the payload is the active fork at its number and its timestamp.
  --
  -- The source reads the timestamp alone, and EthLib reads the number too for forks by block.
  let number := any.common.blockNumber.toNat
  let timestamp := any.common.timestamp.toNat
  -- A payload before every fork is an unsupported fork too.
  let some fork := config.activeFork number timestamp | throw (.unsupportedFork none)
  -- The version takes the fork of the payload, or `-38005`.
  if hAccepted : acceptsNewPayloadFork version fork = true then
    -- The structure of the fork, or `-32602`.
    --
    -- Version 2: `ExecutionPayloadV1` before Shanghai, and `ExecutionPayloadV2` from it.
    let payload ← any.atFork fork
    -- Parameter 3 is given exactly from Dencun, and parameter 4 exactly from Pectra.
    --
    -- The access list and the slot are given exactly from Glamsterdam.
    --
    -- These hold once the version takes the fork.
    let beacon ← sinceOfOption (f := .dencun) "parentBeaconBlockRoot" beaconRoot
    let requests ← sinceOfOption (f := .pectra) "executionRequests" requests
    let accessList ← sinceOfOption (f := .glamsterdam) "blockAccessList" (amsterdam.map (·.1))
    let slot ← sinceOfOption (f := .glamsterdam) "slotNumber" (amsterdam.map (·.2))
    -- Version 1 defines the statuses.
    --
    -- Version 1, step 6: a failed check of the payload alone is `INVALID`, with a null hash.
    let invalidStatus (e : PayloadError) : RejectedPayload :=
      match e with
      -- A failed block hash is `INVALID_BLOCK_HASH` in version 1.
      --
      -- Version 2, step 2: `INVALID` supplants it.
      | .wrongBlockHash .. =>
        { payloadStatus :=
            { status := if version = 1 then .invalidBlockHash else .invalid
              latestValidHash := none }
          reason := e }
      | _ => { payloadStatus := { status := .invalid, latestValidHash := none }, reason := e }
    -- Version 1, steps 1 and 2, with the additions of versions 4 and 5: the block of the payload.
    --
    -- The module of the block marks those steps.
    match payload.toBlock beacon requests accessList slot with
    | .error e => return .error (invalidStatus e)
    | .ok block =>
      -- Version 3, step 3.1: the actual array is the versioned hashes of the blob transactions.
      --
      -- Without blob transactions it is `[]`, which the expected array must then be.
      --
      -- Step 3.2: `INVALID` with a null hash when the expected and the actual arrays differ.
      --
      -- EthLib runs it after the block hash, so only the reason differs from the source's order.
      if let some hashes := hashes then
        if block.blobVersionedHashes ≠ hashes then
          let actual := block.blobVersionedHashes
          return .error (invalidStatus (.wrongVersionedHashes hashes actual))
      return .ok { fork, accepted := hAccepted, block }
  else throw (.unsupportedFork (some fork))

/-- The status of `engine_newPayload` from an execution layer without the parent's state. -/
def newPayloadWithoutState (config : ChainConfig) (version : Nat) (params : Json) :
    Except EngineError NewPayloadAnswer := do
  match ← checkNewPayload config version params with
  -- Version 1, step 6: a payload that fails the checks is `INVALID` or `INVALID_BLOCK_HASH`.
  | .error rejected =>
    return { payloadStatus := rejected.payloadStatus, reason := some rejected.reason }
  -- Steps 3 and 6: validation needs the parent's state, which is missing, so `SYNCING`.
  --
  -- EthLib never answers `ACCEPTED` here, which needs the ancestors of the payload.
  | .ok _ =>
    return { payloadStatus := { status := .syncing, latestValidHash := none }, reason := none }

/-- Whether the parent of a payload passes the terminal block check, given its total difficulty.

The check is step 2 of the payload validation of Paris.

It follows the [transition block validity][eip3675] of EIP-3675.

[eip3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#transition-block-validity
-/
def passesTerminalCheck (transition : TransitionConfiguration) (totalDifficulty : Nat)
    (parent : RecentBlock) : Bool :=
  -- A parent from Paris on is no block of proof of work, so it passes.
  --
  -- A total below the difficulty is not that of a real chain, so such a parent fails.
  decide (.paris ≤ parent.fork) || (decide (parent.header.difficulty ≤ totalDifficulty) &&
    -- EIP-3675: a terminal PoW block has a total difficulty of at least the terminal one.
    --
    -- Its own parent has a total below it, its total minus its difficulty.
    isTerminalPowBlock transition totalDifficulty (totalDifficulty - parent.header.difficulty))

/-- The status of `engine_newPayload` from an execution layer that holds the parent's state.

It runs the [payload validation][validation] of Paris.

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
-/
def newPayloadOnChain (transition : TransitionConfiguration) (totalDifficulty : Nat)
    (chain : BlockChain) (version : Nat) (params : Json) :
    Except EngineError NewPayloadOnChainAnswer := do
  -- The answer while the payload is syncing: no reason, and no payload to import.
  let syncing : NewPayloadOnChainAnswer :=
    { payloadStatus := { status := .syncing, latestValidHash := none }
      reason := none
      imported := none }
  match ← checkNewPayload chain.config version params with
  -- Version 1, step 6: a payload that fails the checks is `INVALID` or `INVALID_BLOCK_HASH`.
  | .error rejected =>
    return { payloadStatus := rejected.payloadStatus
             reason := some rejected.reason
             imported := none }
  | .ok checked =>
    let header := checked.block.header
    -- The chain holds the state after its last recent block, whose total difficulty is given.
    --
    -- Steps 3 and 6: without the parent's state, the payload is `SYNCING`.
    let some parent := chain.recent.getLast?
      | return syncing
    -- The chain holds only the state after its last block, so another parent is `SYNCING` too.
    --
    -- The method holds no invalid block, so a child of an invalid payload is syncing here.
    --
    -- A node that keeps its invalid blocks answers that such a child is invalid.
    unless parent.header.hash.toOption = some header.parentHash do
      return syncing
    -- Payload validation, step 2: the most recent PoW ancestor satisfies the terminal conditions.
    --
    -- Else `INVALID`, with the zero hash as the latest valid hash.
    --
    -- Only a PoW parent is checked: the chain is taken as valid, its terminal block included.
    --
    -- Version 2, step 1 lets a node skip the check, and EthLib runs it for every version.
    unless passesTerminalCheck transition totalDifficulty parent do
      return { payloadStatus := { status := .invalid, latestValidHash := some 0 }
               reason := some (.invalidTerminalBlock header.parentHash)
               imported := none }
    -- Version 1, step 4 and payload validation, step 3: the block runs on the parent's state.
    --
    -- No seal check: the block validity of EIP-3675 removes the Ethash checks.
    match stateTransition chain checked.block (checkSeal := false) with
    -- Payload validation, step 3: `VALID`, with the block hash of the payload as latest valid hash.
    --
    -- A valid payload also gives its block, as the new last recent block, and the state after it.
    | .ok post =>
      return { payloadStatus := { status := .valid, latestValidHash := header.hash.toOption }
               reason := none
               imported := some
                 { block := { fork := checked.fork, header, ommers := [] }, postState := post } }
    -- An execution that aborts, such as on missing code, gives no verdict, so `SYNCING`.
    | .error (.aborted _) => return syncing
    -- Payload validation, step 3: `INVALID`, with the latest valid ancestor, here the parent.
    --
    -- A parent before Paris is a PoW block, so the hash is zero.
    | .error e =>
      let ancestor : Hash32 := if parent.fork < .paris then 0 else header.parentHash
      return { payloadStatus := { status := .invalid, latestValidHash := some ancestor }
               reason := some (.invalidBlock e)
               imported := none }

end EthLib.Engine
