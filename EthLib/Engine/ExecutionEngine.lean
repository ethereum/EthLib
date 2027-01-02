module

public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Transition.Execution
public import EthLib.Engine.NewPayload

/-!
# `Engine.ExecutionEngine`

The execution layer of the beacon chain, built from the checks of `engine_newPayload`.

Sources, at commit `074c220` of execution-apis:

- versions [1][v1], [2][v2], [3][v3], [4][v4] and [5][v5] of the method
- the [payload validation][validation] of Paris
- the updates of version 4 by [Osaka][v4-osaka] and [Amsterdam][v4-amsterdam]
- the [heze-devnet-0 note][devnet], which keeps version 5 for Heze

[v1]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_newpayloadv1
[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[v2]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/shanghai.md#engine_newpayloadv2
[v3]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/cancun.md#engine_newpayloadv3
[v4]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/prague.md#engine_newpayloadv4
[v4-osaka]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/osaka.md#prague-api
[v4-amsterdam]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#update-the-methods-of-previous-forks
[v5]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/amsterdam.md#engine_newpayloadv5
[devnet]: https://notes.ethereum.org/@ethpandaops/heze-devnet-0
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (Block BlockChain indexedRoot stateTransition)
open EthLib.Execution.Transactions (Transaction)
open EthLib.Engine.Json (AnyPayload)
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {preset : Consensus.Preset} {fork : Fork}

/-- The version of the method that the beacon chain calls at a fork, or 0 for none. -/
def newPayloadVersion (fork : Fork) : Nat :=
  -- The beacon chain calls one version of the method at each of its forks.
  --
  -- The Engine API states the forks that each version takes.
  --
  -- EthLib picks the version from them.
  --
  -- The Engine API calls the execution side of Glamsterdam by the name Amsterdam.
  --
  -- Gloas calls version 5, which takes the payloads of Amsterdam.
  --
  -- Heze calls it too, as the heze-devnet-0 note keeps version 5 for Heze.
  if .glamsterdam ≤ fork then 5
  -- From Electra, Fulu included, up to Gloas: version 4, which takes Prague to Amsterdam, excluded.
  else if .pectra ≤ fork then 4
  -- Deneb calls version 3, which takes the payloads of Cancun.
  else if .dencun ≤ fork then 3
  -- Capella calls version 2, which takes the payloads of Shanghai.
  else if .shapella ≤ fork then 2
  -- Bellatrix calls version 1, which takes the payloads of Paris.
  else if .bellatrix ≤ fork then 1
  -- Before Bellatrix, the beacon chain has no payload.
  else 0

/-- A withdrawal of the beacon chain, as the execution layer reads it. -/
def executionWithdrawal (w : Consensus.Withdrawal) : Execution.Blocks.Withdrawal :=
  -- `WithdrawalV1`: `index`, `validatorIndex`, `address` and `amount`.
  { index := w.index, validatorIndex := w.validatorIndex, address := w.address, amount := w.amount }

/-- The transactions of a payload of the beacon chain, as byte arrays in order. -/
def beaconTransactions (p : Consensus.ExecutionPayload preset fork) : List ByteArray :=
  -- `transactions`: an `Array of DATA`, each the bytes of one transaction.
  p.transactions.data.toList.map fun tx => ⟨tx.data⟩

/-- A payload of the beacon chain as the structure of the Engine API, with the fields of its fork.

It has none when the logs Bloom filter of the preset does not have 256 bytes. -/
def anyPayloadOf (p : Consensus.ExecutionPayload preset fork) : Option AnyPayload :=
  -- `ExecutionPayloadV1`: `logsBloom` is `DATA` of 256 bytes.
  if bloom : preset.BYTES_PER_LOGS_BLOOM.toNat = 256 then
    some {
      -- `ExecutionPayloadV3` from Deneb, `ExecutionPayloadV2` from Capella, else version 1.
      version := if .dencun ≤ fork then 3 else if .shapella ≤ fork then 2 else 1
      common := {
        parentHash := p.parentHash, feeRecipient := p.feeRecipient, stateRoot := p.stateRoot,
        receiptsRoot := p.receiptsRoot, logsBloom := p.logsBloom.cast bloom
        prevRandao := p.prevRandao, blockNumber := p.blockNumber, gasLimit := p.gasLimit
        gasUsed := p.gasUsed, timestamp := p.timestamp, extraData := ⟨p.extraData.data⟩
        baseFeePerGas := p.baseFeePerGas, blockHash := p.blockHash
        transactions := beaconTransactions p
        withdrawals := fun h => absurd h (by decide)
        blobGasUsed := fun h => absurd h (by decide)
        excessBlobGas := fun h => absurd h (by decide) }
      -- Version 2 of the structure appends `withdrawals`.
      withdrawals := (sinceValue p.withdrawals).map fun ws => ws.data.toList.map executionWithdrawal
      -- Version 3 appends `blobGasUsed` and `excessBlobGas`.
      blobGasUsed := sinceValue p.blobGasUsed
      excessBlobGas := sinceValue p.excessBlobGas }
  else none

/-- The JSON parameters of a payload request, for the method the beacon chain calls at its fork. -/
def newPayloadRequestJson (r : Consensus.NewPayloadRequest preset fork) : Option Lean.Json := do
  -- Before Bellatrix the beacon chain calls no version, so there is no request.
  guard (newPayloadVersion fork ≠ 0)
  let p := r.executionPayload
  -- None when the logs Bloom filter of the preset does not have 256 bytes.
  let any ← anyPayloadOf p
  -- Parameter 1: version 3 of the structure from Deneb, version 2 from Capella, else version 1.
  let shape : Fork := if .dencun ≤ fork then .dencun else if .shapella ≤ fork then .shapella
    else .paris
  let payload ← (any.atFork shape).toOption
  -- Parameter 4, from Electra: `executionRequests`, the request lists of EIP-7685.
  --
  -- None when the request lists cannot be made.
  let requests ← r.requestsList.toOption
  -- From Gloas, parameter 1 is `ExecutionPayloadV4`, which appends these two fields.
  --
  -- `blockAccessList`, the bytes of the list, and `slotNumber`, a 64-bit quantity.
  let amsterdam := do
    let accessList ← sinceValue p.blockAccessList
    let slot ← sinceValue p.slotNumber
    pure (ByteArray.mk accessList.data, slot)
  -- Parameter 2, from Deneb: `expectedBlobVersionedHashes`.
  --
  -- The default for an earlier fork is never written, since versions 1 and 2 omit it.
  let hashes := ((sinceValue r.versionedHashes).map (·.data.toList)).getD []
  -- Parameter 3, from Deneb: `parentBeaconBlockRoot`, with the same unwritten default.
  let root := (sinceValue r.parentBeaconBlockRoot).getD 0
  -- The parameters of the version, in order.
  return newPayloadParamsJson (newPayloadVersion fork) payload amsterdam hashes root
    ((sinceValue requests).getD [])

/-- The block of a payload of the beacon chain, at the active fork of a chain configuration.

It has none when one of the checks of the method before the state transition fails. -/
def payloadBlock (config : ChainConfig) (p : Consensus.ExecutionPayload preset fork)
    (parentBeaconBlockRoot : Since .dencun fork Consensus.Root)
    (requests : Since .pectra fork (List ByteArray)) :
    Option ((f : Fork) × Block f Transaction) := do
  let any ← anyPayloadOf p
  -- The execution layer reads the payload at its own active fork, which the version must take.
  --
  -- The fork of the payload: the active fork at its number and its timestamp.
  let executionFork ← config.activeFork p.blockNumber.toNat p.timestamp.toNat
  -- A step names the version of the method, as in version 3, step 3.
  --
  -- The version takes the fork of the payload: version 3, step 2, and step 1 of versions 4 and 5.
  --
  -- Versions 1 and 2 take the forks that the check of the method gives them.
  --
  -- Otherwise the method answers `-38005`, unsupported fork, so there is no block.
  if acceptsNewPayloadFork (newPayloadVersion fork) executionFork then
    -- Version 3, step 1: the payload has exactly the fields of the structure of that fork.
    let payload ← (any.atFork executionFork).toOption
    -- Step 1 again: `parentBeaconBlockRoot` exactly from Cancun, here Dencun.
    let beacon ← (Json.sinceOfOption (f := .dencun) "parentBeaconBlockRoot"
      (sinceValue parentBeaconBlockRoot)).toOption
    -- Version 4, parameter 4: `executionRequests` exactly from Prague, here Pectra.
    --
    -- Version 4, step 3: a `null` value is `-32602`.
    let lists ← (Json.sinceOfOption (f := .pectra) "executionRequests"
        (sinceValue requests)).toOption
    -- Version 5, step 2: a missing `blockAccessList` is `-32602`, from Amsterdam, here Glamsterdam.
    --
    -- By version 3, step 1, so is one present before Amsterdam.
    let accessList ← (Json.sinceOfOption (f := .glamsterdam) "blockAccessList"
      ((sinceValue p.blockAccessList).map fun list => ⟨list.data⟩)).toOption
    -- `slotNumber` exactly from Amsterdam, by the strict match of version 3, step 1.
    let slot ← (Json.sinceOfOption (f := .glamsterdam) "slotNumber"
        (sinceValue p.slotNumber)).toOption
    -- Version 1, step 1: each transaction has at least one byte.
    --
    -- Step 6: an invalid entry is `INVALID` too, so each transaction decodes.
    --
    -- Step 2: the block hash of the payload is `Keccak256(RLP(ExecutionBlockHeader))`.
    --
    -- Version 4, step 2: that header holds the commitment to the request lists.
    --
    -- Version 5, step 3: the block access list decodes as RLP.
    --
    -- EIP-7928 puts its hash in the header, and EIP-7843 puts the slot number there.
    let block ← (payload.toBlock beacon lists accessList slot).toOption
    return ⟨executionFork, block⟩
  else none

/-- From Gloas: the block hash of the payload of an envelope, the hash of its header.

It is none before Gloas, or when the payload, its requests or its header cannot be encoded. -/
def envelopeBlockHash (envelope : Consensus.ExecutionPayloadEnvelope preset fork) :
    Option Hash32 := do
  let p := envelope.payload
  -- The payload as the structure of the Engine API, with the fields of its fork.
  let payload ← ((← anyPayloadOf p).atFork fork).toOption
  -- EIP-7685: each nonempty list of requests, its type byte and then its bytes.
  let requests ← (Consensus.getExecutionRequestsList envelope.executionRequests).toOption
  -- EIP-7928: the header holds the Keccak-256 hash of the bytes of the block access list.
  let accessList ← sinceValue p.blockAccessList
  -- EIP-7843: the header holds the slot number of the payload.
  let slot ← sinceValue p.slotNumber
  -- Yellow Paper §4.4.2: the trie root of the bytes of each transaction, as given.
  let root ← (indexedRoot payload.transactions).toOption
  -- The header of the payload, with the root of the parent beacon block of the envelope.
  let header ← (payload.toHeader root (fun _ => envelope.parentBeaconBlockRoot) (fun _ => requests)
    (fun _ => keccak256 ⟨accessList.data⟩) (fun _ => slot)).toOption
  -- Version 1, step 2: the hash is `Keccak256(RLP(ExecutionBlockHeader))`.
  header.hash.toOption

/-- The execution layer of the beacon chain, on a chain of the execution layer. -/
def executionEngine (chain : BlockChain) : Consensus.ExecutionEngine preset fork where
  -- Each check reads the block of the payload at the active fork of the chain.
  --
  -- The answer to a payload request is the default answer from these three checks.
  --
  -- The block hash is valid when the payload passes the checks before the state transition.
  isValidBlockHash p root requests := (payloadBlock chain.config p root requests).isSome
  isValidVersionedHashes request :=
    match request.requestsList with
    | .ok requests =>
      match payloadBlock chain.config request.executionPayload request.parentBeaconBlockRoot
          requests with
      | some ⟨_, block⟩ =>
        -- Version 3, step 3.1: the actual array joins the versioned hashes of blob transactions.
        --
        -- They come in the order of inclusion.
        --
        -- Without a blob transaction, step 3.1 requires an expected array of `[]`.
        --
        -- Step 3.2: the expected and the actual arrays match.
        --
        -- Before Deneb there is no expected array, so nothing to check.
        (sinceValue request.versionedHashes).all fun hashes =>
          block.blobVersionedHashes == hashes.data.toList
      -- A payload without a block has no valid versioned hashes.
      | none => false
    -- Request lists that cannot be made give no valid versioned hashes.
    | .error _ => false
  notifyNewPayload p root requests :=
    match payloadBlock chain.config p root requests with
    -- Payload validation, step 3: the block passes the rule sets of the header and of execution.
    --
    -- Not run here: step 2, the check of the terminal proof-of-work block, which the method runs.
    --
    -- The seal of proof of work is left out, as the block validity of EIP-3675 removes it.
    | some ⟨_, block⟩ => (stateTransition chain block (checkSeal := false)).toBool
    | none => false

/-- From Bellatrix: the validation status of the optimistic sync that an Engine API status names.

The Bellatrix optimistic sync guide gives these aliases, §Helpers. -/
def Status.validationStatus : Status → Consensus.PayloadValidationStatus
  -- `VALID` is the valid status itself.
  | .valid => Consensus.PAYLOAD_STATUS_VALID
  -- The guide, §Helpers: `INVALID` and `INVALID_BLOCK_HASH` are `INVALIDATED`.
  | .invalid | .invalidBlockHash => Consensus.PAYLOAD_STATUS_INVALIDATED
  -- The guide, §Helpers: `SYNCING` and `ACCEPTED` are `NOT_VALIDATED`.
  | .syncing | .accepted => Consensus.PAYLOAD_STATUS_NOT_VALIDATED

/-- From Bellatrix: the answer that a payload status gives the optimistic sync.

It keeps the latest valid hash of the status.

A caller maps an error of the method, or no answer, to the failure answer. -/
def PayloadStatus.toAnswer (payloadStatus : PayloadStatus) : Consensus.PayloadAnswer :=
  .status payloadStatus.status.validationStatus payloadStatus.latestValidHash

end EthLib.Engine
