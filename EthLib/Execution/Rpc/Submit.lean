module

public import EthLib.Execution.Network.Transactions
public import EthLib.Execution.Rpc.Call
public import EthLib.Execution.Rpc.Fees
public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Execution.Transactions.FrameProcess
public import EthLib.Execution.Transactions.Inclusion
public import EthLib.Execution.Transactions.Network

/-!
# `Execution.Rpc.Submit`

The method `eth_sendRawTransaction`, which submits a signed transaction.

[`submit.yaml`][submit] of execution-apis defines the method and its errors.

EIP-8141 defines [how a frame transaction runs][behavior] and [the hash that identifies it][hash].

Its [mempool rules][pool] allow nodes to accept transactions locally without relaying them.

[submit]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/submit.yaml
[behavior]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[hash]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#transaction-hash
[pool]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#mempool
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Fees.BlobBaseFee (chainBlobSchedule)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions
open EthLib.Serialization.JsonRpc (RpcError)

/-- A transaction in its raw form: a transaction, or the network form of a blob transaction.

The raw form of a blob transaction is its network form, with its blobs, commitments and proofs. -/
inductive RawTransaction where
  /-- A transaction that is not a blob transaction, in the form of a block. -/
  | plain (tx : Transaction)
  /-- A blob transaction with its blobs, commitments and proofs. -/
  | network (w : NetworkBlobTransaction)

/-- The transaction of a raw form, without blobs, commitments or proofs. -/
def RawTransaction.tx : RawTransaction → Transaction
  | .plain tx => tx
  | .network w => w.tx.toTransaction

/-- The transaction that the raw form `bytes` holds at `fork`.

From Dencun, a blob transaction must come in its network form at that fork.

From Hegotá, a frame transaction with versioned hashes must too.

A network form of one without them is read here, and its check rejects it. -/
def decodeRawTransaction (fork : Fork) (bytes : ByteArray) : Except NetworkError RawTransaction :=
  if bytes.data[0]? = some 3 ∧ .dencun ≤ fork then .network <$> decodeNetwork fork bytes
  -- EIP-8141: a frame transaction with blobs travels as a blob transaction does.
  --
  -- Its network form starts with the payload body, a list, and its plain form with the chain ID.
  else if bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
      Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ then
    .network <$> decodeNetwork fork bytes
  else do
    let tx ← (decodeTransaction fork bytes).mapError .transaction
    -- EIP-8141: a frame transaction with versioned hashes comes with its blobs.
    if let .frame frame := tx then
      unless frame.blobVersionedHashes.isEmpty do
        throw (.frameWithoutSidecar frame.blobVersionedHashes.length)
    return .plain tx

/-- The groups of error codes that the method lists in the source. -/
def submitErrorGroups : List ErrorGroup :=
  [rpcStandardErrors, rpcNonStandardErrors, gasErrors, executionErrors, txPoolErrors]

/-- The code of the error groups that names the condition of a failed inclusion check, if any.

An intrinsic gas above the cap of EIP-7825 gets no code, since that cap is not a gas limit. -/
def rpcCode : InclusionError → Option ErrorCode
  -- A gas limit below the intrinsic gas, or below the floor of EIP-7623: 800.
  | .transaction (.insufficientGas ..) => some intrinsicGasTooLow
  -- No gas is used before, so a gas limit or, for type 6, a reservation above the block's: 803.
  | .gasAllowanceExceeded .. => some gasLimitAboveBlock
  -- A priority fee above the fee cap: 804.
  | .transaction (.priorityFeeGreaterThanMaxFee ..) => some priorityFeeAboveCap
  -- A signature that names no sender: 1001.
  | .transaction (.invalidSignature) => some invalidSender
  -- A fee cap below the base fee: 806.
  | .insufficientMaxFeePerGas .. => some feeCapBelowBaseFee
  -- A nonce below or above that of the sender: 1 or 2.
  | .nonceTooLow .. => some nonceTooLow
  | .nonceTooHigh .. => some nonceTooHigh
  -- A balance below the cost, which also counts the blob gas at its fee cap: 809.
  | .insufficientBalance .. => some insufficientFunds
  -- Any other condition, which no code of the groups names.
  | _ => none

/-- What makes a transaction invalid, as the detail of its error. -/
def transactionErrorText : TransactionError → String
  | .emptyTransaction => "the input holds no transaction"
  | .unsupportedType type => s!"transaction type {type.toNat} does not exist at the fork"
  | .decoding _ => "the RLP of the transaction does not decode"
  | .encoding _ => "the signed fields of the transaction have no RLP encoding"
  | .invalidSignature => "the signature names no sender"
  | .insufficientGas needed gas =>
    s!"gas limit {gas} is below {needed}, the intrinsic gas or the call data floor"
  | .initCodeTooLarge size => s!"init code of {size} bytes is above the limit"
  | .gasLimitExceeded gas => s!"gas limit {gas} is above the limit of a transaction"
  | .nonceOverflow nonce => s!"the nonce {nonce} is at least 2^64 - 1"
  | .priorityFeeGreaterThanMaxFee priorityFee maxFee =>
    s!"the priority fee per gas {priorityFee} is above the maximum fee per gas {maxFee}"
  | .wrongChainId expected actual => s!"chain ID {actual}, not {expected}"
  | .noBlobData => "a blob transaction carries no blob"
  | .blobCountExceeded count => s!"{count} blobs are above the limit"
  | .invalidBlobVersionedHash index hash =>
    s!"versioned hash {index}, {hexString hash.bytes.toList}, has the wrong version"
  | .emptyAuthorizationList => "a set code transaction carries no authorization"
  | .intrinsicGasAboveLimit gas =>
    s!"intrinsic gas or floor {gas} is above the limit of a transaction"
  | .frameDecoding _ => "the payload of type 6 holds no frame transaction"
  | .frame _ => "the frame transaction breaks a static rule"
  | .frameNonce _ => "the nonce of the frame transaction does not match its sender"
  | .frameFee e => s!"maximum fee {e.maxFee} is below the required {e.required}"
  | .frameExecution _ => "the frame transaction is invalid once its frames run"
  | .frameTransaction => "a frame transaction takes the rules of EIP-8141"

/-- Why a transaction cannot enter its block, as the detail of its error. -/
def inclusionErrorText : InclusionError → String
  | .transaction e => transactionErrorText e
  | .gasAllowanceExceeded gas available => s!"gas {gas} is above the {available} left in the block"
  | .blobGasLimitExceeded blobGas available =>
    s!"blob gas {blobGas} is above the {available} left in the block"
  | .insufficientMaxFeePerGas maxFee baseFee =>
    s!"maximum fee per gas {maxFee} is below the base fee {baseFee}"
  | .insufficientMaxFeePerBlobGas maxFee blobGasPrice =>
    s!"maximum fee per blob gas {maxFee} is below the blob gas price {blobGasPrice}"
  | .nonceTooLow expected nonce => s!"nonce {nonce} is below the nonce {expected} of the sender"
  | .nonceTooHigh expected nonce => s!"nonce {nonce} is above the nonce {expected} of the sender"
  | .insufficientBalance balance cost => s!"balance {balance} is below the cost {cost}"
  | .senderNotEoa sender =>
    s!"the sender {hexString sender.toList} has code that is not an allowed delegation"
  | .missingCode _ => "the state does not hold the code of the sender"

/-- The error object of a failed check: the code of its condition, else `-32003`. -/
def submitError (e : InclusionError) : RpcError :=
  -- EthLib's choice: -32003, Transaction rejected, for a condition that no code names.
  ((rpcCode e).getD transactionRejected).toRpcError (some (inclusionErrorText e))

/-- What makes a raw form invalid, as the detail of its error. -/
def networkErrorText : NetworkError → String
  | .transaction e => transactionErrorText e
  | .wrongVersion version => s!"wrapper version {version}, not 1"
  | .countMismatch .. => "the counts of blobs, commitments and proofs do not match"
  | .versionedHashMismatch index _ _ => s!"commitment {index} does not hash to its versioned hash"
  | .kzg _ => "a blob, a commitment or a proof is not a valid KZG input"
  | .proofRejected => "the proofs do not match the blobs"
  -- A raw transaction carries its blobs, and its check never asks for them elided.
  | .blobsNotElided _ => "the blobs are not elided"
  | .frameWithoutBlobs => "a frame transaction without blobs comes with a sidecar"
  | .frameWithoutSidecar _ => "a frame transaction with blobs comes without its sidecar"

/-- A state in which the sender has the nonce of a transaction, when that nonce is the higher.

The other fields of the account are those of the state.

The nonce of the transaction must also be below `2^64 - 1`, else the state is left as it is. -/
def withFutureNonce (state : TransactionState) (sender : Address) (tx : Transaction) :
    TransactionState :=
  let account := state.getAccount sender
  -- A nonce above that of the sender raises it, so that a future transaction passes.
  --
  -- A nonce below it is left, and still fails.
  --
  -- A nonce of `2^64 - 1` or more is left too, and its own check fails on it, by EIP-2681.
  if account.nonce.toNat < tx.nonce.toNat ∧ tx.nonce.toNat < State.MAX_NONCE.toNat then
    state.setAccount sender (some { account with nonce := tx.nonce.toNat.toUInt64 })
  else state

namespace ChainView

/-- The blob schedule of the next block, one second after the head. -/
def nextBlobSchedule (v : ChainView) :
    Since .dencun (v.head.submissionFork v.config) BlobSchedule :=
  let header := v.head.block.header
  chainBlobSchedule v.config (v.head.submissionFork v.config) (header.number + 1)
    (header.timestamp.toNat + 1)

/-- The excess blob gas of the next block, by EIP-4844 and EIP-7918, or 0 before Dencun. -/
def nextExcessBlobGas (v : ChainView) : Nat :=
  let header := v.head.block.header
  childExcessBlobGas v.config (v.head.submissionFork v.config) header (header.number + 1)
    (header.timestamp.toNat + 1)

/-- The environment of the next block, in which a submitted transaction is checked.

Its excess blob gas must fit 64 bits. -/
def nextEnvironment (v : ChainView) (fits : v.nextExcessBlobGas < 2 ^ 64) :
    BlockEnvironment (v.head.submissionFork v.config) :=
  let head := v.head
  let header := head.block.header
  -- EthLib's choice: the block after the head, one second later, with its gas limit and coinbase.
  { chainId := v.config.chainId
    coinbase := header.coinbase
    number := header.number + 1
    gasLimit := header.gasLimit
    timestamp := header.timestamp + 1
    -- A field that no check and no frame run reads: 0.
    difficulty := 0
    -- BLOCKHASH in a frame run reads the head and its ancestors.
    blockHashes := v.ancestorHashes head ++ [head.hash]
    -- The base fee that the header rule of EIP-1559 gives the block after the head.
    baseFeePerGas := fun _ => expectedBaseFeeAcross header
    -- EthLib takes 0 for the unknown randomness of the next block.
    prevRandao := fun _ => 0
    -- The excess blob gas after the head, by EIP-4844 and from Fusaka by EIP-7918.
    excessBlobGas := fun _ => UInt64.ofNatLT v.nextExcessBlobGas fits
    -- A field that no check and no frame run reads: 0.
    parentBeaconBlockRoot := fun _ => 0
    -- EthLib's choice, as in a simulated block: the next slot, or 0 when the head has no slot.
    slotNumber := fun _ => if h : .glamsterdam ≤ head.fork then header.slotNumber h + 1 else 0
    -- The blob schedule of the chain at that number and time.
    blobSchedule := v.nextBlobSchedule
    -- The checks of the protocol verifiers of the view.
    verifiers := v.verifiers }

/-- The state after the head, with no writes from the next block. -/
def submissionState (v : ChainView) : TransactionState :=
  TransactionState.ofBlock
    { preState := v.head.postState
      accountWrites := ∅
      storageWrites := ∅
      codeWrites := ∅
      storageClears := ∅ }

/-- Check a local submission against the head and return its transaction hash.

The source leaves to the node which transactions it keeps, and EthLib makes two choices.

It runs a frame transaction at the current nonce and commits none of its writes.

It allows a future nonce for other transactions. -/
def checkSubmission (v : ChainView) (fits : v.nextExcessBlobGas < 2 ^ 64) (tx : Transaction) :
    Except RpcError Hash32 := do
  let env := v.nextEnvironment fits
  let used : BlockGas := { execution := 0, state := 0, blob := 0 }
  let headState := v.submissionState
  match tx with
  | .frame frame =>
    -- EIP-8141 names the sender and checks its nonce before running the frames.
    let inc ← (checkFrameInclusion env.chainId env used headState frame).mapError fun
      | .transaction (.frameNonce (.tooLow n m)) => submitError (.nonceTooLow n m)
      | .transaction (.frameNonce (.tooHigh n m)) => submitError (.nonceTooHigh n m)
      | e => submitError e
    -- Only the run can check proofs and payment approval.
    --
    -- A reverted execution frame can still belong to a valid transaction.
    discard <| (processFrameTransaction _ env inc.validation (inc.env frame) inc.fees
      (baseFeeOf env) (blobGasPriceOf env) inc.state).mapError fun
        | .invalid reason => submitError (.transaction (.frameExecution reason))
        | .aborted _ => internalError.toRpcError (some "frame transaction: execution aborted")
    -- EIP-8141 identifies the transaction by the signature hash computed during validation.
    return inc.validation.signatureHash
  | tx =>
    -- A signature that names no sender fails in the inclusion checks, with its own code.
    let state := match recoverSender (v.head.submissionFork v.config) tx with
      | .ok sender => withFutureNonce headState sender tx
      | .error _ => headState
    discard <| (checkInclusion env.chainId env used state tx).mapError submitError
    -- EIP-4844 leaves the blob wrapper out of the hash.
    (transactionHash tx).mapError fun _ =>
      internalError.toRpcError (some "transaction hash: cannot compute the transaction hash")

/-- The hash of a submitted transaction, or the error of the check that it fails.

The parameter is the raw form of the transaction, and the result is the hash of the transaction.

When the next block's excess blob gas is `2^64` or more, the result is an internal error.

No header holds such an excess. -/
def sendRawTransaction (v : ChainView) (bytes : ByteArray) : Except RpcError Hash32 := do
  -- The fork of the next block.
  --
  -- The next block is EthLib's choice: one second after the head.
  --
  -- So in the last slot before a fork by time, a transaction is decoded at the fork before it.
  let fork := v.head.submissionFork v.config
  let invalid := fun (e : NetworkError) =>
    invalidInput.toRpcError (some (networkErrorText e))
  -- The raw form decodes at that fork, else code -32000, EthLib's choice.
  --
  -- The source asks for proofs per blob by EIP-4844, and for cell proofs from Fusaka by EIP-7594.
  --
  -- From Fusaka, the source lets a node still accept proofs per blob and convert them, at a cost.
  --
  -- EthLib takes the stricter choice and rejects that form from Fusaka.
  --
  -- Before Fusaka, a form with cell proofs fails here, as the source asks.
  --
  -- From Fusaka, a form with proofs per blob has no wrapper version, so it fails here too.
  let raw ← (decodeRawTransaction fork bytes).mapError invalid
  -- EIP-4844 and EIP-7594: the counts, the versioned hashes and the proofs.
  --
  -- The proofs verify against the trusted setup of the view, else code -32000, EthLib's choice.
  if let .network w := raw then
    (validateNetwork v.kzgSetup fork w).mapError invalid
  -- The header holds the excess blob gas in 64 bits, so a larger excess builds no next block.
  if fits : v.nextExcessBlobGas < 2 ^ 64 then v.checkSubmission fits raw.tx
  else throw (internalError.toRpcError (some "next block: the excess blob gas is 2^64 or more"))

end ChainView

end EthLib.Execution.Rpc
