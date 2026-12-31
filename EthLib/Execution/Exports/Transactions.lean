module

public import EthLib.Base.Exports.PyValue
public import EthLib.Base.Json.Document
public import EthLib.Base.Uint64
public import EthLib.Execution.Exports.Blocks
public import EthLib.Execution.Exports.State
public import EthLib.Cryptography.Exports.Kzg
public import EthLib.Execution.Network.Pool
public import EthLib.Execution.Rpc.Eip3155
public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Execution.Transactions.FrameProcess
public import EthLib.Execution.Transactions.Inclusion
public import EthLib.Execution.Transactions.Network
public import EthLib.Execution.Transactions.Process
public import EthLib.Execution.Transactions.Settlement
public import EthLib.Execution.Transactions.SignedData
public import EthLib.Execution.Transactions.Validity

/-!
# `Exports.Transactions`

C-ABI exports for transactions, callable from the Python C extension.

A fork crosses the boundary as the name of its case, and a transaction as its bytes.

The checks, the settlement and the run take and return typed Python values.

A number among them crosses as an `int`, and an argument that Lean cannot read fails with code 0.

A rejection comes back as the code and the message of its error.

The message of an error names the rule that failed, so a test can match it.

The run of a transaction takes the checks of the protocol verifiers.

Its export sits in `Exports.LeanSphincs`, which passes the leanSPHINCS check of EIP-8141.

The trace rejects a frame transaction, so it runs no proof frame.
-/

public section

namespace EthLib.Execution.Transactions.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument executionForkOfName forkUpTo pyExport
  rejectArgument toResult)

open EthLib.Base
open EthLib.Serialization.Rlp

/-- A count of gas as a `UInt64`, or an error from `2^64` on. -/
def gasToUInt64 (gas : Nat) : Result UInt64 :=
  -- No error type covers this bound of the binding, so its code is 0.
  match Uint64.ofNat? gas with
  | some value => pure value
  | none => rejectArgument none "gas is 2^64 or more"

/-- The transaction that `bytes` encodes at the named fork, if `readFork` accepts that name. -/
def decodeAt (readFork : ByteArray → Result Fork) (fork bytes : ByteArray) :
    Result (Fork × Transaction) := do
  -- PQ is not yet specified, so no operation reaches it.
  let fork ← readFork fork
  -- Each operation decodes the transaction at the fork first.
  return (fork, ← toResult none (decodeTransaction fork bytes))

/-- The type of a transaction: 0 for a legacy transaction. -/
@[export eth_tx_type]
def typeExport (fork bytes : ByteArray) : Result UInt64 := do
  -- The type holds up to Hegotá, which adds the frame transaction, and at the provisional fork.
  return (← decodeAt executionForkOfName fork bytes).2.type.toByte.toUInt64

/-- The 32-byte hash of a transaction. -/
@[export eth_tx_hash]
def hashExport (fork bytes : ByteArray) : Result ByteArray := do
  -- The hash holds up to Hegotá and at the provisional fork.
  let (_, tx) ← decodeAt executionForkOfName fork bytes
  return ⟨(← toResult none (transactionHash tx)).toArray⟩

/-- The 32-byte digest of a personal message, which `eth_sign` signs. -/
@[export eth_personal_digest]
def personalDigestExport (message : ByteArray) : ByteArray :=
  -- The digest is total, so the export has no error path.
  ⟨(personalDigest message).toArray⟩

/-- The 20-byte address of the sender of a transaction. -/
@[export eth_tx_recover_sender]
def recoverSenderExport (fork bytes : ByteArray) : Result ByteArray := do
  -- The sender holds up to Hegotá and at the provisional fork.
  let (fork, tx) ← decodeAt executionForkOfName fork bytes
  return ⟨(← toResult none (recoverSender fork tx)).toArray⟩

/-- The intrinsic gas of a transaction, without the call data floor.

From Glamsterdam it reads the sender, so the signature must name one.

A frame transaction names its sender, and its intrinsic gas does not read it.

Before Glamsterdam the sender changes nothing, so any address stands in for it. -/
@[export eth_tx_intrinsic_gas]
def intrinsicGasExport (fork bytes : ByteArray) : Result UInt64 := do
  -- The intrinsic gas holds up to Hegotá and at the provisional fork.
  let (fork, tx) ← decodeAt executionForkOfName fork bytes
  match tx with
  -- EIP-8141: a frame transaction prices its frames.
  | .frame tx =>
    let gas ← toResult none ((frameIntrinsicGas fork tx).mapError TransactionError.encoding)
    gasToUInt64 gas.execution
  | tx =>
    let sender ← if fork ≥ .glamsterdam then toResult none (recoverSender fork tx) else pure default
    gasToUInt64 (intrinsicGas fork sender tx)

/-- Check a transaction alone on the chain `chainId`, for its sender and its intrinsic gas.

A frame transaction passes the static rules of EIP-8141 instead of a signature check.

The intrinsic gas must be below 2^64. -/
def checkOf (args : String × UInt64 × ByteArray) : Result (Address × UInt64) := do
  let (fork, chainId, bytes) := args
  -- The check holds up to Hegotá and at the provisional fork.
  let (fork, tx) ← decodeAt executionForkOfName fork.toUTF8 bytes
  match tx with
  -- EIP-8141: a frame transaction names its sender, and passes the chain and the static rules.
  | .frame tx =>
    let validation ← toResult none (checkFrameTransaction fork chainId tx)
    return (tx.sender, ← gasToUInt64 validation.intrinsic.execution)
  | tx =>
    let (sender, gas) ← toResult none (checkTransaction fork chainId tx)
    return (sender, ← gasToUInt64 gas)

/-- Check a transaction alone on the chain `chainId`.

The arguments are the name of the fork, the chain ID and the transaction.

It returns the 20-byte sender and the intrinsic gas, which must be below 2^64. -/
@[export eth_tx_check]
def checkExport (args : PyValue) : Result PyValue :=
  pyExport checkOf args

/-- Settle the gas of a transaction that passes the gas, nonce and fee rules.

It reads the base fee per gas of the block, the gas left and the refund counter.

It returns the gas used, the refund of the sender, the priority fee and the burned fee. -/
def settleOf (args : String × ByteArray × Nat × Nat × Nat) : Result (Nat × Nat × Nat × Nat) := do
  let (fork, tx, baseFee, gasLeft, refundCounter) := args
  -- The settlement holds up to BPO5.
  --
  -- The settlement of Glamsterdam, by EIP-7778 and EIP-8037, has no export yet.
  let (fork, tx) ← decodeAt (forkUpTo .bpo5) fork.toUTF8 tx
  -- Before Glamsterdam the sender changes nothing, so any address stands in for it.
  let sender : Address := default
  let _ ← toResult none (validateTransaction fork sender tx)
  -- No error type covers these inputs of the binding, so their code is 0.
  --
  -- The base fee must be 0 before London, which has none.
  if fork < .london ∧ baseFee ≠ 0 then
    rejectArgument none "a fork before london has no base fee"
  -- The base fee must be below 2^256.
  if 2 ^ 256 ≤ baseFee then
    rejectArgument none "base fee is 2^256 or more"
  -- The price per gas must cover the base fee.
  if tx.maxFeePerGas < baseFee then
    rejectArgument none "the price per gas is below the base fee"
  -- The gas left must be at most the gas limit.
  if tx.gas.toNat < gasLeft then
    rejectArgument none "the gas left is above the gas limit"
  let s := settlement fork baseFee sender tx gasLeft refundCounter
  return (s.gasUsed, s.senderRefund, s.priorityFee, s.burned)

/-- Settle the gas of a transaction that passes the gas, nonce and fee rules.

The arguments are the name of the fork and the transaction.

Then come the base fee per gas, the gas left and the refund counter.

The base fee must be below 2^256, and 0 before London, which has none.

The price per gas must cover the base fee, and the gas left must be at most the gas limit.

It returns the gas used, the refund of the sender, the priority fee and the burned fee. -/
@[export eth_tx_settle]
def settleExport (args : PyValue) : Result PyValue :=
  pyExport settleOf args

/-- The arguments of the check of a transaction against its block.

They are the name of the fork, the chain ID, the transaction and the state.

Then come the gas limit, the gas used and the blob gas used before the transaction.

Last come the base fee per gas and the excess blob gas of the block. -/
abbrev InBlockArgs := String × UInt64 × ByteArray × ByteArray × Nat × Nat × Nat × Nat × Nat

/-- The environment and state just before the transaction, for either inclusion check. -/
private def inclusionInputs (fork : Fork) (chainId : UInt64) (state : ByteArray)
    (gasLimit baseFee excess : Nat) :
    Result (Evm.BlockEnvironment fork × State.TransactionState) := do
  let pre ← toResult none (State.Exports.ofInput state)
  -- No error type covers these inputs of the binding, so their code is 0.
  if fork < .london ∧ baseFee ≠ 0 then
    rejectArgument none "a fork before london has no base fee"
  let some excessBlobGas := Uint64.ofNat? excess
    | rejectArgument none "excess blob gas is 2^64 or more"
  -- The checks read no other field of the block, so the others hold 0.
  --
  -- They use the default blob schedule of the fork.
  let env : Evm.BlockEnvironment fork := {
    chainId, coinbase := 0, number := 0, gasLimit,
    timestamp := 0, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => baseFee,
    prevRandao := fun _ => 0, excessBlobGas := fun _ => excessBlobGas,
    parentBeaconBlockRoot := fun _ => 0, slotNumber := fun _ => 0 }
  let block : State.BlockState := {
    preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }
  return (env, .ofBlock block)

/-- Check that a transaction may enter its block, against a state.

The state takes the form of the state root export.

The base fee must be 0 before London, and the excess blob gas below 2^64.

It returns the sender, the price per gas and the blob gas of the transaction. -/
def checkInBlockOf (args : InBlockArgs) : Result (Address × Nat × UInt64) := do
  let (fork, chainId, tx, state, gasLimit, gasUsed, blobGasUsed, baseFee, excess) := args
  -- The checks against the block hold up to BPO5.
  let (fork, tx) ← decodeAt (forkUpTo .bpo5) fork.toUTF8 tx
  let (env, pre) ← inclusionInputs fork chainId state gasLimit baseFee excess
  -- Before Glamsterdam a block counts no state gas.
  let used : BlockGas := { execution := gasUsed, state := 0, blob := blobGasUsed }
  let inc ← toResult none (checkInclusion chainId env used pre tx)
  return (inc.sender, inc.gasPrice, ← gasToUInt64 inc.blobGasUsed)

/-- Check that a transaction may enter its block, against a state.

The arguments are the name of the fork, the chain ID, the transaction and the state.

Then come the gas limit, the gas used, the blob gas used, the base fee and the excess blob gas.

The base fee must be 0 before London, and the excess blob gas below 2^64.

It returns the sender, the price per gas and the blob gas of the transaction. -/
@[export eth_tx_check_in_block]
def checkInBlockExport (args : PyValue) : Result PyValue :=
  pyExport checkInBlockOf args

/-- The arguments of the check of a frame transaction against its block.

They follow those of the check of other transactions, with execution and state gas used apart. -/
abbrev FrameInBlockArgs :=
  String × UInt64 × ByteArray × ByteArray × Nat × Nat × Nat × Nat × Nat × Nat

/-- Check that a frame transaction may enter its block, against a state and the gas used before it.

It returns the sender, the price per gas and the blob gas of the transaction. -/
def checkFrameInBlockOf (args : FrameInBlockArgs) : Result (Address × Nat × UInt64) := do
  let (fork, chainId, bytes, state, gasLimit, execution, stateGas, blob, baseFee, excess) := args
  -- The check holds up to Hegotá and at the provisional fork, as a run does.
  let (fork, .frame tx) ← decodeAt executionForkOfName fork.toUTF8 bytes
    | rejectArgument none "expected a frame transaction"
  let (env, pre) ← inclusionInputs fork chainId state gasLimit baseFee excess
  let used : BlockGas := { execution, state := stateGas, blob }
  let inc ← toResult none (checkFrameInclusion chainId env used pre tx)
  return (tx.sender, inc.fees.gasPrice, ← gasToUInt64 (frameBlobGas tx))

/-- Check inclusion of a Hegotá frame transaction without running its frames.

It returns the sender, the price per gas and the blob gas of the transaction. -/
@[export eth_tx_check_frame_in_block]
def checkFrameInBlockExport (args : PyValue) : Result PyValue :=
  pyExport checkFrameInBlockOf args

/-- Check that a node may keep a transaction from a peer in its pool, against a state.

It returns the sender, and whether the node may send the transaction whole to its peers. -/
def admitToPoolOf (args : String × UInt64 × ByteArray × ByteArray) : Result (Address × Bool) := do
  let (fork, chainId, tx, state) := args
  let (fork, tx) ← decodeAt (forkUpTo .bpo5) fork.toUTF8 tx
  let pre ← toResult none (State.Exports.ofInput state)
  let sender ← toResult none
    (Network.admitToPool fork chainId (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩) tx)
  return (sender, Network.mayBroadcastWhole tx)

/-- Check that a node may keep a transaction from a peer in its pool, against a state.

The arguments are the name of the fork, the chain ID, the transaction and the state.

It returns the sender, and whether the node may send the transaction whole to its peers. -/
@[export eth_tx_admit_to_pool]
def admitToPoolExport (args : PyValue) : Result PyValue :=
  pyExport admitToPoolOf args

/-! ## The run of a transaction -/

/-- The fields of a block that a run reads: a list of exactly ten items.

They are the beneficiary, the gas limit, the number, the time and the difficulty.

Then come the base fee per gas, the randomness of the beacon chain and the excess blob gas.

Then come the hashes of the blocks before, oldest first, which BLOCKHASH reads.

Last comes the slot number, which SLOTNUM reads from Glamsterdam.

A field that the fork does not have is ignored. -/
def ofEnvironmentItem (fork : Fork) (chainId : UInt64) (item : Item) :
    Except RlpError (Evm.BlockEnvironment fork) := do
  match ← item.fields 10 with
  | [coinbase, gasLimit, number, timestamp, difficulty, baseFee, prevRandao, excessBlobGas,
      blockHashes, slotNumber] =>
    let baseFee : Nat ← Codec.ofItem baseFee
    let prevRandao : Bytes32 ← Codec.ofItem prevRandao
    let excessBlobGas : UInt64 ← Codec.ofItem excessBlobGas
    let slotNumber : UInt64 ← Codec.ofItem slotNumber
    return {
      chainId, coinbase := ← Codec.ofItem coinbase,
      number := ← Codec.ofItem number, gasLimit := ← Codec.ofItem gasLimit,
      timestamp := ← Codec.ofItem timestamp, difficulty := ← Codec.ofItem difficulty,
      blockHashes := ← Codec.ofItem blockHashes, baseFeePerGas := fun _ => baseFee,
      prevRandao := fun _ => prevRandao,
      excessBlobGas := fun _ => excessBlobGas, parentBeaconBlockRoot := fun _ => 0,
      slotNumber := fun _ => slotNumber }
  | items => .error (.wrongFieldCount 10 items.length)

/-- An account of a state: its address, nonce, balance, code, and storage slots with values. -/
abbrev StateEntry := Address × Nat × U256 × ByteArray × List (Bytes32 × U256)

/-- An account of a state, with its code and its storage, or the error of a missing code. -/
def stateEntry (state : State.State) (address : Address) (account : State.Account) :
    Except State.StateError StateEntry := do
  -- The state's own read: a code hash other than that of the empty code must have its code.
  let code ← state.getCode account.codeHash
  return (address, account.nonce.toNat, account.balance, code,
    ((state.storage[address]?).getD ∅).toList)

/-- An account of a state as an item, or the error of a missing code. -/
def stateEntryItem (state : State.State) (address : Address) (account : State.Account) :
    Except State.StateError Item := do
  let (address, nonce, balance, code, storage) ← stateEntry state address account
  -- The list of its address, nonce, balance, code and storage.
  return .list [Codec.toItem address, Codec.toItem nonce, Codec.toItem balance, Codec.toItem code,
    .list (storage.map fun (key, value) => Item.list [Codec.toItem key, Codec.toItem value])]

/-- The hash of the encoding of the logs of a run, which a state test checks. -/
def logsHashOf (out : TransactionOutput) : Result Hash32 := do
  let logs ← toResult none ((encode (Codec.toItem out.logs.toList)).mapError
    fun e => UnreadArgument.mk s!"logs: {rlpMessage e}")
  return Cryptography.Hash.Keccak.keccak256 logs

/-- What a run leaves, and the accounts of the state after it.

They are the state root, the hash of the encoding of the logs and the gas used.

Then come the success, which a frame transaction does not have, and the bytes of the receipt. -/
abbrev RunResult := ByteArray × Hash32 × Nat × Option Bool × ByteArray × List StateEntry

/-- What the run of one transaction leaves, before the export reads it. -/
structure RunOutput (fork : Fork) where
  /-- The block state, with the writes of the transaction. -/
  block : State.BlockState
  /-- The logs of the transaction, oldest first. -/
  logs : List Blocks.Log
  /-- The gas that the transaction used, which its receipt counts. -/
  gasUsed : Nat
  /-- Whether its message succeeded, or none for a frame transaction, whose frames each have one. -/
  succeeded : Option Bool
  /-- The receipt, from the state root of the block after it. -/
  receipt : Hash32 → Blocks.Receipt fork

/-- Run a transaction with one call, the first of a block, on the block state `block`. -/
def runOne {fork : Fork} (chainId : UInt64) (env : Evm.BlockEnvironment fork)
    (block : State.BlockState) (tx : Transaction) : Result (RunOutput fork) := do
  -- A transaction that may not enter the block fails with the code of its inclusion error.
  let inc ← toResult none (checkInclusion chainId env ⟨0, 0, 0⟩ (.ofBlock block) tx)
  -- An error that aborts the run has the code of its state error, or 0.
  let out ← toResult none (processTransaction env block inc tx)
  -- Before Byzantium, the receipt holds the state root after the transaction.
  return { block := out.block, logs := out.logs.toList, gasUsed := out.gasUsed
           succeeded := some out.error.isNone
           receipt := fun root => Blocks.makeReceipt
             (Blocks.Outcome.make fork out.error.isNone fun _ => root) out.gasUsed out.logs.toList }

/-- Run a frame transaction, the first of a block, on the block state `block`.

It runs as a block runs it, by the rules of EIP-8141. -/
def runFrame {fork : Fork} (chainId : UInt64) (env : Evm.BlockEnvironment fork)
    (block : State.BlockState) (tx : FrameTransactions.FrameTransaction) :
    Result (RunOutput fork) := do
  -- A transaction that may not enter the block fails with the code of its inclusion error.
  let inc ← toResult none (checkFrameInclusion chainId env ⟨0, 0, 0⟩ (.ofBlock block) tx)
  -- Its frames run, then it settles its gas and pays its fees.
  let out ← match processFrameTransaction fork env inc.validation (inc.env tx) inc.fees
      (baseFeeOf env) (blobGasPriceOf env) inc.state with
    | .ok out => pure out
    -- A transaction that is invalid once its frames run fails as the block check fails.
    | .error (.invalid reason) =>
      toResult none (.error (.transaction (.frameExecution reason)) : Except InclusionError _)
    -- An error that aborts the run has the code of its state error, or 0.
    | .error (.aborted e) => toResult none (.error e : Except Evm.EvmError _)
  -- The receipt counts the gas that the payer paid, and names the payer.
  return { block := out.state.incorporateTxIntoBlock.blockState, logs := out.logs
           gasUsed := out.settlement.gasUsed, succeeded := none
           receipt := fun _ => .frame inc.since out.settlement.gasUsed out.payer out.receipts }

/-- The arguments of a run: the fork, the chain ID, the transaction, the state and the block. -/
abbrev RunArgs := String × UInt64 × ByteArray × ByteArray × ByteArray

/-- Run one transaction on a state, in a block with no transaction before.

`verifiers` are the checks of the protocol verifiers that proof frames run.

The state takes the form of the state root export, and the block is a list of ten items. -/
def runOf (verifiers : Evm.ProofVerifiers) (args : RunArgs) : Result RunResult := do
  let (fork, chainId, tx, state, env) := args
  -- The run holds up to Hegotá and at the provisional fork.
  let (fork, tx) ← decodeAt executionForkOfName fork.toUTF8 tx
  let pre ← toResult none (State.Exports.ofInput state)
  let env ← toResult none ((decode env >>= ofEnvironmentItem fork chainId).mapError
    fun e => UnreadArgument.mk s!"block environment rejected: {rlpMessage e}")
  -- The block runs proof frames with the given checks of the protocol verifiers.
  let env := { env with verifiers }
  let block : State.BlockState := ⟨pre, ∅, ∅, ∅, ∅⟩
  -- EIP-8141: a frame transaction runs by its own rules, as in a block.
  let out ← match tx with
    | .frame tx => runFrame chainId env block tx
    | tx => runOne chainId env block tx
  let post := out.block.applyChanges
  let root ← State.Exports.rootHashOf post
  let logs ← toResult none ((encode (Codec.toItem out.logs)).mapError
    fun e => UnreadArgument.mk s!"logs: {rlpMessage e}")
  let receipt ← toResult none ((Blocks.encodeReceipt tx.type (out.receipt root)).mapError
    fun e => UnreadArgument.mk s!"receipt: {rlpMessage e}")
  -- An account whose code the state after the run lacks fails with the code of its state error.
  let accounts ← toResult none (post.accounts.toList.mapM fun (address, account) =>
    stateEntry post address account)
  return (⟨root.toArray⟩, Cryptography.Hash.Keccak.keccak256 logs, out.gasUsed, out.succeeded,
    receipt, accounts)

/-- A JSON object on one line, with its fields in the order given. -/
def objectLine (fields : List (String × Lean.Json)) : String :=
  -- EIP-3155, Output: clients SHOULD write the fields in its order, but an object sorts its names.
  --
  -- So each name and value is written alone, and the members are joined in the order given.
  "{" ++ ",".intercalate (fields.map fun (k, v) =>
    Base.Json.toText (.str k) ++ ":" ++ Base.Json.toText v) ++ "}"

/-- Run one transaction on a state with the logger of EIP-3155, first in its block.

It gives the output of the run, the logger and the state root after it. -/
def traceOn {fork : Fork} (env : Evm.BlockEnvironment fork) (pre : State.State)
    (tx : Transaction) : Result (TransactionOutput × Rpc.Tracer × Hash32) := do
  let block : State.BlockState :=
    { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
      storageClears := ∅ }
  -- A transaction that may not enter the block fails with the code of its inclusion error.
  let inc ← toResult none
    (checkInclusion env.chainId env .zero (.ofBlock block) tx)
  let (out, tracer) ← toResult none (Rpc.traceRun Rpc.eip3155Config env block inc tx)
  let root ← State.Exports.rootOf out.block.applyChanges
  let some root := Base.exactBytes? 32 root | rejectArgument none "a state root is not 32 bytes"
  return (out, tracer, root)

/-- The trace of one transaction in the lines of EIP-3155, run as the run export runs it.

The logger records what the lines require, as their configuration says. -/
def traceEip3155Of (args : RunArgs) : Result (List String) := do
  let (fork, chainId, tx, state, env) := args
  let (fork, tx) ← decodeAt executionForkOfName fork.toUTF8 tx
  let pre ← toResult none (State.Exports.ofInput state)
  let env ← toResult none ((decode env >>= ofEnvironmentItem fork chainId).mapError
    fun e => UnreadArgument.mk s!"block environment rejected: {rlpMessage e}")
  let (out, tracer, root) ← traceOn env pre tx
  return (Rpc.eip3155Lines fork (.ofRun out tracer) root).map objectLine

/-- The trace of one transaction in the lines of EIP-3155: one per step, then the summary.

The arguments are those of the run export.

They are the name of the fork, the chain ID, the transaction, the state and the block. -/
@[export eth_tx_trace_eip3155]
def traceEip3155Export (args : PyValue) : Result PyValue :=
  pyExport traceEip3155Of args

/-! ## The network form of transactions with blobs -/

/-- A message for a rejection of the network form, phrased for a Python traceback. -/
def networkMessage : NetworkError → String
  | .transaction e => message e
  | .wrongVersion v => s!"wrapper version {v} is not {WRAPPER_VERSION}"
  | .countMismatch h b c p =>
    s!"{h} versioned hashes, {b} blobs, {c} commitments and {p} proofs do not match"
  | .versionedHashMismatch index expected actual =>
    s!"commitment {index} hashes to {hexString expected.bytes.toList}, " ++
      s!"not to {hexString actual.bytes.toList}"
  | .kzg e => s!"kzg: {e.message}"
  | .proofRejected => "the proofs do not verify"
  | .blobsNotElided n => s!"the form of eth/72 holds {n} blobs, where it must elide them"
  | .frameWithoutBlobs => "a frame transaction without versioned hashes has no network form"
  | .frameWithoutSidecar n =>
    s!"a frame transaction with {n} versioned hashes comes without its network form"

/-- A rejection of the network form reaches Python with its code, and its message names it. -/
instance : ExportError NetworkError where
  -- The network form of a blob transaction keeps the codes of transaction errors.
  --
  -- Its own errors about the blobs take codes from 101.
  code := NetworkError.code
  message := networkMessage

/--
Check the network form of a transaction with blobs at the named fork.

It returns the bytes of the transaction alone, as a block holds it.
-/
@[export eth_tx_network_check]
def networkCheckExport (fork bytes : ByteArray) : Result ByteArray := do
  -- The network form holds up to Hegotá and at the provisional fork.
  let fork ← executionForkOfName fork
  let w ← toResult none (decodeNetwork fork bytes)
  let setup ← toResult none ((Cryptography.Kzg.Exports.embeddedSetup ()).mapError NetworkError.kzg)
  toResult none (validateNetwork setup fork w)
  toResult none
    ((encodeTransaction w.tx.toTransaction).mapError (NetworkError.transaction ∘ .encoding))

/--
Check the network form of a transaction with blobs, its blobs elided, as eth/72 sends it.

It returns the bytes of the transaction alone, as a block holds it.

No commitment or proof is read as a KZG point, since that waits for the cells.

The transaction itself is not checked.
-/
@[export eth_tx_elided_check]
def elidedCheckExport (fork bytes : ByteArray) : Result ByteArray := do
  -- The network form holds up to Hegotá and at the provisional fork.
  let fork ← executionForkOfName fork
  -- EIP-8070 sets no fork; it elides the blobs of the form of EIP-7594, which holds from Fusaka.
  unless fork ≥ .fusaka do rejectArgument none s!"no elided blob transaction at {fork.name}"
  let w ← toResult none (decodeNetwork fork bytes)
  toResult none (validateElided w)
  toResult none
    ((encodeTransaction w.tx.toTransaction).mapError (NetworkError.transaction ∘ .encoding))

end EthLib.Execution.Transactions.Exports
