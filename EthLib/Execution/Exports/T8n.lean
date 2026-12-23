module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Execution.Exports.Errors
public import EthLib.Execution.Exports.StateTest
public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Blocks.Validity
public import EthLib.Execution.Rpc.Receipt

/-!
# `Exports.T8n`

The C-ABI export of a transition tool: the body of a block, run on a state, from three JSON files.

Source: the t8n tool interface and its [input and output files][t8n], at commit `10eaa63`.

[t8n]: https://github.com/ethereum/execution-spec-tests/blob/10eaa63d5da2f50b63d4359968f36542212f9f50/docs/filling_tests/debugging_t8n_tools.md
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open Lean (Json)
open EthLib.Exports (Result PyValue pyExport rejectArgument)
open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Serialization.JsonRpc (dataJson quantityJson)
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.Exports (blockErrorMessage)
open EthLib.Execution.Blocks.GenesisFile (Error readNat readBounded readWord readBytes readFixed
  readPadded readAlloc optional required)

/-- A withdrawal of the environment: its index, validator index, address and amount in Gwei. -/
def readWithdrawal (j : Json) : Except Error Withdrawal := do
  let u64 (field : String) : Except Error UInt64 := do
    return (← readBounded s!"withdrawals.{field}" 64 (← required j field)).toUInt64
  return { index := ← u64 "index", validatorIndex := ← u64 "validatorIndex"
           address := ← readFixed "withdrawals.address" 20 (← required j "address")
           amount := ← u64 "amount" }

/-- The block of a t8n run from its environment, and the hashes of up to 256 blocks before it.

The header holds the fields that the body reads, and 0 in those that the body gives.

The base fee, the excess blob gas and the difficulty may come from the parent. -/
def readT8nBlock (fork : Fork) (env : Json) :
    Except Error (Block fork Transaction × List Hash32) := do
  let number (field : String) : Except Error Nat := do readNat field (← required env field)
  let numberOr0 (field : String) : Except Error Nat :=
    (optional env field).elim (pure 0) (readNat field)
  let blockNumber ← number "currentNumber"
  -- `blockHashes` maps the number of a block, as a decimal string, to its hash.
  let known ← match optional env "blockHashes" with
    | none => pure []
    | some (.obj hashes) => hashes.toList.mapM fun (key, hash) => do
      return (← readNat "blockHashes" (.str key), ← readFixed s!"blockHashes.{key}" 32 hash)
    | some _ => throw (.notObject "blockHashes")
  -- A block that `blockHashes` leaves out has the hash of the test convention.
  let hashOf (n : Nat) : Hash32 := (known.lookup n).getD (testBlockHash n)
  let first := blockNumber - min blockNumber 256
  -- The header holds the time in 256 bits, and the blob excess and the slot in 64.
  let timestamp ← readBounded "currentTimestamp" 256 (← required env "currentTimestamp")
  -- EthLib pays no ommer reward here, so it declines an environment that gives ommers.
  match optional env "ommers" with
  | some (.arr ommers) =>
    unless ommers.isEmpty do throw (.invalid "ommers" "ommers are not supported")
  | some _ => throw (.invalid "ommers" "not a JSON array")
  | none => pure ()
  -- A difficulty of 0 or none comes from the parent; from Paris it stays 0.
  let difficulty ← match ← numberOr0 "currentDifficulty" with
    | 0 => do
      let ommers ← (optional env "parentUncleHash").elim (pure false) fun j => do
        pure ((← readFixed "parentUncleHash" 32 j) != EMPTY_OMMER_HASH)
      pure (blockDifficulty fork blockNumber timestamp (← numberOr0 "parentTimestamp")
        (← numberOr0 "parentDifficulty") ommers)
    | given => pure given
  -- Without `currentRandom`, RANDAO is the current, else the parent, difficulty.
  let random ← match optional env "currentRandom", optional env "currentDifficulty",
      optional env "parentDifficulty" with
    | some j, _, _ => readPadded "currentRandom" 32 j
    | none, some j, _ => readPadded "currentDifficulty" 32 j
    | none, none, some j => readPadded "parentDifficulty" 32 j
    | none, none, none => pure 0
  -- Without `currentBaseFee`, the base fee follows from the parent's, as EIP-1559 sets it.
  let baseFee ← match optional env "currentBaseFee", optional env "parentBaseFee" with
    | some j, _ => readNat "currentBaseFee" j
    | none, some j => do
      pure (Fees.BaseFee.calculateBaseFeePerGas (← number "parentGasLimit")
        (← number "parentGasUsed") (← readNat "parentBaseFee" j))
    -- Without either, the base fee is 0.
    | none, none => pure 0
  -- The parent's blob fields take precedence over `currentExcessBlobGas`.
  let excessBlobGas ← match optional env "parentExcessBlobGas" with
    | some j =>
      if h : .dencun ≤ fork then do
        -- Used to derive the excess, the parent's blob fields must be 64-bit, as a header holds.
        pure (Fees.BlobBaseFee.calcExcessBlobGas fork (Fees.BlobBaseFee.blobSchedule fork h)
          (← readBounded "parentExcessBlobGas" 64 j)
          (← readBounded "parentBlobGasUsed" 64 (← required env "parentBlobGasUsed"))
          (← numberOr0 "parentBaseFee"))
      else pure 0
    | none => numberOr0 "currentExcessBlobGas"
  if 2 ^ 64 ≤ excessBlobGas then
    throw <| if (optional env "parentExcessBlobGas").isSome then
      .invalid "parentExcessBlobGas" "the excess blob gas derived from the parent is not below 2^64"
    else .invalid "currentExcessBlobGas" "the excess blob gas is not below 2^64"
  let beaconRoot ← (optional env "parentBeaconBlockRoot").elim (pure 0)
    (readFixed "parentBeaconBlockRoot" 32)
  let slotNumber ← (optional env "slotNumber").elim (pure 0) (readBounded "slotNumber" 64)
  let withdrawals ← (optional env "withdrawals").elim (pure [])
    (readList "withdrawals" readWithdrawal)
  -- A block has withdrawals only from Shanghai, so earlier ones are declined, not dropped.
  if fork < .shapella && !withdrawals.isEmpty then
    throw (.invalid "withdrawals" "withdrawals before Shanghai are not supported")
  -- Block 0 has no parent, so its parent hash is that of block 0, which only a system call reads.
  let header : Header fork :=
    { parentHash := hashOf (blockNumber - 1), ommersHash := 0
      coinbase := ← readFixed "currentCoinbase" 20 (← required env "currentCoinbase")
      stateRoot := 0, transactionsRoot := 0, receiptRoot := 0, bloom := 0, difficulty
      number := blockNumber, gasLimit := ← number "currentGasLimit", gasUsed := 0
      timestamp := BitVec.ofNat 256 timestamp, extraData := .empty
      prevRandao := random, nonce := 0, baseFeePerGas := fun _ => baseFee
      withdrawalsRoot := fun _ => 0, blobGasUsed := fun _ => 0
      excessBlobGas := fun _ => excessBlobGas.toUInt64, parentBeaconBlockRoot := fun _ => beaconRoot
      requestsHash := fun _ => 0, blockAccessListHash := fun _ => 0
      slotNumber := fun _ => slotNumber.toUInt64 }
  return ({ header, transactions := [], ommers := [], withdrawals := fun _ => withdrawals },
    (List.range (blockNumber - first)).map fun i => hashOf (first + i))

/-- The hash of a transaction as hex, for a receipt or a rejection. -/
def transactionHashText (tx : Transaction) : Except String String :=
  (hexString ·.toList) <$> (transactionHash tx).mapError message

/-- A transaction that may not enter the block, as `result.json` lists it. -/
structure RejectedTransaction where
  /-- Its index in the input. -/
  index : Nat
  /-- Its hash, as hex. -/
  hash : String
  /-- Why it may not enter the block. -/
  error : String

/-- Run the transactions `txs` that may enter `block`, from the block state `start`.

A transaction that may not enter is rejected, and the block goes on.

It gives each transaction that entered with its index in the input, and those rejected. -/
def admitTransactions {fork : Fork} (env : Evm.BlockEnvironment fork)
    (block : Block fork Transaction) (start : State.BlockState) (txs : List Transaction) :
    Except String (List (Nat × Transaction) × List RejectedTransaction) := do
  -- The system calls at the start of the block run before the transactions, as in the body.
  let body ← (startSystemCalls env block.header.parentHash (.init start)).mapError abortMessage
  let empty : BodyOutput fork :=
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }
  let (_, ran, rejected) ← txs.zipIdx.foldlM (init := (empty, [], []))
    fun (before, ran, rejected) (tx, index) => do
      -- The transaction runs at the next position of the block, after those that entered.
      match applyTransaction env ran.length before tx with
      | .ok after => pure (after, ran ++ [(index, tx)], rejected)
      | .error (.invalidTransaction _ e) =>
        let hash ← transactionHashText tx
        pure (before, ran, rejected ++ [{ index, hash, error := inclusionMessage e }])
      | .error e => throw (blockErrorMessage e)
  return (ran, rejected)

/-- The result of a t8n run in the fields of `result.json`.

Each field of a fork is there from that fork on. -/
def t8nResultJson {fork : Fork} (block : Block fork Transaction) (output : BlockOutput fork)
    (ran : List (Nat × Transaction)) (rejected : List RejectedTransaction) :
    Except String Json := do
  let roots ← (outputRoots block.transactions block.withdrawals output
    output.block.applyChanges).mapError blockErrorMessage
  let logs ← (encode (Codec.toItem output.logs)).mapError rlpMessage
  let hash (h : Hash32) := dataJson h.toList
  -- Each receipt gives the gas of its transaction as the step of the cumulative gas.
  --
  -- Its logs carry their place in the block, which counts the logs of every receipt before.
  let (_, _, receipts) ← (ran.zip output.receipts).foldlM (init := (0, 0, []))
    fun (used, logIndex, receipts) ((index, tx), (_, receipt)) => do
      let txHash := Json.str (← transactionHashText tx)
      let logs := receipt.logs.zipIdx.map fun (log, i) => Json.mkObj [
        ("address", dataJson log.address.toList), ("topics", .arr (log.topics.toArray.map hash)),
        ("data", dataJson log.data.toList), ("transactionHash", txHash),
        ("transactionIndex", quantityJson index), ("logIndex", quantityJson (logIndex + i))]
      let receiptJson := Json.mkObj ([("transactionHash", txHash),
        ("gasUsed", quantityJson (receipt.cumulativeGasUsed - used)),
        ("cumulativeGasUsed", quantityJson receipt.cumulativeGasUsed),
        ("logsBloom", dataJson receipt.bloom.toList), ("logs", .arr logs.toArray)] ++
        -- A frame receipt has no status, so it has no outcome field.
        (receipt.outcome?.map (Rpc.outcomeFields ∘ Rpc.outcomeOf)).getD [] ++
        [("transactionIndex", quantityJson index)])
      pure (receipt.cumulativeGasUsed, logIndex + receipt.logs.length, receipts ++ [receiptJson])
  let since (first : Fork) (fields : first ≤ fork → List (String × Json)) :=
    if h : first ≤ fork then fields h else []
  return Json.mkObj ([("stateRoot", hash roots.stateRoot), ("txRoot", hash roots.transactionsRoot),
    ("receiptsRoot", hash roots.receiptRoot),
    ("logsHash", hash (Cryptography.Hash.Keccak.keccak256 logs)),
    ("logsBloom", dataJson (logsBloom output.logs).toList), ("receipts", .arr receipts.toArray),
    ("rejected", .arr (rejected.toArray.map fun r =>
      Json.mkObj [("index", (r.index : Json)), ("hash", .str r.hash), ("error", .str r.error)])),
    ("currentDifficulty", quantityJson block.header.difficulty),
    ("gasUsed", quantityJson output.gas.gasUsed)] ++
    since .london (fun h => [("currentBaseFee", quantityJson (block.header.baseFeePerGas h))]) ++
    since .shapella (fun _ => [("withdrawalsRoot", hash (roots.withdrawalsRoot.getD 0))]) ++
    since .dencun (fun h => [("blobGasUsed", quantityJson output.gas.blob),
      ("currentExcessBlobGas", quantityJson (block.header.excessBlobGas h).toNat)]) ++
    -- Only a request list with data after its type byte is written.
    since .pectra fun _ => [("requests", .arr ((output.requests.filter (1 < ·.size)).toArray.map
        fun r => dataJson r.toList)),
      ("requestsHash", hash (requestsHash output.requests))])

/-- A state in the form of a t8n `alloc.json`: each account by address, with its fields.

The code and the storage are there only when they are not empty. -/
def allocJson (state : State.State) : Except String Json := do
  let accounts ← state.accounts.toList.mapM fun (address, account) => do
    let (_, nonce, balance, code, storage) ←
      (stateEntry state address account).mapError fun e => s!"state: {repr e}"
    -- A slot that holds 0 is no entry of the storage.
    let storage := storage.filter (·.2 != 0)
    return (hexString address.toList, Json.mkObj ([("nonce", quantityJson nonce),
      ("balance", quantityJson balance.toNat)] ++
      (if code.isEmpty then [] else [("code", dataJson code.toList)]) ++
      (if storage.isEmpty then [] else [("storage", Json.mkObj (storage.map fun (key, word) =>
        (hexString key.toList, dataJson (ByteOrder.toBE 32 word.toNat).toList)))])))
  return Json.mkObj accounts

/-- Run a t8n: the alloc, environment and transactions files, given as texts, at a network.

It gives the texts of `result.json` and `alloc.json`, then the RLP of the transactions that ran.

A reward of -1 runs nothing and gives the state given; any other must be the fork's own. -/
def t8nOf (args : String × String × String × String × String × String) :
    Result (String × String × String) := do
  let (network, chainIdText, allocText, envText, txsText, reward) := args
  let some fork := forkOfNetwork network | rejectArgument none s!"unsupported fork {network}"
  -- The result of an Amsterdam block needs its block access list, which this tool does not give.
  if .glamsterdam ≤ fork then
    rejectArgument none s!"unsupported fork {network}: no blockAccessList in the result"
  let json (what text : String) : Except String Json :=
    (Base.Json.ofText text).mapError fun e => s!"{what} is not JSON: {e}"
  let run : Except String (String × String × String) := do
    -- An empty chain ID would read as 0, so it is declined.
    if chainIdText.isEmpty then throw "--state.chainid: empty"
    let chainId := (← readMessage (readBounded "--state.chainid" 64 (.str chainIdText))).toUInt64
    -- A reward of -1 asks for the result of the state given alone.
    let preStateOnly := reward = "-1"
    -- Any other reward must be the fork's own, which the body pays; none stands for it.
    let forkReward := if .paris ≤ fork then 0 else blockReward fork
    unless preStateOnly || reward.isEmpty do
      let given ← readMessage (readBounded "--state.reward" 256 (.str reward))
      unless given = forkReward do
        throw s!"--state.reward {reward}: only the reward of the fork, {forkReward}, is supported"
    let pre ← readMessage (readAlloc (← json "alloc" allocText))
    let (block, hashes) ← readMessage (readT8nBlock fork (← json "env" envText))
    let txs ← readMessage (readList "txs" readT8nTransaction (← json "txs" txsText))
    -- At a reward of -1 this tool declines transactions and withdrawals.
    let withdrawals := if h : .shapella ≤ fork then block.withdrawals h else []
    if preStateOnly && !(txs.isEmpty && withdrawals.isEmpty) then
      throw "--state.reward -1 with transactions or withdrawals is not supported"
    -- The chain holds the one fork from its start, with the deposit contract of Mainnet.
    let config : ChainConfig :=
      { chainId, activations := [(fork, .block 0)]
        depositContractAddress := ChainConfig.mainnet.depositContractAddress }
    let env := blockEnvironment config hashes block.header
    let start : State.BlockState :=
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
        storageClears := ∅ }
    -- A reward of -1 asks for the root of the state given, so no step runs.
    let (ran, rejected) ← if preStateOnly then pure ([], [])
      else admitTransactions env block start txs
    let block := { block with transactions := ran.map (·.2) }
    let output ← if preStateOnly then
        pure { body := .init start, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
               transactionResults := [], requests := [], accessListHash := none }
      else (applyBody config env block start).mapError blockErrorMessage
    let body ← (encode (.list (← (block.transactions.mapM bodyItem).mapError rlpMessage))).mapError
      rlpMessage
    return (Base.Json.toText (← t8nResultJson block output ran rejected),
      Base.Json.toText (← allocJson output.block.applyChanges), hexString body.toList)
  match run with
  | .ok texts => pure texts
  | .error reason => rejectArgument none reason

/-- Run a t8n: the alloc, environment and transactions files, given as texts, at a network.

It gives the texts of `result.json` and `alloc.json`, then the RLP of the transactions that ran.

A transaction that may not enter the block is listed in `rejected`, and the block goes on.

The chain ID and the block reward are texts; an empty reward is the fork's.

It declines Amsterdam, ommers, early withdrawals, and a reward it cannot pay as asked. -/
@[export eth_t8n]
def t8nExport (args : PyValue) : Result PyValue :=
  pyExport t8nOf args

end EthLib.Execution.Transactions.Exports
