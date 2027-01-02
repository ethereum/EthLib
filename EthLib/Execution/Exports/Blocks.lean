module

public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.Exports.Errors
public import EthLib.Execution.Blocks
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Serialization.Exports.Rlp

/-!
# `Exports.Blocks`

C-ABI exports for headers and blocks, callable from the Python C extension.

A fork crosses the boundary as the name of its case in Lean, such as `shapella`.

A header, a block or a receipt crosses it as its bytes.

Each operation decodes at the fork first, the ommers of a block too.

A rejected input comes back as the code and the message of its RLP error.

An unknown fork name has code 0, since no error type covers it.

So does an argument that Lean cannot read.

Every operation here holds up to Heze, except the check of a block access list alone.

That check keeps the limit of Glamsterdam, without the system items that EIP-8483 adds.

Glamsterdam adds two header fields, by EIP-7928 and EIP-7843.

The receipts of a block hold up to BPO5, since Glamsterdam changes the gas that a block counts.
-/

public section

namespace EthLib.Execution.Blocks.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument forkUpTo oneLine pyExport
  rejectArgument toResult)

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions (TxType)

/-- The hash of a header in RLP form, after the decoder at the fork accepts it. -/
@[export eth_block_header_hash]
def headerHashExport (fork header : ByteArray) : Result ByteArray := do
  let fork ← forkUpTo .heze fork
  let h : Header fork ← toResult "header rejected" (Codec.decode header)
  return ⟨(← toResult "header has no hash" h.hash).toArray⟩

/-- The RLP form of a block, decoded at the fork and encoded again.

Each transaction stays the item that it is, so any transaction form passes. -/
@[export eth_block_reencode]
def reencodeExport (fork block : ByteArray) : Result ByteArray := do
  -- At Glamsterdam and Heze the encoding of the body stays that of BPO2.
  let fork ← forkUpTo .heze fork
  let b : Block fork Item ← toResult "block rejected" (Block.decode (fun _ => fork) block)
  toResult "block has no encoding" b.encode

/-- The forks of a chain by block number, from their RLP form: a list of `[name, first block]`.

The first fork starts at block 0, so each block has a fork.

The chain ID, the deposit contract and the blob schedules play no part. -/
def chainOfForks (forks : ByteArray) : Result ChainConfig := do
  let entries : List (List Item) ← toResult "forks rejected" (Codec.decode forks)
  let activations ← entries.mapM fun
    | [.bytes name, first] => do
      let fork ← forkUpTo .heze name
      let first : Nat ← toResult "fork block rejected" (Codec.ofItem first)
      pure (fork, Activation.block first)
    | _ => rejectArgument none "a fork is not a list of a name and a block number"
  -- The chain ID and the deposit contract play no part in the order of the forks.
  let config : ChainConfig :=
    { chainId := 0, depositContractAddress := Vector.replicate 20 0, activations := activations }
  -- Forks out of order have code 0, since no error type covers them.
  if !decide config.Ordered then
    rejectArgument none "the forks are not in the order of the timeline"
  match activations with
  | (_, .block 0) :: _ => pure config
  | _ => rejectArgument none "the first fork does not start at block 0"

/-- The fork of a block number, on a chain whose first fork starts at block 0. -/
def forkAtBlock (config : ChainConfig) (number : Nat) : Fork :=
  (config.activeFork number 0).getD .frontier

/-- A block in its RLP item, with each header at the fork of its own number on the chain. -/
def blockOnChain (config : ChainConfig) (item : Item) :
    Result ((fork : Fork) × Block fork Item) := do
  let number ← toResult "block rejected" do
    let header :: _ ← item.toItems | .error (.wrongFieldCount 3 0)
    Header.numberOfItem header
  pure ⟨_, ← toResult "block rejected"
    (Block.ofItem (fork := forkAtBlock config number) (forkAtBlock config) item)⟩

/-- A receipt error reaches Python with its code, and its message names the error. -/
instance : ExportError ReceiptError where
  -- A receipt error has a code from 101.
  code := ReceiptError.code
  message := reprStr

/-- The transaction type and the receipt that some bytes hold at the fork. -/
def decodeReceiptAt (fork : Fork) (receipt : ByteArray) : Result (TxType × Receipt fork) :=
  toResult "receipt rejected" (decodeReceipt fork receipt)

/-- The bytes of a receipt, decoded at the fork and encoded again with its transaction type. -/
@[export eth_receipt_reencode]
def receiptReencodeExport (fork receipt : ByteArray) : Result ByteArray := do
  -- At Glamsterdam and Heze the encoding of the receipt stays that of BPO2.
  let fork ← forkUpTo .heze fork
  let (type, r) ← decodeReceiptAt fork receipt
  toResult "receipt has no encoding" (encodeReceipt type r)

/-- The logs Bloom filter of the logs of a receipt, decoded at the fork. -/
@[export eth_receipt_logs_bloom]
def receiptLogsBloomExport (fork receipt : ByteArray) : Result ByteArray := do
  let fork ← forkUpTo .heze fork
  let (_, r) ← decodeReceiptAt fork receipt
  return ⟨(logsBloom r.logs).toArray⟩

/-- Check the RLP size of a block, decoded at the fork: from Fusaka, at most 8 MiB.

The bound is `MAX_RLP_BLOCK_SIZE` of [EIP-7934][eip-7934], 10 MiB less a margin of 2 MiB.

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#block-size-cap -/
@[export eth_block_validate_size]
def validateSizeExport (fork block : ByteArray) : Result UInt8 := do
  let fork ← forkUpTo .heze fork
  let b : Block fork Item ← toResult "block rejected" (Block.decode (fun _ => fork) block)
  toResult none ((validateBlockSize b).map fun () => 1)

/-- The blob schedules that a chain sets itself.

Each is four integers: activation time, target, maximum and update fraction.

The header check needs no fork for a blob schedule, so none carries one. -/
def blobSchedulesOf (entries : List (Nat × Nat × Nat × Nat)) :
    Result (List BlobScheduleActivation) :=
  entries.mapM fun (time, target, max, fraction) =>
    match BlobSchedule.ofNat target max fraction with
    | .ok blobSchedule => pure { fork := none, activation := .time time, blobSchedule }
    -- No error code covers a blob schedule of the binding, so its code is 0.
    | .error reason => rejectArgument none s!"a blob schedule breaks a bound: {reprStr reason}"

/-- The arguments of a header check.

They are the forks of the parent and of the header, then the parent and the header in RLP.

Last come the blob schedules of the chain.

The header checks take and return typed Python values, and a blob schedule is four integers. -/
abbrev HeaderCheckArgs := String × String × ByteArray × ByteArray × List (Nat × Nat × Nat × Nat)

/-- The parent and the header of a header check, decoded at their forks, and a blob schedule.

The blob schedule is the header's, on a chain that sets the given blob schedules. -/
def headerCheckInputs (args : HeaderCheckArgs) :
    Result ((parentFork fork : Fork) × Header parentFork × Header fork ×
      Since .dencun fork BlobSchedule) := do
  let (parentFork, fork, parent, header, blobSchedules) := args
  -- At Glamsterdam and Heze the checks of a header against its parent stay those of BPO2.
  let parentFork ← forkUpTo .heze parentFork.toUTF8
  let fork ← forkUpTo .heze fork.toUTF8
  let parent : Header parentFork ← toResult "parent rejected" (Codec.decode parent)
  let header : Header fork ← toResult "header rejected" (Codec.decode header)
  -- The chain's forks, chain ID and deposit contract play no part in the blob schedule.
  let blobSchedules ← blobSchedulesOf blobSchedules
  let config : ChainConfig :=
    { chainId := 0, depositContractAddress := Vector.replicate 20 0, activations := [],
      blobSchedules := blobSchedules }
  return ⟨parentFork, fork, parent, header,
    Fees.BlobBaseFee.chainBlobSchedule config fork header.number header.timestamp.toNat⟩

/-- Check a header at a fork against its parent at the parent's fork, at every fork.

The header's blob schedule is the last given one that it has reached, else that of its fork. -/
def validateHeaderOf (args : HeaderCheckArgs) : Result Unit := do
  let ⟨parentFork, fork, parent, header, blobSchedule⟩ ← headerCheckInputs args
  if hFork : parentFork ≤ fork then
    -- A failed header check has a code from 201.
    toResult none (validateHeader hFork parent header blobSchedule)
  else rejectArgument none "the parent's fork is after the fork"

/-- Check a header at a fork against its parent at the parent's fork, at every fork.

The arguments are the forks of the parent and of the header, the parent and the header in RLP.

Last come the blob schedules that the chain sets, each four integers.

The header's blob schedule is the last given one that it has reached, else that of its fork. -/
@[export eth_block_validate_header]
def validateHeaderExport (args : PyValue) : Result PyValue :=
  pyExport validateHeaderOf args

/-- Check a header against its parent at two named forks, every check but the proof of work.

The header's blob schedule is the last given one that it has reached, else that of its fork. -/
def checkHeaderOf (args : HeaderCheckArgs) : Result Unit := do
  let ⟨parentFork, fork, parent, header, blobSchedule⟩ ← headerCheckInputs args
  if hFork : parentFork ≤ fork then
    -- A failed header check has a code from 201.
    toResult none (checkHeaderWithoutSeal hFork parent header blobSchedule)
  else rejectArgument none "the parent's fork is after the fork"

/-- Check a header against its parent at two named forks, every check but the proof of work.

Test chains that run without proof of work check their headers this way.

The arguments are those of the full check of a header.

The header's blob schedule is the last given one that it has reached, else that of its fork. -/
@[export eth_block_check_header]
def checkHeaderExport (args : PyValue) : Result PyValue :=
  pyExport checkHeaderOf args

/-- Whether a header has the extra data that the DAO Fork asks of its first ten blocks.

The chain activates the DAO Fork at block `daoBlock`, which is 1,920,000 on mainnet.

A header outside those ten blocks passes, and from Paris every header passes. -/
@[export eth_block_dao_extra_data_valid]
def daoExtraDataValidExport (daoBlock : UInt64) (fork header : ByteArray) : Result UInt8 := do
  let fork ← forkUpTo .heze fork
  let header : Header fork ← toResult "header rejected" (Codec.decode header)
  let config : ChainConfig :=
    { chainId := 1, depositContractAddress := Vector.replicate 20 0,
      activations := [(.daoFork, .block daoBlock.toNat)] }
  pure (if daoExtraDataValid config header then 1 else 0)

/-- The transaction that an item of a block holds at the fork. -/
def transactionOfItem (fork : Fork) (item : Item) : Result Transactions.Transaction :=
  -- A transaction of a block that does not decode has code 0, since no error type covers it.
  toResult none ((Transactions.decodeBodyTransaction fork item).mapError
    fun e => UnreadArgument.mk s!"transaction rejected: {reprStr e}")

/-- A root, or the code and the message of its trie error. -/
def runTrie (act : Except Trie.TrieError Hash32) : Result ByteArray :=
  match act with
  | .ok hash => return ⟨hash.toArray⟩
  -- An RLP error keeps its own code, and any other trie error has code 0.
  | .error (.rlp e) => toResult "no root" (.error e : Except RlpError ByteArray)
  -- A trie with an empty value is such another error, with code 0.
  | .error e => rejectArgument "no root" (oneLine e)

/-- The transactions root of the transactions of a block, decoded at the fork. -/
@[export eth_block_transactions_root]
def transactionsRootExport (fork block : ByteArray) : Result ByteArray := do
  let fork ← forkUpTo .heze fork
  let b : Block fork Item ← toResult "block rejected" (Block.decode (fun _ => fork) block)
  runTrie (transactionsRoot (← b.transactions.mapM (transactionOfItem fork)))

/-- The withdrawals root of the withdrawals of a block, decoded at a fork from Shapella. -/
@[export eth_block_withdrawals_root]
def withdrawalsRootExport (fork block : ByteArray) : Result ByteArray := do
  let fork ← forkUpTo .heze fork
  let b : Block fork Item ← toResult "block rejected" (Block.decode (fun _ => fork) block)
  if h : .shapella ≤ fork then runTrie (withdrawalsRoot (b.withdrawals h))
  else rejectArgument none "the fork is before Shapella"

/-- A deposit log error reaches Python with its code, and its message names the error. -/
instance : ExportError DepositError where
  -- A deposit log in another layout has a code from 301.
  code := DepositError.code
  message := reprStr

/-- The data of the deposit requests of logs, given as the RLP list of the logs, in order.

The first argument is the 20-byte address of the deposit contract of the chain. -/
@[export eth_block_deposit_requests]
def depositRequestsExport (depositContract logs : ByteArray) : Result ByteArray := do
  let address : Address ← toResult none (Base.exactBytes 20 depositContract fun _ =>
    UnreadArgument.mk "the deposit contract address is not 20 bytes")
  let logs : List Log ← toResult "logs rejected" (Codec.decode logs)
  toResult "deposit log rejected" (depositRequests address logs)

/-- The requests hash of request lists, given as an RLP list of byte strings.

Each list is its type byte, then its data. -/
@[export eth_block_requests_hash]
def requestsHashExport (requests : ByteArray) : Result ByteArray := do
  let requests : List ByteArray ← toResult "requests rejected" (Codec.decode requests)
  return ⟨(requestsHash requests).toArray⟩

/-- The hash of a block access list in RLP form, after the decoder accepts it. -/
@[export eth_block_access_list_hash]
def blockAccessListHashExport (bal : ByteArray) : Result ByteArray := do
  let bal : BlockAccessList ← toResult "block access list rejected" (Codec.decode bal)
  return ⟨(← toResult "block access list has no encoding" (BlockAccessList.hash bal)).toArray⟩

/-- A block access list error reaches Python with its code, and its message names the error. -/
instance : ExportError BlockAccessList.Error where
  -- A block access list that breaks a rule of its form has a code from 401.
  code := BlockAccessList.Error.code
  message := reprStr

/-- Check a block access list in RLP form alone, at a fork, for a gas limit.

The list starts at Glamsterdam, where [EIP-7773][eip-7773] puts EIP-7928.

From Heze, the [size limit][eip-8483] of EIP-8483 adds 12,000 system items.

[eip-7773]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7773.md#eips-scheduled-for-inclusion
[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#block-access-list-size-limit -/
@[export eth_block_access_list_check]
def blockAccessListCheckExport (fork bal : ByteArray) (gasLimit : UInt64) : Result UInt8 := do
  let fork ← forkUpTo .heze fork
  -- A fork before Glamsterdam has code 0.
  if fork < .glamsterdam then rejectArgument none "the fork is before Glamsterdam"
  let bal : BlockAccessList ← toResult "block access list rejected" (Codec.decode bal)
  -- The size limit of the fork, with the system items that EIP-8483 adds from Heze.
  toResult "block access list invalid"
    ((BlockAccessList.check fork bal gasLimit.toNat).map fun () => 1)

/-- One transaction of a block: its type, its outcome, the gas it used and its logs.

The input is the RLP list of the four, where the outcome has the form it has in a receipt. -/
def resultOfItem (fork : Fork) (item : Item) : Result (TxType × Outcome fork × Nat × List Log) := do
  match ← toResult "result rejected" (item.fields 4) with
  | [type, outcome, gas, logs] =>
    let type : Nat ← toResult "type rejected" (Codec.ofItem type)
    -- No error type covers this bound of the binding, so its code is 0.
    if 256 ≤ type then rejectArgument none "type is 256 or more"
    -- A byte of no transaction type has no receipt, with the code 0 too.
    let some type := TxType.ofByte? type.toUInt8 | rejectArgument none "type is no transaction type"
    return (type, ← toResult "outcome rejected" (Codec.ofItem outcome),
      ← toResult "gas rejected" (Codec.ofItem gas), ← toResult "logs rejected" (Codec.ofItem logs))
  | _ => rejectArgument none "a result is not a list of four items"

/-- The receipts root of a block and the bytes of each receipt, from its transaction results.

The input is the RLP list of the results of the transactions, in order. -/
def makeReceiptsOf (args : String × ByteArray) : Result (ByteArray × List ByteArray) := do
  let (fork, results) := args
  let fork ← forkUpTo .bpo5 fork.toUTF8
  let items ← toResult "results rejected" ((← toResult "results rejected" (decode results)).toItems)
  let results ← items.mapM (resultOfItem fork)
  let receipts := makeReceipts (results.map fun (_, rest) => rest)
  let typed := (results.map (·.1)).zip receipts
  let root ← runTrie (receiptsRoot typed)
  let bytes ← typed.mapM fun (type, r) => toResult "receipt has no encoding" (encodeReceipt type r)
  return (root, bytes)

/-- The receipts root of a block and the bytes of each receipt, from its transaction results.

The arguments are the name of the fork and the RLP list of the results of the transactions. -/
@[export eth_block_make_receipts]
def makeReceiptsExport (args : PyValue) : Result PyValue :=
  pyExport makeReceiptsOf args

end EthLib.Execution.Blocks.Exports
