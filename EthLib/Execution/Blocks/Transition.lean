module

public import EthLib.Execution.Blocks.DaoFork
public import EthLib.Execution.Blocks.Ommers
public import EthLib.Execution.Blocks.Rewards
public import EthLib.Execution.Blocks.Roots
public import EthLib.Execution.Blocks.Size
public import EthLib.Execution.Blocks.SystemCall
public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Execution.Transactions.FrameProcess

/-!
# `Blocks.Transition`

The state transition of a block: from the chain before it, the state after it, or why it fails.

Each failure has its own error.

An error that aborts the run, such as missing code, makes the block neither valid nor invalid.

Sections 4.4.4 and 12 of the Yellow Paper, Shanghai version, define it: [`Paper.tex`][yp].

Section 11 of the Berlin version defines it before Paris: [`Paper.tex`][yp-berlin].

No EIP or version of the Yellow Paper orders all the steps of a block together.

The step comments cite an EIP or the paper for each step that one writes out.

The EIPs that change it:

- [EIP-3675][eip-3675], no ommers and no reward from Paris
- [EIP-4895][eip-4895], the withdrawals
- [EIP-4844][eip-4844], the blob gas used
- [EIP-7685][eip-7685], the requests hash
- [EIP-7934][eip-7934], the most bytes of a block
- [EIP-7778][eip-7778], the gas of a block without the refunds, in Last Call
- [EIP-7928][eip-7928], the block access list, in Last Call
- [EIP-8037][eip-8037], the two counts of gas of a block and the gas of a receipt, in Last Call

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[yp-berlin]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#specification
[eip-4895]: https://eips.ethereum.org/EIPS/eip-4895#specification
[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension
[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#specification
[eip-7778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7778.md#specification
[eip-7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#state-transition-function
[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState stateRoot)
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-! ## The chain -/

/-- The chain before a block: its configuration, its state and its recent blocks.

It also holds the checks of the protocol verifiers that the node runs on its blocks. -/
structure BlockChain where
  /-- The configuration of the chain. -/
  config : ChainConfig
  /-- The state after the last block. -/
  state : State
  /-- The recent blocks, oldest first, the last block last. -/
  recent : List RecentBlock
  /-- The checks of the protocol verifiers, which by default reject every leanSPHINCS proof. -/
  verifiers : ProofVerifiers := .rejectAll

/-- The chain after a block that passes its transition.

It keeps the configuration and takes the state after the block.

It appends the block to the recent blocks, and keeps the last 255 of them.

The hashes of the blocks before the next block read only those 255, so no older block is needed.

Their 255 parent hashes and the hash of the last block make 256 hashes.

That is the most that BLOCKHASH reads in Appendix H of the [Yellow Paper][yp].

There `P(h, n, a)` is 0 once `a = 256`.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/
def BlockChain.addBlock (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (post : State) : BlockChain :=
  -- The block joins the recent blocks, last.
  let recent := chain.recent ++ [⟨fork, block.header, block.ommers⟩]
  -- Only the last 255 recent blocks stay.
  { chain with state := post, recent := recent.drop (recent.length - 255) }

/-- The hashes of the blocks before a block, oldest first, from the recent blocks of its chain.

They are the parent hash of each of the last 255 blocks, then the hash of the last block. -/
def recentHashes (recent : List RecentBlock) : Except BlockError (List Hash32) := do
  let last := recent.drop (recent.length - 255)
  match last.getLast? with
  | none => return []
  | some parent =>
    let hash ← parent.header.hash.mapError .encoding
    return last.map (·.header.parentHash) ++ [hash]

/-- The block environment of a block at `fork`, on the chain with configuration `config`.

`hashes` are the hashes of the blocks before it, oldest first.

A simulation can set the base fee per blob gas.

`verifiers` are the checks of the protocol verifiers that the caller supplies.

By default they reject every leanSPHINCS proof. -/
def blockEnvironment {fork : Fork} (config : ChainConfig) (hashes : List Hash32)
    (header : Header fork) (blobGasPrice : Option Nat := none)
    (verifiers : ProofVerifiers := .rejectAll) : BlockEnvironment fork where
  chainId := config.chainId
  coinbase := header.coinbase
  number := header.number
  gasLimit := header.gasLimit
  timestamp := header.timestamp
  difficulty := header.difficulty
  blockHashes := hashes
  baseFeePerGas := header.baseFeePerGas
  prevRandao := fun _ => header.prevRandao
  excessBlobGas := header.excessBlobGas
  parentBeaconBlockRoot := header.parentBeaconBlockRoot
  slotNumber := header.slotNumber
  -- From Dencun, the blob schedule of a block is the chain's own, as EIP-7892 lets a chain set it.
  blobSchedule :=
    Fees.BlobBaseFee.chainBlobSchedule config fork header.number header.timestamp.toNat
  blobGasPrice
  verifiers

/-! ## The body -/

/-- What a transaction of a body returns beside its receipt. -/
structure TransactionResult where
  /-- The output of its message: the data that it returned, or the data of its revert. -/
  output : ByteArray
  /-- The gas that it used before its refund, at least the call data floor from Pectra. -/
  gasBeforeRefund : Nat
  /-- The error that stopped its message, or none when the message succeeded. -/
  error : Option EvmError
  /-- The logs that a simulation with traced transfers reports for it, oldest first.

  Every run computes them, and no rule of the block reads them. -/
  simulatedLogs : List Log

/-- What the body of a block gives, at `fork`. -/
structure BodyOutput (fork : Fork) where
  /-- The block state and the builder of the block access list, after the body so far. -/
  body : BodyState
  /-- The gas counts of the transactions. -/
  gas : BlockGas
  /-- The gas that the transactions used, after their refunds, which the receipts add up. -/
  cumulativeGasUsed : Nat
  /-- The receipt of each transaction, with the type of the transaction. -/
  receipts : List (TxType × Receipt fork)
  /-- The logs of the transactions, oldest first. -/
  logs : List Log
  /-- The result of each transaction, oldest first, which no rule of the block reads. -/
  transactionResults : List TransactionResult

/-- The block state, with the writes of the body so far. -/
def BodyOutput.block {fork : Fork} (output : BodyOutput fork) : BlockState :=
  output.body.blockState

/-- What a simulation changes in the run of a body.

By default nothing changes, as in a real block.

The system calls of the block keep every precompile at its own address. -/
structure BodyOverrides where
  /-- The sender of the transaction at each index, given in place of its signature. -/
  senders : Nat → Option Address := fun _ => none
  /-- The address of the precompile that a call to each address runs, if any. -/
  precompiles : Address → Option Address := some
  /-- The rules of a transaction that the simulation lifts. -/
  lifted : LiftedRules := {}
  /-- Whether the block access list must fit the item limit of the fork. -/
  enforceItemCap : Bool := true

/-- Run the transaction `tx`, the `index`-th of its block, after the transactions before it.

It runs in the monad `N`, and the observer sees each event of its frames, then its output.

It fails when the transaction cannot enter the block. -/
def applyTransactionWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (index : Nat) (before : BodyOutput fork) (tx : Transaction)
    (overrides : BodyOverrides := {}) : N (BodyOutput fork) := do
  -- The transaction must be able to enter the block.
  let included ← liftExcept ((checkInclusion env.chainId env before.gas
    (.ofBlock before.block) tx (overrides.senders index) overrides.lifted).mapError
    (BlockError.invalidTransaction index))
  let out ← obs.abort (processTransactionWith obs.observeTransaction env before.block included tx
    overrides.precompiles overrides.lifted)
  obs.onTransaction index included tx out
  -- The transaction runs at position `index + 1` of the block access list.
  --
  -- From Fusaka, EIP-7934 caps the RLP form at 8 MiB: fewer than 2^32 - 1 transactions fit.
  let body ← liftExcept
    (((before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall out.state).mapError
      BlockError.state)
  -- The block counts the gas of the transaction by its counts of gas.
  let gas := before.gas.add out.blockGas
  -- The receipts add up the gas used after the refunds, as EIP-8037 keeps it.
  let cumulativeGasUsed := before.cumulativeGasUsed + out.gasUsed
  -- Before Byzantium, the receipt holds the state root after the transaction.
  let outcome : Outcome fork ← if h : .byzantium ≤ fork then pure (.status h out.error.isNone)
    else liftExcept (.postState (Nat.lt_of_not_le h) <$>
      (stateRoot keccak256 body.blockState.applyChanges).mapError BlockError.trie)
  return { body, gas, cumulativeGasUsed
           receipts :=
             before.receipts ++ [(tx.type, makeReceipt outcome cumulativeGasUsed out.logs.toList)]
           logs := before.logs ++ out.logs.toList
           -- The result of the transaction is also recorded.
           transactionResults := before.transactionResults ++
             [{ output := out.messageOutput, gasBeforeRefund := out.gasBeforeRefund
                error := out.error, simulatedLogs := out.simulatedLogs.toList }] }

/-- Run the transaction `tx`, the `index`-th of its block, after the transactions before it.

It is the run with no observer, in the monad of errors.

It fails when the transaction cannot enter the block. -/
def applyTransaction {fork : Fork} (env : BlockEnvironment fork) (index : Nat)
    (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides := {}) :
    Except BlockError (BodyOutput fork) :=
  applyTransactionWith .none env index before tx overrides

/-- Run the frame transaction `tx`, the `index`-th of its block, after the transactions before it.

It fails when the transaction cannot enter the block, or when it is invalid once its frames run.

No observer sees it: the observers of a body watch transactions with one call. -/
def applyFrameTransaction {fork : Fork} {N : Type → Type} [Monad N] [MonadExceptOf BlockError N]
    (env : BlockEnvironment fork) (index : Nat) (before : BodyOutput fork)
    (tx : FrameTransactions.FrameTransaction) (overrides : BodyOverrides := {}) :
    N (BodyOutput fork) := do
  -- The transaction must be able to enter the block.
  let included ← liftExcept ((checkFrameInclusion env.chainId env before.gas
    (.ofBlock before.block) tx).mapError (BlockError.invalidTransaction index))
  -- Its frames run, then it settles its gas and pays its fees.
  --
  -- A failed `VERIFY` frame, a `SENDER` frame before approval, or no payer makes it invalid.
  let out ← liftExcept ((processFrameTransaction fork env included.validation (included.env tx)
    included.fees (baseFeeOf env) (blobGasPriceOf env) included.state
    overrides.precompiles).mapError
    fun
      | .invalid reason =>
        BlockError.invalidTransaction index (.transaction (.frameExecution reason))
      | .aborted e => BlockError.aborted e)
  -- The transaction runs at position `index + 1` of the block access list.
  let body ← liftExcept
    (((before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall out.state).mapError
      BlockError.state)
  -- EIP-8141: the block counts the execution gas and the state gas of the settlement.
  --
  -- It counts the blob gas of the transaction too.
  let gas := before.gas.add ⟨out.settlement.executionGas, out.settlement.stateGas,
    calculateTotalBlobGas (.frame tx)⟩
  -- The receipts add up the gas that the payer paid.
  let cumulativeGasUsed := before.cumulativeGasUsed + out.settlement.gasUsed
  return { body, gas, cumulativeGasUsed
           receipts := before.receipts ++ [(.frame,
             .frame included.since cumulativeGasUsed out.payer out.receipts)]
           logs := before.logs ++ out.logs
           -- The result has no output and no error of its own, since each frame has its status.
           --
           -- Its gas before the refund is its execution gas held to the floor, plus its state gas.
           --
           -- A simulation reports the logs of its frames.
           transactionResults := before.transactionResults ++
             [{ output := .empty
                gasBeforeRefund := out.settlement.executionGas + out.settlement.stateGas
                error := none, simulatedLogs := out.logs }] }

/-- Run the transaction `tx`, the `index`-th of its block, after the transactions before it.

A frame transaction runs by the rules of EIP-8141, and any other by the rules of one call.

It runs in the monad `N`, with the runs of the observer, which sees only the latter. -/
def applyBodyTransactionWith {fork : Fork} {M N : Type → Type} [Monad M]
    [MonadExceptOf EvmError M] [Monad N] [MonadExceptOf BlockError N]
    (obs : BodyObserver M N fork) (env : BlockEnvironment fork)
    (index : Nat) (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides := {}) :
    N (BodyOutput fork) :=
  match tx with
  -- EIP-8141: a frame transaction has its own flow from its checks on.
  | .frame tx => applyFrameTransaction env index before tx overrides
  | tx => applyTransactionWith obs env index before tx overrides

/-- Run the transaction `tx`, the `index`-th of its block, after the transactions before it.

It is the run with no observer, in the monad of errors. -/
def applyBodyTransaction {fork : Fork} (env : BlockEnvironment fork) (index : Nat)
    (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides := {}) :
    Except BlockError (BodyOutput fork) :=
  applyBodyTransactionWith .none env index before tx overrides

/-- Run the transactions of a block in order, from the body so far.

It runs in the monad `N`, and the observer sees each event of their frames and each output. -/
def applyTransactionsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (body : BodyState) (transactions : List Transaction)
    (overrides : BodyOverrides := {}) : N (BodyOutput fork) :=
  transactions.zipIdx.foldlM
    (fun before (tx, index) => applyBodyTransactionWith obs env index before tx overrides)
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }

/-- Run the transactions of a block in order, from the body so far.

It is the run with no observer, in the monad of errors. -/
def applyTransactions {fork : Fork} (env : BlockEnvironment fork) (body : BodyState)
    (transactions : List Transaction) (overrides : BodyOverrides := {}) :
    Except BlockError (BodyOutput fork) :=
  applyTransactionsWith .none env body transactions overrides

/-- Run a writing step on a block state, as a transaction of its own. -/
def runAsTransaction (block : BlockState)
    (step : TransactionState → Except State.StateError TransactionState) :
    Except BlockError BlockState := do
  let tx ← (step (.ofBlock block)).mapError .state
  return tx.incorporateTxIntoBlock.blockState

/-- The block state at the start of a body at `fork`, after the DAO transfer if it runs there.

The transfer runs at the first block of the DAO Fork on the chain `config`, and only before Paris.

[EIP-779][eip-779] activates that fork at block 1,920,000 of Mainnet.

[eip-779]: https://eips.ethereum.org/EIPS/eip-779#specification -/
def daoTransfer (config : ChainConfig) (fork : Fork) (number : Nat) (start : BlockState) :
    Except BlockError BlockState :=
  -- EIP-779: at the beginning of block 1920000, all ether of the accounts in `L` moves.
  --
  -- Here it moves at the chain's DAO Fork block, before Paris, as the body starts.
  --
  -- The gate at Paris is a choice of this specification.
  --
  -- That gate keeps every later block from running the transfer.
  --
  -- The extra data rule of the fork has the same gate.
  if fork < .paris ∧ daoForkBlock config = some number then
    runAsTransaction start (applyDaoFork fork)
  else pure start

/-- The requests of a block at `fork`, after its transactions and withdrawals.

It runs in the monad `N`, and the observer sees each event of the frames of the calls.

The deposits come from the logs of the deposit contract at `depositContract`.

The other requests come from their contracts. -/
def blockRequestsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (depositContract : Address) (env : BlockEnvironment fork) (body : BodyState)
    (logs : List Log) : N RequestsOutput := do
  if .pectra ≤ fork then
    -- The deposit requests, from the logs of the deposit contract.
    let deposits ← liftExcept ((depositRequests depositContract logs).mapError BlockError.deposit)
    -- A checked system call to the withdrawal contract, then to the consolidation contract.
    --
    -- From Glamsterdam, then to the builder deposit and exit contracts.
    let read ← readRequestsWith obs env body
    -- EIP-7685: the requests are in ascending order of request type, so the deposits come first.
    return { read with requestLists := requestList .deposit deposits ++ read.requestLists }
  else return { body, requestLists := [] }

/-- The requests of a block at `fork`, after its transactions and withdrawals.

They are the requests with no observer, in the monad of errors. -/
def blockRequests {fork : Fork} (depositContract : Address) (env : BlockEnvironment fork)
    (body : BodyState) (logs : List Log) : Except BlockError RequestsOutput :=
  blockRequestsWith .none depositContract env body logs

/-- What the whole body of a block gives: the output of its transactions, and its requests. -/
structure BlockOutput (fork : Fork) extends BodyOutput fork where
  /-- The requests of the block, each list with its type byte first. -/
  requests : List ByteArray
  /-- The hash of the block access list, from Glamsterdam, and none before. -/
  accessListHash : Option Hash32

/-- The hash of the block access list of a body at `fork`, or none before Glamsterdam.

With `enforceItemCap`, the list must fit the item limit of the fork for `gasLimit`.

Without it, as in a simulation without validation, the list is not checked.

A built list always passes the other checks of a list alone: its order and its uniqueness. -/
def accessListHashOf (fork : Fork) (body : BodyState) (gasLimit : Nat)
    (enforceItemCap : Bool := true) :
    Except BlockError (Option Hash32) := do
  if fork ≥ .glamsterdam then
    -- The block access list, from the reads and writes of the body.
    let bal := body.accessListBuilder.build
    -- A simulation can lift the item limit.
    if enforceItemCap then (BlockAccessList.check fork bal gasLimit).mapError .blockAccessList
    -- The hash of the list.
    --
    -- The body gives the hash, which the header check reads.
    some <$> (BlockAccessList.hash bal).mapError .encoding
  else return none

/-- Run the body of the block `block` on the block state `start`, at `fork`.

It runs in the monad `N`, and the observer sees each event of its frames and each transaction.

The body runs the system calls, the transactions, the withdrawals and the requests, in that order.

A simulation runs the transactions with its overrides. -/
def applyBodyWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork) (config : ChainConfig)
    (env : BlockEnvironment fork) (block : Block fork Transaction) (start : BlockState)
    (overrides : BodyOverrides := {}) : N (BlockOutput fork) := do
  -- Before Paris, at the first block of the DAO Fork of the chain, the DAO ether moves first.
  let state ← liftExcept (daoTransfer config fork block.header.number start)
  -- EIP-4788, from Dencun, then EIP-2935, from Pectra: a system call each.
  --
  -- Each runs at the start of the block, before any transaction.
  --
  -- The system calls at the start run at position 0 of the block access list.
  let body ← obs.abort (startSystemCallsWith obs env block.header.parentHash (.init state))
  -- Each transaction in order, with its index `i` in the block.
  --
  -- Transaction `i` runs at position `i + 1` of the block access list.
  let output ← applyTransactionsWith obs env body block.transactions overrides
  -- EIP-7928: the operations after the `N` transactions use index `N + 1`.
  --
  -- The index is kept at every fork, and only a body from Glamsterdam builds the list.
  --
  -- From Fusaka, EIP-7934 caps the RLP form at 8 MiB: fewer than 2^32 - 1 transactions fit.
  let body := output.body.beginBlockAccessIndex (UInt32.ofNat (block.transactions.length + 1))
  -- EIP-4895, from Shapella: the withdrawals apply after all the transactions.
  --
  -- The root of the withdrawals is computed with the other roots.
  let body ← if h : .shapella ≤ fork then do
      let tx ← liftExcept ((withdrawalState fork body.blockState (block.withdrawals h)).mapError
        BlockError.state)
      liftExcept ((body.joinCall tx).mapError BlockError.state)
    else pure body
  -- The requests of EIP-7685, from Pectra; the builder requests join at Glamsterdam.
  let requestsOutput ← blockRequestsWith obs config.depositContractAddress env body output.logs
  let body := requestsOutput.body
  let requests := requestsOutput.requestLists
  -- Before Paris, the Berlin paper's stage that applies the rewards, after the transactions.
  --
  -- The beneficiary and the ommers get their rewards here.
  let ommers := block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)
  let state ← liftExcept (runAsTransaction body.blockState fun tx =>
    payRewards fork tx block.header.coinbase block.header.number ommers)
  -- From Glamsterdam, check the size of the block access list and compute its hash.
  let accessListHash ←
    liftExcept (accessListHashOf fork body block.header.gasLimit overrides.enforceItemCap)
  return { output with body := { body with blockState := state }, requests, accessListHash }

/-- Run the body of the block `block` on the block state `start`, at `fork`.

It is the run with no observer, in the monad of errors.

A simulation runs the transactions with its overrides. -/
def applyBody {fork : Fork} (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) (overrides : BodyOverrides := {}) :
    Except BlockError (BlockOutput fork) :=
  applyBodyWith .none config env block start overrides

/-! ## The checks -/

/-- The block with each transaction as its item in the body, for the RLP size of the block. -/
def bodyItems {fork : Fork} (block : Block fork Transaction) :
    Except BlockError (Block fork Serialization.Rlp.Item) := do
  let items ← (block.transactions.mapM bodyItem).mapError .encoding
  return { block with transactions := items }

/-- The checks of a block alone and against the recent chain, before its body runs.

The parent is the last recent block. With `checkSeal` off, the proof of work is left out. -/
def checkBlock {fork : Fork} (config : ChainConfig) (checkSeal : Bool)
    (recent : List RecentBlock) (block : Block fork Transaction) : Except BlockError Unit := do
  -- EIP-7934, from Fusaka: the RLP encoding of the block has at most `MAX_RLP_BLOCK_SIZE` bytes.
  validateBlockSize (← bodyItems block)
  -- The parent is the last recent block.
  --
  -- With no recent block there is no parent, and the block fails with its own error.
  let some parent := recent.getLast? | throw .noParent
  -- The checks of the header against its parent.
  --
  -- A parent at a later fork than the block fails as a wrong parent hash.
  if hFork : parent.fork ≤ fork then
    let blobSchedule :=
      Fees.BlobBaseFee.chainBlobSchedule config fork block.header.number
        block.header.timestamp.toNat
    if checkSeal then validateHeader hFork parent.header block.header blobSchedule
    else checkHeaderWithoutSeal hFork parent.header block.header blobSchedule
  else throw (.wrongParentHash parent.header.hash.toOption block.header.parentHash)
  -- EIP-779: the blocks 1920000 to 1920009 must have `dao-hard-fork` as their extra data.
  --
  -- Here at the chain's DAO Fork block and its next nine, before Paris, after the seal check.
  unless daoExtraDataValid config block.header do
    throw (.wrongDaoExtraData block.header.extraData)
  -- Before Paris, the Berlin paper's stage that validates the ommers.
  if fork < .paris then
    (validateOmmers config checkSeal recent block.header block.ommers).mapError .ommers
  -- From Paris, a block has no ommer, by EIP-3675.
  else unless block.ommers.isEmpty do throw (.ommersAfterParis block.ommers.length)

/-- The roots of a block that its body gives, from the post-state `post`.

They are the transactions root, the state root and the receipts root.

From Shapella, the withdrawals root joins them. -/
structure OutputRoots where
  /-- The root of the transactions. -/
  transactionsRoot : Hash32
  /-- The root of the state after the block. -/
  stateRoot : Hash32
  /-- The root of the receipts. -/
  receiptRoot : Hash32
  /-- The root of the withdrawals, from Shapella. -/
  withdrawalsRoot : Option Hash32

/-- The withdrawals root of a block at `fork`, from Shapella, or none before. -/
def withdrawalsRootOf {fork : Fork} (withdrawals : Since .shapella fork (List Withdrawal)) :
    Except BlockError (Option Hash32) :=
  if h : .shapella ≤ fork then some <$> (withdrawalsRoot (withdrawals h)).mapError .trie
  else .ok none

/-- Compute the roots of a block from its transactions, withdrawals and output, in the monad `N`.

The caller gives the computation of the state root, which runs after the transactions root. -/
def outputRootsWith {fork : Fork} {N : Type → Type} [Monad N] [MonadExceptOf BlockError N]
    (transactions : List Transaction) (withdrawals : Since .shapella fork (List Withdrawal))
    (output : BlockOutput fork) (givenRoot : N Hash32) : N OutputRoots := do
  let txRoot ← liftExcept ((transactionsRoot transactions).mapError BlockError.trie)
  let postRoot ← givenRoot
  let receiptRoot ← liftExcept ((receiptsRoot output.receipts).mapError BlockError.trie)
  let withdrawalRoot ← liftExcept (withdrawalsRootOf withdrawals)
  return ⟨txRoot, postRoot, receiptRoot, withdrawalRoot⟩

/-- Compute the roots of a block from its transactions, its output and the state after it. -/
def outputRoots {fork : Fork} (transactions : List Transaction)
    (withdrawals : Since .shapella fork (List Withdrawal)) (output : BlockOutput fork)
    (post : State) : Except BlockError OutputRoots :=
  -- The state root commits to the whole state after the block.
  outputRootsWith transactions withdrawals output ((stateRoot keccak256 post).mapError .trie)

/-- The state root after a block, from the whole state after it, in the monad `N`.

It is the default, for a caller that holds the whole state before the block. -/
def wholeStateRoot {N : Type → Type} [Monad N] [MonadExceptOf BlockError N]
    (block : BlockState) : N Hash32 :=
  -- The writes of the block apply to the state before it, and the root commits to the result.
  liftExcept ((stateRoot keccak256 block.applyChanges).mapError BlockError.trie)

/-- The checks of a block against what its body gave, in order, each with its error. -/
def outputChecks {fork : Fork} (header : Header fork) (output : BlockOutput fork)
    (roots : OutputRoots) : List (Bool × BlockError) :=
  -- EIP-8037, from Glamsterdam: the gas used is the larger of the execution gas and the state gas.
  --
  -- Before, it is the gas that the transactions used.
  --
  -- The receipts still add up the gas that each transaction used after its refund.
  let gasUsed := output.gas.gasUsed
  -- The gas used equals that of the header.
  [(decide (gasUsed = header.gasUsed), .wrongGasUsed header.gasUsed gasUsed),
    -- The transactions root equals that of the header.
    (decide (roots.transactionsRoot = header.transactionsRoot),
      .wrongTransactionsRoot header.transactionsRoot roots.transactionsRoot),
    -- The state root equals that of the header.
    (decide (roots.stateRoot = header.stateRoot), .wrongStateRoot header.stateRoot roots.stateRoot),
    -- The receipts root equals that of the header.
    (decide (roots.receiptRoot = header.receiptRoot),
      .wrongReceiptRoot header.receiptRoot roots.receiptRoot),
    -- The logs Bloom equals that of the header.
    (decide (logsBloom output.logs = header.bloom),
      .wrongBloom header.bloom (logsBloom output.logs))] ++
  -- From Shapella, the withdrawals root equals that of the header.
  (if h : .shapella ≤ fork then
    [(decide (roots.withdrawalsRoot = some (header.withdrawalsRoot h)),
      .wrongWithdrawalsRoot (header.withdrawalsRoot h) roots.withdrawalsRoot)]
  else []) ++
  -- From Dencun, the blob gas used equals that of the header.
  (if h : .dencun ≤ fork then
    [(decide (output.gas.blob = (header.blobGasUsed h).toNat),
      .wrongBlobGasUsed (header.blobGasUsed h).toNat output.gas.blob)]
  else []) ++
  -- From Pectra, the requests hash equals that of the header.
  (if h : .pectra ≤ fork then
    [(decide (requestsHash output.requests = header.requestsHash h),
      .wrongRequestsHash (header.requestsHash h) (requestsHash output.requests))]
  else []) ++
  -- From Glamsterdam, the hash of the block access list equals that of the header.
  (if h : .glamsterdam ≤ fork then
    [(decide (output.accessListHash = some (header.blockAccessListHash h)),
      .wrongBlockAccessListHash (header.blockAccessListHash h) output.accessListHash)]
  else [])

/-- What the body of a block gives on its chain: its output, and the roots of the header. -/
structure BodyResult (fork : Fork) where
  /-- What the body gave. -/
  output : BlockOutput fork
  /-- The roots of the transactions, the state after the block, the receipts and the withdrawals. -/
  roots : OutputRoots

/-- The state after a block whose body gave `result`. -/
def BodyResult.postState {fork : Fork} (result : BodyResult fork) : State :=
  result.output.block.applyChanges

/-- Run the body of `block` on the chain `chain` with the observer `obs`, and compute its roots.

The body reads none of the header fields that it gives: the roots, the gas counts, the logs Bloom.

Nor does it read the requests hash and the block access list hash.

So a builder can run it before it fills those fields.

The caller supplies the checks of the protocol verifiers, by default those of the chain. -/
def runBodyWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork) (chain : BlockChain)
    (block : Block fork Transaction) (overrides : BodyOverrides := {})
    (blobGasPrice : Option Nat := none)
    (stateRootOf : BlockState → N Hash32 := wholeStateRoot)
    (verifiers : ProofVerifiers := chain.verifiers) : N (BodyResult fork) := do
  -- The body runs in the environment of its header and of the recent hashes of the chain.
  let hashes ← liftExcept (recentHashes chain.recent)
  -- A simulation sets its base fee per blob gas here.
  --
  -- The caller supplies the checks of the protocol verifiers.
  let env := blockEnvironment chain.config hashes block.header blobGasPrice
    verifiers
  -- The body starts from the state of the chain with no write, and a simulation gives overrides.
  let output ← applyBodyWith obs chain.config env block
    { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
      storageClears := ∅ } overrides
  -- By default the state root commits to the whole state after the block.
  --
  -- A caller that holds only a part of the state can give the root from the writes of the block.
  --
  -- Before Byzantium the roots in the receipts still come from the whole state.
  let roots ← outputRootsWith block.transactions block.withdrawals output
    (stateRootOf output.block)
  return { output, roots }

/-- Run the body of `block` on the state of the chain `chain`, and compute the roots it gives.

It is the run with no observer, in the monad of errors.

The body reads none of the header fields that it gives: the roots, the gas counts, the logs Bloom.

Nor does it read the requests hash and the block access list hash.

So a builder can run it before it fills those fields. -/
def runBody (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (overrides : BodyOverrides := {}) (blobGasPrice : Option Nat := none) :
    Except BlockError (BodyResult fork) :=
  runBodyWith .none chain block overrides blobGasPrice

/-- A header with the fields that the body of its block gives, as after a build or a simulation. -/
def fillHeader {fork : Fork} (header : Header fork) (output : BlockOutput fork)
    (roots : OutputRoots) : Header fork :=
  { header with
    stateRoot := roots.stateRoot
    transactionsRoot := roots.transactionsRoot
    receiptRoot := roots.receiptRoot
    bloom := logsBloom output.logs
    gasUsed := output.gas.gasUsed
    withdrawalsRoot := fun _ => roots.withdrawalsRoot.getD 0
    blobGasUsed := fun _ => output.gas.blob.toUInt64
    requestsHash := fun _ => requestsHash output.requests
    blockAccessListHash := fun _ => output.accessListHash.getD 0 }

/-! ## The transition -/

/-- Run the state transition of `block` with an observer, and give the result of its body.

The observer sees the system calls and the transactions of the body, before the output checks.

The fork of the block must be the active fork of the chain at its number and its time.

With `checkSeal` off, the proof of work is left out, as for chains that run without one.

The header must match the state root that `stateRootOf` gives, by default that of the whole state.

A caller that gives another function must show that it gives the root of the whole state.

From Hegotá it fails, since the rules of that fork are not yet specified here. -/
def stateTransitionWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork) (chain : BlockChain)
    (block : Block fork Transaction) (checkSeal : Bool := true)
    (stateRootOf : BlockState → N Hash32 := wholeStateRoot)
    (verifiers : ProofVerifiers := chain.verifiers) : N (BodyResult fork) := do
  -- The fork of the block is the one that the chain activates at it.
  let active := chain.config.activeFork block.header.number block.header.timestamp.toNat
  unless active = some fork do throw (.wrongFork active fork)
  -- The block is first checked alone and against its parent.
  --
  -- The checks of the block: the size, the header and the ommers.
  liftExcept (checkBlock chain.config checkSeal chain.recent block)
  -- Then its body runs on the state after the parent, and gives the roots.
  --
  -- The state root comes from the given function, by default from the whole state.
  let result ← runBodyWith obs chain block (stateRootOf := stateRootOf) (verifiers := verifiers)
  -- Last, the block must agree with what the body gave.
  --
  -- The checks of the header against the output, in order.
  liftExcept (firstFailure (outputChecks block.header result.output result.roots))
  return result

/-- Run the state transition of `block` at `fork` on the chain `chain`, and give the state after.

It is the run with no observer, in the monad of errors.

The fork of the block must be the active fork of the chain at its number and its time.

With `checkSeal` off, the proof of work is left out, as for chains that run without one.

From Hegotá it fails, since the rules of that fork are not yet specified here. -/
def stateTransition (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (checkSeal : Bool := true) : Except BlockError State :=
  -- The changes of the block apply to the state of the chain.
  BodyResult.postState <$> stateTransitionWith .none chain block checkSeal

end EthLib.Execution.Blocks
