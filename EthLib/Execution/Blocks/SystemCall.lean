module

public import EthLib.Execution.Blocks.AccessListBuilder
public import EthLib.Execution.Blocks.Requests
public import EthLib.Execution.Blocks.Validate
public import EthLib.Execution.Transactions.Process

/-!
# `Blocks.SystemCall`

The calls that a block makes to system contracts, outside any transaction.

Each EIP states its call in its section on block processing or on the system call:

- [EIP-4788][eip-4788], the beacon roots contract
- [EIP-2935][eip-2935], the history storage contract
- [EIP-7002][eip-7002], the withdrawal request contract
- [EIP-7251][eip-7251], the consolidation request contract
- [EIP-8282][eip-8282], the builder deposit and exit contracts, in Last Call
- [EIP-8037][eip-8037], the reservoir of state gas, in Last Call

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-8037]: https://eips.ethereum.org/EIPS/eip-8037#system-contracts-and-system-transactions
[eip-8282]: https://eips.ethereum.org/EIPS/eip-8282#request-queue-and-system-call
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions
  (Included LiftedRules Transaction TransactionObserver TransactionOutput processMessageCallWith
    processTransaction processTransactionWith startAccessedAddressesOf)

/-! ## Addresses and gas -/

/-- The gas of a system call. -/
def SYSTEM_TRANSACTION_GAS : Nat := 30000000

/-- The reservoir of state gas of a system call at `fork`.

From Glamsterdam, it is the state gas of 16 new storage slots, 1,566,720.

Before Glamsterdam, it is 0. -/
def systemReservoir (fork : Fork) : Nat :=
  (gasSchedule fork).SYSTEM_RESERVOIR

/-- The beacon roots contract of EIP-4788. -/
def BEACON_ROOTS_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02)

/-- The history storage contract of EIP-2935. -/
def HISTORY_STORAGE_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000F90827F1C53a10cb7A02335B175320002935)

/-- The withdrawal request contract of EIP-7002. -/
def WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x00000961Ef480Eb55e80D19ad83579A64c007002)

/-- The consolidation request contract of EIP-7251. -/
def CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000BBdDc7CE488642fb579F8B00f3a590007251)

/-- The builder deposit contract of EIP-8282. -/
def BUILDER_DEPOSIT_CONTRACT_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x0000bFF46984e3725691FA540a8C7589300D8282)

/-- The builder exit contract of EIP-8282. -/
def BUILDER_EXIT_CONTRACT_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x000064D678505ad48F8cCb093BC65613800E8282)

/-! ## The call -/

/-- What a system call leaves. -/
structure SystemCallOutput where
  /-- The state of the call once it has run, before its writes join the block. -/
  state : TransactionState
  /-- The data that the call returned. -/
  output : ByteArray
  /-- The error that stopped the call, or none when it succeeded. -/
  error : Option EvmError

/-- The block state, with the writes of the call. -/
def SystemCallOutput.block (output : SystemCallOutput) : BlockState :=
  output.state.incorporateTxIntoBlock.parent

/-- The message of a system call to `target` with the data `data`, at `fork`.

It comes from the system address, with 30,000,000 gas and no value.

Its code is empty until the call reads the code of `target`. -/
def systemMessage {fork : Fork} (env : BlockEnvironment fork) (target : Address)
    (data : ByteArray) : Message fork where
  blockEnv := env
  -- EIP-4788: the call runs as `SYSTEM_ADDRESS`.
  --
  -- The price per gas is the base fee, which no EIP states.
  txEnv := { origin := SYSTEM_ADDRESS
             gasPrice := if h : .london ≤ fork then env.baseFeePerGas h else 0
             blobVersionedHashes := fun _ => [] }
  caller := SYSTEM_ADDRESS
  target := some target
  currentTarget := target
  -- EIP-4788: a gas limit of 30000000; EIP-2935, EIP-7002, EIP-7251 and EIP-8282 agree.
  --
  -- This gas does not count against the gas limit of the block, and nobody pays for it.
  --
  -- So the call adds to neither gas count of the block.
  gas := SYSTEM_TRANSACTION_GAS
  -- EIP-8037: from Glamsterdam, the extra state gas goes to the state gas reservoir.
  --
  -- That reservoir holds the state gas of 16 new storage slots.
  reservoir := systemReservoir fork
  -- EIP-4788: a value of 0.
  value := 0
  data := data
  codeAddress := some target
  code := .empty
  depth := 0
  shouldTransferValue := false
  isStatic := false
  disablePrecompiles := false

/-- The substate of a system call to `target` when its message starts, at `fork`.

Up to BPO5, no address starts accessed.

From Glamsterdam, the call starts as a transaction from the system address with no access list. -/
def systemSubstate {fork : Fork} (env : BlockEnvironment fork) (target : Address) : Substate :=
  -- No EIP states which addresses a system call starts with accessed.
  --
  -- From Glamsterdam, the call starts as the first frame of a transaction with no access list.
  --
  -- No storage key starts accessed.
  { Substate.empty with
    accessedAddresses := if fork ≥ .glamsterdam then
        -- The beneficiary, the precompiles, the system address and `target` start accessed.
        startAccessedAddressesOf fork env.coinbase SYSTEM_ADDRESS target []
      -- Up to BPO5, no address starts accessed.
      else ∅ }

/-- Make a system call to `target` with the data `data`, on the block state `block` at `fork`.

It runs in the monad `M`, and the observer sees each event of the run of its frames.

A call that fails leaves the block state as it was, and its logs enter no receipt. -/
@[specialize]
def systemCallWith {fork : Fork} {M : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    (observe : TransactionObserver M fork) (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : M SystemCallOutput := do
  let message := systemMessage env target data
  let state := TransactionState.ofBlock block
  -- The call runs as the message of a transaction, from the accesses of its start.
  --
  -- EIP-2935: the history storage account and its slots stay cold for every later transaction.
  --
  -- The accesses of the call end with it, since its output keeps no substate.
  let substate := systemSubstate env target
  -- If the observer never fails, the call fails only with an error that aborts the execution.
  --
  -- Missing code is such an error.
  --
  -- Up to BPO5, the gas meter is one counter of the gas left.
  --
  -- From Glamsterdam, the meter of EIP-8037 also meters state gas.
  let out ← if fork ≥ .glamsterdam then
      processMessageCallWith (Meter := StateGasMeter) observe env.chainId.toNat message state
        substate
    else processMessageCallWith (Meter := Nat) observe env.chainId.toNat message state substate
  return ⟨out.state, out.output, out.error⟩

/-- Make a system call to `target` with the data `data`, on the block state `block` at `fork`.

It is the call with no observer, in the monad of errors.

A call that fails leaves the block state as it was.

It fails only with an error that aborts the whole execution, such as missing code. -/
def systemCall {fork : Fork} (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : Except EvmError SystemCallOutput :=
  systemCallWith (fun _ => pure ()) env block target data

/-- The code of the account at `target`, in the block state `block`. -/
def codeAt (block : BlockState) (target : Address) : Except EvmError ByteArray :=
  let state := TransactionState.ofBlock block
  (state.getCode (state.getAccount target).codeHash).mapError .state

/-- An observer of a block body: how it runs the frames, and what it does with each transaction.

The frames run in the monad `M`, and the body runs in the monad `N`.

Nothing checks that its runs are those of this specification: `ofRun` and `none` give them. -/
structure BodyObserver (M N : Type → Type) (fork : Fork) where
  /-- Make a system call to a target with some data, on a block state. -/
  systemCall : BlockEnvironment fork → BlockState → Address → ByteArray → M SystemCallOutput
  /-- Run a transaction that may enter the block, on a block state. -/
  runTransaction : BlockEnvironment fork → BlockState → Included → Transaction →
    (Address → Option Address) → LiftedRules → M TransactionOutput
  /-- Run something of the frame monad in the body, where an error aborts the body. -/
  abort : {α : Type} → M α → N α
  /-- What the body does with each transaction once it has run, before its writes join the block.

  It receives the position of the transaction, its checks, the transaction and its output. -/
  onTransaction : Nat → Included → Transaction → TransactionOutput → N Unit

/-- The observer whose runs give each event of the run of each frame to `observe`.

Its errors are those of this specification when `abort` maps an error `e` to `.aborted e`. -/
@[inline]
def BodyObserver.ofRun {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    (observe : TransactionObserver M fork) (abort : {α : Type} → M α → N α)
    (onTransaction : Nat → Included → Transaction → TransactionOutput → N Unit) :
    BodyObserver M N fork where
  -- The runs of this specification, which give each event to `observe`.
  systemCall := systemCallWith observe
  runTransaction := fun env block included tx precompiles lifted =>
    processTransactionWith observe env block included tx precompiles lifted
  abort := abort
  onTransaction := onTransaction

/-- The observer that observes nothing: the body runs in the monad of errors. -/
def BodyObserver.none {fork : Fork} : BodyObserver (Except EvmError) (Except BlockError) fork where
  -- The runs with no observer, which are the runs with an observer that does nothing.
  systemCall := Blocks.systemCall
  runTransaction := fun env block included tx precompiles lifted =>
    processTransaction env block included tx precompiles lifted
  abort := fun run => run.mapError .aborted
  onTransaction := fun _ _ _ _ => pure ()

/-- Make a system call that must succeed, to `target` with the data `data`.

It runs in the monad `N`, with the runs of the observer.

The block is invalid when the contract has no code or the call fails. -/
def checkedSystemCallWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (block : BlockState) (target : Address) (data : ByteArray) :
    N SystemCallOutput := do
  let code ← obs.abort (liftExcept (codeAt block target))
  -- EIP-7002: a block whose request contract has no code is invalid.
  --
  -- EIP-7251 says the same; EIP-8282 says it of either of its contracts.
  if code.size = 0 then throw (.systemContractEmpty target)
  let out ← obs.abort (obs.systemCall env block target data)
  -- EIP-7002 and EIP-7251: a call that fails or returns an error makes the block invalid.
  --
  -- EIP-8282: a failed system call to either of its contracts makes the block invalid.
  match out.error with
  | some error => throw (.systemCallFailed target error)
  | none => return out

/-- Make a system call that must succeed, to `target` with the data `data`.

It is the call with no observer, in the monad of errors.

The block is invalid when the contract has no code or the call fails. -/
def checkedSystemCall {fork : Fork} (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : Except BlockError SystemCallOutput :=
  checkedSystemCallWith .none env block target data

/-! ## The body of a block -/

/-- The block state, and the builder of the block access list, as the body of a block runs. -/
structure BodyState where
  /-- The block state, with the writes so far. -/
  block : BlockState
  /-- The builder of the block access list. -/
  builder : AccessListBuilder

/-- The body before it runs, on the block state `block`, at position 0. -/
def BodyState.init (block : BlockState) : BodyState := ⟨block, .init block⟩

/-- Begin the position `index` of the body, from the block state so far. -/
def BodyState.beginIndex (body : BodyState) (index : Nat) : BodyState :=
  -- From Fusaka, no position of a checked block wraps in this conversion to 32 bits.
  { body with builder := body.builder.beginIndex (UInt32.ofNat index) body.block }

/-- The body once a call that ends with the state `tx` joins it.

The builder records the call, then its writes join the block. -/
def BodyState.join (body : BodyState) (tx : TransactionState) :
    Except State.StateError BodyState := do
  let builder ← body.builder.recordTransaction tx
  return ⟨tx.incorporateTxIntoBlock.parent, builder⟩

/-! ## The system contracts -/

/-- How a block calls a system contract. -/
inductive SystemCallKind where
  /-- Before the transactions, unchecked: the block ignores a failure of the call. -/
  | start
  /-- After the withdrawals, checked and with no data: the call returns requests of the type. -/
  | requests (type : UInt8)
  deriving DecidableEq

/-- A system contract: its address, the first fork whose blocks call it, and how they call it.

Its name is the name of its address in its EIP. -/
structure SystemContract where
  /-- The name of the address, as its EIP writes it. -/
  name : String
  /-- The address of the contract. -/
  address : Address
  /-- The first fork whose blocks call the contract. -/
  since : Fork
  /-- How a block calls the contract. -/
  kind : SystemCallKind

/-- The beacon roots contract of EIP-4788, from Dencun. -/
def BEACON_ROOTS_CONTRACT : SystemContract :=
  ⟨"BEACON_ROOTS_ADDRESS", BEACON_ROOTS_ADDRESS, .dencun, .start⟩

/-- The history storage contract of EIP-2935, from Pectra. -/
def HISTORY_STORAGE_CONTRACT : SystemContract :=
  ⟨"HISTORY_STORAGE_ADDRESS", HISTORY_STORAGE_ADDRESS, .pectra, .start⟩

/-- The withdrawal request contract of EIP-7002, from Pectra. -/
def WITHDRAWAL_REQUEST_CONTRACT : SystemContract :=
  ⟨"WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS", WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS, .pectra,
    .requests WITHDRAWAL_REQUEST_TYPE⟩

/-- The consolidation request contract of EIP-7251, from Pectra. -/
def CONSOLIDATION_REQUEST_CONTRACT : SystemContract :=
  ⟨"CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS", CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS, .pectra,
    .requests CONSOLIDATION_REQUEST_TYPE⟩

/-- The builder deposit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_DEPOSIT_CONTRACT : SystemContract :=
  ⟨"BUILDER_DEPOSIT_CONTRACT_ADDRESS", BUILDER_DEPOSIT_CONTRACT_ADDRESS, .glamsterdam,
    .requests BUILDER_DEPOSIT_REQUEST_TYPE⟩

/-- The builder exit contract of EIP-8282, from Glamsterdam. -/
def BUILDER_EXIT_CONTRACT : SystemContract :=
  ⟨"BUILDER_EXIT_CONTRACT_ADDRESS", BUILDER_EXIT_CONTRACT_ADDRESS, .glamsterdam,
    .requests BUILDER_EXIT_REQUEST_TYPE⟩

/-- Every system contract, in the order in which a block calls them.

The request contracts come by ascending request type, as [EIP-7685][eip-7685] orders them.

[EIP-7773][eip-7773] schedules the builder contracts of EIP-8282 for Glamsterdam.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
[eip-7773]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7773.md
-/
def SYSTEM_CONTRACTS : List SystemContract :=
  [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT,
    CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT]

/-- The system contracts that a block at `fork` calls, in the order of the calls. -/
def systemContracts (fork : Fork) : List SystemContract :=
  SYSTEM_CONTRACTS.filter (·.since ≤ fork)

/-- The type of the requests of a contract, with its address, or none for a call at the start. -/
def SystemContract.requestContract? (contract : SystemContract) : Option (UInt8 × Address) :=
  match contract.kind with
  | .start => none
  | .requests type => some (type, contract.address)

/-! ## The calls of a block -/

/-- The writes of a block state that set the nonce of each of `accounts` to 1, at `fork`.

They keep the balance, the code and the storage of each account.

An address with no account gets one, with nonce 1.

[EIP-8253][eip-8253] makes these writes.

[eip-8253]: https://github.com/ethereum/EIPs/blob/0cc66cb8a489925c5a56ff2df112cbcd1293c148/EIPS/eip-8253.md#state-transition
-/
def bumpNonces (fork : Fork) (block : BlockState) (accounts : List Address) :
    Except State.StateError TransactionState :=
  -- Step 1: the nonce becomes 1, with no look at the account first.
  --
  -- Step 2: the balance, the code hash and the storage root stay.
  accounts.foldlM (init := .ofBlock block) fun tx address =>
    tx.modifyState fork address fun account => .ok { account with nonce := 1 }

/-- The body after the writes of EIP-8253 that the environment `env` asks for.

The nonce of each account that the environment lists becomes 1, as one change of its own.

When the environment lists no account, the body stays. -/
def bumpBody {fork : Fork} (env : BlockEnvironment fork) (body : BodyState) :
    Except State.StateError BodyState :=
  if env.zeroNonceAccounts.isEmpty then pure body
  else bumpNonces fork body.block env.zeroNonceAccounts >>= body.join

/-- The system calls at the start of a block at `fork`, before its transactions.

It runs in the monad `M`, with the runs of the observer.

First, at the first block of Hegotá, the block sets the nonce of each listed account to 1.

These calls are unchecked: the block goes on when the contract has no code or the call fails. -/
def startSystemCallsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    (obs : BodyObserver M N fork) (env : BlockEnvironment fork) (parentHash : Hash32)
    (body : BodyState) : M BodyState := do
  -- EIP-8253: at the first block of Hegotá, the nonces of the listed accounts become 1.
  --
  -- They change at the start of the block, before the system calls, at position 0.
  --
  -- At any other block the list is empty, and nothing changes.
  let body ← liftExcept ((bumpBody env body).mapError EvmError.state)
  -- Each call joins the body at the current position.
  --
  -- EIP-4788, from Dencun: a call to `BEACON_ROOTS_ADDRESS` as `SYSTEM_ADDRESS`.
  --
  -- It stores the root of the parent beacon block: its input is the 32 bytes of that root.
  --
  -- Without code at `BEACON_ROOTS_ADDRESS`, the call fails silently: no check here.
  let body ← if h : BEACON_ROOTS_CONTRACT.since ≤ fork then do
      let out ← obs.systemCall env body.block BEACON_ROOTS_CONTRACT.address
        ⟨(env.parentBeaconBlockRoot h).toArray⟩
      liftExcept ((body.join out.state).mapError EvmError.state)
    else pure body
  -- EIP-2935, from Pectra: a call to `HISTORY_STORAGE_ADDRESS` as `SYSTEM_ADDRESS`.
  --
  -- It stores `parentHash`: its input is the 32 bytes of the hash of the parent block.
  --
  -- As for the beacon roots, a missing contract makes the call fail silently: no check here.
  if HISTORY_STORAGE_CONTRACT.since ≤ fork then do
    let out ← obs.systemCall env body.block HISTORY_STORAGE_CONTRACT.address
      ⟨parentHash.toArray⟩
    liftExcept ((body.join out.state).mapError EvmError.state)
  else pure body

/-- The system calls at the start of a block at `fork`, before its transactions.

They are the calls with no observer, in the monad of errors. -/
def startSystemCalls {fork : Fork} (env : BlockEnvironment fork) (parentHash : Hash32)
    (body : BodyState) : Except EvmError BodyState :=
  startSystemCallsWith .none env parentHash body

/-- The contracts that a block at `fork` reads requests from, each with the type of its requests.

They come in the order of their types: from Pectra withdrawals and consolidations.

From Glamsterdam, the builder deposits and exits follow. -/
def requestContracts (fork : Fork) : List (UInt8 × Address) :=
  (systemContracts fork).filterMap SystemContract.requestContract?

/-- The request list of type `type` with the data `data`, or none when the data is empty.

A list with no data is left out, as [EIP-7685][eip-7685] leaves it out of its hash.

[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header -/
def requestList (type : UInt8) (data : ByteArray) : List ByteArray :=
  -- EIP-7685: a request list is its type byte, then its data.
  --
  -- An empty list is dropped here.
  --
  -- EIP-7685 leaves a list of only 1 byte out of the hash.
  if data.size = 0 then [] else [⟨#[type]⟩ ++ data]

/-- Call a request contract after the body and the requests so far, and add its requests.

It runs in the monad `N`, with the runs of the observer.

The contract comes with the type of its requests, which starts each of them.

The call joins the body at the current position, and its requests follow those read so far. -/
def readRequestWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (state : BodyState × List ByteArray)
    (contract : UInt8 × Address) : N (BodyState × List ByteArray) := do
  -- EIP-7002: a call to `WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS` as `SYSTEM_ADDRESS`, with no data.
  --
  -- EIP-7251 and EIP-8282 call their contracts the same way.
  let out ← checkedSystemCallWith obs env state.1.block contract.2 .empty
  let body ← liftExcept ((state.1.join out.state).mapError BlockError.state)
  -- EIP-7002: the requests come in the exact order in which the contract dequeues them.
  --
  -- EIP-7251 and EIP-8282 say the same of their queues.
  --
  -- From Pectra, each contract returns the data of its requests, which follow its type byte.
  return (body, state.2 ++ requestList contract.1 out.output)

/-- Call a request contract after the body and the requests so far, and add its requests.

It is the call with no observer, in the monad of errors. -/
def readRequest {fork : Fork} (env : BlockEnvironment fork)
    (state : BodyState × List ByteArray) (contract : UInt8 × Address) :
    Except BlockError (BodyState × List ByteArray) :=
  readRequestWith .none env state contract

/-- The withdrawal and consolidation requests of a block at `fork`, after its withdrawals.

It runs in the monad `N`, with the runs of the observer.

From Glamsterdam, the builder deposit and exit requests follow them.

Before Pectra, there is no request contract, so there is no request. -/
def readRequestsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (body : BodyState) : N (BodyState × List ByteArray) :=
  -- EIP-7002 and EIP-7251: at the end of each execution block, one call per contract.
  --
  -- EIP-7685: the lists come by ascending request type.
  --
  -- Each call joins the body at the current position.
  (requestContracts fork).foldlM (readRequestWith obs env) (body, [])

/-- The withdrawal and consolidation requests of a block at `fork`, after its withdrawals.

They are the calls with no observer, in the monad of errors. -/
def readRequests {fork : Fork} (env : BlockEnvironment fork) (body : BodyState) :
    Except BlockError (BodyState × List ByteArray) :=
  readRequestsWith .none env body

end EthLib.Execution.Blocks
