module

public import EthLib.Execution.Blocks.SystemCall.Body
public import EthLib.Execution.Blocks.SystemCall.Checked
public import EthLib.Execution.Blocks.SystemCall.Contracts

/-!
# `Blocks.SystemCall.Requests`

The requests of a block: one checked call per request contract, after its withdrawals.

Sources: [EIP-7002][eip-7002], [EIP-7251][eip-7251], [EIP-8282][eip-8282], [EIP-8483][eip-8483].

[EIP-7685][eip-7685] orders the request lists.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#system-call
[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm

/-- The body of a block and its request lists, as the requests of the block are read. -/
structure RequestsOutput where
  /-- The body, with the writes of the calls so far. -/
  body : BodyState
  /-- The request lists so far, each a type byte then its data. -/
  requestLists : List ByteArray

/-- The request contracts that a block at `fork` calls, in the order of the calls. -/
def requestContracts (fork : Fork) : List RequestContract :=
  -- EIP-7685: by ascending request type; from Glamsterdam, the builder contracts of EIP-8282 too.
  --
  -- From Heze, the two registration contracts of EIP-8483 come last.
  (systemContracts fork).filterMap SystemContract.requestContract?

/-- The request list of `requestType` with `requestData`: empty when there is no data. -/
def requestList (requestType : RequestType) (requestData : ByteArray) : List ByteArray :=
  -- EIP-7685: a request list with empty data is left out of the requests hash.
  if requestData.size = 0 then []
  -- EIP-7685: a request list is its type byte, then its data.
  else [ByteArray.mk #[requestType.toByte] ++ requestData]

/-- Read the requests of `requestContract` after `soFar`, with an observer of the call. -/
def readRequestWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (soFar : RequestsOutput) (requestContract : RequestContract) :
    N RequestsOutput := do
  -- EIP-7002, EIP-7251, EIP-8282, EIP-8483: a checked call to the contract, with no data.
  let callOutput ←
    checkedSystemCallWith obs env soFar.body.blockState requestContract.address .empty
  -- The call joins the body at the current position.
  let body ← liftExcept ((soFar.body.joinCall callOutput.postState).mapError BlockError.state)
  -- EIP-7002, EIP-7251, EIP-8282, EIP-8483: the call returns the requests in its queue order.
  return { body
           requestLists := soFar.requestLists ++
             requestList requestContract.requestType callOutput.returnData }

/-- Read the requests of `requestContract` after `soFar`, with no observer. -/
def readRequest {fork : Fork} (env : BlockEnvironment fork) (soFar : RequestsOutput)
    (requestContract : RequestContract) : Except BlockError RequestsOutput :=
  readRequestWith .none env soFar requestContract

/-- The requests that the request contracts of a block at `fork` return, after its withdrawals. -/
def readRequestsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (body : BodyState) : N RequestsOutput :=
  -- EIP-7002, EIP-7251: at the end of each block, one call per contract; none before Pectra.
  (requestContracts fork).foldlM (readRequestWith obs env) { body, requestLists := [] }

/-- The requests that the request contracts of a block at `fork` return, with no observer. -/
def readRequests {fork : Fork} (env : BlockEnvironment fork) (body : BodyState) :
    Except BlockError RequestsOutput :=
  readRequestsWith .none env body

end EthLib.Execution.Blocks
