module

public import EthLib.Execution.Blocks.SystemCall.Body
public import EthLib.Execution.Blocks.SystemCall.Checked
public import EthLib.Execution.Blocks.SystemCall.Contracts

/-!
# `Blocks.SystemCall.Requests`

The requests of a block: one checked call per request contract, after its withdrawals.

Sources: [EIP-7002][eip-7002], [EIP-7251][eip-7251], [EIP-8282][eip-8282] and [EIP-7685][eip-7685].

EIP-8282 is in Last Call.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-8282]: https://eips.ethereum.org/EIPS/eip-8282#system-call
[eip-7685]: https://eips.ethereum.org/EIPS/eip-7685#block-header
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm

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

It runs in the monad `N`, and the observer sees each event of the frames of the call.

The contract comes with the type of its requests, which starts each of them.

The call joins the body at the current position, and its requests follow those read so far. -/
def readRequestWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (state : BodyState × List ByteArray)
    (contract : UInt8 × Address) : N (BodyState × List ByteArray) := do
  -- EIP-7002: a call to `WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS` as `SYSTEM_ADDRESS`, with no data.
  --
  -- EIP-7251 and EIP-8282 call their contracts the same way.
  let out ← checkedSystemCallWith obs env state.1.blockState contract.2 .empty
  let body ← liftExcept ((state.1.joinCall out.state).mapError BlockError.state)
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

It runs in the monad `N`, and the observer sees each event of the frames of the calls.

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
