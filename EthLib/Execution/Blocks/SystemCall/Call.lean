module

public import EthLib.Execution.Blocks.SystemCall.Message

/-!
# `Blocks.SystemCall.Call`

A system call: its message runs on the block state, and its writes can join the block.

Sources: [EIP-4788][eip-4788] and [EIP-2935][eip-2935], in their sections on block processing.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions (TransactionObserver processMessageCallWith)

/-- What a system call leaves. -/
structure SystemCallOutput where
  /-- The state of the call once it has run, before its writes join the block. -/
  postState : TransactionState
  /-- The data that the call returned. -/
  returnData : ByteArray
  /-- The error that stopped the call, or none when it succeeded. -/
  error : Option EvmError

/-- The block state, with the writes of the call. -/
def SystemCallOutput.block (callOutput : SystemCallOutput) : BlockState :=
  callOutput.postState.incorporateTxIntoBlock.blockState

/-- Make a system call to `target` with the calldata `calldata`, on the block state `preState`.

It runs in the monad `M`, and the observer sees each event of the run of its frames.

A call that fails leaves the block state as it was, and its logs enter no receipt. -/
@[specialize]
def systemCallWith {fork : Fork} {M : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    (observe : TransactionObserver M fork) (blockEnv : BlockEnvironment fork)
    (preState : BlockState) (target : Address) (calldata : ByteArray) : M SystemCallOutput := do
  let message := systemMessage blockEnv target calldata
  -- The call runs as the message of a transaction, on the block state before it.
  let startState := TransactionState.ofBlock preState
  -- EIP-2935: the accesses end with the call, so the history storage account stays cold after it.
  let substate := systemSubstate blockEnv target
  -- With an observer that never fails, only an aborting error, such as missing code, fails it.
  let messageCallOutput ← if fork ≥ .glamsterdam then
      -- From Glamsterdam, the meter of EIP-8037 also meters state gas.
      processMessageCallWith (Meter := StateGasMeter) observe blockEnv.chainId.toNat message
        startState substate
    -- Up to BPO5, the gas meter is one counter of the gas left.
    else
      processMessageCallWith (Meter := Nat) observe blockEnv.chainId.toNat message startState
        substate
  return { postState := messageCallOutput.state
           returnData := messageCallOutput.output
           error := messageCallOutput.error }

/-- Make a system call to `target` with the calldata `calldata`, on the block state `preState`.

It is the call with no observer, in the monad of errors.

A call that fails leaves the block state as it was.

It fails only with an error that aborts the whole execution, such as missing code. -/
def systemCall {fork : Fork} (blockEnv : BlockEnvironment fork) (preState : BlockState)
    (target : Address) (calldata : ByteArray) : Except EvmError SystemCallOutput :=
  systemCallWith (fun _ => pure ()) blockEnv preState target calldata

end EthLib.Execution.Blocks
