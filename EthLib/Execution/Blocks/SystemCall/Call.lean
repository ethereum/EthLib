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
  state : TransactionState
  /-- The data that the call returned. -/
  output : ByteArray
  /-- The error that stopped the call, or none when it succeeded. -/
  error : Option EvmError

/-- The block state, with the writes of the call. -/
def SystemCallOutput.block (output : SystemCallOutput) : BlockState :=
  output.state.incorporateTxIntoBlock.blockState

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

end EthLib.Execution.Blocks
