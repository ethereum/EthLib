module

public import EthLib.Execution.Blocks.SystemCall.Observer

/-!
# `Blocks.SystemCall.Checked`

The system calls that must succeed: a block is invalid when the contract is empty or the call fails.

Sources: [EIP-7002][eip-7002], [EIP-7251][eip-7251] and [EIP-8282][eip-8282].

EIP-8282 is in Last Call.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-8282]: https://eips.ethereum.org/EIPS/eip-8282#system-call
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

/-- Make a system call that must succeed, to `target` with the data `data`.

It runs in the monad `N`, and the observer sees each event of the frames of the call.

The block is invalid when the contract has no code or the call fails. -/
def checkedSystemCallWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (env : BlockEnvironment fork) (block : BlockState) (target : Address) (data : ByteArray) :
    N SystemCallOutput := do
  -- The code of the contract, in the block state so far.
  let code ← obs.abort (liftExcept
    (((TransactionState.ofBlock block).getAccountCode target).mapError EvmError.state))
  -- EIP-7002: a block whose request contract has no code is invalid.
  --
  -- EIP-7251 says the same; EIP-8282 says it of either of its contracts.
  if code.size = 0 then throw (.systemContractEmpty target)
  let out ← obs.abort (systemCallWith obs.observeSystemCall env block target data)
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

end EthLib.Execution.Blocks
