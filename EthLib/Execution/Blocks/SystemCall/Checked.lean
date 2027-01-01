module

public import EthLib.Execution.Blocks.SystemCall.Observer

/-!
# `Blocks.SystemCall.Checked`

The system calls that must succeed: a block is invalid when the contract is empty or the call fails.

Sources: [EIP-7002][eip-7002], [EIP-7251][eip-7251], [EIP-8282][eip-8282] and [EIP-8483][eip-8483].

EIP-8282 is in Last Call, and EIP-8483 is in Draft.

[eip-7002]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[eip-7251]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[eip-8282]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#system-call
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

/-- Make a system call that must succeed, to `target` with the calldata `calldata`.

It runs in the monad `N`, and the observer sees each event of the frames of the call.

The block is invalid when the contract has no code or the call fails. -/
def checkedSystemCallWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    [Monad N] [MonadExceptOf BlockError N] (obs : BodyObserver M N fork)
    (blockEnv : BlockEnvironment fork) (preState : BlockState) (target : Address)
    (calldata : ByteArray) : N SystemCallOutput := do
  -- The code of the contract, in the block state so far.
  let code ← obs.abort (liftExcept
    (((TransactionState.ofBlock preState).getAccountCode target).mapError EvmError.state))
  -- EIP-7002, EIP-7251, EIP-8282, EIP-8483: a block whose request contract has no code is invalid.
  if code.size = 0 then throw (.systemContractEmpty target)
  let callOutput ←
    obs.abort (systemCallWith obs.observeSystemCall blockEnv preState target calldata)
  -- EIP-7002, EIP-7251, EIP-8282, EIP-8483: a call that fails makes the block invalid.
  match callOutput.error with
  | some error => throw (.systemCallFailed target error)
  | none => return callOutput

/-- Make a system call that must succeed, to `target` with the calldata `calldata`.

It is the call with no observer, in the monad of errors.

The block is invalid when the contract has no code or the call fails. -/
def checkedSystemCall {fork : Fork} (blockEnv : BlockEnvironment fork) (preState : BlockState)
    (target : Address) (calldata : ByteArray) : Except BlockError SystemCallOutput :=
  checkedSystemCallWith .none blockEnv preState target calldata

end EthLib.Execution.Blocks
