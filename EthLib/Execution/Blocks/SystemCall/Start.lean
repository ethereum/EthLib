module

public import EthLib.Execution.Blocks.SystemCall.Body
public import EthLib.Execution.Blocks.SystemCall.Contracts
public import EthLib.Execution.Blocks.SystemCall.Observer

/-!
# `Blocks.SystemCall.Start`

The system calls at the start of a block, before its transactions, which may fail silently.

Sources: [EIP-4788][eip-4788] and [EIP-2935][eip-2935].

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-2935]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

/-- The system calls at the start of a block at `fork`, before its transactions.

It runs in the monad `M`, and the observer sees each event of the frames of the calls.

These calls are unchecked: the block goes on when the contract has no code or the call fails. -/
def startSystemCallsWith {fork : Fork} {M N : Type → Type} [Monad M] [MonadExceptOf EvmError M]
    (obs : BodyObserver M N fork) (env : BlockEnvironment fork) (parentHash : Hash32)
    (body : BodyState) : M BodyState := do
  -- EIP-4788, from Dencun: a call to `BEACON_ROOTS_ADDRESS`, which joins the body.
  let body ← if h : BEACON_ROOTS_CONTRACT.since ≤ fork then do
      -- It stores the root of the parent beacon block: its input is the 32 bytes of that root.
      let callOutput ← systemCallWith obs.observeSystemCall env body.blockState
        BEACON_ROOTS_CONTRACT.address ⟨(env.parentBeaconBlockRoot h).toArray⟩
      -- Without code at `BEACON_ROOTS_ADDRESS`, the call fails silently: no check here.
      liftExcept ((body.joinCall callOutput.postState).mapError EvmError.state)
    else pure body
  -- EIP-2935, from Pectra: a call to `HISTORY_STORAGE_ADDRESS` as `SYSTEM_ADDRESS`.
  if HISTORY_STORAGE_CONTRACT.since ≤ fork then do
    -- It stores `parentHash`: its input is the 32 bytes of the hash of the parent block.
    let callOutput ← systemCallWith obs.observeSystemCall env body.blockState
      HISTORY_STORAGE_CONTRACT.address ⟨parentHash.toArray⟩
    -- As for the beacon roots, a missing contract makes the call fail silently: no check here.
    liftExcept ((body.joinCall callOutput.postState).mapError EvmError.state)
  else pure body

/-- The system calls at the start of a block at `fork`, before its transactions.

They are the calls with no observer, in the monad of errors. -/
def startSystemCalls {fork : Fork} (env : BlockEnvironment fork) (parentHash : Hash32)
    (body : BodyState) : Except EvmError BodyState :=
  startSystemCallsWith .none env parentHash body

end EthLib.Execution.Blocks
