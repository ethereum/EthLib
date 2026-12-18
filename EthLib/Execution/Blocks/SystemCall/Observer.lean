module

public import EthLib.Execution.Blocks.SystemCall.Call
public import EthLib.Execution.Blocks.Errors

/-!
# `Blocks.SystemCall.Observer`

An observer of a block body: what it sees of each frame and does with each transaction.

It is a device of EthLib, which no EIP states, so that tracers run the same body.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions (Included Transaction TransactionObserver TransactionOutput)

/-- An observer of a block body: what it sees of each frame and does with each transaction. -/
structure BodyObserver (M N : Type → Type) (fork : Fork) where
  /-- What it sees of each event of the frames of a system call, where an error stops the call. -/
  observeSystemCall : TransactionObserver M fork
  /-- What it sees of each event of the frames of a transaction, where an error stops it. -/
  observeTransaction : TransactionObserver M fork
  /-- How the run of a frame, in the monad `M`, runs in the body, in the monad `N`. -/
  -- The body fails as this specification does when it maps an error `e` to `.aborted e`.
  abort : {α : Type} → M α → N α
  /-- What it does with each transaction once it has run, before its writes join the block. -/
  onTransaction : (transactionIndex : Nat) → (included : Included) → (tx : Transaction) →
    (output : TransactionOutput) → N Unit

/-- The observer that observes nothing: the body runs in the monad of errors. -/
def BodyObserver.none {fork : Fork} : BodyObserver (Except EvmError) (Except BlockError) fork where
  -- It sees no step of a system call.
  observeSystemCall := fun _event => pure ()
  -- It sees no step of a transaction.
  observeTransaction := fun _event => pure ()
  -- An error of a frame aborts the body.
  abort := fun frameRun => frameRun.mapError .aborted
  -- It does nothing with a transaction.
  onTransaction := fun _transactionIndex _included _tx _output => pure ()

end EthLib.Execution.Blocks
