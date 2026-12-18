module

public import EthLib.Execution.Blocks.SystemCall.Call
public import EthLib.Execution.Blocks.Errors

/-!
# `Blocks.SystemCall.Observer`

An observer of a block body: how it runs its frames, and what it does with each transaction.

It is a device of EthLib, which no EIP states, so that tracers run the same body.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions
  (Included LiftedRules Transaction TransactionObserver TransactionOutput processTransaction
    processTransactionWith)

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

end EthLib.Execution.Blocks
