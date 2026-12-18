module

public import EthLib.Execution.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameValidity
public import EthLib.Execution.Transactions.Inclusion

/-!
# `Transactions.FrameInclusion`

The rules that a frame transaction must pass to enter a block, against the block and the state.

[EIP-8141][eip-8141] checks the static rules, then the gas that the block has left.

Then come the fee budget at the base fees of the block, then the nonce of the sender.

The sender needs no recovery, since the transaction names it, and no balance or code check.

The payer pays once a frame approves payment, while the frames run.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Fees.BlobBaseFee (calculateTotalBlobGas)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)

/-- The execution gas and the state gas that a frame transaction reserves in its block.

The execution gas is the intrinsic gas plus the execution gas limits, held to the floor.

The state gas is the sum of the state gas limits. -/
def frameReservations (validation : FrameValidation) (tx : FrameTransaction) : Nat × Nat :=
  -- EIP-8141, Block-level gas accounting: the budgets of the frames make each reservation exact.
  --
  -- The floor binds the execution dimension.
  (max (validation.intrinsic.execution + executionLimits tx) validation.intrinsic.calldataFloor,
    stateLimits tx)

/-- Check that the sender holds the nonce of a frame transaction. -/
def checkFrameNonce (state : TransactionState) (tx : FrameTransaction) : Except NonceError Unit :=
  -- EIP-8141, Behavior: the nonce of the transaction equals the nonce of the sender.
  let current := (state.getAccount tx.sender).nonce
  if tx.nonce.toNat < current then .error (.tooLow current tx.nonce.toNat)
  else if current < tx.nonce.toNat then .error (.tooHigh current tx.nonce.toNat)
  else .ok ()

/-- What a frame transaction that may enter its block at `fork` brings to its run. -/
structure FrameIncluded (fork : Fork) where
  /-- The fork has frame transactions. -/
  since : Fork.hegota ≤ fork
  /-- The result of the static rules. -/
  validation : FrameValidation
  /-- The escrow and the price per unit of gas. -/
  fees : FrameFees
  /-- The state with the reads of the checks, from which the frames run. -/
  state : TransactionState

/-- Check that a frame transaction may enter its block at `fork`, on the chain `chainId`.

The block has used the gas `used` before it, and `state` is the state.

The checks run in order: the fork, the static rules, the gas left, the fee budget, the nonce. -/
def checkFrameInclusion {fork : Fork} (chainId : UInt64) (env : BlockEnvironment fork)
    (used : BlockGas) (state : TransactionState) (tx : FrameTransaction) :
    Except InclusionError (FrameIncluded fork) := do
  -- EIP-8141 adds the type at Hegotá.
  if since : Fork.hegota ≤ fork then
    -- The chain and the static rules.
    let validation ← (checkFrameTransaction fork chainId tx).mapError .transaction
    -- The gas that the block has left, in each dimension.
    let (execution, stateGas) := frameReservations validation tx
    checkGasCapacity env used execution stateGas (calculateTotalBlobGas (.frame tx))
    -- The read of the sender, whose nonce the check reads.
    let state := state.recordAccountRead tx.sender
    -- The fee budget at the base fee and the blob base fee of the block.
    let fees ← (frameFees tx validation.maxGas (baseFeeOf env) (blobGasPriceOf env)).mapError
      (.transaction ∘ .frameFee)
    -- The sender must hold the nonce of the transaction.
    (checkFrameNonce state tx).mapError (.transaction ∘ .frameNonce)
    return { since, validation, fees, state }
  else throw (.transaction (.unsupportedType FRAME_TX_TYPE))

/-- What the frames of a transaction that may enter its block see at every call depth. -/
def FrameIncluded.env {fork : Fork} (included : FrameIncluded fork) (tx : FrameTransaction) :
    Evm.FrameTxEnv :=
  { tx, signatureHash40 := included.validation.signatureHash40
    standardGasLimit := included.validation.standardGasLimit
    maxCost := included.fees.maxCost }

end EthLib.Execution.Transactions
