module

public import EthLib.Execution.FrameTransactions.KeyedNonces
public import EthLib.Execution.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameValidity
public import EthLib.Execution.Transactions.Inclusion

/-!
# `Transactions.FrameInclusion`

The rules that a frame transaction must pass to enter a block, against the block and the state.

[EIP-8141][eip-8141] checks the static rules, then the gas that the block has left.

Then come the fee budget at the base fees of the block, then the nonces of [EIP-8250][eip-8250].

The sender needs no recovery, since the transaction names it, and no balance or code check.

The payer pays once a frame approves payment, while the frames run.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#block-level-gas-accounting
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#stateful-validity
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

/-- What a frame transaction that may enter its block at `fork` brings to its run. -/
structure FrameIncluded (fork : Fork) where
  /-- The fork has frame transactions. -/
  since : Fork.hegota ≤ fork
  /-- The result of the static rules. -/
  validation : FrameValidation
  /-- The escrow and the price per unit of gas. -/
  fees : FrameFees
  /-- The account nonce of the sender before any frame runs. -/
  legacyNonce : Nat
  /-- The state with the reads of the checks, from which the frames run. -/
  state : TransactionState

/-- Check that a frame transaction may enter its block at `fork`, on the chain `chainId`.

The block has used the gas `used` before it, and `state` is the state.

The checks run in order: the fork, the static rules, the gas left, the fee budget, the nonces. -/
def checkFrameInclusion {fork : Fork} (chainId : UInt64) (env : BlockEnvironment fork)
    (used : BlockGas) (state : TransactionState) (tx : FrameTransaction) :
    Except InclusionError (FrameIncluded fork) := do
  -- EIP-8141 adds the type at Hegotá.
  if since : Fork.hegota ≤ fork then
    -- The chain and the static rules.
    let validation ← (checkFrameTransaction fork chainId tx).mapError (.transaction ∘ .frame)
    -- The gas that the block has left, in each dimension.
    let (execution, stateGas) := frameReservations validation tx
    checkGasCapacity env used execution stateGas (calculateTotalBlobGas (.frame tx))
    -- The read of the sender, whose nonce the frames can read.
    let state := state.recordAccountRead tx.sender
    let legacyNonce := (state.getAccount tx.sender).nonce
    -- The fee budget at the base fee and the blob base fee of the block.
    let fees ← (frameFees tx validation.maxGas (baseFeeOf env) (blobGasPriceOf env)).mapError
      (.transaction ∘ .frameFee)
    -- The nonce domain, which must hold the sequence of the transaction.
    let state ← (checkNonceSet state tx).mapError (.transaction ∘ .frameNonce)
    return { since, validation, fees, legacyNonce, state }
  else throw (.transaction (.unsupportedType FRAME_TX_TYPE))

/-- What the frames of a transaction that may enter its block see at every call depth. -/
def FrameIncluded.env {fork : Fork} (included : FrameIncluded fork) (tx : FrameTransaction) :
    Evm.FrameTxEnv :=
  { tx, signatureHash := included.validation.signatureHash
    resolvedSigners := included.validation.resolvedSigners
    legacyNonce := included.legacyNonce
    standardGasLimit := included.validation.standardGasLimit
    maxCost := included.fees.maxCost }

end EthLib.Execution.Transactions
