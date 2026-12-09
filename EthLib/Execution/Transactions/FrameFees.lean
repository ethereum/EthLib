module

public import EthLib.Execution.Fees.BlobBaseFee
public import EthLib.Execution.Transactions.BlobGas
public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.FrameTransactions.Types

/-!
# `Transactions.FrameFees`

The fee budget of a frame transaction: what the payer escrows on approval, and how it splits.

[EIP-8141][eip-8141] gives one maximum fee for the execution, state and blob gas together.

The payer escrows the worst case at the base fees, plus the largest tip that the rest allows.

At the end, the gas used burns at the base fee and the coinbase gets the tip.

The payer gets the rest back.

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#fee-budget
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Fees.BlobBaseFee
open EthLib.Execution.FrameTransactions

/-- The blob gas of a frame transaction: the blob gas of one blob for each of its blobs. -/
def frameBlobGas (tx : FrameTransaction) : Nat :=
  -- EIP-8141, Fee budget: `2^17` gas per blob.
  calculateTotalBlobGas (.frame tx)

/-- The least fee of a frame transaction: its maximum gas and its blob gas at the base fees. -/
def requiredMaxFee (tx : FrameTransaction) (maxGas baseFee blobBaseFee : Nat) : Nat :=
  -- EIP-8141, Fee budget: the maximum gas at the base fee, plus the blob gas at the blob base fee.
  maxGas * baseFee + frameBlobGas tx * blobBaseFee

/-- What the payer escrows, and the price per unit of gas that the transaction reports. -/
structure FrameFees where
  /-- The escrow: the required fee plus the largest tip that the budget allows. -/
  maxCost : Nat
  /-- The price per unit of gas: the base fee plus the tip per unit of maximum gas. -/
  gasPrice : Nat
  deriving DecidableEq, Repr

/-- Check the budget of a frame transaction against the base fees of its block.

It returns the escrow and the price per unit of gas.

The maximum gas of a valid frame transaction is at least 12475, so it never divides by zero. -/
def frameFees (tx : FrameTransaction) (maxGas baseFee blobBaseFee : Nat) :
    Except InsufficientMaxFee FrameFees :=
  let required := requiredMaxFee tx maxGas baseFee blobBaseFee
  -- EIP-8141, Fee budget: the transaction is invalid if its maximum fee is below the least fee.
  if tx.fees.maxFee < required then .error ⟨tx.fees.maxFee, required⟩
  else
    -- The tip: the priority fee per gas on the maximum gas, capped by what the budget leaves.
    let maxPriorityFee := min (tx.fees.maxPriorityFeePerGas * maxGas) (tx.fees.maxFee - required)
    -- The escrow: the least fee plus the tip.
    --
    -- `GASPRICE`: the base fee plus the tip divided by the maximum gas, rounded down.
    .ok { maxCost := required + maxPriorityFee, gasPrice := baseFee + maxPriorityFee / maxGas }

/-- How the escrow of a frame transaction splits once it has used `gasUsed` gas. -/
structure FrameDisbursement where
  /-- The fee at the base fees, which burns. -/
  burned : Nat
  /-- The tip, which goes to the coinbase. -/
  priorityFee : Nat
  /-- The rest of the escrow, which goes back to the payer. -/
  payerRefund : Nat
  deriving DecidableEq, Repr

/-- The split of the escrow `maxCost` of a frame transaction that used `gasUsed` gas. -/
def frameDisbursement (tx : FrameTransaction) (maxCost gasUsed baseFee blobBaseFee : Nat) :
    FrameDisbursement :=
  -- EIP-8141: the gas used at the base fee, plus the blob gas at the blob base fee.
  let burned := gasUsed * baseFee + frameBlobGas tx * blobBaseFee
  -- The tip per unit of gas on the gas used, capped by what the escrow holds after the burn.
  let priorityFee := min (tx.fees.maxPriorityFeePerGas * gasUsed) (maxCost - burned)
  { burned, priorityFee, payerRefund := maxCost - burned - priorityFee }

end EthLib.Execution.Transactions
