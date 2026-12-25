module

public import EthLib.Execution.Transactions.BlobGas
public import EthLib.Execution.Proofs.Fees.BlobBaseFee

/-!
# Proofs: the blob gas of a transaction

A transaction without blobs uses no blob gas, so its blobs cost nothing.

The fee of the blobs grows with the excess blob gas of the block.

At an excess of 0, each blob costs exactly its blob gas, the least it can cost.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (BlobSchedule GAS_PER_BLOB)
open EthLib.Execution.Fees.BlobBaseFee

/-- A transaction of neither type 3 nor type 6 uses no blob gas. -/
theorem calculateTotalBlobGas_eq_zero {tx : Transaction} (h : ∀ b, tx ≠ .blob b)
    (hFrame : tx.isFrame = false) : calculateTotalBlobGas tx = 0 := by
  cases tx with
  | blob b => exact absurd rfl (h b)
  | frame _ => cases hFrame
  | _ => rfl

/-- A transaction uses `GAS_PER_BLOB` blob gas per versioned hash. -/
theorem calculateTotalBlobGas_eq_mul_length (tx : Transaction) :
    calculateTotalBlobGas tx = GAS_PER_BLOB * tx.blobHashes.length := by
  cases tx <;> rfl

/-- The fee of the blobs grows with the excess blob gas. -/
theorem calculateDataFee_mono (blobSchedule : BlobSchedule)
    {excessBlobGas excessBlobGas' : Nat} (h : excessBlobGas ≤ excessBlobGas') (tx : Transaction) :
    calculateDataFee blobSchedule excessBlobGas tx ≤
      calculateDataFee blobSchedule excessBlobGas' tx :=
  Nat.mul_le_mul_left _ (getBaseFeePerBlobGas_mono blobSchedule h)

/-- At an excess of 0, the fee of the blobs is their blob gas. -/
theorem calculateDataFee_zero (blobSchedule : BlobSchedule) (tx : Transaction) :
    calculateDataFee blobSchedule 0 tx = calculateTotalBlobGas tx := by
  simp [calculateDataFee, getBaseFeePerBlobGas_zero, MIN_BASE_FEE_PER_BLOB_GAS]

/-- The fee of the blobs is at least their blob gas, since the base fee is at least 1. -/
theorem calculateTotalBlobGas_le_calculateDataFee (blobSchedule : BlobSchedule)
    (excessBlobGas : Nat) (tx : Transaction) :
    calculateTotalBlobGas tx ≤ calculateDataFee blobSchedule excessBlobGas tx := by
  have h := le_getBaseFeePerBlobGas blobSchedule excessBlobGas
  simp only [calculateDataFee]
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) h)

end EthLib.Execution.Transactions
