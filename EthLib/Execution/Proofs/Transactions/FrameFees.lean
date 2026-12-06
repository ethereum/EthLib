module

public import EthLib.Execution.Transactions.FrameFees

/-!
# Proofs: the fee budget of a frame transaction

The escrow covers the fee at the base fees and never exceeds the maximum fee.

Once the gas used is at most the maximum gas, the burn, the tip and the refund add up to the escrow.

So the split of the escrow never pays out more than the payer escrowed.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Execution.FrameTransactions

/-- The escrow is at least the fee at the base fees. -/
theorem requiredMaxFee_le_maxCost {tx : FrameTransaction} {maxGas baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) :
    requiredMaxFee tx maxGas baseFee blobBaseFee ≤ fees.maxCost := by
  simp only [frameFees] at h
  split at h
  · cases h
  · cases h
    exact Nat.le_add_right _ _

/-- The escrow is at most the maximum fee. -/
theorem maxCost_le_maxFee {tx : FrameTransaction} {maxGas baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) :
    fees.maxCost ≤ tx.fees.maxFee := by
  simp only [frameFees] at h
  split at h
  · cases h
  · rename_i hle
    cases h
    simp only
    omega

/-- A budget passes exactly when it covers the fee at the base fees. -/
theorem frameFees_isOk_iff (tx : FrameTransaction) (maxGas baseFee blobBaseFee : Nat) :
    (frameFees tx maxGas baseFee blobBaseFee).isOk ↔
      requiredMaxFee tx maxGas baseFee blobBaseFee ≤ tx.fees.maxFee := by
  simp only [frameFees]
  split <;> simp [Except.isOk, Except.toBool] <;> omega

/-- With gas used at most the maximum gas, the escrow covers the burn. -/
theorem frameDisbursement_burned_le {tx : FrameTransaction}
    {maxGas gasUsed baseFee blobBaseFee : Nat} {fees : FrameFees}
    (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) (hUsed : gasUsed ≤ maxGas) :
    (frameDisbursement tx fees.maxCost gasUsed baseFee blobBaseFee).burned ≤ fees.maxCost := by
  have hReq := requiredMaxFee_le_maxCost h
  unfold requiredMaxFee at hReq
  have := Nat.mul_le_mul_right baseFee hUsed
  simp only [frameDisbursement]
  omega

/-- When the escrow covers the burn, the burn, the tip and the refund sum to the escrow. -/
theorem frameDisbursement_sum_of_burned_le {tx : FrameTransaction}
    {maxCost gasUsed baseFee blobBaseFee : Nat}
    (h : (frameDisbursement tx maxCost gasUsed baseFee blobBaseFee).burned ≤ maxCost) :
    let d := frameDisbursement tx maxCost gasUsed baseFee blobBaseFee
    d.burned + d.priorityFee + d.payerRefund = maxCost := by
  simp only [frameDisbursement] at h ⊢
  omega

/-- With gas used at most the maximum gas, the burn, the tip and the refund sum to the escrow. -/
theorem frameDisbursement_sum {tx : FrameTransaction} {maxGas gasUsed baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees)
    (hUsed : gasUsed ≤ maxGas) :
    let d := frameDisbursement tx fees.maxCost gasUsed baseFee blobBaseFee
    d.burned + d.priorityFee + d.payerRefund = fees.maxCost :=
  frameDisbursement_sum_of_burned_le (frameDisbursement_burned_le h hUsed)

/-- The tip on the gas used is at most the tip per unit of gas times the gas used. -/
theorem frameDisbursement_priorityFee_le (tx : FrameTransaction)
    (maxCost gasUsed baseFee blobBaseFee : Nat) :
    (frameDisbursement tx maxCost gasUsed baseFee blobBaseFee).priorityFee ≤
      tx.fees.maxPriorityFeePerGas * gasUsed :=
  Nat.min_le_left _ _

end EthLib.Execution.Transactions
