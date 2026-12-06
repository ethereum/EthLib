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

/-- The price per unit of gas fits a word when the maximum fee and the base fee do.

It is at most the maximum fee, or the base fee when the maximum gas is zero. -/
theorem frameFees_gasPrice_lt {tx : FrameTransaction} {maxGas baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees)
    (hfee : tx.fees.maxFee < 2 ^ 256) (hbase : baseFee < 2 ^ 256) : fees.gasPrice < 2 ^ 256 := by
  simp only [frameFees] at h
  split at h
  · cases h
  · rename_i hle
    cases h
    dsimp only
    generalize hm : min (tx.fees.maxPriorityFeePerGas * maxGas)
      (tx.fees.maxFee - requiredMaxFee tx maxGas baseFee blobBaseFee) = m
    rcases Nat.eq_zero_or_pos maxGas with h0 | hpos
    · subst h0
      simpa using hbase
    -- The tip and the base fee on the maximum gas fit in the maximum fee.
    have h1 := Nat.div_mul_le_self m maxGas
    have h2 : m ≤ tx.fees.maxFee - requiredMaxFee tx maxGas baseFee blobBaseFee :=
      hm ▸ Nat.min_le_right _ _
    have h3 := Nat.le_mul_of_pos_right (baseFee + m / maxGas) hpos
    rw [Nat.add_mul] at h3
    unfold requiredMaxFee at hle h2
    rw [Nat.mul_comm maxGas baseFee] at hle h2
    omega

/-- The tip on the gas used is at most the tip per unit of gas times the gas used. -/
theorem frameDisbursement_priorityFee_le (tx : FrameTransaction)
    (maxCost gasUsed baseFee blobBaseFee : Nat) :
    (frameDisbursement tx maxCost gasUsed baseFee blobBaseFee).priorityFee ≤
      tx.fees.maxPriorityFeePerGas * gasUsed :=
  Nat.min_le_left _ _

end EthLib.Execution.Transactions
