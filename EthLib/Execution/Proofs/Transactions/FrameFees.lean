module

public import EthLib.Execution.Transactions.FrameFees

/-!
# Proofs: the fee budget of a frame transaction

The escrow covers the fee at the base fees and never exceeds the maximum fee.

Once the gas used is at most the maximum gas, the burn, the tip and the refund add up to the escrow.

So the split of the escrow never pays out more than the payer escrowed.

The tips at one unit of gas and at a covered gas cap give the tip at each gas use up to that cap.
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

private theorem priorityFee_endpoints (bid available base g cap : Nat)
    (h₁ : 1 ≤ g) (h₂ : g ≤ cap) (covered : base * cap ≤ available) :
    min (bid * g) (available - base * g) =
      min (min bid (available - base) * g)
        (min (bid * cap) (available - base * cap) + base * (cap - g)) := by
  have hb : base ≤ base * g := Nat.le_mul_of_pos_right base h₁
  have hbc : base * g ≤ base * cap := Nat.mul_le_mul_left base h₂
  have hp : bid * g ≤ bid * cap := Nat.mul_le_mul_left bid h₂
  have hsplit : base * cap = base * g + base * (cap - g) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h₂]
  -- The escrow left after the burn at `g` is the one at the cap plus the base fee on `cap - g`.
  have fuel : available - base * g =
      (available - base * cap) + base * (cap - g) := by omega
  have hleft : available - base * g ≤ available - base := by omega
  have hscale : available - base ≤ (available - base) * g :=
    Nat.le_mul_of_pos_right (available - base) h₁
  -- Case on whether the tip per unit of gas fits in the escrow left after one unit of gas.
  by_cases lo : bid ≤ available - base
  · rw [Nat.min_eq_left lo]
    -- Then on whether the tip on the cap fits in the escrow left after the burn at the cap.
    by_cases hi : bid * cap ≤ available - base * cap
    · rw [Nat.min_eq_left hi]
      have hd : bid * g ≤ available - base * g := by omega
      rw [Nat.min_eq_left hd, Nat.min_eq_left (by omega : bid * g ≤ bid * cap + base * (cap - g))]
    · rw [Nat.min_eq_right (by omega : available - base * cap ≤ bid * cap), fuel]
  · rw [Nat.min_eq_right (by omega : available - base ≤ bid)]
    have hmult := Nat.mul_le_mul_right g (show available - base ≤ bid by omega)
    have hg : available - base * g ≤ bid * g := by omega
    have hhc : available - base * cap ≤ bid * cap := by omega
    rw [Nat.min_eq_right hg, Nat.min_eq_right hhc, ← fuel]
    exact (Nat.min_eq_right (by omega : available - base * g ≤ (available - base) * g)).symm

/-- When the escrow covers the fee at the base fees for a gas cap, two tips give every tip up to it.

One is the tip at one unit of gas, times the gas used.

The other is the tip at the cap, plus the base fee on the gas below the cap.

The tip at each gas use up to the cap is the smaller of the two. -/
theorem frameDisbursement_priorityFee_eq_min_endpoints (tx : FrameTransaction)
    (escrow cap gasUsed baseFee blobBaseFee : Nat) (within : gasUsed ≤ cap)
    (funded : requiredMaxFee tx cap baseFee blobBaseFee ≤ escrow) :
    (frameDisbursement tx escrow gasUsed baseFee blobBaseFee).priorityFee =
      min ((frameDisbursement tx escrow 1 baseFee blobBaseFee).priorityFee * gasUsed)
        ((frameDisbursement tx escrow cap baseFee blobBaseFee).priorityFee +
          baseFee * (cap - gasUsed)) := by
  -- With no gas used, both sides are 0.
  rcases Nat.eq_zero_or_pos gasUsed with rfl | positive
  · simp [frameDisbursement]
  let charge := frameBlobGas tx * blobBaseFee
  let available := escrow - charge
  let bid := tx.fees.maxPriorityFeePerGas
  have hfunded : baseFee * cap ≤ available := by
    unfold requiredMaxFee at funded
    dsimp [available, charge]
    rw [Nat.mul_comm baseFee cap]
    omega
  have burn (n : Nat) : escrow - (n * baseFee + charge) = available - baseFee * n := by
    dsimp [available]
    rw [Nat.mul_comm baseFee n]
    omega
  -- At each gas use, the tip is the bid on that gas, capped by the escrow left after the burn.
  have line (n : Nat) : (frameDisbursement tx escrow n baseFee blobBaseFee).priorityFee =
      min (bid * n) (available - baseFee * n) := by
    simp only [frameDisbursement]
    rw [burn]
  rw [line gasUsed, line 1, line cap, Nat.mul_one, Nat.mul_one]
  exact priorityFee_endpoints bid available baseFee gasUsed cap positive within hfunded

end EthLib.Execution.Transactions
