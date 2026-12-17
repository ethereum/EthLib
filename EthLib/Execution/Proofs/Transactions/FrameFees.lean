module

public import EthLib.Execution.Transactions.FrameFees

/-!
# Proofs: the fee budget of a frame transaction

The escrow covers the fee at the base fees and never exceeds the maximum fee.

At a fixed blob base fee, the escrow has a bound, and some admitted base fee reaches it.

Once the gas used is at most the maximum gas, the burn, the tip and the refund add up to the escrow.

So the split of the escrow never pays out more than the payer escrowed.

The tips at one unit of gas and at a gas cap that the escrow covers give every tip up to the cap.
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

/-- The escrow is at most the maximum fee, less a remainder when the priority fee is zero.

That is the remainder of the gas budget modulo the maximum gas.

The gas budget is the maximum fee less the blob fee. -/
theorem maxCost_le_maxFee_sub_mod {tx : FrameTransaction} {maxGas baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) :
    fees.maxCost ≤ tx.fees.maxFee - (if tx.fees.maxPriorityFeePerGas = 0 then
      (tx.fees.maxFee - frameBlobGas tx * blobBaseFee) % maxGas else 0) := by
  unfold frameFees requiredMaxFee at h
  dsimp only at h
  generalize frameBlobGas tx * blobBaseFee = blob at h ⊢
  generalize tx.fees.maxFee = F at h ⊢
  generalize tx.fees.maxPriorityFeePerGas = tip at h ⊢
  -- With no gas, the escrow is the blob fee, and the remainder is the whole gas budget.
  rcases Nat.eq_zero_or_pos maxGas with zero | gas
  · subst zero
    by_cases over : F < 0 * baseFee + blob
    · rw [ite_eq_left over] at h
      cases h
    rw [ite_eq_right over] at h
    cases h
    dsimp only
    rw [Nat.mod_zero, Nat.mul_zero, Nat.zero_min]
    split <;> omega
  have split := Nat.div_add_mod (F - blob) maxGas
  have small := Nat.mod_lt (F - blob) gas
  by_cases over : F < maxGas * baseFee + blob
  · rw [ite_eq_left over] at h
    cases h
  rw [ite_eq_right over] at h
  cases h
  dsimp only
  by_cases zero : tip = 0
  · rw [ite_eq_left zero, zero, Nat.zero_mul, Nat.zero_min, Nat.add_zero]
    have le : baseFee ≤ (F - blob) / maxGas := by
      rw [Nat.le_div_iff_mul_le gas, Nat.mul_comm]
      omega
    have := Nat.mul_le_mul_left maxGas le
    omega
  · rw [ite_eq_right zero]
    have capped := Nat.min_le_right (tip * maxGas) (F - (maxGas * baseFee + blob))
    omega

/-- The gas budget divided by the maximum gas, rounded down, is a base fee that the budget admits.

Its escrow is the maximum fee, less a remainder when the priority fee is zero.

That is the remainder of the gas budget modulo the maximum gas. -/
theorem frameFees_maxCost_eq_maxFee_sub_mod {tx : FrameTransaction} {maxGas blobBaseFee : Nat}
    (gas : 0 < maxGas) (blob : frameBlobGas tx * blobBaseFee ≤ tx.fees.maxFee) :
    ∃ fees, frameFees tx maxGas ((tx.fees.maxFee - frameBlobGas tx * blobBaseFee) / maxGas)
        blobBaseFee = .ok fees ∧
      fees.maxCost = tx.fees.maxFee - (if tx.fees.maxPriorityFeePerGas = 0 then
        (tx.fees.maxFee - frameBlobGas tx * blobBaseFee) % maxGas else 0) := by
  unfold frameFees requiredMaxFee
  dsimp only
  generalize frameBlobGas tx * blobBaseFee = blob' at blob ⊢
  generalize tx.fees.maxFee = F at blob ⊢
  generalize tx.fees.maxPriorityFeePerGas = tip
  have split := Nat.div_add_mod (F - blob') maxGas
  have small := Nat.mod_lt (F - blob') gas
  refine ⟨_, ite_eq_right (by omega), ?_⟩
  dsimp only
  by_cases zero : tip = 0
  · rw [ite_eq_left zero, zero, Nat.zero_mul, Nat.zero_min, Nat.add_zero]
    omega
  · rw [ite_eq_right zero]
    have tipBudget : maxGas ≤ tip * maxGas := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)
    have fits : F - (maxGas * ((F - blob') / maxGas) + blob') ≤ tip * maxGas := by
      omega
    rw [Nat.min_eq_right fits]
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

/-- When the fee budget passes, the price per unit of gas is at least the base fee. -/
theorem frameFees_baseFee_le {tx : FrameTransaction} {maxGas baseFee blobBaseFee : Nat}
    {fees : FrameFees} (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) :
    baseFee ≤ fees.gasPrice := by
  simp only [frameFees] at h
  split at h
  · cases h
  · cases h
    exact Nat.le_add_right _ _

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

/-- With a passing budget and gas used within the maximum, escrow and maximum fee tip the same. -/
theorem frameDisbursement_priorityFee_maxFee {tx : FrameTransaction}
    {maxGas gasUsed baseFee blobBaseFee : Nat} {fees : FrameFees}
    (h : frameFees tx maxGas baseFee blobBaseFee = .ok fees) (hUsed : gasUsed ≤ maxGas) :
    (frameDisbursement tx fees.maxCost gasUsed baseFee blobBaseFee).priorityFee =
      (frameDisbursement tx tx.fees.maxFee gasUsed baseFee blobBaseFee).priorityFee := by
  -- The base fee and the requested tip on the gas used are at most those on the maximum gas.
  have hbase := Nat.mul_le_mul_right baseFee hUsed
  have hbid := Nat.mul_le_mul_left tx.fees.maxPriorityFeePerGas hUsed
  simp only [frameFees] at h
  split at h
  · cases h
  · rename_i hfits
    cases h
    -- Either the escrow is the maximum fee or both cover the full tip after the burn.
    simp only [frameDisbursement, requiredMaxFee] at hfits ⊢
    omega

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

/-- The tips at one unit of gas and at a gas cap the escrow covers give every tip up to the cap.

One term is the tip at one unit of gas, times the gas used.

The other is the tip at the cap, plus the base fee on the gas between the gas used and the cap.

The tip is the smaller of the two. -/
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
