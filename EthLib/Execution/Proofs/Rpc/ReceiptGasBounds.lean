module

public import EthLib.Execution.Rpc.Fees
import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Transactions.Failed
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: block gas bounds from typed receipts

The type, status and gas paid of each receipt bound both block gas counters of [EIP-8037][e8037].

By [EIP-7778][e7778] the block ignores refunds, which hide at most a quarter of the gas paid.

A failed transaction without authorizations keeps no state gas, so all its gas paid is execution.

[e8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
[e7778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7778.md#specification
-/

@[expose] public section

open EthLib.Execution EthLib.Execution.Rpc

namespace EthLib.Execution.Rpc
open EthLib.Base EthLib.Execution.Blocks EthLib.Execution.Transactions
open EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts

variable {fork : Fork}

/-- The execution gas that the type and the status of a receipt force the block to count.

A set-code transaction pays for an authorization even when it fails, and other failures pay all.
-/
private abbrev executionFloor (type : TxType) (failed : Bool) (paid : Nat) : Nat :=
  if type = .setCode then TX_BASE_COST + EXECUTION_PER_AUTH_BASE_COST
  else if failed then paid else TX_BASE_COST

/-- The gas before the refund: a failure has no refund, else EIP-3529 hides at most a quarter. -/
private abbrev grossGas (failed : Bool) (paid : Nat) : Nat :=
  if failed then paid else paid + paid / 4

/-- From Glamsterdam, the intrinsic gas covers the base cost and a set-code authorization.

By EIP-7702, the authorization list of a set-code transaction is not empty. -/
private theorem TX_BASE_COST_add_le_intrinsicGas (hGlam : .glamsterdam ≤ fork) {tx : Transaction}
    (sender : Address) (hContents : checkContents fork tx = .ok ()) :
    TX_BASE_COST + (if tx.type = .setCode then EXECUTION_PER_AUTH_BASE_COST else 0) ≤
      intrinsicGas fork sender tx := by
  have hBase := TX_BASE_COST_le_baseCost fork sender tx
  rw [intrinsicGas_eq, authorizationCost, ite_eq_left hGlam]
  split
  · rename_i hType
    have nonempty : tx.authorizations ≠ [] := by
      cases tx <;> try contradiction
      exact (checkContents_eq_ok_iff.mp hContents).2 _ rfl
    have := Nat.le_mul_of_pos_right EXECUTION_PER_AUTH_BASE_COST
      (List.length_pos_iff.mpr nonempty)
    omega
  · omega

/-- From Glamsterdam, the status and the gas paid of a transaction bound its two block counts. -/
private theorem blockGas_bounds_of_applyTransactionRun (hGlam : .glamsterdam ≤ fork)
    {env : BlockEnvironment fork} {before : BodyOutput fork} {i : Nat} {tx : Transaction}
    -- The body admits the transaction and runs it without overrides.
    (run : ApplyTransactionRun env i before tx {}) :
    -- Read the status and the gas paid from the same run.
    let floor := executionFloor tx.type run.out.error.isSome run.out.gasUsed
    let gross := grossGas run.out.error.isSome run.out.gasUsed
    -- The execution gas lies between the floor and the capped gross gas.
    floor ≤ run.out.blockGas.execution ∧ run.out.blockGas.execution ≤ min TX_MAX_GAS_LIMIT gross ∧
      -- The state gas fits in the gross gas beside the floor.
      run.out.blockGas.state + floor ≤ gross := by
  obtain ⟨-, -, hValid, -, -, -, -, -, hContents, -⟩ := checkInclusion_eq_ok_iff.mp run.includedOk
  have cap := Nat.le_trans (processTransaction_blockGas_execution_le_of_glamsterdam hGlam hValid
    run.outOk) (executionCapacity_le hGlam tx)
  have ran : processTransaction env before.block run.included tx = .ok run.out := run.outOk
  rw [processTransaction_of_glamsterdam hGlam] at ran
  obtain ⟨_, _, message, output, _, _, _, hTarget, hBought, hMessage, hOutput, hSettled, -,
    hOut⟩ := runTransaction_eq_ok_iff.mp ran
  -- The meter starts after the intrinsic gas and accounts for both pools of unspent gas.
  have nonneg := stateGasUsed_nonneg_of_buyGas hGlam hTarget hBought hMessage hOutput
  have spent := processMessageCall_spent_le hOutput
  dsimp only at spent
  rw [gas_transactionMessage hMessage] at spent
  obtain ⟨hIntrinsic, hMin, -⟩ := validateTransaction_ok hValid
  have alloc := allocateGas_add fork tx run.included.intrinsicGas
  have enough := intrinsicGas_le_minimumGas fork run.included.sender tx
  have charge := TX_BASE_COST_add_le_intrinsicGas hGlam run.included.sender hContents
  have room : TX_BASE_COST + (if tx.type = .setCode then EXECUTION_PER_AUTH_BASE_COST else 0) +
      output.stateGasUsed.toNat ≤ tx.gas.toNat - (output.gasLeft + output.reservoir) := by
    omega
  have pectra : fork ≥ .pectra := Nat.le_trans (by decide) hGlam
  have london : fork ≥ .london := Nat.le_trans (by decide) hGlam
  -- The sender gets the refund back; the gas paid and the block both respect the calldata floor.
  have price := settleGas_gasUsed hSettled
  simp only [gasUsed, gasRefund_eq_min, maxRefundQuotient, london, pectra, ↓reduceIte] at price
  simp only [hOut, transactionBlockGas, hGlam, executionFloor, grossGas, ↓reduceIte] at cap ⊢
  by_cases failed : output.error.isSome = true
  · rw [refund_processMessageCall_of_error_of_glamsterdam hGlam hOutput failed, Nat.min_zero,
      Nat.sub_zero] at price
    simp only [failed, ↓reduceIte]
    split
    · rename_i setCode
      rw [ite_eq_left setCode] at room
      omega
    · have empty : tx.authorizations = [] := by cases tx <;> first | rfl | contradiction
      have := stateGasUsed_processMessageCall_of_error_of_glamsterdam hGlam empty hOutput failed
      omega
  · simp only [failed, Bool.false_eq_true, ↓reduceIte]
    by_cases setCode : tx.type = .setCode <;> simp only [setCode, ↓reduceIte] at room ⊢ <;> omega

/-- Pair each receipt with the increase of the cumulative gas since the one before, or `start`. -/
private abbrev rowsWithPaidGas (start : Nat) (receipts : List (TxType × Receipt fork)) :=
  let cumulative := receipts.map (·.2.cumulativeGasUsed)
  receipts.zip (List.zipWith (· - ·) cumulative (start :: cumulative))

/-- Appending a receipt keeps every earlier pair. -/
private theorem rowsWithPaidGas_append (receipts : List (TxType × Receipt fork))
    (last : TxType × Receipt fork) (start : Nat) :
    rowsWithPaidGas start (receipts ++ [last]) = rowsWithPaidGas start receipts ++
      [(last, last.2.cumulativeGasUsed -
        (receipts.map (·.2.cumulativeGasUsed)).getLastD start)] := by
  simp only [rowsWithPaidGas, List.map_append, List.map_singleton, zipWith_sub_append]
  rw [List.zip_append (by simp), List.getLastD_eq_getLast?]
  rfl

/-- Status zero in a receipt signals a failed transaction, by EIP-658. -/
private abbrev receiptFailed (receipt : TxType × Receipt fork) : Bool :=
  decide (outcomeOf receipt.2.outcome = .inr false)

/-- The last cumulative gas is `cumulative`, and the receipts bound `execution` and `state`. -/
private def ReceiptGasInvariant (receipts : List (TxType × Receipt fork))
    (cumulative execution state : Nat) : Prop :=
  let rows := rowsWithPaidGas 0 receipts
  let floor := (rows.map fun x => executionFloor x.1.1 (receiptFailed x.1) x.2).sum
  (receipts.map (·.2.cumulativeGasUsed)).getLastD 0 = cumulative ∧ floor ≤ execution ∧
    execution ≤ (rows.map fun x => min TX_MAX_GAS_LIMIT (grossGas (receiptFailed x.1) x.2)).sum ∧
    state + floor ≤ (rows.map fun x => grossGas (receiptFailed x.1) x.2).sum

/-- The bounds add, because the new receipt adds exactly the gas paid in this step. -/
private theorem ReceiptGasInvariant.append {receipts : List (TxType × Receipt fork)}
    {cumulative execution state paid addedExecution addedState : Nat}
    -- The earlier receipts bound the earlier counts.
    (prior : ReceiptGasInvariant receipts cumulative execution state)
    -- The new receipt adds `paid` to the cumulative gas.
    (last : TxType × Receipt fork) (hLast : last.2.cumulativeGasUsed = cumulative + paid)
    -- The new receipt bounds the counts that its transaction adds.
    (step : let floor := executionFloor last.1 (receiptFailed last) paid
            let gross := grossGas (receiptFailed last) paid
            floor ≤ addedExecution ∧ addedExecution ≤ min TX_MAX_GAS_LIMIT gross ∧
              addedState + floor ≤ gross) :
    -- All the receipts bound the sums of the counts.
    ReceiptGasInvariant (receipts ++ [last]) (cumulative + paid) (execution + addedExecution)
      (state + addedState) := by
  obtain ⟨hCumulative, low, high, budget⟩ := prior
  obtain ⟨stepLow, stepHigh, stepBudget⟩ := step
  unfold ReceiptGasInvariant
  rw [rowsWithPaidGas_append, hCumulative, hLast, Nat.add_sub_cancel_left]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  refine ⟨?_, Nat.add_le_add low stepLow, Nat.add_le_add high stepHigh, ?_⟩
  · cases receipts <;> simp [List.getLastD, hLast]
  rw [Nat.add_add_add_comm]
  exact Nat.add_le_add budget stepBudget

/-- From Glamsterdam, the receipts of a run of transactions bound its two block counts. -/
private theorem applyTransactions_receiptGasInvariant (hGlam : .glamsterdam ≤ fork)
    {env : BlockEnvironment fork} {body : BodyState} {txs : List Transaction}
    {out : BodyOutput fork} (h : applyTransactions env body txs = .ok out) :
    ReceiptGasInvariant out.receipts out.cumulativeGasUsed out.gas.execution out.gas.state := by
  rw [applyTransactions_unfold] at h
  refine foldlM_ok_invariant (fun b : BodyOutput fork =>
      ReceiptGasInvariant b.receipts b.cumulativeGasUsed b.gas.execution b.gas.state) ?_
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩ h
  rintro before ⟨tx, index⟩ after prior step
  obtain ⟨run, rfl⟩ := applyTransaction_steps step
  -- The receipt reads the status of the run.
  have status (cumulative logs) :
      receiptFailed (tx.type, makeReceipt run.outcome cumulative logs) = run.out.error.isSome := by
    rw [run.outcomeOk (Nat.le_trans (by decide) hGlam)]
    cases run.out.error <;> rfl
  dsimp only [ApplyTransactionRun.result, BlockGas.add]
  refine ReceiptGasInvariant.append prior _ rfl ?_
  simp only [status]
  exact blockGas_bounds_of_applyTransactionRun hGlam run

/-- From Glamsterdam, the typed receipts of a block that follows the chain bound both gas counts.

The header holds the larger of the two. -/
theorem blockGas_bounds_of_follows {chain : BlockChain} {checkSeal : Bool} {r : BlockRecord}
    -- The block counts execution gas and state gas apart.
    (hGlam : .glamsterdam ≤ r.fork)
    -- The block follows the chain, and its record keeps the receipts of its run.
    (h : ChainView.Follows chain checkSeal r)
    -- The body of the block runs to `b`.
    {b : BodyResult r.fork} (hb : runBody chain r.block = .ok b) :
    -- Pair each typed receipt with the gas that it paid.
    let rows := r.receipts.zip r.gasUsedList
    -- Status zero signals failure, by EIP-658.
    let failed (x : (TxType × Receipt r.fork) × Nat) : Bool :=
      decide (outcomeOf x.1.2.outcome = .inr false)
    -- A failure has no refund, and the refund cap of EIP-3529 hides at most a quarter.
    let gross (x : (TxType × Receipt r.fork) × Nat) : Nat :=
      if failed x then x.2 else x.2 + x.2 / 4
    -- A failed set-code transaction can keep an authorization charge as state gas.
    let minExecution : Nat := (rows.map fun x =>
      if x.1.1 = .setCode then TX_BASE_COST + EXECUTION_PER_AUTH_BASE_COST
      else if failed x then x.2 else TX_BASE_COST).sum
    -- The execution gas of each transaction is capped.
    let maxExecution : Nat := (rows.map fun x => min TX_MAX_GAS_LIMIT (gross x)).sum
    -- The gross gas covers the state gas and the execution floor.
    let grossTotal : Nat := (rows.map fun x => gross x).sum
    -- The execution gas lies between the two receipt sums.
    minExecution ≤ b.output.gas.execution ∧ b.output.gas.execution ≤ maxExecution ∧
      -- The state gas fits in the gross gas beside the execution floor.
      b.output.gas.state + minExecution ≤ grossTotal ∧
      -- The larger count is the gas used in the header.
      max b.output.gas.execution b.output.gas.state = r.block.header.gasUsed := by
  obtain ⟨transition, result, hResult, receipts, -⟩ := h
  obtain ⟨run, -⟩ := stateTransition_steps transition
  obtain rfl := Except.ok.inj (hb.symm.trans run.bodyOk)
  obtain rfl := Except.ok.inj (hResult.symm.trans run.bodyOk)
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨steps, output⟩ := applyBody_steps applied
  obtain ⟨-, low, high, budget⟩ := applyTransactions_receiptGasInvariant hGlam steps.txsOk
  have checked := (of_outputChecks run.outputChecksOk).1
  dsimp only [BlockRecord.gasUsedList]
  rw [← receipts, output]
  rw [output] at checked
  exact ⟨low, high, budget, checked⟩

end EthLib.Execution.Rpc
