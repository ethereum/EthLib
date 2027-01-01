module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Rpc.Fees
import EthLib.Execution.Proofs.Evm.Call.StateGasRestore
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: block gas bounds from typed receipts

Use the status of EIP-658 and the gas paid to bound both counters of EIP-8037.

EIP-7778 counts execution before refunds, so failed receipts bound state gas from above.
-/

@[expose] public section

open EthLib.Execution EthLib.Execution.Rpc

namespace EthLib.Execution.Rpc
open EthLib.Base EthLib.Execution.Blocks EthLib.Execution.Transactions
open EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts

variable {fork : Fork} {chainId : Nat} {msg : Message fork} {state : State.TransactionState}
  {sub : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}

/-- A rollback to this baseline leaves no state gas to count. -/
private abbrev clean (m : StateGasMeter) : Prop := m.baseline = m.grant ∧ m.committed = 0

/-- A charge for a new account does not change the rollback point. -/
private theorem clean_account {c : Prop} [Decidable c] {m n : StateGasMeter} {cost : Nat}
    (hm : clean m) (h : if c then GasMeter.chargeState m cost = .ok n else n = m) : clean n := by
  split at h
  · simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
    split at h
    · cases h
      exact hm
    · split at h
      · cases h
        exact hm
      · cases h
  · exact h.symm ▸ hm

/-- Only authorizations can move the rollback point, and they add no refund from Glamsterdam. -/
private theorem first_frame (hg : .glamsterdam ≤ fork) {first : FirstFrame fork StateGasMeter}
    (h : prepareFirstFrame chainId msg state sub auths paid = .ok first) :
    first.refund = 0 ∧ (auths = [] → clean first.meter) := by
  cases ht : msg.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps ht h
    exact ⟨rfl, fun _ => clean_account ⟨rfl, rfl⟩ run.meterOk⟩
  | some target =>
    obtain ⟨done, ha, _, m, _, -, hc, -, paths⟩ := prepareFirstFrame_call_eq_ok ht h
    have hr := refund_applyAuthorizations_le ha
    have later : ¬ fork < .glamsterdam := Nat.not_lt.mpr hg
    simp [later] at hr
    -- Without authorizations the commit acts on a fresh meter.
    have base : auths = [] → clean m := by
      intro empty
      subst auths
      cases ha
      exact clean_account ⟨rfl, rfl⟩ hc
    rcases paths with ⟨-, rfl⟩ | ⟨_, n, _, -, hn, -, rfl⟩
    · exact ⟨hr, base⟩
    · refine ⟨hr, fun empty => ?_⟩
      rw [ite_eq_left hg] at hn
      simp only [GasMeter.charge, StateGasMeter.charge] at hn
      split at hn
      · cases hn
      · cases hn
        exact base empty

/-- Failure cancels the refund and, without authorizations, all state gas. -/
private theorem failed_call (hg : .glamsterdam ≤ fork) {out : CallOutput}
    (h : processMessageCall (Meter := StateGasMeter) chainId msg state sub auths paid = .ok out)
    (bad : out.error.isSome = true) : out.refund = 0 ∧ (auths = [] → out.stateGasUsed = 0) := by
  rcases processMessageCall_ok_cases h with ⟨_, _, -, -, rfl⟩ | ⟨first, prep, paths⟩
  · exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hr, base⟩ := first_frame hg prep
  have rollback {m : StateGasMeter} (grant : m.grant = first.meter.grant)
      (kept : m.committed = first.meter.committed)
      (reset : m.spill = 0 ∧ m.reservoir = first.meter.baseline) (empty : auths = []) :
      m.stateGasUsed = 0 := by
    simp [StateGasMeter.stateGasUsed, grant, kept, reset.1, reset.2, (base empty).1, (base empty).2]
  rcases paths with ⟨-, evm, _, run, rfl⟩ | ⟨_, -, evm, _, run, rfl⟩
  · rw [error_ofFrame] at bad
    rw [ofFrame_of_error bad]
    exact ⟨rfl, rollback (StateGasMeter.processCreateMessage_grant run)
      (StateGasMeter.processCreateMessage_committed run)
      (StateGasMeter.processCreateMessage_of_error run (Option.isSome_iff_ne_none.mp bad))⟩
  · rw [error_ofFrame] at bad
    rw [ofFrame_of_error bad]
    exact ⟨hr, rollback (StateGasMeter.processMessage_grant run)
      (StateGasMeter.processMessage_committed run)
      (StateGasMeter.processMessage_of_error run (Option.isSome_iff_ne_none.mp bad))⟩

/-- Execution that the type and status force the block to count. -/
private abbrev lower (t : TxType) (bad : Bool) (p : Nat) : Nat :=
  if t = .setCode then TX_BASE_COST + EXECUTION_PER_AUTH_BASE_COST
  else if bad then p else TX_BASE_COST

/-- Undo at most the refund cap, and no refund at all on failure. -/
private abbrev grossBound (bad : Bool) (p : Nat) : Nat := if bad then p else p + p / 4

/-- A set-code transaction must pay for at least one authorization. -/
private theorem intrinsic_lower (hg : .glamsterdam ≤ fork) {tx : Transaction} (sender : Address)
    (hc : checkContents fork tx = .ok ()) :
    TX_BASE_COST + (if tx.type = .setCode then EXECUTION_PER_AUTH_BASE_COST else 0) ≤
      intrinsicGas fork sender tx := by
  have hb := TX_BASE_COST_le_baseCost fork sender tx
  rw [intrinsicGas_eq, authorizationCost, ite_eq_left hg]
  split
  · rename_i ht
    have ha : tx.authorizations ≠ [] := by
      cases tx <;> try contradiction
      exact (checkContents_eq_ok_iff.mp hc).2 _ rfl
    have := Nat.le_mul_of_pos_right EXECUTION_PER_AUTH_BASE_COST (List.length_pos_iff.mpr ha)
    omega
  · omega

/-- A regular receipt bounds execution on both sides and reserves its lower bound before state. -/
private theorem regular_bounds (hg : .glamsterdam ≤ fork) {env : BlockEnvironment fork}
    {before : BodyOutput fork} {i : Nat} {tx : Transaction}
    -- The body admits the transaction and runs it without overrides.
    (run : ApplyTransactionRun env i before tx {}) :
    -- Read the status and the gas paid from the same run.
    let lo := lower tx.type run.out.error.isSome run.out.gasUsed
    let hi := grossBound run.out.error.isSome run.out.gasUsed
    -- The lower bound fits beside state gas even if the calldata floor binds.
    lo ≤ run.out.blockGas.execution ∧ run.out.blockGas.execution ≤ min TX_MAX_GAS_LIMIT hi ∧
      run.out.blockGas.state + lo ≤ hi := by
  obtain ⟨-, -, hv, -, -, -, -, -, hc, -⟩ := checkInclusion_eq_ok_iff.mp run.includedOk
  have cap := Nat.le_trans (processTransaction_blockGas_execution_le_of_glamsterdam hg hv
    run.outOk) (executionCapacity_le hg tx)
  have ran : processTransaction env before.block run.included tx = .ok run.out := run.outOk
  rw [processTransaction_of_glamsterdam hg] at ran
  obtain ⟨_, _, msg, out, _, p, _, ht, hb, hm, ho, hs, -, eq⟩ := runTransaction_eq_ok_iff.mp ran
  -- The meter starts after intrinsic gas and accounts for both pools of unspent gas.
  have nonneg := stateGasUsed_nonneg_of_buyGas hg ht hb hm ho
  have spent := processMessageCall_spent_le ho
  dsimp only at spent
  rw [gas_transactionMessage hm] at spent
  obtain ⟨hi, hmin, -⟩ := validateTransaction_ok hv
  have alloc := allocateGas_add fork tx run.included.intrinsicGas
  have enough := intrinsicGas_le_minimumGas fork run.included.sender tx
  have charge := intrinsic_lower hg run.included.sender hc
  have room : TX_BASE_COST + (if tx.type = .setCode then EXECUTION_PER_AUTH_BASE_COST else 0) +
      out.stateGasUsed.toNat ≤ tx.gas.toNat - (out.gasLeft + out.reservoir) := by omega
  have fail := failed_call hg ho
  have later : fork ≥ .pectra := Nat.le_trans (by decide) hg
  have london : fork ≥ .london := Nat.le_trans (by decide) hg
  -- Only the payer gets the refund, but both execution charges respect the calldata floor.
  have price := settleGas_gasUsed hs
  simp only [gasUsed, gasRefund_eq_min, maxRefundQuotient, london, later, ↓reduceIte] at price
  simp only [eq, transactionBlockGas, hg, lower, grossBound, ↓reduceIte] at cap ⊢
  by_cases bad : out.error.isSome = true
  · rw [(fail bad).1, Nat.min_zero, Nat.sub_zero] at price
    simp only [bad, ↓reduceIte]
    split
    · rename_i code
      rw [ite_eq_left code] at room
      omega
    · rename_i other
      have empty : tx.authorizations = [] := by cases tx <;> first | rfl | contradiction
      have := (fail bad).2 empty
      omega
  · simp only [bad, Bool.false_eq_true, ↓reduceIte]
    by_cases code : tx.type = .setCode <;> simp only [code, ↓reduceIte] at room ⊢ <;> omega

/-- Pair each receipt with the increase since the preceding cumulative charge. -/
private abbrev paidRows (prev : Nat) (rs : List (TxType × Receipt fork)) :=
  let cs := rs.map (·.2.cumulativeGasUsed)
  rs.zip (List.zipWith (· - ·) cs (prev :: cs))

/-- Appending a receipt leaves all earlier pairs intact. -/
private theorem rows_append (rs : List (TxType × Receipt fork)) (r : TxType × Receipt fork)
    (prev : Nat) :
    paidRows prev (rs ++ [r]) = paidRows prev rs ++
      [(r, r.2.cumulativeGasUsed - (rs.map (·.2.cumulativeGasUsed)).getLastD prev)] := by
  induction rs generalizing prev with
  | nil => rfl
  | cons a rs ih =>
    simp only [paidRows, List.cons_append, List.map_cons, List.zipWith_cons_cons,
      List.zip_cons_cons, List.getLastD_cons] at ih ⊢
    rw [ih]

/-- Status zero in a receipt signals transaction failure. -/
private abbrev statusZero (r : TxType × Receipt fork) : Bool :=
  decide (outcomeOf r.2.outcome = .inr false)

/-- The running charge aligns the next receipt with the three bounds on the counters. -/
private def fits (rs : List (TxType × Receipt fork)) (c e s : Nat) : Prop :=
  let xs := paidRows 0 rs
  let lo := (xs.map fun x => lower x.1.1 (statusZero x.1) x.2).sum
  (rs.map (·.2.cumulativeGasUsed)).getLastD 0 = c ∧ lo ≤ e ∧
    e ≤ (xs.map fun x => min TX_MAX_GAS_LIMIT (grossBound (statusZero x.1) x.2)).sum ∧
    s + lo ≤ (xs.map fun x => grossBound (statusZero x.1) x.2).sum

/-- The bounds add because the new receipt contributes exactly the gas paid in this step. -/
private theorem fits_append {rs : List (TxType × Receipt fork)} {c e s p de ds : Nat}
    (prior : fits rs c e s) (r : TxType × Receipt fork) (hc : r.2.cumulativeGasUsed = c + p)
    -- Each row contributes its own execution bounds and state allowance.
    (step : let lo := lower r.1 (statusZero r) p
            let hi := grossBound (statusZero r) p
            lo ≤ de ∧ de ≤ min TX_MAX_GAS_LIMIT hi ∧ ds + lo ≤ hi) :
    fits (rs ++ [r]) (c + p) (e + de) (s + ds) := by
  obtain ⟨last, low, high, budget⟩ := prior
  obtain ⟨a, b, d⟩ := step
  unfold fits
  rw [rows_append, last, hc, Nat.add_sub_cancel_left]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  refine ⟨?_, Nat.add_le_add low a, Nat.add_le_add high b, ?_⟩
  · cases rs <;> simp [List.getLastD, hc]
  rw [Nat.add_add_add_comm]
  exact Nat.add_le_add budget d

/-- Each transaction in the body preserves the receipt gas bounds. -/
private theorem body_bounds_go (hg : .glamsterdam ≤ fork) {env : BlockEnvironment fork}
    {txs : List Transaction} {idx : Nat} {acc out : BodyOutput fork}
    (init : fits acc.receipts acc.cumulativeGasUsed acc.gas.execution acc.gas.state)
    (h : (txs.zipIdx idx).foldlM (fun before (tx, index) =>
      applyTransaction env index before tx) acc = .ok out) :
    fits out.receipts out.cumulativeGasUsed out.gas.execution out.gas.state := by
  induction txs generalizing idx acc with
  | nil =>
    cases h
    exact init
  | cons tx txs ih =>
    rw [List.zipIdx_cons, List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨next, step, rest⟩ := h
    refine ih (idx := idx + 1) ?_ rest
    obtain ⟨run, rfl⟩ := applyTransaction_steps step
    have status (c logs) : statusZero (tx.type, makeReceipt run.outcome c logs) =
        run.out.error.isSome := by
      rw [run.outcomeOk (Nat.le_trans (by decide) hg)]
      cases run.out.error <;> rfl
    dsimp only [ApplyTransactionRun.result, BlockGas.add]
    refine fits_append init _ rfl ?_
    simp only [status]
    exact regular_bounds hg run

/-- The body transactions preserve the receipt gas bounds from the initial empty output. -/
private theorem body_bounds (hg : .glamsterdam ≤ fork) {env : BlockEnvironment fork}
    {body : BodyState} {txs : List Transaction} {out : BodyOutput fork}
    (h : applyTransactions env body txs = .ok out) :
    fits out.receipts out.cumulativeGasUsed out.gas.execution out.gas.state :=
  body_bounds_go hg ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩ h

/-- From Glamsterdam, typed receipts bound both gas counters whose maximum the header records. -/
theorem blockGas_bounds_of_follows {chain : BlockChain} {checkSeal : Bool} {r : BlockRecord}
    -- The block uses separate execution and state counters.
    (hGlam : .glamsterdam ≤ r.fork)
    -- The transition and the retained record agree on the run of the block.
    (h : ChainView.Follows chain checkSeal r) :
    -- Pair each typed receipt with its paid gas delta.
    let rows := r.receipts.zip r.gasUsedList
    -- Only status zero signals failure.
    let failed (x : (TxType × Receipt r.fork) × Nat) : Bool :=
      decide (outcomeOf x.1.2.outcome = .inr false)
    -- A refund of at most one fifth can hide at most one quarter of the gas paid.
    let gross (x : (TxType × Receipt r.fork) × Nat) : Nat :=
      if failed x then x.2 else x.2 + x.2 / 4
    -- Set-code failures can keep authorization charges, unlike other failures.
    let eMin : Nat := (rows.map fun x =>
      if x.1.1 = .setCode then TX_BASE_COST + EXECUTION_PER_AUTH_BASE_COST
      else if failed x then x.2 else TX_BASE_COST).sum
    -- Cap execution separately for each transaction.
    let eMax : Nat := (rows.map fun x => min TX_MAX_GAS_LIMIT (gross x)).sum
    -- The gross gas budget covers both state gas and the execution floor.
    let budget : Nat := (rows.map fun x => gross x).sum
    -- All bounds concern one run of this block.
    ∃ b, runBody chain r.block = .ok b ∧
      -- Execution lies between the two receipt sums.
      eMin ≤ b.output.gas.execution ∧ b.output.gas.execution ≤ eMax ∧
      -- The state cost fits after reserving the lower bound.
      b.output.gas.state + eMin ≤ budget ∧
      -- The larger counter sets the header gas.
      max b.output.gas.execution b.output.gas.state = r.block.header.gasUsed := by
  obtain ⟨transition, b, hb, receipts, -⟩ := h
  obtain ⟨run, -⟩ := stateTransition_steps transition
  obtain rfl := Except.ok.inj (hb.symm.trans run.bodyOk)
  obtain ⟨_, -, applied, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨steps, output⟩ := applyBody_steps applied
  obtain ⟨-, low, high, budget⟩ := body_bounds hGlam steps.txsOk
  have checked := (of_outputChecks run.outputChecksOk).1
  refine ⟨run.body, run.bodyOk, ?_⟩
  dsimp only [BlockRecord.gasUsedList]
  rw [← receipts, output]
  rw [output] at checked
  exact ⟨low, high, budget, checked⟩

end EthLib.Execution.Rpc

