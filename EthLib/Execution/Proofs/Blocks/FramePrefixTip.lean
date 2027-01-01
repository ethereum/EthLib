module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameReservation
import EthLib.Execution.Proofs.Blocks.FrameFeeBalances
import EthLib.Execution.Proofs.Transactions.FrameExecution
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameStateGas
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: gas and coinbase tip bounds from a replayed validation prefix

A block builder may simulate the native validation prefix of a frame transaction before the body.

When that prefix sets a payer, an applied block keeps cumulative gas between two prefix bounds.

The coinbase balance then gains at least the implied priority tip, plus any payer refund.

[EIP-8141][eip-8141] specifies frame transaction gas accounting and settlement.

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e49404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#transaction-settlement
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State EthLib.Execution.Transactions

/-- At index `i`, the first `k` receipts charge `e` execution gas and at most `s` state gas. -/
private def PrefixHistory (k e s i : Nat) (xs : List FrameReceipt) : Prop :=
  xs.length = i ∧ k ≤ i ∧ ((xs.take k).map (·.gasUsed.execution)).sum = e ∧
    ((xs.take k).map (·.gasUsed.state)).sum ≤ s

/-- Appending later receipts preserves the recorded prefix gas history. -/
private theorem PrefixHistory.extend {k e s i j : Nat} {xs : List FrameReceipt}
    (h : PrefixHistory k e s i xs) (ys : List FrameReceipt) (len : i + ys.length = j) :
    PrefixHistory k e s j (xs ++ ys) := by
  obtain ⟨size, le, sums⟩ := h
  refine ⟨by rw [List.length_append, size, len], by omega, ?_⟩
  rw [List.take_append_of_le_length (show k ≤ xs.length by omega)]
  exact sums

/-- Applying refunds keeps prefix execution gas and only lowers prefix state gas. -/
private theorem mapIdx_take_sums (f : Nat → FrameReceipt → FrameReceipt)
    -- Each transformed receipt keeps execution gas and does not raise state gas.
    (hf : ∀ j r, (f j r).gasUsed.execution = r.gasUsed.execution ∧
      (f j r).gasUsed.state ≤ r.gasUsed.state)
    (k : Nat) (xs : List FrameReceipt) :
    -- The prefix execution sum is unchanged and the prefix state sum does not increase.
    (((xs.mapIdx f).take k).map (·.gasUsed.execution)).sum =
      ((xs.take k).map (·.gasUsed.execution)).sum ∧
    (((xs.mapIdx f).take k).map (·.gasUsed.state)).sum ≤
      ((xs.take k).map (·.gasUsed.state)).sum := by
  induction xs generalizing f k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.mapIdx_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      have h0 := hf 0 x
      have hr := ih (fun j => f (j + 1)) (fun j r => hf (j + 1) r) k
      exact ⟨by rw [h0.1, hr.1], Nat.add_le_add h0.2 hr.2⟩

/-- Applying refunds keeps prefix execution gas and only lowers prefix state gas. -/
private theorem PrefixHistory.refund {k e s i : Nat} {xs : List FrameReceipt}
    (h : PrefixHistory k e s i xs) (refunds : Std.ExtTreeMap Nat Nat) :
    PrefixHistory k e s i (applyRefunds xs refunds) := by
  obtain ⟨size, le, exec, state⟩ := h
  refine ⟨by simp [applyRefunds, size], le, ?_⟩
  have sums := mapIdx_take_sums
    (fun j r =>
      { r with gasUsed := { r.gasUsed with state := r.gasUsed.state - refunds.getD j 0 } })
    (fun _ _ => ⟨rfl, Nat.sub_le _ _⟩) k xs
  unfold applyRefunds
  exact ⟨sums.1.trans exec, Nat.le_trans sums.2 state⟩

/-- An open batch saves a history that already contains the measured receipts. -/
private def LoopHistories (k e s i : Nat) (loop : FrameLoop) : Prop :=
  PrefixHistory k e s i loop.run.receipts ∧ ∀ point, loop.batch = some point →
    point.first ≤ i ∧ PrefixHistory k e s point.first point.run.receipts

/-- Running further frames preserves the prefix gas history through batches and rollbacks. -/
private theorem runFrames_prefixHistory {fork : Fork} {be : BlockEnvironment fork}
    {env : FrameTxEnv} {gp k e s i : Nat} {pc : Address → Option Address} {fs : List Frame}
    {loop : FrameLoop} {fin : FrameRun} (h : runFrames fork be env gp pc fs i loop = .ok fin)
    (valid : LoopHistories k e s i loop) : PrefixHistory k e s (i + fs.length) fin.receipts := by
  induction fs generalizing i loop with
  | nil => cases h; exact valid.1
  | cons f fs ih =>
    rw [List.length_cons, show i + (fs.length + 1) = i + 1 + fs.length by omega]
    rw [runFrames] at h
    have opened : LoopHistories k e s i
        (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
          { loop with batch := some { first := i, run := loop.run } } else loop) := by
      split
      · refine ⟨valid.1, fun point hp => ?_⟩
        cases hp
        exact ⟨Nat.le_refl _, valid.1⟩
      · exact valid
    generalize (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some { first := i, run := loop.run } } else loop) = l at h opened
    have carry : ∀ point, l.batch = some point → point.first ≤ i + 1 ∧
        PrefixHistory k e s point.first point.run.receipts :=
      fun p hp => ⟨Nat.le_succ_of_le (opened.2 p hp).1, (opened.2 p hp).2⟩
    by_cases skip : l.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true skip)] at h
      refine ih h ?_
      have next := opened.1.extend [skippedReceipt] (j := i + 1) rfl
      split
      · exact ⟨next, carry⟩
      · exact ⟨next, fun _ hp => nomatch hp⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false skip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have keep := executeFrame_run_receipts (mapError_ok_iff.mp hout)
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 jp2 at h
    have next : PrefixHistory k e s (i + 1) r2.receipts := by
      change PrefixHistory k e s (i + 1) (applyRefunds r1.receipts r1.st.refunds ++ [receipt])
      rw [show r1.receipts = l.run.receipts from keep]
      exact (opened.1.refund _).extend _ rfl
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    refine ih h ?_
    dsimp only [l2, l1, rr, ends]
    cases hp : l.batch with
    | none =>
      dsimp only
      exact ⟨next, fun _ h => nomatch h⟩
    | some point =>
      dsimp only
      obtain ⟨le, saved⟩ := carry point hp
      -- Rollback restores the saved charges and appends only later, unrolled receipts.
      have back : PrefixHistory k e s (i + 1) (r2.rollback point).receipts := by
        refine saved.extend ((r2.receipts.drop point.first).map FrameReceipt.unrolled) ?_
        rw [List.length_map, List.length_drop, next.1, Nat.add_sub_of_le le]
      by_cases hfail : receipt.status = .failure
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfail)]
        by_cases hends : (some point).isSome = true ∧ (!f.flags.atomicBatch) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hends)]
          exact ⟨back, fun _ he => nomatch he⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hends)]
          exact ⟨back, fun _ h1 => carry _ (hp.trans h1)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfail)]
        by_cases hends : (some point).isSome = true ∧ (!f.flags.atomicBatch) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hends)]
          exact ⟨next, fun _ he => nomatch he⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hends)]
          exact ⟨next, fun _ h1 => carry _ (hp.trans h1)⟩

/-- Pointwise receipt gas limits bound the sum of execution and state gas used. -/
private theorem sums_le_limits {xs : List FrameReceipt} {fs : List Frame}
    (h : List.Forall₂ (fun r : FrameReceipt => fun f : Frame =>
      r.gasUsed.execution ≤ f.limits.execution.toNat ∧ r.gasUsed.state ≤ f.limits.state.toNat)
      xs fs) :
    (xs.map (·.gasUsed.execution)).sum ≤ (fs.map (·.limits.execution.toNat)).sum ∧
    (xs.map (·.gasUsed.state)).sum ≤ (fs.map (·.limits.state.toNat)).sum := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons pair _ ih => exact ⟨Nat.add_le_add pair.1 ih.1, Nat.add_le_add pair.2 ih.2⟩

/-- The refund cap uses the gas before subtracting state gas, not execution gas alone. -/
private theorem charged_bounds {a : FrameSettlement} {limit floor unused refund e hi : Nat}
    (settled : a = settleFrameGas limit floor unused refund a.stateGas)
    (low : e ≤ a.executionGas) (high : a.executionGas + a.stateGas ≤ hi) :
    max floor (e - e / 5) ≤ a.gasUsed ∧ a.gasUsed ≤ hi := by
  have exec := congrArg FrameSettlement.executionGas settled
  have gas := congrArg FrameSettlement.gasUsed settled
  simp only [settleFrameGas] at exec gas
  omega

/-- Shared derivation of cumulative gas bounds and coinbase tip bound from a validation prefix. -/
private theorem applyFrameTransaction_prefix_facts {fork : Fork} {sim env : BlockEnvironment fork}
    {used : BlockGas} {before after : BodyOutput fork} {tx : FrameTransaction} {i : Nat}
    {o : BodyOverrides} {q : FrameIncluded fork} {pre rest : List Frame} {r : FrameRun}
    {p : Address} {pc : Address → Option Address}
    -- The simulation passes inclusion on the initial block state.
    (hinc : checkFrameInclusion sim.chainId sim used (.ofBlock before.block) tx = .ok q)
    -- Both environments share verifiers and coinbase.
    (hver : sim.verifiers = env.verifiers) (hcb : sim.coinbase = env.coinbase)
    -- The simulated frames form a prefix of the transaction frames.
    (frames : tx.frames = pre ++ rest)
    -- Both precompile maps select native validation or protocol proofs on the prefix.
    (shape : ∀ f ∈ pre, NativeValidationFrame fork (q.env tx) pc o.precompiles q.state f)
    -- The simulation runs only the prefix frames.
    (prefixRun : runFrames fork sim (q.env tx) q.fees.gasPrice pc pre 0
      (.start tx q.state) = .ok r)
    -- The prefix records a payer.
    (paid : r.st.payer = some p)
    -- The actual block applies the entire transaction.
    (applied : applyFrameTransaction (N := Except BlockError) env i before tx o = .ok after) :
    -- Cumulative gas lies within the prefix bounds and the coinbase gains at least the tip.
    let v := q.validation.intrinsic
    let e := v.execution + (r.receipts.map (·.gasUsed.execution)).sum
    let lo := max v.calldataFloor (e - e / 5)
    let hi := max v.calldataFloor (e + (rest.map (·.limits.execution.toNat)).sum) +
      (r.receipts.map (·.gasUsed.state)).sum + (rest.map (·.limits.state.toNat)).sum
    let tip := min (tx.fees.maxPriorityFeePerGas * lo)
      (tx.fees.maxFee - requiredMaxFee tx hi (baseFeeOf env) (blobGasPriceOf env))
    let g := after.cumulativeGasUsed - before.cumulativeGasUsed
    lo ≤ g ∧ g ≤ hi ∧ ∃ (a : FrameIncluded fork) (fin : FrameRun),
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok a ∧
      runFrames fork env (a.env tx) a.fees.gasPrice o.precompiles tx.frames 0
        (.start tx a.state) = .ok fin ∧
      let d := frameDisbursement tx a.fees.maxCost g (baseFeeOf env) (blobGasPriceOf env)
      (fin.state.getAccount env.coinbase).balance.toNat +
        (if fin.st.payer = some env.coinbase then d.payerRefund else 0) + tip ≤
        ((TransactionState.ofBlock after.block).getAccount env.coinbase).balance.toNat := by
  intro v e lo hi tip g
  obtain ⟨a, out, ha, process, -, -, cumulative, -⟩ := applyFrameTransaction_eq_ok applied
  obtain ⟨b, fin, payer, hb, run, hpayer, balances⟩ := applyFrameTransaction_feeBalances applied
  have same : b = a := Except.ok.inj (hb.symm.trans ha)
  subst b
  have check := (checkFrameInclusion_ok ha).1
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hinc).1
  have hv : a.validation = q.validation :=
    Except.ok.inj ((validateFrameTransaction_of_check check).symm.trans valid)
  have nb : ∀ f ∈ pre, f.flags.atomicBatch = false := by
    intro f hf
    have mem : f ∈ tx.frames := frames.symm ▸ List.mem_append_left rest hf
    rcases shape f hf with proof | verify
    · rw [((validateFrameTransaction_proofFrames valid).2 f mem proof.1).2.2.1]
      rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
      apply Bool.eq_false_iff.mpr
      intro batched
      obtain ⟨_, ne, -⟩ := (validateFrameTransaction_batchesAndApprovals valid j hj).1 batched
      exact ne verify.1
  -- Only the escrow changes in the frame environment; inclusion records the same sender read.
  have actual : runFrames fork env { q.env tx with maxCost := a.fees.maxCost } a.fees.gasPrice
      o.precompiles tx.frames 0 (.start tx q.state) = .ok fin := by
    have he : { q.env tx with maxCost := a.fees.maxCost } = a.env tx := by
      simp only [FrameIncluded.env, hv]
    rw [he, checkFrameInclusion_state hinc, ← checkFrameInclusion_state ha]
    exact run
  have enough : a.fees.maxCost ≤ (q.state.getAccount p).balance.toNat := by
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨_, -, -, failed⟩ := runFrames_escrow_replay_of_lt (env := q.env tx) frames nb
      hver hcb a.fees.gasPrice o.precompiles shape prefixRun paid short
    cases failed.symm.trans actual
  obtain ⟨mid, -, splitRun, -, sameReceipts, -⟩ := runFrames_escrow_replay_of_le
    (env := q.env tx) frames nb hver hcb a.fees.gasPrice o.precompiles shape prefixRun paid enough
  have tail := splitRun.symm.trans actual
  -- Count the receipts from zero, then protect them through every batch in the remaining run.
  have len := (runFrames_prefixHistory (k := 0) (e := 0) (s := 0) prefixRun
    ⟨⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _⟩, fun _ h => nomatch h⟩).1
  rw [Nat.zero_add] at len
  have start : PrefixHistory pre.length (r.receipts.map (·.gasUsed.execution)).sum
      (r.receipts.map (·.gasUsed.state)).sum pre.length mid.receipts := by
    rw [sameReceipts, ← len]
    simp [PrefixHistory]
  have kept := runFrames_prefixHistory tail ⟨start, fun _ h => nomatch h⟩
  have receipts : out.receipts = fin.receipts := by
    unfold processFrameTransaction at process
    obtain ⟨last, ok, process⟩ := bind_ok_iff.mp process
    have eq : last = fin := Except.ok.inj (ok.symm.trans run)
    subst last
    rw [hpayer] at process
    obtain ⟨_, -, process⟩ := bind_ok_iff.mp process
    obtain ⟨_, -, process⟩ := bind_ok_iff.mp process
    cases process
    rfl
  have caps := List.forall₂_drop pre.length (processFrameTransaction_receipts_le_limits process)
  change List.Forall₂ _ _ (tx.frames.drop pre.length) at caps
  rw [receipts, frames, List.drop_left] at caps
  obtain ⟨execLe, stateLe⟩ := sums_le_limits caps
  have charged : g = out.settlement.gasUsed := by
    dsimp only [g]
    rw [cumulative, Nat.add_sub_cancel_left]
  have bounds : lo ≤ g ∧ g ≤ hi := by
    have exec := processFrameTransaction_executionGas (env := a.env tx) check rfl process
    have state := processFrameTransaction_stateGas process
    obtain ⟨unused, refund, settled⟩ := processFrameTransaction_settlement process
    rw [hv] at settled exec
    rw [receipts, ← List.take_append_drop pre.length fin.receipts, List.map_append,
      List.sum_append, kept.2.2.1] at exec
    rw [receipts, ← List.take_append_drop pre.length fin.receipts, List.map_append,
      List.sum_append] at state
    have headLe := kept.2.2.2
    rw [charged]
    apply charged_bounds (e := e) settled
    · dsimp only [e, v]; omega
    · dsimp only [hi, e, v]; omega
  refine ⟨bounds.1, bounds.2, a, fin, ha, run, ?_⟩
  have cap : g ≤ a.validation.maxGas := by
    rw [charged, checkFrameTransaction_maxGas check]
    exact EthLib.Execution.Transactions.processFrameTransaction_gasUsed_le process
  -- Use the signed budget for the tip only, leaving the actual payer refund unchanged.
  dsimp only
  rw [balances env.coinbase, hpayer]
  simp only [Option.some.injEq, ite_true]
  apply Nat.add_le_add_left
  rw [frameDisbursement_priorityFee_maxFee (checkFrameInclusion_frameFees ha) cap]
  have bid := Nat.mul_le_mul_left tx.fees.maxPriorityFeePerGas bounds.1
  have burn := Nat.mul_le_mul_right (baseFeeOf env) bounds.2
  dsimp only [tip, frameDisbursement, requiredMaxFee]
  omega

/-- A simulated validation prefix that sets a payer bounds the gas used by a frame transaction. -/
theorem applyFrameTransaction_gasUsed_bounds_of_prefix {fork : Fork}
    {sim env : BlockEnvironment fork} {used : BlockGas} {before after : BodyOutput fork}
    {tx : FrameTransaction} {i : Nat} {o : BodyOverrides} {q : FrameIncluded fork}
    {pre rest : List Frame} {r : FrameRun} {p : Address} {pc : Address → Option Address}
    -- The simulation passes inclusion on the same initial block state.
    (hinc : checkFrameInclusion sim.chainId sim used (.ofBlock before.block) tx = .ok q)
    -- The two environments share verifiers and coinbase, though base fees may differ.
    (hver : sim.verifiers = env.verifiers) (hcb : sim.coinbase = env.coinbase)
    -- The simulated frames form a prefix of the transaction frames.
    (frames : tx.frames = pre ++ rest)
    -- Both precompile maps select native validation or protocol proofs on the prefix.
    (shape : ∀ f ∈ pre, NativeValidationFrame fork (q.env tx) pc o.precompiles q.state f)
    -- The simulation runs only the prefix frames.
    (prefixRun : runFrames fork sim (q.env tx) q.fees.gasPrice pc pre 0
      (.start tx q.state) = .ok r)
    -- The prefix records a payer.
    (paid : r.st.payer = some p)
    -- The actual block applies the entire transaction.
    (applied : applyFrameTransaction (N := Except BlockError) env i before tx o = .ok after) :
    -- The cumulative gas added lies between the prefix floor and the remaining-limits ceiling.
    let v := q.validation.intrinsic
    let e := v.execution + (r.receipts.map (·.gasUsed.execution)).sum
    max v.calldataFloor (e - e / 5) ≤ after.cumulativeGasUsed - before.cumulativeGasUsed ∧
      after.cumulativeGasUsed - before.cumulativeGasUsed ≤
        max v.calldataFloor (e + (rest.map (·.limits.execution.toNat)).sum) +
          (r.receipts.map (·.gasUsed.state)).sum + (rest.map (·.limits.state.toNat)).sum := by
  obtain ⟨lo, hi, _⟩ := applyFrameTransaction_prefix_facts hinc hver hcb frames shape prefixRun
    paid applied
  exact ⟨lo, hi⟩

/-- A simulated validation prefix that sets a payer lower-bounds the settled coinbase tip. -/
theorem applyFrameTransaction_coinbase_balance_ge_of_prefix {fork : Fork}
    {sim env : BlockEnvironment fork} {used : BlockGas} {before after : BodyOutput fork}
    {tx : FrameTransaction} {i : Nat} {o : BodyOverrides} {q : FrameIncluded fork}
    {pre rest : List Frame} {r : FrameRun} {p : Address} {pc : Address → Option Address}
    -- The simulation passes inclusion on the same initial block state.
    (hinc : checkFrameInclusion sim.chainId sim used (.ofBlock before.block) tx = .ok q)
    -- The two environments share verifiers and coinbase, though base fees may differ.
    (hver : sim.verifiers = env.verifiers) (hcb : sim.coinbase = env.coinbase)
    -- The simulated frames form a prefix of the transaction frames.
    (frames : tx.frames = pre ++ rest)
    -- Both precompile maps select native validation or protocol proofs on the prefix.
    (shape : ∀ f ∈ pre, NativeValidationFrame fork (q.env tx) pc o.precompiles q.state f)
    -- The simulation runs only the prefix frames.
    (prefixRun : runFrames fork sim (q.env tx) q.fees.gasPrice pc pre 0
      (.start tx q.state) = .ok r)
    -- The prefix records a payer.
    (paid : r.st.payer = some p)
    -- The actual block applies the entire transaction.
    (applied : applyFrameTransaction (N := Except BlockError) env i before tx o = .ok after) :
    -- The actual inclusion and full frame run exist, and settlement adds at least the prefix tip.
    ∃ (a : FrameIncluded fork) (fin : FrameRun),
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok a ∧
      runFrames fork env (a.env tx) a.fees.gasPrice o.precompiles tx.frames 0
        (.start tx a.state) = .ok fin ∧
      let v := q.validation.intrinsic
      let e := v.execution + (r.receipts.map (·.gasUsed.execution)).sum
      let lo := max v.calldataFloor (e - e / 5)
      let hi := max v.calldataFloor (e + (rest.map (·.limits.execution.toNat)).sum) +
        (r.receipts.map (·.gasUsed.state)).sum + (rest.map (·.limits.state.toNat)).sum
      let tip := min (tx.fees.maxPriorityFeePerGas * lo)
        (tx.fees.maxFee - requiredMaxFee tx hi (baseFeeOf env) (blobGasPriceOf env))
      let g := after.cumulativeGasUsed - before.cumulativeGasUsed
      let d := frameDisbursement tx a.fees.maxCost g (baseFeeOf env) (blobGasPriceOf env)
      (fin.state.getAccount env.coinbase).balance.toNat +
        (if fin.st.payer = some env.coinbase then d.payerRefund else 0) + tip ≤
        ((TransactionState.ofBlock after.block).getAccount env.coinbase).balance.toNat := by
  obtain ⟨_, _, rest⟩ := applyFrameTransaction_prefix_facts hinc hver hcb frames shape prefixRun
    paid applied
  exact rest

end EthLib.Execution.Blocks
