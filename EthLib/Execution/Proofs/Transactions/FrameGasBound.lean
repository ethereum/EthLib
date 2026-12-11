module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: a frame transaction never pays for more than its maximum gas

Each frame receipt stays within the execution and state gas limits of its frame.

With the intrinsic gas and the calldata floor, the receipts give the settled execution gas.

The gas that the payer pays for is at most the inclusion anchor of the transaction.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## The settlement -/

/-- The gas that the payer pays for is at most the anchor, or the floor plus the state gas. -/
theorem settleFrameGas_gasUsed_le_max
    (standardGasLimit calldataFloor unused refund stateGas : Nat) :
    (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).gasUsed ≤
      max standardGasLimit (calldataFloor + stateGas) := by
  unfold settleFrameGas
  dsimp only
  omega

/-! ## The receipts -/

/-- Each receipt stays within the execution limit of its frame and within a given state bound. -/
private def Capped (bound : Frame → Nat) (receipts : List FrameReceipt) (frames : List Frame) :
    Prop :=
  List.Forall₂ (fun r f => r.gasUsed.execution ≤ f.limits.execution.toNat ∧
    r.gasUsed.state ≤ bound f) receipts frames

variable {bound : Frame → Nat}

/-- Skipped receipts are capped by any frames, since they use no gas. -/
private theorem skipped_capped : ∀ frames : List Frame,
    Capped bound (frames.map fun _ => skippedReceipt) frames
  | [] => .nil
  | _ :: frames => .cons ⟨Nat.zero_le _, Nat.zero_le _⟩ (skipped_capped frames)

/-- Capped receipts followed by capped receipts are capped by the frames in order. -/
private theorem Capped.append {r₁ r₂ : List FrameReceipt} {f₁ f₂ : List Frame}
    (h₁ : Capped bound r₁ f₁) (h₂ : Capped bound r₂ f₂) : Capped bound (r₁ ++ r₂) (f₁ ++ f₂) :=
  List.rel_append h₁ h₂

/-- Taking the refills off the receipts keeps them capped. -/
private theorem Capped.applyRefunds {receipts : List FrameReceipt} {frames : List Frame}
    (h : Capped bound receipts frames) (refunds : Std.ExtTreeMap Nat Nat) :
    Capped bound (Transactions.applyRefunds receipts refunds) frames := by
  unfold Capped at h ⊢
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simp [Transactions.applyRefunds, h.1], fun i h1 h2 => ?_⟩
  have hi := h.2 i (by simpa [Transactions.applyRefunds] using h1) h2
  simp only [List.get_eq_getElem] at hi ⊢
  simp only [Transactions.applyRefunds, List.getElem_mapIdx]
  exact ⟨hi.1, Nat.le_trans (Nat.sub_le _ _) hi.2⟩

/-- An unrolled receipt keeps its execution gas and clears its state gas. -/
private theorem Capped.unrolled {receipts : List FrameReceipt} {frames : List Frame}
    (h : Capped bound receipts frames) :
    Capped bound (receipts.map FrameReceipt.unrolled) frames := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons ⟨hr.1, Nat.zero_le _⟩ ih

/-- A rollback to a capped point, from capped receipts, keeps them capped. -/
private theorem Capped.rollback {run : FrameRun} {point : FrameCheckpoint} {all : List Frame}
    {n : Nat} (h : Capped bound run.receipts (all.take n)) (hp : Capped bound point.run.receipts
      (all.take point.first)) (hle : point.first ≤ n) :
    Capped bound (run.rollback point).receipts (all.take n) := by
  have split := List.take_append_drop point.first (all.take n)
  rw [List.take_take, Nat.min_eq_left hle] at split
  rw [← split]
  have tail : Capped bound (run.receipts.drop point.first) ((all.take n).drop point.first) :=
    List.forall₂_drop _ h
  exact hp.append tail.unrolled

/-- The receipts of the loop state and of each point it can roll back to are capped.

The loop runs the frame at `index` of `all` next. -/
private def LoopCapped (bound : Frame → Nat) (all : List Frame) (index : Nat) (loop : FrameLoop) :
    Prop :=
  Capped bound loop.run.receipts (all.take index) ∧
    (∀ point, loop.batch = some point → point.first ≤ index ∧
      Capped bound point.run.receipts (all.take point.first)) ∧
    (∀ point, loop.prefixEnd = some point → point.first ≤ index ∧
      Capped bound point.run.receipts (all.take point.first))

/-- A skipped frame keeps the receipts of the loop capped. -/
private theorem LoopCapped.skip {all : List Frame} {index : Nat} {loop : FrameLoop}
    (valid : LoopCapped bound all index loop) (batched : Bool) {run : FrameRun}
    (hrun : Capped bound run.receipts (all.take (index + 1))) :
    LoopCapped bound all (index + 1) (if batched = true then { loop with run } else
      { loop with run, batch := none, skip := false }) := by
  split
  · exact ⟨hrun, fun p hp => ⟨Nat.le_succ_of_le (valid.2.1 p hp).1, (valid.2.1 p hp).2⟩,
      fun p hp => ⟨Nat.le_succ_of_le (valid.2.2 p hp).1, (valid.2.2 p hp).2⟩⟩
  · exact ⟨hrun, (fun _ hp => nomatch hp),
      fun p hp => ⟨Nat.le_succ_of_le (valid.2.2 p hp).1, (valid.2.2 p hp).2⟩⟩

/-- The loop after a frame, whose receipts are capped, keeps the receipts of the loop capped. -/
private theorem LoopCapped.after {all : List Frame} {index : Nat} {loop : FrameLoop}
    (valid : LoopCapped bound all index loop) {run : FrameRun}
    (hrun : Capped bound run.receipts (all.take (index + 1))) (failed ends : Prop)
    [Decidable failed] [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    LoopCapped bound all (index + 1) (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
      { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2) := by
  intro l1 l2
  have pre : ∀ p, l1.prefixEnd = some p → p.first ≤ index + 1 ∧
      Capped bound p.run.receipts (all.take p.first) :=
    fun p hp => ⟨Nat.le_succ_of_le (valid.2.2 p hp).1, (valid.2.2 p hp).2⟩
  have w2 : LoopCapped bound all (index + 1) l2 := by
    dsimp only [l2, l1]
    split
    · rename_i point hpoint
      have hb := valid.2.1 point hpoint
      have back := Capped.rollback (run := run) hrun hb.2 (Nat.le_succ_of_le hb.1)
      have bat : ∀ p, loop.batch = some p → p.first ≤ index + 1 ∧
          Capped bound p.run.receipts (all.take p.first) :=
        fun p hp => ⟨Nat.le_succ_of_le (valid.2.1 p hp).1, (valid.2.1 p hp).2⟩
      split
      · split
        · exact ⟨back, (fun _ hp => nomatch hp), pre⟩
        · exact ⟨back, bat, pre⟩
      · split
        · exact ⟨hrun, (fun _ hp => nomatch hp), pre⟩
        · exact ⟨hrun, bat, pre⟩
    · rename_i hnone
      exact ⟨hrun, fun _ hp => by simp [hnone] at hp, pre⟩
  split
  · refine ⟨w2.1, w2.2.1, fun p hp => ?_⟩
    cases hp
    exact ⟨Nat.le_refl _, w2.1⟩
  · exact w2

/-- One frame keeps the receipts so far, and its receipt is within both gas limits. -/
private theorem executeFrame_receipt {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.run.receipts = run.receipts ∧
      outcome.receipt.gasUsed.execution ≤ frame.limits.execution.toNat ∧
      outcome.receipt.gasUsed.state ≤ frame.limits.state.toNat := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  -- A proof frame keeps the receipts, uses its whole execution limit and no state gas.
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
  -- A target access above the limit fails the frame, which uses its whole execution limit.
  split at h
  · cases h
    exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
  rename_i haccess
  have ha := Nat.le_of_not_gt haccess
  -- A VERIFY frame without code runs the default code: it is charged the access, or halts.
  split at h
  · split at h
    · cases h
      exact ⟨rfl, ha, Nat.sub_le _ _⟩
    · cases h
      exact ⟨rfl, ha, Nat.zero_le _⟩
    · cases h
      exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
    · cases h
  split at h
  · cases h
    exact ⟨rfl, ha, Nat.zero_le _⟩
  -- The entry charges of the call either halt the frame or let its code run.
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
  · obtain ⟨⟨evm, used⟩, -, h⟩ := bind_ok_iff.mp h
    split at h
    · split at h
      -- The set-delegate operation rolls back, or charges both pools from what is left.
      · split at h
        · cases h
          exact ⟨rfl, Nat.sub_le _ _, Nat.zero_le _⟩
        · cases h
          exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
        · cases h
        · cases h
          exact ⟨rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
      · cases h
        exact ⟨rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
    · cases h
      exact ⟨rfl, Nat.sub_le _ _, Nat.zero_le _⟩

/-- The frames from any index on leave receipts capped by all the frames.

It needs each frame to leave a receipt within the bound of the frame. -/
private theorem runFrames_capped {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address}
    (hframe : ∀ index frame run outcome,
      executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome →
        outcome.receipt.gasUsed.state ≤ bound frame)
    (all : List Frame) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      all.drop index = frames → LoopCapped bound all index loop → Capped bound run.receipts all
  | [], index, loop, run, h, hd, valid => by
    cases h
    rw [← List.take_of_length_le (List.drop_eq_nil_iff.mp hd)]
    exact valid.1
  | frame :: rest, index, loop, run, h, hd, valid => by
    have hget : all[index]? = some frame := by rw [← List.head?_drop, hd]; rfl
    have hrest : all.drop (index + 1) = rest := by rw [← List.tail_drop, hd]; rfl
    have htake : all.take (index + 1) = all.take index ++ [frame] := by
      rw [List.take_add_one, hget]; rfl
    rw [runFrames] at h
    have v1 : LoopCapped bound all index
        (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
          { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · refine ⟨valid.1, fun point hp => ?_, valid.2.2⟩
        cases hp
        exact ⟨Nat.le_refl _, valid.1⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs, and its receipt has no state gas.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      refine runFrames_capped hframe all rest (index + 1) _ run h hrest (v1.skip _ ?_)
      rw [htake]
      exact v1.1.append (skipped_capped [frame])
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have hframeOk := mapError_ok_iff.mp hout
    have ⟨hkeep, hexecution, _⟩ := executeFrame_receipt hframeOk
    have hcap := hframe _ _ _ _ hframeOk
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 jp3 at h
    -- The refills lower the receipts so far, and the receipt of the frame is within its limits.
    have hr2 : Capped bound r2.receipts (all.take (index + 1)) := by
      rw [htake]
      refine Capped.append ?_ (.cons ⟨hexecution, hcap⟩ .nil)
      rw [show r1.receipts = loop.run.receipts from hkeep]
      exact v1.1.applyRefunds _
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    -- A failed `ASSERT` frame rolls back to the end of the validation prefix.
    · cases h
      rw [← List.take_append_drop (index + 1) all, hrest]
      refine Capped.append ?_ (skipped_capped rest)
      · dsimp only [rr]
        split
        · rename_i point hpoint
          have hp := v1.2.2 point hpoint
          exact Capped.rollback hr2 hp.2 (Nat.le_succ_of_le hp.1)
        · exact hr2
    exact runFrames_capped hframe all rest (index + 1) l3 run h hrest (v1.after hr2 _ _)

/-- The state gas of capped receipts is at most the state gas limits of the frames. -/
private theorem Capped.sum_le {receipts : List FrameReceipt} {frames : List Frame}
    (h : Capped bound receipts frames) :
    (receipts.map (·.gasUsed.state)).sum ≤ (frames.map bound).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hr _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := hr.2
    omega

/-- The execution gas of the receipts is at most the sum of the execution limits of the frames. -/
private theorem Capped.executionSum_le {receipts : List FrameReceipt} {frames : List Frame}
    (h : Capped bound receipts frames) :
    (receipts.map (·.gasUsed.execution)).sum ≤ (frames.map (·.limits.execution.toNat)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hr _ ih => exact Nat.add_le_add hr.1 ih

/-! ## The transaction -/

variable {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
  {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
  {precompiles : Address → Option Address} {out : FrameTxOutput}

/-- The state gas of the receipts of a frame transaction is at most the sum of a bound per frame.

It needs each run of a frame to leave a receipt within the bound of the frame. -/
theorem processFrameTransaction_stateGas_le_sum
    (hframe : ∀ index frame run outcome,
      executeFrame fork blockEnv env fees.gasPrice precompiles index frame run = .ok outcome →
        outcome.receipt.gasUsed.state ≤ bound frame)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    (out.receipts.map (·.gasUsed.state)).sum ≤ (env.tx.frames.map bound).sum := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have hcap := runFrames_capped hframe env.tx.frames _ 0 _ run hrun rfl
    ⟨.nil, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  split at h
  · obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact hcap.sum_le
  · cases h

/-- The state gas of the receipts of a frame transaction is at most its state gas limits. -/
theorem processFrameTransaction_stateGas_le
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    (out.receipts.map (·.gasUsed.state)).sum ≤ stateLimits env.tx :=
  processFrameTransaction_stateGas_le_sum (bound := (·.limits.state.toNat))
    (fun _ _ _ _ h => (executeFrame_receipt h).2.2) h

/-- The state gas that a frame transaction settles is the state gas of its receipts. -/
theorem processFrameTransaction_stateGas
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.settlement.stateGas = (out.receipts.map (·.gasUsed.state)).sum := by
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl
  · cases h

/-- A frame transaction settles its anchor and floor, for some unused gas and refund. -/
theorem processFrameTransaction_settlement
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    ∃ unused refund, out.settlement = settleFrameGas env.standardGasLimit
      validation.intrinsic.calldataFloor unused refund out.settlement.stateGas := by
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨_, _, rfl⟩
  · cases h

/-- The settled gas used is never below the call data floor. -/
theorem calldataFloor_le_settleFrameGas_gasUsed
    (standardGasLimit calldataFloor unused refund stateGas : Nat) :
    calldataFloor ≤
      (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).gasUsed := by
  unfold settleFrameGas
  dsimp only
  omega

/-- A frame transaction that runs uses at least the floor of its validation. -/
theorem processFrameTransaction_calldataFloor_le_gasUsed
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    validation.intrinsic.calldataFloor ≤ out.settlement.gasUsed := by
  obtain ⟨unused, refund, hs⟩ := processFrameTransaction_settlement h
  rw [hs]
  exact calldataFloor_le_settleFrameGas_gasUsed _ _ _ _ _

/-- The gas that the payer pays for is at most the anchor, or the floor plus the state limits. -/
theorem processFrameTransaction_gasUsed_le
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.settlement.gasUsed ≤
      max env.standardGasLimit (validation.intrinsic.calldataFloor + stateLimits env.tx) := by
  have hle := processFrameTransaction_stateGas_le h
  have heq := processFrameTransaction_stateGas h
  obtain ⟨unused, refund, hs⟩ := processFrameTransaction_settlement h
  have hb := settleFrameGas_gasUsed_le_max env.standardGasLimit validation.intrinsic.calldataFloor
    unused refund out.settlement.stateGas
  rw [← hs] at hb
  omega

/-- A frame transaction that passes its checks passes its static rules, with the same validation. -/
theorem validateFrameTransaction_of_check {chainId : UInt64} {tx : FrameTransaction}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validateFrameTransaction fork tx = .ok validation := by
  unfold checkFrameTransaction at h
  split at h
  · exact mapError_ok_iff.mp h
  · cases h

/-- The settlement anchor is the intrinsic gas plus all the gas limits of the frames. -/
theorem checkFrameTransaction_standardGasLimit {chainId : UInt64} {tx : FrameTransaction}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validation.standardGasLimit =
      validation.intrinsic.execution + executionLimits tx + stateLimits tx := by
  unfold checkFrameTransaction at h
  split at h
  · exact (validateFrameTransaction_ok (mapError_ok_iff.mp h)).2.2.2.2.2.2.2.2.2.2.1
  · cases h

/-- The unused gas and the gas of the receipts add up to the gas limits of the frames. -/
private theorem Capped.unused_eq {receipts : List FrameReceipt} {frames : List Frame}
    (h : Capped (·.limits.state.toNat) receipts frames) :
    ((frames.zip receipts).map fun p =>
      (p.1.limits.execution.toNat - p.2.gasUsed.execution) +
        (p.1.limits.state.toNat - p.2.gasUsed.state)).sum +
      (receipts.map (·.gasUsed.execution)).sum +
      (receipts.map (·.gasUsed.state)).sum =
      (frames.map (·.limits.execution.toNat)).sum +
      (frames.map (·.limits.state.toNat)).sum := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    have he := hr.1
    have hs := hr.2
    dsimp only at hs
    omega

/-- A frame transaction returns one receipt per frame, within the limits of that frame. -/
theorem processFrameTransaction_receipts_le_limits
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    List.Forall₂ (fun r : FrameReceipt => fun f : Frame =>
      r.gasUsed.execution ≤ f.limits.execution.toNat ∧
        r.gasUsed.state ≤ f.limits.state.toNat) out.receipts env.tx.frames := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have hcap := runFrames_capped (bound := (·.limits.state.toNat))
    (fun _ _ _ _ h => (executeFrame_receipt h).2.2) env.tx.frames _ 0 _ run hrun rfl
    ⟨.nil, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  -- The transaction returns the receipts of its frame loop.
  cases hp : run.st.payer with
  | none => rw [hp] at h; cases h
  | some payer =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact hcap

/-- The settled execution gas is the intrinsic gas and that of the receipts, held to the floor.

It needs the transaction to pass its checks, and its anchor to be that of its static rules. -/
theorem processFrameTransaction_executionGas
    {chainId : UInt64}
    (hCheck : checkFrameTransaction fork chainId env.tx = .ok validation)
    (hAnchor : env.standardGasLimit = validation.standardGasLimit)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.settlement.executionGas =
      max (validation.intrinsic.execution + (out.receipts.map (·.gasUsed.execution)).sum)
        validation.intrinsic.calldataFloor := by
  have hStd := checkFrameTransaction_standardGasLimit hCheck
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have hcap := runFrames_capped (bound := (·.limits.state.toNat))
    (fun _ _ _ _ h => (executeFrame_receipt h).2.2) env.tx.frames _ 0 _ run hrun rfl
    ⟨.nil, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  -- The unused gas and the gas of the receipts add up to the gas limits of the frames.
  have hUnused := hcap.unused_eq
  cases hp : run.st.payer with
  | none => rw [hp] at h; cases h
  | some payer =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    simp only [settleFrameGas]
    unfold executionLimits stateLimits at hStd
    congr 1
    omega

/-- The execution gas that a frame transaction settles is at most its execution reservation.

That reservation is the intrinsic gas plus the execution gas limits, held to the floor.

It needs the anchor of the transaction to be that of its static rules. -/
theorem processFrameTransaction_executionGas_le {chainId : UInt64}
    (hCheck : checkFrameTransaction fork chainId env.tx = .ok validation)
    (hAnchor : env.standardGasLimit = validation.standardGasLimit)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    out.settlement.executionGas ≤
      max (validation.intrinsic.execution + executionLimits env.tx)
        validation.intrinsic.calldataFloor := by
  have hc : Capped (·.limits.state.toNat) out.receipts env.tx.frames :=
    processFrameTransaction_receipts_le_limits h
  rw [processFrameTransaction_executionGas hCheck hAnchor h]
  have hle := hc.executionSum_le
  unfold executionLimits
  omega

/-! ## The checks -/

/-- The inclusion anchor is the larger of two bounds.

They are the settlement anchor, and the floor plus the state gas limits. -/
theorem checkFrameTransaction_maxGas {chainId : UInt64} {tx : FrameTransaction}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validation.maxGas =
      max validation.standardGasLimit (validation.intrinsic.calldataFloor + stateLimits tx) := by
  exact (validateFrameTransaction_ok (validateFrameTransaction_of_check h)).2.2.2.2.2.2.2.2.2.2.2

/-- The checks of a frame transaction compute its fees at the base fees of the block. -/
theorem checkFrameInclusion_frameFees {chainId : UInt64} {env : Evm.BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransactions.FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    frameFees tx included.validation.maxGas (baseFeeOf env) (blobGasPriceOf env) =
      .ok included.fees := by
  unfold checkFrameInclusion at h
  split at h
  · obtain ⟨validation, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, hfees, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact mapError_ok_iff.mp hfees
  · cases h

/-- A frame transaction that passes its checks has a maximum fee below `2^256`. -/
theorem checkFrameTransaction_maxFee_lt {chainId : UInt64}
    {tx : FrameTransactions.FrameTransaction} {validation : FrameValidation}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    tx.fees.maxFee < 2 ^ 256 := by
  unfold checkFrameTransaction at h
  split at h
  · exact (validateFrameTransaction_ok (mapError_ok_iff.mp h)).2.2.2.1
  · cases h

end EthLib.Execution.Transactions
