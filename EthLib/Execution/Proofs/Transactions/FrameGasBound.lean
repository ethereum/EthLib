module

public import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport
public import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: a frame transaction never pays for more than its maximum gas

Each frame receipt stays within the execution and state gas limits of its frame.

With the intrinsic gas and the calldata floor, the receipts give the settled execution gas.

The gas that the payer pays for is at most the inclusion anchor of the transaction.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#gas-accounting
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

/-- The receipt of one frame is within both gas limits of the frame. -/
private theorem executeFrame_receipt {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.receipt.gasUsed.execution ≤ frame.limits.execution.toNat ∧
      outcome.receipt.gasUsed.state ≤ frame.limits.state.toNat := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  -- A proof frame uses its whole execution limit and no state gas.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  rw [ite_eq_right proof] at h
  -- A target access above the limit fails the frame, which uses its whole execution limit.
  by_cases haccess : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left haccess] at h
    cases h
    exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  rw [ite_eq_right haccess] at h
  have ha := Nat.le_of_not_gt haccess
  -- The default code charges entry and any key reads within the execution budget.
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · cases h
      exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    · cases h
      exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
    · cases h
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    · cases h
  split at h
  · cases h
    exact ⟨ha, Nat.zero_le _⟩
  -- A native vouch reads the current key and can write only to vouch storage.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h <;>
        exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
    · cases h
      exact ⟨ha, Nat.zero_le _⟩
  -- Replacing a keyed indicator only charges execution gas.
  split at h
  · split at h
    · cases h
      exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
    · cases h
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    · cases h
    · cases h
      exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
  split at h
  · cases h
    unfold executeSetKey applySetKey
    dsimp only
    split
    · exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
    · split
      · exact ⟨Nat.le_refl _, Nat.zero_le _⟩
      · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
  -- The entry charges of the call either halt the frame or let its code run.
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  · obtain ⟨⟨evm, used⟩, -, h⟩ := bind_ok_iff.mp h
    split at h
    · split at h
      -- The set-delegate operation rolls back, or charges both pools from what is left.
      · split at h
        · cases h
          exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩
        · cases h
          exact ⟨Nat.le_refl _, Nat.zero_le _⟩
        · cases h
        · cases h
          exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
      · cases h
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    · cases h
      exact ⟨Nat.sub_le _ _, Nat.zero_le _⟩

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
  -- Skipped and unrolled receipts use no state gas, and a refund only lowers it.
  have hcap : Capped bound out.receipts env.tx.frames :=
    processFrameTransaction_receipts_forall₂ (fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun _ _ hr => ⟨hr.1, Nat.zero_le _⟩)
      (fun _ _ _ hr => ⟨hr.1, Nat.le_trans (Nat.sub_le _ _) hr.2⟩)
      (fun _ _ _ _ _ h _ _ _ => ⟨(executeFrame_receipt h).1, hframe _ _ _ _ h⟩) h
  exact hcap.sum_le

/-- The state gas of the receipts of a frame transaction is at most its state gas limits. -/
theorem processFrameTransaction_stateGas_le
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    (out.receipts.map (·.gasUsed.state)).sum ≤ stateLimits env.tx :=
  processFrameTransaction_stateGas_le_sum (bound := (·.limits.state.toNat))
    (fun _ _ _ _ h => (executeFrame_receipt h).2) h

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

/-- The settlement anchor is the intrinsic gas plus all the gas limits of the frames. -/
theorem checkFrameTransaction_standardGasLimit {chainId : UInt64} {tx : FrameTransaction}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    validation.standardGasLimit =
      validation.intrinsic.execution + executionLimits tx + stateLimits tx :=
  (validateFrameTransaction_ok (validateFrameTransaction_of_check h)).2.2.2.2.2.2.2.2.2.2.2.1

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
        r.gasUsed.state ≤ f.limits.state.toNat) out.receipts env.tx.frames :=
  processFrameTransaction_receipts_forall₂ (fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun _ _ hr => ⟨hr.1, Nat.zero_le _⟩)
    (fun _ _ _ hr => ⟨hr.1, Nat.le_trans (Nat.sub_le _ _) hr.2⟩)
    (fun _ _ _ _ _ h _ _ _ => executeFrame_receipt h) h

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
  -- The unused gas and the gas of the receipts add up to the gas limits of the frames.
  have hUnused := Capped.unused_eq (processFrameTransaction_receipts_le_limits h)
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  cases hp : run.st.payer with
  | none => rw [hp] at h; cases h
  | some payer =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    cases h
    dsimp only at hUnused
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
  exact (validateFrameTransaction_ok (validateFrameTransaction_of_check h)).2.2.2.2.2.2.2.2.2.2.2.2

/-- A frame transaction that passes its checks has a maximum fee below `2^128`. -/
theorem checkFrameTransaction_maxFee_lt {chainId : UInt64}
    {tx : FrameTransactions.FrameTransaction} {validation : FrameValidation}
    (h : checkFrameTransaction fork chainId tx = .ok validation) :
    tx.fees.maxFee < 2 ^ 128 :=
  (validateFrameTransaction_ok (validateFrameTransaction_of_check h)).2.2.2.2.1

end EthLib.Execution.Transactions
