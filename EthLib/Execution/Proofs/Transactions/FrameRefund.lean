module

public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the refund of a frame transaction and what it returns to the payer

The gas that a refund saves is capped by the fifth of EIP-3529.

It is also capped by the execution gas above the calldata floor.

Two refund counters settle alike exactly when they save the same gas.

When the escrow covers the full priority fee, each unit saved returns the base and priority fee.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#transaction-settlement
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Execution.FrameTransactions

/-- The most gas a refund saves the payer: the EIP-3529 fifth, or the execution gas above the floor.

It is derived from the settlement, which caps the refund by the fifth alone. -/
def frameRefundCap (limit floor unused stateGas : Nat) : Nat :=
  -- The fifth of the gas used before the refund, by EIP-3529.
  --
  -- The execution gas above the floor: a larger refund would go below the floor.
  min ((limit - unused) / 5) (limit - unused - stateGas - floor)

/-- The gas paid plus the gas that the refund saves is the gas that the block counts. -/
theorem settleFrameGas_gasUsed_add_min (limit floor unused refund stateGas : Nat) :
    (settleFrameGas limit floor unused refund stateGas).gasUsed +
        min refund (frameRefundCap limit floor unused stateGas) =
      (settleFrameGas limit floor unused refund stateGas).executionGas + stateGas := by
  change (max (((limit - unused : Nat) : Int) -
    (min refund ((limit - unused) / 5) : Nat) - (stateGas : Int)) (floor : Int)).toNat +
    stateGas +
    min refund (min ((limit - unused) / 5) (limit - unused - stateGas - floor)) =
    max (limit - unused - stateGas) floor + stateGas
  omega

/-- The payer pays the floor plus the state gas exactly when the refund saves all the rest. -/
theorem settleFrameGas_gasUsed_eq_floor_add_iff (limit floor unused refund stateGas : Nat) :
    (settleFrameGas limit floor unused refund stateGas).gasUsed = floor + stateGas ↔
      min refund (frameRefundCap limit floor unused stateGas) =
        limit - unused - stateGas - floor := by
  have saved := settleFrameGas_gasUsed_add_min limit floor unused refund stateGas
  have counted : (settleFrameGas limit floor unused refund stateGas).executionGas =
      max (limit - unused - stateGas) floor := rfl
  unfold frameRefundCap at saved ⊢
  omega

/-- The refund saves more than a fifth of the execution gas exactly when three bounds hold.

Here the execution gas is the gas used before the refund, less the state gas.

The refund and the execution gas above the floor both exceed that fifth.

The state gas lifts the fifth of all the gas used above it, so without it this never holds. -/
theorem lt_min_frameRefundCap_iff (limit floor unused refund stateGas : Nat) :
    (limit - unused - stateGas) / 5 < min refund (frameRefundCap limit floor unused stateGas) ↔
      (limit - unused - stateGas) / 5 < refund ∧
        floor + (limit - unused - stateGas) / 5 < limit - unused - stateGas ∧
        (limit - unused - stateGas) / 5 < (limit - unused) / 5 := by
  unfold frameRefundCap
  omega

/-- Two refund counters give the same settlement exactly when they save the same gas. -/
theorem settleFrameGas_eq_iff (limit floor unused stateGas a b : Nat) :
    settleFrameGas limit floor unused a stateGas = settleFrameGas limit floor unused b stateGas ↔
      min a (frameRefundCap limit floor unused stateGas) =
        min b (frameRefundCap limit floor unused stateGas) := by
  have ha := settleFrameGas_gasUsed_add_min limit floor unused a stateGas
  have hb := settleFrameGas_gasUsed_add_min limit floor unused b stateGas
  have hexec : (settleFrameGas limit floor unused a stateGas).executionGas =
      (settleFrameGas limit floor unused b stateGas).executionGas := rfl
  constructor
  · intro heq
    have hpaid := congrArg FrameSettlement.gasUsed heq
    omega
  · intro hsame
    have hpaid : (settleFrameGas limit floor unused a stateGas).gasUsed =
        (settleFrameGas limit floor unused b stateGas).gasUsed := by omega
    change FrameSettlement.mk (settleFrameGas limit floor unused a stateGas).gasUsed
        (settleFrameGas limit floor unused a stateGas).executionGas stateGas =
      FrameSettlement.mk (settleFrameGas limit floor unused b stateGas).gasUsed
        (settleFrameGas limit floor unused b stateGas).executionGas stateGas
    rw [hpaid, hexec]

/-- One more unit of refund changes the settlement exactly when the refund is below its cap. -/
theorem settleFrameGas_succ_eq_iff (limit floor unused refund stateGas : Nat) :
    settleFrameGas limit floor unused (refund + 1) stateGas =
        settleFrameGas limit floor unused refund stateGas ↔
      frameRefundCap limit floor unused stateGas ≤ refund :=
  (settleFrameGas_eq_iff limit floor unused stateGas (refund + 1) refund).trans (by omega)

/-- The payer gets back the escrow less the gas used at full fees and the blob fee, or nothing. -/
theorem frameDisbursement_payerRefund (tx : FrameTransaction)
    (maxCost gasUsed baseFee blobFee : Nat) :
    (frameDisbursement tx maxCost gasUsed baseFee blobFee).payerRefund =
      maxCost - (gasUsed * (baseFee + tx.fees.maxPriorityFeePerGas) +
        frameBlobGas tx * blobFee) := by
  change maxCost - (gasUsed * baseFee + frameBlobGas tx * blobFee) -
    min (tx.fees.maxPriorityFeePerGas * gasUsed)
      (maxCost - (gasUsed * baseFee + frameBlobGas tx * blobFee)) = _
  rw [Nat.mul_add, Nat.mul_comm tx.fees.maxPriorityFeePerGas gasUsed]
  omega

/-- Each unit of gas that the refund saves returns the base and priority fees to the payer.

This holds when the escrow covers the gas used without refund at full fees, plus the blob fee. -/
theorem frameDisbursement_payerRefund_settleFrameGas (tx : FrameTransaction)
    {limit floor unused stateGas refund maxCost baseFee blobFee : Nat}
    (funded : (settleFrameGas limit floor unused 0 stateGas).gasUsed *
        (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee ≤ maxCost) :
    (frameDisbursement tx maxCost (settleFrameGas limit floor unused refund stateGas).gasUsed
        baseFee blobFee).payerRefund =
      (frameDisbursement tx maxCost (settleFrameGas limit floor unused 0 stateGas).gasUsed
          baseFee blobFee).payerRefund +
        min refund (frameRefundCap limit floor unused stateGas) *
          (baseFee + tx.fees.maxPriorityFeePerGas) := by
  have h := settleFrameGas_gasUsed_add_min limit floor unused refund stateGas
  have h0 := settleFrameGas_gasUsed_add_min limit floor unused 0 stateGas
  have hexec : (settleFrameGas limit floor unused refund stateGas).executionGas =
      (settleFrameGas limit floor unused 0 stateGas).executionGas := rfl
  rw [Nat.zero_min, Nat.add_zero] at h0
  -- The gas used with the refund, plus the refund applied, is the gas used without it.
  have conserved := congrArg (· * (baseFee + tx.fees.maxPriorityFeePerGas))
    (show (settleFrameGas limit floor unused refund stateGas).gasUsed +
        min refund (frameRefundCap limit floor unused stateGas) =
      (settleFrameGas limit floor unused 0 stateGas).gasUsed by omega)
  simp only [Nat.add_mul] at conserved
  rw [frameDisbursement_payerRefund, frameDisbursement_payerRefund]
  omega

end EthLib.Execution.Transactions
