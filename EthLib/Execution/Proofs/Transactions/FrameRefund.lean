module

public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: refund saturation and payer gain in EIP-8141

The effective gas refund is capped by the EIP-3529 fifth and gas above the calldata floor.

Two refund counters yield identical settlements when their capped refunds match.

When escrow covers the zero-refund settlement, each refunded gas unit returns the full fee.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Execution.FrameTransactions

/-- The refund ceiling is the smaller of the EIP-3529 cap and gas above the calldata floor.

Two counters yield the same settlement exactly when their capped refunds match. -/
theorem settleFrameGas_refund_fibers
    (limit floor unused stateGas refund other : Nat) :
    let before := limit - unused
    let cap := min (before / 5) (before - stateGas - floor)
    let paid := settleFrameGas limit floor unused refund stateGas
    let alternate := settleFrameGas limit floor unused other stateGas
    paid.gasUsed + min refund cap = paid.executionGas + paid.stateGas ∧
      (paid = alternate ↔ min refund cap = min other cap) ∧
      (paid = settleFrameGas limit floor unused (refund + 1) stateGas ↔ cap ≤ refund) := by
  have accounting (counter : Nat) :
      (settleFrameGas limit floor unused counter stateGas).gasUsed +
          min counter (min ((limit - unused) / 5) (limit - unused - stateGas - floor)) =
        (settleFrameGas limit floor unused counter stateGas).executionGas + stateGas := by
    change (max (((limit - unused : Nat) : Int) -
      (min counter ((limit - unused) / 5) : Nat) - (stateGas : Int)) (floor : Int)).toNat +
      stateGas +
      min counter (min ((limit - unused) / 5) (limit - unused - stateGas - floor)) =
      max (limit - unused - stateGas) floor + stateGas
    omega
  have compare (a b : Nat) :
      settleFrameGas limit floor unused a stateGas =
        settleFrameGas limit floor unused b stateGas ↔
      min a (min ((limit - unused) / 5) (limit - unused - stateGas - floor)) =
        min b (min ((limit - unused) / 5) (limit - unused - stateGas - floor)) := by
    have ha := accounting a
    have hb := accounting b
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
  exact ⟨accounting refund, compare refund other, (compare refund (refund + 1)).trans (by omega)⟩

/-- When escrow covers the zero-refund settlement, each refunded unit returns the combined fee. -/
theorem frameDisbursement_exact_payer_gain
    (tx : FrameTransaction) (limit floor unused stateGas refund maxCost baseFee blobFee : Nat)
    (funded : (settleFrameGas limit floor unused 0 stateGas).gasUsed *
        (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee ≤ maxCost) :
    let cap := min ((limit - unused) / 5) (limit - unused - stateGas - floor)
    let baseline := settleFrameGas limit floor unused 0 stateGas
    let actual := settleFrameGas limit floor unused refund stateGas
    (frameDisbursement tx maxCost actual.gasUsed baseFee blobFee).payerRefund =
      (frameDisbursement tx maxCost baseline.gasUsed baseFee blobFee).payerRefund +
        min refund cap * (baseFee + tx.fees.maxPriorityFeePerGas) := by
  dsimp only
  let cap := min ((limit - unused) / 5) (limit - unused - stateGas - floor)
  let baseline := (settleFrameGas limit floor unused 0 stateGas).gasUsed
  let actual := (settleFrameGas limit floor unused refund stateGas).gasUsed
  have conserved : actual + min refund cap = baseline := by
    have h := (settleFrameGas_refund_fibers limit floor unused stateGas refund 0).1
    have h0 := (settleFrameGas_refund_fibers limit floor unused stateGas 0 0).1
    change actual + min refund cap =
      (settleFrameGas limit floor unused 0 stateGas).executionGas + stateGas at h
    change baseline + min 0 cap =
      (settleFrameGas limit floor unused 0 stateGas).executionGas + stateGas at h0
    simp only [Nat.zero_min, Nat.add_zero] at h0
    exact h.trans h0.symm
  have payer (gas : Nat) (covered : gas *
      (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee ≤ maxCost) :
      (frameDisbursement tx maxCost gas baseFee blobFee).payerRefund =
        maxCost - (gas * (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee) := by
    change maxCost - (gas * baseFee + frameBlobGas tx * blobFee) -
      min (tx.fees.maxPriorityFeePerGas * gas)
        (maxCost - (gas * baseFee + frameBlobGas tx * blobFee)) = _
    rw [Nat.mul_add] at covered ⊢
    rw [Nat.mul_comm tx.fees.maxPriorityFeePerGas gas]
    omega
  have costs := congrArg (fun gas => gas * (baseFee + tx.fees.maxPriorityFeePerGas)) conserved
  simp only [Nat.add_mul] at costs
  change baseline * (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee ≤
    maxCost at funded
  have fits : actual * (baseFee + tx.fees.maxPriorityFeePerGas) + frameBlobGas tx * blobFee ≤
      maxCost := by omega
  change (frameDisbursement tx maxCost actual baseFee blobFee).payerRefund =
    (frameDisbursement tx maxCost baseline baseFee blobFee).payerRefund +
      min refund cap * (baseFee + tx.fees.maxPriorityFeePerGas)
  rw [payer actual fits, payer baseline funded]
  omega

end EthLib.Execution.Transactions
