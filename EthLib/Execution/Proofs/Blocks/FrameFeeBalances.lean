module

public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Transactions.FrameFees
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameMarks

/-!
# Proofs: the balances of a frame transaction after fee settlement

At settlement, the payer gets the refund and the coinbase gets the tip under [EIP-8141][eip-8141].

The deletion of marked accounts preserves these balances under [EIP-8246][eip-8246].

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#gas-accounting
[eip-8246]: https://github.com/ethereum/EIPs/blob/f1ade090fd315895461fc3e249cb1a675aeb55a9/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- Each account receives exactly its fee credits after the frames of a frame transaction.

When the payer is the coinbase, its account receives both credits.

The fees use the charge recorded in the body's cumulative gas.

The deletion of marked accounts preserves each balance. -/
theorem applyFrameTransaction_feeBalances {fork : Fork} {env : BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : FrameTransaction}
    {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .ok after) :
    ∃ (included : FrameIncluded fork) (run : FrameRun) (payer : Address),
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      runFrames fork env (included.env tx) included.fees.gasPrice overrides.precompiles
        tx.frames 0 (.start tx included.state) = .ok run ∧
      run.st.payer = some payer ∧
      ∀ address,
        let charged := after.cumulativeGasUsed - before.cumulativeGasUsed
        let split := frameDisbursement tx included.fees.maxCost charged (baseFeeOf env)
          (blobGasPriceOf env)
        ((TransactionState.ofBlock after.block).getAccount address).balance.toNat =
          (run.state.getAccount address).balance.toNat +
            (if payer = address then split.payerRefund else 0) +
            (if env.coinbase = address then split.priorityFee else 0) := by
  obtain ⟨included, out, hi, ho, hj, _, hc, _⟩ := applyFrameTransaction_eq_ok h
  have hfork : .glamsterdam ≤ fork := Nat.le_trans (by decide) included.since
  have hcap : included.fees.maxCost < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (maxCost_le_maxFee (checkFrameInclusion_frameFees hi))
      (checkFrameTransaction_maxFee_lt (checkFrameInclusion_ok hi).1)
  have hcharged : after.cumulativeGasUsed - before.cumulativeGasUsed = out.settlement.gasUsed := by
    rw [hc]
    omega
  obtain ⟨run, hrun, hpayer, hbalances⟩ := processFrameTransaction_feeBalances hfork ho hcap
  refine ⟨included, run, out.payer, hi, hrun, hpayer, fun address => ?_⟩
  have joined :
      (TransactionState.ofBlock after.block).getAccount address = out.state.getAccount address :=
    BodyState.getAccount_join hj address
  dsimp only
  rw [hcharged, joined]
  exact hbalances address

end EthLib.Execution.Blocks
