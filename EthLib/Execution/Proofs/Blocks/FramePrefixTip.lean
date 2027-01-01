module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameReservation
import EthLib.Execution.Proofs.Blocks.FrameFeeBalances
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport
import EthLib.Execution.Proofs.Transactions.FrameValidity
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Proofs: gas and coinbase tip bounds from a replayed validation prefix

A block builder may simulate a prefix of a frame transaction before the rest of its frames.

The prefix runs only protocol proofs and `VERIFY` frames on the default code, and sets a payer.

If a block then applies the transaction, the gas it adds lies between two bounds of the prefix.

Settlement then credits the coinbase at least the tip those bounds imply.

[EIP-8141][eip-8141] specifies the [validation prefix][prefix], the gas and the settlement.

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#transaction-settlement
[prefix]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#validation-prefix-and-execution-body
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State EthLib.Execution.Transactions

/-- A simulated validation prefix that sets a payer bounds the gas and the tip of the transaction.

The actual block can differ from the simulation in base fees, gas counters and precompile maps. -/
theorem applyFrameTransaction_gasUsed_tip_of_prefix {fork : Fork}
    {sim env : BlockEnvironment fork} {used : BlockGas} {before after : BodyOutput fork}
    {tx : FrameTransaction} {i : Nat} {o : BodyOverrides} {q : FrameIncluded fork}
    {pre rest : List Frame} {r : FrameRun} {p : Address} {pc : Address → Option Address}
    -- The simulation passes inclusion on the same initial block state.
    (hinc : checkFrameInclusion sim.chainId sim used (.ofBlock before.block) tx = .ok q)
    -- The two environments share verifiers and coinbase.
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
    -- The prefix execution gas, with the intrinsic gas.
    let v := q.validation.intrinsic
    let e := v.execution + (r.receipts.map (·.gasUsed.execution)).sum
    -- The floor: the calldata floor, or the prefix gas less the largest refund, by EIP-3529.
    let lo := max v.calldataFloor (e - e / 5)
    -- The ceiling: the prefix gas and the limits of the remaining frames.
    let hi := max v.calldataFloor (e + (rest.map (·.limits.execution.toNat)).sum) +
      (r.receipts.map (·.gasUsed.state)).sum + (rest.map (·.limits.state.toNat)).sum
    -- The tip that the floor and the ceiling imply at the actual fees.
    let tip := min (tx.fees.maxPriorityFeePerGas * lo)
      (tx.fees.maxFee - requiredMaxFee tx hi (baseFeeOf env) (blobGasPriceOf env))
    -- The gas that the transaction adds to the cumulative gas used.
    let g := after.cumulativeGasUsed - before.cumulativeGasUsed
    -- That gas lies between the floor and the ceiling.
    lo ≤ g ∧ g ≤ hi ∧
      -- Take the actual inclusion and frame run of the transaction.
      ∀ (a : FrameIncluded fork) (fin : FrameRun),
        checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok a →
        runFrames fork env (a.env tx) a.fees.gasPrice o.precompiles tx.frames 0
          (.start tx a.state) = .ok fin →
        -- Settlement adds at least the tip, and the refund if the coinbase is the payer.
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
  -- The prefix leaves one receipt per frame.
  have counted := (runFrames_receipts_take_forall₂ (R := fun _ (_ : Unit) => True)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _) .nil rfl prefixRun).1
  -- The remaining frames keep the execution gas of each prefix receipt, and lower its state gas.
  have tail : runFrames fork env { q.env tx with maxCost := a.fees.maxCost } a.fees.gasPrice
      o.precompiles (tx.frames.drop pre.length) pre.length
      { run := mid, batch := none, skip := false } = .ok fin := by
    rw [frames, List.drop_left]
    exact splitRun.symm.trans actual
  have kept := (runFrames_receipts_take_forall₂
    (R := fun x y : FrameReceipt => x.gasUsed.execution = y.gasUsed.execution ∧
      x.gasUsed.state ≤ y.gasUsed.state)
    (fun _ _ h => ⟨h.1, Nat.zero_le _⟩)
    (fun _ _ _ h => ⟨h.1, Nat.le_trans (Nat.sub_le _ _) h.2⟩)
    (by rw [frames, List.length_append]; omega)
    (sameReceipts ▸ List.forall₂_same.mpr fun _ _ => ⟨rfl, Nat.le_refl _⟩) counted tail).2
  have headExec : ((fin.receipts.take pre.length).map (·.gasUsed.execution)).sum =
      (r.receipts.map (·.gasUsed.execution)).sum := by
    congr 1
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact kept.imp fun {_ _} h => h.1
  have headState : ((fin.receipts.take pre.length).map (·.gasUsed.state)).sum ≤
      (r.receipts.map (·.gasUsed.state)).sum := by
    apply List.Forall₂.sum_le_sum
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact kept.imp fun {_ _} h => h.2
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
  -- Each remaining receipt stays within the limits of its frame.
  have caps := List.forall₂_drop pre.length (processFrameTransaction_receipts_le_limits process)
  change List.Forall₂ _ _ (tx.frames.drop pre.length) at caps
  rw [receipts, frames, List.drop_left] at caps
  have restExec : ((fin.receipts.drop pre.length).map (·.gasUsed.execution)).sum ≤
      (rest.map (·.limits.execution.toNat)).sum := by
    apply List.Forall₂.sum_le_sum
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact caps.imp fun {_ _} h => h.1
  have restState : ((fin.receipts.drop pre.length).map (·.gasUsed.state)).sum ≤
      (rest.map (·.limits.state.toNat)).sum := by
    apply List.Forall₂.sum_le_sum
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact caps.imp fun {_ _} h => h.2
  have charged : g = out.settlement.gasUsed := by
    dsimp only [g]
    rw [cumulative, Nat.add_sub_cancel_left]
  have bounds : lo ≤ g ∧ g ≤ hi := by
    have exec := processFrameTransaction_executionGas (env := a.env tx) check rfl process
    have state := processFrameTransaction_stateGas process
    obtain ⟨unused, refund, settled⟩ := processFrameTransaction_settlement process
    rw [hv] at settled exec
    rw [receipts, ← List.take_append_drop pre.length fin.receipts, List.map_append,
      List.sum_append, headExec] at exec
    rw [receipts, ← List.take_append_drop pre.length fin.receipts, List.map_append,
      List.sum_append] at state
    -- The refund takes at most a fifth of the gas before it, state gas included.
    have settledExec := congrArg FrameSettlement.executionGas settled
    have settledGas := congrArg FrameSettlement.gasUsed settled
    simp only [settleFrameGas] at settledExec settledGas
    rw [charged]
    dsimp only [lo, hi, e, v]
    omega
  refine ⟨bounds.1, bounds.2, fun a' fin' ha' run' => ?_⟩
  cases ha.symm.trans ha'
  cases run.symm.trans run'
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

end EthLib.Execution.Blocks
