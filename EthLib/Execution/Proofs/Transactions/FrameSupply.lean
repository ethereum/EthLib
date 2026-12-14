module

public import EthLib.Execution.Proofs.Evm.Call.Escrow
public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameInclusion

/-!
# Proofs: a frame transaction burns exactly its fee at the base fees

From Glamsterdam, frames burn no ether and preserve the sum of supply and escrow.

At settlement, the payer gets the refund and the coinbase gets the tip.

The supply falls by the fee at the base fees under the Behavior rules of [EIP-8141][eip-8141].

[eip-8141]:
  https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-! ## One frame -/

/-- The call of a frame starts with the approval context of the loop and a view of the frame. -/
private theorem framePrepare_frame {index : Nat} {frame : Frame} {run : FrameRun}
    {state : TransactionState} {first : FirstFrame fork FrameGasMeter}
    (h : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first) :
    first.substate.frame = run.st ∧
      first.message.txEnv.frame = some ⟨env, index, run.receipts⟩ := by
  refine ⟨?_, by rw [txEnv_prepareFirstFrame h]; rfl⟩
  have htarget : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (env.tx.resolveTarget frame) := rfl
  obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
    prepareFirstFrame_call_eq_ok htarget h <;>
  rfl

/-- From Glamsterdam, one frame keeps the supply plus the escrow, and the block of the state. -/
theorem executeFrame_escrow (hfork : .glamsterdam ≤ fork) {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.run.state.supply + escrowOf env.maxCost outcome.run.st =
        run.state.supply + escrowOf env.maxCost run.st ∧
      outcome.run.state.parent = run.state.parent := by
  unfold Transactions.executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  -- The frame reads its target, then its caller when it sends value.
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have v2 : s2.supply = run.state.supply ∧ s2.parent = run.state.parent := by
    subst hs2
    split <;> exact ⟨rfl, rfl⟩
  -- A proof frame only reads, and keeps the approval context of the loop.
  split at h
  · obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hw, hp, -⟩ := proveClaim_sameWrites hc
    exact ⟨by rw [TransactionState.supply_eq_of_getAccountOptional (hw.getAccountOptional hp)],
      hp⟩
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  split at h
  · split at h
    -- The default code approves by an approval of the frame view, whose escrow is that of `env`.
    · rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := defaultVerifyCode_approved hd
      -- An approval of payment moves the escrow out of the payer's balance.
      have h1 := attemptApproval_escrow ha
      have h2 := rel_of_approved (P := fun a b => b.parent = a.parent)
        (fun _ => rfl) (fun hab hbc => hbc.trans hab) TransactionState.parent_incrementNonce
        TransactionState.parent_setAccountBalance TransactionState.parent_setStorage ha
      dsimp only at h1 h2 ⊢
      rw [TransactionState.supply_recordAccountRead] at h1
      rw [TransactionState.parent_recordAccountRead] at h2
      exact ⟨h1, h2⟩
    all_goals cases h
    all_goals exact ⟨rfl, rfl⟩
  split at h
  · cases h
    exact ⟨by rw [v2.1], v2.2⟩
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨by rw [TransactionState.supply_withReadsOf, v2.1], v2.2⟩
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    -- The first frame only records reads, from the approval context of the loop.
    have hrel := framePrepare_rel (R := fun a b => b.supply = a.supply ∧ b.parent = a.parent)
      (fun _ => ⟨rfl, rfl⟩) (fun hab hbc => ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨rfl, rfl⟩) hprep
    obtain ⟨hst, hview⟩ := framePrepare_frame hprep
    have hk := escrowKept_processMessage hfork hrun (cost := env.maxCost) (by
      intro view hv
      rw [hview] at hv
      cases hv
      rfl)
    obtain ⟨hpar, hok, herr⟩ := hk
    split at h
    -- A frame that succeeds takes the approval context of its call.
    · rename_i hnone
      have h1 := hok (Option.isNone_iff_eq_none.mp hnone)
      simp only at hpar
      have hp : evm.state.parent = s2.parent := hpar.trans hrel.2
      split at h
      -- The set-delegate operation rolls back to `s2`, or writes code, which keeps the supply.
      · split at h
        · cases h
          exact ⟨by rw [TransactionState.supply_restoreTxState hp, v2.1], hp.trans v2.2⟩
        · cases h
          exact ⟨by rw [TransactionState.supply_restoreTxState hp, v2.1], hp.trans v2.2⟩
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
          refine ⟨?_, by
            rw [TransactionState.parent_setCode hset, TransactionState.parent_writePendingCode,
              hp, v2.2]⟩
          dsimp only at h1 hst ⊢
          rw [TransactionState.supply_setCode hset, TransactionState.supply_writePendingCode, h1,
            hrel.1, hst, v2.1]
      cases h
      refine ⟨?_, by
        simp only
        rw [TransactionState.parent_writePendingCode, hp, v2.2]⟩
      dsimp only at h1 hst ⊢
      rw [TransactionState.supply_writePendingCode, h1, hrel.1, hst, v2.1]
    -- A frame that fails keeps the approval context of the loop.
    · rename_i hsome
      cases h
      refine ⟨?_, by simp only at hpar ⊢; rw [hpar, hrel.2, v2.2]⟩
      have h1 := herr (by simpa [Option.isNone_iff_eq_none] using hsome)
      dsimp only at h1 ⊢
      rw [h1, hrel.1, v2.1]

/-! ## The loop -/

/-- The supply plus the escrow of the loop state, and of each point it can roll back to, is `v`.

Each point has the block of the loop state. -/
def LoopEscrow (cost v : Nat) (loop : FrameLoop) : Prop :=
  loop.run.state.supply + escrowOf cost loop.run.st = v ∧
    (∀ point, loop.batch = some point →
      point.run.state.supply + escrowOf cost point.run.st = v ∧
        point.run.state.parent = loop.run.state.parent) ∧
    (∀ point, loop.prefixEnd = some point →
      point.run.state.supply + escrowOf cost point.run.st = v ∧
        point.run.state.parent = loop.run.state.parent)

variable {cost v : Nat}

/-- A frame with the atomic batch flag may open a batch at the loop state, which keeps the sum. -/
private theorem LoopEscrow.openBatch {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    (index : Nat) (frame : Frame) :
    LoopEscrow cost v (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
  split
  · refine ⟨valid.1, fun point hp => ?_, valid.2.2⟩
    cases hp
    exact ⟨valid.1, rfl⟩
  · exact valid

/-- A skipped frame keeps the sum. -/
private theorem LoopEscrow.skip {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    (batched : Bool) (run : FrameRun) (hrun : run.state = loop.run.state)
    (hst : run.st = loop.run.st) :
    LoopEscrow cost v (if batched = true then { loop with run } else
      { loop with run, batch := none, skip := false }) := by
  unfold LoopEscrow at valid ⊢
  split
  · exact ⟨hrun ▸ hst ▸ valid.1, hrun ▸ valid.2.1, hrun ▸ valid.2.2⟩
  · exact ⟨hrun ▸ hst ▸ valid.1, (fun _ hp => nomatch hp), hrun ▸ valid.2.2⟩

/-- A new loop state with the sum and the block of the old one keeps the sum of the loop. -/
private theorem LoopEscrow.step {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    {run : FrameRun} (vrun : run.state.supply + escrowOf cost run.st = v)
    (hpar : run.state.parent = loop.run.state.parent) :
    LoopEscrow cost v { loop with run } :=
  ⟨vrun, fun point hp => ⟨(valid.2.1 point hp).1, (valid.2.1 point hp).2.trans hpar.symm⟩,
    fun point hp => ⟨(valid.2.2 point hp).1, (valid.2.2 point hp).2.trans hpar.symm⟩⟩

/-- A rollback to a point with the sum and the block of the loop state keeps them. -/
private theorem rollback_escrow {run : FrameRun} {point : FrameCheckpoint}
    (vpoint : point.run.state.supply + escrowOf cost point.run.st = v ∧
      point.run.state.parent = run.state.parent) :
    (run.rollback point).state.supply + escrowOf cost (run.rollback point).st = v ∧
      (run.rollback point).state.parent = run.state.parent := by
  refine ⟨?_, rfl⟩
  show (run.state.restoreTxState point.run.state).supply + escrowOf cost point.run.st = v
  rw [TransactionState.supply_restoreTxState vpoint.2.symm]
  exact vpoint.1

/-- The loop after a frame keeps the sum of the loop.

This holds when the run of the frame has the sum and the block of the loop state. -/
private theorem LoopEscrow.after {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    {run : FrameRun} (vrun : run.state.supply + escrowOf cost run.st = v)
    (hpar : run.state.parent = loop.run.state.parent) (index : Nat) (failed ends : Prop)
    [Decidable failed] [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    LoopEscrow cost v (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
      { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2) := by
  intro l1 l2
  have w1 : LoopEscrow cost v l1 := valid.step vrun hpar
  -- A failed frame of a batch rolls back to the start of the batch.
  have w2 : LoopEscrow cost v l2 := by
    dsimp only [l2, l1]
    split
    · rename_i point hpoint
      obtain ⟨vback, gback⟩ := rollback_escrow (w1.2.1 _ hpoint)
      have wback : LoopEscrow cost v { l1 with run := run.rollback point } := w1.step vback gback
      split
      · split
        · exact ⟨vback, (fun _ hp => nomatch hp), wback.2.2⟩
        · exact wback
      · split
        · exact ⟨vrun, (fun _ hp => nomatch hp), w1.2.2⟩
        · exact w1
    · exact w1
  -- The validation prefix may end here, at the loop state.
  split
  · refine ⟨w2.1, w2.2.1, fun point hp => ?_⟩
    cases hp
    exact ⟨w2.1, rfl⟩
  · exact w2

/-- From Glamsterdam, the frames from any index on end with the sum of the loop. -/
theorem runFrames_escrow (hfork : .glamsterdam ≤ fork) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      LoopEscrow env.maxCost v loop → run.state.supply + escrowOf env.maxCost run.st = v
  | [], _, loop, run, h, valid => by
    cases h
    exact valid.1
  | frame :: rest, index, loop, run, h, valid => by
    rw [Transactions.runFrames] at h
    have v1 := valid.openBatch index frame
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      exact runFrames_escrow hfork rest (index + 1) _ run h (v1.skip _ _ rfl rfl)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    -- The frame runs after the transient storage goes, which keeps the supply and the block.
    obtain ⟨vout, pout⟩ := executeFrame_escrow hfork (mapError_ok_iff.mp hout)
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 jp3 at h
    -- Emptying the refunds keeps the payer.
    have v2 : r2.state.supply + escrowOf env.maxCost r2.st = v := by
      rw [← v1.1]
      exact vout
    have p2 : r2.state.parent = loop.run.state.parent := pout
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    -- A failed `ASSERT` frame rolls back to the end of the validation prefix.
    · cases h
      dsimp only [rr]
      split
      · exact (rollback_escrow (run := r2) ⟨(v1.2.2 _ ‹_›).1,
          (v1.2.2 _ ‹_›).2.trans p2.symm⟩).1
      · exact v2
    exact runFrames_escrow hfork rest (index + 1) l3 run h (v1.after (run := r2) v2 p2 index _ _)

/-! ## The transaction -/

/-- The loop before the first frame has no payer, so its sum is the supply of its state. -/
theorem loopEscrow_start {tx : FrameTransaction} {state : TransactionState} :
    LoopEscrow cost state.supply (.start tx state) := by
  refine ⟨?_, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  show state.supply + escrowOf cost {} = state.supply
  rfl

/-- From Glamsterdam, a frame transaction lowers the supply by what it burns at the base fees.

The escrow fits in a word, and covers what the transaction burns. -/
theorem processFrameTransaction_supply (hfork : .glamsterdam ≤ fork)
    {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out)
    (hcap : env.maxCost < 2 ^ 256)
    (hburn : (frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee
      blobBaseFee).burned ≤ env.maxCost) :
    out.state.supply +
        (frameDisbursement env.tx env.maxCost out.settlement.gasUsed baseFee blobBaseFee).burned =
      state.supply := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have vrun := runFrames_escrow hfork _ _ _ run hrun loopEscrow_start
  split at h
  · rename_i payer hpayer
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
    generalize settleFrameGas _ _ _ _ _ = settlement at hpaid htipped h
    cases h
    -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    have s1 := TransactionState.supply_createEther (mapError_ok_iff.mp hpaid)
    have s2 := TransactionState.supply_createEther (mapError_ok_iff.mp htipped)
    -- From Glamsterdam, the deletion of the marked accounts keeps every balance.
    have s3 : deleted.supply = tipped.supply :=
      deleteMarkedAccounts_rel (R := fun a b => b.supply = a.supply) (fun _ => rfl)
        (fun hab hbc => hbc.trans hab)
        (fun _ _ _ h => TransactionState.supply_clearAccountPreservingBalance h)
        (fun _ _ _ hlt => absurd hfork (Nat.not_le.mpr hlt)) (mapError_ok_iff.mp hdeleted)
    dsimp only at hburn ⊢
    have hsum := frameDisbursement_sum_of_burned_le hburn
    have hesc : escrowOf env.maxCost run.st = env.maxCost := by simp [escrowOf, hpayer]
    rw [s3, s2, s1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

/-- An included frame transaction that settles lowers the supply by its burn.

Its burn, tip and refund sum to the escrow, and its gas used is within the inclusion bound. -/
private theorem processFrameTransaction_supply_of_inclusion {chainId : UInt64}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput}
    (hInc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hProc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) state = .ok out) :
    let split := frameDisbursement tx included.fees.maxCost out.settlement.gasUsed
      (baseFeeOf blockEnv) (blobGasPriceOf blockEnv)
    out.state.supply + split.burned = state.supply ∧
      split.burned + split.priorityFee + split.payerRefund = included.fees.maxCost ∧
      out.settlement.gasUsed ≤ included.validation.maxGas := by
  have hFees := checkFrameInclusion_frameFees hInc
  have hValid := (checkFrameInclusion_ok hInc).1
  have hGas : out.settlement.gasUsed ≤ included.validation.maxGas := by
    rw [checkFrameTransaction_maxGas hValid]
    exact processFrameTransaction_gasUsed_le hProc
  have hCap := Nat.lt_of_le_of_lt (maxCost_le_maxFee hFees)
    (checkFrameTransaction_maxFee_lt hValid)
  have hBurn := frameDisbursement_burned_le hFees hGas
  have hFork : .glamsterdam ≤ fork := Nat.le_trans (by decide) included.since
  exact ⟨processFrameTransaction_supply hFork hProc hCap hBurn,
    frameDisbursement_sum_of_burned_le hBurn, hGas⟩

/-- Two included frame transactions that settle in sequence lower the supply by their two burns.

Each settlement splits its escrow exactly and stays within its inclusion gas bound. -/
theorem two_settled_supply {chainId : UInt64} {used1 used2 : BlockGas}
    {state0 : TransactionState} {tx1 tx2 : FrameTransaction}
    {included1 included2 : FrameIncluded fork} {out1 out2 : FrameTxOutput}
    (hInc1 : checkFrameInclusion chainId blockEnv used1 state0 tx1 = .ok included1)
    (hProc1 : processFrameTransaction fork blockEnv included1.validation (included1.env tx1)
      included1.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) state0 = .ok out1)
    (hInc2 : checkFrameInclusion chainId blockEnv used2 out1.state tx2 = .ok included2)
    (hProc2 : processFrameTransaction fork blockEnv included2.validation (included2.env tx2)
      included2.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) out1.state = .ok out2) :
    let split1 := frameDisbursement tx1 included1.fees.maxCost out1.settlement.gasUsed
      (baseFeeOf blockEnv) (blobGasPriceOf blockEnv)
    let split2 := frameDisbursement tx2 included2.fees.maxCost out2.settlement.gasUsed
      (baseFeeOf blockEnv) (blobGasPriceOf blockEnv)
    out2.state.supply + split1.burned + split2.burned = state0.supply ∧
      out2.state.supply ≤ out1.state.supply ∧
      out1.state.supply ≤ state0.supply ∧
      split1.burned + split1.priorityFee + split1.payerRefund = included1.fees.maxCost ∧
      split2.burned + split2.priorityFee + split2.payerRefund = included2.fees.maxCost ∧
      out1.settlement.gasUsed ≤ included1.validation.maxGas ∧
      out2.settlement.gasUsed ≤ included2.validation.maxGas := by
  obtain ⟨hSupply1, hSplit1, hGas1⟩ := processFrameTransaction_supply_of_inclusion hInc1 hProc1
  obtain ⟨hSupply2, hSplit2, hGas2⟩ := processFrameTransaction_supply_of_inclusion hInc2 hProc2
  dsimp only
  exact ⟨by omega, by omega, by omega, hSplit1, hSplit2, hGas1, hGas2⟩

end EthLib.Execution.Transactions
