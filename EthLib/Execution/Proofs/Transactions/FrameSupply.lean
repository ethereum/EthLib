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

From Glamsterdam, no frame of a frame transaction burns ether.

An approval of payment moves the escrow out of the balance of the payer.

So the supply plus the escrow of the approval context stays the same across the frames.

At the end, the payer gets back what the fee leaves of the escrow, and the coinbase the tip.

So the supply goes down by the fee at the base fees, by [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#behavior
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
      outcome.run.state.blockState = run.state.blockState := by
  unfold Transactions.executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  -- The frame reads its target, then its caller when it sends value.
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have v2 : s2.supply = run.state.supply ∧ s2.blockState = run.state.blockState := by
    subst hs2
    split <;> exact ⟨rfl, rfl⟩
  -- A proof frame only reads, and keeps the approval context of the loop.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hw, hp, -⟩ := proveClaim_sameWrites hc
    exact ⟨by rw [TransactionState.supply_eq_of_getAccountOptional (hw.getAccountOptional hp)], hp⟩
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    -- The default code approves by an approval of the frame view, whose escrow is that of `env`.
    · rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := verifyApproval_approved hd
      have h1 := attemptApproval_escrow ha
      have h2 := rel_of_approved (P := fun a b => b.blockState = a.blockState)
        (fun _ => rfl) (fun hab hbc => hbc.trans hab) TransactionState.blockState_incrementNonce
        TransactionState.blockState_setAccountBalance ha
      dsimp only at h1 h2 ⊢
      rw [TransactionState.supply_recordAccountRead] at h1
      rw [TransactionState.blockState_recordAccountRead] at h2
      exact ⟨h1, h2⟩
    all_goals cases h
    all_goals exact ⟨rfl, rfl⟩
  split at h
  · cases h
    exact ⟨by rw [v2.1], v2.2⟩
  -- A native vouch reads the current key and can write only to vouch storage.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h <;>
        exact ⟨congrArg (· + _) v2.1, v2.2⟩
    · cases h
      exact ⟨by rw [v2.1], v2.2⟩
  -- Key reads and a replacement of the indicator preserve all balances and the escrow.
  split at h
  · split at h
    · cases h
      exact ⟨congrArg (· + _) v2.1, v2.2⟩
    · cases h
      exact ⟨congrArg (· + _) v2.1, v2.2⟩
    · cases h
    · rename_i hw
      cases h
      obtain ⟨_, -, hset⟩ := keyedSetDelegateOperation_eq_written hw
      exact ⟨congrArg (· + _) ((TransactionState.supply_setCode hset).trans v2.1),
        (TransactionState.blockState_setCode hset).trans v2.2⟩
  split at h
  · cases h
    unfold escrowOf
    rw [executeSetKey_payer]
    suffices kept : ∀ (index : Nat) (frame : Frame) gas warm,
        let state :=
          (executeSetKey fork env index frame { run with state := s2 } gas warm).run.state
        state.supply = run.state.supply ∧ state.blockState = run.state.blockState from
      ⟨congrArg (· + _) (kept _ _ _ _).1, (kept _ _ _ _).2⟩
    intro i f gas warm
    exact executeSetKey_preserves
      (P := fun state => state.supply = run.state.supply ∧ state.blockState = run.state.blockState)
      (fun _ valid => valid)
      (fun valid hset => ⟨(TransactionState.supply_setCode hset).trans valid.1,
        (TransactionState.blockState_setCode hset).trans valid.2⟩)
      (fun _ _ valid hset => ⟨(TransactionState.supply_setStorage hset).trans valid.1,
        (TransactionState.blockState_setStorage hset).trans valid.2⟩) v2
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨by rw [TransactionState.supply_withReadsOf, v2.1], v2.2⟩
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    -- The first frame only records reads, from the approval context of the loop.
    have hrel :=
      framePrepare_rel (R := fun a b => b.supply = a.supply ∧ b.blockState = a.blockState)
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
      have hp : evm.state.blockState = s2.blockState := hpar.trans hrel.2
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
          obtain ⟨_, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
          refine ⟨?_, by
            rw [TransactionState.blockState_setCode hset,
              TransactionState.blockState_writePendingCode, hp, v2.2]⟩
          dsimp only at h1 hst ⊢
          rw [TransactionState.supply_setCode hset, TransactionState.supply_writePendingCode, h1,
            hrel.1, hst, v2.1]
      cases h
      refine ⟨?_, by
        simp only
        rw [TransactionState.blockState_writePendingCode, hp, v2.2]⟩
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

/-- The supply plus the escrow of the loop state, and of the point it can roll back to, is `v`.

Each point has the block of the loop state. -/
def LoopEscrow (cost v : Nat) (loop : FrameLoop) : Prop :=
  loop.run.state.supply + escrowOf cost loop.run.st = v ∧
    (∀ point, loop.batch = some point →
      point.run.state.supply + escrowOf cost point.run.st = v ∧
        point.run.state.blockState = loop.run.state.blockState)

variable {cost v : Nat}

/-- A frame with the atomic batch flag may open a batch at the loop state, which keeps the sum. -/
private theorem LoopEscrow.openBatch {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    (index : Nat) (frame : Frame) :
    LoopEscrow cost v (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
  split
  · refine ⟨valid.1, fun point hp => ?_⟩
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
  · exact ⟨hrun ▸ hst ▸ valid.1, hrun ▸ valid.2⟩
  · exact ⟨hrun ▸ hst ▸ valid.1, fun _ hp => nomatch hp⟩

/-- A new loop state with the sum and the block of the old one keeps the sum of the loop. -/
private theorem LoopEscrow.step {loop : FrameLoop} (valid : LoopEscrow cost v loop)
    {run : FrameRun} (vrun : run.state.supply + escrowOf cost run.st = v)
    (hpar : run.state.blockState = loop.run.state.blockState) :
    LoopEscrow cost v { loop with run } :=
  ⟨vrun, fun point hp => ⟨(valid.2 point hp).1, (valid.2 point hp).2.trans hpar.symm⟩⟩

/-- A rollback to a point with the sum and the block of the loop state keeps them. -/
private theorem rollback_escrow {run : FrameRun} {point : FrameCheckpoint}
    (vpoint : point.run.state.supply + escrowOf cost point.run.st = v ∧
      point.run.state.blockState = run.state.blockState) :
    (run.rollback point).state.supply + escrowOf cost (run.rollback point).st = v ∧
      (run.rollback point).state.blockState = run.state.blockState := by
  refine ⟨?_, rfl⟩
  show (run.state.restoreTxState point.run.state).supply + escrowOf cost point.run.st = v
  rw [TransactionState.supply_restoreTxState vpoint.2.symm]
  exact vpoint.1

/-- The loop after a frame keeps the sum of the loop.

This holds when the run of the frame has the sum and the block of the loop state. -/
private theorem LoopEscrow.after {loop : FrameLoop}
    -- The loop state and its rollback point have the sum `v`.
    (valid : LoopEscrow cost v loop)
    -- The run after the frame has the sum `v`.
    {run : FrameRun} (vrun : run.state.supply + escrowOf cost run.st = v)
    -- It has the block of the loop state.
    (hpar : run.state.blockState = loop.run.state.blockState)
    -- Whether the frame failed, and whether its batch ends.
    (failed ends : Prop)
    [Decidable failed] [Decidable ends] :
    -- The loop takes the run after the frame.
    let l1 : FrameLoop := { loop with run }
    -- In a batch, a failed frame rolls back to its start, and the batch may end.
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    -- The loop after the frame has the sum `v`.
    LoopEscrow cost v l2 := by
  intro l1 l2
  have w1 : LoopEscrow cost v l1 := valid.step vrun hpar
  -- A failed frame of a batch rolls back to the start of the batch.
  dsimp only [l2, l1]
  split
  · rename_i point hpoint
    obtain ⟨vback, gback⟩ := rollback_escrow (w1.2 _ hpoint)
    have wback : LoopEscrow cost v { l1 with run := run.rollback point } := w1.step vback gback
    split
    · split
      · exact ⟨vback, fun _ hp => nomatch hp⟩
      · exact wback
    · split
      · exact ⟨vrun, fun _ hp => nomatch hp⟩
      · exact w1
  · exact w1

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
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 jp2 at h
    -- Emptying the refunds keeps the payer.
    have v2 : r2.state.supply + escrowOf env.maxCost r2.st = v := by
      rw [← v1.1]
      exact vout
    have p2 : r2.state.blockState = loop.run.state.blockState := pout
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    exact runFrames_escrow hfork rest (index + 1) _ run h (v1.after (run := r2) v2 p2 _ _)

/-! ## The transaction -/

/-- The loop before the first frame has no payer, so its sum is the supply of its state. -/
theorem loopEscrow_start {tx : FrameTransaction} {state : TransactionState} :
    LoopEscrow cost state.supply (.start tx state) := by
  refine ⟨?_, fun _ hp => nomatch hp⟩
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
    generalize settleFrameGas _ _ _ _ _ = settlement at hpaid htipped h
    cases h
    -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    have s1 := TransactionState.supply_createEther (mapError_ok_iff.mp hpaid)
    have s2 := TransactionState.supply_createEther (mapError_ok_iff.mp htipped)
    dsimp only at hburn ⊢
    have hsum := frameDisbursement_sum_of_burned_le hburn
    have hesc : escrowOf env.maxCost run.st = env.maxCost := by simp [escrowOf, hpayer]
    rw [s2, s1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

/-- A frame transaction that passes the checks to enter its block uses at most its maximum gas. -/
theorem processFrameTransaction_gasUsed_le_of_inclusion {chainId : UInt64} {used : BlockGas}
    {state : TransactionState} {tx : FrameTransaction} {included : FrameIncluded fork}
    {out : FrameTxOutput}
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (h : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) included.state precompiles =
        .ok out) :
    out.settlement.gasUsed ≤ included.validation.maxGas := by
  rw [checkFrameTransaction_maxGas (checkFrameInclusion_ok hinc).1]
  exact processFrameTransaction_gasUsed_le h

/-- A frame transaction that passes the checks to enter its block lowers the supply by its burn.

The supply is the one before the checks, which only add reads. -/
theorem processFrameTransaction_supply_of_inclusion {chainId : UInt64} {used : BlockGas}
    {state : TransactionState} {tx : FrameTransaction} {included : FrameIncluded fork}
    {out : FrameTxOutput}
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (h : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) included.state precompiles =
        .ok out) :
    out.state.supply + (frameDisbursement tx included.fees.maxCost out.settlement.gasUsed
      (baseFeeOf blockEnv) (blobGasPriceOf blockEnv)).burned = state.supply := by
  have hfork : .glamsterdam ≤ fork := Nat.le_trans (by decide) included.since
  have fees := checkFrameInclusion_frameFees hinc
  -- The escrow is at most the maximum fee, which fits in a word.
  have hcap : included.fees.maxCost < 2 ^ 256 := Nat.lt_of_le_of_lt (maxCost_le_maxFee fees)
    (Nat.lt_trans (checkFrameTransaction_maxFee_lt (checkFrameInclusion_ok hinc).1) (by decide))
  -- The gas used is at most the maximum gas, whose fee the escrow covers.
  have hburn :=
    frameDisbursement_burned_le fees (processFrameTransaction_gasUsed_le_of_inclusion hinc h)
  -- The checks only add reads, so they keep the supply.
  have checked : included.state.supply = state.supply :=
    TransactionState.supply_eq_of_getAccountOptional
      ((checkFrameInclusion_sameWrites hinc).1.getAccountOptional
        (checkFrameInclusion_sameWrites hinc).2)
  rw [← checked]
  exact processFrameTransaction_supply hfork h hcap hburn

end EthLib.Execution.Transactions
