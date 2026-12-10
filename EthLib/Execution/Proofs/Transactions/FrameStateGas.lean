module

public import EthLib.Execution.Transactions.FrameProcess
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FirstFrame
import EthLib.Execution.Proofs.Evm.Call.StatePaid

/-!
# Proofs: the state gas of a frame transaction against its execution gas

A frame pays execution gas for each charge of state gas, at a ratio of at most 8160.

Beyond that ratio, it may record the state gas of one new account and of one nonce consumption.

When each frame records at most that, a transaction holds its state gas below `2^37`.

A frame records at most that when each of its messages draws its pool within the ratio.

Each message does, at every fork, for a transaction of at most 16 nonce keys.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#frame-gas-pools
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- The state gas that a frame may record for each unit of its execution gas limit.

A code deposit charges 1530 state gas per byte, after 6 execution gas per word of 32 bytes. -/
def frameStateRatio : Nat := CPSB * 32 / OPCODE_KECCAK256_PER_WORD

/-- The ratio is 8160 state gas for each unit of execution gas. -/
theorem frameStateRatio_eq : frameStateRatio = 8160 := rfl

/-- The most state gas that a nonce consumption takes.

It holds for a transaction of at most 16 nonce keys. -/
def frameApprovalAllowance : Nat :=
  max NEW_ACCOUNT_STATE_GAS (MAX_NONCE_KEYS * STORAGE_SET_STATE_GAS)

/-- The state gas that a frame may record beyond its ratio.

The value of a frame may create its target, and an approval of payment may consume nonces. -/
def frameStateAllowance : Nat :=
  NEW_ACCOUNT_STATE_GAS + frameApprovalAllowance

/-- The state gas that the receipt of a frame may record, from its execution gas limit. -/
def frameStateBound (frame : Frame) : Nat :=
  frameStateRatio * frame.limits.execution.toNat + frameStateAllowance

/-- The gas that a frame transaction may settle: its execution gas and its state gas at most.

The execution gas is at most the cap of EIP-7825, and the state gas within its ratio. -/
def frameGasBound : Nat :=
  (frameStateRatio + 1) * TX_MAX_GAS_LIMIT + MAX_FRAMES * frameStateAllowance

/-- Each run of a frame at `fork` records at most the bound of the frame in state gas.

Its transaction has at most 16 nonce keys, which bounds the state gas of a nonce consumption. -/
def FrameStatePaid (fork : Fork) : Prop :=
  ∀ (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
    (precompiles : Address → Option Address) (index : Nat) (frame : Frame) (run : FrameRun)
    (outcome : FrameOutcome), env.tx.nonceKeys.length ≤ MAX_NONCE_KEYS →
    executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome →
      outcome.receipt.gasUsed.state ≤ frameStateBound frame

/-- The bounds of the frames sum to the ratio times the execution gas limits.

An allowance for each frame is added. -/
theorem sum_frameStateBound (frames : List Frame) :
    (frames.map frameStateBound).sum =
      frameStateRatio * (frames.map fun f => f.limits.execution.toNat).sum +
        frames.length * frameStateAllowance := by
  induction frames with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, frameStateBound]
    rw [Nat.mul_add, Nat.add_mul]
    omega

/-- The state gas of the receipts of a valid frame transaction is within its ratio and allowances.

It is at most the ratio times the cap of EIP-7825, plus an allowance for each of 64 frames.

It needs each run of a frame to record at most the bound of the frame. -/
theorem processFrameTransaction_stateGas_le_ratio {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput} {chainId : UInt64}
    (hCheck : checkFrameTransaction fork chainId env.tx = .ok validation)
    (hframe : ∀ index frame run outcome,
      executeFrame fork blockEnv env fees.gasPrice precompiles index frame run = .ok outcome →
        outcome.receipt.gasUsed.state ≤ frameStateBound frame)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    (out.receipts.map (·.gasUsed.state)).sum ≤
      frameStateRatio * TX_MAX_GAS_LIMIT + MAX_FRAMES * frameStateAllowance := by
  have hsum := processFrameTransaction_stateGas_le_sum hframe h
  rw [sum_frameStateBound] at hsum
  -- The static rules hold the frames to 64 and their execution gas limits to the cap.
  obtain ⟨-, hLen, -, -, -, -, -, -, -, hCap, -, -⟩ :=
    validateFrameTransaction_ok (validateFrameTransaction_of_check hCheck)
  unfold executionLimits at hCap
  have hExec : frameStateRatio * (env.tx.frames.map fun f => f.limits.execution.toNat).sum ≤
      frameStateRatio * TX_MAX_GAS_LIMIT := Nat.mul_le_mul_left _ (by omega)
  have hFrames : env.tx.frames.length * frameStateAllowance ≤ MAX_FRAMES * frameStateAllowance :=
    Nat.mul_le_mul_right _ hLen
  omega

/-! ## One frame -/

/-- The state gas of a nonce consumption is at most its allowance, with at most 16 nonce keys. -/
theorem nonceStateGas_le {state : TransactionState} {tx : FrameTransaction}
    (hKeys : tx.nonceKeys.length ≤ MAX_NONCE_KEYS) :
    nonceStateGas state tx ≤ frameApprovalAllowance := by
  unfold nonceStateGas frameApprovalAllowance
  have hCount : countFirstUses state tx ≤ MAX_NONCE_KEYS :=
    Nat.le_trans (List.length_filter_le _ _) hKeys
  have := Nat.mul_le_mul_left STORAGE_SET_STATE_GAS hCount
  split
  · split <;> omega
  · rw [Nat.mul_comm MAX_NONCE_KEYS]
    omega

/-- An approval draws from the pool at most the state gas of a nonce consumption. -/
theorem attemptApproval_pool_ge {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    pool - nonceStateGas state view.env.tx ≤ pool' := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨-, rfl, -⟩ := h
       omega)

/-- The default code of a `VERIFY` frame draws from the pool at most its approval allowance. -/
theorem defaultVerifyCode_pool_ge {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {frame : Frame}
    (hKeys : view.env.tx.nonceKeys.length ≤ MAX_NONCE_KEYS)
    (h : defaultVerifyCode fork state view pool st frame = .approved state' pool' st') :
    pool ≤ pool' + frameApprovalAllowance := by
  obtain ⟨scope, h⟩ := defaultVerifyCode_approved h
  have := attemptApproval_pool_ge h
  have := nonceStateGas_le (state := state) hKeys
  omega

/-- The first frame of a frame keeps the state gas of the frame as its baseline.

Its pool lacks at most the state gas of one new account.

It holds at most the gas of the message. -/
theorem prepareFirstFrame_frameMeter {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork FrameGasMeter} {target : Address}
    (htarget : message.target = some target)
    (h : prepareFirstFrame chainId message state substate [] paid = .ok first) :
    first.meter.baseline = message.reservoir ∧
      message.reservoir ≤ first.meter.pool + NEW_ACCOUNT_STATE_GAS ∧
      first.meter.gasLeft ≤ message.gas := by
  obtain ⟨done, hdone, read, meter, code, -, hmeter, -, hfirst⟩ :=
    prepareFirstFrame_call_eq_ok htarget h
  -- No authorization runs, so the meter is the one that the message starts with.
  have hstart : done.meter = ⟨message.gas, message.reservoir, message.reservoir⟩ := by
    simp only [applyAuthorizations, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hdone
    rw [← hdone]
    rfl
  have hm : meter.baseline = message.reservoir ∧
      message.reservoir ≤ meter.pool + NEW_ACCOUNT_STATE_GAS ∧ meter.gasLeft ≤ message.gas := by
    split at hmeter
    · simp only [GasMeter.chargeState, FrameGasMeter.chargeState, GasMeter.commit, hstart] at hmeter
      split at hmeter
      · cases hmeter
      · cases hmeter
        dsimp only
        omega
    · subst hmeter
      simp only [GasMeter.commit, hstart]
      exact ⟨trivial, Nat.le_add_right _ _, Nat.le_refl _⟩
  rcases hfirst with ⟨-, rfl⟩ | ⟨delegate, meter', code', -, hcharge, -, rfl⟩
  · exact hm
  · split at hcharge
    · simp only [GasMeter.charge] at hcharge
      split at hcharge
      · cases hcharge
      · cases hcharge
        dsimp only [FirstFrame.ofMeter]
        omega
    · subst hcharge
      exact hm

/-- Each message of a frame at `fork` draws from its pool at most a ratio of its execution gas.

The pool counts up to the baseline of its meter, and an approval may draw its allowance on top.

Its transaction has at most 16 nonce keys. -/
def MessagesStatePaid (fork : Fork) : Prop :=
  ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : FrameGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (ended : { evm : Evm fork FrameGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }),
    (∀ view, message.txEnv.frame = some view → view.env.tx.nonceKeys.length ≤ MAX_NONCE_KEYS) →
    processMessage fork message state substate meter held = .ok ended →
      min meter.pool meter.baseline + frameStateRatio * ended.val.gas.gasLeft ≤
        min ended.val.gas.pool ended.val.gas.baseline + frameStateRatio * meter.gasLeft +
          frameApprovalAllowance

/-- When each message of a frame draws at most its ratio, each frame records at most its bound. -/
theorem frameStatePaid_of_messages (paid : MessagesStatePaid fork) : FrameStatePaid fork := by
  intro blockEnv env gasPrice precompiles index frame run outcome hKeys h
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  generalize hbudget : frame.limits.execution.toNat = budget at h
  generalize hstate : frame.limits.state.toNat = stateBudget at h
  have hBound : frameStateRatio * budget + frameStateAllowance ≤ frameStateBound frame := by
    rw [frameStateBound, hbudget]
    exact Nat.le_refl _
  unfold frameStateAllowance at hBound
  -- A proof frame records no state gas.
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact Nat.zero_le _
  split at h
  · cases h
    exact Nat.zero_le _
  split at h
  · split at h
    · -- The default code of a `VERIFY` frame draws at most its approval allowance.
      rename_i hverify
      cases h
      have := defaultVerifyCode_pool_ge hKeys hverify
      dsimp only
      omega
    · cases h
      exact Nat.zero_le _
    · cases h
      exact Nat.zero_le _
    · cases h
  split at h
  · cases h
    exact Nat.zero_le _
  split at h
  · split at h
    · cases h
    · cases h
      exact Nat.zero_le _
  · rename_i first hfirst
    obtain ⟨ended, hrun, h⟩ := bind_ok_iff.mp h
    split at h
    · -- The call of the frame starts with the state gas of the frame, and its execution gas.
      obtain ⟨hbase, hpool, hgas⟩ :=
        prepareFirstFrame_frameMeter (target := env.tx.resolveTarget frame) rfl hfirst
      change first.meter.baseline = frame.limits.state.toNat at hbase
      change frame.limits.state.toNat ≤ _ at hpool
      change first.meter.gasLeft ≤ frame.limits.execution.toNat - _ at hgas
      have hKeys' : ∀ view, first.message.txEnv.frame = some view →
          view.env.tx.nonceKeys.length ≤ MAX_NONCE_KEYS := by
        rw [txEnv_prepareFirstFrame hfirst]
        intro view hview
        cases Option.some.inj hview
        exact hKeys
      have hp := paid _ _ _ _ _ ended hKeys' hrun
      have hmul : frameStateRatio * first.meter.gasLeft ≤ frameStateRatio * budget :=
        Nat.mul_le_mul_left _ (by omega)
      have hmin1 := Nat.min_le_left ended.val.gas.pool ended.val.gas.baseline
      have hmin0 : stateBudget - NEW_ACCOUNT_STATE_GAS ≤
          min first.meter.pool first.meter.baseline := by
        rw [Nat.le_min]
        omega
      split at h
      -- The set-delegate operation records none when it rolls back.
      --
      -- Its write pays its state gas within the ratio of the execution gas that it charges.
      · split at h
        · cases h
          exact Nat.zero_le _
        · cases h
          exact Nat.zero_le _
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, -, -, hwrite, -, hcharge, hpool', -⟩ := setDelegateOperation_eq_written hw
          have hmul2 : frameStateRatio * SETSELFDELEGATE_WRITE_GAS ≤
              frameStateRatio * GasMeter.gasLeft ended.val.gas := Nat.mul_le_mul_left _ hwrite
          have hc : NEW_ACCOUNT_STATE_GAS + AUTH_BASE_STATE_GAS ≤
              frameStateRatio * SETSELFDELEGATE_WRITE_GAS := by
            simp [frameStateRatio_eq, NEW_ACCOUNT_STATE_GAS, AUTH_BASE_STATE_GAS,
              STATE_BYTES_PER_NEW_ACCOUNT, STATE_BYTES_PER_AUTH_BASE, CPSB,
              SETSELFDELEGATE_WRITE_GAS, ACCOUNT_WRITE]
          have hle : (if (ended.val.state.writePendingCode fork).isAccountAlive env.tx.sender then
              0 else NEW_ACCOUNT_STATE_GAS) ≤ NEW_ACCOUNT_STATE_GAS := by
            split <;> omega
          dsimp only [GasMeter.reservoir, GasMeter.gasLeft] at hpool' hcharge hmul2 ⊢
          omega
      cases h
      dsimp only [GasMeter.reservoir]
      omega
    · cases h
      exact Nat.zero_le _

/-- Each message of a frame draws from its pool at most a ratio of its execution gas, at any fork.

Its pool, up to its baseline, drops by at most 8160 per unit of execution gas it spends.

An approval may draw its allowance on top, once. -/
theorem messagesStatePaid : MessagesStatePaid fork := by
  intro message state substate meter held ended hKeys h
  obtain ⟨-, -, -, hp⟩ :=
    processMessage_messageStatePaid (allowance := frameApprovalAllowance) h
      (fun view hv _ => nonceStateGas_le (hKeys view hv))
  rw [frameStateRatio_eq]
  -- The payer that the message passes on counts at most one allowance.
  have h1 : endedPayer substate ended.val ≤ 1 := by
    unfold endedPayer payerSet substatePayer
    split <;> split <;> omega
  have := Nat.mul_le_mul_left frameApprovalAllowance h1
  generalize frameApprovalAllowance * substatePayer substate = x at *
  generalize frameApprovalAllowance * endedPayer substate ended.val = y at *
  omega

/-- Each run of a frame at `fork` records at most the bound of the frame in state gas. -/
theorem frameStatePaid : FrameStatePaid fork :=
  frameStatePaid_of_messages messagesStatePaid

end EthLib.Execution.Transactions
