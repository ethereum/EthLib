module

public import EthLib.Execution.Proofs.Evm.FrameApproval
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the default code of a `VERIFY` frame

A `VERIFY` frame whose target has no code runs the default code, which checks a secp256k1 claim.

The proofs give its refused, halted and approved outcomes, and the receipt of each one.

Source: [EIP-8141][eip-8141] ([Behavior][behavior], Default code) and [EIP-8250][eip-8250].

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#default-code
[behavior]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#nonce-consumption
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## Scope bits of frame flags -/

/-- The approval scope of `flags` is zero exactly when neither payment nor execution is set. -/
theorem _root_.EthLib.Execution.FrameTransactions.FrameFlags.toNat_mod_four_eq_zero_iff
    (flags : FrameFlags) :
    flags.toNat % 4 = 0 ↔ flags.approvePayment = false ∧ flags.approveExecution = false := by
  cases flags with
  | mk p e b => cases p <;> cases e <;> cases b <;> decide

/-- Bit `0` of the approval scope of `flags` is its payment flag. -/
theorem _root_.EthLib.Execution.FrameTransactions.FrameFlags.testBit_zero_toNat_mod_four
    (flags : FrameFlags) :
    (flags.toNat % 4).testBit 0 = flags.approvePayment := by
  cases flags with
  | mk p e b => cases p <;> cases e <;> cases b <;> decide

/-- Bit `1` of the approval scope of `flags` is its execution flag. -/
theorem _root_.EthLib.Execution.FrameTransactions.FrameFlags.testBit_one_toNat_mod_four
    (flags : FrameFlags) :
    (flags.toNat % 4).testBit 1 = flags.approveExecution := by
  cases flags with
  | mk p e b => cases p <;> cases e <;> cases b <;> decide

/-- Recording an account read leaves the state gas of the nonce consumption unchanged. -/
theorem _root_.EthLib.Execution.Evm.nonceStateGas_recordAccountRead
    (state : TransactionState) (address : Address) (tx : FrameTransaction) :
    nonceStateGas (state.recordAccountRead address) tx = nonceStateGas state tx := by
  simp only [nonceStateGas, countFirstUses, currentNonceSeq,
    TransactionState.isAccountAlive_recordAccountRead,
    TransactionState.getStorage_recordAccountRead]
  rfl

/-! ## The outcome -/

/-- The default code refuses exactly on zero scope, non-empty data, no claim or a refused approval.
-/
theorem defaultVerifyCode_eq_refused_iff {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame} :
    defaultVerifyCode fork state view pool st frame = .refused ↔
      frame.flags.toNat % 4 = 0 ∨
      frame.data.size ≠ 0 ∨
      view.env.provesWordClaim SECP256K1_VERIFIER.toU256 (view.env.tx.resolveTarget frame).toU256
        (U256.fromBeBytes view.env.signatureHash) = false ∨
      attemptApproval fork state view pool st (frame.flags.toNat % 4) = .refused := by
  unfold defaultVerifyCode
  dsimp only
  by_cases hscope : frame.flags.toNat % 4 = 0
  · simp [hscope]
  by_cases hdata : frame.data.size ≠ 0
  · simp [hscope, hdata]
  cases view.env.provesWordClaim SECP256K1_VERIFIER.toU256
      (view.env.tx.resolveTarget frame).toU256 (U256.fromBeBytes view.env.signatureHash) <;>
    simp [hscope, hdata]

/-- The default code of a `VERIFY` frame refuses a frame whose approval scope is zero. -/
theorem defaultVerifyCode_eq_refused_of_scope_zero {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame} (hscope : frame.flags.toNat % 4 = 0) :
    defaultVerifyCode fork state view pool st frame = .refused :=
  defaultVerifyCode_eq_refused_iff.mpr (.inl hscope)

/-- The default code of a `VERIFY` frame refuses a frame with non-empty data. -/
theorem defaultVerifyCode_eq_refused_of_data_nonempty {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame} (hdata : frame.data.size ≠ 0) :
    defaultVerifyCode fork state view pool st frame = .refused :=
  defaultVerifyCode_eq_refused_iff.mpr (.inr (.inl hdata))

/-- The default code halts exactly when its checks pass and the approval halts. -/
theorem defaultVerifyCode_eq_halted_iff {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame} :
    defaultVerifyCode fork state view pool st frame = .halted ↔
      frame.flags.toNat % 4 ≠ 0 ∧
      frame.data.size = 0 ∧
      view.env.provesWordClaim SECP256K1_VERIFIER.toU256 (view.env.tx.resolveTarget frame).toU256
        (U256.fromBeBytes view.env.signatureHash) = true ∧
      attemptApproval fork state view pool st (frame.flags.toNat % 4) = .halted := by
  unfold defaultVerifyCode
  dsimp only
  by_cases hscope : frame.flags.toNat % 4 = 0
  · simp [hscope]
  by_cases hdata : frame.data.size ≠ 0
  · simp [hscope, hdata]
  cases hclaim : view.env.provesWordClaim SECP256K1_VERIFIER.toU256
      (view.env.tx.resolveTarget frame).toU256 (U256.fromBeBytes view.env.signatureHash)
  · simp [hscope, hdata]
  · have hzero : frame.data.size = 0 := by omega
    simp [hscope, hzero]

/-- The default code approves exactly when its checks pass and the approval succeeds. -/
theorem defaultVerifyCode_eq_approved_iff {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {frame : Frame} :
    defaultVerifyCode fork state view pool st frame = .approved state' pool' st' ↔
      frame.flags.toNat % 4 ≠ 0 ∧
      frame.data.size = 0 ∧
      view.env.provesWordClaim SECP256K1_VERIFIER.toU256 (view.env.tx.resolveTarget frame).toU256
        (U256.fromBeBytes view.env.signatureHash) = true ∧
      attemptApproval fork state view pool st (frame.flags.toNat % 4) =
        .approved state' pool' st' := by
  unfold defaultVerifyCode
  dsimp only
  by_cases hscope : frame.flags.toNat % 4 = 0
  · simp [hscope]
  by_cases hdata : frame.data.size ≠ 0
  · simp [hscope, hdata]
  cases hclaim : view.env.provesWordClaim SECP256K1_VERIFIER.toU256
      (view.env.tx.resolveTarget frame).toU256 (U256.fromBeBytes view.env.signatureHash)
  · simp [hscope, hdata]
  · have hzero : frame.data.size = 0 := by omega
    simp [hscope, hzero]

/-- An execution-only default `VERIFY` frame approves execution without spending state gas. -/
theorem defaultVerifyCode_eq_approved_of_noPayment {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame}
    (hframe : view.frame? = some frame)
    (hnoPay : frame.flags.approvePayment = false)
    (hexec : frame.flags.approveExecution = true)
    (hdata : frame.data.size = 0)
    (hclaim : view.env.provesWordClaim SECP256K1_VERIFIER.toU256
      (view.env.tx.resolveTarget frame).toU256 (U256.fromBeBytes view.env.signatureHash) = true)
    (hnot : st.senderApproved = false)
    (hsender : view.env.tx.resolveTarget frame = view.env.tx.sender) :
    defaultVerifyCode fork state view pool st frame =
      .approved state pool { st with senderApproved := true } := by
  have hscope : frame.flags.toNat % 4 = 2 := by
    cases hfl : frame.flags with
    | mk p e b =>
      simp only [hfl] at hnoPay hexec
      subst hnoPay hexec
      cases b <;> decide
  refine defaultVerifyCode_eq_approved_iff.mpr ⟨by omega, hdata, hclaim, ?_⟩
  rw [hscope]
  exact attemptApproval_eq_approved_of_noPayment hframe hexec hnot hsender

/-- A payment default `VERIFY` frame consumes nonces, collects escrow, and records the payer. -/
theorem defaultVerifyCode_eq_approved_of_payment {state state1 state2 : TransactionState}
    {view : FrameView} {pool : Nat} {st : FrameTxState} {frame : Frame}
    (hframe : view.frame? = some frame)
    (hpay : frame.flags.approvePayment = true)
    (hdata : frame.data.size = 0)
    (hclaim : view.env.provesWordClaim SECP256K1_VERIFIER.toU256
      (view.env.tx.resolveTarget frame).toU256 (U256.fromBeBytes view.env.signatureHash) = true)
    (hexec : frame.flags.approveExecution = true →
      st.senderApproved = false ∧ view.env.tx.resolveTarget frame = view.env.tx.sender)
    (hpayer : st.payer = none)
    (horder : st.senderApproved = true ∨ frame.flags.approveExecution = true)
    (hbal : view.env.maxCost ≤
      (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat)
    (hnonce : view.env.tx.nonceKeys.isEmpty = true →
      (state.getAccount view.env.tx.sender).nonce < MAX_NONCE_SEQ)
    (hpool : nonceStateGas state view.env.tx ≤ pool)
    (hconsume : consumeNonceSet fork state view.env.tx = .ok state1)
    (hsetBal : state1.setAccountBalance fork (view.env.tx.resolveTarget frame)
      (BitVec.ofNat 256
        ((state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
          view.env.maxCost)) = .ok state2) :
    defaultVerifyCode fork state view pool st frame =
      .approved state2 (pool - nonceStateGas state view.env.tx)
        { (if frame.flags.approveExecution then { st with senderApproved := true } else st) with
          payer := some (view.env.tx.resolveTarget frame) } := by
  have hscopeNe : frame.flags.toNat % 4 ≠ 0 := by
    intro h0
    have := (FrameFlags.toNat_mod_four_eq_zero_iff frame.flags).mp h0
    rw [hpay] at this
    cases this.1
  have h3 : frame.flags.toNat % 4 ≤ 3 := by omega
  have hbit0 : (frame.flags.toNat % 4).testBit 0 = true := by
    rw [FrameFlags.testBit_zero_toNat_mod_four, hpay]
  have hbit1 : (frame.flags.toNat % 4).testBit 1 = frame.flags.approveExecution :=
    FrameFlags.testBit_one_toNat_mod_four frame.flags
  refine defaultVerifyCode_eq_approved_iff.mpr ⟨hscopeNe, hdata, hclaim, ?_⟩
  have hres := attemptApproval_eq_approved_of_payment hframe h3 hbit0 hpay
    (fun he => by
      rw [hbit1] at he
      exact ⟨he, hexec he⟩)
    hpayer (by rw [hbit1]; exact horder) hbal hnonce hpool hconsume hsetBal
  simpa only [hbit1] using hres

/-! ## Frame execution -/

/-- A non-proof frame that cannot pay its target access halts before reading its target. -/
theorem executeFrame_of_lt_access {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} (hmode : frame.mode ≠ .proof)
    (hlt : frame.limits.execution.toNat <
      accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run)) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨failedReceipt frame.limits.execution.toNat, 0, run⟩ := by
  unfold executeFrame
  simp only [hmode, ↓reduceIte, hlt, pure, Except.pure]

/-- A default-code `VERIFY` frame that pays its target access returns what the default code gives.

Its target is no precompile and no protocol verifier, and holds the empty code hash. -/
theorem executeFrame_eq_of_defaultVerify {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hmode : frame.mode = .verify)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hnotVer : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH)
    (hbudget : accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      match defaultVerifyCode fork (run.state.recordAccountRead (env.tx.resolveTarget frame))
          ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame with
      | .approved state pool st =>
        .ok ⟨⟨.success,
          ⟨accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run),
           frame.limits.state.toNat - pool⟩, []⟩, 0,
          { run with
            state := state, st := st,
            journal := { run.journal with
              warmAddresses :=
                (frameWarm fork blockEnv run).insert (env.tx.resolveTarget frame) } }⟩
      | .refused =>
        .ok ⟨⟨.failure,
          ⟨accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run), 0⟩,
          []⟩, 0, { run with state := run.state.recordAccountRead (env.tx.resolveTarget frame) }⟩
      | .halted =>
        .ok ⟨failedReceipt frame.limits.execution.toNat, 0,
          { run with state := run.state.recordAccountRead (env.tx.resolveTarget frame) }⟩
      | .aborted e => .error (.state e) := by
  have hnotLt : ¬frame.limits.execution.toNat <
      accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) :=
    Nat.not_lt.mpr hbudget
  unfold executeFrame
  simp only [hnotLt, hmode, hnotPre, hnotVer,
    TransactionState.getAccount_recordAccountRead, hcode, Bool.not_false, and_self, ↓reduceIte,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases defaultVerifyCode fork (run.state.recordAccountRead (env.tx.resolveTarget frame))
      ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame <;> rfl

/-- A refused default-code `VERIFY` frame fails and charges only target access.

It uses no state gas and leaves account state unchanged beyond the read of its target. -/
theorem executeFrame_defaultVerify_refused {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hmode : frame.mode = .verify)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hnotVer : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH)
    (hbudget : accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    (href : defaultVerifyCode fork (run.state.recordAccountRead (env.tx.resolveTarget frame))
      ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame = .refused) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨⟨.failure,
        ⟨accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run), 0⟩,
        []⟩, 0,
        { run with state := run.state.recordAccountRead (env.tx.resolveTarget frame) }⟩ := by
  rw [executeFrame_eq_of_defaultVerify hmode hnotPre hnotVer hcode hbudget, href]

/-- A halted default-code `VERIFY` frame consumes its full execution budget and no state gas.

It leaves account state unchanged beyond the read of its target. -/
theorem executeFrame_defaultVerify_halted {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hmode : frame.mode = .verify)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hnotVer : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH)
    (hbudget : accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    (hhalt : defaultVerifyCode fork (run.state.recordAccountRead (env.tx.resolveTarget frame))
      ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame = .halted) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨failedReceipt frame.limits.execution.toNat, 0,
        { run with state := run.state.recordAccountRead (env.tx.resolveTarget frame) }⟩ := by
  rw [executeFrame_eq_of_defaultVerify hmode hnotPre hnotVer hcode hbudget, hhalt]

/-- An execution-only default-code `VERIFY` frame approves execution and charges target access.

It charges no state gas, emits no logs, gives zero refund, and warms its target.

It leaves account state unchanged beyond the read of its target. -/
theorem executeFrame_defaultVerify_approved_execution {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun}
    (hmode : frame.mode = .verify)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hnotVer : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH)
    (hbudget : accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    (hframe : env.tx.frames[index]? = some frame)
    (hnoPay : frame.flags.approvePayment = false)
    (hexec : frame.flags.approveExecution = true)
    (hdata : frame.data.size = 0)
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 (env.tx.resolveTarget frame).toU256
      (U256.fromBeBytes env.signatureHash) = true)
    (hnot : run.st.senderApproved = false)
    (hsender : env.tx.resolveTarget frame = env.tx.sender) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨⟨.success,
        ⟨accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run), 0⟩,
        []⟩, 0,
        { run with
          state := run.state.recordAccountRead (env.tx.resolveTarget frame),
          st := { run.st with senderApproved := true },
          journal := { run.journal with
            warmAddresses :=
              (frameWarm fork blockEnv run).insert (env.tx.resolveTarget frame) } }⟩ := by
  rw [executeFrame_eq_of_defaultVerify hmode hnotPre hnotVer hcode hbudget]
  have happ := defaultVerifyCode_eq_approved_of_noPayment (fork := fork)
    (state := run.state.recordAccountRead (env.tx.resolveTarget frame))
    (view := ⟨env, index, run.receipts⟩) (pool := frame.limits.state.toNat) (st := run.st)
    (frame := frame) hframe hnoPay hexec hdata hclaim hnot hsender
  rw [happ]
  simp only [Nat.sub_self]

/-- A payment default-code `VERIFY` frame charges target access and the nonce state gas.

It consumes nonces, collects escrow, records the payer, emits no logs and warms its target.

Its nonce consumption and escrow run on the state after the read of the target. -/
theorem executeFrame_defaultVerify_approved_payment {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {state1 state2 : TransactionState}
    (hmode : frame.mode = .verify)
    (hnotPre : env.tx.resolveTarget frame ∉ precompileAddresses fork)
    (hnotVer : isProtocolVerifier fork (env.tx.resolveTarget frame) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH)
    (hbudget : accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    (hframe : env.tx.frames[index]? = some frame)
    (hpay : frame.flags.approvePayment = true)
    (hdata : frame.data.size = 0)
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 (env.tx.resolveTarget frame).toU256
      (U256.fromBeBytes env.signatureHash) = true)
    (hexec : frame.flags.approveExecution = true →
      run.st.senderApproved = false ∧ env.tx.resolveTarget frame = env.tx.sender)
    (hpayer : run.st.payer = none)
    (horder : run.st.senderApproved = true ∨ frame.flags.approveExecution = true)
    (hbal : env.maxCost ≤
      (run.state.getAccount (env.tx.resolveTarget frame)).balance.toNat)
    (hnonce : env.tx.nonceKeys.isEmpty = true →
      (run.state.getAccount env.tx.sender).nonce < MAX_NONCE_SEQ)
    (hpool : nonceStateGas run.state env.tx ≤ frame.limits.state.toNat)
    (hconsume : consumeNonceSet fork (run.state.recordAccountRead (env.tx.resolveTarget frame))
      env.tx = .ok state1)
    (hsetBal : state1.setAccountBalance fork (env.tx.resolveTarget frame)
      (BitVec.ofNat 256
        ((run.state.getAccount (env.tx.resolveTarget frame)).balance.toNat - env.maxCost)) =
      .ok state2) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨⟨.success,
        ⟨accountAccessCost fork (env.tx.resolveTarget frame ∉ frameWarm fork blockEnv run),
         nonceStateGas run.state env.tx⟩,
        []⟩, 0,
        { run with
          state := state2,
          st := { (if frame.flags.approveExecution then { run.st with senderApproved := true }
            else run.st) with payer := some (env.tx.resolveTarget frame) },
          journal := { run.journal with
            warmAddresses :=
              (frameWarm fork blockEnv run).insert (env.tx.resolveTarget frame) } }⟩ := by
  rw [executeFrame_eq_of_defaultVerify hmode hnotPre hnotVer hcode hbudget]
  have happ := defaultVerifyCode_eq_approved_of_payment (fork := fork)
    (state := run.state.recordAccountRead (env.tx.resolveTarget frame))
    (view := ⟨env, index, run.receipts⟩) (pool := frame.limits.state.toNat) (st := run.st)
    (frame := frame) hframe hpay hdata hclaim hexec hpayer horder
    (by rw [TransactionState.getAccount_recordAccountRead]; exact hbal)
    (fun h => by rw [TransactionState.getAccount_recordAccountRead]; exact hnonce h)
    (by rw [nonceStateGas_recordAccountRead]; exact hpool) hconsume
    (by rw [TransactionState.getAccount_recordAccountRead]; exact hsetBal)
  rw [happ, nonceStateGas_recordAccountRead]
  dsimp only
  have hstate : frame.limits.state.toNat -
      (frame.limits.state.toNat - nonceStateGas run.state env.tx) =
      nonceStateGas run.state env.tx := by omega
  rw [hstate]

end EthLib.Execution.Transactions
