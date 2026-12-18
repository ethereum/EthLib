module

public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabledKept
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the set-delegate operation of the default code

The default code of a `SENDER` frame to the sender can give it an indicator of EIP-7851.

A frame with no value, its access paid and no precompile, reverts, halts, or writes that indicator.

The write sets the code of the sender to that indicator, and changes no other account.

It leaves the key of the sender disabled, and never runs once that key is disabled.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#set-delegate-operation
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## The outcome -/

/-- A written outcome sets the code of the sender to the indicator of the delegate in the data.

The data has its length, the delegate is not zero, and the transaction proves the claim.

The two pools pay their charges, which the outcome subtracts. -/
theorem setDelegateOperation_eq_written {state state' : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool gasLeft' pool' : Nat}
    (h : setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool') :
    ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
      env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
        (U256.fromBeBytes env.signatureHash) = true ∧
      SETSELFDELEGATE_WRITE_GAS ≤ gasLeft ∧ gasLeft' = gasLeft - SETSELFDELEGATE_WRITE_GAS ∧
      (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS ≤ pool ∧
      pool' = pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
        AUTH_BASE_STATE_GAS) ∧
      state.setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' := by
  unfold setDelegateOperation at h
  dsimp only [nonceStateGas] at h
  by_cases hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH
  rotate_left
  · rw [dite_eq_right hsize] at h
    cases h
  rw [dite_eq_left hsize] at h
  refine ⟨hsize, ?_⟩
  by_cases hzero : setDelegateAddress frame.data hsize = NULL_ADDRESS
  · rw [ite_eq_left hzero] at h
    cases h
  rw [ite_eq_right hzero] at h
  cases hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash)
  · simp only [hclaim, Bool.not_false, ↓reduceIte, reduceCtorEq] at h
  simp only [hclaim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  generalize (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) = c at h ⊢
  by_cases hpay : pool < c + AUTH_BASE_STATE_GAS ∨ gasLeft < SETSELFDELEGATE_WRITE_GAS
  · rw [ite_eq_left hpay] at h
    cases h
  rw [ite_eq_right hpay] at h
  cases hset : state.setCode fork env.tx.sender
      (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) with
  | error e =>
    rw [hset] at h
    cases h
  | ok written =>
    rw [hset] at h
    cases h
    exact ⟨hzero, rfl, by omega, rfl, by omega, rfl, rfl⟩

/-- The set-delegate operation never aborts, since a write of code cannot fail. -/
theorem setDelegateOperation_ne_aborted (state : TransactionState) (env : FrameTxEnv)
    (frame : Frame) (gasLeft pool : Nat) (e : StateError) :
    setDelegateOperation fork state env frame gasLeft pool ≠ .aborted e := by
  intro h
  unfold setDelegateOperation at h
  dsimp only [nonceStateGas] at h
  by_cases hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH
  rotate_left
  · rw [dite_eq_right hsize] at h
    cases h
  rw [dite_eq_left hsize] at h
  by_cases hzero : setDelegateAddress frame.data hsize = NULL_ADDRESS
  · rw [ite_eq_left hzero] at h
    cases h
  rw [ite_eq_right hzero] at h
  cases hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash)
  · simp only [hclaim, Bool.not_false, ↓reduceIte, reduceCtorEq] at h
  simp only [hclaim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  generalize (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) = c at h
  by_cases hpay : pool < c + AUTH_BASE_STATE_GAS ∨ gasLeft < SETSELFDELEGATE_WRITE_GAS
  · rw [ite_eq_left hpay] at h
    cases h
  rw [ite_eq_right hpay] at h
  -- A write of code never fails.
  obtain ⟨_, hset⟩ := TransactionState.setCode_isOk fork state env.tx.sender
    (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize))
  rw [hset] at h
  cases h

/-- The set-delegate operation reverts exactly when the data or the claim is wrong.

The data is wrong when it does not have its length or names the zero address.

The claim is wrong when the transaction does not prove the secp256k1 claim of the sender. -/
theorem setDelegateOperation_eq_reverted_iff {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} :
    setDelegateOperation fork state env frame gasLeft pool = .reverted ↔
      (∀ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = false) := by
  unfold setDelegateOperation
  dsimp only
  repeat' split
  all_goals simp_all

/-- The set-delegate operation reverts when the data does not have its length. -/
theorem setDelegateOperation_eq_reverted_of_size_ne {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} (hsize : frame.data.size ≠ SET_DELEGATE_DATA_LENGTH) :
    setDelegateOperation fork state env frame gasLeft pool = .reverted :=
  setDelegateOperation_eq_reverted_iff.mpr fun h => absurd h hsize

/-- The set-delegate operation reverts when the data names the zero address. -/
theorem setDelegateOperation_eq_reverted_of_zero {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    (hzero : setDelegateAddress frame.data hsize = NULL_ADDRESS) :
    setDelegateOperation fork state env frame gasLeft pool = .reverted :=
  setDelegateOperation_eq_reverted_iff.mpr fun _ => .inl hzero

/-- The set-delegate operation reverts when the transaction lacks the claim. -/
theorem setDelegateOperation_eq_reverted_of_provesWordClaim_eq_false {state : TransactionState}
    {env : FrameTxEnv} {frame : Frame} {gasLeft pool : Nat}
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = false) :
    setDelegateOperation fork state env frame gasLeft pool = .reverted :=
  setDelegateOperation_eq_reverted_iff.mpr fun _ => .inr hclaim

/-- The set-delegate operation halts exactly when the data and claim hold and a pool falls short.

The state gas pays the base cost of an authorization, plus a new account if the sender is dead.

The execution gas pays the write of the account. -/
theorem setDelegateOperation_eq_halted_iff {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} :
    setDelegateOperation fork state env frame gasLeft pool = .halted ↔
      ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = true ∧
        (pool < (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS ∨
          gasLeft < SETSELFDELEGATE_WRITE_GAS) := by
  unfold setDelegateOperation
  dsimp only [nonceStateGas]
  repeat' split
  all_goals simp_all

/-- The set-delegate operation writes exactly when the data, the claim and the pools hold. -/
theorem setDelegateOperation_eq_written_iff {state state' : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool gasLeft' pool' : Nat} :
    setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool' ↔
      ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = true ∧
        SETSELFDELEGATE_WRITE_GAS ≤ gasLeft ∧ gasLeft' = gasLeft - SETSELFDELEGATE_WRITE_GAS ∧
        (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS ≤ pool ∧
        pool' = pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS) ∧
        state.setCode fork env.tx.sender
          (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' := by
  refine ⟨setDelegateOperation_eq_written, ?_⟩
  intro h
  obtain ⟨hsize, hzero, hclaim, hgas, hgas', hpool, hpool', hset⟩ := h
  rw [hgas', hpool']
  unfold setDelegateOperation
  dsimp only [nonceStateGas]
  rw [dite_eq_left hsize, ite_eq_right hzero, hclaim, Bool.not_true,
    ite_eq_right Bool.false_ne_true]
  have hpay : ¬(pool < (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ∨ gasLeft < SETSELFDELEGATE_WRITE_GAS) := by omega
  rw [ite_eq_right hpay, hset]

/-- When the data, the claim and both gas pools suffice, the operation writes the indicator. -/
theorem setDelegateOperation_eq_written_of {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat}
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    (hgas : SETSELFDELEGATE_WRITE_GAS ≤ gasLeft)
    (hpool : (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ≤ pool) :
    ∃ state',
      state.setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' ∧
      setDelegateOperation fork state env frame gasLeft pool =
        .written state' (gasLeft - SETSELFDELEGATE_WRITE_GAS)
          (pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS)) := by
  obtain ⟨state', hset⟩ := TransactionState.setCode_isOk fork state env.tx.sender
    (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize))
  exact ⟨state', hset, setDelegateOperation_eq_written_iff.mpr
    ⟨hsize, hzero, hclaim, hgas, rfl, hpool, rfl, hset⟩⟩

/-! ## The write -/

/-- A written outcome gives the sender the hash of the indicator of the delegate in the data.

It keeps the record of every other account. -/
theorem getAccount_of_setDelegateOperation {state state' : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool gasLeft' pool' : Nat}
    (h : setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool') :
    ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      state'.getAccount env.tx.sender = { state.getAccount env.tx.sender with
        codeHash := keccak256 (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) } ∧
      ∀ other, other ≠ env.tx.sender →
        state'.getAccountOptional other = state.getAccountOptional other := by
  obtain ⟨hsize, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written h
  exact ⟨hsize, TransactionState.getAccount_setCode hset⟩

/-- A written outcome stores the indicator of the delegate in the data as the code of the sender.

No indicator may have the hash of the empty code. -/
theorem getCode_of_setDelegateOperation (nonempty : IndicatorsNotEmpty)
    {state state' : TransactionState} {env : FrameTxEnv} {frame : Frame}
    {gasLeft pool gasLeft' pool' : Nat}
    (h : setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool') :
    ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      state'.getCode (state'.getAccount env.tx.sender).codeHash =
        .ok (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) := by
  obtain ⟨hsize, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written h
  refine ⟨hsize, ?_⟩
  rw [(TransactionState.getAccount_setCode hset).1]
  exact TransactionState.getCode_setCode_self hset (nonempty _)

/-- A written outcome disables the key of the sender.

No indicator may have the hash of the empty code. -/
theorem ecdsaDisabled_of_setDelegateOperation (nonempty : IndicatorsNotEmpty)
    {state state' : TransactionState} {env : FrameTxEnv} {frame : Frame}
    {gasLeft pool gasLeft' pool' : Nat}
    (h : setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool') :
    EcdsaDisabled state' env.tx.sender := by
  obtain ⟨hsize, hcode⟩ := getCode_of_setDelegateOperation nonempty h
  exact ⟨_, hcode, isEcdsaDisabledDelegation_ecdsaDisabledIndicator _⟩

/-! ## When it runs -/

/-- The operation runs exactly from Hegotá in a `SENDER` frame to the sender, at empty code.

The sender is no precompile and no protocol verifier, and the data starts with the selector. -/
theorem runsSetDelegate_eq_true_iff {env : FrameTxEnv} {frame : Frame} {account : Account} :
    runsSetDelegate fork env frame account = true ↔
      .hegota ≤ fork ∧
      env.tx.resolveTarget frame ∉ precompileAddresses fork ∧
      isProtocolVerifier fork (env.tx.resolveTarget frame) = false ∧
      account.codeHash = EMPTY_CODE_HASH ∧
      frame.mode = .sender ∧
      env.tx.resolveTarget frame = env.tx.sender ∧
      4 ≤ frame.data.size ∧
      frame.data.extract 0 4 = SET_DELEGATE_SELECTOR := by
  simp only [runsSetDelegate, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, and_assoc]

/-- With no override of the precompiles, the sender of a set-delegate frame maps to none. -/
theorem isPrecompile_eq_false_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame}
    {account : Account} (h : runsSetDelegate fork env frame account = true) :
    ∀ address, some env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false := by
  obtain ⟨_, hnotPre, _, _, _, htarget, _, _⟩ := runsSetDelegate_eq_true_iff.mp h
  rintro _ ⟨⟩
  rw [htarget] at hnotPre
  exact isPrecompile_eq_false_of_not_mem_precompileAddresses hnotPre

/-- The operation runs only from Hegotá. -/
theorem hegota_le_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    (h : runsSetDelegate fork env frame account = true) : .hegota ≤ fork := by
  simp only [runsSetDelegate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- The operation runs only at a target with the hash of the empty code. -/
theorem codeHash_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    (h : runsSetDelegate fork env frame account = true) : account.codeHash = EMPTY_CODE_HASH := by
  simp only [runsSetDelegate, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

/-- The operation runs only in a `SENDER` frame to the sender. -/
theorem sender_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    (h : runsSetDelegate fork env frame account = true) :
    frame.mode = .sender ∧ env.tx.resolveTarget frame = env.tx.sender := by
  simp only [runsSetDelegate, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- The operation never runs for an account whose key is disabled.

Such an account holds an indicator, so its code hash is not that of the empty code. -/
theorem runsSetDelegate_eq_false_of_ecdsaDisabled {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} (disabled : EcdsaDisabled state (env.tx.resolveTarget frame)) :
    runsSetDelegate fork env frame (state.getAccount (env.tx.resolveTarget frame)) = false := by
  obtain ⟨code, hcode, hd⟩ := disabled
  cases hruns : runsSetDelegate fork env frame (state.getAccount (env.tx.resolveTarget frame))
  · rfl
  -- The code under the hash of the empty code is empty, which is no indicator.
  rw [codeHash_of_runsSetDelegate hruns] at hcode
  simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
  subst hcode
  simp [isEcdsaDisabledDelegation, DELEGATION_SIZE] at hd

/-- The operation never runs for a frame whose target has a disabled key where the frame starts.

The frame reads its target first, which changes no account. -/
theorem runsSetDelegate_eq_false_of_ecdsaDisabled_read {state : TransactionState}
    {env : FrameTxEnv} {frame : Frame}
    (disabled : EcdsaDisabled state (env.tx.resolveTarget frame)) :
    runsSetDelegate fork env frame
      ((state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)) = false := by
  rw [TransactionState.getAccount_recordAccountRead]
  exact runsSetDelegate_eq_false_of_ecdsaDisabled disabled

/-! ## Frame execution -/

/-- A set-delegate frame with no value that pays its target access runs the set-delegate operation.

Its call to empty code stops with no error and keeps all remaining execution and state gas. -/
theorem executeFrame_eq_of_runsSetDelegate {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame)) =
      true)
    (hvalue : frame.value = 0)
    (hbudget : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      match setDelegateOperation fork
          ((run.state.recordAccountRead env.tx.sender).writePendingCode fork) env frame
          (frame.limits.execution.toNat -
            accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run))
          frame.limits.state.toNat with
      | .reverted => .ok ⟨⟨.failure,
          ⟨accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run), 0⟩, []⟩, 0,
          { run with state := run.state.recordAccountRead env.tx.sender }⟩
      | .halted => .ok ⟨failedReceipt frame.limits.execution.toNat, 0,
          { run with state := run.state.recordAccountRead env.tx.sender }⟩
      | .aborted e => .error (.state e)
      | .written written gasLeft pool =>
          .ok ⟨⟨.success, ⟨frame.limits.execution.toNat - gasLeft,
            frame.limits.state.toNat - pool⟩, []⟩, 0,
            { run with
              state := written,
              journal := { run.journal with
                warmAddresses := (frameWarm fork blockEnv run).insert env.tx.sender } }⟩ := by
  obtain ⟨hfork, _, hnotVer, hcodeHash, hmode, htarget, _, _⟩ :=
    runsSetDelegate_eq_true_iff.mp hruns
  rw [htarget] at hnotVer
  let access := accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run)
  let state1 := run.state.recordAccountRead env.tx.sender
  have hnotProof : frame.mode ≠ .proof := by rw [hmode]; decide
  have hnotVerify : frame.mode ≠ .verify := by rw [hmode]; decide
  have hnotLt : ¬frame.limits.execution.toNat <
      accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) :=
    Nat.not_lt.mpr hbudget
  have hnotParis : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  have hcode : state1.getCode (state1.getAccount env.tx.sender).codeHash = .ok .empty := by
    rw [TransactionState.getAccount_recordAccountRead, ← htarget, hcodeHash]
    simp [TransactionState.getCode]
  have hgasEq : (frameCall fork blockEnv env gasPrice precompiles index frame
      { run with state := state1 }).1.gas = frame.limits.execution.toNat - access := by
    simp [frameCall, frameWarm, htarget, access]
  have hresEq : (frameCall fork blockEnv env gasPrice precompiles index frame
      { run with state := state1 }).1.reservoir = frame.limits.state.toNat := rfl
  have hfirst : prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
      (frameCall fork blockEnv env gasPrice precompiles index frame
        { run with state := state1 }).1 state1
      (frameCall fork blockEnv env gasPrice precompiles index frame
        { run with state := state1 }).2 []
      ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) =
      .ok (.ofMeter
        { (frameCall fork blockEnv env gasPrice precompiles index frame
            { run with state := state1 }).1 with code := .empty }
        state1
        (frameCall fork blockEnv env gasPrice precompiles index frame
          { run with state := state1 }).2
        0
        (GasMeter.commit (GasMeter.start (frame.limits.execution.toNat - access)
          frame.limits.state.toNat : FrameGasMeter))) := by
    have hprep := prepareFirstFrame_of_value_eq_zero (fork := fork) (Meter := FrameGasMeter)
      (chainId := blockEnv.chainId.toNat)
      (message := (frameCall fork blockEnv env gasPrice precompiles index frame
        { run with state := state1 }).1)
      (state := state1)
      (substate := (frameCall fork blockEnv env gasPrice precompiles index frame
        { run with state := state1 }).2)
      (paid := (∅ : Std.ExtTreeSet Address).insert env.tx.sender)
      (target := env.tx.sender) (c := .empty)
      (by simp [frameCall, htarget]) (by simp [frameCall, hvalue]) hcode
      (fun _ => delegatedAddress_empty)
    rw [hgasEq, hresEq, TransactionState.recordAccountRead_recordAccountRead] at hprep
    exact hprep
  let first := FirstFrame.ofMeter (fork := fork) (Meter := FrameGasMeter)
    { (frameCall fork blockEnv env gasPrice precompiles index frame
        { run with state := state1 }).1 with code := .empty }
    state1
    (frameCall fork blockEnv env gasPrice precompiles index frame
      { run with state := state1 }).2
    0
    (GasMeter.commit (GasMeter.start (frame.limits.execution.toNat - access)
      frame.limits.state.toNat : FrameGasMeter))
  have hplain : first.message.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [first, FirstFrame.ofMeter, frameCall, htarget, Option.filter, hnotVer]
  have hnoPre : precompileAddress fork first.message = none := by
    simp only [precompileAddress, first, FirstFrame.ofMeter, frameCall, htarget, Option.bind_some]
    cases hmap : precompiles env.tx.sender with
    | none => rfl
    | some address => simp [hpre address hmap]
  have hstart : startState fork first.message first.state = state1 := by
    simp [startState, hnotParis, first, FirstFrame.ofMeter]
  have hpm := Evm.Logic.processMessage_map_val (fork := fork) (Meter := FrameGasMeter)
    (message := first.message) (state := first.state) (substate := first.substate)
    (meter := first.meter) (held := first.held)
    (by simp [first, FirstFrame.ofMeter, frameCall, hvalue]) hplain hnoPre
    (Evm.Logic.runFrame_startFrame_of_code_empty (fork := fork) (Meter := FrameGasMeter) rfl)
  have hproc : ∃ ended,
      processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended ∧
      ended.val = advance { startFrame first.message state1 first.substate first.meter with
        running := false } := by
    cases hp : processMessage fork first.message first.state first.substate first.meter
        first.held with
    | error e =>
      rw [hp] at hpm
      cases hpm
    | ok ended =>
      rw [hp] at hpm
      refine ⟨ended, rfl, ?_⟩
      have heq := Except.ok.inj hpm
      simpa [rollbackOnError, advance, startFrame, hstart] using heq
  obtain ⟨ended, hproc, hended⟩ := hproc
  have hruns' : runsSetDelegate fork env frame (state1.getAccount env.tx.sender) = true := by
    simpa [state1, TransactionState.getAccount_recordAccountRead, htarget] using hruns
  unfold executeFrame
  simp only [htarget, hnotProof, ↓reduceIte, hnotLt, hnotVerify, false_and, hvalue, ne_eq,
    not_true_eq_false, bind, Except.bind, pure, Except.pure]
  rw [hfirst]
  dsimp only
  rw [hproc]
  dsimp only
  rw [hended]
  have hwarm : frameWarm fork blockEnv { run with state := state1 } = frameWarm fork blockEnv run :=
    rfl
  have hused : frame.limits.execution.toNat - (frame.limits.execution.toNat - access) = access := by
    omega
  simp only [advance, startFrame, first, FirstFrame.ofMeter, frameCall, hwarm, htarget,
    GasMeter.gasLeft, GasMeter.reservoir, GasMeter.commit, GasMeter.start, Option.isNone_none,
    ↓reduceIte, hruns', TransactionState.restoreTxState_self, throw, throwThe,
    MonadExceptOf.throw, hused, access, state1]
  rfl

/-- A set-delegate frame with wrong data or a missing claim fails and charges only target access.

It uses no state gas, keeps only the read of the sender, and does not warm the sender. -/
theorem executeFrame_setDelegate_reverted {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame)) =
      true)
    (hvalue : frame.value = 0)
    (hbudget : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    (hrev : ∀ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
      env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
        (U256.fromBeBytes env.signatureHash) = false) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨⟨.failure,
        ⟨accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run), 0⟩, []⟩,
        0, { run with state := run.state.recordAccountRead env.tx.sender }⟩ := by
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  rw [setDelegateOperation_eq_reverted_iff.mpr hrev]

/-- A set-delegate frame with valid data and claim halts when its state or execution gas is short.

It consumes its execution budget, uses no state gas, and keeps only the read of the sender. -/
theorem executeFrame_setDelegate_halted {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame)) =
      true)
    (hvalue : frame.value = 0)
    (hbudget : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- No code is pending when the frame starts.
    (hpending : run.state.pendingCode = ∅)
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    (hshort : frame.limits.state.toNat <
        (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS ∨
      frame.limits.execution.toNat -
        accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) <
        SETSELFDELEGATE_WRITE_GAS) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨failedReceipt frame.limits.execution.toNat, 0,
        { run with state := run.state.recordAccountRead env.tx.sender }⟩ := by
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  have hpend : (run.state.recordAccountRead env.tx.sender).pendingCode = ∅ := hpending
  rw [TransactionState.writePendingCode_of_pendingCode_eq_empty fork hpend]
  have hhalted : setDelegateOperation fork (run.state.recordAccountRead env.tx.sender) env frame
      (frame.limits.execution.toNat -
        accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run))
      frame.limits.state.toNat = .halted :=
    setDelegateOperation_eq_halted_iff.mpr
      ⟨hsize, hzero, hclaim,
        by rw [TransactionState.isAccountAlive_recordAccountRead]; exact hshort⟩
  rw [hhalted]

/-- A set-delegate frame with valid data, claim and gas writes the indicator of EIP-7851.

Its execution gas is the target access plus the write of the account.

Its state gas is the base cost of an authorization, plus a new account if the sender is dead.

It emits no logs, gives no refund, and warms the sender. -/
theorem executeFrame_setDelegate_written {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame)) =
      true)
    (hvalue : frame.value = 0)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- No code is pending when the frame starts.
    (hpending : run.state.pendingCode = ∅)
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    (hgas : SETSELFDELEGATE_WRITE_GAS ≤
      frame.limits.execution.toNat -
        accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run))
    (hpool : (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ≤ frame.limits.state.toNat) :
    ∃ written,
      (run.state.recordAccountRead env.tx.sender).setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok written ∧
      executeFrame fork blockEnv env gasPrice precompiles index frame run =
        .ok ⟨⟨.success,
          ⟨accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) +
              SETSELFDELEGATE_WRITE_GAS,
            (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
              AUTH_BASE_STATE_GAS⟩,
          []⟩, 0,
          { run with
            state := written,
            journal := { run.journal with
              warmAddresses := (frameWarm fork blockEnv run).insert env.tx.sender } }⟩ := by
  -- The write gas is not zero, so the budget also pays the target access.
  have hbudget : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat := by
    have hwrite : 0 < SETSELFDELEGATE_WRITE_GAS := by decide
    omega
  have hpend : (run.state.recordAccountRead env.tx.sender).pendingCode = ∅ := hpending
  have hpool' : (if (run.state.recordAccountRead env.tx.sender).isAccountAlive env.tx.sender
      then 0 else NEW_ACCOUNT_STATE_GAS) + AUTH_BASE_STATE_GAS ≤ frame.limits.state.toNat := by
    rw [TransactionState.isAccountAlive_recordAccountRead]
    exact hpool
  obtain ⟨written, hset, hop⟩ := setDelegateOperation_eq_written_of (fork := fork)
    (state := run.state.recordAccountRead env.tx.sender) (env := env) (frame := frame)
    (gasLeft := frame.limits.execution.toNat -
      accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run))
    (pool := frame.limits.state.toNat) hsize hzero hclaim hgas hpool'
  refine ⟨written, hset, ?_⟩
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  rw [TransactionState.writePendingCode_of_pendingCode_eq_empty fork hpend, hop]
  rw [TransactionState.isAccountAlive_recordAccountRead]
  dsimp only
  have hexec : frame.limits.execution.toNat -
      (frame.limits.execution.toNat -
        accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) -
        SETSELFDELEGATE_WRITE_GAS) =
      accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) +
        SETSELFDELEGATE_WRITE_GAS := by omega
  have hstate : frame.limits.state.toNat -
      (frame.limits.state.toNat -
        ((if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS)) =
      (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
        AUTH_BASE_STATE_GAS := by omega
  rw [hexec, hstate]

end EthLib.Execution.Transactions
