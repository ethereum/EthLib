module

public import EthLib.Execution.Proofs.Transactions.EcdsaDisabledKept
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the set-delegate operation of the default code

The default code of a `SENDER` frame to the sender can give it an indicator of EIP-7851.

The write sets the code of the sender to that indicator, and changes no other account.

It leaves the key of the sender disabled.

It runs only at an empty code hash, so never for an account whose key is already disabled.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#set-delegate-operation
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
      env.hasClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
        (U256.fromBeBytes env.signatureHash) = true ∧
      SETSELFDELEGATE_WRITE_GAS ≤ gasLeft ∧ gasLeft' = gasLeft - SETSELFDELEGATE_WRITE_GAS ∧
      (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS ≤ pool ∧
      pool' = pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
        AUTH_BASE_STATE_GAS) ∧
      state.setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' := by
  unfold setDelegateOperation at h
  dsimp only at h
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
  cases hclaim : env.hasClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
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
  dsimp only at h
  by_cases hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH
  rotate_left
  · rw [dite_eq_right hsize] at h
    cases h
  rw [dite_eq_left hsize] at h
  by_cases hzero : setDelegateAddress frame.data hsize = NULL_ADDRESS
  · rw [ite_eq_left hzero] at h
    cases h
  rw [ite_eq_right hzero] at h
  cases hclaim : env.hasClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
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

end EthLib.Execution.Transactions
