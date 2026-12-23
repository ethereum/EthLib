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

The write disables the ECDSA key of the sender.

A keyed sender can also replace its indicator, after a fresh check of its stored key.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#set-delegate-operation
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

/-! ## Precompile dispatch -/

/-- The frame's precompile check agrees with the message call for every precompile map. -/
theorem frameHasPrecompile_eq_precompileAddress {message : Message fork} {target : Address}
    (h : message.codeAddress = some target) :
    frameHasPrecompile fork message.txEnv.precompiles target =
      (precompileAddress fork message).isSome := by
  simp only [frameHasPrecompile, precompileAddress, h, Option.bind_some]
  cases message.txEnv.precompiles target with
  | none => rfl
  | some address => cases h : Precompiles.isPrecompile fork address.toU256.toNat <;>
      simp [Option.any, h]

/-- Without overrides the map selects exactly the precompiles of the fork. -/
theorem frameHasPrecompile_some_eq_false_iff {target : Address} :
    frameHasPrecompile fork some target = false ↔ target ∉ precompileAddresses fork := by
  simp [frameHasPrecompile, mem_precompileAddresses_iff]

/-- A call to an active precompile skips both forms of set-delegate. -/
theorem runsSetDelegate_eq_false_of_precompile
    {env : FrameTxEnv} {frame : Frame} {precompiles : Address → Option Address}
    {address : Address} (state : TransactionState)
    -- The simulation or the ordinary map sends the target to this address.
    (mapped : precompiles (env.tx.resolveTarget frame) = some address)
    -- The fork has a precompile there.
    (active : Precompiles.isPrecompile fork address.toU256.toNat = true) :
    -- The call cannot install a wallet at a sender without code.
    runsSetDelegate fork env frame (state.getAccount (env.tx.resolveTarget frame))
      precompiles = false ∧
    -- It cannot replace the indicator of a keyed sender either.
    runsKeyedSetDelegate fork state env frame (env.tx.resolveTarget frame) precompiles = false := by
  simp [runsSetDelegate, runsKeyedSetDelegate, frameHasPrecompile, mapped, active]

/-! ## A keyed sender -/

/-- A keyed sender can replace its indicator only from Hegotá. -/
theorem hegota_le_of_runsKeyedSetDelegate {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {target : Address} {precompiles : Address → Option Address}
    (h : runsKeyedSetDelegate fork state env frame target precompiles = true) : .hegota ≤ fork := by
  simp only [runsKeyedSetDelegate, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.1

/-- The sender itself holds the default indicator when the keyed operation runs. -/
theorem isKeyedAccount_of_runsKeyedSetDelegate {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {target : Address} {precompiles : Address → Option Address}
    (h : runsKeyedSetDelegate fork state env frame target precompiles = true) :
    isKeyedAccount fork state env.tx.sender = true := by
  simp only [runsKeyedSetDelegate, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨_, _, heq, _, _, _, _, hk⟩ := h
  exact heq ▸ hk

/-- Replacing the indicator preserves the state pool and pays the write from execution gas. -/
theorem keyedSetDelegateOperation_written_iff
    -- The destination and key check after frame entry.
    {state written : TransactionState} {env : FrameTxEnv} {delegate : Option WalletDelegate}
    {check : KeyCheck} {pool gasLeft pool' : Nat} :
    -- Every successful write uses an allowed address.
    keyedSetDelegateOperation fork state env delegate check pool = .written written gasLeft pool' ↔
      ∃ address : WalletDelegate, delegate = some address ∧
        -- The sender has proved the current key and can pay the write.
        check.result = some true ∧ SETSELFDELEGATE_WRITE_GAS ≤ check.gasLeft ∧
        -- The write changes the code and spends no state gas.
        state.setCode fork env.tx.sender (ecdsaDisabledIndicator address.val) = .ok written ∧
        gasLeft = check.gasLeft - SETSELFDELEGATE_WRITE_GAS ∧ pool' = pool := by
  cases delegate with
  | none => simp [keyedSetDelegateOperation]
  | some address =>
    obtain ⟨s, hs⟩ := TransactionState.setCode_isOk fork state env.tx.sender
      (ecdsaDisabledIndicator address.val)
    cases h : check.result with
    | none => simp [keyedSetDelegateOperation, h]
    | some b =>
      cases b
      · simp [keyedSetDelegateOperation, h]
      by_cases short : check.gasLeft < SETSELFDELEGATE_WRITE_GAS
      · simp [keyedSetDelegateOperation, h, short, Nat.not_le_of_lt short]
      simp [keyedSetDelegateOperation, h, short, hs, Nat.le_of_not_gt short, eq_comm]

/-- A successful replacement writes a nonzero ECDSA-disabled wallet indicator. -/
theorem keyedSetDelegateOperation_eq_written
    -- The state and gas on either side of the write.
    {state written : TransactionState} {env : FrameTxEnv} {delegate : Option WalletDelegate}
    {check : KeyCheck} {pool gasLeft pool' : Nat}
    -- The keyed operation completed the write.
    (h : keyedSetDelegateOperation fork state env delegate check pool =
      .written written gasLeft pool') :
    -- Extract the code write for the transaction invariants.
    ∃ address, address ≠ NULL_ADDRESS ∧
      state.setCode fork env.tx.sender (ecdsaDisabledIndicator address) = .ok written := by
  obtain ⟨a, _, _, _, hset, _, _⟩ := keyedSetDelegateOperation_written_iff.mp h
  exact ⟨a.val, a.property.1, hset⟩

/-- Writing the new wallet indicator cannot raise a state error. -/
theorem keyedSetDelegateOperation_ne_aborted (state : TransactionState) (env : FrameTxEnv)
    (delegate : Option WalletDelegate) (check : KeyCheck) (pool : Nat) (e : StateError) :
    keyedSetDelegateOperation fork state env delegate check pool ≠ .aborted e := by
  cases delegate with
  | none => simp [keyedSetDelegateOperation]
  | some address =>
    obtain ⟨s, hs⟩ := TransactionState.setCode_isOk fork state env.tx.sender
      (ecdsaDisabledIndicator address.val)
    cases h : check.result with
    | none => simp [keyedSetDelegateOperation, h]
    | some b =>
      cases b
      · simp [keyedSetDelegateOperation, h]
      by_cases short : check.gasLeft < SETSELFDELEGATE_WRITE_GAS
      · simp [keyedSetDelegateOperation, h, short]
      simp [keyedSetDelegateOperation, h, short, hs]


/-! ## The outcome for a sender without code -/

/-- A written outcome sets the code of the sender to the indicator of the delegate in the data.

The data has its length, the delegate is neither zero nor reserved, and the claim is proven.

The two pools pay their charges, which the outcome subtracts. -/
theorem setDelegateOperation_eq_written {state state' : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool gasLeft' pool' : Nat}
    -- The operation wrote the indicator.
    (h : setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool') :
    -- The data has 21 bytes.
    ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      -- The delegate differs from zero.
      setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
      -- The delegate differs from the address reserved for the default code.
      setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT ∧
      -- The transaction proves the secp256k1 claim of the sender.
      env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
        (U256.fromBeBytes env.signatureHash) = true ∧
      -- The execution gas covers the write, which consumes its charge.
      SETSELFDELEGATE_WRITE_GAS ≤ gasLeft ∧ gasLeft' = gasLeft - SETSELFDELEGATE_WRITE_GAS ∧
      -- The state gas covers the indicator and, for a dead sender, a new account.
      (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS ≤ pool ∧
      -- The operation deducts these state charges.
      pool' = pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
        AUTH_BASE_STATE_GAS) ∧
      -- The write gives the sender the indicator of the delegate in the data.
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
  by_cases hbad : setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
      setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT
  · rw [ite_eq_left hbad] at h
    cases h
  rw [ite_eq_right hbad] at h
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
    exact ⟨(not_or.mp hbad).1, (not_or.mp hbad).2, rfl, by omega, rfl, by omega, rfl, rfl⟩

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
  by_cases hbad : setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
      setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT
  · rw [ite_eq_left hbad] at h
    cases h
  rw [ite_eq_right hbad] at h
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

/-- Set-delegate reverts exactly when the data or the claim is wrong. -/
theorem setDelegateOperation_eq_reverted_iff {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} :
    -- The operation reverts exactly in the following cases.
    setDelegateOperation fork state env frame gasLeft pool = .reverted ↔
      -- Either the data is not 21 bytes long, or one of these checks fails.
      (∀ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        -- The delegate is zero.
        setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
        -- The delegate is the address reserved for the default code.
        setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT ∨
        -- The sender lacks the secp256k1 claim.
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = false) := by
  unfold setDelegateOperation
  dsimp only
  repeat' split
  all_goals grind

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

/-- Set-delegate reverts when the delegate is the address reserved for the default code. -/
theorem setDelegateOperation_eq_reverted_of_defaultAccount {state : TransactionState}
    {env : FrameTxEnv} {frame : Frame} {gasLeft pool : Nat}
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    (hdefault : setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT) :
    setDelegateOperation fork state env frame gasLeft pool = .reverted :=
  setDelegateOperation_eq_reverted_iff.mpr fun _ => .inr (.inl hdefault)

/-- The set-delegate operation reverts when the transaction lacks the claim. -/
theorem setDelegateOperation_eq_reverted_of_provesWordClaim_eq_false {state : TransactionState}
    {env : FrameTxEnv} {frame : Frame} {gasLeft pool : Nat}
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = false) :
    setDelegateOperation fork state env frame gasLeft pool = .reverted :=
  setDelegateOperation_eq_reverted_iff.mpr fun _ => .inr (.inr hclaim)

/-- Set-delegate halts exactly when the data and claim hold but a gas pool falls short. -/
theorem setDelegateOperation_eq_halted_iff {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat} :
    -- The operation halts exactly under these conditions.
    setDelegateOperation fork state env frame gasLeft pool = .halted ↔
      -- The data has 21 bytes.
      ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        -- The delegate differs from zero.
        setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
        -- The delegate differs from the address reserved for the default code.
        setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT ∧
        -- The transaction proves the secp256k1 claim of the sender.
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = true ∧
        -- The state gas falls short of the indicator and any new account charge.
        (pool < (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS ∨
          -- Or the execution gas falls short of the write.
          gasLeft < SETSELFDELEGATE_WRITE_GAS) := by
  unfold setDelegateOperation
  dsimp only [nonceStateGas]
  repeat' split
  all_goals grind

/-- The set-delegate operation writes exactly when the data, the claim and the pools hold. -/
theorem setDelegateOperation_eq_written_iff {state state' : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool gasLeft' pool' : Nat} :
    -- The operation writes the indicator exactly under these conditions.
    setDelegateOperation fork state env frame gasLeft pool = .written state' gasLeft' pool' ↔
      -- The data has 21 bytes.
      ∃ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
        -- The delegate differs from zero.
        setDelegateAddress frame.data hsize ≠ NULL_ADDRESS ∧
        -- The delegate differs from the address reserved for the default code.
        setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT ∧
        -- The transaction proves the secp256k1 claim of the sender.
        env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = true ∧
        -- The execution gas covers the write.
        SETSELFDELEGATE_WRITE_GAS ≤ gasLeft ∧
        -- The write consumes its execution charge.
        gasLeft' = gasLeft - SETSELFDELEGATE_WRITE_GAS ∧
        -- The state gas covers the indicator and, for a dead sender, a new account.
        (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS ≤ pool ∧
        -- The operation deducts these state charges.
        pool' = pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS) ∧
        -- The write gives the sender the indicator of the delegate in the data.
        state.setCode fork env.tx.sender
          (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' := by
  refine ⟨setDelegateOperation_eq_written, ?_⟩
  intro h
  obtain ⟨hsize, hzero, hdefault, hclaim, hgas, hgas', hpool, hpool', hset⟩ := h
  rw [hgas', hpool']
  unfold setDelegateOperation
  dsimp only [nonceStateGas]
  rw [dite_eq_left hsize, ite_eq_right (not_or.mpr ⟨hzero, hdefault⟩), hclaim,
    Bool.not_true, ite_eq_right Bool.false_ne_true]
  have hpay : ¬(pool < (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ∨ gasLeft < SETSELFDELEGATE_WRITE_GAS) := by omega
  rw [ite_eq_right hpay, hset]

/-- When the data, the claim and both gas pools suffice, the operation writes the indicator. -/
theorem setDelegateOperation_eq_written_of {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {gasLeft pool : Nat}
    -- The selector and address take 21 bytes.
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    -- The delegate differs from zero.
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    -- The delegate differs from the address reserved for the default code.
    (hdefault : setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT)
    -- The transaction proves the secp256k1 claim of the sender.
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    -- The execution gas covers the write.
    (hgas : SETSELFDELEGATE_WRITE_GAS ≤ gasLeft)
    -- The state gas covers the indicator and any new account charge.
    (hpool : (if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ≤ pool) :
    -- A state after the write exists.
    ∃ state',
      -- The write gives the sender the indicator of the delegate in the data.
      state.setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok state' ∧
      -- The write succeeds and deducts the two charges.
      setDelegateOperation fork state env frame gasLeft pool =
        .written state' (gasLeft - SETSELFDELEGATE_WRITE_GAS)
          (pool - ((if state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
            AUTH_BASE_STATE_GAS)) := by
  obtain ⟨state', hset⟩ := TransactionState.setCode_isOk fork state env.tx.sender
    (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize))
  exact ⟨state', hset, setDelegateOperation_eq_written_iff.mpr
    ⟨hsize, hzero, hdefault, hclaim, hgas, rfl, hpool, rfl, hset⟩⟩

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
  obtain ⟨hsize, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written h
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
  obtain ⟨hsize, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written h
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

/-! ## When the branch for a sender without code runs -/

/-- When a frame runs set-delegate at a sender without code and without overrides. -/
theorem runsSetDelegate_eq_true_iff {env : FrameTxEnv} {frame : Frame} {account : Account} :
    -- The operation runs exactly when all these conditions hold.
    runsSetDelegate fork env frame account some = true ↔
      -- The fork is Hegotá or later.
      .hegota ≤ fork ∧
      -- The target is no precompile.
      env.tx.resolveTarget frame ∉ precompileAddresses fork ∧
      -- The target is no protocol verifier.
      isProtocolVerifier fork (env.tx.resolveTarget frame) = false ∧
      -- The account has the hash of empty code.
      account.codeHash = EMPTY_CODE_HASH ∧
      -- The frame runs as the sender.
      frame.mode = .sender ∧
      -- It targets the sender itself.
      env.tx.resolveTarget frame = env.tx.sender ∧
      -- The frame data is nonempty.
      1 ≤ frame.data.size ∧
      -- Its first byte selects set-delegate.
      frame.data.extract 0 1 = SET_DELEGATE_SELECTOR := by
  simp only [runsSetDelegate, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    frameHasPrecompile_some_eq_false_iff, beq_iff_eq, and_assoc]

/-- With no override of the precompiles, the sender of a set-delegate frame maps to none. -/
theorem isPrecompile_eq_false_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame}
    {account : Account} (h : runsSetDelegate fork env frame account some = true) :
    ∀ address, some env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false := by
  obtain ⟨_, hnotPre, _, _, _, htarget, _, _⟩ := runsSetDelegate_eq_true_iff.mp h
  rintro _ ⟨⟩
  rw [htarget] at hnotPre
  exact isPrecompile_eq_false_of_not_mem_precompileAddresses hnotPre

/-- The operation runs only from Hegotá. -/
theorem hegota_le_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    {precompiles : Address → Option Address}
    (h : runsSetDelegate fork env frame account precompiles = true) : .hegota ≤ fork := by
  simp only [runsSetDelegate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- The empty-code branch requires the target to have the hash of the empty code. -/
theorem codeHash_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    {precompiles : Address → Option Address}
    (h : runsSetDelegate fork env frame account precompiles = true) :
    account.codeHash = EMPTY_CODE_HASH := by
  simp only [runsSetDelegate, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

/-- The operation runs only in a `SENDER` frame to the sender. -/
theorem sender_of_runsSetDelegate {env : FrameTxEnv} {frame : Frame} {account : Account}
    {precompiles : Address → Option Address}
    (h : runsSetDelegate fork env frame account precompiles = true) :
    frame.mode = .sender ∧ env.tx.resolveTarget frame = env.tx.sender := by
  simp only [runsSetDelegate, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- The empty-code branch never runs at an account with ECDSA disabled.

Such an account holds an indicator, so its code hash is not that of the empty code. -/
theorem runsSetDelegate_eq_false_of_ecdsaDisabled {state : TransactionState} {env : FrameTxEnv}
    {frame : Frame} {precompiles : Address → Option Address}
    (disabled : EcdsaDisabled state (env.tx.resolveTarget frame)) :
    runsSetDelegate fork env frame (state.getAccount (env.tx.resolveTarget frame)) precompiles =
      false := by
  obtain ⟨code, hcode, hd⟩ := disabled
  cases hruns : runsSetDelegate fork env frame (state.getAccount (env.tx.resolveTarget frame))
      precompiles
  · rfl
  -- The code under the hash of the empty code is empty, which is no indicator.
  rw [codeHash_of_runsSetDelegate hruns] at hcode
  simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
  subst hcode
  simp [isEcdsaDisabledDelegation, DELEGATION_SIZE] at hd

/-- The empty-code branch cannot run if the target has ECDSA disabled at frame entry.

The frame reads its target first, which changes no account. -/
theorem runsSetDelegate_eq_false_of_ecdsaDisabled_read {state : TransactionState}
    {env : FrameTxEnv} {frame : Frame} {precompiles : Address → Option Address}
    (disabled : EcdsaDisabled state (env.tx.resolveTarget frame)) :
    runsSetDelegate fork env frame
      ((state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)) precompiles = false := by
  rw [TransactionState.getAccount_recordAccountRead]
  exact runsSetDelegate_eq_false_of_ecdsaDisabled disabled

/-! ## Frame execution at a sender without code -/

/-- A set-delegate frame with no value that pays its target access runs the set-delegate operation.

Its call to empty code stops with no error and keeps all remaining execution and state gas. -/
theorem executeFrame_eq_of_runsSetDelegate {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    -- Without overrides, the frame runs set-delegate at a sender without code.
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame))
      some = true)
    -- It transfers no value.
    (hvalue : frame.value = 0)
    -- It pays for the access of its target.
    (hbudget : accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false) :
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      match setDelegateOperation fork
          ((run.state.recordAccountRead env.tx.sender).writePendingCode fork) env frame
          (frame.limits.execution.toNat -
            accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)))
          frame.limits.state.toNat with
      | .reverted => .ok ⟨⟨.failure,
          ⟨accountAccessCost fork
              (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)), 0⟩, []⟩, 0,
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
  obtain ⟨hfork, hnotPre, hnotVer, hcodeHash, hmode, htarget, _, hselector⟩ :=
    runsSetDelegate_eq_true_iff.mp hruns
  rw [htarget] at hnotVer
  let access := accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run))
  let state1 := run.state.recordAccountRead env.tx.sender
  have hnotProof : frame.mode ≠ .proof := by rw [hmode]; decide
  have hnotVerify : frame.mode ≠ .verify := by rw [hmode]; decide
  have hnotLt : ¬frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) :=
    Nat.not_lt.mpr hbudget
  have hnotParis : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  have hcode : state1.getCode (state1.getAccount env.tx.sender).codeHash = .ok .empty := by
    rw [TransactionState.getAccount_recordAccountRead, ← htarget, hcodeHash]
    simp [TransactionState.getCode]
  have hgasEq : (frameCall fork blockEnv env gasPrice precompiles index frame
      { run with state := state1 }).1.gas = frame.limits.execution.toNat - access := by
    simp [frameCall, frameWarm, htarget, access]
    rfl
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
  have hruns' : runsSetDelegate fork env frame (state1.getAccount env.tx.sender)
      precompiles = true := by
    have mapped : frameHasPrecompile fork precompiles env.tx.sender = false := by
      have same := frameHasPrecompile_eq_precompileAddress (message := first.message)
        (target := env.tx.sender) (by simp [first, FirstFrame.ofMeter, frameCall, htarget])
      rw [hnoPre] at same
      exact same
    have direct := frameHasPrecompile_some_eq_false_iff.mpr hnotPre
    rw [htarget] at direct
    simpa only [runsSetDelegate, state1, TransactionState.getAccount_recordAccountRead,
      htarget, mapped, direct] using hruns
  have noVouch :
      runsDefaultOperation fork state1 env frame env.tx.sender precompiles VOUCH_SELECTOR =
      false := by
    simp only [runsDefaultOperation, hselector,
      show (SET_DELEGATE_SELECTOR == VOUCH_SELECTOR) = false from rfl,
      Bool.and_false, Bool.false_and]
  have inactive : runsKeyedSetDelegate fork state1 env frame env.tx.sender precompiles =
      false := by
    have noKey : isKeyedAccount fork state1 env.tx.sender = false := by
      simp only [isKeyedAccount, TransactionState.getAccountCode, hcode, Except.toOption,
        Option.any, isKeyedCode]
      have diff : ByteArray.empty ≠ ecdsaDisabledIndicator DEFAULT_ACCOUNT := by
        intro eq
        have size := congrArg ByteArray.size eq
        simp only [ecdsaDisabledIndicator, ByteArray.size_append] at size
        exact (by decide : (0 : Nat) ≠ 3 + 20) size
      simp [diff]
    simp [runsKeyedSetDelegate, noKey]
  unfold executeFrame
  simp only [htarget, hnotProof, ↓reduceIte, hnotLt, hnotVerify, false_and, hvalue, ne_eq,
    not_true_eq_false, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (Bool.eq_false_iff.mp noVouch)]
  rw [ite_eq_right (Bool.eq_false_iff.mp inactive)]
  have noSetKey : runsDefaultOperation fork state1 env frame env.tx.sender precompiles
      SET_KEY_SELECTOR = false := by
    have diff : SET_DELEGATE_SELECTOR ≠ SET_KEY_SELECTOR := by decide
    simp [runsDefaultOperation, hselector, diff]
  rw [ite_eq_right (Bool.eq_false_iff.mp noSetKey)]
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

/-- A set-delegate frame with bad data or no claim fails and charges only target access. -/
theorem executeFrame_setDelegate_reverted {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    -- The frame runs set-delegate.
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame))
      some = true)
    -- It transfers no value.
    (hvalue : frame.value = 0)
    -- The execution gas covers the target access.
    (hbudget : accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- The length is wrong, the delegate is forbidden or the claim is missing.
    (hrev : ∀ hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH,
      -- The delegate is zero.
      setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
      -- The delegate is the address reserved for the default code.
      setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT ∨
      -- The sender lacks the secp256k1 claim.
      env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
        (U256.fromBeBytes env.signatureHash) = false) :
    -- The failure uses no state gas and keeps only the sender read, without warming it.
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨⟨.failure,
        -- The only execution charge is the access to the sender.
        ⟨accountAccessCost fork
            (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)), 0⟩, []⟩,
        0, { run with state := run.state.recordAccountRead env.tx.sender }⟩ := by
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  rw [setDelegateOperation_eq_reverted_iff.mpr hrev]

/-- A valid set-delegate frame halts when its state or execution gas falls short. -/
theorem executeFrame_setDelegate_halted {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    -- The frame runs set-delegate.
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame))
      some = true)
    -- It transfers no value.
    (hvalue : frame.value = 0)
    -- The execution gas covers the target access.
    (hbudget : accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
      frame.limits.execution.toNat)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- No code is pending when the frame starts.
    (hpending : run.state.pendingCode = ∅)
    -- The selector and address take 21 bytes.
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    -- The delegate differs from zero.
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    -- The delegate differs from the address reserved for the default code.
    (hdefault : setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT)
    -- The transaction proves the secp256k1 claim of the sender.
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    -- The state gas or the execution gas after target access falls short.
    (hshort : frame.limits.state.toNat <
        (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS ∨
      frame.limits.execution.toNat -
        accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) <
        SETSELFDELEGATE_WRITE_GAS) :
    -- The halt burns the execution budget, uses no state gas and keeps only the sender read.
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok ⟨failedReceipt frame.limits.execution.toNat, 0,
        { run with state := run.state.recordAccountRead env.tx.sender }⟩ := by
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  have hpend : (run.state.recordAccountRead env.tx.sender).pendingCode = ∅ := hpending
  rw [TransactionState.writePendingCode_of_pendingCode_eq_empty fork hpend]
  have hhalted : setDelegateOperation fork (run.state.recordAccountRead env.tx.sender) env frame
      (frame.limits.execution.toNat -
        accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)))
      frame.limits.state.toNat = .halted :=
    setDelegateOperation_eq_halted_iff.mpr
      ⟨hsize, hzero, hdefault, hclaim,
        by rw [TransactionState.isAccountAlive_recordAccountRead]; exact hshort⟩
  rw [hhalted]

/-- A set-delegate frame with valid data, claim and gas writes the indicator of EIP-7851. -/
theorem executeFrame_setDelegate_written {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun}
    -- The frame runs set-delegate.
    (hruns : runsSetDelegate fork env frame (run.state.getAccount (env.tx.resolveTarget frame))
      some = true)
    -- It transfers no value.
    (hvalue : frame.value = 0)
    -- The precompile map, which a simulation can override, sends the sender to no precompile.
    (hpre : ∀ address, precompiles env.tx.sender = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- No code is pending when the frame starts.
    (hpending : run.state.pendingCode = ∅)
    -- The selector and address take 21 bytes.
    (hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH)
    -- The delegate differs from zero.
    (hzero : setDelegateAddress frame.data hsize ≠ NULL_ADDRESS)
    -- The delegate differs from the address reserved for the default code.
    (hdefault : setDelegateAddress frame.data hsize ≠ DEFAULT_ACCOUNT)
    -- The transaction proves the secp256k1 claim of the sender.
    (hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = true)
    -- The execution gas after target access covers the write.
    (hgas : SETSELFDELEGATE_WRITE_GAS ≤
      frame.limits.execution.toNat -
        accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)))
    -- The state gas covers the indicator and any new account charge.
    (hpool : (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
      AUTH_BASE_STATE_GAS ≤ frame.limits.state.toNat) :
    -- There is a state after the write.
    ∃ written,
      -- The sender gets the indicator of the delegate in the data.
      (run.state.recordAccountRead env.tx.sender).setCode fork env.tx.sender
        (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) = .ok written ∧
      -- The frame succeeds with no logs or refund and warms the sender.
      executeFrame fork blockEnv env gasPrice precompiles index frame run =
        .ok ⟨⟨.success,
          -- The execution gas pays the access and write.
          ⟨accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) +
              SETSELFDELEGATE_WRITE_GAS,
            -- The state gas pays the indicator and any new account charge.
            (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
              AUTH_BASE_STATE_GAS⟩,
          []⟩, 0,
          { run with
            state := written,
            journal := { run.journal with
              warmAddresses := (frameWarm fork blockEnv run).insert env.tx.sender } }⟩ := by
  -- The write gas is not zero, so the budget also pays the target access.
  have hbudget : accountAccessCost fork
      (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) ≤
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
      accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)))
    (pool := frame.limits.state.toNat) hsize hzero hdefault hclaim hgas hpool'
  refine ⟨written, hset, ?_⟩
  rw [executeFrame_eq_of_runsSetDelegate hruns hvalue hbudget hpre]
  rw [TransactionState.writePendingCode_of_pendingCode_eq_empty fork hpend, hop]
  rw [TransactionState.isAccountAlive_recordAccountRead]
  dsimp only
  have hexec : frame.limits.execution.toNat -
      (frame.limits.execution.toNat -
        accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) -
        SETSELFDELEGATE_WRITE_GAS) =
      accountAccessCost fork (AccessKind.of env.tx.sender (frameWarm fork blockEnv run)) +
        SETSELFDELEGATE_WRITE_GAS := by omega
  have hstate : frame.limits.state.toNat -
      (frame.limits.state.toNat -
        ((if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
          AUTH_BASE_STATE_GAS)) =
      (if run.state.isAccountAlive env.tx.sender then 0 else NEW_ACCOUNT_STATE_GAS) +
        AUTH_BASE_STATE_GAS := by omega
  rw [hexec, hstate]

end EthLib.Execution.Transactions
