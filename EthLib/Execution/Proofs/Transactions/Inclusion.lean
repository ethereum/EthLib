module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Transactions.Network
public import EthLib.Execution.Proofs.Transactions.Settlement
public import EthLib.Execution.Transactions.Inclusion

/-!
# Proofs: the rules of a transaction against its block and the state

A transaction that may enter its block passes the rules that need no state.

It also fits in the gas that its block has left.

Its sender can pay for it.

A blob fee cap at or above the blob price of its block never fails the blob fee rule.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Fees.BlobBaseFee

/-- Two errors with one code come from one constructor. -/
theorem InclusionError.code_injective (e₁ e₂ : InclusionError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- A wrapped transaction error has a code of at most 16, and every other code is above 200.
  have apart : ∀ (e : TransactionError) (f : InclusionError), (∀ t, f ≠ .transaction t) →
      (InclusionError.transaction e).code ≠ f.code := by
    intro e f hf hc
    have := TransactionError.code_le e
    cases f with
    | transaction t => exact hf t rfl
    | _ => simp only [InclusionError.code] at hc; rw [hc] at this; exact absurd this (by decide)
  cases e₁ with
  | transaction a =>
    cases e₂ with
    | transaction b => rfl
    | _ => exact absurd h (apart a _ (by simp))
  | _ =>
    cases e₂ with
    | transaction b => exact absurd h.symm (apart b _ (by simp))
    | _ => first | rfl | (simp only [InclusionError.code] at h; exact absurd h (by decide))

/-! ## The gas of the block -/

/-- Before Glamsterdam, the whole gas limit must fit in the gas that the block has left. -/
theorem executionCapacity_of_lt {fork : Fork} (hFork : fork < .glamsterdam) (tx : Transaction) :
    executionCapacity fork tx = tx.gas.toNat := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hFork
  simp only [executionCapacity, this, ↓reduceIte]

/-- From Glamsterdam, the gas that must fit in the execution gas left is at most `2^24`. -/
theorem executionCapacity_le {fork : Fork} (hFork : fork ≥ .glamsterdam) (tx : Transaction) :
    executionCapacity fork tx ≤ Evm.GasCosts.TX_MAX_GAS_LIMIT := by
  simp only [executionCapacity, hFork, Bool.false_eq_true, ↓reduceIte]
  exact Nat.min_le_left _ _

/-! ## Steps of a passing check -/

private theorem failIf_ok_iff {c : Bool} {e : InclusionError} {u : Unit} :
    failIf c e = .ok u ↔ c = false := by
  cases c <;> simp [failIf]

/-- A transaction fits in what its block has left exactly when each of its three gases fits. -/
theorem checkBlockGas_ok_iff {fork : Fork} {env : BlockEnvironment fork} {used : BlockGas}
    {tx : Transaction} {u : Unit} :
    checkBlockGas env used tx = .ok u ↔
      executionCapacity fork tx ≤ env.gasLimit - used.execution ∧
        (fork ≥ .glamsterdam → tx.gas.toNat ≤ env.gasLimit - used.state) ∧
        calculateTotalBlobGas tx ≤ maxBlobGasPerBlock env - used.blob := by
  simp only [checkBlockGas, bind_ok_iff, failIf_ok_iff, decide_eq_false_iff_not, Nat.not_lt,
    not_and, exists_const]

/-- A sender may send a transaction exactly when it passes the nonce, balance and code rules. -/
theorem checkSender_ok_iff {fork : Fork} {state : TransactionState} {sender : Address}
    -- The transaction and the unit value of a check that passes.
    {tx : Transaction} {u : Unit} :
    -- The check of the sender passes exactly when the parts below hold.
    checkSender fork state sender tx = .ok u ↔
      -- The nonce of the transaction is the sender's.
      tx.nonce.toNat = (state.getAccount sender).nonce.toNat ∧
        -- The balance covers the most that its gas and blobs can cost, and the value.
        tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat ∧
        -- The code of the sender exists, as `code`.
        ∃ code, state.getCode (state.getAccount sender).codeHash = .ok code ∧
          -- Its code hash is that of empty code, or, from Pectra, `code` is a delegation indicator.
          ((state.getAccount sender).codeHash = State.EMPTY_CODE_HASH ∨
            (fork ≥ .pectra ∧ Evm.isValidDelegation code = true)) := by
  simp only [checkSender, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, failIf_ok_iff,
    decide_eq_false_iff_not, Nat.not_lt, exists_const]
  constructor
  · rintro ⟨hLow, hHigh, hBal, code, hCode, hEoa⟩
    refine ⟨by omega, hBal, code, ?_, ?_⟩
    · cases hc : state.getCode (state.getAccount sender).codeHash with
      | error e => simp [hc, Except.mapError, TransactionState.getAccountCode] at hCode
      | ok c => simp_all [Except.mapError, TransactionState.getAccountCode]
    · by_cases hEmpty : (state.getAccount sender).codeHash = State.EMPTY_CODE_HASH
      · exact .inl hEmpty
      · right
        simpa [hEmpty] using hEoa
  · rintro ⟨hNonce, hBal, code, hCode, hEoa⟩
    refine ⟨by omega, by omega, hBal, code,
      by simp [hCode, Except.mapError, TransactionState.getAccountCode], ?_⟩
    rcases hEoa with hempty | ⟨hp, hd⟩
    · simp [hempty]
    · simp [hp, hd]

/-! ## The checks of a transaction that may enter its block -/

/-- The values and facts of a check that passes, with the sender recovered and no rule lifted.

The fields take the order from Glamsterdam, but the blobs and authorizations follow the base fee. -/
structure CheckInclusionRun {fork : Fork} (chainId : UInt64) (env : BlockEnvironment fork)
    (used : BlockGas) (state : TransactionState) (tx : Transaction) where
  /-- The transaction signs no chain, or the chain `chainId`. -/
  chainOk :
    -- EIP-155 and the typed transactions of EIP-2718 sign a chain.
    checkChainId fork chainId tx = .ok ()
  /-- The sender of the transaction. -/
  sender : Address
  /-- The signature of the transaction names the sender. -/
  senderOk : recoverSender fork tx = .ok sender
  /-- The intrinsic gas of the transaction. -/
  intrinsicGas : Nat
  /-- The rules that need no state, with the sender, pass and give the intrinsic gas. -/
  intrinsicGasOk :
    -- Before Glamsterdam, the check runs them with a stand-in sender, which they do not read.
    validateTransaction fork sender tx = .ok intrinsicGas
  /-- The gas limit, capped from Glamsterdam, fits in the execution gas left. -/
  gasOk :
    -- The cap is `2^24`, the limit of EIP-7825, which EIP-8037 sets on execution gas.
    executionCapacity fork tx ≤ env.gasLimit - used.execution
  /-- From Glamsterdam, the gas limit also fits in the state gas left. -/
  stateGasOk :
    -- The state gas is that of EIP-8037.
    fork ≥ .glamsterdam → tx.gas.toNat ≤ env.gasLimit - used.state
  /-- The blob gas of the transaction fits in the blob gas left. -/
  blobGasOk :
    -- The blob gas is that of EIP-4844.
    --
    -- Before Dencun, the block has no blob gas, and the transaction carries no blob.
    calculateTotalBlobGas tx ≤ maxBlobGasPerBlock env - used.blob
  /-- The maximum fee per gas is at least the base fee of the block. -/
  baseFeeOk :
    -- That base fee is the one of EIP-1559 from London, and 0 before.
    baseFeeOf env ≤ tx.maxFeePerGas
  /-- The blobs, from Dencun, and the authorizations, from Pectra, pass their rules. -/
  contentsOk :
    -- The blobs are those of EIP-4844, and the authorizations those of EIP-7702.
    --
    -- From Glamsterdam, the check reads this from the rules that need no state.
    checkContents fork tx = .ok ()
  /-- With blob gas, the maximum fee per blob gas is at least its base fee. -/
  blobFeeOk :
    -- That base fee is the base fee per blob gas of EIP-4844.
    --
    -- Before Dencun, the base fee per blob gas is 0, and the transaction carries no blob.
    0 < calculateTotalBlobGas tx → blobGasPriceOf env ≤ tx.maxFeePerBlobGas
  /-- The nonce of the transaction is the nonce of the sender in `state`. -/
  nonceOk : tx.nonce.toNat = (state.getAccount sender).nonce.toNat
  /-- The balance of the sender in `state` is at least the most that the transaction can cost. -/
  balanceOk :
    -- That cost is the maximum fee of its gas and, by EIP-4844, of its blobs, plus its value.
    tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat
  /-- The code of the sender. -/
  code : ByteArray
  /-- The read of the code of the sender, under its code hash in `state`, succeeds. -/
  codeOk : state.getCode (state.getAccount sender).codeHash = .ok code
  /-- The sender has no code, or, from Pectra, a delegation indicator. -/
  eoaOk :
    -- No code is the rule of EIP-3607 at every fork, and the indicator is that of EIP-7702.
    (state.getAccount sender).codeHash = State.EMPTY_CODE_HASH ∨
    (fork ≥ .pectra ∧ Evm.isValidDelegation code = true)

/-- What the check returns: the sender, the intrinsic gas, the price per gas and the blob gas. -/
abbrev CheckInclusionRun.result {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (run : CheckInclusionRun chainId env used state tx) : Included :=
  -- The sender and the intrinsic gas of the run, and the blob gas of the transaction.
  --
  -- The price per gas is the effective gas price at the base fee of the block.
  ⟨run.sender, run.intrinsicGas, effectiveGasPrice (baseFeeOf env) tx, calculateTotalBlobGas tx⟩

/-- The gas and the blob gas of the transaction fit in what the block has left. -/
theorem CheckInclusionRun.checkBlockGas_ok {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (run : CheckInclusionRun chainId env used state tx) : checkBlockGas env used tx = .ok () :=
  checkBlockGas_ok_iff.mpr ⟨run.gasOk, run.stateGasOk, run.blobGasOk⟩

/-- The nonce, the balance and the code of the sender pass their rules in `state`. -/
theorem CheckInclusionRun.checkSender_ok {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (run : CheckInclusionRun chainId env used state tx) :
    checkSender fork state run.sender tx = .ok () :=
  checkSender_ok_iff.mpr ⟨run.nonceOk, run.balanceOk, run.code, run.codeOk, run.eoaOk⟩

/-- Before Glamsterdam, the rules that need no state give the intrinsic gas with any sender. -/
theorem CheckInclusionRun.validateTransaction_of_lt_glamsterdam {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (run : CheckInclusionRun chainId env used state tx) (before : fork < .glamsterdam)
    (standIn : Address) : validateTransaction fork standIn tx = .ok run.intrinsicGas := by
  -- Before Glamsterdam the rules read no sender.
  rw [validateTransaction_sender_of_lt_glamsterdam before standIn run.sender]
  exact run.intrinsicGasOk

/-- A transaction that may enter its block gives a run whose result is what the check returns.

The check recovers the sender and lifts no rule. -/
theorem checkInclusion_steps {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) :
    ∃ run : CheckInclusionRun chainId env used state tx, inc = run.result := by
  obtain ⟨sender, intrinsic, gasPrice, blobGas⟩ := inc
  unfold checkInclusion at h
  -- The sender is recovered, so the chain, the signature and the code of the sender are checked.
  simp only [Option.isNone_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at h
  by_cases hg : fork ≥ .glamsterdam
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, checkBlockGas_ok_iff,
      checkSender_ok_iff, failIf_ok_iff, decide_eq_false_iff_not, Nat.not_lt, not_and,
      pure, Except.pure, Except.ok.injEq, Included.mk.injEq, exists_eq_left', exists_const] at h
    obtain ⟨⟨⟩, hc, a, hs, i, hv, ⟨hGas, hState, hBlob⟩, hFee, hBlobFee,
      ⟨hNonce, hBal, code, hCode, hEoa⟩, rfl, rfl, rfl, rfl⟩ := h
    -- From Glamsterdam, the rules that need no state give the fact of the contents.
    exact ⟨⟨hc, _, hs, _, hv, hGas, fun _ => hState trivial, hBlob, hFee,
      ((validateTransaction_eq_ok_iff.mp hv).2.2.2.2.2.1 hg).2.2, hBlobFee, hNonce, hBal, code,
      hCode, hEoa⟩, rfl⟩
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, checkBlockGas_ok_iff,
      checkSender_ok_iff, failIf_ok_iff, decide_eq_false_iff_not, Nat.not_lt, not_and,
      pure, Except.pure, Except.ok.injEq, Included.mk.injEq, exists_eq_left', exists_const] at h
    obtain ⟨i, hv, ⟨hGas, hState, hBlob⟩, ⟨⟩, hc, a, hs, hFee, ⟨⟩, hk, hBlobFee,
      ⟨hNonce, hBal, code, hCode, hEoa⟩, rfl, rfl, rfl, rfl⟩ := h
    -- Before Glamsterdam the rules that need no state read no sender, so any sender gives them.
    rw [validateTransaction_sender_of_lt_glamsterdam (Nat.lt_of_not_le hg) default a] at hv
    exact ⟨⟨hc, _, hs, _, hv, hGas, fun now => absurd now hg, hBlob, hFee, hk, hBlobFee, hNonce,
      hBal, code, hCode, hEoa⟩, rfl⟩

/-- Given a run, the check of the transaction succeeds and returns its result.

The check recovers the sender and lifts no rule. -/
theorem checkInclusion_eq_result {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (run : CheckInclusionRun chainId env used state tx) :
    checkInclusion chainId env used state tx = .ok run.result := by
  unfold checkInclusion
  -- The sender is recovered, so the chain, the signature and the code of the sender are checked.
  simp only [Option.isNone_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  by_cases hg : fork ≥ .glamsterdam
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, failIf_ok_iff,
      decide_eq_false_iff_not, Nat.not_lt, not_and, pure, Except.pure, Except.ok.injEq,
      Included.mk.injEq, exists_eq_left', exists_const]
    -- From Glamsterdam the rules that need no state read the sender and check the contents.
    refine ⟨(), run.chainOk, run.sender, run.senderOk, run.intrinsicGas, run.intrinsicGasOk, (),
      run.checkBlockGas_ok, run.baseFeeOk, run.blobFeeOk, (), run.checkSender_ok, ?_⟩
    simp
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, failIf_ok_iff,
      decide_eq_false_iff_not, Nat.not_lt, not_and, pure, Except.pure, Except.ok.injEq,
      Included.mk.injEq, exists_eq_left', exists_const]
    -- Before Glamsterdam the check runs the rules that need no state with a stand-in sender.
    refine ⟨run.intrinsicGas,
      run.validateTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hg) default, (),
      run.checkBlockGas_ok, (), run.chainOk, run.sender, run.senderOk, run.baseFeeOk, (),
      run.contentsOk, run.blobFeeOk, (), run.checkSender_ok, ?_⟩
    simp

/-- A transaction may enter its block exactly when it passes every rule of the check. -/
theorem checkInclusion_eq_ok_iff {fork : Fork} {chainId : UInt64}
    -- The block environment, the gas used so far, the state, the transaction and a result.
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : Transaction} {inc : Included} :
    -- The check succeeds with the result `inc` exactly when the parts below hold.
    checkInclusion chainId env used state tx = .ok inc ↔
      -- It signs no chain or the chain of the network.
      checkChainId fork chainId tx = .ok () ∧
      -- Its signature names the sender.
      recoverSender fork tx = .ok inc.sender ∧
      -- It passes the gas, nonce and fee rules, which give the intrinsic gas of the result.
      validateTransaction fork inc.sender tx = .ok inc.intrinsicGas ∧
      -- Its gas, capped at 2^24 from Glamsterdam, fits in the gas left, execution gas from then on.
      executionCapacity fork tx ≤ env.gasLimit - used.execution ∧
      -- From Glamsterdam, its gas limit also fits in the state gas left.
      (fork ≥ .glamsterdam → tx.gas.toNat ≤ env.gasLimit - used.state) ∧
      -- The blob gas of the result is the blob gas of the transaction.
      inc.blobGasUsed = calculateTotalBlobGas tx ∧
      -- Its blob gas fits in the blob gas left.
      inc.blobGasUsed ≤ maxBlobGasPerBlock env - used.blob ∧
      -- Its maximum fee per gas covers the base fee.
      baseFeeOf env ≤ tx.maxFeePerGas ∧
      -- Its blobs and authorizations pass the rules.
      checkContents fork tx = .ok () ∧
      -- When it uses blob gas, its maximum fee per blob gas covers the price per blob gas.
      (0 < inc.blobGasUsed → blobGasPriceOf env ≤ tx.maxFeePerBlobGas) ∧
      -- The price per gas of the result is the effective gas price at the base fee.
      inc.gasPrice = effectiveGasPrice (baseFeeOf env) tx ∧
      -- Its nonce is the sender's.
      tx.nonce.toNat = (state.getAccount inc.sender).nonce.toNat ∧
      -- The sender holds its cost.
      tx.maxGasFee + tx.value.toNat ≤ (state.getAccount inc.sender).balance.toNat ∧
      -- The code of the sender exists, as `code`.
      ∃ code, state.getCode (state.getAccount inc.sender).codeHash = .ok code ∧
        -- Its code hash is that of empty code, or, from Pectra, `code` is a delegation indicator.
        ((state.getAccount inc.sender).codeHash = State.EMPTY_CODE_HASH ∨
          (fork ≥ .pectra ∧ Evm.isValidDelegation code = true)) := by
  constructor
  · intro h
    obtain ⟨run, rfl⟩ := checkInclusion_steps h
    exact ⟨run.chainOk, run.senderOk, run.intrinsicGasOk, run.gasOk, run.stateGasOk, rfl,
      run.blobGasOk, run.baseFeeOk, run.contentsOk, run.blobFeeOk, rfl, run.nonceOk,
      run.balanceOk, run.code, run.codeOk, run.eoaOk⟩
  · rintro ⟨hc, hs, hv, hGas, hState, hBlobGas, hBlob, hFee, hk, hBlobFee, hPrice, hNonce, hBal,
      code, hCode, hEoa⟩
    obtain ⟨sender, intrinsic, gasPrice, blobGas⟩ := inc
    -- The price per gas and the blob gas are those of the result.
    dsimp only at hBlobGas hPrice
    subst hBlobGas hPrice
    exact checkInclusion_eq_result ⟨hc, sender, hs, intrinsic, hv, hGas, hState, hBlob, hFee, hk,
      hBlobFee, hNonce, hBal, code, hCode, hEoa⟩

/-- A transaction that may enter its block passes the rules that need no state, with its sender.

They give the intrinsic gas that the check returns. -/
theorem checkInclusion_validateTransaction {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) :
    validateTransaction fork inc.sender tx = .ok inc.intrinsicGas := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  exact run.intrinsicGasOk

/-- A sender that passes the check of its nonce, balance and code does not hold the greatest nonce.

The nonce of the transaction is below `2^64 - 1`.

It either equals that of the sender or is skipped. -/
private theorem checkSender_nonce_ne {fork : Fork} {state : TransactionState} {sender : Address}
    {tx : Transaction} {signed skipNonce : Bool} {u : Unit}
    -- The check of the sender passes, with the nonce skipped or not.
    (h : checkSender fork state sender tx signed skipNonce = .ok u)
    -- The nonce of the transaction is below the greatest nonce.
    (lt : tx.nonce.toNat < State.MAX_NONCE.toNat) :
    (state.getAccount sender).nonce ≠ State.MAX_NONCE := by
  intro heq
  have hn := congrArg UInt64.toNat heq
  simp only [State.MAX_NONCE_toNat] at hn lt
  cases skipNonce
  · simp only [checkSender, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, failIf_ok_iff,
      decide_eq_false_iff_not, Nat.not_lt] at h
    omega
  · simp only [checkSender, ↓reduceIte, bind_ok_iff, failIf_ok_iff,
      decide_eq_false_iff_not] at h
    obtain ⟨_, h1, -⟩ := h
    exact h1 (heq ▸ UInt64.le_refl _)

/-- The sender of a transaction that may enter its block does not hold the greatest nonce.

The nonce of the transaction is below `2^64 - 1` by EIP-2681, and it is the nonce of the sender.

A simulation may name the sender and lift rules, and still the sender does not hold it. -/
theorem checkInclusion_sender_nonce_ne {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : Transaction} {inc : Included} {knownSender : Option Address} {lifted : LiftedRules}
    (h : checkInclusion chainId env used state tx knownSender lifted = .ok inc) :
    (state.getAccount inc.sender).nonce ≠ State.MAX_NONCE := by
  obtain ⟨sender, intrinsic, gasPrice, blobGas⟩ := inc
  unfold checkInclusion at h
  by_cases hg : fork ≥ .glamsterdam
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Included.mk.injEq] at h
    obtain ⟨_, -, _, -, _, hv, _, -, _, -, _, rfl, _, -, _, hs, rfl, -, -, -⟩ := h
    exact checkSender_nonce_ne hs (validateTransaction_nonce_lt hv)
  · simp only [hg, ↓reduceIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Included.mk.injEq] at h
    obtain ⟨_, hv, _, -, _, -, _, -, _, -, _, -, _, rfl, _, -, _, hs, rfl, -, -, -⟩ := h
    exact checkSender_nonce_ne hs (validateTransaction_nonce_lt hv)

/-- A transaction that may enter its block has a type that exists at the fork of the block. -/
theorem checkInclusion_type_since_le {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) : tx.type.since ≤ fork :=
  validateTransaction_type_since_le (checkInclusion_validateTransaction h)

/-! ## What a passing transaction pays -/

/-- A transaction that may enter its block pays at least the base fee per gas. -/
theorem checkInclusion_baseFee_le {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) :
    baseFeeOf env ≤ inc.gasPrice := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  exact le_effectiveGasPrice run.baseFeeOk

/-- A transaction that may enter its block pays at most its maximum fee per gas. -/
theorem checkInclusion_gasPrice_le {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) :
    inc.gasPrice ≤ tx.maxFeePerGas := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  exact effectiveGasPrice_le_maxFeePerGas run.baseFeeOk

/-- A transaction that may enter its block cannot overdraw its sender.

The sender holds the gas limit times the price per gas, the fee of the blobs and the value. -/
theorem checkInclusion_no_overdraw {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : Transaction} {inc : Included}
    (h : checkInclusion chainId env used state tx = .ok inc) :
    tx.gas.toNat * inc.gasPrice + inc.blobGasUsed * blobGasPriceOf env + tx.value.toNat ≤
      (state.getAccount inc.sender).balance.toNat := by
  have hPrice := checkInclusion_gasPrice_le h
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  have hBal := run.balanceOk
  have hGas : tx.gas.toNat * run.result.gasPrice ≤ tx.gas.toNat * tx.maxFeePerGas :=
    Nat.mul_le_mul_left _ hPrice
  have hBlob : calculateTotalBlobGas tx * blobGasPriceOf env ≤
      calculateTotalBlobGas tx * tx.maxFeePerBlobGas := by
    rcases Nat.eq_zero_or_pos (calculateTotalBlobGas tx) with h0 | hPos
    · simp [h0]
    · exact Nat.mul_le_mul_left _ (run.blobFeeOk hPos)
  unfold Transaction.maxGasFee at hBal
  -- The result is the sender of the run, with the gas price and blob gas of the transaction.
  dsimp only [CheckInclusionRun.result] at hGas ⊢
  omega


/-- The blob fee is at most the blob gas times the maximum fee per blob gas in exactly two cases.

The transaction has no blob gas, or the base fee per blob gas is at most that maximum fee. -/
theorem calculateDataFee_le_calculateTotalBlobGas_mul_iff (blobSchedule : BlobSchedule)
    (excessBlobGas : Nat) (tx : Transaction) :
    calculateDataFee blobSchedule excessBlobGas tx ≤
        calculateTotalBlobGas tx * tx.maxFeePerBlobGas ↔
      calculateTotalBlobGas tx = 0 ∨
        getBaseFeePerBlobGas blobSchedule excessBlobGas ≤ tx.maxFeePerBlobGas := by
  rw [← Nat.sub_eq_zero_iff_le, calculateDataFee, ← Nat.mul_sub_left_distrib]
  simp only [Nat.mul_eq_zero, Nat.sub_eq_zero_iff_le]

/-! ## The blob fee rule -/

/-- The check of the gas a block has left never fails for a low blob fee cap. -/
private theorem checkBlockGas_ne_insufficientMaxFeePerBlobGas {fork : Fork}
    {env : BlockEnvironment fork} {used : BlockGas} {tx : Transaction} {lifted : LiftedRules}
    (cap price : Nat) :
    checkBlockGas env used tx lifted ≠ .error (.insufficientMaxFeePerBlobGas cap price) := by
  unfold checkBlockGas
  simp only [bind, Except.bind]
  repeat' split
  all_goals first
    | (rename_i h; unfold failIf at h; split at h <;> cases h; simp; done)
    | (unfold failIf; split <;> simp; done)

/-- The checks of the sender never fail for a low blob fee cap. -/
private theorem checkSender_ne_insufficientMaxFeePerBlobGas {fork : Fork}
    {state : TransactionState} {sender : Address} {tx : Transaction} {signed skipNonce : Bool}
    (cap price : Nat) :
    checkSender fork state sender tx signed skipNonce ≠
      .error (.insufficientMaxFeePerBlobGas cap price) := by
  unfold checkSender
  simp only [bind, Except.bind]
  repeat' split
  all_goals first
    | (rename_i h; unfold failIf at h; split at h <;> cases h; simp; done)
    | (rename_i h; obtain ⟨_, -, rfl⟩ := EthLib.Base.mapError_eq_error h; nofun)
    | (simp_all [pure, Except.pure, failIf] <;> intro bad <;> split at bad <;> simp at bad)

/-- A blob fee cap at least the blob price of the block never fails the blob fee rule.

That holds with a given sender and with lifted rules too; the other rules can still fail. -/
theorem checkInclusion_ne_insufficientMaxFeePerBlobGas {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    {knownSender : Option Address} {lifted : LiftedRules}
    (h : blobGasPriceOf env ≤ tx.maxFeePerBlobGas) (cap price : Nat) :
    checkInclusion chainId env used state tx knownSender lifted ≠
      .error (.insufficientMaxFeePerBlobGas cap price) := by
  have paid : ¬ tx.maxFeePerBlobGas < paidBlobGasPrice env tx lifted := by
    unfold paidBlobGasPrice; split <;> omega
  unfold checkInclusion
  simp only [bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | (rename_i h; obtain ⟨_, -, rfl⟩ := EthLib.Base.mapError_eq_error h; nofun)
    | (rename_i h; rintro ⟨⟩; exact checkBlockGas_ne_insufficientMaxFeePerBlobGas _ _ h)
    | (rename_i h; rintro ⟨⟩; exact checkSender_ne_insufficientMaxFeePerBlobGas _ _ h)
    | (rename_i hf; unfold failIf at hf; split at hf <;> cases hf; simp; done)
    | (rename_i hf; unfold failIf at hf; split at hf <;> cases hf; rename_i c
       simp only [decide_eq_true_eq] at c; omega)
    | (rename_i h; split at h
       · cases h
       · obtain ⟨_, -, rfl⟩ := EthLib.Base.mapError_eq_error h; nofun)
    | simp_all

end EthLib.Execution.Transactions
