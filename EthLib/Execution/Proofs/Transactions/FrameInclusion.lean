module

public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Except
import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the inclusion of a frame transaction

The inclusion checks of a frame transaction pass or fail, each case with its exact result.

The checks run in order: the fork, the static rules, the gas left, the fee budget, the nonce.

When one fails, the result is the error of the first that fails.

Source: EIP-8141, [block-level gas accounting][gas] and [fee budget][fee].

[gas]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#block-level-gas-accounting
[fee]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#fee-budget
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)

/-! ## Block gas capacity -/

/-- A transaction fits in what its block has left exactly when each of its three gases fits. -/
theorem checkGasCapacity_ok_iff {fork : Fork} {env : BlockEnvironment fork} {used : BlockGas}
    {execution state blob : Nat} {u : Unit} :
    checkGasCapacity env used execution state blob = .ok u ↔
      execution ≤ env.gasLimit - used.execution ∧ state ≤ env.gasLimit - used.state ∧
        blob ≤ maxBlobGasPerBlock env - used.blob := by
  unfold checkGasCapacity failIf
  by_cases h1 : env.gasLimit - used.execution < execution <;>
    by_cases h2 : env.gasLimit - used.state < state <;>
    by_cases h3 : maxBlobGasPerBlock env - used.blob < blob <;>
    simp [h1, h2, h3, bind, Except.bind] <;> omega

/-- A transaction fails its capacity check exactly when one of its three gases exceeds what is left.

The check runs in order: execution gas, state gas, then blob gas. -/
theorem checkGasCapacity_eq_error_iff {fork : Fork} {env : BlockEnvironment fork} {used : BlockGas}
    {execution state blob : Nat} {e : InclusionError} :
    checkGasCapacity env used execution state blob = .error e ↔
      (env.gasLimit - used.execution < execution ∧
          e = .gasAllowanceExceeded execution (env.gasLimit - used.execution)) ∨
        (execution ≤ env.gasLimit - used.execution ∧
          env.gasLimit - used.state < state ∧
          e = .gasAllowanceExceeded state (env.gasLimit - used.state)) ∨
        (execution ≤ env.gasLimit - used.execution ∧
          state ≤ env.gasLimit - used.state ∧
          maxBlobGasPerBlock env - used.blob < blob ∧
          e = .blobGasLimitExceeded blob (maxBlobGasPerBlock env - used.blob)) := by
  unfold checkGasCapacity failIf
  by_cases h1 : env.gasLimit - used.execution < execution
  · simp [h1, bind, Except.bind, Nat.not_le.mpr h1, eq_comm]
  · have h1le : execution ≤ env.gasLimit - used.execution := Nat.le_of_not_lt h1
    by_cases h2 : env.gasLimit - used.state < state
    · simp [h1, h1le, h2, bind, Except.bind, Nat.not_le.mpr h2, eq_comm]
    · have h2le : state ≤ env.gasLimit - used.state := Nat.le_of_not_lt h2
      by_cases h3 : maxBlobGasPerBlock env - used.blob < blob
      · simp [h1, h1le, h2, h2le, h3, bind, Except.bind, eq_comm]
      · simp [h1, h1le, h2, h2le, h3, bind, Except.bind]

/-- A transaction fails to fit in what its block has left only for its gas or its blob gas. -/
theorem checkGasCapacity_error {fork : Fork} {env : BlockEnvironment fork} {used : BlockGas}
    {execution state blob : Nat} {e : InclusionError}
    (h : checkGasCapacity env used execution state blob = .error e) :
    (∃ gas available, e = .gasAllowanceExceeded gas available) ∨
      ∃ blob available, e = .blobGasLimitExceeded blob available := by
  rcases checkGasCapacity_eq_error_iff.mp h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

/-- A transaction that fits in what its block has left still fits after no more gas of each kind. -/
theorem checkGasCapacity_of_le {fork : Fork} {env : BlockEnvironment fork}
    {used used' : BlockGas} {execution state blob : Nat}
    (hx : used'.execution ≤ used.execution) (hs : used'.state ≤ used.state)
    (hb : used'.blob ≤ used.blob)
    (h : checkGasCapacity env used execution state blob = .ok ()) :
    checkGasCapacity env used' execution state blob = .ok () := by
  obtain ⟨h1, h2, h3⟩ := checkGasCapacity_ok_iff.mp h
  exact checkGasCapacity_ok_iff.mpr ⟨by omega, by omega, by omega⟩

/-! ## The nonce -/

/-- The nonce check passes exactly when the sender holds the nonce of the transaction. -/
theorem checkFrameNonce_eq_ok_iff (state : TransactionState) (tx : FrameTransaction) :
    checkFrameNonce state tx = .ok () ↔
      (state.getAccount tx.sender).nonce.toNat = tx.nonce.toNat := by
  unfold checkFrameNonce
  dsimp only
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · split
    · simp only [reduceCtorEq, false_iff]
      omega
    · simp only [true_iff]
      omega

/-- Once its nonce check passes and the sender nonce rises by one, a transaction fails it.

The sender then holds the next nonce, so the transaction cannot run twice. -/
theorem checkFrameNonce_incrementNonce {fork : Fork} {state state' : TransactionState}
    {tx : FrameTransaction} (passed : checkFrameNonce state tx = .ok ())
    (guard : (state.getAccount tx.sender).nonce ≠ State.MAX_NONCE)
    (incremented : state.incrementNonce fork tx.sender = .ok state') :
    checkFrameNonce state' tx = .error (.tooLow (tx.nonce.toNat + 1) tx.nonce.toNat) := by
  have held := (checkFrameNonce_eq_ok_iff state tx).mp passed
  have risen := State.TransactionState.nonce_incrementNonce guard incremented
  unfold checkFrameNonce
  simp only [risen, held, Nat.lt_add_one, ↓reduceIte]

/-! ## Passing inclusion -/

/-- A frame transaction passes its inclusion checks with a result exactly when each check passes.

The result holds the bound on the fork, so the fork needs no condition of its own.

The result holds the state with the read of the sender, and the nonce check passes on it. -/
theorem checkFrameInclusion_eq_ok_iff {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} :
    checkFrameInclusion chainId env used state tx = .ok included ↔
      checkFrameTransaction fork chainId tx = .ok included.validation ∧
        (frameReservations included.validation tx).1 ≤ env.gasLimit - used.execution ∧
        (frameReservations included.validation tx).2 ≤ env.gasLimit - used.state ∧
        calculateTotalBlobGas (.frame tx) ≤ maxBlobGasPerBlock env - used.blob ∧
        frameFees tx included.validation.maxGas (baseFeeOf env) (blobGasPriceOf env) =
          .ok included.fees ∧
        checkFrameNonce (state.recordAccountRead tx.sender) tx = .ok () ∧
        included.state = state.recordAccountRead tx.sender := by
  unfold checkFrameInclusion
  by_cases hf : Fork.hegota ≤ fork
  · simp only [hf, ↓reduceDIte]
    constructor
    · intro h
      obtain ⟨validation, hv, h⟩ := bind_ok_iff.mp h
      obtain ⟨u, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨fees, hfee, h⟩ := bind_ok_iff.mp h
      obtain ⟨u, hnonce, h⟩ := bind_ok_iff.mp h
      cases h
      obtain ⟨h1, h2, h3⟩ := checkGasCapacity_ok_iff.mp hc
      exact ⟨mapError_ok_iff.mp hv, h1, h2, h3, mapError_ok_iff.mp hfee,
        by cases u; exact mapError_ok_iff.mp hnonce, rfl⟩
    · rintro ⟨hv, h1, h2, h3, hfee, hnonce, hstate⟩
      obtain ⟨since, validation, fees, checked⟩ := included
      dsimp only at hv h1 h2 h3 hfee hnonce hstate
      subst hstate
      refine bind_ok_iff.mpr ⟨validation, mapError_ok_iff.mpr hv,
        bind_ok_iff.mpr ⟨(), checkGasCapacity_ok_iff.mpr ⟨h1, h2, h3⟩,
          bind_ok_iff.mpr ⟨fees, mapError_ok_iff.mpr hfee,
            bind_ok_iff.mpr ⟨(), mapError_ok_iff.mpr hnonce, rfl⟩⟩⟩⟩
  · exact absurd included.since hf

/-- A frame transaction that may enter its block passes its static rules and fits in the block.

Each of its reservations fits in what the block has left, its blob gas too. -/
theorem checkFrameInclusion_ok {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    checkFrameTransaction fork chainId tx = .ok included.validation ∧
      (frameReservations included.validation tx).1 ≤ env.gasLimit - used.execution ∧
      (frameReservations included.validation tx).2 ≤ env.gasLimit - used.state ∧
      calculateTotalBlobGas (.frame tx) ≤ maxBlobGasPerBlock env - used.blob := by
  obtain ⟨hv, h1, h2, h3, -⟩ := checkFrameInclusion_eq_ok_iff.mp h
  exact ⟨hv, h1, h2, h3⟩

/-- The checks of a frame transaction compute its fees at the base fees of the block. -/
theorem checkFrameInclusion_frameFees {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    frameFees tx included.validation.maxGas (baseFeeOf env) (blobGasPriceOf env) =
      .ok included.fees :=
  (checkFrameInclusion_eq_ok_iff.mp h).2.2.2.2.1

/-- The checks of a frame transaction pass the nonce check on the state before them. -/
theorem checkFrameInclusion_checkFrameNonce {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    checkFrameNonce state tx = .ok () :=
  (checkFrameInclusion_eq_ok_iff.mp h).2.2.2.2.2.1

/-- The frames of a frame transaction that passes its checks run from the state with one read.

That read is the account of the sender. -/
theorem checkFrameInclusion_state {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    included.state = state.recordAccountRead tx.sender :=
  (checkFrameInclusion_eq_ok_iff.mp h).2.2.2.2.2.2

/-- The gas price that a passing frame transaction shows its frames is at least the base fee. -/
theorem checkFrameInclusion_baseFee_le {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    baseFeeOf env ≤ included.fees.gasPrice :=
  frameFees_baseFee_le (checkFrameInclusion_frameFees h)

/-- A frame transaction that may enter its block may enter it again on other gas counters.

Only the capacity check reads the counters, so it suffices that the reservations fit them. -/
theorem checkFrameInclusion_of_checkGasCapacity {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used other : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included)
    (hcapacity : checkGasCapacity env other (frameReservations included.validation tx).1
      (frameReservations included.validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok ()) :
    checkFrameInclusion chainId env other state tx = .ok included := by
  obtain ⟨hv, -, -, -, hfee, hnonce, hstate⟩ := checkFrameInclusion_eq_ok_iff.mp h
  obtain ⟨h1, h2, h3⟩ := checkGasCapacity_ok_iff.mp hcapacity
  exact checkFrameInclusion_eq_ok_iff.mpr ⟨hv, h1, h2, h3, hfee, hnonce, hstate⟩

/-- A frame transaction that may enter its block may enter it, with the same result, after less gas.

Less gas means no more of each of the three gases. -/
theorem checkFrameInclusion_of_le_used {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used used' : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (hx : used'.execution ≤ used.execution) (hs : used'.state ≤ used.state)
    (hb : used'.blob ≤ used.blob)
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    checkFrameInclusion chainId env used' state tx = .ok included := by
  obtain ⟨-, h1, h2, h3⟩ := checkFrameInclusion_ok h
  exact checkFrameInclusion_of_checkGasCapacity h
    (checkGasCapacity_of_le hx hs hb (checkGasCapacity_ok_iff.mpr ⟨h1, h2, h3⟩))

/-! ## Failing inclusion -/

/-- A frame transaction fails its inclusion exactly when one of its five checks fails.

The checks run in order: the fork, the static rules, the gas left, the fee budget, the nonce.

Each failing case reports the error of the first failing check. -/
theorem checkFrameInclusion_eq_error_iff {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {e : InclusionError} :
    checkFrameInclusion chainId env used state tx = .error e ↔
      (fork < .hegota ∧ e = .transaction (.unsupportedType FRAME_TX_TYPE)) ∨
        (Fork.hegota ≤ fork ∧
          ∃ err, checkFrameTransaction fork chainId tx = .error err ∧ e = .transaction err) ∨
        (Fork.hegota ≤ fork ∧
          ∃ validation, checkFrameTransaction fork chainId tx = .ok validation ∧
            checkGasCapacity env used (frameReservations validation tx).1
              (frameReservations validation tx).2 (calculateTotalBlobGas (.frame tx)) =
              .error e) ∨
        (Fork.hegota ≤ fork ∧
          ∃ validation, checkFrameTransaction fork chainId tx = .ok validation ∧
            checkGasCapacity env used (frameReservations validation tx).1
              (frameReservations validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok () ∧
            ∃ err, frameFees tx validation.maxGas (baseFeeOf env) (blobGasPriceOf env) =
                .error err ∧
              e = .transaction (.frameFee err)) ∨
        (Fork.hegota ≤ fork ∧
          ∃ validation fees, checkFrameTransaction fork chainId tx = .ok validation ∧
            checkGasCapacity env used (frameReservations validation tx).1
              (frameReservations validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok () ∧
            frameFees tx validation.maxGas (baseFeeOf env) (blobGasPriceOf env) = .ok fees ∧
            ∃ err, checkFrameNonce (state.recordAccountRead tx.sender) tx = .error err ∧
              e = .transaction (.frameNonce err)) := by
  unfold checkFrameInclusion
  by_cases hf : Fork.hegota ≤ fork
  · have hnotlt : ¬fork < .hegota := Nat.not_lt.mpr hf
    simp only [hf, ↓reduceDIte, hnotlt, false_and, false_or, true_and]
    cases hv : checkFrameTransaction fork chainId tx with
    | error err =>
      simp [Except.mapError, bind, Except.bind, eq_comm]
    | ok validation =>
      cases hc : checkGasCapacity env used (frameReservations validation tx).1
          (frameReservations validation tx).2 (calculateTotalBlobGas (.frame tx)) with
      | error cerr =>
        simp [Except.mapError, bind, Except.bind, hc, eq_comm]
      | ok u =>
        cases u
        cases hfee : frameFees tx validation.maxGas (baseFeeOf env) (blobGasPriceOf env) with
        | error ferr =>
          simp [Except.mapError, bind, Except.bind, hc, hfee, eq_comm]
        | ok fees =>
          cases hnonce : checkFrameNonce (state.recordAccountRead tx.sender) tx with
          | error nerr =>
            simp [Except.mapError, bind, Except.bind, hc, hfee, eq_comm]
          | ok checked =>
            cases checked
            simp [Except.mapError, bind, Except.bind, pure, Except.pure, hc, hfee]
  · have hlt : fork < .hegota := Nat.lt_of_not_ge hf
    simp only [hf, ↓reduceDIte, hlt, true_and, false_and, or_false, throw, throwThe,
      MonadExceptOf.throw, Except.error.injEq]
    exact eq_comm

/-- A frame transaction fails its inclusion with a rule of the transaction, or for gas left. -/
theorem checkFrameInclusion_error {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction} {e : InclusionError}
    (h : checkFrameInclusion chainId env used state tx = .error e) :
    (∃ t, e = .transaction t) ∨ (∃ gas available, e = .gasAllowanceExceeded gas available) ∨
      ∃ blob available, e = .blobGasLimitExceeded blob available := by
  rcases checkFrameInclusion_eq_error_iff.mp h with
    ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩ | ⟨-, _, -, hc⟩ | ⟨-, _, -, -, _, -, rfl⟩ |
    ⟨-, _, _, -, -, -, _, -, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr (checkGasCapacity_error hc)
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

end EthLib.Execution.Transactions
