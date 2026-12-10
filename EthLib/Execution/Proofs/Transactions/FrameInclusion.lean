module

public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Except

/-!
# Proofs: the inclusion of a frame transaction

A frame transaction that may enter its block fits in the gas that the block has left.

It fits in each dimension, by the exact reservations of EIP-8141.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Fees.BlobBaseFee (calculateTotalBlobGas)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)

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
  unfold checkFrameInclusion at h
  split at h
  · obtain ⟨validation, hv, h⟩ := bind_ok_iff.mp h
    obtain ⟨u, hc, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨st, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨mapError_ok_iff.mp hv, checkGasCapacity_ok_iff.mp hc⟩
  · cases h

/-- A frame transaction that may enter its block may enter it again on other gas counters.

Only the capacity check reads the counters, so it suffices that the reservations fit them. -/
theorem checkFrameInclusion_of_checkGasCapacity {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used other : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included)
    (hcapacity : checkGasCapacity env other (frameReservations included.validation tx).1
      (frameReservations included.validation tx).2 (calculateTotalBlobGas (.frame tx)) = .ok ()) :
    checkFrameInclusion chainId env other state tx = .ok included := by
  unfold checkFrameInclusion at h ⊢
  by_cases hf : Fork.hegota ≤ fork
  · simp only [hf, ↓reduceDIte] at h ⊢
    obtain ⟨validation, hv, h⟩ := bind_ok_iff.mp h
    obtain ⟨unitResult, _, h⟩ := bind_ok_iff.mp h
    cases unitResult
    obtain ⟨fees, hfee, h⟩ := bind_ok_iff.mp h
    obtain ⟨checked, hchecked, h⟩ := bind_ok_iff.mp h
    cases h
    -- The validation, the fees and the state checks do not read the counters.
    exact bind_ok_iff.mpr ⟨validation, hv,
      bind_ok_iff.mpr ⟨(), hcapacity,
        bind_ok_iff.mpr ⟨fees, hfee, bind_ok_iff.mpr ⟨checked, hchecked, rfl⟩⟩⟩⟩
  · simp only [hf, ↓reduceDIte] at h
    cases h

/-- A transaction fails to fit in what its block has left only for its gas or its blob gas. -/
theorem checkGasCapacity_error {fork : Fork} {env : BlockEnvironment fork} {used : BlockGas}
    {execution state blob : Nat} {e : InclusionError}
    (h : checkGasCapacity env used execution state blob = .error e) :
    (∃ gas available, e = .gasAllowanceExceeded gas available) ∨
      ∃ blob available, e = .blobGasLimitExceeded blob available := by
  unfold checkGasCapacity failIf at h
  by_cases h1 : env.gasLimit - used.execution < execution <;>
    by_cases h2 : env.gasLimit - used.state < state <;>
    by_cases h3 : maxBlobGasPerBlock env - used.blob < blob <;>
    simp [h1, h2, h3, bind, Except.bind] at h <;>
    first | exact .inl ⟨_, _, h.symm⟩ | exact .inr ⟨_, _, h.symm⟩

/-- A frame transaction fails its inclusion with a rule of the transaction, or for gas left. -/
theorem checkFrameInclusion_error {fork : Fork} {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction} {e : InclusionError}
    (h : checkFrameInclusion chainId env used state tx = .error e) :
    (∃ t, e = .transaction t) ∨ (∃ gas available, e = .gasAllowanceExceeded gas available) ∨
      ∃ blob available, e = .blobGasLimitExceeded blob available := by
  unfold checkFrameInclusion at h
  by_cases hf : Fork.hegota ≤ fork
  · simp only [hf, ↓reduceDIte] at h
    rcases bind_eq_error h with h | ⟨validation, -, h⟩
    · obtain ⟨_, -, rfl⟩ := mapError_eq_error h
      exact .inl ⟨_, rfl⟩
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact .inr (checkGasCapacity_error h)
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · obtain ⟨_, -, rfl⟩ := mapError_eq_error h
      exact .inl ⟨_, rfl⟩
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · obtain ⟨_, -, rfl⟩ := mapError_eq_error h
      exact .inl ⟨_, rfl⟩
    · cases h
  · simp only [hf, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw] at h
    cases h
    exact .inl ⟨_, rfl⟩

/-- The gas check of a block passes at every point that has used no more of each gas. -/
theorem checkGasCapacity_mono {fork : Fork} {env : BlockEnvironment fork}
    {used used' : BlockGas} {execution state blob : Nat}
    (hx : used'.execution ≤ used.execution) (hs : used'.state ≤ used.state)
    (hb : used'.blob ≤ used.blob)
    (h : checkGasCapacity env used execution state blob = .ok ()) :
    checkGasCapacity env used' execution state blob = .ok () := by
  obtain ⟨h1, h2, h3⟩ := checkGasCapacity_ok_iff.mp h
  exact checkGasCapacity_ok_iff.mpr ⟨by omega, by omega, by omega⟩

/-- A frame transaction admissible after `used` is admissible with the same result after `used'`.

Each dimension of `used'` must be at most the corresponding dimension of `used`. -/
theorem checkFrameInclusion_of_le_used {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used used' : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    (hx : used'.execution ≤ used.execution) (hs : used'.state ≤ used.state)
    (hb : used'.blob ≤ used.blob)
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    checkFrameInclusion chainId env used' state tx = .ok included := by
  obtain ⟨-, h1, h2, h3⟩ := checkFrameInclusion_ok h
  exact checkFrameInclusion_of_checkGasCapacity h
    (checkGasCapacity_mono hx hs hb (checkGasCapacity_ok_iff.mpr ⟨h1, h2, h3⟩))

end EthLib.Execution.Transactions
