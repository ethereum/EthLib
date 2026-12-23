module

public import EthLib.Execution.Proofs.Evm.Gas.StateGas

/-!
# Proofs: a state gas meter rebased on the meter of a first frame

A rebase puts the charges of a first meter back on a fresh meter with the same gas left.

Each operation of a frame commutes with it, but a refill and a merge credit the spill first.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.StateGasMeter

/-- The meter `fresh` with the charges of the meter `first` put back.

The spill of `first` adds to that of `fresh`.

The baseline, the committed spill and the starting reservoir become those of `first`.

Those of `fresh` are dropped, as a fresh top frame keeps them at their start. -/
def rebase (first fresh : StateGasMeter) : StateGasMeter :=
  { fresh with
    -- The state gas that `first` drew from its gas left, on top of what `fresh` drew.
    spill := fresh.spill + first.spill
    -- The reservoir that a rollback of `first` restores.
    baseline := first.baseline
    -- The state gas that `first` committed.
    committed := first.committed
    -- The reservoir that `first` started with.
    grant := first.grant }

/-- The meter that a message ends with after `error`: kept, rolled back, or halted.

A message with no error keeps its meter, a revert rolls it back, and any other error halts it. -/
def settle (error : Option EvmError) (meter : StateGasMeter) : StateGasMeter :=
  if error = none then meter
  else if error = some .revert then meter.restore
  else meter.halt

/-- The end meter of a run from `first`, from the end meter `fresh` of the run from a fresh meter.

The fresh run ended with `error`, and the rebased meter is settled by that error. -/
def rebaseEnd (first : StateGasMeter) (error : Option EvmError) (fresh : StateGasMeter) :
    StateGasMeter :=
  (first.rebase fresh).settle error

variable (first : StateGasMeter)

/-! ## What a rebase keeps -/

/-- A rebase keeps the gas left. -/
@[simp] theorem gasLeft_rebase (meter : StateGasMeter) :
    (first.rebase meter).gasLeft = meter.gasLeft :=
  rfl

/-- A rebase keeps the reservoir. -/
@[simp] theorem reservoir_rebase (meter : StateGasMeter) :
    (first.rebase meter).reservoir = meter.reservoir :=
  rfl

/-- A rebase adds the spill of the first meter. -/
@[simp] theorem spill_rebase (meter : StateGasMeter) :
    (first.rebase meter).spill = meter.spill + first.spill :=
  rfl

/-! ## Operations that commute with a rebase -/

/-- A charge of execution gas commutes with a rebase. -/
theorem charge_rebase (meter : StateGasMeter) (amount : Nat) :
    (first.rebase meter).charge amount = first.rebase <$> meter.charge amount := by
  by_cases h : meter.gasLeft < amount <;> simp [charge, rebase, h, Functor.map, Except.map]

/-- A charge of state gas commutes with a rebase: the spill it adds lands on top. -/
theorem chargeState_rebase (meter : StateGasMeter) (amount : Nat) :
    (first.rebase meter).chargeState amount = first.rebase <$> meter.chargeState amount := by
  by_cases h1 : amount ≤ meter.reservoir
  · simp [chargeState, rebase, h1, Functor.map, Except.map]
  · by_cases h2 : amount ≤ meter.reservoir + meter.gasLeft
    · simp only [chargeState, rebase, h1, h2, ↓reduceIte, Functor.map, Except.map,
        Nat.add_right_comm]
    · simp [chargeState, rebase, h1, h2, Functor.map, Except.map]

/-- A refill commutes with a rebase when it credits back only spill of the fresh meter.

That holds when the first meter has no spill, or when the refill is within the fresh spill. -/
theorem refill_rebase (meter : StateGasMeter) {amount : Nat}
    (h : first.spill = 0 ∨ amount ≤ meter.spill) :
    (first.rebase meter).refill amount = first.rebase (meter.refill amount) := by
  obtain ⟨g, r, b, s, c, gr⟩ := meter
  simp only at h
  simp only [refill, rebase, StateGasMeter.mk.injEq, true_and, and_true]
  omega

/-- A refill that leaves no reservoir credits back at most the spill it finds. -/
theorem le_spill_of_refill {meter : StateGasMeter} {amount : Nat}
    (h : (meter.refill amount).reservoir = 0) : amount ≤ meter.spill := by
  simp only [refill] at h
  omega

/-- The return of a child that never ran commutes with a rebase of the caller. -/
theorem cancel_rebase (caller child : StateGasMeter) :
    cancel (first.rebase caller) child = first.rebase (cancel caller child) :=
  rfl

/-- A merge commutes with a rebase of the caller when its repayment takes no spill of `first`.

That holds when `first` has no spill, or when the child failed.

It holds too when the reservoir is within the spill of the fresh caller and child. -/
theorem absorb_rebase (caller child : StateGasMeter) {succeeded : Bool}
    (h : first.spill = 0 ∨ succeeded = false ∨
      caller.reservoir + child.reservoir ≤ caller.spill + child.spill) :
    absorb (first.rebase caller) child succeeded =
      first.rebase (absorb caller child succeeded) := by
  obtain ⟨g, r, b, s, c, gr⟩ := caller
  obtain ⟨g', r', b', s', c', gr'⟩ := child
  unfold absorb
  cases succeeded
  · simp only [Bool.false_eq_true, ↓reduceIte, rebase, StateGasMeter.mk.injEq, true_and,
      and_true]
    omega
  · simp only [Bool.true_eq_false, false_or] at h
    simp only [↓reduceIte, repay, rebase, StateGasMeter.mk.injEq, true_and, and_true]
    omega

/-- A merge that repays and leaves no reservoir had a reservoir within its spill. -/
theorem le_spill_of_absorb {caller child : StateGasMeter}
    (h : (absorb caller child true).reservoir = 0) :
    caller.reservoir + child.reservoir ≤ caller.spill + child.spill := by
  simp only [absorb, ↓reduceIte, repay] at h
  omega

/-- The return of a child that never ran never lowers the reservoir of the caller. -/
theorem reservoir_le_cancel (caller child : StateGasMeter) :
    caller.reservoir ≤ (cancel caller child).reservoir := by
  simp only [cancel]
  omega

/-! ## What a rollback sees -/

/-- A rollback sees no difference between a refill of a rebased meter and the rebased refill.

It credits the whole spill back to the gas left, however the refill split it. -/
theorem restore_refill_rebase (meter : StateGasMeter) (amount : Nat) :
    ((first.rebase meter).refill amount).restore =
      (first.rebase (meter.refill amount)).restore := by
  obtain ⟨g, r, b, s, c, gr⟩ := meter
  simp only [refill, rebase, restore, StateGasMeter.mk.injEq, and_true]
  omega

/-- A rollback sees no difference between a merge into a rebased caller and the rebased merge.

Its repayment moves state gas between the spill and the gas left, which the rollback adds up. -/
theorem restore_absorb_rebase (caller child : StateGasMeter) (succeeded : Bool) :
    (absorb (first.rebase caller) child succeeded).restore =
      (first.rebase (absorb caller child succeeded)).restore := by
  obtain ⟨g, r, b, s, c, gr⟩ := caller
  obtain ⟨g', r', b', s', c', gr'⟩ := child
  unfold absorb
  cases succeeded <;>
    simp only [Bool.false_eq_true, ↓reduceIte, repay, rebase, restore, StateGasMeter.mk.injEq,
      and_true] <;> omega

/-- Two meters that a rollback sees alike stay alike after the return of the same child. -/
theorem restore_cancel_congr {meter meter' : StateGasMeter} (h : meter.restore = meter'.restore)
    (child : StateGasMeter) : (cancel meter child).restore = (cancel meter' child).restore := by
  have hg := congrArg StateGasMeter.gasLeft h
  have hr := congrArg StateGasMeter.reservoir h
  have hb := congrArg StateGasMeter.baseline h
  have hc := congrArg StateGasMeter.committed h
  have hgr := congrArg StateGasMeter.grant h
  simp only [restore] at hg hr hb hc hgr
  simp only [cancel, restore, StateGasMeter.mk.injEq]
  exact ⟨by omega, hb, hb, trivial, hc, hgr⟩

/-- Two meters that a rollback sees alike halt alike. -/
theorem halt_eq_of_restore_eq {meter meter' : StateGasMeter} (h : meter.restore = meter'.restore) :
    meter.halt = meter'.halt := by
  simp only [halt, h]

/-! ## The meter of a failure -/

/-- A message with no error keeps its meter. -/
@[simp] theorem settle_none (meter : StateGasMeter) : meter.settle none = meter :=
  rfl

/-- A halted meter stays as it is when settled by any error. -/
@[simp] theorem settle_halt (error : Option EvmError) (meter : StateGasMeter) :
    meter.halt.settle error = meter.halt := by
  unfold settle
  split
  · rfl
  · split <;> rfl

/-- Two meters that a rollback sees alike settle alike after any error. -/
theorem settle_eq_of_restore_eq {meter meter' : StateGasMeter}
    (h : meter.restore = meter'.restore) {error : Option EvmError} (failed : error ≠ none) :
    meter.settle error = meter'.settle error := by
  unfold settle
  simp only [failed, ↓reduceIte]
  split
  · exact h
  · exact halt_eq_of_restore_eq h

/-- A rollback before or after a rebase rolls back to the same meter. -/
theorem restore_rebase_restore (meter : StateGasMeter) :
    (first.rebase meter.restore).restore = (first.rebase meter).restore := by
  simp only [restore, rebase, Nat.zero_add, Nat.add_assoc]

/-- A meter rolled back stays as it is when rolled back again. -/
@[simp] theorem restore_restore (meter : StateGasMeter) :
    meter.restore.restore = meter.restore := by
  simp [restore]

/-- A halt before or after a rebase halts to the same meter. -/
theorem halt_rebase_halt (meter : StateGasMeter) :
    (first.rebase meter.halt).halt = (first.rebase meter).halt :=
  rfl

/-- A fresh meter with the gas left and the reservoir of `first`, rebased on `first`, is `first`. -/
theorem rebase_start : first.rebase (start first.gasLeft first.reservoir) = first := by
  cases first
  simp [rebase, start]

/-- A run that succeeds ends with the rebased meter. -/
@[simp] theorem rebaseEnd_none (meter : StateGasMeter) :
    first.rebaseEnd none meter = first.rebase meter :=
  rfl

/-- A run that halts with another error ends with the rebased meter halted. -/
theorem rebaseEnd_of_ne {error : EvmError} (h : error ≠ .revert) (meter : StateGasMeter) :
    first.rebaseEnd (some error) meter = (first.rebase meter).halt := by
  simp [rebaseEnd, settle, h]

end EthLib.Execution.Evm.StateGasMeter
