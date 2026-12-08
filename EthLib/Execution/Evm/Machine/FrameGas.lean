module

public import EthLib.Execution.Evm.Machine.Frame

/-!
# `Evm.Machine.FrameGas`

The gas meter of a frame transaction: execution gas, and the state gas pool of the frame.

[EIP-8141][eip-8141] gives each frame its own two budgets, and drops the reservoir of EIP-8037.

Every call depth of the frame draws state gas from one pool, and execution gas never pays for it.

[eip-8141]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8141.md#frame-gas-pools
-/

@[expose] public section

namespace EthLib.Execution.Evm

/-- The meter of one call in a frame transaction. -/
structure FrameGasMeter where
  /-- The execution gas left, which the GAS instruction pushes. -/
  gasLeft : Nat
  /-- The state gas left in the pool of the frame, which the call holds while it runs. -/
  pool : Nat
  /-- The pool that a rollback puts back: the pool at the start of the call. -/
  baseline : Nat
  deriving DecidableEq, Repr

namespace FrameGasMeter

/-- The meter after a charge of `amount` state gas, or out of gas when the pool holds less. -/
def chargeState (meter : FrameGasMeter) (amount : Nat) : Except EvmError FrameGasMeter :=
  -- EIP-8141, Frame gas pools: a charge past the pool halts the call, as out of gas.
  if meter.pool < amount then .error .outOfGas else .ok { meter with pool := meter.pool - amount }

end FrameGasMeter

/-- The pool of a frame passes whole to each call, and comes back when the call ends. -/
instance : GasMeter FrameGasMeter where
  charge meter amount :=
    if meter.gasLeft < amount then .error .outOfGas
    else .ok { meter with gasLeft := meter.gasLeft - amount }
  chargeState := FrameGasMeter.chargeState
  -- A refill undoes a charge of the frame, so it goes back into the pool.
  refill meter amount := { meter with pool := meter.pool + amount }
  gasLeft meter := meter.gasLeft
  gasHeld meter := meter.gasLeft
  reservoir meter := meter.pool
  -- An exceptional halt rolls the pool back and leaves no execution gas.
  exhaust meter := { meter with gasLeft := 0, pool := meter.baseline }
  -- A revert undoes the state of the call, so the pool goes back to its start.
  rollback meter := { meter with pool := meter.baseline }
  start gas pool := ⟨gas, pool, pool⟩
  drain meter := { meter with pool := 0 }
  credit meter gas pool := { meter with gasLeft := meter.gasLeft + gas, pool := meter.pool + pool }
  absorb meter child _ :=
    { meter with gasLeft := meter.gasLeft + child.gasLeft, pool := meter.pool + child.pool }
  commit meter := { meter with baseline := meter.pool }
  stateGasUsed meter := (meter.baseline : Int) - meter.pool

/-- The meter of a frame transaction obeys the laws of a meter. -/
instance : LawfulGasMeter FrameGasMeter where
  gasLeft_le_gasHeld _ := Nat.le_refl _
  gasHeld_charge {meter after amount} h := by
    simp only [GasMeter.charge] at h
    split at h
    · cases h
    · cases h
      simp only [GasMeter.gasHeld]
      omega
  gasHeld_chargeState {meter after amount} h := by
    simp only [GasMeter.chargeState, FrameGasMeter.chargeState] at h
    split at h
    · cases h
    · cases h
      exact Nat.le_refl _
  charge_error {meter amount e} h := by
    simp only [GasMeter.charge] at h
    split at h <;> cases h
    rfl
  chargeState_error {meter amount e} h := by
    simp only [GasMeter.chargeState, FrameGasMeter.chargeState] at h
    split at h <;> cases h
    rfl
  gasHeld_refill _ _ := Nat.le_refl _
  gasHeld_exhaust _ := rfl
  gasHeld_rollback _ := Nat.le_refl _
  gasHeld_start _ _ := rfl
  gasHeld_drain _ := rfl
  gasHeld_credit _ _ _ := rfl
  gasHeld_absorb _ _ _ := rfl

end EthLib.Execution.Evm
