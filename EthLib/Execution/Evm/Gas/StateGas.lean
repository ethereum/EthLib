module

public import EthLib.Execution.Evm.Errors

/-!
# `Evm.Gas.StateGas`

The gas meter of Glamsterdam, which meters state gas beside execution gas, by [EIP-8037][eip8037].

The comments cite these sections of EIP-8037, which has the status Last Call:

- New parameters, the table of new constants;
- Parameter changes, the state gas of each state creation;
- Transaction-level gas accounting (reservoir model), the counters and their charges;
- Gas accounting for halts and reverts, the rollback, the commit and the merge of a child;
- System contracts and system transactions, the margin of a system call;
- Deriving the cost per state byte (`CPSB`), and Deriving byte size for new slots and accounts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

namespace GasCosts

/-- `CPSB` = 1530, the state gas of one new byte of state (EIP-8037, New parameters). -/
def CPSB : Nat :=
  -- Half of a 150M block gas limit, over 2,628,000 blocks a year, per byte of 120 GiB.
  --
  -- That is (150M / 2) * 2,628,000 / (120 * 2^30) ≈ 1529.7, rounded to 1530.
  --
  -- EIP-8037 derives it in Deriving the cost per state byte (`CPSB`).
  1530

/-- `STATE_BYTES_PER_STORAGE_SET` = 64, the bytes of a new slot (EIP-8037, New parameters). -/
def STATE_BYTES_PER_STORAGE_SET : Nat :=
  -- A 32-byte slot hash and a 32-byte value.
  --
  -- EIP-8037 counts them in Deriving byte size for new slots and accounts.
  64

/-- `STATE_BYTES_PER_NEW_ACCOUNT` = 120, the bytes of a new account (EIP-8037, New parameters). -/
def STATE_BYTES_PER_NEW_ACCOUNT : Nat :=
  -- The account hash 32 bytes, nonce 8, balance 16, code hash 32 and storage root 32.
  --
  -- EIP-8037 counts them in Deriving byte size for new slots and accounts.
  120

/-- `STATE_BYTES_PER_AUTH_BASE` = 23, the bytes of a delegation (EIP-8037, New parameters). -/
def STATE_BYTES_PER_AUTH_BASE : Nat :=
  -- The 3-byte prefix `0xef0100` and the 20-byte delegate address of EIP-7702.
  --
  -- EIP-8037 counts them in Deriving byte size for new slots and accounts.
  23

/-- The state gas of a new storage slot (EIP-8037, Parameter changes). -/
def STORAGE_SET_STATE_GAS : Nat :=
  -- The new state gas of `GAS_STORAGE_SET`.
  --
  -- It is `STATE_BYTES_PER_STORAGE_SET x CPSB` = 64 * 1530 = 97920.
  STATE_BYTES_PER_STORAGE_SET * CPSB

/-- The state gas of a new account (EIP-8037, Parameter changes). -/
def NEW_ACCOUNT_STATE_GAS : Nat :=
  -- The new state gas of `GAS_CREATE`, `GAS_NEW_ACCOUNT` and `PER_EMPTY_ACCOUNT_COST`.
  --
  -- Each is `STATE_BYTES_PER_NEW_ACCOUNT x CPSB` = 120 * 1530 = 183600.
  STATE_BYTES_PER_NEW_ACCOUNT * CPSB

/-- The state gas of a new delegation of EIP-7702 (EIP-8037, Parameter changes). -/
def AUTH_BASE_STATE_GAS : Nat :=
  -- The new state gas of `PER_AUTH_BASE_COST`.
  --
  -- It is `STATE_BYTES_PER_AUTH_BASE x CPSB` = 23 * 1530 = 35190.
  STATE_BYTES_PER_AUTH_BASE * CPSB

/-- `SYSTEM_MAX_SSTORES_PER_CALL` = 16, new slots per system call (EIP-8037, New parameters). -/
def SYSTEM_MAX_SSTORES_PER_CALL : Nat :=
  -- A margin, not a bound derived from any system contract.
  --
  -- It sizes the reservoir of a system call: 97920 * 16 = 1566720 state gas.
  --
  -- EIP-8037 states both in System contracts and system transactions.
  16

end GasCosts

/-- The gas counters of one frame from Glamsterdam, under the reservoir model of EIP-8037.

The first five fields are counters of EIP-8037, and the last is EthLib's own record.

EIP-8037 defines its counters in Transaction-level gas accounting (reservoir model). -/
structure StateGasMeter where
  /-- `gas_left` of EIP-8037, the execution gas left, which the GAS instruction pushes.

  Charges lower it, while refills, rollbacks and repayments credit it.

  A child's exit adds the child's own, and a halt sets it to 0.

  A charge of state gas reaches it only past the reservoir. -/
  gasLeft : Nat
  /-- `state_gas_reservoir` of EIP-8037, the state gas that a charge of state gas draws first.

  A refill can raise it, a repayment lowers it, and a rollback sets it back to the baseline.

  A child takes all of it on entry and gives it back on exit. -/
  reservoir : Nat
  /-- `state_gas_baseline` of EIP-8037, the reservoir that a rollback restores.

  It is the reservoir at the entry of the frame, or at the last commit. -/
  baseline : Nat
  /-- `state_gas_from_gas_left` of EIP-8037, the state gas drawn from `gas_left`, not credited back.

  A charge past the reservoir raises it.

  A refill, a rollback, a commit or a repayment lowers it.

  The merge of a child adds the child's own. -/
  spill : Nat
  /-- `state_gas_committed` of EIP-8037, drawn state gas that a rollback does not credit back.

  A commit raises it, a rollback to the start clears it, and only the top frame commits. -/
  committed : Nat
  /-- The reservoir at the start of the frame, which EthLib records and EIP-8037 does not name.

  A rollback to the start restores it, and the net state gas used is measured from it.

  EIP-8037 asks for that rollback when a transaction fails before its top frame is entered.

  Its section is Gas accounting for halts and reverts. -/
  grant : Nat
  deriving DecidableEq, Repr

namespace StateGasMeter

/-- The meter of a frame that starts with `gas` execution gas and a reservoir of `reservoir`. -/
def start (gas reservoir : Nat) : StateGasMeter :=
  -- EIP-8037 starts each counter in Transaction-level gas accounting (reservoir model).
  {
    -- The gas left: the execution gas that the frame receives.
    gasLeft := gas
    -- The reservoir, passed to the frame in full.
    reservoir := reservoir
    -- The baseline: the reservoir at the entry of the call frame.
    baseline := reservoir
    -- The state gas from the gas left: 0 at the start of each call frame.
    spill := 0
    -- The committed state gas: 0, as only a commit raises it.
    committed := 0
    -- The reservoir at the start, which EthLib records and EIP-8037 does not name.
    grant := reservoir }

/-- The meter after a charge of `amount` execution gas, or out of gas. -/
def charge (meter : StateGasMeter) (amount : Nat) : Except EvmError StateGasMeter :=
  -- Less gas left than the charge: out of gas, so `Z` of YP §9.4.2 holds.
  if meter.gasLeft < amount then .error .outOfGas
  -- The charge deducts from the gas left only.
  --
  -- EIP-8037 states this in Transaction-level gas accounting (reservoir model).
  else .ok { meter with gasLeft := meter.gasLeft - amount }

/-- The meter after a charge of `amount` state gas, or out of gas. -/
def chargeState (meter : StateGasMeter) (amount : Nat) : Except EvmError StateGasMeter :=
  -- The charge deducts from the reservoir first.
  --
  -- EIP-8037 states each branch in Transaction-level gas accounting (reservoir model).
  if amount ≤ meter.reservoir then .ok { meter with reservoir := meter.reservoir - amount }
  -- Past the reservoir, the rest deducts from the gas left.
  else if amount ≤ meter.reservoir + meter.gasLeft then
    -- The rest, beyond the reservoir.
    let rest := amount - meter.reservoir
    -- The reservoir is empty, and the state gas from the gas left grows by the rest.
    .ok { meter with reservoir := 0, gasLeft := meter.gasLeft - rest, spill := meter.spill + rest }
  -- The two pools together hold less than the charge: out of gas.
  else .error .outOfGas

/-- The meter after a refill of `amount` state gas, for a state creation that is undone. -/
def refill (meter : StateGasMeter) (amount : Nat) : StateGasMeter :=
  -- The refill undoes the charges in reverse, so the gas left, charged last, is credited first.
  --
  -- That credit stops at the state gas drawn from the gas left.
  --
  -- EIP-8037 states it in Transaction-level gas accounting (reservoir model).
  let back := min amount meter.spill
  { meter with
    -- The gas left gains that part.
    gasLeft := meter.gasLeft + back
    -- The state gas from the gas left loses the same part.
    spill := meter.spill - back
    -- Any remainder goes to the reservoir.
    reservoir := meter.reservoir + (amount - back) }

/-- The meter after a commit: a rollback then does not credit back the state gas drawn so far. -/
def commit (meter : StateGasMeter) : StateGasMeter :=
  -- The commit of EIP-8037, Gas accounting for halts and reverts.
  --
  -- Only the top frame commits, after the state gas of its EIP-7702 authorizations.
  { meter with
    -- The state gas from the gas left adds to the committed state gas.
    committed := meter.committed + meter.spill
    -- The baseline becomes the reservoir.
    baseline := meter.reservoir
    -- The state gas from the gas left becomes 0.
    spill := 0 }

/-- The meter after a rollback to the baseline, when the frame reverts or halts.

EthLib derives `evm_state_gas_used` of EIP-8037 from the counters, so it needs no update here. -/
def restore (meter : StateGasMeter) : StateGasMeter :=
  -- The restore of EIP-8037, Gas accounting for halts and reverts.
  { meter with
    -- The state gas from the gas left returns to the gas left.
    gasLeft := meter.gasLeft + meter.spill
    -- The state gas from the gas left becomes 0.
    spill := 0
    -- The reservoir becomes the baseline.
    reservoir := meter.baseline }

/-- The meter after a rollback to the start of the frame, which also undoes the commits. -/
def restoreToEntry (meter : StateGasMeter) : StateGasMeter :=
  -- The rollback that EIP-8037 asks for when a transaction fails before its top frame is entered.
  --
  -- EIP-8037 states it, without naming the step, in Gas accounting for halts and reverts.
  { meter with
    -- The state gas from the gas left and the committed state gas both return to the gas left.
    gasLeft := meter.gasLeft + meter.spill + meter.committed
    -- The state gas from the gas left is then 0.
    spill := 0
    -- The committed state gas is then 0.
    committed := 0
    -- The reservoir goes back to its value at the start of the frame.
    reservoir := meter.grant
    -- The baseline goes back to the reservoir at the start of the frame.
    baseline := meter.grant }

/-- The meter after an exceptional halt: a rollback, then no execution gas left. -/
def halt (meter : StateGasMeter) : StateGasMeter :=
  -- The same restore, and the gas left of the frame is consumed.
  --
  -- EIP-8037 states this in Gas accounting for halts and reverts.
  { meter.restore with gasLeft := 0 }

/-- The meter after the reservoir repays the state gas drawn from the gas left, as both allow. -/
def repay (meter : StateGasMeter) : StateGasMeter :=
  -- The least of the reservoir and the state gas from the gas left, on the merge of a child.
  --
  -- A refill in another frame can credit the reservoir for a charge that the gas left paid.
  --
  -- EIP-8037 states this step and its reason in Gas accounting for halts and reverts.
  let back := min meter.reservoir meter.spill
  { meter with
    -- The gas left gains it.
    gasLeft := meter.gasLeft + back
    -- The reservoir loses it.
    reservoir := meter.reservoir - back
    -- The state gas from the gas left loses it.
    spill := meter.spill - back }

/-- The meter of a frame that passes on its whole reservoir to a message.

The reservoir comes back when the message ends. -/
def drain (meter : StateGasMeter) : StateGasMeter :=
  -- The parent keeps none of the reservoir while the child runs.
  --
  -- EIP-8037 states this in Transaction-level gas accounting (reservoir model).
  { meter with reservoir := 0 }

/-- The meters of the caller and of the child of a call. -/
structure CallMeters where
  /-- The meter of the calling frame. -/
  caller : StateGasMeter
  /-- The meter of the child frame. -/
  child : StateGasMeter
  deriving DecidableEq, Repr

/-- The caller and the child at the start of a call that passes on `gas` execution gas.

The caller has already paid `gas`. -/
def enter (meter : StateGasMeter) (gas : Nat) : CallMeters :=
  -- The caller already applied the 63/64 rule to the gas left alone to get `gas`.
  --
  -- The reservoir passes to the child in full.
  --
  -- EIP-8037 states this in Transaction-level gas accounting (reservoir model).
  {
    -- The caller keeps none of its reservoir.
    caller := meter.drain
    -- The child starts with `gas` and the whole reservoir of the caller.
    child := start gas meter.reservoir }

/-- The caller after a child that never ran: it gets back the gas and the reservoir of the child. -/
def cancel (caller child : StateGasMeter) : StateGasMeter :=
  -- EthLib's step: EIP-8037 names none for a child frame that is never entered.
  { caller with
    -- The execution gas passed on returns to the gas left.
    gasLeft := caller.gasLeft + child.gasLeft
    -- The reservoir passed on returns to the reservoir.
    reservoir := caller.reservoir + child.reservoir }

/-- The caller after its child ends with the meter `child`, which succeeded or rolled back. -/
def absorb (caller child : StateGasMeter) (succeeded : Bool) : StateGasMeter :=
  -- The merge of EIP-8037, Gas accounting for halts and reverts.
  let merged :=
    { caller with
      -- The gas left of the child returns to the parent: none after a halt.
      gasLeft := caller.gasLeft + child.gasLeft
      -- The reservoir of the child becomes the parent's again.
      --
      -- EIP-8037 states this in Transaction-level gas accounting (reservoir model).
      reservoir := caller.reservoir + child.reservoir
      -- The state gas from the gas left of the child adds to the parent's: 0 after a rollback.
      spill := caller.spill + child.spill }
  -- The repayment applies to a child that succeeds only.
  if succeeded then merged.repay else merged

/-- The execution gas that the meter holds: the gas left, and the state gas drawn from it.

Charges of state gas, refills, rollbacks to the baseline and repayments keep it.

A charge of execution gas, a commit or a halt lowers it.

A rollback to the start raises it by the committed state gas. -/
def gasHeld (meter : StateGasMeter) : Nat :=
  -- The gas left plus the state gas from the gas left: EthLib's sum, which EIP-8037 does not name.
  meter.gasLeft + meter.spill

/-- The net state gas that the frame and its merged children have used since it started.

It can be negative.

Of the top frame at the end, it is `evm_state_gas_used` of EIP-8037. -/
def stateGasUsed (meter : StateGasMeter) : Int :=
  -- EthLib derives it from the counters, where EIP-8037 keeps a counter of its own.
  --
  -- The reservoir drawn since the start, plus the state gas from the gas left, committed or not.
  (meter.grant : Int) - meter.reservoir + meter.spill + meter.committed

end StateGasMeter

end EthLib.Execution.Evm
