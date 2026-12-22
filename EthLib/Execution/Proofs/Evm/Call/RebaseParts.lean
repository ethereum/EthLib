module

public import EthLib.Base.Proofs.ExceptRel
public import EthLib.Execution.Proofs.Evm.Call.Halts
public import EthLib.Execution.Proofs.Evm.Gas.StateGasRebase
public import EthLib.Execution.Proofs.Evm.Instructions.Storage

/-!
# Proofs: the parts of an instruction on a frame rebased on a first meter

A frame of a run from a fresh meter is seen in the run from a first meter by a rebase.

Each part of an instruction commutes with it, a halt up to its meter, and a refill when covered.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 ExceptRel Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## The rebased frame -/

/-- The frame `evm` of a run from a fresh meter, as the run from the meter `first` sees it.

Its meter is rebased on `first`, and its message holds the gas `gas`. -/
def Evm.rebaseTop (first : StateGasMeter) (gas : Nat) (evm : Evm fork StateGasMeter) :
    Evm fork StateGasMeter :=
  { evm with
    -- The meter with the charges of `first` put back.
    gas := first.rebase evm.gas
    -- The message with the gas of the message of the run from `first`.
    message := { evm.message with gas } }

/-- The frame with the meter that a failed message ends with.

A frame stopped by a revert gets its meter rolled back, and one stopped by another error halted.

A frame that runs, or that has no error, keeps its meter. -/
def Evm.settleFailure (evm : Evm fork StateGasMeter) : Evm fork StateGasMeter :=
  if evm.running = false then { evm with gas := evm.gas.settle evm.error } else evm

/-- The frame `after` of the run from `first` agrees with the frame `fresh` of the fresh run.

Then `after` is `fresh` rebased, up to the meter of a failure.

That holds when `first` has no spill, `fresh` has no reservoir, or `fresh` failed.

Otherwise it says nothing. -/
def RebasedFrame (first : StateGasMeter) (gas : Nat) (fresh after : Evm fork StateGasMeter) :
    Prop :=
  -- The rollback of a failure credits the whole spill back, however the frame split it.
  (first.spill = 0 ∨ fresh.gas.reservoir = 0 ∨ (fresh.running = false ∧ fresh.error ≠ none)) →
    after.settleFailure = (fresh.rebaseTop first gas).settleFailure

variable (first : StateGasMeter) (gas : Nat)

section Fields

variable (e : Evm fork StateGasMeter)

/-- The rebased frame keeps the program counter. -/
@[simp] theorem Evm.pc_rebaseTop : (e.rebaseTop first gas).pc = e.pc := by cases e; rfl
/-- The rebased frame keeps the stack. -/
@[simp] theorem Evm.stack_rebaseTop : (e.rebaseTop first gas).stack = e.stack := by cases e; rfl
/-- The rebased frame keeps the memory. -/
@[simp] theorem Evm.memory_rebaseTop : (e.rebaseTop first gas).memory = e.memory := by
  cases e; rfl
/-- The rebased frame keeps the code. -/
@[simp] theorem Evm.code_rebaseTop : (e.rebaseTop first gas).code = e.code := by cases e; rfl
/-- The rebased frame keeps the jump destinations. -/
@[simp] theorem Evm.validJumpDestinations_rebaseTop :
    (e.rebaseTop first gas).validJumpDestinations = e.validJumpDestinations := by cases e; rfl
/-- The rebased frame holds the rebased meter. -/
@[simp] theorem Evm.gas_rebaseTop : (e.rebaseTop first gas).gas = first.rebase e.gas := by
  cases e; rfl
/-- The rebased frame keeps the running flag. -/
@[simp] theorem Evm.running_rebaseTop : (e.rebaseTop first gas).running = e.running := by
  cases e; rfl
/-- The rebased frame holds the message with the gas of the run from the first meter. -/
@[simp] theorem Evm.message_rebaseTop :
    (e.rebaseTop first gas).message = { e.message with gas } := by cases e; rfl
/-- The rebased frame keeps the output. -/
@[simp] theorem Evm.output_rebaseTop : (e.rebaseTop first gas).output = e.output := by
  cases e; rfl
/-- The rebased frame keeps the return data. -/
@[simp] theorem Evm.returnData_rebaseTop :
    (e.rebaseTop first gas).returnData = e.returnData := by cases e; rfl
/-- The rebased frame keeps the state. -/
@[simp] theorem Evm.state_rebaseTop : (e.rebaseTop first gas).state = e.state := by cases e; rfl
/-- The rebased frame keeps the substate. -/
@[simp] theorem Evm.substate_rebaseTop : (e.rebaseTop first gas).substate = e.substate := by
  cases e; rfl
/-- The rebased frame keeps the error. -/
@[simp] theorem Evm.error_rebaseTop : (e.rebaseTop first gas).error = e.error := by cases e; rfl

end Fields

/-- A frame built with a rebased meter and the message with `gas` is the rebased frame. -/
theorem Evm.mk_rebaseTop
    -- The fields of the frame, with the fresh meter `meter` and the fresh message `message`.
    (pc : Nat) (stack : Stack) (memory code : ByteArray) (flags : Array Bool)
    (meter : StateGasMeter) (running : Bool) (message : Message fork)
    (output returnData : ByteArray) (state : TransactionState) (substate : Substate)
    (error : Option EvmError) :
    -- The frame with the rebased meter and message is the rebased frame.
    (Evm.mk pc stack memory code flags (first.rebase meter) running { message with gas } output
      returnData state substate error) =
    (Evm.mk pc stack memory code flags meter running message output returnData state substate
      error).rebaseTop first gas := rfl

/-- The execution gas left of a rebased meter is that of the fresh meter. -/
@[simp] theorem gasLeft_rebase (meter : StateGasMeter) :
    GasMeter.gasLeft (first.rebase meter) = GasMeter.gasLeft meter := rfl

/-- The reservoir of a rebased meter is that of the fresh meter. -/
@[simp] theorem reservoir_rebase (meter : StateGasMeter) :
    GasMeter.reservoir (first.rebase meter) = GasMeter.reservoir meter := rfl

/-! ## The meter of a failure -/

/-- A frame that runs keeps its meter when settled. -/
theorem Evm.settleFailure_of_running {e : Evm fork StateGasMeter} (h : e.running = true) :
    e.settleFailure = e := by
  simp [Evm.settleFailure, h]

/-- A frame keeps its running flag when settled. -/
@[simp] theorem Evm.running_settleFailure (e : Evm fork StateGasMeter) :
    e.settleFailure.running = e.running := by
  unfold Evm.settleFailure
  split <;> rfl

/-- A frame keeps its error when settled. -/
@[simp] theorem Evm.error_settleFailure (e : Evm fork StateGasMeter) :
    e.settleFailure.error = e.error := by
  unfold Evm.settleFailure
  split <;> rfl

/-- A frame that agrees when settled with a frame that runs is that frame. -/
theorem Evm.eq_of_settleFailure_eq {e e' : Evm fork StateGasMeter} (running : e'.running = true)
    (h : e.settleFailure = e'.settleFailure) : e = e' := by
  rw [Evm.settleFailure_of_running running] at h
  unfold Evm.settleFailure at h
  split at h
  · rename_i hc
    subst h
    simp [hc] at running
  · exact h

/-- An exceptional halt is already settled: its meter is that of a halt. -/
@[simp] theorem Evm.settleFailure_exceptionalHalt (e : Evm fork StateGasMeter) (err : EvmError) :
    (exceptionalHalt e err).settleFailure = exceptionalHalt e err := by
  unfold Evm.settleFailure
  split
  · exact congrArg (fun gas => { exceptionalHalt e err with gas })
      (StateGasMeter.settle_halt (some err) e.gas)
  · rfl

/-- An exceptional halt of a rebased frame is the settled rebase of the halt.

The error must not be a revert. -/
theorem exceptionalHalt_rebaseTop (e : Evm fork StateGasMeter) {err : EvmError}
    (h : err ≠ .revert) :
    exceptionalHalt (e.rebaseTop first gas) err =
      ((exceptionalHalt e err).rebaseTop first gas).settleFailure := by
  unfold Evm.settleFailure
  simp only [Evm.error_rebaseTop, Evm.running_rebaseTop, Evm.gas_rebaseTop, exceptionalHalt,
    ↓reduceIte, StateGasMeter.settle, reduceCtorEq, Option.some.injEq, h]
  cases e; rfl

/-- A frame agrees with its own rebase. -/
@[simp] theorem rebasedFrame_rebaseTop (e : Evm fork StateGasMeter) :
    RebasedFrame first gas e (e.rebaseTop first gas) := fun _ => rfl

/-- A frame agrees with the rebase of `fresh` up to its meter, when that meter agrees.

Its meter must be the rebased one when the fresh frame takes back no spill of `first`.

A rollback must see it as the rebased one. -/
theorem rebasedFrame_of_meter {fresh : Evm fork StateGasMeter} {meter : StateGasMeter}
    (commutes : first.spill = 0 ∨ fresh.gas.reservoir = 0 → meter = first.rebase fresh.gas)
    (restores : meter.restore = (first.rebase fresh.gas).restore) :
    RebasedFrame first gas fresh { fresh.rebaseTop first gas with gas := meter } := by
  intro h
  rcases h with h | h | ⟨stopped, failed⟩
  · rw [commutes (.inl h)]; cases fresh; rfl
  · rw [commutes (.inr h)]; cases fresh; rfl
  · unfold Evm.settleFailure
    simp only [Evm.running_rebaseTop, Evm.error_rebaseTop, Evm.gas_rebaseTop, stopped,
      ↓reduceIte, StateGasMeter.settle_eq_of_restore_eq restores failed]

/-! ## The parts of an instruction -/

/-- A pop commutes with the rebase of the frame. -/
theorem popWord_rebaseTop (e : Evm fork StateGasMeter) :
    popWord (e.rebaseTop first gas) =
      (fun p => (p.1, p.2.rebaseTop first gas)) <$> popWord e := by
  unfold popWord
  simp only [Evm.stack_rebaseTop]
  cases e.stack.pop <;> cases e <;> rfl

/-- A push commutes with the rebase of the frame. -/
theorem pushWord_rebaseTop (e : Evm fork StateGasMeter) (x : U256) :
    pushWord (e.rebaseTop first gas) x = Evm.rebaseTop first gas <$> pushWord e x := by
  unfold pushWord
  simp only [Evm.stack_rebaseTop]
  cases e.stack.push x <;> cases e <;> rfl

/-- A charge of execution gas commutes with the rebase of the frame. -/
theorem chargeGas_rebaseTop (e : Evm fork StateGasMeter) (amount : Nat) :
    chargeGas (e.rebaseTop first gas) amount = Evm.rebaseTop first gas <$> chargeGas e amount := by
  unfold chargeGas
  have h : GasMeter.charge (first.rebase e.gas) amount =
      first.rebase <$> GasMeter.charge e.gas amount := StateGasMeter.charge_rebase first _ _
  simp only [Evm.gas_rebaseTop, h]
  cases GasMeter.charge e.gas amount <;> cases e <;> rfl

/-- A charge of state gas commutes with the rebase of the frame. -/
theorem chargeStateGas_rebaseTop (e : Evm fork StateGasMeter) (amount : Nat) :
    chargeStateGas (e.rebaseTop first gas) amount =
      Evm.rebaseTop first gas <$> chargeStateGas e amount := by
  unfold chargeStateGas
  have h : GasMeter.chargeState (first.rebase e.gas) amount =
      first.rebase <$> GasMeter.chargeState e.gas amount :=
    StateGasMeter.chargeState_rebase first _ _
  simp only [Evm.gas_rebaseTop, h]
  cases GasMeter.chargeState e.gas amount <;> cases e <;> rfl

/-- A refill commutes with the rebase of the frame when it takes back only fresh spill. -/
theorem refillStateGas_rebaseTop (e : Evm fork StateGasMeter) {amount : Nat}
    (h : first.spill = 0 ∨ amount ≤ e.gas.spill) :
    refillStateGas (e.rebaseTop first gas) amount =
      (refillStateGas e amount).rebaseTop first gas := by
  unfold refillStateGas
  have hr : GasMeter.refill (first.rebase e.gas) amount =
      first.rebase (GasMeter.refill e.gas amount) := StateGasMeter.refill_rebase first _ h
  simp only [Evm.gas_rebaseTop, hr]
  cases e; rfl

/-- A move of the program counter commutes with the rebase of the frame. -/
theorem advance_rebaseTop (e : Evm fork StateGasMeter) (n : Nat) :
    advance (e.rebaseTop first gas) n = (advance e n).rebaseTop first gas := by cases e; rfl

/-- A record of a read of an account commutes with the rebase of the frame. -/
theorem recordAccountRead_rebaseTop (e : Evm fork StateGasMeter) (address : Address) :
    recordAccountRead (e.rebaseTop first gas) address =
      (recordAccountRead e address).rebaseTop first gas := by cases e; rfl

/-- A record of a read of a slot commutes with the rebase of the frame. -/
theorem recordStorageRead_rebaseTop (e : Evm fork StateGasMeter) (address : Address)
    (key : Bytes32) :
    recordStorageRead (e.rebaseTop first gas) address key =
      (recordStorageRead e address key).rebaseTop first gas := by cases e; rfl

/-- A check of the gas left reads the same gas left on the rebased frame. -/
theorem checkGas_rebaseTop (e : Evm fork StateGasMeter) (amount : Nat) :
    checkGas (e.rebaseTop first gas) amount = checkGas e amount := by cases e; rfl

/-- A charge of a price and of the growth of memory commutes with the rebase of the frame. -/
theorem chargeGasAndMemory_rebaseTop (e : Evm fork StateGasMeter) (cost : Nat)
    (ranges : List (U256 × U256)) :
    chargeGasAndMemory (e.rebaseTop first gas) cost ranges =
      Evm.rebaseTop first gas <$> chargeGasAndMemory e cost ranges := by
  unfold chargeGasAndMemory
  simp only [Evm.memory_rebaseTop, chargeGas_rebaseTop]
  cases chargeGas e _ <;> rfl

/-- An access to an address commutes with the rebase of the frame. -/
theorem accessAddress_rebaseTop (e : Evm fork StateGasMeter) (address : Address) :
    accessAddress (e.rebaseTop first gas) address =
      ((accessAddress e address).1, (accessAddress e address).2.rebaseTop first gas) := by
  cases e; unfold accessAddress; split <;> rfl

/-- An access to a slot commutes with the rebase of the frame. -/
theorem accessStorageKey_rebaseTop (e : Evm fork StateGasMeter) (address : Address)
    (key : Bytes32) :
    accessStorageKey (e.rebaseTop first gas) address key =
      ((accessStorageKey e address key).1,
        (accessStorageKey e address key).2.rebaseTop first gas) := by
  cases e; unfold accessStorageKey; split <;> rfl

/-- A pop of topics commutes with the rebase of the frame. -/
theorem popTopics_rebaseTop (e : Evm fork StateGasMeter) (n : Nat) :
    popTopics (e.rebaseTop first gas) n =
      (fun p => (p.1, p.2.rebaseTop first gas)) <$> popTopics e n := by
  induction n generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_rebaseTop]
    cases popWord e with
    | error => rfl
    | ok p =>
      simp only [Base.map_ok, Base.ok_bind, ih]
      cases popTopics p.2 k <;> rfl

/-! ## Two runs of the rest of an instruction -/

/-- Two runs of the same first part, each followed by a rest, agree when the rests agree. -/
theorem ExceptRel.bind_same {α β γ : Type} {r : β → γ → Prop} {x : Except EvmError α}
    {k : α → Except EvmError β} {k' : α → Except EvmError γ}
    (h : ∀ a, x = .ok a → ExceptRel r (k a) (k' a)) : ExceptRel r (x >>= k) (x >>= k') := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

/-- The rest of an instruction that keeps its reads agrees on the rebased frame.

The rest of the fresh run must fail with no revert. -/
theorem keepReads_rebased (e : Evm fork StateGasMeter)
    {low high : Except EvmError (Evm fork StateGasMeter)}
    (h : ExceptRel (RebasedFrame first gas) low high) (noRevert : NoRevert low) :
    ExceptRel (RebasedFrame first gas) (keepReads e id low)
      (keepReads (e.rebaseTop first gas) id high) := by
  cases low with
  | error err =>
    cases high with
    | ok => exact absurd h id
    | error err' =>
      cases (h : err = err')
      unfold keepReads
      have hne : err ≠ .revert := noRevert err rfl
      by_cases aborts : err.aborts <;> simp only [aborts, ↓reduceIte, Bool.false_eq_true,
        ExceptRel.error_error, ExceptRel.ok_ok, id]
      intro _
      rw [Evm.settleFailure_exceptionalHalt, exceptionalHalt_rebaseTop first gas e hne]
  | ok y =>
    cases high with
    | error => exact absurd h id
    | ok z => exact h

/-- Push the rebase of the frame out of the parts of an instruction. -/
scoped macro "rebase_top_simp" : tactic => `(tactic| simp [Evm.mk_rebaseTop,
  popWord_rebaseTop, pushWord_rebaseTop, chargeGas_rebaseTop, chargeStateGas_rebaseTop,
  chargeGasAndMemory_rebaseTop, advance_rebaseTop, recordAccountRead_rebaseTop,
  recordStorageRead_rebaseTop, checkGas_rebaseTop, accessAddress_rebaseTop,
  accessStorageKey_rebaseTop, popTopics_rebaseTop, readFrame, readNumber, bind_map_left,
  map_bind, Base.map_ok, Base.ok_bind, Base.map_error, Base.pure_eq_ok, Base.throw_eq_error,
  Base.error_bind, ExceptRel.ok_ok, ExceptRel.error_error])

/-- Prove that an unfolded instruction agrees on the rebased frame. -/
scoped macro "rebase_top_step" : tactic => `(tactic| (repeat' (first
  | rebase_top_simp
  | (refine keepReads_rebased _ _ _ ?_ (by no_revert))
  | (refine ExceptRel.bind_same fun _ _ => ?_)
  | split)))

end EthLib.Execution.Evm
