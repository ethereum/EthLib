module

public import EthLib.Base.Proofs.ExceptRel
public import EthLib.Execution.Proofs.State.ReadMap
public import EthLib.Execution.Evm.Call.MessageCall

/-!
# Changes to the frame view that preserve EVM observations

A change must preserve introspection, approval and the index used for state gas.

An execution can also change the record of earlier reads by a `ReadMap`.

Source: [EIP-8141, Introspection][view].

[view]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base EthLib.Execution.State

/-- A change to a frame view that keeps every observation available to an instruction. -/
structure ViewMap where
  /-- The change at any call depth. -/
  map : FrameView → FrameView
  /-- State gas charges and refills use the same index. -/
  index_map : ∀ w, (map w).index = w.index
  /-- The pure context and the static and target checks of APPROVE see the same frame fields. -/
  mode_target_map : ∀ w, (w.frame? = none ∧ (map w).frame? = none) ∨
    ∃ f g, w.frame? = some f ∧ (map w).frame? = some g ∧ g.mode = f.mode ∧
      (map w).env.tx.resolveTarget g = w.env.tx.resolveTarget f
  /-- The result of APPROVE, including any charge and change of payer. -/
  attemptApproval_map : ∀ fork state w pool st scope,
    attemptApproval fork state (map w) pool st scope = attemptApproval fork state w pool st scope
  /-- The transaction parameters. -/
  txParam_map : ∀ w pool param,
    FrameTxEnv.txParam (map w) pool param = FrameTxEnv.txParam w pool param
  /-- The frame parameters, including the live receipts. -/
  frameParam_map : ∀ w st i p,
    FrameTxEnv.frameParam (map w) st i p = FrameTxEnv.frameParam w st i p
  /-- The data available to FRAMEDATALOAD and FRAMEDATACOPY. -/
  frameData_map : ∀ w i, FrameTxEnv.frameData (map w) i = FrameTxEnv.frameData w i
  /-- The answer to HASCLAIM for each memory slice. -/
  hasClaim_map : ∀ w a b, (map w).env.hasClaim a b = w.env.hasClaim a b

namespace ViewMap

variable {fork : Fork} {Meter : Type}

/-- Change only the view in the message's transaction environment. -/
def message (v : ViewMap) (m : Message fork) : Message fork :=
  { m with txEnv := { m.txEnv with frame := m.txEnv.frame.map v.map } }

/-- Change only the message's view in a running or stopped machine. -/
def evm (v : ViewMap) (e : Evm fork Meter) : Evm fork Meter :=
  { e with message := v.message e.message }

/-- The same change preserves the gas bound on a completed call. -/
def ended [GasMeter Meter] (v : ViewMap) {bound : Nat}
    (e : { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ bound }) :
    { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ bound } :=
  ⟨v.evm e.val, e.property⟩

/-- One step changes the view in the caller, the child and the resumed caller. -/
inductive Step (v : ViewMap) : StepResult fork Meter → StepResult fork Meter → Prop where
  /-- An ordinary step. -/
  | next (e : Evm fork Meter) : Step v (.next e) (.next (v.evm e))
  /-- A call or creation with a continuation that respects the same change. -/
  | child (caller : Evm fork Meter) (msg : Message fork)
      (resume resume' : Evm fork Meter → Except EvmError (Evm fork Meter))
      (commutes : ∀ e, resume' (v.evm e) = v.evm <$> resume e) :
      Step v (.child caller msg resume) (.child (v.evm caller) (v.message msg) resume')

/-- Related steps also fail with the same error. -/
def Steps (v : ViewMap) (x y : Except EvmError (StepResult fork Meter)) : Prop :=
  ExceptRel v.Step x y

end ViewMap

/-- Change a frame view and the record of earlier reads together. -/
structure ExecutionMap extends ViewMap where
  /-- The change to the record of reads commutes with recording further reads. -/
  reads : ReadMap

/-- A change of view alone preserves the record of reads. -/
def ViewMap.execution (v : ViewMap) : ExecutionMap where
  toViewMap := v
  reads := .id

namespace ExecutionMap

variable {fork : Fork} {Meter : Type}

/-- Only the view changes in the message itself. -/
abbrev message (v : ExecutionMap) (m : Message fork) := v.toViewMap.message m

/-- Change the frame view and the recorded reads of a machine. -/
def evm (v : ExecutionMap) (e : Evm fork Meter) : Evm fork Meter :=
  { e with message := v.message e.message, state := v.reads.state e.state }

/-- The same change preserves the gas bound on a completed call. -/
def ended [GasMeter Meter] (v : ExecutionMap) {bound : Nat}
    (e : { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ bound }) :
    { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ bound } :=
  ⟨v.evm e.val, e.property⟩

/-- One step changes the view and reads in the caller, the child and the resumed caller. -/
inductive Step (v : ExecutionMap) : StepResult fork Meter → StepResult fork Meter → Prop where
  /-- An ordinary step. -/
  | next (e : Evm fork Meter) : Step v (.next e) (.next (v.evm e))
  /-- A call or creation with a continuation that respects the same change. -/
  | child (caller : Evm fork Meter) (msg : Message fork)
      (resume resume' : Evm fork Meter → Except EvmError (Evm fork Meter))
      (commutes : ∀ e, resume' (v.evm e) = v.evm <$> resume e) :
      Step v (.child caller msg resume) (.child (v.evm caller) (v.message msg) resume')

/-- Related steps also fail with the same error. -/
def Steps (v : ExecutionMap) (x y : Except EvmError (StepResult fork Meter)) : Prop :=
  ExceptRel v.Step x y

/-- Mapping a machine changes the record of reads in its state. -/
theorem state_evm (v : ExecutionMap) (e : Evm fork Meter) :
    (v.evm e).state = v.reads.state e.state := rfl

/-- Converting the error of a state update preserves the change to its result. -/
theorem mapError_state (r : ReadMap) (x : Except StateError TransactionState) :
    (r.state <$> x).mapError EvmError.state = r.state <$> x.mapError EvmError.state := by
  cases x <;> rfl

end ExecutionMap

end EthLib.Execution.Evm
