module

public import EthLib.Execution.Proofs.Evm.Call.CounterMeterParts
public import EthLib.Execution.Proofs.Evm.Call.Create

/-!
# Proofs: up to BPO5, a step runs alike on a counter and on its state gas meter

A step of a converted frame fails, goes on or sends a message as the step of the frame does.

The meter follows the reservoir model of [EIP-8037][eip8037].

The proof compares what the two steps show on converted frames.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

-- A view compares the resumes of a sent message only on converted children.
--
-- Its number is the reservoir of the sent message under one counter.
--
-- The view of the state gas meter shows 0, so equal views show that the message has no reservoir.
/-- What a step result shows on converted frames: the next frame, or the message and its parts. -/
private abbrev StepView (fork : Fork) : Type :=
  Sum (Evm fork StateGasMeter)
    (Evm fork StateGasMeter × Message fork × Nat ×
      (Evm fork Nat → Except EvmError (Evm fork StateGasMeter)))

/-- The view of a step result of the state gas meter. -/
private def stateGasView : StepResult fork StateGasMeter → StepView fork
  | .next b => .inl b
  | .child c m r => .inr (c, m, 0, fun x => r x.toStateGasMeter)

/-- The view of a step result of one counter, converted. -/
private def counterView : StepResult fork Nat → StepView fork
  | .next a => .inl a.toStateGasMeter
  | .child c m r => .inr (c.toStateGasMeter, m, m.reservoir, fun x => Evm.toStateGasMeter <$> r x)

/-- The rest of a step that keeps its reads agrees on views when the rest does. -/
private theorem keepReads_view (e : Evm fork Nat)
    {high : Except EvmError (StepResult fork StateGasMeter)}
    {low : Except EvmError (StepResult fork Nat)}
    (h : stateGasView <$> high = counterView <$> low) :
    stateGasView <$> keepReads e.toStateGasMeter StepResult.next high =
      counterView <$> keepReads e .next low := by
  cases high <;> cases low <;> simp only [Base.map_ok, Base.map_error, Except.ok.injEq,
    Except.error.injEq, reduceCtorEq] at h
  · rename_i a b
    subst h
    unfold keepReads
    by_cases aborts : a.aborts <;>
      simp [aborts, stateGasView, counterView, exceptionalHalt_toStateGasMeter, Base.map_ok,
        Base.map_error]
  · simp only [keepReads, Base.map_ok, h]

/-- The caller after its child commutes with the conversion of the frame. -/
theorem incorporateChild_toStateGasMeter (caller child : Evm fork Nat) :
    incorporateChild fork caller.toStateGasMeter child.toStateGasMeter =
      (incorporateChild fork caller child).toStateGasMeter := by
  simp only [incorporateChild, touchedOnSuccess, touchedOnError, Evm.gas_toStateGasMeter,
    StateGasMeter.absorb_start_zero, Evm.error_toStateGasMeter, Evm.state_toStateGasMeter,
    Evm.substate_toStateGasMeter, Evm.message_toStateGasMeter]
  cases caller
  split <;> rfl

/-- The resume of a call that paid no state gas commutes with the conversion of the frame. -/
theorem resumeCall_toStateGasMeter (caller child : Evm fork Nat) (outputStart outputSize : U256) :
    resumeCall fork caller.toStateGasMeter 0 outputStart outputSize child.toStateGasMeter =
      Evm.toStateGasMeter <$> resumeCall fork caller 0 outputStart outputSize child := by
  unfold resumeCall
  simp only [incorporateChild_toStateGasMeter, Evm.error_toStateGasMeter,
    Evm.output_toStateGasMeter]
  to_state_gas_meter_step

/-- The resume of a creation that paid no state gas commutes with the conversion of the frame. -/
theorem resumeCreate_toStateGasMeter (caller child : Evm fork Nat) (address : Address) :
    resumeCreate fork caller.toStateGasMeter 0 address child.toStateGasMeter =
      Evm.toStateGasMeter <$> resumeCreate fork caller 0 address child := by
  unfold resumeCreate
  simp only [incorporateChild_toStateGasMeter, Evm.error_toStateGasMeter,
    Evm.output_toStateGasMeter]
  to_state_gas_meter_step

/-- Push the views through an unfolded step that sends a message. -/
local macro "view_simp" : tactic => `(tactic| simp [Evm.mk_start_zero, popWord_toStateGasMeter,
  pushWord_toStateGasMeter, chargeGas_toStateGasMeter, chargeGasAndMemory_toStateGasMeter,
  advance_toStateGasMeter, recordAccountRead_toStateGasMeter, recordStorageRead_toStateGasMeter,
  checkGas_toStateGasMeter, exceptionalHalt_toStateGasMeter, accessAddress_toStateGasMeter,
  accessStorageKey_toStateGasMeter, bind_map_left, map_bind, Base.map_ok, Base.ok_bind,
  Base.map_error, Base.pure_eq_ok, Base.throw_eq_error, Base.error_bind,
  chargeStateGas_stateGasMeter_zero, chargeStateGas_nat_zero,
  refillStateGas_stateGasMeter_zero, refillStateGas_nat, stateGasView, counterView,
  resumeCall_toStateGasMeter, resumeCreate_toStateGasMeter, Evm.message_toStateGasMeter])

/-- Prove that the views of an unfolded step that sends a message agree. -/
local macro "view_step" : tactic => `(tactic| (repeat' (first
  | view_simp
  | (refine keepReads_view _ ?_)
  | (refine bind_congr fun _ => ?_)
  | split)))

/-- Up to BPO5, no address is a protocol verifier. -/
private theorem isProtocolVerifier_of_lt (h : fork < .glamsterdam) (address : Address) :
    isProtocolVerifier fork address = false := by
  have early : ¬fork ≥ .hegota := fun late => absurd (Nat.lt_of_le_of_lt late h) (by decide)
  simp [isProtocolVerifier, early]

/-- The pops of a call commute with the conversion of the frame. -/
private theorem popCallOperands_toStateGasMeter (kind : CallKind) (e : Evm fork Nat) :
    popCallOperands kind e.toStateGasMeter =
      (fun p => (p.1, p.2.toStateGasMeter)) <$> popCallOperands kind e := by
  unfold popCallOperands popCallValue
  to_state_gas_meter_step

/-- Up to BPO5, a call shows the same view on a converted frame. -/
private theorem callStep_view (h : fork < .glamsterdam) (kind : CallKind) (e : Evm fork Nat) :
    stateGasView <$> callStep kind e.toStateGasMeter = counterView <$> callStep kind e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold callStep callStepUsing bindDelegation payCallUsing messageCallGasUsing finishCallUsing
    callerFrame genericCall skipCall callMessage
  simp only [callNewAccountStateGas_of_lt h, pre, false_and, ↓reduceIte,
    isProtocolVerifier_of_lt h, Bool.not_false, and_true, popCallOperands_toStateGasMeter]
  view_step

/-- Up to BPO5, a creation shows the same view on a converted frame. -/
private theorem createStep_view (h : fork < .glamsterdam) (kind : CreateKind) (e : Evm fork Nat) :
    stateGasView <$> createStep kind e.toStateGasMeter = counterView <$> createStep kind e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold createStep createStepUsing genericCreateUsing launchCreateUsing CreateKind.popScheme
    skipCall
  simp only [createNewAccountStateGas_of_lt h, pre, false_and, ↓reduceIte]
  view_step

/-- Both message instructions are missing, or both are present and show the same views. -/
private def OptionView (low : Option (Evm fork Nat → Except EvmError (StepResult fork Nat)))
    (high : Option (Evm fork StateGasMeter → Except EvmError (StepResult fork StateGasMeter))) :
    Prop :=
  match low, high with
  | none, none => True
  | some x, some y => ∀ e, stateGasView <$> y e.toStateGasMeter = counterView <$> x e
  | _, _ => False

/-- A choice among two pairs of message instructions with the same views has the same views. -/
private theorem OptionView.orElse
    {a a' : Option (Evm fork Nat → Except EvmError (StepResult fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (StepResult fork StateGasMeter))}
    (h : OptionView a b) (h' : OptionView a' b') : OptionView (a <|> a') (b <|> b') := by
  cases a <;> cases b <;> simp_all [OptionView, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- A branch on one condition between two such pairs of message instructions has the same views. -/
private theorem OptionView.ite {c : Prop} [Decidable c]
    {a a' : Option (Evm fork Nat → Except EvmError (StepResult fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (StepResult fork StateGasMeter))}
    (h : c → OptionView a b) (h' : ¬c → OptionView a' b') :
    OptionView (if c then a else a') (if c then b else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h hc
  · simp only [hc, ↓reduceIte]; exact h' hc

/-- Up to BPO5, the calls show the same views. -/
private theorem callInstruction_view (h : fork < .glamsterdam) (op : Op) :
    OptionView (callInstruction fork op) (callInstruction fork op) := by
  cases op <;> simp only [callInstruction, callInstructionFor] <;>
    (try refine OptionView.ite (fun _ => ?_) (fun _ => ?_)) <;> simp only [OptionView] <;>
    first
    | trivial
    | exact callStep_view h _

/-- Up to BPO5, the creations show the same views. -/
private theorem createInstruction_view (h : fork < .glamsterdam) (op : Op) :
    OptionView (createInstruction fork op) (createInstruction fork op) := by
  cases op <;> simp only [createInstruction] <;>
    (try refine OptionView.ite (fun _ => ?_) (fun _ => ?_)) <;> simp only [OptionView] <;>
    first
    | trivial
    | exact createStep_view h _

/-- Up to BPO5, a step of a converted frame shows the view of the step of the frame. -/
private theorem step_view (h : fork < .glamsterdam) (e : Evm fork Nat) :
    stateGasView <$> step fork e.toStateGasMeter = counterView <$> step fork e := by
  unfold step stepWith
  simp only [Evm.pc_toStateGasMeter, Evm.code_toStateGasMeter, Evm.message_toStateGasMeter, id]
  split
  · split
    · rename_i hop
      simp only [hop]
      rfl
    · rename_i op hop
      simp only [hop]
      -- A pure context throws the same error on both meters for an opcode it does not admit.
      split
      · rfl
      have hI := instruction_commutesWithStateGasMeter (op := op) (.inl h)
        (StateGasMeter.start 0 0)
      have hM : OptionView (messageInstruction fork op) (messageInstruction fork op) :=
        (callInstruction_view h op).orElse (createInstruction_view h op)
      cases hN : instruction (Meter := Nat) fork op <;>
        cases hS : instruction (Meter := StateGasMeter) fork op <;>
        simp only [hN, hS, OptionCommutesWithStateGasMeter] at hI ⊢
      · cases hMN : messageInstruction (Meter := Nat) fork op <;>
          cases hMS : messageInstruction (Meter := StateGasMeter) fork op <;>
          simp only [hMN, hMS, OptionView] at hM ⊢
        · rfl
        · exact hM e
      · rename_i runNat runState
        rw [show runState e.toStateGasMeter = Evm.toStateGasMeter <$> runNat e from hI e]
        cases runNat e <;> rfl
  · rw [show stopStep e.toStateGasMeter = Evm.toStateGasMeter <$> stopStep e from
      stopStep_onMeter (StateGasMeter.start 0 0) e]
    cases stopStep e <;> rfl

/-! ## A step of a converted frame -/

/-- Up to BPO5, a step of a converted frame fails with the error of the step of the frame. -/
theorem step_toStateGasMeter_of_eq_error (h : fork < .glamsterdam) {e : Evm fork Nat}
    {err : EvmError} (failed : step fork e = .error err) :
    step fork e.toStateGasMeter = .error err := by
  have view := step_view h e
  rw [failed] at view
  cases high : step fork e.toStateGasMeter <;> simp_all [Base.map_ok, Base.map_error]

/-- Up to BPO5, a step of a converted frame gives the converted next frame. -/
theorem step_toStateGasMeter_of_eq_next (h : fork < .glamsterdam) {e after : Evm fork Nat}
    (next : step fork e = .ok (.next after)) :
    step fork e.toStateGasMeter = .ok (.next after.toStateGasMeter) := by
  have view := step_view h e
  rw [next] at view
  cases high : step fork e.toStateGasMeter with
  | error => simp_all [Base.map_ok, Base.map_error]
  | ok r =>
    rw [high] at view
    cases r <;> simp_all [Base.map_ok, stateGasView, counterView]

/-- Up to BPO5, a step of a converted frame sends the message of the step of the frame. -/
theorem step_toStateGasMeter_of_eq_child (h : fork < .glamsterdam) {e caller : Evm fork Nat}
    {message : Message fork} {resume : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The step of the frame sends the message from the caller, with a resume.
    (sent : step fork e = .ok (.child caller message resume)) :
    -- The converted step sends the same message from the converted caller.
    ∃ resume',
      step fork e.toStateGasMeter = .ok (.child caller.toStateGasMeter message resume') ∧
      -- The message has no reservoir.
      message.reservoir = 0 ∧
      -- The resume of a converted child is the converted resume of the child.
      ∀ x, resume' x.toStateGasMeter = Evm.toStateGasMeter <$> resume x := by
  have view := step_view h e
  rw [sent] at view
  cases high : step fork e.toStateGasMeter with
  | error => simp_all [Base.map_ok, Base.map_error]
  | ok r =>
    rw [high] at view
    cases r with
    | next => simp_all [Base.map_ok, stateGasView, counterView]
    | child c m r =>
      simp only [Base.map_ok, stateGasView, counterView, Except.ok.injEq, Sum.inr.injEq,
        Prod.mk.injEq] at view
      obtain ⟨rfl, rfl, reservoir, resumes⟩ := view
      exact ⟨r, rfl, reservoir.symm, fun x => congrFun resumes x⟩

end EthLib.Execution.Evm
