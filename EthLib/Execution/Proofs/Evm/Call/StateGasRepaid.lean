module

import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Evm.Call.StateGasRestore

/-!
# Proofs: every message keeps the state gas meter repaid

A meter of EIP-8037 is repaid when its reservoir or its spill is empty.

A charge takes the reservoir first, and a refill pays back the spill first.

So every step keeps a frame repaid, when each failed message gives back its reservoir and no spill.

A failed message does, so every call and creation from a repaid meter ends repaid.

Sources: [EIP-8037][reservoir], its reservoir model, and [EIP-8037][merge], its merge of a child.

[reservoir]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
[merge]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- Each operation that a frame applies to its own meter keeps the meter repaid. -/
theorem StateGasMeter.repaidRules :
    FrameMeterRules (fun a b : StateGasMeter => a.Repaid → b.Repaid) where
  refl _ h := h
  trans hab hbc h := hbc (hab h)
  charge h := by
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h
    exact id
  chargeState h repaid := StateGasMeter.repaid_chargeState repaid h
  refill _ amount repaid := StateGasMeter.repaid_refill repaid amount
  -- A halt and a revert leave no spill, and a drain leaves no reservoir.
  exhaust _ _ := Or.inr rfl
  rollback _ _ := Or.inr rfl
  drain _ _ := Or.inl rfl

namespace StateGasMeter

/-- The relation of two frames whose meters a repaid meter keeps repaid. -/
private abbrev RepaidKept (a b : Evm fork StateGasMeter) : Prop := a.gas.Repaid → b.gas.Repaid

/-- A drained repaid meter that gets back its reservoir after a refill stays repaid. -/
private theorem repaid_credit_refill {meter : StateGasMeter} (repaid : meter.Repaid)
    (amount gas : Nat) :
    (GasMeter.credit (GasMeter.refill (GasMeter.drain meter) amount) gas meter.reservoir :
      StateGasMeter).Repaid := by
  unfold Repaid at repaid ⊢
  simp only [GasMeter.credit, GasMeter.refill, GasMeter.drain, cancel, refill, drain, start]
  omega

/-- A credit of no reservoir keeps a meter repaid. -/
private theorem repaid_credit_zero {meter : StateGasMeter} (repaid : meter.Repaid) (gas : Nat) :
    (GasMeter.credit meter gas 0 : StateGasMeter).Repaid := by
  unfold Repaid at repaid ⊢
  simp only [GasMeter.credit, cancel, start]
  omega

/-- A drained repaid meter stays repaid after a child that fails with its reservoir and no spill.

A child that succeeds repays the spill from the reservoir. -/
private theorem repaid_absorb_drain {meter : StateGasMeter} (repaid : meter.Repaid)
    (child : StateGasMeter) (succeeded : Bool)
    (failed : succeeded = false → child.spill = 0 ∧ child.reservoir = meter.reservoir) :
    (GasMeter.absorb (GasMeter.drain meter) child succeeded : StateGasMeter).Repaid := by
  cases succeeded with
  | true => exact repaid_absorb _ _
  | false =>
    obtain ⟨spill, reservoir⟩ := failed rfl
    unfold Repaid at repaid ⊢
    simp only [GasMeter.absorb, GasMeter.drain, absorb, drain, Bool.false_eq_true, ↓reduceIte]
    omega

/-- A caller that takes in its child, from a drained repaid meter, stays repaid. -/
private theorem repaid_incorporateChild {caller child : Evm fork StateGasMeter}
    {meter : StateGasMeter} (drained : caller.gas = drain meter) (repaid : meter.Repaid)
    (failed : child.error ≠ none → child.gas.spill = 0 ∧ child.gas.reservoir = meter.reservoir) :
    (incorporateChild fork caller child).gas.Repaid := by
  rw [incorporateChild_eq]
  dsimp only
  rw [drained]
  refine repaid_absorb_drain repaid child.gas _ fun h => failed fun e => ?_
  simp [e] at h

/-- A caller that resumes after a call, from a drained repaid meter, stays repaid. -/
private theorem repaid_resumeCall {caller child after : Evm fork StateGasMeter}
    {meter : StateGasMeter} {newAccount : Nat} {outputStart outputSize : U256}
    (drained : caller.gas = drain meter) (repaid : meter.Repaid)
    (failed : child.error ≠ none → child.gas.spill = 0 ∧ child.gas.reservoir = meter.reservoir)
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.gas.Repaid := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine (repaidRules.pushWord_keeps h1 :) ?_
  have taken := repaid_incorporateChild drained repaid failed
  dsimp only
  split
  · exact taken
  · exact repaid_refill taken _

/-- A creator that resumes after a creation, from a drained repaid meter, stays repaid. -/
private theorem repaid_resumeCreate {caller child after : Evm fork StateGasMeter}
    {meter : StateGasMeter} {newAccount : Nat} {address : Address}
    (drained : caller.gas = drain meter) (repaid : meter.Repaid)
    (failed : child.error ≠ none → child.gas.spill = 0 ∧ child.gas.reservoir = meter.reservoir)
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    after.gas.Repaid := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine (repaidRules.pushWord_keeps h1 :) ?_
  have taken := repaid_incorporateChild drained repaid failed
  dsimp only
  split
  · exact taken
  · exact repaid_refill taken _

/-- What a step from a frame with the meter `meter` gives, when that meter is repaid.

The next frame is repaid.

A message comes from the drained meter of a repaid meter, whose reservoir it carries.

The frame that resumes is repaid, when a failed message has no spill and its carried reservoir. -/
private def RepaidStep (meter : StateGasMeter) : StepResult fork StateGasMeter → Prop
  | .next after => meter.Repaid → after.gas.Repaid
  | .child caller message resume => meter.Repaid →
      (∃ sender : StateGasMeter, caller.gas = drain sender ∧ sender.Repaid ∧
        sender.reservoir = message.reservoir) ∧
      ∀ child after,
        (child.error ≠ none → child.gas.spill = 0 ∧ child.gas.reservoir = message.reservoir) →
        resume child = .ok after → after.gas.Repaid

/-- A result that a later meter gives is one that an earlier meter gives. -/
private theorem RepaidStep.lift {before meter : StateGasMeter}
    {result : StepResult fork StateGasMeter} (kept : before.Repaid → meter.Repaid)
    (r : RepaidStep meter result) : RepaidStep before result := by
  cases result with
  | next after => exact fun repaid => r (kept repaid)
  | child caller message resume => exact fun repaid => r (kept repaid)

/-- A paid call, from the drained frame of a repaid meter, gives a repaid result. -/
private theorem repaidStep_genericCall {evm : Evm fork StateGasMeter} {message : Message fork}
    {newAccount : Nat} {outputStart outputSize : U256} {result : StepResult fork StateGasMeter}
    {meter : StateGasMeter} (drained : evm.gas = drain meter)
    (carried : message.reservoir = meter.reservoir)
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    RepaidStep meter result := by
  unfold genericCall at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨_, -, rfl⟩ := skipCall_eq_ok hs
    intro repaid
    -- The depth limit gives back the gas and the reservoir of the message.
    have credited := repaid_credit_refill repaid newAccount message.gas
    simp only [refillStateGas, drained, carried]
    exact credited
  · cases h
    intro repaid
    exact ⟨⟨meter, drained, repaid, carried.symm⟩, fun _ _ failed resumed =>
      repaid_resumeCall drained repaid (carried ▸ failed) resumed⟩

/-- The end of a paid call gives a repaid result. -/
private theorem repaidStep_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    RepaidStep evm.gas result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨_, -, rfl⟩ := skipCall_eq_ok hs
    -- A call that lacks the value gives back the gas and the reservoir of its message.
    exact fun repaid => repaid_credit_refill repaid newAccount subCall
  · exact repaidStep_genericCall rfl rfl h

/-- A call instruction gives a repaid result. -/
private theorem repaidStep_callStep {kind : CallKind} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (h : callStep kind evm = .ok result) :
    RepaidStep evm.gas result := by
  have rules := repaidRules
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  let e2 := (accessAddress e1 call.address).2
  have s3 : RepaidKept evm (recordAccountRead e2 call.address) :=
    rules.trans (rules.popCallOperands_keeps h1) (rules.accessAddress_keeps e1 call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := rules.trans s3 (rules.accessDelegation_keeps h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      exact RepaidStep.lift (rules.trans s4 (rules.payCall_keeps h5)) (repaidStep_finishCall h)
    · exact (rules.trans s4 (rules.exhaust _) :)
  · exact (rules.trans s3 (rules.exhaust _) :)

/-- The launch of a creation gives a repaid result. -/
private theorem repaidStep_launchCreate {evm : Evm fork StateGasMeter} {value : U256}
    {initCode : ByteArray} {scheme : CreateScheme} {result : StepResult fork StateGasMeter}
    (h : launchCreate evm value initCode scheme = .ok result) : RepaidStep evm.gas result := by
  have rules := repaidRules
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨_, -, rfl⟩ := skipCall_eq_ok hs
    -- A creation that runs no message credits no reservoir.
    exact fun repaid => repaid_credit_zero repaid 0
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have access := rules.accessAddress_keeps
    (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) address
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have paid : evm.gas.Repaid → e2.gas.Repaid :=
      rules.trans access (rules.trans (rules.chargeStateGas_keeps h1 :) (rules.chargeGas_keeps h2))
    split at hr
    · cases hr
      intro repaid
      exact ⟨⟨e2.gas, rfl, paid repaid, rfl⟩, fun _ _ failed resumed =>
        repaid_resumeCreate rfl (paid repaid) failed resumed⟩
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      exact (rules.trans paid (rules.trans (rules.refillStateGas_keeps _ _ :)
        (rules.pushWord_keeps h3 :)) :)
  · exact (rules.trans access (rules.exhaust _) :)

/-- CREATE and CREATE2 give a repaid result. -/
private theorem repaidStep_createStep {kind : CreateKind} {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (h : createStep kind evm = .ok result) :
    RepaidStep evm.gas result := by
  have rules := repaidRules
  obtain ⟨_, _, _, _, _, _, e3, e4, e5, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have m4 : RepaidKept e3 e4 := by
    unfold CreateKind.popScheme at h4
    split at h4
    · cases h4
      exact rules.refl _
    · obtain ⟨⟨_, e⟩, he, h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      exact rules.popWord_keeps he
  have m5 : RepaidKept evm e5 := rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.popWord_keeps h2) (rules.trans (rules.popWord_keeps h3)
      (rules.trans m4 (rules.chargeGasAndMemory_keeps h5))))
  exact RepaidStep.lift m5 (repaidStep_launchCreate (genericCreateUsing_eq_ok h).2.2)

/-- Every successful step gives a repaid result. -/
private theorem repaidStep_step {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (h : step fork evm = .ok result) :
    RepaidStep evm.gas result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨_, _, _, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hrun, h⟩⟩
  · exact id
  · exact repaidRules.instruction_keeps hrun hr
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact repaidStep_callStep h
    · exact repaidStep_createStep h

end StateGasMeter

/-- A step that gives the next frame keeps the meter repaid. -/
theorem StateGasMeter.repaid_of_step_eq_next {evm after : Evm fork StateGasMeter}
    (h : step fork evm = .ok (.next after)) (repaid : evm.gas.Repaid) : after.gas.Repaid :=
  repaidStep_step h repaid

/-- A step that sends a message from a repaid frame leaves the caller no reservoir.

The caller also has no spill, unless the message carries no reservoir. -/
theorem StateGasMeter.reservoir_of_step_eq_child {evm caller : Evm fork StateGasMeter}
    {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (h : step fork evm = .ok (.child caller message resume)) (repaid : evm.gas.Repaid) :
    caller.gas.reservoir = 0 ∧ (message.reservoir = 0 ∨ caller.gas.spill = 0) := by
  obtain ⟨⟨sender, drained, sent, carried⟩, -⟩ := repaidStep_step h repaid
  rw [drained, ← carried]
  exact ⟨rfl, sent⟩

/-- A frame that resumes after its message is repaid, when a failed message gives back its pools.

A failed message must end with no spill, and with the reservoir that it carried. -/
theorem StateGasMeter.repaid_of_step_eq_child
    -- The frame, the caller after its step, the message and the resume.
    {evm caller : Evm fork StateGasMeter} {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    -- The step of the frame sends `message` from `caller`.
    (h : step fork evm = .ok (.child caller message resume))
    -- The frame is repaid.
    (repaid : evm.gas.Repaid)
    -- The message ends with the frame `child`.
    {child after : Evm fork StateGasMeter}
    -- If it failed, it has no spill, and the reservoir that the message carried.
    (failed : child.error ≠ none →
      child.gas.spill = 0 ∧ child.gas.reservoir = message.reservoir)
    -- The caller resumes from `child` with the frame `after`.
    (resumed : resume child = .ok after) :
    -- That frame is repaid.
    after.gas.Repaid :=
  (repaidStep_step h repaid).2 child after failed resumed

/-- A run of a repaid frame ends repaid, when each failed message gives back its pools.

The runner must end each failed message with no spill, and the reservoir that it carried. -/
theorem StateGasMeter.repaid_runFrame
    -- The runner of the messages with less gas than `bound`.
    {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound}
    -- A message that the runner ends with an error has no spill, and the reservoir it carried.
    (restores : ∀ caller message lt ended, runChild caller message lt = .ok ended →
      ended.val.error ≠ none →
        ended.val.gas.spill = 0 ∧ ended.val.gas.reservoir = message.reservoir)
    -- The frame `evm` holds at most `bound`.
    {evm after : Evm fork StateGasMeter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- Its run ends with the frame `after`.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after)
    -- The frame starts repaid.
    (repaid : evm.gas.Repaid) :
    -- It ends repaid.
    after.gas.Repaid :=
  rel_runFrame (R := fun a b => a.gas.Repaid → b.gas.Repaid)
    (C := fun _ message child =>
      child.error ≠ none → child.gas.spill = 0 ∧ child.gas.reservoir = message.reservoir)
    (Inv := fun _ => True) (fun _ => id) (fun hab hbc r => hbc (hab r)) (fun _ _ => trivial)
    -- An exceptional halt leaves no spill.
    (fun _ _ _ _ => Or.inr rfl)
    (fun {_ result} _ _ hs => by
      cases result with
      | next after => exact repaid_of_step_eq_next hs
      | child caller message resume =>
        -- The caller has given up its reservoir.
        exact ⟨fun r => Or.inl (reservoir_of_step_eq_child hs r).1,
          fun _ _ resumed failed r => repaid_of_step_eq_child hs r failed resumed⟩)
    (fun caller message lt ended _ ran => restores caller message lt ended ran) trivial h repaid

/-- The rollback of a failed message keeps a repaid meter repaid. -/
private theorem StateGasMeter.repaid_rollbackOnError (snapshot : TransactionState)
    {evm : Evm fork StateGasMeter} (repaid : evm.gas.Repaid) :
    (rollbackOnError snapshot evm).gas.Repaid := by
  unfold rollbackOnError
  split
  · dsimp only
    split
    -- A revert leaves no spill.
    · exact Or.inr rfl
    · exact repaid
  · exact repaid

/-- A precompile keeps a repaid meter repaid. -/
private theorem StateGasMeter.repaid_runPrecompile {address : Nat}
    {evm after : Evm fork StateGasMeter} (h : runPrecompile fork address evm = some after)
    (repaid : evm.gas.Repaid) : after.gas.Repaid := by
  rcases runPrecompile_eq_some_iff.mp h with
    ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, hc, rfl⟩
  · exact repaidRules.exhaust _ repaid
  · exact repaidRules.exhaust _ repaid
  · exact repaidRules.charge hc repaid

/-- The deposit of code keeps a repaid meter repaid. -/
private theorem StateGasMeter.repaid_depositCode {snapshot : TransactionState}
    {evm after : Evm fork StateGasMeter} (h : depositCode fork snapshot evm = .ok after)
    (repaid : evm.gas.Repaid) : after.gas.Repaid := by
  have rules := repaidRules
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact repaid
  split at h
  · cases h
    exact rules.exhaust _ repaid
  split at h
  · cases h
    exact rules.exhaust _ repaid
  split at h
  · cases h
    split
    · exact rules.exhaust _ repaid
    · exact repaid
  rename_i hc
  split at h
  · cases h
    exact rules.exhaust _ repaid
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  unfold chargeCodeDeposit at hc
  split at hc
  · obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp hc
    exact rules.chargeState h2 (rules.charge h1 repaid)
  · exact rules.charge hc repaid

/-- A call that starts with a repaid meter ends with a repaid meter. -/
theorem StateGasMeter.repaid_processMessage {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (repaid : meter.Repaid) : ended.val.gas.Repaid := by
  rw [processMessage_unfold] at h
  obtain ⟨ran, hdo, rfl⟩ := Base.map_ok_iff.mp h
  refine repaid_rollbackOnError state ?_
  dsimp only at hdo
  split at hdo
  all_goals obtain ⟨_, -, hdo⟩ := Base.bind_ok_iff.mp hdo
  -- The frame starts with the meter of the message, whether or not it moves a value.
  all_goals
    split at hdo
    · split at hdo
      · cases hdo
        exact repaid
      · split at hdo
        · cases hdo
          exact repaid_runPrecompile ‹_› repaid
        · cases hdo
          exact repaid
    · split at hdo
      · cases hdo
      · rename_i ran_ok
        cases hdo
        -- A failed message ends with no spill and the baseline of its start meter.
        --
        -- That baseline is the reservoir that the message carries.
        refine repaid_runFrame (fun _ _ _ _ childRan failed => ?_) ran_ok repaid
        split at childRan
        · exact processMessage_of_error childRan failed
        · exact processCreateMessage_of_error childRan failed

/-- A creation that starts with a repaid meter ends with a repaid meter. -/
theorem StateGasMeter.repaid_processCreateMessage {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (repaid : meter.Repaid) : ended.val.gas.Repaid := by
  obtain ⟨_, _, -, hrun, hd⟩ := processCreateMessage_eq_ok_iff.mp h
  exact repaid_depositCode hd (repaid_processMessage hrun repaid)

end EthLib.Execution.Evm
