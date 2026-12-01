module

public import EthLib.Execution.Evm.Interpreter
import EthLib.Base.Proofs.Except

/-!
# Proofs: CALL charge evidence

The evidence of a paid call describes its operands, charges, and grant.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

private theorem bindDelegation_ok {α : Type}
    {next : Callee → Evm fork Meter → Bool → Except EvmError α}
    {evm : Evm fork Meter} {address : Address} {known : Nat} {result : α}
    (h : bindDelegation next evm address known = .ok result) :
    ∃ callee frame cold, accessDelegation evm address known = .ok (callee, frame) ∧
      (callee.delegated = true →
        cold = (accessAddress evm callee.codeAddress).1 ∧
        callee.accessCost = accountAccessCost fork cold) ∧
      next callee frame cold = .ok result := by
  unfold bindDelegation at h
  obtain ⟨code, readCode, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · rename_i delegate resolved
    obtain ⟨_, checked, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨delegateCode, readDelegate, h⟩ := Base.bind_ok_iff.mp h
    refine ⟨⟨delegate, delegateCode, true, _⟩, _, _, ?_, fun _ => ⟨rfl, rfl⟩, h⟩
    simp only [accessDelegation, bindDelegation, readCode, resolved, checked, readDelegate,
      bind, Except.bind, pure, Except.pure]
  · rename_i resolved
    refine ⟨⟨address, code, false, 0⟩, evm, false, ?_, (fun delegated => by cases delegated), h⟩
    simp only [accessDelegation, bindDelegation, readCode, resolved, bind, Except.bind,
      pure, Except.pure]

private theorem payCallUsing_ok {α : Type}
    {next : Nat → Nat → Evm fork Meter → Except EvmError α}
    {kind : CallKind} {call : CallOperands} {memoryCost extraGas newAccount : Nat}
    {evm : Evm fork Meter} {result : α}
    (h : payCallUsing next kind call memoryCost extraGas newAccount evm = .ok result) :
    ∃ grant frame,
      let stipend := if call.value = 0 then 0 else GasCosts.CALL_STIPEND
      payCall kind call memoryCost extraGas newAccount evm = .ok (grant + stipend, frame) ∧
      grant ≤ call.gas.toNat ∧ next grant stipend frame = .ok result := by
  unfold payCallUsing at h
  split at h
  · rename_i stateGas
    obtain ⟨paidExtra, extra, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨paidState, state, h⟩ := Base.bind_ok_iff.mp h
    dsimp only [messageCallGasUsing] at h
    obtain ⟨paidGrant, grant, h⟩ := Base.bind_ok_iff.mp h
    refine ⟨_, paidGrant, ?_, ?_, h⟩
    · rw [payCall_eq, ite_eq_left stateGas]
      simp only [extra, state, messageCallGas,
        messageCallGasUsing, bind, Except.bind, grant, pure, Except.pure]
    · split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _
  · rename_i stateGas
    dsimp only [messageCallGasUsing] at h
    obtain ⟨paidGrant, grant, h⟩ := Base.bind_ok_iff.mp h
    refine ⟨_, paidGrant, ?_, ?_, h⟩
    · simp only [payCall_eq, stateGas, ite_false, messageCallGas, messageCallGasUsing,
        bind, Except.bind, grant, pure, Except.pure]
    · split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _

private theorem finishCallUsing_ok {α : Type} {record : Nat → StepResult fork Meter → α}
    {kind : CallKind} {call : CallOperands} {callee : Callee} {gas newAccount expandBy : Nat}
    {paid : Evm fork Meter} {result : α}
    (h : finishCallUsing (fun reservoir outcome => record reservoir <$> outcome)
      kind call callee gas newAccount expandBy paid = .ok result) :
    ∃ step, record (GasMeter.reservoir paid.gas) step = result ∧
      match step with
      | .child _ message _ =>
        message.gas = gas ∧ message.reservoir = GasMeter.reservoir paid.gas
      | .next after =>
        let frame := callerFrame paid expandBy
        ((frame.state.getAccount frame.message.currentTarget).balance < call.value ∨
          frame.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
        skipCall (refillStateGas frame newAccount) gas (GasMeter.reservoir paid.gas) =
          .ok after := by
  unfold finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i balance
    obtain ⟨step, finished, rfl⟩ := Base.map_ok_iff.mp h
    obtain ⟨after, returned, rfl⟩ := Base.map_ok_iff.mp finished
    exact ⟨.next after, rfl, .inl balance, returned⟩
  · unfold genericCall at h
    split at h
    · rename_i depth
      obtain ⟨step, finished, rfl⟩ := Base.map_ok_iff.mp h
      obtain ⟨after, returned, rfl⟩ := Base.map_ok_iff.mp finished
      exact ⟨.next after, rfl, .inr depth, returned⟩
    · obtain ⟨step, finished, rfl⟩ := Base.map_ok_iff.mp h
      cases finished
      exact ⟨_, rfl, rfl, rfl⟩

/-- A successful charged call step either halts or gives the charges and grant of the step.

These come from the pop, access, payment and finish stages of the step. -/
theorem callStepWithCharges_ok {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} {evidence : Option CallCharge}
    (h : callStepWithCharges kind evm = .ok (result, evidence)) :
    match evidence with
    | none => ∃ frame error, result = .next (exceptionalHalt frame error)
    | some charge =>
      ∃ call popped callee accessed paid, popCallOperands kind evm = .ok (call, popped) ∧
        let growth := extendMemory popped.memory.size
          [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
        let target := accessAddress popped call.address
        let targetCost := callBaseCost fork target.1
        let valueCost := callValueCost fork call.value
        let readTarget := recordAccountRead target.2 call.address
        accessDelegation readTarget call.address (targetCost + valueCost + growth.cost) =
            .ok (callee, accessed) ∧
        charge.targetAccess = ⟨targetCost, target.1⟩ ∧
        charge.delegateAccess = (if callee.delegated then
          let cold := (accessAddress readTarget callee.codeAddress).1
          some ⟨accountAccessCost fork cold, cold⟩
          else none) ∧
        charge.valueCost = valueCost ∧
        charge.newAccountExecutionGas = callNewAccountExecutionGas fork kind accessed.state call ∧
        charge.newAccountStateGas = callNewAccountStateGas fork kind accessed.state call ∧
        charge.stipend = (if call.value = 0 then 0 else GasCosts.CALL_STIPEND) ∧
        charge.requestedGas = call.gas.toNat ∧ charge.grantedGas ≤ charge.requestedGas ∧
        payCall kind call growth.cost (callExtraGas fork kind accessed.state call target.1 callee)
            charge.newAccountStateGas accessed = .ok (charge.grantedGas + charge.stipend, paid) ∧
        match result with
        | .child _ message _ =>
          message.gas = charge.grantedGas + charge.stipend ∧
          message.reservoir = GasMeter.reservoir paid.gas ∧ charge.returnedReservoir = none
        | .next after =>
          let frame := callerFrame paid growth.expandBy
          let reservoir := GasMeter.reservoir paid.gas
          ((frame.state.getAccount frame.message.currentTarget).balance < call.value ∨
            frame.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
          charge.returnedReservoir = some reservoir ∧
          skipCall (refillStateGas frame charge.newAccountStateGas)
            (charge.grantedGas + charge.stipend) reservoir = .ok after := by
  unfold callStepWithCharges callStepUsing at h
  obtain ⟨⟨call, popped⟩, pop, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨error, halted⟩
  · obtain ⟨callee, accessed, cold, delegation, delegateAccess, h⟩ := bindDelegation_ok h
    rcases keepReads_eq_ok h with h | ⟨error, halted⟩
    · obtain ⟨grant, paid, payment, grantBound, h⟩ := payCallUsing_ok h
      obtain ⟨step, observed, finish⟩ := finishCallUsing_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj observed
      refine ⟨call, popped, callee, accessed, paid, pop, delegation, rfl, ?_,
        rfl, rfl, rfl, rfl, rfl, grantBound, payment, ?_⟩
      · split
        · rename_i delegated
          obtain ⟨coldMatches, costMatches⟩ := delegateAccess delegated
          simp only [costMatches, coldMatches]
        · rfl
      · cases step with
        | child caller message resume => exact ⟨finish.1, finish.2, rfl⟩
        | next after => exact ⟨finish.1, rfl, finish.2⟩
    · cases halted
      exact ⟨_, error, rfl⟩
  · cases halted
    exact ⟨_, error, rfl⟩

private theorem map_bindDelegation {α β : Type} (f : α → β)
    (next : Callee → Evm fork Meter → Bool → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) :
    f <$> bindDelegation next evm address known =
      bindDelegation (fun callee frame cold => f <$> next callee frame cold)
        evm address known := by
  simp only [bindDelegation, map_bind]
  apply bind_congr
  intro code
  split <;> simp only [map_bind]

private theorem map_finishCallUsing {α β : Type} (f : α → β)
    (next : Nat → Except EvmError (StepResult fork Meter) → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) :
    f <$> finishCallUsing next kind call callee subCall newAccount expandBy evm =
      finishCallUsing (fun reservoir outcome => f <$> next reservoir outcome) kind call callee
        subCall newAccount expandBy evm := by
  unfold finishCallUsing
  split
  · rfl
  dsimp only
  split <;> rfl

private theorem map_payCallUsing {α β : Type} (f : α → β)
    (next : Nat → Nat → Evm fork Meter → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) :
    f <$> payCallUsing next kind call memoryCost extraGas newAccount evm =
      payCallUsing (fun grant stipend frame => f <$> next grant stipend frame)
        kind call memoryCost extraGas newAccount evm := by
  unfold payCallUsing
  split <;> simp only [messageCallGasUsing, map_bind]

private theorem map_keepReads {α β : Type} (f : α → β) (evm : Evm fork Meter)
    (halted : Evm fork Meter → α) (rest : Except EvmError α) :
    f <$> keepReads evm halted rest = keepReads evm (f ∘ halted) (f <$> rest) := by
  cases rest with
  | ok result => rfl
  | error e =>
    cases h : e.aborts <;> simp [keepReads, h, Functor.map, Except.map]

private theorem callStepWithCharges_fst (kind : CallKind) (evm : Evm fork Meter) :
    Prod.fst <$> callStepWithCharges kind evm = callStep kind evm := by
  unfold callStepWithCharges callStep callStepUsing
  rw [map_bind]
  apply bind_congr
  rintro ⟨call, frame⟩
  dsimp only
  simp only [apply_ite]
  split
  · rfl
  rw [map_bind]
  apply bind_congr
  intro _
  rw [map_keepReads, map_bindDelegation]
  congr 1
  apply congrArg (fun next => bindDelegation next _ _ _)
  funext callee frame delegateCold
  rw [map_keepReads, map_payCallUsing]
  congr 1
  apply congrArg (fun next => payCallUsing next _ _ _ _ _ _)
  funext grant stipend frame
  rw [map_finishCallUsing]
  apply congrArg (fun next => finishCallUsing next _ _ _ _ _ _ _)
  funext reservoir outcome
  simp only [← comp_map, Function.comp_def, id_map']

/-- Erasing a CALL-family instruction's evidence gives the same instruction. -/
theorem callInstructionWithCharges_eq (fork : Fork) (op : Op) :
    (callInstructionWithCharges (Meter := Meter) fork op).map
      (fun run evm => (run evm).map Prod.fst) = callInstruction fork op := by
  have equivalent (kind : CallKind) :
      (fun evm => (callStepWithCharges kind evm).map Prod.fst) =
        callStep (Meter := Meter) (fork := fork) kind :=
    funext (callStepWithCharges_fst kind)
  cases op <;> simp only [callInstructionWithCharges, callInstruction, callInstructionFor,
    Option.map_some, equivalent]
  all_goals first | rfl | (split <;> simp only [Option.map_some, Option.map_none, equivalent])

/-- Dropping charge evidence gives the ordinary step result. -/
theorem stepWithCharges_result (fork : Fork) (evm : Evm fork Meter) :
    (stepWithCharges fork evm).1 = step fork evm := by
  unfold stepWithCharges step stepWith
  split
  · dsimp only
    split
    · rfl
    · rename_i op _
      split
      · rfl
      · unfold stepWithCharges.message messageInstruction
        have hc := callInstructionWithCharges_eq (Meter := Meter) fork op
        cases h : callInstructionWithCharges (Meter := Meter) fork op with
        | none =>
          simp only [h, Option.map_none] at hc
          rw [← hc]
          cases createInstruction (Meter := Meter) fork op <;> rfl
        | some run =>
          simp only [h, Option.map_some] at hc
          rw [← hc]
          show ((match run evm with
            | .ok (result, charge) => (.ok result, charge)
            | .error e => (.error e, none)) : StepOutcome fork Meter).1 = (run evm).map Prod.fst
          cases run evm <;> rfl
  · rfl

end EthLib.Execution.Evm
