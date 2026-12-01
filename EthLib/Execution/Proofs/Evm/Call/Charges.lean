module

public import EthLib.Execution.Evm.Call.Instructions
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

/-- A successful observed call of any kind either halts or gives its actual charges and grant.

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

end EthLib.Execution.Evm
