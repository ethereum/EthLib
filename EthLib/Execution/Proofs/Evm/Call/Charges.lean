module

public import EthLib.Execution.Evm.Interpreter
import EthLib.Base.Proofs.Except
import EthLib.Execution.Proofs.Evm.Call.Instructions

/-!
# Proofs: charge evidence of calls and creations

The evidence of a paid call describes its operands, charges, grant and caller.

Dropping the evidence of a call or a creation gives the ordinary step.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The resolved callee pays the access to its delegate, or nothing with no delegation. -/
theorem accessDelegation_accessCost {evm after : Evm fork Meter} {address : Address}
    {known : Nat} {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    callee.accessCost = if callee.delegated then
      accountAccessCost fork (accessAddress evm callee.codeAddress).1 else 0 := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rfl
  · cases h
    rfl

private theorem bindDelegation_ok {α : Type}
    -- The step that takes the callee, the frame and the kind of the delegate access.
    {next : Callee → Evm fork Meter → AccessKind → Except EvmError α}
    -- The frame, the address called, the price known before the read, and the result.
    {evm : Evm fork Meter} {address : Address} {known : Nat} {result : α}
    -- Resolving the delegation at `address` and then running `next` gives `result`.
    (h : bindDelegation next evm address known = .ok result) :
    -- Some callee, frame and access kind exist.
    ∃ callee frame delegateAccess,
      -- The access to the delegation gives that callee and frame.
      accessDelegation evm address known = .ok (callee, frame) ∧
      -- With a delegation, `delegateAccess` is the kind of the access to the code address.
      (callee.delegated = true →
        delegateAccess = (accessAddress evm callee.codeAddress).1 ∧
        -- With a delegation, the callee pays the price of that cold or warm access.
        callee.accessCost = accountAccessCost fork delegateAccess) ∧
      -- The step `next` on the callee, the frame and `delegateAccess` gives `result`.
      next callee frame delegateAccess = .ok result := by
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
    refine ⟨⟨address, code, false, 0⟩, evm, .warm, ?_, (fun delegated => by cases delegated), h⟩
    simp only [accessDelegation, bindDelegation, readCode, resolved, bind, Except.bind,
      pure, Except.pure]

private theorem payCallUsing_ok {α : Type}
    -- The step that takes the grant, the stipend and the frame that paid.
    {next : Nat → Nat → Evm fork Meter → Except EvmError α}
    -- The kind of call, its operands, the memory cost, the extra price and the new account gas.
    {kind : CallKind} {call : CallOperands} {memoryCost extraGas newAccount : Nat}
    -- The frame and the result.
    {evm : Evm fork Meter} {result : α}
    -- Paying the call and then running `next` gives `result`.
    (h : payCallUsing next kind call memoryCost extraGas newAccount evm = .ok result) :
    -- Some grant and frame exist.
    ∃ grant frame,
      -- The stipend is 0 for a call with no value, and the call stipend otherwise.
      let stipend := if call.value = 0 then 0 else GasCosts.CALL_STIPEND
      -- Paying the call gives the grant plus the stipend, and the frame.
      payCall kind call memoryCost extraGas newAccount evm = .ok (grant + stipend, frame) ∧
      -- The grant is at most the gas operand of the call.
      grant ≤ call.gas.toNat ∧
      -- The step `next` on the grant, the stipend and the frame gives `result`.
      next grant stipend frame = .ok result := by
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

/-- To end a call and record each outcome with the reservoir is to record the end of the call.

The recorded reservoir is that of the frame before the call passes the reservoir on. -/
private theorem finishCallUsing_record {α : Type} (record : Nat → StepResult fork Meter → α)
    (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) :
    finishCallUsing (fun reservoir outcome => record reservoir <$> outcome) kind call callee
        subCall newAccount expandBy evm =
      record (GasMeter.reservoir evm.gas) <$>
        finishCall kind call callee subCall newAccount expandBy evm := by
  unfold finishCall finishCallUsing
  split
  · rfl
  dsimp only
  split <;> rfl

private theorem finishCallUsing_ok {α : Type}
    -- The record of the reservoir and the step result.
    {record : Nat → StepResult fork Meter → α}
    -- The kind of call, its operands, the callee, the gas granted, the new account gas, the growth.
    {kind : CallKind} {call : CallOperands} {callee : Callee} {gas newAccount expandBy : Nat}
    -- The frame that paid and the result.
    {paid : Evm fork Meter} {result : α}
    -- Finishing the paid call and recording its outcome gives `result`.
    (h : finishCallUsing (fun reservoir outcome => record reservoir <$> outcome)
      kind call callee gas newAccount expandBy paid = .ok result) :
    -- Some step result exists, and its record with the reservoir of the frame is `result`.
    ∃ step, record (GasMeter.reservoir paid.gas) step = result ∧
      -- The rest depends on whether the step sends a message.
      match step with
      -- The step sends a message.
      | .child caller message _ =>
        -- The message gets the gas granted.
        message.gas = gas ∧
        -- The message also gets the whole reservoir of the frame.
        message.reservoir = GasMeter.reservoir paid.gas ∧
        -- The caller is the frame that paid, with its memory grown.
        caller = callerFrame paid expandBy
      -- The step sends no message.
      | .next after =>
        -- The frame `frame` is that of the caller, with its memory grown.
        let frame := callerFrame paid expandBy
        -- That frame lacks the value, or its depth plus 1 exceeds the depth limit.
        ((frame.state.getAccount frame.message.currentTarget).balance < call.value ∨
          frame.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
        -- The frame gets back the gas, the reservoir and the new account state gas.
        skipCall (refillStateGas frame newAccount) gas (GasMeter.reservoir paid.gas) =
          .ok after := by
  rw [finishCallUsing_record] at h
  obtain ⟨step, finished, rfl⟩ := Base.map_ok_iff.mp h
  rcases finishCall_eq_ok finished with
    ⟨-, ⟨after, rfl, reason, returned⟩ | ⟨-, -, rfl⟩⟩
  · exact ⟨_, rfl, reason, returned⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- A successful charged call step either halts or gives its charges, grant and caller frame. -/
theorem callStepWithCharges_ok
    -- The kind of call and the frame.
    {kind : CallKind} {evm : Evm fork Meter}
    -- The result of the step and its charges, if any.
    {result : StepResult fork Meter} {evidence : Option CallCharge}
    -- The charged call step succeeds with that result and those charges.
    (h : callStepWithCharges kind evm = .ok (result, evidence)) :
    -- The rest depends on whether the step gives charges.
    match evidence with
    -- With no charges, the step halts the frame with an error.
    | none => ∃ frame error, result = .next (exceptionalHalt frame error)
    -- With charges, the step has gone through the pop, access, payment and finish stages.
    | some charge =>
      -- The pop of the operands gives `call` and the frame `popped`.
      ∃ call popped callee accessed paid, popCallOperands kind evm = .ok (call, popped) ∧
        -- The growth of memory covers the input and the output ranges.
        let growth := extendMemory popped.memory.size
          [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
        -- The access to the target address gives its kind, cold or warm, and the frame after it.
        let target := accessAddress popped call.address
        -- The target access costs the base price of a call, for that kind of access.
        let targetCost := callBaseCost fork target.1
        -- The value has its price.
        let valueCost := callValueCost fork call.value
        -- The frame then records the read of the target.
        let readTarget := recordAccountRead target.2 call.address
        -- The access to a delegation, with the price known so far, gives the callee and a frame.
        accessDelegation readTarget call.address (targetCost + valueCost + growth.cost) =
            .ok (callee, accessed) ∧
        -- The target access charge is its price and its kind.
        charge.targetAccess = { cost := targetCost, kind := target.1 } ∧
        -- With a delegation, the delegate access charge is the price of its cold or warm access.
        charge.delegateAccess = (if callee.delegated then
          let delegateAccess := (accessAddress readTarget callee.codeAddress).1
          some { cost := accountAccessCost fork delegateAccess, kind := delegateAccess }
          else none) ∧
        -- The value charge is the price of the value.
        charge.valueCost = valueCost ∧
        -- The execution gas of a new account is that of the call in the accessed state.
        charge.newAccountExecutionGas = callNewAccountExecutionGas fork kind accessed.state call ∧
        -- The state gas of a new account is that of the call in the accessed state.
        charge.newAccountStateGas = callNewAccountStateGas fork kind accessed.state call ∧
        -- The stipend is 0 for a call with no value, and the call stipend otherwise.
        charge.stipend = (if call.value = 0 then 0 else GasCosts.CALL_STIPEND) ∧
        -- The gas requested is the gas operand.
        charge.requestedGas = call.gas.toNat ∧
        -- The gas granted is at most the gas requested.
        charge.grantedGas ≤ charge.requestedGas ∧
        -- Paying the call gives the gas granted plus the stipend, and the frame `paid`.
        payCall kind call growth.cost (callExtraGas fork kind accessed.state call target.1 callee)
            charge.newAccountStateGas accessed = .ok (charge.grantedGas + charge.stipend, paid) ∧
        -- The rest depends on whether the step sends a message.
        match result with
        -- The step sends a message.
        | .child caller message _ =>
          -- The message gets the gas granted plus the stipend.
          message.gas = charge.grantedGas + charge.stipend ∧
          -- The message gets the whole reservoir of the paid frame.
          message.reservoir = GasMeter.reservoir paid.gas ∧
          -- No reservoir is returned.
          charge.returnedReservoir = none ∧
          -- The caller is the paid frame, with its memory grown.
          caller = callerFrame paid growth.expandBy
        -- The step sends no message.
        | .next after =>
          -- The frame `frame` is that of the caller, with its memory grown.
          let frame := callerFrame paid growth.expandBy
          -- The reservoir is that of the paid frame.
          let reservoir := GasMeter.reservoir paid.gas
          -- That frame lacks the value, or its depth plus 1 exceeds the depth limit.
          ((frame.state.getAccount frame.message.currentTarget).balance < call.value ∨
            frame.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
          -- The reservoir is returned.
          charge.returnedReservoir = some reservoir ∧
          -- The frame gets back the grant, the stipend, the reservoir and the new account gas.
          skipCall (refillStateGas frame charge.newAccountStateGas)
            (charge.grantedGas + charge.stipend) reservoir = .ok after := by
  unfold callStepWithCharges callStepUsing at h
  obtain ⟨⟨call, popped⟩, pop, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨error, halted⟩
  · obtain ⟨callee, accessed, delegateKind, delegation, delegateAccess, h⟩ := bindDelegation_ok h
    rcases keepReads_eq_ok h with h | ⟨error, halted⟩
    · obtain ⟨grant, paid, payment, grantBound, h⟩ := payCallUsing_ok h
      obtain ⟨step, observed, finish⟩ := finishCallUsing_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj observed
      refine ⟨call, popped, callee, accessed, paid, pop, delegation, rfl, ?_,
        rfl, rfl, rfl, rfl, rfl, grantBound, payment, ?_⟩
      · split
        · rename_i delegated
          obtain ⟨kindMatches, costMatches⟩ := delegateAccess delegated
          simp only [costMatches, kindMatches]
        · rfl
      · cases step with
        | child caller message resume => exact ⟨finish.1, finish.2.1, rfl, finish.2.2⟩
        | next after => exact ⟨finish.1, rfl, finish.2⟩
    · cases halted
      exact ⟨_, error, rfl⟩
  · cases halted
    exact ⟨_, error, rfl⟩

private theorem map_bindDelegation {α β : Type} (f : α → β)
    (next : Callee → Evm fork Meter → AccessKind → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) :
    f <$> bindDelegation next evm address known =
      bindDelegation (fun callee frame access => f <$> next callee frame access)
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

/-- Dropping the charge record of a call gives its ordinary step. -/
theorem callStepWithCharges_fst (kind : CallKind) (evm : Evm fork Meter) :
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
  funext callee frame delegateAccess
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

/-- A map after a paid creation goes into its handler. -/
private theorem map_launchCreateUsing {α β : Type} (f : α → β)
    (finish : StepResult fork Meter → Option (Address × Nat) → α) (evm : Evm fork Meter)
    (value : U256) (initCode : ByteArray) (scheme : CreateScheme) :
    f <$> launchCreateUsing finish evm value initCode scheme =
      launchCreateUsing (fun result collided => f (finish result collided))
        evm value initCode scheme := by
  unfold launchCreateUsing
  dsimp only
  split
  · simp only [← comp_map, Function.comp_def]
  · rw [map_bind]
    apply bind_congr
    intro address
    rw [map_keepReads]
    congr 1
    simp only [map_bind, apply_ite]
    rfl

/-- A map after a paid creation and its checks goes into its handler. -/
private theorem map_genericCreateUsing {α β : Type} (f : α → β)
    (finish : StepResult fork Meter → Option (Address × Nat) → α) (evm : Evm fork Meter)
    (value : U256) (initCode : ByteArray) (scheme : CreateScheme) :
    f <$> genericCreateUsing finish evm value initCode scheme =
      genericCreateUsing (fun result collided => f (finish result collided))
        evm value initCode scheme := by
  unfold genericCreateUsing
  split
  · rfl
  · split
    · rfl
    · exact map_launchCreateUsing f finish evm value initCode scheme

/-- A map after a creation goes into its handler. -/
private theorem map_createStepUsing {α β : Type} (f : α → β)
    (finish : StepResult fork Meter → Option (Address × Nat) → α) (kind : CreateKind)
    (evm : Evm fork Meter) :
    f <$> createStepUsing finish kind evm =
      createStepUsing (fun result collided => f (finish result collided)) kind evm := by
  unfold createStepUsing
  dsimp only
  split
  · rfl
  rw [map_bind]; apply bind_congr; rintro ⟨value, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨start, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨size, evm⟩
  rw [map_bind]; apply bind_congr; rintro ⟨scheme, evm⟩
  rw [map_bind]; apply bind_congr; intro evm
  exact map_genericCreateUsing f finish evm value _ scheme

/-- Erasing a creation's evidence gives the creation step. -/
private theorem createStepWithCharges_fst (kind : CreateKind) (evm : Evm fork Meter) :
    Prod.fst <$> createStepWithCharges kind evm = createStep kind evm := by
  unfold createStepWithCharges createStep
  rw [map_createStepUsing]

/-- Erasing a creation instruction's evidence gives the same instruction. -/
theorem createInstructionWithCharges_eq (fork : Fork) (op : Op) :
    (createInstructionWithCharges (Meter := Meter) fork op).map
      (fun run evm => (run evm).map Prod.fst) = createInstruction fork op := by
  have equivalent (kind : CreateKind) :
      (fun evm => (createStepWithCharges kind evm).map Prod.fst) =
        createStep (Meter := Meter) (fork := fork) kind :=
    funext (createStepWithCharges_fst kind)
  cases op <;> simp only [createInstructionWithCharges, createInstruction, Option.map_some,
    Option.map_none, equivalent]
  split <;> simp only [Option.map_some, Option.map_none, equivalent]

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
          have hcr := createInstructionWithCharges_eq (Meter := Meter) fork op
          cases hr : createInstructionWithCharges (Meter := Meter) fork op with
          | none => simp only [hr, Option.map_none] at hcr; rw [← hcr]; rfl
          | some run =>
            simp only [hr, Option.map_some] at hcr
            rw [← hcr]
            show ((match run evm with
              | .ok (result, collided) =>
                (.ok result, collided.map fun (address, burned) => .collision address burned)
              | .error e => (.error e, none)) : StepOutcome fork Meter).1 =
                (run evm).map Prod.fst
            cases run evm <;> rfl
        | some run =>
          simp only [h, Option.map_some] at hc
          rw [← hc]
          show ((match run evm with
            | .ok (result, charge) => (.ok result, charge.map .call)
            | .error e => (.error e, none)) : StepOutcome fork Meter).1 = (run evm).map Prod.fst
          cases run evm <;> rfl
  · rfl

end EthLib.Execution.Evm
