module

public import EthLib.Execution.Proofs.Evm.Logic.Message
public import EthLib.Execution.Proofs.Evm.Logic.Symbolic

/-!
# Proofs: the runner of the interpreter meets the specification of a callee

A triple under an assumption on the frames that end messages holds under each runner that meets it.

The runner of the interpreter runs each message of a call with the code that the message names.

When that code has a specification with no message, the runner meets the assumption it gives.

It also meets a weaker form, which leaves open the gas of the frame that ends the message.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- A message with no value and no precompile ends as the run of its code from its frame ends. -/
theorem processMessage_map_val {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The message, the state and the substate it starts from, and any lawful meter `meter`.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The result of the run of the frame: a stopped frame or an error.
    {result : Except EvmError (Evm fork Meter)}
    -- The message moves no value.
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    -- From Hegotá, a message to a protocol verifier runs no code, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The code address of the message is no precompile.
    (noPrecompile : precompileAddress fork message = none)
    -- From the start frame, its target touched before Paris, the run with `meter` gives `result`.
    (ran : runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
      (startFrame message (startState fork message state) substate meter) held = result) :
    -- The message ends as the run: its stopped frame rolled back on a failure, or the same error.
    (processMessage fork message state substate meter held).map Subtype.val =
      result.map (rollbackOnError state) := by
  rw [← ran, processMessage, processMessageWith.eq_def]
  simp only [noValue, ite_false, pure_bind, plain, noPrecompile, runFrame]
  -- Projecting the bounded frame after rollback gives the rollback of its projection.
  change Functor.map (f := Except EvmError) _ _ = Functor.map (f := Except EvmError) _ _
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- A message with value and no precompile ends as the run of its code from its frame ends. -/
theorem processMessage_map_val_value {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The message, the state it starts from, the state after the move, and the substate.
    {message : Message fork} {state movedState : TransactionState} {substate : Substate}
    -- Any lawful meter `meter` for the frame.
    {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The result of the run of the frame: a stopped frame or an error.
    {result : Except EvmError (Evm fork Meter)}
    -- The message moves a value that is not 0.
    (transfers : message.shouldTransferValue = true ∧ message.value ≠ 0)
    -- First the value moves from the caller to the target, in the start state, giving `movedState`.
    (moved : (startState fork message state).moveEther fork message.caller message.currentTarget
      message.value = .ok movedState)
    -- From Hegotá, a message to a protocol verifier runs no code, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The code address of the message is no precompile.
    (noPrecompile : precompileAddress fork message = none)
    -- The code runs from that state, with the logs of the move and with `meter`, to `result`.
    (ran : runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
      (startFrame message movedState
        { substate with
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
        meter) held = result) :
    -- The message ends as the run: its stopped frame rolled back on a failure, or the same error.
    (processMessage fork message state substate meter held).map Subtype.val =
      result.map (rollbackOnError state) := by
  rw [← ran, processMessage, processMessageWith.eq_def]
  simp only [transfers, ne_eq, not_false_eq_true, and_self, ite_true, moved, Except.mapError,
    liftExcept, pure_bind, plain, noPrecompile, runFrame]
  -- Projecting the bounded frame after rollback gives the rollback of its projection.
  change Functor.map (f := Except EvmError) _ _ = Functor.map (f := Except EvmError) _ _
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- A message with value that ends with a frame has moved its value. -/
theorem moveEther_of_processMessage_eq_ok {message : Message fork} {state : TransactionState}
    {substate : Substate} {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (transfers : message.shouldTransferValue = true ∧ message.value ≠ 0)
    (h : processMessage fork message state substate = .ok ended) :
    ∃ movedState, (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value = .ok movedState := by
  cases hmove : (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value with
  | ok movedState => exact ⟨movedState, rfl⟩
  | error e =>
    have hv : ¬message.value = 0#256 := transfers.2
    rw [processMessage_unfold] at h
    simp [Except.map, transfers, hv, bind, Except.bind, Except.mapError, hmove] at h

/-- A message with no value or precompile runs its code to a stopped frame of a specification. -/
theorem processMessage_of_spec {message : Message fork} {state : TransactionState}
    -- The substate it starts from, and a precondition and a postcondition of frames.
    {substate : Substate} {P Q : Evm fork Nat → Prop}
    -- Each frame of `P` runs to a stopped frame of `Q`, and the run sends no message.
    (h : Spec fork P Q)
    -- The message moves no value.
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    -- From Hegotá, a message to a protocol verifier runs no code, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The code address of the message is no precompile.
    (noPrecompile : precompileAddress fork message = none)
    -- `P` holds of the frame that the message starts, with the gas and reservoir of the message.
    (start : P (startFrame message (startState fork message state) substate
      (GasMeter.start message.gas message.reservoir))) :
    -- Some stopped frame `stopped` meets `Q`.
    ∃ stopped, Q stopped ∧
      -- The frame that ends the message is that stopped frame, rolled back on a failure.
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) := by
  obtain ⟨stopped, ran, hq⟩ := h.runFrame (bound := message.gas)
    (runChild := processRunner fork message.gas) start (Nat.le_refl _)
  exact ⟨stopped, hq, processMessage_map_val noValue plain noPrecompile ran⟩

/-- A frame that stopped with no error needs no rollback. -/
theorem rollbackOnError_of_error_eq_none {snapshot : TransactionState} {evm : Evm fork Nat}
    (h : evm.error = none) : rollbackOnError snapshot evm = evm := by
  simp [rollbackOnError, h]

/-- A frame of no code stops at once, with any lawful gas meter.

The frame it ends with is its start frame, advanced and stopped. -/
theorem runFrame_startFrame_of_code_empty {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    (hcode : message.code = .empty) {bound : Nat} {runChild : MessageRunner fork Meter bound}
    {within} :
    runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate meter) within =
      .ok (advance { startFrame message state substate meter with running := false }) := by
  have hs : step fork (startFrame message state substate meter) =
      .ok (.next (advance { startFrame message state substate meter with running := false })) :=
    step_of_size_le (by simp [startFrame, hcode])
  rw [runFrame_of_step_eq_next rfl hs, runFrame_of_running_eq_false rfl]

/-- A frame of no code stops at once, with no error and with the state it starts from. -/
theorem runFrame_startFrame_empty {message : Message fork} {state : TransactionState}
    {substate : Substate} (hcode : message.code = .empty) {bound : Nat}
    {runChild : MessageRunner fork Nat bound} {within} :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame (Meter := Nat) message state substate
          (GasMeter.start message.gas message.reservoir)) within =
        .ok stopped ∧ stopped.error = none ∧ stopped.state = state :=
  ⟨_, runFrame_startFrame_of_code_empty hcode, rfl, rfl⟩

/-- A message with value to no code ends with no error, in the state that the move gives.

Its code address is no protocol verifier, whose message runs no code. -/
theorem processMessage_empty_value {message : Message fork} {state movedState : TransactionState}
    -- The substate it starts from, and the frame that ends the message.
    {substate : Substate} {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message has no code.
    (hcode : message.code = .empty)
    -- The message moves a value that is not 0.
    (transfers : message.shouldTransferValue = true ∧ message.value ≠ 0)
    -- The value moves from the caller to the target, in the start state, giving `movedState`.
    (moved : (startState fork message state).moveEther fork message.caller message.currentTarget
      message.value = .ok movedState)
    -- From Hegotá, a message to a protocol verifier halts, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The code address of the message is no precompile.
    (noPrecompile : precompileAddress fork message = none)
    -- The message ends with the frame `ended`.
    (h : processMessage fork message state substate = .ok ended) :
    -- Its state is the state after the move.
    ended.val.error = none ∧ ended.val.state = movedState := by
  obtain ⟨stopped, ran, herr, hst⟩ := runFrame_startFrame_empty (fork := fork) (state := movedState)
    (substate := { substate with
      logs := pushTransferLog fork substate.logs message.caller message.currentTarget
        message.value
      simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
        message.currentTarget message.value message.isCallCode })
    (runChild := processRunner fork message.gas) (within := Nat.le_refl _) hcode
  have hmap := processMessage_map_val_value transfers moved plain noPrecompile ran
  rw [h] at hmap
  have he : ended.val = rollbackOnError state stopped := Except.ok.inj hmap
  rw [he, rollbackOnError_of_error_eq_none herr]
  exact ⟨herr, hst⟩

/-- The frame that a message starts is a running frame of its code, at 0, with nothing on it.

It has no return data. -/
theorem at_startFrame {code : ByteArray} {message : Message fork} (hcode : message.code = code)
    (state : TransactionState) (substate : Substate) :
    At code message 0 [] .empty message.gas state substate .empty
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)) := by
  subst hcode
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The assumption that a call with code `code` runs as a specification of that code says. -/
def RunsAs (code : ByteArray) (G : Message fork → TransactionState → Substate → Prop)
    (Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop)
    (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  -- The message runs that code, has a target, sends no value, and runs no precompile.
  --
  -- The code is the one that the message names, and a rule for a call ties it to the address.
  message.code = code → message.target.isSome →
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
    precompileAddress fork message = none →
    -- From Hegotá, the code address is no protocol verifier, which runs no code, by EIP-8141.
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    -- `G` holds of the message, and of the state and the substate that it starts from.
    G message caller.state caller.substate.child →
    -- Then the frame that ends it is a stopped frame of `Q`.
    ∃ stopped, Q message caller.state caller.substate.child stopped ∧
      -- That frame is the one that the callee stopped in, after the rollback of a failure.
      child = rollbackOnError caller.state stopped

/-- The assumption that a call with code `code` runs as a specification of it says, up to gas.

The specification holds of a covering message, with at least the gas of the message.

The frame that ends the message is a stopped frame of the specification, but for its gas.

It may also carry another message, with the current target of that stopped frame. -/
def RunsAsUpToGas (code : ByteArray) (G : Message fork → TransactionState → Substate → Prop)
    (Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop)
    (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  -- The premises are those of the assumption that fixes the gas of the frame.
  message.code = code → message.target.isSome →
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
    precompileAddress fork message = none →
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    G message caller.state caller.substate.child →
    -- The specification holds of a message that differs at most in its gas and its reservoir.
    ∃ message' stopped, MessageCovers message message' ∧
      Q message' caller.state caller.substate.child stopped ∧
      -- After the rollback of a failure, the frame is the stopped one with its own gas and message.
      child = rollbackOnError caller.state
        { stopped with gas := child.gas, message := child.message } ∧
      -- The caller reads the current target of that message.
      child.message.currentTarget = stopped.message.currentTarget ∧
      -- The frame holds at least the gas of the stopped frame, up to the gas of the message.
      min stopped.gas message.gas ≤ child.gas

/-- A frame that ends a message as a specification says ends it so up to gas. -/
theorem RunsAs.upToGas {code : ByteArray} {G : Message fork → TransactionState → Substate → Prop}
    {Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop}
    {caller : Evm fork Nat} {message : Message fork} {child : Evm fork Nat}
    (h : RunsAs code G Q caller message child) : RunsAsUpToGas code G Q caller message child := by
  intro hcode htarget noValue noPrecompile plain hg
  obtain ⟨stopped, hq, rfl⟩ := h hcode htarget noValue noPrecompile plain hg
  refine ⟨message, stopped, ⟨Nat.le_refl _, rfl⟩, hq, ?_, ?_, ?_⟩ <;> unfold rollbackOnError <;>
    split <;> simp only [GasMeter.rollback, ite_self, Nat.min_le_left]

/-- A runner that meets the assumption of a specification meets it up to gas. -/
theorem Meets.upToGas {code : ByteArray} {G : Message fork → TransactionState → Substate → Prop}
    {Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop} {bound : Nat}
    {runChild : MessageRunner fork Nat bound} (h : Meets (RunsAs code G Q) runChild) :
    Meets (RunsAsUpToGas code G Q) runChild :=
  ⟨fun caller message lt child ran => (h.ok caller message lt child ran).upToGas, h.aborts⟩

/-- The runner of the interpreter meets the assumption of a specification of the callee code. -/
theorem meets_of_specUnder {code : ByteArray}
    -- The condition on a message and its start, and the postcondition of its stopped frame.
    {G : Message fork → TransactionState → Substate → Prop}
    {Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop}
    -- The assumption on the frames that end the messages that the callee may send.
    {A : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- A triple under `A` holds of every message with that code and `G`, from the frame it starts.
    (hspec : ∀ message state substate, message.code = code → G message state substate →
      SpecUnder fork A
        -- The frame starts from the state of the caller, which before Paris has its target touched.
        (At code message 0 [] .empty message.gas (startState fork message state) substate
          .empty)
        (Q message state substate))
    -- The runner of the interpreter must meet `A` for every bound on the gas of messages.
    (meets : ∀ bound, Meets A (processRunner fork bound))
    -- The bound on the gas of messages.
    (bound : Nat) :
    -- The runner meets the assumption on calls of that code, and fails only with errors that abort.
    Meets (RunsAs code G Q) (processRunner fork bound) := by
  refine ⟨fun caller message _ child ran hcode htarget noValue noPrecompile plain hg => ?_,
    (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  rcases (hspec message caller.state caller.substate.child hcode hg).runFrame
      (meets message.gas) (at_startFrame hcode _ _) (Nat.le_refl _) with
    ⟨stopped, hrun, hq⟩ | ⟨e, hrun, -⟩
  · have h := processMessage_map_val (state := caller.state) noValue plain noPrecompile hrun
    rw [ran] at h
    exact ⟨stopped, hq, Except.ok.inj h⟩
  · have h := processMessage_map_val (state := caller.state) noValue plain noPrecompile hrun
    rw [ran] at h
    cases h

/-- The runner of the interpreter meets the assumption of a specification with no message. -/
theorem meets_of_spec {code : ByteArray}
    -- The condition on a message and its start, and the postcondition of its stopped frame.
    {G : Message fork → TransactionState → Substate → Prop}
    {Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop}
    -- A specification that sends no message holds of each message with that code and `G`.
    (hspec : ∀ message state substate, message.code = code → G message state substate →
      Spec fork
        (At code message 0 [] .empty message.gas (startState fork message state) substate .empty)
        (Q message state substate))
    -- The bound on the gas of messages.
    (bound : Nat) :
    -- The runner meets the assumption on calls of that code, and fails only with errors that abort.
    Meets (RunsAs code G Q) (processRunner fork bound) :=
  meets_of_specUnder (A := fun _ _ _ => True)
    (fun message state substate hcode hg =>
      SpecUnder.of_spec (hspec message state substate hcode hg))
    (meets_process fork) bound

/-- The assumption that a call with value to no code moves the value and ends with no error.

The message has no code, a target, no precompile and no protocol verifier.

It moves a value that is not 0.

The frame that ends it has the state that the move of the value gives, from the start state. -/
def PaidNoCode (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  message.code = .empty → message.target.isSome → precompileAddress fork message = none →
    -- From Hegotá, the code address is no protocol verifier, which halts, by EIP-8141.
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    message.shouldTransferValue = true ∧ message.value ≠ 0 →
    ∃ movedState, (startState fork message caller.state).moveEther fork message.caller
        message.currentTarget message.value = .ok movedState ∧
      child.error = none ∧ child.state = movedState

/-- The runner of the interpreter meets the assumption on calls with value to no code.

That holds for every bound. -/
theorem meets_paidNoCode (bound : Nat) :
    Meets (PaidNoCode (fork := fork)) (processRunner fork bound) := by
  refine ⟨fun caller message _ child ran hcode htarget noPrecompile plain transfers => ?_,
    (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  obtain ⟨movedState, moved⟩ := moveEther_of_processMessage_eq_ok transfers ran
  exact ⟨movedState, moved, processMessage_empty_value hcode transfers moved plain noPrecompile ran⟩

end EthLib.Execution.Evm.Logic
