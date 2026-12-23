module

public import EthLib.Execution.Proofs.Evm.Call.CounterMeterSteps
public import EthLib.Execution.Proofs.Evm.Call.MessageCall

/-!
# Proofs: up to BPO5, the state gas meter runs a message as one counter does

The state gas meter of [EIP-8037][eip8037] that starts with no reservoir holds only execution gas.

Up to BPO5, nothing in a message charges or refills state gas, so it runs as one counter.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- An ended frame of one counter with a bound on its gas, converted with the same bound. -/
private def convertEnded {bound : Nat}
    (ended : { e : Evm fork Nat // GasMeter.gasHeld e.gas ≤ bound }) :
    { e : Evm fork StateGasMeter // GasMeter.gasHeld e.gas ≤ bound } :=
  ⟨ended.val.toStateGasMeter, by cases ended; exact ‹_›⟩

/-! ## The loop of a frame -/

/-- Up to BPO5, the loop of a converted frame is the converted loop of the frame. -/
theorem runFrame_toStateGasMeter
    -- The fork is at most BPO5, and the bound on the gas of the frames.
    (h : fork < .glamsterdam) {bound : Nat}
    -- The runners of messages under the state gas meter and under one counter.
    {runState : MessageRunner fork StateGasMeter bound} {runNat : MessageRunner fork Nat bound}
    -- The runners agree on messages with no reservoir from converted callers.
    (runs : ∀ caller (message : Message fork) (lt : message.gas < bound),
      message.reservoir = 0 →
      runState caller.toStateGasMeter message lt =
        (fun ended => ⟨ended.val.toStateGasMeter, ended.property⟩) <$> runNat caller message lt)
    (e : Evm fork Nat)
    -- The frame holds no more than the bound.
    (within : GasMeter.gasHeld e.gas ≤ bound) :
    -- The loop on the converted frame is the converted loop on the frame.
    runFrame (step fork) (step_decreases fork) bound runState e.toStateGasMeter
        (by cases e; exact within) =
      Evm.toStateGasMeter <$> runFrame (step fork) (step_decreases fork) bound runNat e within := by
  induction hm : measure e using Nat.strongRecOn generalizing e with
  | _ k ih =>
  subst hm
  by_cases running : e.running = true
  · have running' : e.toStateGasMeter.running = true := by
      rw [Evm.running_toStateGasMeter]; exact running
    cases hs : step fork e with
    | error err =>
      have hS := step_toStateGasMeter_of_eq_error h hs
      by_cases aborts : err.aborts = true
      · rw [runFrame_of_step_eq_abort running' hS aborts,
          runFrame_of_step_eq_abort running hs aborts]
        rfl
      · have halts : err.aborts = false := by simpa using aborts
        rw [runFrame_of_step_eq_error running' hS halts, runFrame_of_step_eq_error running hs halts,
          Base.map_ok, exceptionalHalt_toStateGasMeter]
    | ok result =>
      cases result with
      | next after =>
        have hS := step_toStateGasMeter_of_eq_next h hs
        have lower : measure after < measure e := step_decreases fork running hs
        rw [runFrame_of_step_eq_next running' hS, runFrame_of_step_eq_next running hs]
        exact ih _ lower after _ rfl
      | child caller message resume =>
        obtain ⟨resume', hS, reservoir, resumes⟩ := step_toStateGasMeter_of_eq_child h hs
        have dec := step_decreases fork running hs
        have lt : message.gas < bound := Nat.lt_of_lt_of_le dec.1 within
        cases hc : runNat caller message lt with
        | error err =>
          rw [runFrame_of_runChild_eq_error running' hS lt
              (by rw [runs caller message lt reservoir, hc]; rfl),
            runFrame_of_runChild_eq_error running hs lt hc]
          rfl
        | ok child =>
          have hcS : runState caller.toStateGasMeter message lt = .ok (convertEnded child) := by
            rw [runs caller message lt reservoir, hc]; rfl
          cases hr : resume child.1 with
          | error err =>
            have hrS : resume' (convertEnded child).1 = .error err := by
              simp only [convertEnded, resumes, hr]; rfl
            by_cases aborts : err.aborts = true
            · rw [runFrame_of_step_eq_child_abort running' hS lt hcS hrS aborts,
                runFrame_of_step_eq_child_abort running hs lt hc hr aborts]
              rfl
            · have halts : err.aborts = false := by simpa using aborts
              rw [runFrame_of_step_eq_child_error running' hS lt hcS hrS halts,
                runFrame_of_step_eq_child_error running hs lt hc hr halts, Base.map_ok,
                exceptionalHalt_toStateGasMeter]
          | ok after =>
            have hrS : resume' (convertEnded child).1 = .ok after.toStateGasMeter := by
              simp only [convertEnded, resumes, hr]; rfl
            have lower : measure after < measure e := dec.2 child.1 after child.2 hr
            rw [runFrame_of_step_eq_child running' hS lt hcS hrS,
              runFrame_of_step_eq_child running hs lt hc hr]
            exact ih _ lower after _ rfl
  · have stopped : e.running = false := by simpa using running
    have stopped' : e.toStateGasMeter.running = false := by
      rw [Evm.running_toStateGasMeter]; exact stopped
    rw [runFrame_of_running_eq_false stopped', runFrame_of_running_eq_false stopped]
    rfl

/-! ## A message and a creation -/

/-- The end of a message commutes with the conversion: a revert has no spill to credit back. -/
theorem rollbackOnError_toStateGasMeter (state : TransactionState) (e : Evm fork Nat) :
    rollbackOnError state e.toStateGasMeter = (rollbackOnError state e).toStateGasMeter := by
  unfold rollbackOnError
  simp only [Evm.error_toStateGasMeter, Evm.state_toStateGasMeter, Evm.gas_toStateGasMeter,
    StateGasMeter.rollback_start_zero]
  split
  · split <;> cases e <;> rfl
  · rfl

/-- Before Hegotá, a precompile commutes with the conversion of the frame. -/
theorem runPrecompile_toStateGasMeter (h : fork < .hegota) (address : Nat)
    (e : Evm fork Nat) :
    runPrecompile fork address e.toStateGasMeter =
      (runPrecompile fork address e).map (Option.map Evm.toStateGasMeter) := by
  -- Before Hegotá, ECRECOVER checks no code of the account that signed.
  have early : ¬fork ≥ .hegota := fun late => absurd (Nat.lt_of_le_of_lt late h) (by decide)
  unfold runPrecompile
  simp only [Evm.message_toStateGasMeter, Evm.gas_toStateGasMeter,
    StateGasMeter.gasLeft_start_zero, GasMeter.gasLeft_nat, StateGasMeter.charge_start_zero,
    early, false_and, ↓reduceIte]
  split
  · rfl
  · simp [exceptionalHalt_toStateGasMeter, Except.map]
  · cases GasMeter.charge e.gas _ <;>
      simp [Base.map_ok, Base.map_error, exceptionalHalt_toStateGasMeter, Except.map]
    cases e
    rfl

/-- The start frame with the state gas meter of a counter is the converted start frame. -/
theorem startFrame_start_zero (message : Message fork) (state : TransactionState)
    (substate : Substate) (gas : Nat) :
    startFrame message state substate (StateGasMeter.start gas 0) =
      (startFrame message state substate gas).toStateGasMeter := rfl

/-- Up to BPO5, a message ends alike on both meters when the messages with less gas do. -/
private theorem processMessage_toStateGasMeter_of (h : fork < .glamsterdam)
    -- The message, the state and substate it starts from, and the counter.
    (message : Message fork) (state : TransactionState) (substate : Substate) (gas : Nat)
    -- The counter holds no more than the message gas.
    (held : GasMeter.gasHeld gas ≤ message.gas)
    -- The messages with less gas end alike, from any proof of the bound.
    (calls : ∀ m : Message fork, m.gas < message.gas → ∀ state substate (gas : Nat) held
      (meter : StateGasMeter) heldMeter, meter = StateGasMeter.start gas 0 →
      processMessage fork m state substate meter heldMeter =
        convertEnded <$> processMessage fork m state substate gas held)
    -- The creations with less gas end alike, from any proof of the bound.
    (creates : ∀ m : Message fork, m.gas < message.gas → ∀ state substate (gas : Nat) held
      (meter : StateGasMeter) heldMeter, meter = StateGasMeter.start gas 0 →
      processCreateMessage fork m state substate meter heldMeter =
        convertEnded <$> processCreateMessage fork m state substate gas held) :
    -- The message from the state gas meter of the counter ends as from the counter, converted.
    processMessage fork message state substate (StateGasMeter.start gas 0) held =
      convertEnded <$> processMessage fork message state substate gas held := by
  -- Up to BPO5, no address is a protocol verifier.
  have verifier : message.codeAddress.filter (isProtocolVerifier fork) = none := by
    have early : ¬fork ≥ .hegota := fun late => absurd (Nat.lt_of_le_of_lt late h) (by decide)
    cases message.codeAddress <;> simp [isProtocolVerifier, early]
  rw [processMessage_unfold fork message state substate (StateGasMeter.start gas 0) held,
    processMessage_unfold]
  simp only [verifier]
  -- The rollback commutes with the conversion, so the runs before it must agree.
  have rollback : ∀ {xS : Except EvmError
        { e : Evm fork StateGasMeter // GasMeter.gasHeld e.gas ≤ message.gas }}
      {xN : Except EvmError { e : Evm fork Nat // GasMeter.gasHeld e.gas ≤ message.gas }},
      xS = convertEnded <$> xN →
      Except.map (fun ended => ⟨rollbackOnError state ended.val,
          Nat.le_trans gasHeld_rollbackOnError_le ended.property⟩) xS =
        convertEnded <$> Except.map (fun ended => ⟨rollbackOnError state ended.val,
          Nat.le_trans gasHeld_rollbackOnError_le ended.property⟩) xN := by
    intro xS xN hx
    subst hx
    cases xN with
    | error => rfl
    | ok a => exact congrArg Except.ok (Subtype.ext (rollbackOnError_toStateGasMeter _ _))
  refine rollback ?_
  simp only [startFrame_start_zero]
  generalize startState fork message state = start
  generalize (if message.shouldTransferValue = true ∧ message.value ≠ 0 then
    ({ substate with logs := _, simulatedLogs := _ } : Substate) else substate) = sub
  by_cases transfers : message.shouldTransferValue = true ∧ message.value ≠ 0
  all_goals first
    | (obtain ⟨transfers, nonzero⟩ := transfers
       simp only [transfers, nonzero, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
       rw [map_bind]
       refine bind_congr fun moved => ?_)
    | (simp only [transfers, ↓reduceIte, Base.pure_eq_ok, Base.ok_bind]
       generalize start = moved)
  all_goals
    cases hpa : precompileAddress fork message with
    | some address =>
      dsimp only
      cases hdp : message.disablePrecompiles
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpre := runPrecompile_toStateGasMeter (Nat.lt_trans h (by decide)) address
          (startFrame message moved sub gas)
        split <;> rename_i hS <;> split <;> rename_i hN <;>
          (have hS' : runPrecompile fork address
            (startFrame message moved sub gas).toStateGasMeter = _ := hS) <;>
          (have hN' : runPrecompile fork address (startFrame message moved sub gas) = _ := hN) <;>
          rw [hS', hN'] at hpre <;>
          simp only [Except.map, Except.ok.injEq, Except.error.injEq, Option.map_some,
            Option.map_none, Option.some.injEq, reduceCtorEq] at hpre
        all_goals first
          | (subst hpre; rfl)
          | rfl
      · simp only [↓reduceIte]
        rfl
    | none =>
      dsimp only
      have hrun := runFrame_toStateGasMeter (fork := fork) h (bound := message.gas)
        (runState := fun caller child _ =>
          match child.target with
          | some _ => processMessage fork child caller.state caller.substate.child
          | none => processCreateMessage fork child caller.state caller.substate.child)
        (runNat := fun caller child _ =>
          match child.target with
          | some _ => processMessage fork child caller.state caller.substate.child
          | none => processCreateMessage fork child caller.state caller.substate.child)
        (fun caller m lt reservoir => by
          split
          · exact calls m lt _ _ _ _ _ _ (by rw [reservoir]; rfl)
          · exact creates m lt _ _ _ _ _ _ (by rw [reservoir]; rfl))
        (startFrame message moved sub gas) held
      split <;> rename_i hS <;> split <;> rename_i hN <;>
        (have hS' : runFrame (step fork) (step_decreases fork) message.gas
          (fun caller child _ =>
            match child.target with
            | some _ => processMessage fork child caller.state caller.substate.child
            | none => processCreateMessage fork child caller.state caller.substate.child)
          (startFrame message moved sub gas).toStateGasMeter
          (by exact held) = _ := hS) <;>
        (have hN' : runFrame (step fork) (step_decreases fork) message.gas
          (fun caller child _ =>
            match child.target with
            | some _ => processMessage fork child caller.state caller.substate.child
            | none => processCreateMessage fork child caller.state caller.substate.child)
          (startFrame message moved sub gas) held = _ := hN) <;>
        rw [hS', hN'] at hrun <;>
        simp only [Base.map_ok, Base.map_error, Except.ok.injEq, Except.error.injEq,
          reduceCtorEq] at hrun
      · subst hrun; rfl
      · subst hrun; rfl

/-- Up to BPO5, the deposit of code commutes with the conversion: no state gas is paid. -/
theorem depositCode_toStateGasMeter (h : fork < .glamsterdam) (snapshot : TransactionState)
    (e : Evm fork Nat) :
    depositCode fork snapshot e.toStateGasMeter =
      Evm.toStateGasMeter <$> depositCode fork snapshot e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  have early : ¬fork ≥ .hegota := fun late => absurd (Nat.lt_of_le_of_lt late h) (by decide)
  unfold depositCode chargeCodeDeposit pendingIndicator
  simp only [pre, early, false_and, ↓reduceIte, Evm.error_toStateGasMeter,
    Evm.output_toStateGasMeter, Evm.gas_toStateGasMeter, Evm.state_toStateGasMeter,
    Evm.message_toStateGasMeter, StateGasMeter.charge_start_zero, StateGasMeter.exhaust_start_zero]
  cases GasMeter.charge e.gas (e.output.size * GasCosts.CODE_DEPOSIT_PER_BYTE) <;>
    simp only [Base.map_ok, Base.map_error] <;> to_state_gas_meter_step

/-- Up to BPO5, a creation ends alike on both meters when its message does. -/
private theorem processCreateMessage_toStateGasMeter_of (h : fork < .glamsterdam)
    -- The message, the state and substate it starts from, and the counter.
    (message : Message fork) (state : TransactionState) (substate : Substate) (gas : Nat)
    -- The counter holds no more than the message gas.
    (held : GasMeter.gasHeld gas ≤ message.gas)
    -- The message ends alike from every prepared state.
    (runs : ∀ prepared, processMessage fork message prepared substate (StateGasMeter.start gas 0)
        held = convertEnded <$> processMessage fork message prepared substate gas held) :
    -- The creation from the state gas meter of the counter ends as from the counter, converted.
    processCreateMessage fork message state substate (StateGasMeter.start gas 0) held =
      convertEnded <$> processCreateMessage fork message state substate gas held := by
  rw [processCreateMessage_unfold fork message state substate (StateGasMeter.start gas 0) held,
    processCreateMessage_unfold]
  cases prepareCreation fork state message.currentTarget with
  | error => rfl
  | ok prepared =>
    simp only [Base.ok_bind, runs]
    cases processMessage fork message prepared substate gas held with
    | error => rfl
    | ok ended =>
      obtain ⟨ended, used⟩ := ended
      simp only [Base.map_ok, Base.ok_bind, convertEnded]
      have deposit := depositCode_toStateGasMeter h state ended
      split <;> rename_i hS <;> split <;> rename_i hN <;>
        (have hS' : depositCode fork state ended.toStateGasMeter = _ := hS) <;>
        (have hN' : depositCode fork state ended = _ := hN) <;>
        rw [hS', hN'] at deposit <;>
        simp only [Base.map_ok, Base.map_error, Except.ok.injEq, Except.error.injEq,
          reduceCtorEq] at deposit
      · subst deposit; rfl
      · subst deposit; rfl

/-- Up to BPO5, a message or a creation with `bound` gas ends alike on both meters. -/
private theorem messages_toStateGasMeter (h : fork < .glamsterdam) (bound : Nat) :
    -- Take any message with `bound` gas.
    ∀ message : Message fork, message.gas = bound →
      -- The message ends alike, from any proof of the bound.
      (∀ state substate (gas : Nat) held (meter : StateGasMeter) heldMeter,
        meter = StateGasMeter.start gas 0 →
        processMessage fork message state substate meter heldMeter =
          convertEnded <$> processMessage fork message state substate gas held) ∧
      -- The creation ends alike, from any proof of the bound.
      (∀ state substate (gas : Nat) held (meter : StateGasMeter) heldMeter,
        meter = StateGasMeter.start gas 0 →
        processCreateMessage fork message state substate meter heldMeter =
          convertEnded <$> processCreateMessage fork message state substate gas held) := by
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro message hg
    subst hg
    have calls := fun m (lt : m.gas < message.gas) => (ih m.gas lt m rfl).1
    have creates := fun m (lt : m.gas < message.gas) => (ih m.gas lt m rfl).2
    have runs : ∀ state substate (gas : Nat) held (meter : StateGasMeter) heldMeter,
        meter = StateGasMeter.start gas 0 →
        processMessage fork message state substate meter heldMeter =
          convertEnded <$> processMessage fork message state substate gas held := by
      intro state substate gas held meter heldMeter hmeter
      subst hmeter
      exact processMessage_toStateGasMeter_of h message state substate gas held calls creates
    refine ⟨runs, ?_⟩
    intro state substate gas held meter heldMeter hmeter
    subst hmeter
    exact processCreateMessage_toStateGasMeter_of h message state substate gas held
      (fun prepared => runs prepared substate gas held _ _ rfl)

/-- Up to BPO5, a message under the state gas meter ends as it ends under one counter.

The state gas meter starts with the gas `gas` of the counter and no reservoir. -/
theorem processMessage_stateGasMeter_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    -- The message, the state and substate it starts from, and the counter.
    (message : Message fork) (state : TransactionState) (substate : Substate) (gas : Nat)
    -- The counter holds at most the gas of the message.
    (held : GasMeter.gasHeld gas ≤ message.gas) :
    -- The run under the state gas meter is the run under the counter, its last frame converted.
    processMessage fork message state substate (StateGasMeter.start gas 0) held =
      (fun ended => ⟨ended.val.toStateGasMeter, ended.property⟩) <$>
        processMessage fork message state substate gas held :=
  (messages_toStateGasMeter hfork message.gas message rfl).1 state substate gas held _ _ rfl

/-- Up to BPO5, a creation under the state gas meter ends as it ends under one counter.

The state gas meter starts with the gas `gas` of the counter and no reservoir. -/
theorem processCreateMessage_stateGasMeter_of_lt_glamsterdam (hfork : fork < .glamsterdam)
    -- The message, the state and substate it starts from, and the counter.
    (message : Message fork) (state : TransactionState) (substate : Substate) (gas : Nat)
    -- The counter holds at most the gas of the message.
    (held : GasMeter.gasHeld gas ≤ message.gas) :
    -- The run under the state gas meter is the run under the counter, its last frame converted.
    processCreateMessage fork message state substate (StateGasMeter.start gas 0) held =
      (fun ended => ⟨ended.val.toStateGasMeter, ended.property⟩) <$>
        processCreateMessage fork message state substate gas held :=
  (messages_toStateGasMeter hfork message.gas message rfl).2 state substate gas held _ _ rfl

end EthLib.Execution.Evm
