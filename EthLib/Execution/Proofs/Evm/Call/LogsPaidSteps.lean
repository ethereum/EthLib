module

public import EthLib.Execution.Proofs.Evm.Call.LogWeight
public import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
public import EthLib.Execution.Proofs.Evm.Call.Run
public import EthLib.Execution.Proofs.Evm.Call.StaticStep

/-!
# Proofs: no step raises the potential of logs and gas of its frame

The potential of a frame is a factor times a weight of its logs, plus the gas it holds.

No step raises the potential of its frame.

The caller that resumes after a call or a creation has at most its potential before.

That needs the child to end with at most its gas, plus its allowance.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Four times the weight of the logs of a frame, plus the gas it holds. -/
def logsPotential (evm : Evm fork Meter) : Nat :=
  4 * logsWeight evm.substate.logs.toList + GasMeter.gasHeld evm.gas

/-- The factor of a price times the weight of the logs of a frame, plus the gas it holds. -/
def LogPrice.potential (p : LogPrice) (evm : Evm fork Meter) : Nat :=
  p.factor * p.weightOf evm.substate.logs.toList + GasMeter.gasHeld evm.gas

/-! ## The logs that a step keeps -/

omit [GasMeter Meter] in
/-- A step that keeps the context keeps the logs. -/
theorem SameContext.logs {a b : Evm fork Meter} (h : SameContext a b) :
    b.substate.logs = a.substate.logs := by
  rw [h.substate]

omit [GasMeter Meter] in
/-- An access to an address keeps the logs. -/
theorem logs_accessAddress (evm : Evm fork Meter) (address : Address) :
    (accessAddress evm address).2.substate.logs = evm.substate.logs := by
  unfold accessAddress
  split <;> rfl

omit [GasMeter Meter] in
/-- An access to a slot keeps the logs. -/
theorem logs_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    (accessStorageKey evm address key).2.substate.logs = evm.substate.logs := by
  unfold accessStorageKey
  split <;> rfl

/-- BALANCE keeps the logs. -/
theorem logs_balanceStep {evm after : Evm fork Meter} (h : balanceStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have ha := logs_accessAddress e1 (toAddressMasked w)
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (pushWord_sameContext h4).logs.trans
    ((chargeGas_sameContext h3).logs.trans (ha.trans (popWord_sameContext h1).logs))

/-- EXTCODESIZE keeps the logs. -/
theorem logs_extcodesizeStep {evm after : Evm fork Meter} (h : extcodesizeStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have ha := logs_accessAddress e1 (toAddressMasked w)
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (pushWord_sameContext h5).logs.trans
    ((chargeGas_sameContext h3).logs.trans (ha.trans (popWord_sameContext h1).logs))

/-- EXTCODECOPY keeps the logs. -/
theorem logs_extcodecopyStep {evm after : Evm fork Meter} (h : extcodecopyStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  have ha := logs_accessAddress e4 (toAddressMasked w)
  obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (chargeGasAndMemory_sameContext h6).logs.trans (ha.trans
    ((popWord_sameContext h4).logs.trans ((popWord_sameContext h3).logs.trans
      ((popWord_sameContext h2).logs.trans (popWord_sameContext h1).logs))))

/-- EXTCODEHASH keeps the logs. -/
theorem logs_extcodehashStep {evm after : Evm fork Meter} (h : extcodehashStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have ha := logs_accessAddress e1 (toAddressMasked w)
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (pushWord_sameContext h4).logs.trans
    ((chargeGas_sameContext h3).logs.trans (ha.trans (popWord_sameContext h1).logs))

/-- Each instruction that reads another account keeps the logs. -/
theorem logs_accountStep {op : Op} {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.substate.logs = evm.substate.logs := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  case balance => subst hstep; exact logs_balanceStep h
  case extcodesize => subst hstep; exact logs_extcodesizeStep h
  case extcodecopy => subst hstep; exact logs_extcodecopyStep h
  case selfbalance =>
    split at hstep
    · cases hstep
      exact (readFrame_sameContext h).logs
    · cases hstep
  case extcodehash =>
    split at hstep
    · cases hstep; exact logs_extcodehashStep h
    · cases hstep

/-- SLOAD keeps the logs. -/
theorem logs_sloadStep {evm after : Evm fork Meter} (h : sloadStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  have ha := logs_accessStorageKey e1 e1.message.currentTarget (U256.toBeBytes w)
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (pushWord_sameContext h4).logs.trans
    ((chargeGas_sameContext h3).logs.trans (ha.trans (popWord_sameContext h1).logs))

/-- SSTORE keeps the logs. -/
theorem logs_sstoreStep {evm after : Evm fork Meter} (h : sstoreStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨-, k, _, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h2).logs.trans (popWord_sameContext h1).logs
  have ha := logs_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)
  rcases h with ⟨e4, e5, -, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · -- From Hegotá, the charge of state gas also records the slot that paid it.
    obtain ⟨mid, _, hc, rfl⟩ := chargeSlotStateGas_eq_ok h5
    have m4 : e4.substate.logs = evm.substate.logs := by
      rw [(chargeGas_sameContext h4).logs, logs_refillSlotStateGas]
      exact ha.trans c2
    exact (chargeStateGas_sameContext hc).logs.trans m4
  · exact ha.trans c2

/-- Each instruction that uses storage keeps the logs. -/
theorem logs_storageStep {op : Op} {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.substate.logs = evm.substate.logs := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep
  case sload => subst hstep; exact logs_sloadStep h
  case sstore => subst hstep; exact logs_sstoreStep h

/-- TSTORE keeps the logs. -/
theorem logs_tstoreStep {evm after : Evm fork Meter} (h : tstoreStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    exact (chargeGas_sameContext h3).logs.trans
      ((popWord_sameContext h2).logs.trans (popWord_sameContext h1).logs)

/-- VOUCH keeps the logs. -/
theorem logs_vouchStep {evm after : Evm fork Meter} (h : vouchStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    exact (chargeGas_sameContext h3).logs.trans
      ((popWord_sameContext h2).logs.trans (popWord_sameContext h1).logs)

/-- Each instruction of transient or vouch storage keeps the logs. -/
theorem logs_transientStorageStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.substate.logs = evm.substate.logs := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep
  · exact (tloadStep_sameContext h).logs
  · exact logs_tstoreStep h
  · exact logs_vouchStep h

/-- RETURN and REVERT keep the logs. -/
theorem logs_returnOpStep {op : Op} {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.substate.logs = evm.substate.logs := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  case «return» => subst hstep; exact (returnStep_sameContext h).logs
  case revert =>
    split at hstep
    · cases hstep; exact (revertStep_sameContext h).logs
    · cases hstep

/-! ## The potential after an instruction -/

namespace LogPrice

variable (p : LogPrice)

/-- A frame with the logs of another and no more gas has no more potential. -/
theorem potential_le_of_logs {a b : Evm fork Meter} (logs : b.substate.logs = a.substate.logs)
    (gas : GasMeter.gasHeld b.gas ≤ GasMeter.gasHeld a.gas) :
    p.potential b ≤ p.potential a := by
  unfold potential
  rw [logs]
  omega

/-- LOGn pays at least the factor times the weight of its log, so it raises no potential. -/
private theorem potential_logStep [LawfulGasMeter Meter] {n : Nat} {evm after : Evm fork Meter}
    (h : logStep n evm = .ok after) : p.potential after ≤ p.potential evm := by
  obtain ⟨⟨st, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨sz, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨topics, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨hlen, c3⟩ := popTopics_eq_ok h3
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans c3).trans
    (chargeGasAndMemory_sameContext h4)
  have paid := ((((popWord_pays h1).trans (popWord_pays h2)).trans (popTopics_pays h3)).trans
    (chargeGasAndMemory_pays h4)).gasHeld
  have hd := size_memoryReadBytes_le e4.memory st.toNat sz.toNat
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    have hp := p.logPaid
      { address := e4.message.currentTarget
        topics
        data := memoryReadBytes e4.memory st.toNat sz.toNat }
    simp only [potential, advance, Array.toList_push, weightOf_concat, c.logs, Nat.mul_add]
    simp only [logCost, OPCODE_LOG_BASE, OPCODE_LOG_DATA_PER_BYTE, OPCODE_LOG_TOPIC] at paid hp
    rw [hlen] at hp
    omega

/-- A move of ether adds at most the allowance of one transfer log, and only to another account.

The allowance covers the factor times the weight of a transfer log. -/
theorem weightOf_pushTransferLog (logs : Array Blocks.Log) (sender recipient : Address)
    (amount : U256) :
    p.factor * p.weightOf (pushTransferLog fork logs sender recipient amount).toList ≤
      p.factor * p.weightOf logs.toList +
        if amount ≠ 0 ∧ sender ≠ recipient then p.allowance fork else 0 := by
  unfold pushTransferLog
  split
  · rename_i hc
    rw [Array.toList_push, weightOf_concat, Nat.mul_add]
    have := p.factor_mul_weight_transferLog_le hc.1 sender recipient amount
    split
    · omega
    · exact absurd hc.2 ‹_›
  · omega

/-- SELFDESTRUCT pays at least the allowance of one transfer log. -/
private theorem allowance_le_selfdestructCost (cold createsAccount : Bool) :
    p.allowance fork ≤ selfdestructCost fork cold createsAccount := by
  have hle := p.transfer_le
  unfold allowance
  split
  · rename_i hg
    have ht : fork ≥ .tangerineWhistle := Nat.le_trans (by decide) hg
    simp only [selfdestructCost, gasSchedule, ht, ↓reduceIte]
    omega
  · omega

/-- SELFDESTRUCT pays for its transfer log, so it raises no potential. -/
private theorem potential_selfdestructStep [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : p.potential after ≤ p.potential evm := by
  unfold selfdestructStep at h
  by_cases hframe : evm.message.txEnv.frame.isSome = true
  · -- In a frame transaction, SELFDESTRUCT reverts with no output.
    simp only [hframe, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact potential_le_of_logs p rfl (Nat.le_refl _)
  simp only [hframe, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  have ha := logs_accessAddress e1 (toAddressMasked w)
  have pa := accessAddress_pays e1 (toAddressMasked w)
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨cold, e2⟩
  rw [hacc] at ha pa
  simp only [hacc] at h
  have l2 := ha.trans (popWord_sameContext h1).logs
  have p2 := (popWord_pays h1).trans pa
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    have paid := ((p2.trans (recordAccountRead_pays _ _)).trans (chargeGas_pays h3)).trans
      (chargeStateGas_pays h4)
    have g := paid.gasHeld
    have l4 : e4.substate.logs = evm.substate.logs :=
      (chargeStateGas_sameContext h4).logs.trans ((chargeGas_sameContext h3).logs.trans l2)
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    -- From Glamsterdam, SELFDESTRUCT may add a transfer log.
    have hw := p.weightOf_pushTransferLog (fork := fork) e4.substate.logs
      e4.message.currentTarget (toAddressMasked w)
      (e4.state.getAccount e4.message.currentTarget).balance
    -- Its price of at least 5000 covers that log.
    have hc := p.allowance_le_selfdestructCost (fork := fork) cold
      (selfdestructCreatesAccount fork (recordAccountRead e2 (toAddressMasked w)).state
        (recordAccountRead e2 (toAddressMasked w)).message.currentTarget (toAddressMasked w))
    have l4' : p.factor * p.weightOf e4.substate.logs.toList =
        p.factor * p.weightOf evm.substate.logs.toList := by
      rw [l4]
    unfold potential
    dsimp only
    split at hw <;> omega
  · exact p.potential_le_of_logs l2 (by
      simp only [id, exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
      exact Nat.zero_le _)

/-- APPROVE keeps the logs, whether it approves or reverts. -/
theorem logs_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact c.logs
  split at h
  · cases h
    exact c.logs
  split at h
  · cases h
    exact c.logs
  · cases h
  · cases h
  · obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (chargeStateGas_sameContext h5).logs.trans c.logs

/-- Each instruction of a frame transaction keeps the logs. -/
theorem logs_frameStep {op : Op} {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : frameStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.substate.logs = evm.substate.logs := by
  by_cases hop : op = .approve
  · subst hop
    unfold frameStep at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact logs_approveStep h
    · cases hf
  · exact (frameStep_sameContext hf hop h).logs

/-- SETSELFDELEGATE keeps the logs: it writes only the state. -/
theorem logs_setselfdelegateStep {evm after : Evm fork Meter}
    (h : setselfdelegateStep fork evm = .ok after) : after.substate.logs = evm.substate.logs := by
  obtain ⟨-, word, e1, e2, code, e3, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  exact (chargeGas_sameContext h3).logs.trans
    ((chargeGas_sameContext h2).logs.trans (popWord_sameContext h1).logs)

/-- Each instruction that gives the next frame raises no potential of a running frame. -/
theorem potential_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after)
    (running : evm.running = true) : p.potential after ≤ p.potential evm := by
  -- Every step but LOG and SELFDESTRUCT keeps the logs, and holds no more gas than before.
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (stackOnlyStep_sameContext hf h).logs
      (gasHeld_le_of_measure_lt (stackOnlyStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (controlFlowStep_sameContext hf h).logs
      (gasHeld_le_of_measure_lt (controlFlowStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (memoryDataStep_sameContext hf h).logs
      (gasHeld_le_of_measure_lt (memoryDataStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (logs_returnOpStep hf h)
      (gasHeld_le_of_measure_lt (returnOpStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (environmentStep_sameContext hf h).logs
      (gasHeld_le_of_measure_lt (environmentStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (logs_accountStep hf h)
      (gasHeld_le_of_measure_lt (accountStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (logs_storageStep hf h)
      (gasHeld_le_of_measure_lt (storageStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hrun
  · exact p.potential_le_of_logs (logs_transientStorageStep hf h)
      (gasHeld_le_of_measure_lt (transientStorageStep_measure_lt hf h running))
  rcases orElse_eq_some hrun with hf | hf
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    -- A LOG step adds a log and pays at least the factor times its weight.
    exact p.potential_logStep h
  rcases orElse_eq_some hf with hf | hf
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact p.potential_selfdestructStep h
  rcases orElse_eq_some hf with hf | hf
  · exact p.potential_le_of_logs (logs_frameStep hf h)
      (gasHeld_le_of_measure_lt (frameStep_measure_lt hf h running))
  · -- SETSELFDELEGATE keeps the logs, and pays at least 1 gas.
    have hl : after.substate.logs = evm.substate.logs := by
      cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
      subst hf
      exact logs_setselfdelegateStep h
    exact p.potential_le_of_logs hl
      (gasHeld_le_of_measure_lt (setselfdelegateOpStep_measure_lt hf h running))

/-! ### The calls and the creations

A call or a creation pays at least the gas of its message, plus the allowance of that message. -/

/-- The price of sending value covers the stipend and the allowance of one transfer log. -/
private theorem stipend_add_allowance_le {value : U256} (h : value ≠ 0) :
    CALL_STIPEND + p.allowance fork ≤ callValueCost fork value := by
  have hle := p.transfer_le
  unfold callValueCost allowance
  simp only [h, ↓reduceIte]
  split <;> simp [CALL_STIPEND, ACCOUNT_WRITE, CALL_VALUE] <;> omega

/-- A call pays the gas it passes on, and the allowance of a transfer log when it sends value.

It keeps the logs. -/
theorem payCall_gasHeld [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (above : callValueCost fork call.value ≤ extraGas)
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.substate.logs = evm.substate.logs ∧
      GasMeter.gasHeld after.gas + subCall +
          (if call.value = 0 then 0 else p.allowance fork) ≤
        GasMeter.gasHeld evm.gas := by
  have paid := payCall_gasHeld_le above h
  refine ⟨?_, ?_⟩
  · rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
    · exact (chargeGas_sameContext h3).logs.trans ((chargeStateGas_sameContext h2).logs.trans
        (chargeGas_sameContext h1).logs)
    · exact (chargeGas_sameContext h1).logs
  · by_cases hv : call.value = 0
    · simp only [hv, ↓reduceIte] at paid ⊢
      omega
    · have := p.stipend_add_allowance_le (fork := fork) hv
      simp only [hv, ↓reduceIte] at paid ⊢
      omega

/-- A caller that takes in a child has at most the weight of the logs of both. -/
private theorem weightOf_incorporateChild (caller child : Evm fork Meter) :
    p.weightOf (incorporateChild fork caller child).substate.logs.toList ≤
      p.weightOf caller.substate.logs.toList + p.weightOf child.substate.logs.toList := by
  unfold incorporateChild
  dsimp only
  split
  · simp only [Array.toList_append, weightOf_append]
    exact Nat.le_refl _
  · exact Nat.le_add_right _ _

/-- A caller that takes in a child has at most the potential of both. -/
private theorem potential_incorporateChild [LawfulGasMeter Meter] (caller child : Evm fork Meter) :
    p.potential (incorporateChild fork caller child) ≤ p.potential caller + p.potential child := by
  have g := gasHeld_incorporateChild (fork := fork) caller child
  have l := Nat.mul_le_mul_left p.factor (p.weightOf_incorporateChild (fork := fork) caller child)
  unfold potential
  rw [Nat.mul_add] at l
  omega

/-- A refill of state gas raises no potential. -/
theorem potential_refillStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter) (n : Nat) :
    p.potential (refillStateGas evm n) ≤ p.potential evm :=
  p.potential_le_of_logs rfl (LawfulGasMeter.gasHeld_refill _ _)

/-- A caller that resumes after a call has at most the potential of the caller and the child. -/
theorem potential_resumeCall [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    p.potential after ≤ p.potential caller + p.potential child := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine Nat.le_trans (p.potential_le_of_logs (pushWord_sameContext h1).logs
    (Nat.le_trans (Nat.le_add_right _ _) (pushWord_pays h1).gasHeld)) ?_
  refine Nat.le_trans ?_ (p.potential_incorporateChild (fork := fork) caller child)
  split
  · exact Nat.le_refl _
  · exact p.potential_refillStateGas (incorporateChild fork caller child) newAccount

/-- A creator that resumes after a creation has at most the potential of it and the child. -/
theorem potential_resumeCreate [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    p.potential after ≤ p.potential caller + p.potential child := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine Nat.le_trans (p.potential_le_of_logs (pushWord_sameContext h1).logs
    (Nat.le_trans (Nat.le_add_right _ _) (pushWord_pays h1).gasHeld)) ?_
  refine Nat.le_trans ?_ (p.potential_incorporateChild (fork := fork) caller child)
  split
  · exact Nat.le_refl _
  · exact p.potential_refillStateGas (incorporateChild fork caller child) newAccount

/-- A call that runs no message keeps the logs, and gets back exactly its gas. -/
theorem potential_skipCall [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    {gas reservoir : Nat} (h : skipCall evm gas reservoir = .ok after) :
    p.potential after = p.potential evm + gas := by
  have g := (skipCall_gasHeld h).1
  obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok h
  unfold potential at *
  simp only [advance] at g ⊢
  omega

/-- A creation pays at least the allowance of one transfer log. -/
theorem allowance_le_createBaseCost : p.allowance fork ≤ createBaseCost fork := by
  have hle := p.transfer_le
  unfold allowance
  split
  · rename_i hg
    rw [createBaseCost_of_glamsterdam hg]
    omega
  · omega

end LogPrice

/-- The access to a delegate keeps the logs. -/
theorem logs_accessDelegation {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    after.substate.logs = evm.substate.logs := by
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact logs_accessAddress _ _
  · cases h
    rfl

/-! ## The potential with the factor four -/

/-- A frame with the logs of another and no more gas has no more potential. -/
theorem logsPotential_le_of_logs {a b : Evm fork Meter} (logs : b.substate.logs = a.substate.logs)
    (gas : GasMeter.gasHeld b.gas ≤ GasMeter.gasHeld a.gas) :
    logsPotential b ≤ logsPotential a :=
  LogPrice.four.potential_le_of_logs logs gas

/-- LOGn pays at least four times the weight of its log, so it raises no potential. -/
theorem logsPotential_logStep [LawfulGasMeter Meter] {n : Nat} {evm after : Evm fork Meter}
    (h : logStep n evm = .ok after) : logsPotential after ≤ logsPotential evm :=
  LogPrice.four.potential_logStep h

/-- A move of ether adds at most the allowance of one transfer log, and only to another account.

The allowance is four times the weight of a transfer log. -/
theorem logsWeight_pushTransferLog (logs : Array Blocks.Log) (sender recipient : Address)
    (amount : U256) :
    4 * logsWeight (pushTransferLog fork logs sender recipient amount).toList ≤
      4 * logsWeight logs.toList +
        if amount ≠ 0 ∧ sender ≠ recipient then transferAllowance fork else 0 :=
  LogPrice.four.weightOf_pushTransferLog logs sender recipient amount

/-- SELFDESTRUCT pays at least the allowance of one transfer log. -/
theorem transferAllowance_le_selfdestructCost (cold createsAccount : Bool) :
    transferAllowance fork ≤ selfdestructCost fork cold createsAccount :=
  LogPrice.four.allowance_le_selfdestructCost cold createsAccount

/-- SELFDESTRUCT pays for its transfer log, so it raises no potential. -/
theorem logsPotential_selfdestructStep [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : logsPotential after ≤ logsPotential evm :=
  LogPrice.four.potential_selfdestructStep h

/-- Each instruction that gives the next frame raises no potential of a running frame. -/
theorem logsPotential_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after)
    (running : evm.running = true) : logsPotential after ≤ logsPotential evm :=
  LogPrice.four.potential_instruction hrun h running

/-- The price of sending value covers the stipend and the allowance of one transfer log. -/
theorem stipend_add_transferAllowance_le {value : U256} (h : value ≠ 0) :
    CALL_STIPEND + transferAllowance fork ≤ callValueCost fork value :=
  LogPrice.four.stipend_add_allowance_le h

/-- A call pays the gas it passes on, and the allowance of a transfer log when it sends value.

It keeps the logs. -/
theorem payCall_gasHeld [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (above : callValueCost fork call.value ≤ extraGas)
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.substate.logs = evm.substate.logs ∧
      GasMeter.gasHeld after.gas + subCall +
          (if call.value = 0 then 0 else transferAllowance fork) ≤
        GasMeter.gasHeld evm.gas :=
  LogPrice.four.payCall_gasHeld above h

/-- A caller that takes in a child has at most the weight of the logs of both. -/
theorem logsWeight_incorporateChild (caller child : Evm fork Meter) :
    logsWeight (incorporateChild fork caller child).substate.logs.toList ≤
      logsWeight caller.substate.logs.toList + logsWeight child.substate.logs.toList :=
  LogPrice.four.weightOf_incorporateChild caller child

/-- A caller that takes in a child has at most the potential of both. -/
theorem logsPotential_incorporateChild [LawfulGasMeter Meter] (caller child : Evm fork Meter) :
    logsPotential (incorporateChild fork caller child) ≤
      logsPotential caller + logsPotential child :=
  LogPrice.four.potential_incorporateChild caller child

/-- A refill of state gas raises no potential. -/
theorem logsPotential_refillStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter) (n : Nat) :
    logsPotential (refillStateGas evm n) ≤ logsPotential evm :=
  LogPrice.four.potential_refillStateGas evm n

/-- A caller that resumes after a call has at most the potential of the caller and the child. -/
theorem logsPotential_resumeCall [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    logsPotential after ≤ logsPotential caller + logsPotential child :=
  LogPrice.four.potential_resumeCall h

/-- A creator that resumes after a creation has at most the potential of it and the child. -/
theorem logsPotential_resumeCreate [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    logsPotential after ≤ logsPotential caller + logsPotential child :=
  LogPrice.four.potential_resumeCreate h

/-- A call that runs no message keeps the logs, and gets back exactly its gas. -/
theorem logsPotential_skipCall [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    {gas reservoir : Nat} (h : skipCall evm gas reservoir = .ok after) :
    logsPotential after = logsPotential evm + gas :=
  LogPrice.four.potential_skipCall h

/-- A creation pays at least the allowance of one transfer log. -/
theorem transferAllowance_le_createBaseCost : transferAllowance fork ≤ createBaseCost fork :=
  LogPrice.four.allowance_le_createBaseCost

end EthLib.Execution.Evm
