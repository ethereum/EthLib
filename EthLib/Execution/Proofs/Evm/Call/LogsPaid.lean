module

public import EthLib.Execution.Proofs.Evm.Call.LogWeight
public import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
public import EthLib.Execution.Proofs.Evm.Call.MeterRules

/-!
# Proofs: every log byte of a message is paid for by its gas

The potential of a frame is a factor times a weight of its logs, plus the gas it holds.

No message raises the potential above its start, plus the allowance of its own transfer log.

That holds at every fork and for every lawful meter, whether or not the message ends with an error.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Base (U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The gas that pays for the transfer log a message may write, beyond the gas of the message.

A message that moves a positive amount of ether to another account writes one from Glamsterdam.

Any other message writes none, so it counts nothing beyond its own gas. -/
def messageAllowance (message : Message fork) : Nat :=
  if message.shouldTransferValue ∧ message.value ≠ 0 ∧ message.caller ≠ message.currentTarget then
    transferAllowance fork
  else 0

/-- The gas that pays, at a price, for the transfer log a message may write, beyond its gas. -/
private def LogPrice.messageAllowance (p : LogPrice) (message : Message fork) : Nat :=
  if message.shouldTransferValue ∧ message.value ≠ 0 ∧ message.caller ≠ message.currentTarget then
    p.allowance fork
  else 0

/-- The allowance of a message is at most the allowance of one transfer log at its fork. -/
private theorem LogPrice.messageAllowance_le (p : LogPrice) (message : Message fork) :
    p.messageAllowance message ≤ p.allowance fork := by
  unfold messageAllowance
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- The allowance of a message is at most the allowance of one transfer log at its fork. -/
theorem messageAllowance_le (message : Message fork) :
    messageAllowance message ≤ transferAllowance fork :=
  LogPrice.four.messageAllowance_le message

/-! ## Each step -/

variable {p : LogPrice}

/-- The potential of the second frame is at most that of the first. -/
private def LogsRel (p : LogPrice) (a b : Evm fork Meter) : Prop :=
  p.potential b ≤ p.potential a

/-- The frame that ends a message has a potential of at most the gas of the message.

It may exceed that by the allowance of the message. -/
private def ChildPaid (p : LogPrice) (_caller : Evm fork Meter) (message : Message fork)
    (child : Evm fork Meter) : Prop :=
  p.potential child ≤ message.gas + p.messageAllowance message

/-- An allowance that a condition may drop is at most the allowance. -/
private theorem ite_le_left (p : Prop) [Decidable p] (a : Nat) : (if p then a else 0) ≤ a := by
  split <;> omega

/-- A message sent from a frame that paid for it, and its allowance, raises no potential. -/
private theorem keeps_child [LawfulGasMeter Meter] {evm caller : Evm fork Meter}
    -- The message the step sends, and the function that resumes the caller after it.
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The caller has the logs of `evm`.
    (logs : caller.substate.logs = evm.substate.logs)
    -- The caller holds, with the gas and the allowance of the message, at most the gas of `evm`.
    (gas : GasMeter.gasHeld caller.gas + message.gas + p.messageAllowance message ≤
      GasMeter.gasHeld evm.gas)
    -- Each frame that resumes has at most the potentials of the caller and the child together.
    (resumes : ∀ child after, resume child = .ok after →
      p.potential after ≤ p.potential caller + p.potential child) :
    -- The caller and each frame resuming after a paid child have at most the potential of `evm`.
    StepResult.Keeps (LogsRel p) (ChildPaid p) evm (.child caller message resume) := by
  refine ⟨p.potential_le_of_logs logs (by omega), fun child after hres hc => ?_⟩
  -- A child that succeeds passes on its logs, and gives back the gas it holds.
  have := resumes child after hres
  unfold ChildPaid at hc
  unfold LogsRel LogPrice.potential at *
  rw [logs] at this
  omega

/-- The end of a call that paid its message and the allowance of its value raises no potential. -/
private theorem keeps_finishCall [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm e : Evm fork Meter}
    {result : StepResult fork Meter} (logs : e.substate.logs = evm.substate.logs)
    (gas : GasMeter.gasHeld e.gas + subCall +
        (if call.value = 0 then 0 else p.allowance fork) ≤ GasMeter.gasHeld evm.gas)
    (h : finishCall kind call callee subCall newAccount expandBy e = .ok result) :
    StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    show p.potential after ≤ p.potential evm
    rw [p.potential_skipCall hs]
    refine Nat.le_trans (Nat.add_le_add_right (p.potential_refillStateGas _ _) _) ?_
    simp only [LogPrice.potential, substate_callerFrame, gas_callerFrame,
      LawfulGasMeter.gasHeld_drain]
    rw [logs]
    split at gas <;> omega
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
      show p.potential after ≤ p.potential evm
      rw [p.potential_skipCall hs]
      refine Nat.le_trans (Nat.add_le_add_right (p.potential_refillStateGas _ _) _) ?_
      simp only [LogPrice.potential, substate_callerFrame, gas_callerFrame, gas_callMessage,
        LawfulGasMeter.gasHeld_drain]
      rw [logs]
      split at gas <;> omega
    · cases h
      -- The sending instruction pays for the transfer log with gas the message never receives.
      refine keeps_child logs ?_ (fun _ _ hres => p.potential_resumeCall hres)
      simp only [gas_callerFrame, gas_callMessage, LawfulGasMeter.gasHeld_drain]
      refine Nat.le_trans (Nat.add_le_add_left ?_ _) gas
      unfold LogPrice.messageAllowance
      by_cases hk : kind = CallKind.delegatecall
      · subst hk
        simp
      · by_cases hv : call.value = 0
        · simp [hk, hv]
        · simp only [hv, ↓reduceIte]
          exact ite_le_left _ _

/-- A frame halted with the logs of an earlier frame has no more potential than it. -/
private theorem logsRel_exceptionalHalt [LawfulGasMeter Meter] {evm e : Evm fork Meter}
    (logs : e.substate.logs = evm.substate.logs) (error : EvmError) :
    LogsRel p evm (exceptionalHalt e error) :=
  p.potential_le_of_logs logs (by
    simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
    exact Nat.zero_le _)

/-- A step of a call instruction raises no potential.

That holds when its child has at most its gas, plus its allowance. -/
private theorem keeps_callStep [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have l1 : e1.substate.logs = evm.substate.logs := by rw [popCallOperands_eq_ok h1]
  have g1 := (popCallOperands_pays h1).gasHeld
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have l2 := logs_accessAddress e1 call.address
  have g2 := (accessAddress_pays e1 call.address).gasHeld
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  rw [hacc] at l2 g2
  dsimp only at l2 g2
  simp only [hacc] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have l4 := logs_accessDelegation h4
    have g4 := (accessDelegation_pays h4).gasHeld
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have above : callValueCost fork call.value ≤
          callExtraGas fork kind e4.state call cold callee := by
        unfold callExtraGas
        omega
      obtain ⟨l5, g5⟩ := p.payCall_gasHeld above h5
      refine keeps_finishCall (l5.trans (l4.trans (l2.trans l1))) ?_ h
      simp only [recordAccountRead] at g4
      omega
    · exact logsRel_exceptionalHalt (l4.trans (l2.trans l1)) e
  · exact logsRel_exceptionalHalt (l2.trans l1) e

/-- A launch of a creation that paid its base price raises no potential.

That holds when its child has at most its gas, plus its allowance. -/
private theorem keeps_launchCreate [LawfulGasMeter Meter] {evm e : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (logs : e.substate.logs = evm.substate.logs)
    (gas : GasMeter.gasHeld e.gas + createBaseCost fork ≤ GasMeter.gasHeld evm.gas)
    (h : launchCreate e value initCode salt = .ok result) :
    StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    show p.potential after ≤ p.potential evm
    rw [p.potential_skipCall hs]
    simp only [LogPrice.potential, recordAccountRead]
    rw [logs]
    omega
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have l0 := (logs_accessAddress (recordAccountRead { e with returnData := .empty }
    e.message.currentTarget) address).trans logs
  have g0 : GasMeter.gasHeld (recordAccountRead (accessAddress (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).2 address).gas ≤
      GasMeter.gasHeld e.gas :=
    Nat.le_trans (Nat.le_add_right _ _) (accessAddress_pays (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).gasHeld
  rcases keepReads_eq_ok h with hr | ⟨err, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have l2 : e2.substate.logs = evm.substate.logs :=
      (chargeGas_sameContext h2).logs.trans ((chargeStateGas_sameContext h1).logs.trans l0)
    have g2 := ((chargeStateGas_pays h1).trans (chargeGas_pays h2)).gasHeld
    have hc := p.allowance_le_createBaseCost (fork := fork)
    split at hr
    · cases hr
      refine keeps_child l2 ?_ (fun _ _ hres => p.potential_resumeCreate hres)
      simp only [LawfulGasMeter.gasHeld_drain]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (p.messageAllowance_le _) hc) _) ?_
      omega
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      show p.potential _ ≤ p.potential evm
      refine Nat.le_trans (p.potential_le_of_logs (pushWord_sameContext h3).logs
        (Nat.le_trans (Nat.le_add_right _ _) (pushWord_pays h3).gasHeld)) ?_
      refine Nat.le_trans (p.potential_refillStateGas { e2 with state } _) ?_
      exact p.potential_le_of_logs l2 (by dsimp only; omega)
  · exact logsRel_exceptionalHalt l0 err

/-- A step of CREATE or CREATE2 raises no potential.

That holds when its child has at most its gas, plus its allowance. -/
private theorem keeps_createStep [LawfulGasMeter Meter] {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result) :
    StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  obtain ⟨_, _, _, _, _, _, _, _, e5, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have paid := (((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popSalt_pays h4)).trans (chargeGasAndMemory_pays h5)).gasHeld
  have l5 : e5.substate.logs = evm.substate.logs :=
    ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
      (popWord_sameContext h3)).trans ((popSalt_eq_ok h4).2.1.trans
        (chargeGasAndMemory_sameContext h5))).logs
  exact keeps_launchCreate l5 (by omega) (genericCreateUsing_eq_ok h).2.2

/-- A step that may send a message raises no potential.

That holds when its child has at most its gas, plus its allowance. -/
private theorem keeps_messageInstruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact keeps_callStep h
  · exact keeps_createStep h

/-- Each step of a running frame raises no potential.

That holds when each child has at most its gas, plus its allowance. -/
private theorem keeps_step [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {result : StepResult fork Meter} (running : evm.running = true)
    (h : step fork evm = .ok result) : StepResult.Keeps (LogsRel p) (ChildPaid p) evm result := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · rename_i hrun
        obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
        -- A LOG step adds a log and charges at least four times its weight.
        --
        -- From Glamsterdam, SELFDESTRUCT may add a transfer log, and its price covers it.
        --
        -- Every other instruction adds no log.
        exact p.potential_instruction hrun hr running
      · split at h
        -- A step raises the gas held only by taking back gas it gave a child.
        · exact keeps_messageInstruction ‹_› h
        · cases h
  · obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
    cases hr
    exact Nat.le_refl _

/-! ## A run and a message -/

/-- The frame that ends a message has at most the potential it starts with, plus its allowance. -/
private def MessagePaid (p : LogPrice) (message : Message fork) (_state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  p.factor * p.weightOf ended.substate.logs.toList + GasMeter.gasHeld ended.gas ≤
    p.factor * p.weightOf substate.logs.toList + GasMeter.gasHeld meter + p.messageAllowance message

/-- A message that a caller sends ends paid, when it ends with its potential bounded. -/
private theorem childPaid_of_childRel [LawfulGasMeter Meter] {caller : Evm fork Meter}
    {message : Message fork} {child : Evm fork Meter}
    (h : ChildRel (MessagePaid p) caller message child) : ChildPaid p caller message child := by
  unfold ChildRel MessagePaid at h
  have empty : caller.substate.child.logs.toList = [] := rfl
  rw [empty, p.weightOf_nil, LawfulGasMeter.gasHeld_start] at h
  unfold ChildPaid LogPrice.potential
  omega

/-- A precompile keeps the logs and holds no more gas, so it raises no potential. -/
private theorem potential_runPrecompile [LawfulGasMeter Meter] {address : Nat}
    {evm after : Evm fork Meter} (h : runPrecompile fork address evm = .ok (some after)) :
    p.potential after ≤ p.potential evm := by
  refine p.potential_le_of_logs ?_ (gasHeld_runPrecompile_le h)
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, hc, rfl | ⟨signer, -, -, -, hk⟩⟩
  · rfl
  · rfl
  · rcases checkSignerCode_eq_ok hk with ⟨e, -, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

/-- The end of a message keeps the logs and holds no more gas, after a revert or a halt. -/
private theorem potential_rollbackOnError [LawfulGasMeter Meter] (snapshot : TransactionState)
    (evm : Evm fork Meter) : p.potential (rollbackOnError snapshot evm) ≤ p.potential evm := by
  unfold rollbackOnError
  split
  · refine p.potential_le_of_logs rfl ?_
    dsimp only
    split
    · exact LawfulGasMeter.gasHeld_rollback _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The deposit of code keeps the logs and holds no more gas, so it raises no potential. -/
private theorem potential_depositCode [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    p.potential after ≤ p.potential evm := by
  refine p.potential_le_of_logs ?_ (gasHeld_depositCode_le h)
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rcases depositIndicator_eq _ evm _ with ⟨_, -, he⟩ | ⟨-, _, -, he⟩
    all_goals rw [he]
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rfl
  split at h
  · cases h
    split <;> rfl
  split at h
  · cases h
    rfl
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- An allowance under a condition is at most the allowance under a weaker condition. -/
private theorem ite_le_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) (a : Nat) :
    (if p then a else 0) ≤ (if q then a else 0) := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

/-- A message starts with at most its allowance in logs beyond those of its caller. -/
private theorem weightOf_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    p.factor * p.weightOf entrySubstate.logs.toList ≤
      p.factor * p.weightOf substate.logs.toList + p.messageAllowance message := by
  rcases h with ⟨-, -, rfl⟩ | ⟨ht, -, rfl⟩
  · omega
  -- From Glamsterdam, a message moving ether to another account writes a transfer log of EIP-7708.
  · refine Nat.le_trans (p.weightOf_pushTransferLog _ _ _ _) (Nat.add_le_add_left ?_ _)
    exact ite_le_ite (fun hc => ⟨ht.1, hc⟩) _

/-- Every call and creation that returns a frame raises its potential by at most its allowance. -/
private theorem LogPrice.processMessage_logs_induction (p : LogPrice) [LawfulGasMeter Meter]
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The factor times the log weight, plus the gas held, rises at most by the bound below.
        p.factor * p.weightOf ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
          p.factor * p.weightOf substate.logs.toList + GasMeter.gasHeld meter +
            -- The bound is the allowance of the message.
            p.messageAllowance message) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The factor times the log weight, plus the gas held, rises at most by the bound below.
        p.factor * p.weightOf ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
          p.factor * p.weightOf substate.logs.toList + GasMeter.gasHeld meter +
            -- The bound is the allowance of the message.
            p.messageAllowance message) :=
  processMessage_frame_byKind (F := fun a b => p.potential b ≤ p.potential a)
    (Mcall := MessagePaid p) (Mcreate := MessagePaid p)
    (fun runs _ _ h => rel_runFrame (R := LogsRel p) (C := ChildPaid p) (Inv := fun _ => True)
      (fun _ => Nat.le_refl _) (fun hab hbc => Nat.le_trans hbc hab) (fun _ _ => trivial)
      (fun evm _ _ => logsRel_exceptionalHalt rfl _) (fun _ running h => keeps_step running h)
      (fun caller message lt ended _ hran => childPaid_of_childRel (by
        rw [← childRelByKind_self]
        exact runs caller message lt ended hran)) trivial h)
    (fun _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ h => potential_runPrecompile (p := p) h)
    (fun _ _ _ => Nat.le_refl _)
    (fun evm _ _ => logsRel_exceptionalHalt rfl _)
    (fun {message state _ _ _ meter ended} entered frame => by
      have r := potential_rollbackOnError (p := p) state ended
      have e := weightOf_entered (p := p) entered
      unfold MessagePaid
      unfold LogPrice.potential at r frame
      simp only [startFrame] at frame
      omega)
    (fun _ hm hd => by
      have d := potential_depositCode (p := p) hd
      unfold MessagePaid at *
      unfold LogPrice.potential at d
      omega)
    n

/-- A call that returns a frame raises its potential by at most the allowance of a transfer log.

The potential is the factor of a price times the weight of the logs, plus the gas held. -/
theorem LogPrice.processMessage_logs (p : LogPrice) [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    p.factor * p.weightOf ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      p.factor * p.weightOf substate.logs.toList + GasMeter.gasHeld meter + p.allowance fork :=
  Nat.le_trans ((p.processMessage_logs_induction message.gas).1 message state substate meter held
    rfl ended h) (Nat.add_le_add_left (p.messageAllowance_le message) _)

/-- A creation that returns a frame raises its potential by at most the allowance of a transfer log.

The potential is the factor of a price times the weight of the logs, plus the gas held. -/
theorem LogPrice.processCreateMessage_logs (p : LogPrice) [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    p.factor * p.weightOf ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      p.factor * p.weightOf substate.logs.toList + GasMeter.gasHeld meter + p.allowance fork :=
  Nat.le_trans ((p.processMessage_logs_induction message.gas).2 message state substate meter held
    rfl ended h) (Nat.add_le_add_left (p.messageAllowance_le message) _)

/-- Every call and creation that returns a frame raises its potential by at most its allowance. -/
theorem processMessage_logsWeight_induction [LawfulGasMeter Meter]
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Four times the log weight, plus the gas held, rises at most by the bound below.
        4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
          4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter +
            -- The bound is the allowance of the message.
            messageAllowance message) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Four times the log weight, plus the gas held, rises at most by the bound below.
        4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
          4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter +
            -- The bound is the allowance of the message.
            messageAllowance message) :=
  LogPrice.four.processMessage_logs_induction n

/-- A call that returns a frame raises its potential by at most its own allowance.

The potential is four times the weight of the logs, plus the gas held.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error. -/
theorem processMessage_logsWeight_messageAllowance [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter + messageAllowance message :=
  (LogPrice.four.processMessage_logs_induction message.gas).1 message state substate meter held
    rfl ended h

/-- A creation that returns a frame raises its potential by at most its own allowance.

The potential is four times the weight of the logs, plus the gas held.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error. -/
theorem processCreateMessage_logsWeight_messageAllowance [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter + messageAllowance message :=
  (LogPrice.four.processMessage_logs_induction message.gas).2 message state substate meter held
    rfl ended h

/-- A call that returns a frame raises its potential by at most the allowance of a transfer log.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error.

For a frame that ends with an error, the bound holds for the frame as returned.

Its caller then drops its logs. -/
theorem processMessage_logsWeight [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter + transferAllowance fork :=
  LogPrice.four.processMessage_logs h

/-- A creation that returns a frame raises its potential by at most the allowance of a transfer log.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error.

For a frame that ends with an error, the bound holds for the frame as returned.

Its caller then drops its logs. -/
theorem processCreateMessage_logsWeight [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    4 * logsWeight ended.val.substate.logs.toList + GasMeter.gasHeld ended.val.gas ≤
      4 * logsWeight substate.logs.toList + GasMeter.gasHeld meter + transferAllowance fork :=
  LogPrice.four.processCreateMessage_logs h

end EthLib.Execution.Evm
