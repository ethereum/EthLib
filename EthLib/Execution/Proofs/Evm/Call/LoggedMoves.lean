module

public import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
public import EthLib.Execution.Proofs.Evm.Call.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.Observe
public import EthLib.Execution.Proofs.Evm.Call.Supply
public import EthLib.Execution.Proofs.Evm.Call.TransferLog

/-!
# Proofs: the transfers of a message and their logs

From Glamsterdam, a message or SELFDESTRUCT that moves a positive amount elsewhere logs it.

[EIP-7708][e7708] specifies this log.

The logs that a call or creation passes on give its transfers in order and each balance change.

That needs the system address to end with nonce 0 and no code.

Code that runs there could write a log that reads as a transfer log.

Before Glamsterdam, a step that sends no message writes a log only by LOG0 to LOG4.

[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State (MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Balances and logs -/

/-- Whether the transfer logs written between two points account for the balance of each address.

Each point is a state and the logs written before it. -/
private def MovesLogged (state : TransactionState) (logs : Array Log)
    (state' : TransactionState) (logs' : Array Log) : Prop :=
  ∀ address, state'.balanceOf address + loggedFrom address logs'.toList +
      loggedTo address logs.toList =
    state.balanceOf address + loggedTo address logs'.toList + loggedFrom address logs.toList

/-- Two changes in a row that the transfer logs account for make one such change. -/
private theorem MovesLogged.trans {a b c : TransactionState} {la lb lc : Array Log}
    (hab : MovesLogged a la b lb) (hbc : MovesLogged b lb c lc) : MovesLogged a la c lc := by
  intro address
  have first := hab address
  have second := hbc address
  omega

/-- A change that keeps every balance and records no move is one that the logs account for. -/
private theorem MovesLogged.of_eq {a b : TransactionState} {la lb : Array Log}
    (balances : ∀ address, b.balanceOf address = a.balanceOf address)
    (moves : lb.toList.filterMap loggedMove? = la.toList.filterMap loggedMove?) :
    MovesLogged a la b lb := by
  intro address
  unfold loggedTo loggedFrom
  rw [balances, moves]
  omega

/-- From Glamsterdam, the log of a move of ether accounts for the balances that it changes. -/
private theorem movesLogged_moveEther (hfork : .glamsterdam ≤ fork)
    {state moved : TransactionState} {sender recipient : Address} {amount : U256}
    (h : state.moveEther fork sender recipient amount = .ok moved) (logs : Array Log) :
    MovesLogged state logs moved (pushTransferLog fork logs sender recipient amount) := by
  intro address
  have move := TransactionState.balanceOf_moveEther h address
  by_cases silent : amount = 0 ∨ sender = recipient
  -- A move that writes no log keeps every balance.
  · rw [pushTransferLog_eq_self logs silent]
    rcases silent with rfl | rfl
    · simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, ite_self,
        Nat.add_zero] at move
      omega
    · omega
  -- A move that writes its log says in it what left the sender and what reached the recipient.
  · obtain ⟨pos, other⟩ := not_or.mp silent
    have reached : loggedTo address [transferLog sender recipient amount] =
        if recipient = address then amount.toNat else 0 := by
      simp [loggedTo, loggedMove?_transferLog]
    have left : loggedFrom address [transferLog sender recipient amount] =
        if sender = address then amount.toNat else 0 := by
      simp [loggedFrom, loggedMove?_transferLog]
    rw [pushTransferLog_of_glamsterdam hfork logs pos other, Array.toList_push, loggedTo_append,
      loggedFrom_append, reached, left]
    omega

/-! ## The logs that a message passes on -/

/-- The logs that a message passes on: those of its last frame, or none when that frame failed. -/
def passedLogs (ended : Evm fork Meter) : Array Log :=
  if ended.error.isSome then #[] else ended.substate.logs

/-- A caller that takes in a child adds the logs that the child passes on to its own. -/
theorem logs_incorporateChild (caller child : Evm fork Meter) :
    (incorporateChild fork caller child).substate.logs =
      caller.substate.logs ++ passedLogs child := by
  unfold passedLogs
  split
  · rw [(incorporateChild_of_error ‹_›).1, Array.append_empty]
  · exact (incorporateChild_of_success (Option.not_isSome_iff_eq_none.mp ‹_›)).1

/-- The logs of a message account for its balances after the logs of its caller too. -/
private theorem MovesLogged.append {a b : TransactionState} {passed : Array Log}
    (h : MovesLogged a #[] b passed) (logs : Array Log) :
    MovesLogged a logs b (logs ++ passed) := by
  intro address
  have alone : b.balanceOf address + loggedFrom address passed.toList =
    a.balanceOf address + loggedTo address passed.toList := h address
  rw [Array.toList_append, loggedTo_append, loggedFrom_append]
  omega

/-! ## The moves that a step records -/

/-- Whether the logs of two frames record the same moves of ether. -/
private def SameMoves (a b : Evm fork Meter) : Prop :=
  b.substate.logs.toList.filterMap loggedMove? = a.substate.logs.toList.filterMap loggedMove?

omit [GasMeter Meter] in
/-- Two frames with the same logs record the same moves of ether. -/
private theorem SameMoves.of_logs {a b : Evm fork Meter}
    (h : b.substate.logs = a.substate.logs) : SameMoves a b := by
  unfold SameMoves
  rw [h]

/-- Only LOG and SELFDESTRUCT can change the logs in a step that handles no message. -/
private theorem logs_instruction {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    -- The instruction for this opcode gives the next frame.
    (hrun : instruction fork op = some run) (h : run evm = .ok after) :
    -- The step keeps the logs,
    after.substate.logs = evm.substate.logs ∨
      -- or LOG writes a log for the current account,
      ((∃ n, op = .log n) ∧ ∃ log : Log, log.address = evm.message.currentTarget ∧
        after.substate.logs = evm.substate.logs.push log) ∨
      -- or the step runs SELFDESTRUCT.
      (op = .selfdestruct ∧ selfdestructStep fork evm = .ok after) := by
  apply instruction_cases hrun <;> intro hf
  · exact .inl (stackOnlyStep_sameContext hf h).logs
  · exact .inl (controlFlowStep_sameContext hf h).logs
  · exact .inl (memoryDataStep_sameContext hf h).logs
  · exact .inl (logs_returnOpStep hf h)
  · exact .inl (environmentStep_sameContext hf h).logs
  · exact .inl (logs_accountStep hf h)
  · exact .inl (logs_storageStep hf h)
  · exact .inl (logs_transientStorageStep hf h)
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, writer, -, -, -, -, written⟩ := logStep_eq_ok h
    exact .inr (.inl ⟨⟨_, rfl⟩, log, writer, by rw [written]⟩)
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact .inr (.inr ⟨rfl, h⟩)

/-- A call instruction writes no log before its message runs. -/
private theorem logs_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    result.Keeps (fun a b => b.substate.logs = a.substate.logs) (fun _ _ _ => False) evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have popped := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have accessed := (popped.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have resolved := accessed.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have paid := (resolved.trans (staticStep_payCall h5)).logs
      rcases (finishCall_eq_ok h).2 with ⟨after, rfl, -, skipped⟩ | ⟨-, -, rfl⟩
      · exact (staticStep_skipCall skipped).logs.trans paid
      · exact ⟨paid, fun _ _ _ no => no.elim⟩
    · exact resolved.logs
  · exact accessed.logs

/-- CREATE and CREATE2 write no log before their message runs. -/
private theorem logs_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    result.Keeps (fun a b => b.substate.logs = a.substate.logs) (fun _ _ _ => False) evm := by
  obtain ⟨run, h⟩ := createStepUsing_run h
  have popped := run.sameContext.logs
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, skipped, rfl⟩ := Base.map_ok_iff.mp h
    exact (staticStep_skipCall skipped).logs.trans popped
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have accessed := (logs_accessAddress (recordAccountRead { run.paid with returnData := .empty }
    run.paid.message.currentTarget) address).trans popped
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := Base.bind_ok_iff.mp h
    have paid := (chargeGas_sameContext h2).logs.trans
      ((chargeStateGas_sameContext h1).logs.trans accessed)
    split at h
    · cases h
      exact ⟨paid, fun _ _ _ no => no.elim⟩
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (pushWord_sameContext h3).logs.trans paid
  · exact accessed

/-- A call or creation keeps the caller's logs until it takes in its child. -/
private theorem logs_messageInstruction {op : Op} {evm : Evm fork Meter}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) :
    result.Keeps (fun a b => b.substate.logs = a.substate.logs) (fun _ _ _ => False) evm := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact logs_callStep h
  · exact logs_createStep h

/-- Sending a message leaves the logs of the caller unchanged. -/
theorem logs_of_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    caller.substate.logs = evm.substate.logs := by
  rcases step_eq_ok_iff.mp h with ⟨-, eq⟩ | ⟨_, _, -, ⟨_, _, -, -, eq⟩ | ⟨_, -, hrun, h⟩⟩
  · cases eq
  · cases eq
  · exact (logs_messageInstruction hrun h).1

/-- Before Glamsterdam, a step that sends no message keeps the logs or appends one by LOG. -/
theorem logs_of_step_next {evm after : Evm fork Meter}
    -- The fork precedes the transfer logs of EIP-7708.
    (before : fork < .glamsterdam)
    -- The step gives the next frame.
    (h : step fork evm = .ok (.next after)) :
    -- Either the logs are unchanged,
    after.substate.logs = evm.substate.logs ∨
      -- or the opcode is LOG0 to LOG4
      (∃ _ : evm.pc < evm.code.size, ∃ n, Op.ofByte fork evm.code[evm.pc] = some (.log n)) ∧
      -- and the new log follows the old ones.
      ∃ log, after.substate.logs = evm.substate.logs.push log := by
  rcases step_eq_ok_iff.mp h with ⟨-, eq⟩ |
    ⟨within, op, decoded, ⟨_, _, hop, hr, eq⟩ | ⟨_, -, hcall, h⟩⟩
  · cases eq
    exact .inl rfl
  · cases eq
    rcases logs_instruction hop hr with same | ⟨⟨n, rfl⟩, log, -, written⟩ | ⟨-, hd⟩
    · exact .inl same
    · exact .inr ⟨⟨within, n, decoded⟩, log, written⟩
    · obtain ⟨_, -, _, -, paid, -, -, ⟨_, finished⟩ | ⟨_, rfl⟩⟩ := selfdestructStep_eq_ok hd
      · left
        rw [finishSelfdestruct_logs finished, pushTransferLog_of_lt before, paid.logs]
      · exact .inl paid.logs
  · exact .inl (logs_messageInstruction hcall h)

/-- A step other than SELFDESTRUCT records no move, unless the system address runs code. -/
private theorem sameMoves_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (other : evm.code.size ≠ 0 → evm.message.currentTarget ≠ SYSTEM_ADDRESS)
    (ordinary : ¬RunsSelfdestruct evm) (h : step fork evm = .ok result) :
    result.Keeps SameMoves (fun _ _ _ => False) evm := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ |
    ⟨within, op, decoded, ⟨run, after, hop, hr, rfl⟩ | ⟨run, -, hcall, h⟩⟩
  · exact SameMoves.of_logs rfl
  · rcases logs_instruction hop hr with same | ⟨-, log, writer, written⟩ | ⟨hsd, -⟩
    · exact SameMoves.of_logs same
    · -- LOG writes in the name of the account that runs, which is not the system address.
      have ne := other (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) within))
      simp [StepResult.Keeps, SameMoves, written, loggedMove?_of_address_ne (writer ▸ ne)]
    · exact absurd ⟨within, hsd ▸ decoded⟩ ordinary
  · have same := logs_messageInstruction hcall h
    cases result with
    | next _ => exact SameMoves.of_logs same
    | child _ _ _ => exact ⟨.of_logs same.1, fun _ _ _ no => no.elim⟩

/-! ## The balances after a step -/

omit [GasMeter Meter] in
/-- A step that only adds reads keeps every balance and every log. -/
private theorem MovesLogged.of_static {a b : Evm fork Meter} (h : StaticStep a b) :
    MovesLogged a.state a.substate.logs b.state b.substate.logs :=
  .of_eq (frameStepRules_balanceOf.static h) (by rw [h.logs])

/-- From Glamsterdam, the log of SELFDESTRUCT accounts for the balance that it moves. -/
private theorem movesLogged_selfdestructStep (hfork : .glamsterdam ≤ fork)
    {evm after : Evm fork Meter} (h : selfdestructStep fork evm = .ok after) :
    MovesLogged evm.state evm.substate.logs after.state after.substate.logs := by
  obtain ⟨_, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩ :=
    selfdestructStep_eq_ok h
  · refine (MovesLogged.of_static hpaid).trans ?_
    rw [finishSelfdestruct_logs finished]
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps finished
    have moved := run.stateOk
    rw [selfdestructTransfer_of_glamsterdam hfork] at moved
    exact movesLogged_moveEther hfork moved _
  · exact .of_static (hpaid.trans (staticStep_exceptionalHalt _ _))

/-! ## A run of a frame -/

/-- What a run keeps from one frame to a later one: the settled accounts, the message, the code.

The logs also account for the balances when the system address has nonce 0 and no code. -/
private def FrameLogged (a b : Evm fork Meter) : Prop :=
  (SettledStep a b ∧ b.message = a.message ∧ b.code = a.code) ∧
    (¬Settled fork b.state SYSTEM_ADDRESS →
      MovesLogged a.state a.substate.logs b.state b.substate.logs)

/-- A step that only adds reads keeps what a run keeps. -/
private theorem FrameLogged.of_static {a b : Evm fork Meter} (h : StaticStep a b) :
    FrameLogged a b :=
  ⟨(stepRules_settledStep.and stepRules_messageCode).static h, fun _ => .of_static h⟩

/-- Two parts of a run keep together what each part keeps. -/
private theorem FrameLogged.trans {a b c : Evm fork Meter} (hab : FrameLogged a b)
    (hbc : FrameLogged b c) : FrameLogged a c :=
  ⟨(stepRules_settledStep.and stepRules_messageCode).trans hab.1 hbc.1, fun system =>
    (hab.2 fun settled => system (hbc.1.1.1.1 _ settled)).trans (hbc.2 system)⟩

/-- What a call gives when it runs code only at a settled address: its logs explain its balances.

It must start with no log, and leave the system address with nonce 0 and no code. -/
private def CallLogged (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  Hosts fork message state → CallSettled message state substate meter ended ∧
    (substate.logs = #[] → ¬Settled fork ended.state SYSTEM_ADDRESS →
      MovesLogged state #[] ended.state (passedLogs ended))

/-- What a creation gives, as for a call. -/
private def CreateLogged (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  CreateSettled message state substate meter ended ∧
    (substate.logs = #[] → ¬Settled fork ended.state SYSTEM_ADDRESS →
      MovesLogged state #[] ended.state (passedLogs ended))

/-- From Glamsterdam, a step keeps what a run keeps, given that of the message it sends. -/
private theorem frameLogged_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hosts : FrameHosts evm) (h : step fork evm = .ok result) :
    result.Keeps FrameLogged (ChildRelByKind CallLogged CreateLogged) evm := by
  have rules := (stepRules_settledStep (fork := fork) (Meter := Meter)).and stepRules_messageCode
  rcases rules.toFrameStepRules.step (C := fun caller _ child => SettledStep caller child)
      (fun hc => ⟨stepRules_settledStep.incorporate hc, message_incorporateChild _ _,
        code_incorporateChild _ _⟩) h with ⟨-, after, rfl, hsd⟩ | ⟨ordinary, frame⟩
  · exact ⟨rules.selfdestructStep hsd, fun _ => movesLogged_selfdestructStep hfork hsd⟩
  have balances := ((frameStepRules_balanceOf.step (C := fun _ _ _ => False)
    (fun no => no.elim) h).resolve_left fun hsd => ordinary hsd.1).2
  -- A frame that runs code runs at a settled address, so not at the system address.
  have moves := fun system : ¬Settled fork evm.state SYSTEM_ADDRESS =>
    sameMoves_step (fun code same => system (same ▸ hosts code)) ordinary h
  cases result with
  | next after =>
    exact ⟨frame, fun system => .of_eq balances
      (moves fun settled => system (frame.1.1.1 _ settled))⟩
  | child caller message resume =>
    have sent : FrameLogged evm caller := ⟨frame.1, fun system => .of_eq balances.1
      (moves fun settled => system (frame.1.1.1.1 _ settled)).1⟩
    refine ⟨sent, fun child after resumed ended => ?_⟩
    have same := sameContext_of_step_eq_child h resumed
    -- The message starts with no log, and a call that runs code runs at a settled address.
    obtain ⟨settled, moved⟩ : SettledStep caller child ∧
        (¬Settled fork child.state SYSTEM_ADDRESS →
          MovesLogged caller.state #[] child.state (passedLogs child)) := by
      unfold ChildRelByKind ChildRel at ended
      split at ended
      · rename_i ht
        obtain ⟨settled, moved⟩ := ended (step_eq_child_hosts hosts h (by simp [ht]))
        exact ⟨settled.1, moved rfl⟩
      · exact ⟨ended.1, ended.2 rfl⟩
    refine ⟨frame.2 child after resumed settled, fun system => ?_⟩
    rw [same.state, state_incorporateChild] at system ⊢
    rw [same.logs, logs_incorporateChild]
    exact (sent.2 fun held => system (settled.1.1 _ held)).trans ((moved system).append _)

/-! ## Calls and creations -/

/-- From Glamsterdam, the logs of a message account for the ether that it moves at its start. -/
private theorem movesLogged_entered (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    MovesLogged state substate.logs entry entrySubstate.logs := by
  have start : startState fork message state = state :=
    (startState_cases message state).elim
      (fun before => absurd (Nat.le_trans (by decide) hfork) (Nat.not_le_of_lt before.1)) (·.2)
  unfold Entered at h
  rw [start] at h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, moved, rfl⟩
  · exact .of_eq (fun _ => rfl) rfl
  · exact movesLogged_moveEther hfork moved _

/-- A call gives what it must, once its frame keeps what a run keeps. -/
private theorem callLogged_rollbackOnError (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : Meter}
    {ended : Evm fork Meter}
    (entered : Entered fork message state substate entry entrySubstate)
    (ran : FrameHosts (startFrame message entry entrySubstate meter) →
      FrameLogged (startFrame message entry entrySubstate meter) ended) :
    CallLogged message state substate meter (rollbackOnError state ended) := by
  intro hosts
  obtain ⟨⟨settled, same, -⟩, moved⟩ :=
    ran fun code => (settledLe_entered entered).1.1 _ (hosts code)
  refine ⟨callSettled_rollbackOnError entered settled same, fun empty system => ?_⟩
  rcases rollbackOnError_cases state ended with ⟨failed, back⟩ | ⟨ok, back⟩ <;>
    rw [back] at system ⊢
  -- A call that fails puts back the state and passes on no log.
  · simp only [passedLogs, failed, ↓reduceIte]
    exact .of_eq (fun address => TransactionState.balanceOf_eq_of_getAccountOptional
      (TransactionState.getAccountOptional_restoreTxState
        (settled.2.trans (settledLe_entered entered).2) address)) rfl
  · have passed : passedLogs ended = ended.substate.logs := by simp [passedLogs, ok]
    rw [passed, ← empty]
    exact (movesLogged_entered hfork entered).trans (moved system)

omit [GasMeter Meter] in
/-- A successful code write preserves settled accounts because the new address has a nonce. -/
private theorem settledLe_initCode {message : Message fork} {prepared state : TransactionState}
    {substate : Substate} {meter : Meter} {evm : Evm fork Meter}
    -- Preparation gave the new address a nonce.
    (nonce : (prepared.getAccount message.currentTarget).nonce ≠ 0)
    -- The init code lowered no nonce and kept the message.
    (ran : CallSettled message prepared substate meter evm)
    -- The new account takes the code.
    (coded : evm.state.setCode fork evm.message.currentTarget evm.output = .ok state) :
    -- Each settled address stays settled.
    SettledLe fork evm.state state := by
  refine settledLe_setCode (fun _ => ?_) coded
  rw [ran.2]
  exact UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_lt_of_le
    (UInt64.pos_iff_ne_zero.mpr nonce) (ran.1.1.2 message.currentTarget))

/-- A creation gives what it must, once its init code does. -/
private theorem createLogged_depositCode (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : Meter}
    {evm after : Evm fork Meter}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The start of the creation gives the state `prepared`.
    (started : prepareCreation fork state message.currentTarget = .ok prepared)
    -- The init code runs as a call from that state, and ends with the frame `evm`.
    (ran : CallLogged message prepared substate meter evm)
    -- The deposit of the code gives the frame `after`.
    (deposited : depositCode fork state evm = .ok after) :
    -- The creation gives what it must.
    CreateLogged message state substate meter after := by
  have dragon : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  -- The start of a creation gives its address a nonce.
  have nonce := nonce_ne_zero_prepareCreation guard started dragon
  obtain ⟨settled, moved⟩ := ran fun _ => settled_of_getAccount (.inl nonce)
  refine ⟨createSettled_depositCode guard started settled deposited, fun empty system => ?_⟩
  have block := settled.1.2
  rcases depositCode_cases_error deposited with ⟨back, failed⟩ | ⟨ended, ok, substate, kept⟩
  -- A creation that fails puts back the state and passes on no log.
  · simp only [passedLogs, Option.isSome_iff_ne_none.mpr failed, ↓reduceIte, back]
    exact .of_eq (fun address => TransactionState.balanceOf_eq_of_getAccountOptional
      (TransactionState.getAccountOptional_restoreTxState
        (block.trans (blockState_prepareCreation started)) address)) rfl
  · have passed : passedLogs after = passedLogs evm := by simp [passedLogs, ended, ok, substate]
    have raised := incrementNonce_eq_of_prepareCreation dragon started
    have wiped : MovesLogged state #[] prepared #[] := .of_eq (fun address =>
      (TransactionState.balanceOf_incrementNonce raised address).trans
        (TransactionState.balanceOf_eq_of_getAccountOptional rfl)) rfl
    -- The deposit of code keeps the settled accounts and every balance.
    obtain ⟨settles, balances⟩ : SettledLe fork evm.state after.state ∧
        ∀ address, after.state.balanceOf address = evm.state.balanceOf address := by
      rcases kept with same | coded
      · rw [same]
        exact ⟨.refl _, fun _ => rfl⟩
      · exact ⟨settledLe_initCode nonce settled coded,
          TransactionState.balanceOf_setCode coded⟩
    rw [passed]
    exact (wiped.trans (moved empty fun held => system (settles _ held))).trans
      (.of_eq balances rfl)

/-- From Glamsterdam, by induction on gas, every call and creation gives what it must. -/
private theorem processMessage_logged [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork)
    -- The gas of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`, and its logs account for its balances.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallLogged message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- The logs of the creation account for its balances.
        CreateLogged message state substate meter ended.val) :=
  processMessage_rel_guarded_byKind (R := FrameLogged) (Inv := FrameHosts)
    (fun evm => .of_static (.refl evm)) .trans
    (fun hosts kept => hosts.of_rel ⟨kept.1.1.1.1, kept.1.2⟩)
    (fun evm error _ => .of_static (staticStep_exceptionalHalt evm error))
    (fun hosts h => frameLogged_step hfork hosts h)
    (fun _ _ => .of_static (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => .of_static (staticStep_runPrecompile h))
    (callLogged_rollbackOnError hfork) (createLogged_depositCode hfork) n

/-- From Glamsterdam, the transfer logs that a call passes on give every balance change.

The call must start with no log, and run code only at an address that has a nonce or code.

The system address must end with nonce 0 and no code. -/
theorem processMessage_balanceOf_add_loggedFrom [LawfulGasMeter Meter]
    -- The fork is Glamsterdam or later, where EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    -- The message, and the state, the substate and the meter that it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The call runs code only at an address with a nonce or code.
    (hosts : Hosts fork message state)
    -- The call starts with no log.
    (empty : substate.logs = #[])
    -- The call returns the frame `ended`, which may have failed.
    {ended} (h : processMessage fork message state substate meter held = .ok ended)
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork ended.val.state SYSTEM_ADDRESS) (address : Address) :
    -- The balance after plus what the logs say left is the balance before plus what reached it.
    ended.val.state.balanceOf address + loggedFrom address (passedLogs ended.val).toList =
      state.balanceOf address + loggedTo address (passedLogs ended.val).toList :=
  ((processMessage_logged hfork message.gas).1 message state substate meter held rfl ended h
    hosts).2 empty system address

/-- From Glamsterdam, the transfer logs that a creation passes on give every balance change.

The creation must start with no log, at an address whose nonce is not the greatest.

The system address must end with nonce 0 and no code. -/
theorem processCreateMessage_balanceOf_add_loggedFrom [LawfulGasMeter Meter]
    -- The fork is Glamsterdam or later, where EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    -- The message, and the state, the substate and the meter that it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation starts with no log.
    (empty : substate.logs = #[])
    -- The creation returns the frame `ended`, which may have failed.
    {ended} (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork ended.val.state SYSTEM_ADDRESS) (address : Address) :
    -- The balance after plus what the logs say left is the balance before plus what reached it.
    ended.val.state.balanceOf address + loggedFrom address (passedLogs ended.val).toList =
      state.balanceOf address + loggedTo address (passedLogs ended.val).toList :=
  ((processMessage_logged hfork message.gas).2 message state substate meter held rfl ended h
    guard).2 empty system address

/-! ## The moves of open frames -/

/-- The value a call or creation transfers on entry, before any instruction runs. -/
def messageMoves (message : Message fork) : List LoggedMove :=
  -- DELEGATECALL can carry a positive value without transferring it.
  if message.shouldTransferValue then
    valueMove message.caller message.currentTarget message.value
  else []

/-- The first logs of a message with no prior logs record exactly its entry transfer. -/
private theorem filterMap_loggedMove_entered (hfork : .glamsterdam ≤ fork)
    {message : Message fork} {state entry : TransactionState} {substate initial : Substate}
    (entered : Entered fork message state substate entry initial) (empty : substate.logs = #[]) :
    initial.logs.toList.filterMap loggedMove? = messageMoves message := by
  rcases entered with ⟨silent, -, rfl⟩ | ⟨transfer, -, rfl⟩
  · by_cases moves : message.shouldTransferValue = true
    · have zero : message.value = 0 := Classical.byContradiction fun h => silent ⟨moves, h⟩
      simp [empty, messageMoves, moves, valueMove, zero]
    · simp [empty, messageMoves, moves]
  · change (pushTransferLog fork substate.logs _ _ _).toList.filterMap loggedMove? = _
    rw [filterMap_loggedMove_pushTransferLog hfork, empty]
    simp [messageMoves, transfer.1]

/-- The moves of the current frame and the lists saved when each caller sent a message. -/
structure MoveTrace where
  /-- The entry transfer and subsequent moves in execution order. -/
  moves : List LoggedMove
  /-- The suspended callers, nearest first. -/
  saved : List (List LoggedMove)

/-- A SELFDESTRUCT that changes the sender's balance transfers its old balance to the beneficiary.

A halt before the transfer leaves the balance unchanged.

A transfer to self leaves the balance unchanged.

[EIP-8246][burn] keeps this for a contract created in the same transaction.

[burn]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8246.md#specification
-/
def selfdestructMoves (evm after : Evm fork Meter) : List LoggedMove :=
  let sender := evm.message.currentTarget
  if RunsSelfdestruct evm ∧ after.state.balanceOf sender ≠ evm.state.balanceOf sender then
    match evm.stack.val with
    | word :: _ =>
      valueMove sender (Base.toAddressMasked word) (evm.state.getAccount sender).balance
    | [] => []
  else []

/-- Observe the value transfers of a run from Glamsterdam, without reading its logs. -/
def MoveTrace.record (event : RunEvent fork Meter) (s : MoveTrace) : MoveTrace :=
  match event with
  -- Save the caller's moves before the child transfers its value.
  | .step _ (.ok (.child _ message _)) =>
    { moves := messageMoves message, saved := s.moves :: s.saved }
  -- Only SELFDESTRUCT can transfer value without a child.
  | .step evm (.ok (.next after)) =>
    -- Append only when SELFDESTRUCT moved value, so ordinary instructions copy nothing.
    let moves := selfdestructMoves evm after
    { s with moves := if moves.isEmpty then s.moves else s.moves ++ moves }
  | .step _ (.error _) => s
  -- The end follows code deposit for a creation.
  | .ended child =>
    match s.saved with
    | parent :: rest =>
      -- A failed child loses the moves of all its descendants as well.
      { moves := parent ++ (if child.error.isSome then [] else s.moves), saved := rest }
    | [] => s

/-! ## Decoded logs through a frame -/

/-- A SELFDESTRUCT contributes the move from its stack and balance, unless it halts early. -/
private theorem filterMap_loggedMove_selfdestructStep (hfork : .glamsterdam ≤ fork)
    {evm after : Evm fork Meter} (runs : RunsSelfdestruct evm)
    (h : selfdestructStep fork evm = .ok after) :
    after.substate.logs.toList.filterMap loggedMove? =
      evm.substate.logs.toList.filterMap loggedMove? ++ selfdestructMoves evm after := by
  obtain ⟨word, rest, paid, stack, prior, -, -, ⟨refund, finished⟩ | ⟨error, rfl⟩⟩ :=
    selfdestructStep_eq_ok h
  · rw [finishSelfdestruct_logs finished, filterMap_loggedMove_pushTransferLog hfork,
      prior.logs, prior.message, getAccount_of_staticStep prior]
    simp only [selfdestructMoves, runs, true_and, stack]
    split
    · rfl
    -- An unchanged balance rules out a positive transfer to another account.
    rename_i same
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps finished
    have moved := run.stateOk
    rw [selfdestructTransfer_of_glamsterdam hfork] at moved
    have balance := TransactionState.balanceOf_moveEther moved evm.message.currentTarget
    have eq : run.state.balanceOf evm.message.currentTarget =
        evm.state.balanceOf evm.message.currentTarget := Decidable.byContradiction same
    rw [eq, prior.message, getAccount_of_staticStep prior, frameStepRules_balanceOf.static prior]
      at balance
    unfold valueMove
    split
    · rfl
    · rename_i active
      obtain ⟨pos, other⟩ := not_or.mp active
      simp only [Ne.symm other, ↓reduceIte] at balance
      exact (pos (BitVec.eq_of_toNat_eq (Nat.add_left_cancel balance))).elim
  · have halted := prior.trans (staticStep_exceptionalHalt _ error)
    simp only [selfdestructMoves, frameStepRules_balanceOf.static halted, ne_eq,
      not_true_eq_false, and_false, ↓reduceIte, halted.logs, List.append_nil]

/-- The trace agrees with the frame whenever the system address has nonce 0 and no code. -/
private def Agrees (evm : Evm fork Meter) (s : MoveTrace) : Prop :=
  ¬Settled fork evm.state SYSTEM_ADDRESS →
    evm.substate.logs.toList.filterMap loggedMove? = s.moves

/-- A step without a child keeps the trace in agreement with the frame. -/
private theorem agrees_next (hfork : .glamsterdam ≤ fork) {evm after : Evm fork Meter}
    {s : MoveTrace} (hosts : FrameHosts evm) (start : Agrees evm s)
    (h : step fork evm = .ok (.next after)) :
    Agrees after (MoveTrace.record (.step evm (.ok (.next after))) s) := by
  intro system
  have before : ¬Settled fork evm.state SYSTEM_ADDRESS :=
    fun held => system (stepRules_settledLe.step h _ held)
  have recorded : (MoveTrace.record (.step evm (.ok (.next after))) s).moves =
      s.moves ++ selfdestructMoves evm after := by
    simp only [MoveTrace.record]
    cases selfdestructMoves evm after <;> simp
  rw [recorded]
  rw [← start before]
  rcases stepRules_settledLe.toOrdinaryStepRules.step h with
    ⟨runs, _, eq, sd⟩ | ⟨other, -⟩
  · cases eq
    exact filterMap_loggedMove_selfdestructStep hfork runs sd
  · simp only [selfdestructMoves, other, false_and, ↓reduceIte, List.append_nil]
    exact sameMoves_step (fun code eq => before (eq ▸ hosts code)) other h

/-- A run keeps the callers' saved moves, and on success its trace agrees with the frame. -/
private def MovesEnd (saved : List (List LoggedMove)) (evm : Evm fork Meter) (s : MoveTrace) :
    Prop :=
  s.saved = saved ∧ (evm.error = none → Agrees evm s)

omit [GasMeter Meter] in
/-- A frame that ends as the trace says passes on its moves, or none on failure. -/
private theorem MovesEnd.passed {saved : List (List LoggedMove)} {evm : Evm fork Meter}
    {s : MoveTrace} (ended : MovesEnd saved evm s)
    (system : ¬Settled fork evm.state SYSTEM_ADDRESS) :
    (passedLogs evm).toList.filterMap loggedMove? = if evm.error.isSome then [] else s.moves := by
  unfold passedLogs
  split
  · rfl
  · exact ended.2 (Option.not_isSome_iff_eq_none.mp ‹_›) system

/-- Resuming appends exactly the moves that survive the child's outcome. -/
private theorem agrees_resume {evm caller child after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The caller runs code at a settled address and its trace agrees before the step.
    {s t : MoveTrace} (hosts : FrameHosts evm) (start : Agrees evm s)
    -- The step sends a message.
    (sent : step fork evm = .ok (.child caller message resume))
    -- The child preserves every settled account of its caller.
    (kept : SettledLe fork caller.state child.state)
    -- The child returns with the caller's moves still saved.
    (ended : MovesEnd (s.moves :: s.saved) child t)
    -- The caller resumes.
    (resumed : resume child = .ok after) :
    -- The resumed frame keeps both properties.
    FrameHosts after ∧ Agrees after (MoveTrace.record (.ended child) t) := by
  have same := sameContext_of_step_eq_child sent resumed
  have rules := (stepRules_settledLe.and stepRules_messageCode).step sent
  have settled := rules.1.1.trans kept
  constructor
  · apply hosts.of_rel
    rw [same.state, state_incorporateChild, same.message, message_incorporateChild,
      same.code, code_incorporateChild]
    exact ⟨settled, rules.1.2⟩
  intro system
  rw [same.state, state_incorporateChild] at system
  have before : ¬Settled fork evm.state SYSTEM_ADDRESS := fun held => system (settled _ held)
  -- SELFDESTRUCT never sends a child message.
  have ordinary : ¬RunsSelfdestruct evm := by
    rcases stepRules_settledLe.toOrdinaryStepRules.step sent with ⟨-, _, eq, -⟩ | ⟨hs, -⟩
    · cases eq
    · exact hs
  have sentMoves : SameMoves evm caller :=
    (sameMoves_step (fun code eq => before (eq ▸ hosts code)) ordinary sent).1
  rw [same.logs, logs_incorporateChild, Array.toList_append, List.filterMap_append,
    show caller.substate.logs.toList.filterMap loggedMove? = _ from sentMoves,
    start before, ended.passed system]
  simp only [MoveTrace.record, ended.1]

/-- A run keeps the callers' saved moves, and on success its decoded logs equal its trace. -/
private theorem runFrameWith_moves [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork)
    {bound : Nat}
    {runChild : MessageRunnerIn (StateT MoveTrace (Except EvmError)) fork Meter bound}
    -- The runner supplies the same guarantee for each message sent by a step.
    (children : ∀ evm caller message resume lt s r, FrameHosts evm →
      step fork evm = .ok (.child caller message resume) →
      runChild caller message lt { moves := messageMoves message, saved := s } = .ok r →
      SettledLe fork caller.state r.1.val.state ∧ MovesEnd s r.1.val r.2)
    -- The frame starts within its gas bound, in agreement with the trace.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    {s : MoveTrace} (hosts : FrameHosts evm) (start : Agrees evm s)
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × MoveTrace}
    -- The observer sees every step and the end of every child.
    (run : runFrameWith (fun event => modify (MoveTrace.record event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    -- Each suspended caller keeps its list and a successful frame agrees with the trace.
    MovesEnd s.saved r.1.val r.2 := by
  induction h : measure evm using Nat.strongRecOn generalizing evm s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (MoveTrace.record event))
    (step fork) (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
      exact ⟨rfl, fun ok => by cases ok⟩
    · exact ih _ (step_decreases fork running hs) _ _
        (hosts.of_rel ((stepRules_settledLe.and stepRules_messageCode).step hs))
        (agrees_next hfork hosts start hs) run rfl
    · rename_i caller message resume
      obtain ⟨_, observed, run⟩ := Base.stateT_bind_eq_ok run
      cases observed
      obtain ⟨⟨⟨child, used⟩, t⟩, hr, run⟩ := Base.stateT_bind_eq_ok run
      obtain ⟨_, closed, run⟩ := Base.stateT_bind_eq_ok run
      cases closed
      obtain ⟨kept, ended⟩ := children _ _ _ _ _ (s.moves :: s.saved) _ hosts hs hr
      have pop : (MoveTrace.record (.ended child) t).saved = s.saved := by
        have saved : t.saved = s.moves :: s.saved := ended.1
        simp only [MoveTrace.record, saved]
      dsimp only at run
      cases resumed : resume child with
      | error e =>
        -- A failure to resume halts the parent, whose caller will discard its entire list.
        rw [runFrameWith_match_error resumed] at run
        by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
        exact ⟨pop, fun ok => by cases ok⟩
      | ok after =>
        rw [runFrameWith_match_ok resumed] at run
        obtain ⟨host, agree⟩ := agrees_resume hosts start hs kept ended resumed
        rw [← pop]
        exact ih _ ((step_decreases fork running hs).2 child _ used resumed) _ _
          host agree run rfl
  · simp only [running] at hm
    subst hm
    cases run
    exact ⟨rfl, fun _ => start⟩

/-! ## Calls and creations with an observer -/

/-- Rolling back on error keeps the saved moves of the callers. -/
private theorem MovesEnd.rollback {saved : List (List LoggedMove)} {evm : Evm fork Meter}
    {s : MoveTrace} (ended : MovesEnd saved evm s) (state : TransactionState) :
    MovesEnd saved (rollbackOnError state evm) s := by
  rcases rollbackOnError_cases state evm with ⟨failed, back⟩ | ⟨-, back⟩ <;> rw [back]
  · exact ⟨ended.1, fun ok => absurd ok (Option.isSome_iff_ne_none.mp failed)⟩
  · exact ended

/-- Observe calls and creations together, since init code runs as a call with the same gas. -/
private theorem process_moves [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork) (n : Nat) :
    -- The message holds the gas that the induction counts down.
    ∀ m : Message fork, m.gas = n →
    -- The call starts with no logs and runs code only at a settled address.
    (∀ (u : TransactionState) (v : Substate) (b : Meter) held saved r,
      Hosts fork m u → v.logs = #[] →
      processMessageWith (M := StateT MoveTrace (Except EvmError)) fork
        (fun e => modify (MoveTrace.record e)) m u v b held
          { moves := messageMoves m, saved } = .ok r → MovesEnd saved r.1.val r.2) ∧
    -- A creation starts at an address below the nonce limit.
    (∀ (u : TransactionState) (v : Substate) (b : Meter) held saved r,
      (u.getAccount m.currentTarget).nonce ≠ MAX_NONCE → v.logs = #[] →
      processCreateMessageWith (M := StateT MoveTrace (Except EvmError)) fork
        (fun e => modify (MoveTrace.record e)) m u v b held
          { moves := messageMoves m, saved } = .ok r → MovesEnd saved r.1.val r.2) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m gas
  refine (and_iff_left_of_imp ?_).mpr ?_
  rotate_left
  · intro u v b held saved r hosts empty wrapped
    rw [processMessageWith] at wrapped
    obtain ⟨r', run, rfl⟩ := Base.stateT_map_eq_ok_value wrapped
    clear wrapped
    dsimp only at run ⊢
    apply MovesEnd.rollback
    -- The entry transfer precedes every step, even when a precompile runs.
    split at run <;> rename_i ht <;>
      obtain ⟨⟨entry, mid⟩, first, run⟩ := Base.stateT_bind_eq_ok run
    case' isTrue =>
      obtain rfl := Base.stateT_liftExcept_state first
      have entered : Entered fork m u v entry _ :=
        .inr ⟨ht, Base.mapError_ok_iff.mp (Base.stateT_liftExcept_value first), rfl⟩
    case' isFalse =>
      cases first
      have entered : Entered fork m u v (startState fork m u) v := .inl ⟨ht, rfl, rfl⟩
    all_goals
      dsimp only at run
      have logs := filterMap_loggedMove_entered hfork entered empty
      rcases hp : precompileAddress fork m with _ | address
      · simp only [hp] at run
        refine runFrameWith_moves hfork (bound := m.gas)
          (fun evm caller child resume lt s result host sent h => ?_) _ held
          (fun code => (settledLe_entered entered).1.1 _ (hosts code)) (fun _ => logs) run
        have lower : child.gas < n := gas ▸ lt
        -- Erasing the observer gives the settled accounts of the ordinary run.
        cases target : child.target <;> simp only [target] at h
        · have guard := step_eq_child_create_nonce_ne sent target
          have plain := processCreateMessageWith_modify (Meter := Meter) MoveTrace.record child
            caller.state caller.substate.child (GasMeter.start child.gas child.reservoir)
            (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
            { moves := messageMoves child, saved := s }
          rw [h] at plain
          exact ⟨settledLe_processCreateMessage guard (ended := result.1) plain.symm,
            (ih _ lower child rfl).2 _ _ _ _ _ _ guard rfl h⟩
        · have plain := processMessageWith_modify (Meter := Meter) MoveTrace.record child
            caller.state caller.substate.child (GasMeter.start child.gas child.reservoir)
            (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))
            { moves := messageMoves child, saved := s }
          rw [h] at plain
          exact ⟨settledLe_processMessage (ended := result.1) plain.symm,
            (ih _ lower child rfl).1 _ _ _ _ _ _
              (step_eq_child_hosts host sent (by simp [target])) rfl h⟩
      -- A precompile neither sends a child nor changes the logs.
      · simp only [hp] at run
        split at run
        · cases run
          exact ⟨rfl, fun _ _ => logs⟩
        generalize hx : processMessageWith.match_1 _ _ _ _ _ = act at run
        split at hx <;> rename_i hr <;> subst act
        · cases run
          refine ⟨rfl, fun _ _ => ?_⟩
          dsimp only
          rw [(staticStep_runPrecompile hr).logs]
          first | rw [ite_eq_left ht] | rw [ite_eq_right ht]
          exact logs
        · cases run
          exact ⟨rfl, fun _ _ => logs⟩
  intro call u v b held saved r guard empty run
  obtain ⟨a, last⟩ := r
  rw [processCreateMessageWith] at run
  obtain ⟨⟨prepared, mid⟩, first, run⟩ := Base.stateT_bind_eq_ok run
  obtain rfl := Base.stateT_liftExcept_state first
  have prep := Base.stateT_liftExcept_value first
  have nonce := nonce_ne_zero_prepareCreation guard prep (Nat.le_trans (by decide) hfork)
  have hosts : Hosts fork m prepared := fun _ => settled_of_getAccount (.inl nonce)
  obtain ⟨⟨⟨evm, used⟩, t⟩, h, dep⟩ := Base.stateT_bind_eq_ok run
  have ended : MovesEnd saved evm t := call _ _ _ _ _ _ hosts empty h
  dsimp only at dep
  -- A failure during code deposit discards the moves even if the init code succeeded.
  obtain ⟨after, hd, dep⟩ := processCreateMessageWith_match_eq_ok (fun _ _ => rfl) dep
  cases dep
  refine ⟨ended.1, fun ok system => ?_⟩
  rcases depositCode_cases_error hd with ⟨-, failed⟩ | ⟨success, -, same, kept⟩
  · exact absurd ok failed
  · change after.substate.logs.toList.filterMap loggedMove? = last.moves
    rw [same]
    apply ended.2 success
    intro settled
    apply system
    rcases kept with eq | coded
    · exact eq.symm ▸ settled
    · have plain : processMessage fork m prepared v b held = .ok ⟨evm, used⟩ := by
        rw [← processMessageWith_modify MoveTrace.record _ _ _ _ _
          { moves := messageMoves m, saved }, h]
        rfl
      have kept := ((processMessage_logged hfork n).1 m prepared v b held gas _ plain hosts).1
      exact settledLe_initCode nonce kept coded _ settled

/-- From Glamsterdam, a call with fresh logs passes on exactly its committed moves. -/
theorem processMessageWith_loggedMoves [LawfulGasMeter Meter]
    -- EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {saved : List (List LoggedMove)} {r}
    -- Code runs only at an address with a nonce or code.
    (hosts : Hosts fork message state)
    -- The frame starts with no logs.
    (empty : substate.logs = #[])
    -- Observe the run from its entry transfer.
    (h : processMessageWith (M := StateT MoveTrace (Except EvmError)) fork
      (fun event => modify (MoveTrace.record event)) message state substate meter held
      { moves := messageMoves message, saved } = .ok r)
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork r.1.val.state SYSTEM_ADDRESS) :
    -- Only a successful message passes on its moves, in order.
    (passedLogs r.1.val).toList.filterMap loggedMove? =
      if r.1.val.error.isSome then [] else r.2.moves :=
  ((process_moves hfork _ message rfl).1 _ _ _ _ _ _ hosts empty h).passed system

/-- From Glamsterdam, a creation with fresh logs passes on exactly its committed moves. -/
theorem processCreateMessageWith_loggedMoves [LawfulGasMeter Meter]
    -- EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {saved : List (List LoggedMove)} {r}
    -- The new address can start with an increased nonce.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The frame starts with no logs.
    (empty : substate.logs = #[])
    -- Observe the run from its entry transfer.
    (h : processCreateMessageWith (M := StateT MoveTrace (Except EvmError)) fork
      (fun event => modify (MoveTrace.record event)) message state substate meter held
      { moves := messageMoves message, saved } = .ok r)
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork r.1.val.state SYSTEM_ADDRESS) :
    -- Only a successful message passes on its moves, in order.
    (passedLogs r.1.val).toList.filterMap loggedMove? =
      if r.1.val.error.isSome then [] else r.2.moves :=
  ((process_moves hfork _ message rfl).2 _ _ _ _ _ _ guard empty h).passed system

end EthLib.Execution.Evm
