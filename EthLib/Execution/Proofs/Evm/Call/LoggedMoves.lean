module

public import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
public import EthLib.Execution.Proofs.Evm.Call.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.TransferLog
public import EthLib.Execution.Proofs.Evm.Call.Supply

/-!
# Proofs: the transfer logs of a message give the change of every balance

From Glamsterdam, a message or SELFDESTRUCT that moves a positive amount elsewhere logs it.

[EIP-7708][e7708] specifies this log.

So the logs that a call or a creation passes on say how the balance of every address changed.

That needs the system address to end with nonce 0 and no code.

Code that runs there could write a log that reads as a transfer log.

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

/-- An instruction other than SELFDESTRUCT records no move, unless the system address runs it. -/
private theorem sameMoves_instruction {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (ordinary : op ≠ .selfdestruct) (other : evm.message.currentTarget ≠ SYSTEM_ADDRESS)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : SameMoves evm after := by
  apply instruction_cases hrun <;> intro hf
  · exact .of_logs (stackOnlyStep_sameContext hf h).logs
  · exact .of_logs (controlFlowStep_sameContext hf h).logs
  · exact .of_logs (memoryDataStep_sameContext hf h).logs
  · exact .of_logs (logs_returnOpStep hf h)
  · exact .of_logs (environmentStep_sameContext hf h).logs
  · exact .of_logs (logs_accountStep hf h)
  · exact .of_logs (logs_storageStep hf h)
  · exact .of_logs (logs_transientStorageStep hf h)
  -- LOG writes in the name of the account that runs, which is not the system address.
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, writer, -, -, -, -, written⟩ := logStep_eq_ok h
    simp [SameMoves, written, loggedMove?_of_address_ne (writer ▸ other)]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    exact absurd rfl ordinary
  · exact .of_logs (LogPrice.logs_frameStep hf h)
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact .of_logs (LogPrice.logs_setselfdelegateStep h)

/-- A call instruction records no move before its message runs. -/
private theorem sameMoves_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    result.Keeps SameMoves (fun _ _ _ => False) evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have popped := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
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
      unfold finishCall finishCallUsing at h
      split at h
      · cases h
      dsimp only at h
      split at h
      · obtain ⟨after, skipped, rfl⟩ := Base.map_ok_iff.mp h
        exact SameMoves.of_logs ((staticStep_skipCall skipped).logs.trans paid)
      unfold genericCall at h
      split at h
      · obtain ⟨after, skipped, rfl⟩ := Base.map_ok_iff.mp h
        exact SameMoves.of_logs ((staticStep_skipCall skipped).logs.trans paid)
      · cases h
        exact ⟨.of_logs paid, fun _ _ _ no => no.elim⟩
    · exact SameMoves.of_logs resolved.logs
  · exact SameMoves.of_logs accessed.logs

/-- CREATE and CREATE2 record no move before their message runs. -/
private theorem sameMoves_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    result.Keeps SameMoves (fun _ _ _ => False) evm := by
  obtain ⟨run, h⟩ := createStepUsing_run h
  have popped := run.sameContext.logs
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, skipped, rfl⟩ := Base.map_ok_iff.mp h
    exact SameMoves.of_logs ((staticStep_skipCall skipped).logs.trans popped)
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
      exact ⟨.of_logs paid, fun _ _ _ no => no.elim⟩
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact SameMoves.of_logs ((pushWord_sameContext h3).logs.trans paid)
  · exact SameMoves.of_logs accessed

/-- A step other than SELFDESTRUCT records no move, unless the system address runs code. -/
private theorem sameMoves_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (other : evm.code.size ≠ 0 → evm.message.currentTarget ≠ SYSTEM_ADDRESS)
    (ordinary : ¬RunsSelfdestruct evm) (h : step fork evm = .ok result) :
    result.Keeps SameMoves (fun _ _ _ => False) evm := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ |
    ⟨within, op, decoded, -, ⟨run, after, hop, hr, rfl⟩ | ⟨run, -, hcall, h⟩⟩
  · exact SameMoves.of_logs rfl
  · exact sameMoves_instruction (fun hsd => ordinary ⟨within, hsd ▸ decoded⟩)
      (other (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) within))) hop hr
  · rcases messageInstruction_eq_some hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact sameMoves_callStep h
    · exact sameMoves_createStep h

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

It must be of no frame transaction and start with no log.

It must leave the system address with nonce 0 and no code. -/
private def CallLogged (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  Hosts fork message state → message.txEnv.frame = none →
    CallSettled message state substate meter ended ∧
    (substate.logs = #[] → ¬Settled fork ended.state SYSTEM_ADDRESS →
      MovesLogged state #[] ended.state (passedLogs ended))

/-- What a creation gives, as for a call. -/
private def CreateLogged (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) (ended : Evm fork Meter) : Prop :=
  message.txEnv.frame = none → CreateSettled message state substate meter ended ∧
    (substate.logs = #[] → ¬Settled fork ended.state SYSTEM_ADDRESS →
      MovesLogged state #[] ended.state (passedLogs ended))

/-- From Glamsterdam, a step keeps what a run keeps, given that of the message it sends. -/
private theorem frameLogged_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hosts : FrameHosts evm)
    (plain : evm.message.txEnv.frame = none) (h : step fork evm = .ok result) :
    result.Keeps FrameLogged (ChildRelByKind CallLogged CreateLogged) evm := by
  have rules := (stepRules_settledStep (fork := fork) (Meter := Meter)).and stepRules_messageCode
  rcases rules.toFrameStepRules.step (C := fun caller _ child => SettledStep caller child)
      (fun hc => ⟨stepRules_settledStep.incorporate hc, message_incorporateChild _ _,
        code_incorporateChild _ _⟩) plain h with ⟨-, after, rfl, hsd⟩ | ⟨ordinary, frame⟩
  · exact ⟨rules.selfdestructStep hsd, fun _ => movesLogged_selfdestructStep hfork hsd⟩
  have balances := ((frameStepRules_balanceOf.step (C := fun _ _ _ => False)
    (fun no => no.elim) plain h).resolve_left fun hsd => ordinary hsd.1).2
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
    -- The message has the transaction of its caller, so it is of no frame transaction.
    have sentPlain : message.txEnv.frame = none := by
      rw [(env_of_step_eq_child h).2]
      exact plain
    -- The message starts with no log, and a call that runs code runs at a settled address.
    obtain ⟨settled, moved⟩ : SettledStep caller child ∧
        (¬Settled fork child.state SYSTEM_ADDRESS →
          MovesLogged caller.state #[] child.state (passedLogs child)) := by
      unfold ChildRelByKind ChildRel at ended
      split at ended
      · rename_i ht
        obtain ⟨settled, moved⟩ := ended (step_eq_child_hosts hosts h (by simp [ht])) sentPlain
        exact ⟨settled.1, moved rfl⟩
      · exact ⟨(ended sentPlain).1, (ended sentPlain).2 rfl⟩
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
    (ran : FrameHosts (startFrame message entry entrySubstate meter) ∧
        (startFrame message entry entrySubstate meter).message.txEnv.frame = none →
      FrameLogged (startFrame message entry entrySubstate meter) ended) :
    CallLogged message state substate meter (rollbackOnError state ended) := by
  intro hosts plain
  obtain ⟨⟨settled, same, -⟩, moved⟩ :=
    ran ⟨fun code => (settledLe_entered entered).1.1 _ (hosts code), plain⟩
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
  intro plain
  have dragon : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  -- The start of a creation gives its address a nonce.
  have nonce := nonce_ne_zero_prepareCreation guard started dragon
  obtain ⟨settled, moved⟩ := ran (fun _ => settled_of_getAccount (.inl nonce)) plain
  refine ⟨createSettled_depositCode guard started settled deposited, fun empty system => ?_⟩
  obtain ⟨⟨⟨-, nonces⟩, block⟩, target⟩ := settled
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
      -- The target of the creation has a nonce.
      have held : (evm.state.getAccount evm.message.currentTarget).nonce ≠ 0 := by
        rw [target]
        exact UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_lt_of_le
          (UInt64.pos_iff_ne_zero.mpr nonce) (nonces message.currentTarget))
      rcases kept with same | coded | ⟨codeHash, -, adopted⟩
      · rw [same]
        exact ⟨.refl _, fun _ => rfl⟩
      · exact ⟨settledLe_setCode (fun _ => held) coded, TransactionState.balanceOf_setCode coded⟩
      -- From Hegotá, an adopted indicator changes only the code hash of the target.
      · rw [adopted]
        refine ⟨fun address settled =>
          settledLe_adoptCode evm.state _ codeHash (fun _ => .inl held) address settled,
          fun address => ?_⟩
        unfold TransactionState.balanceOf TransactionState.getAccount
        rw [TransactionState.getAccountOptional_clearPendingCode]
        by_cases same : address = evm.message.currentTarget
        · subst same
          rw [TransactionState.getAccountOptional_adoptCode_self]
          cases evm.state.getAccountOptional evm.message.currentTarget <;> rfl
        · rw [TransactionState.getAccountOptional_adoptCode_of_ne _ _ same]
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
  processMessage_rel_guarded_byKind (R := FrameLogged)
    (Inv := fun evm => FrameHosts evm ∧ evm.message.txEnv.frame = none)
    (fun evm => .of_static (.refl evm)) .trans
    (fun inv kept => ⟨inv.1.of_rel ⟨kept.1.1.1.1, kept.1.2⟩, by rw [kept.1.2.1]; exact inv.2⟩)
    (fun evm error _ => .of_static (staticStep_exceptionalHalt evm error))
    (fun inv h => frameLogged_step hfork inv.1 inv.2 h)
    (fun _ _ => .of_static (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => .of_static (staticStep_runPrecompile h))
    (callLogged_rollbackOnError hfork) (createLogged_depositCode hfork) n

/-- From Glamsterdam, the transfer logs that a call passes on give every balance change.

The call must be of no frame transaction, and start with no log.

It must run code only at an address that has a nonce or code.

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
    -- The call is of no frame transaction, where APPROVE may pay without a log.
    (plain : message.txEnv.frame = none)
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
    hosts plain).2 empty system address

/-- From Glamsterdam, the transfer logs that a creation passes on give every balance change.

The creation must be of no frame transaction, and start with no log.

Its address must have a nonce below the greatest.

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
    -- The creation is of no frame transaction, where APPROVE may pay without a log.
    (plain : message.txEnv.frame = none)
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
    guard plain).2 empty system address

end EthLib.Execution.Evm
