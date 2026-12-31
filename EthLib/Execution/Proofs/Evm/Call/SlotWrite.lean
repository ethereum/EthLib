module

public import EthLib.Execution.Proofs.Evm.Call.ChildGas
public import EthLib.Execution.Proofs.Evm.Call.StorageAway
public import EthLib.Execution.Proofs.Evm.Call.StorageInvariant

/-!
# Proofs: only an SSTORE at a contract changes a slot of its storage

Take an account that holds a given code, and one slot of its storage.

Every step keeps the code of the account, and the slot unless it is an SSTORE at the account.

A frame at the account may run another code, as after DELEGATECALL: the run still keeps the code.

So a run in which no such SSTORE changes the slot keeps it, and so does a call of the code.

No frame of the run may output a code that collides with the given code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address} {code : ByteArray}
  {key : Bytes32}

/-- The frame runs at `address`, and its next step is an SSTORE that changes the slot `key`. -/
def SlotWrite (address : Address) (key : Bytes32) (frame : Evm fork Meter) : Prop :=
  frame.message.currentTarget = address ∧
    (∃ within : frame.pc < frame.code.size,
      Op.ofByte fork frame.code[frame.pc] = some .sstore) ∧
    ∃ after, step fork frame = .ok (.next after) ∧
      after.state.getStorage address key ≠ frame.state.getStorage address key

/-! ## The code of the account over a whole run -/

/-- Each step of each frame keeps the account that holds `code`, whatever account the frame is at.

SSTORE changes only the storage of the account of its frame, and no step writes code there. -/
theorem stepRules_holdsCode (hyp : CodeHyp code) :
    StepRules fork (fun a b : Evm fork Meter =>
      HoldsCode address code a.state → HoldsCode address code b.state) where
  trans hab hbc hold := hbc (hab hold)
  static h hold := (keepsAt_staticStep h hold).1
  sstore _ _ _ _ h hold :=
    ⟨by simp only [advance, getAccount, getAccountOptional_setStorage h]; exact hold.1,
      (getCode_setStorage h _).trans hold.2⟩
  tstore _ _ _ _ hold := ((KeepsAt.of_eq rfl (fun _ => rfl) rfl) hold).1
  log _ hs _ _ _ hold := hs ▸ hold
  selfdestruct _ _ h hold := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact (keepsAt_selfdestructTransfer hyp run.stateOk hold).1
  incrementNonce _ _ _ h hold := (keepsAt_incrementNonce hyp h hold).1
  incorporate h hold := by rw [state_incorporateChild]; exact h hold

/-- A start that is a creation goes to an address other than `address` and runs no account's code.

Every creation that a frame sends does both when the account at `address` holds code. -/
def BurnStart.CreatesAway (address : Address) : BurnStart fork Meter → Prop
  | .create message _ _ _ => message.currentTarget ≠ address ∧ message.codeAddress = none
  | .frame _ | .body _ | .call _ _ _ _ => True

/-- A creation that a step sends goes to another address, and runs the code of no account. -/
theorem BurnStart.createsAway_child (hyp : CodeHyp code) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (hold : HoldsCode address code evm.state) :
    (BurnStart.child caller message).CreatesAway address := by
  cases htarget : message.target with
  | some _ => simp only [BurnStart.child, htarget, BurnStart.CreatesAway]
  | none =>
    simp only [BurnStart.child, htarget, BurnStart.CreatesAway]
    refine ⟨fun hat => ?_, step_eq_child_codeAddress h htarget⟩
    have deployable := step_eq_child_deployable h htarget
    rw [hat, hold.not_deployable hyp] at deployable
    cases deployable

/-- A certified run keeps the account that holds `code`, frames at that account included.

No frame of the run may output a code that collides with `code`. -/
theorem RunBurns.holdsCode (hyp : CodeHyp code) {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    -- No frame that the run reaches outputs a code that collides with `code`.
    (apart : NoCollision code start)
    -- A run that starts as a creation goes to another address.
    (away : start.CreatesAway address)
    -- The account at `address` holds `code` at the start.
    (hold : HoldsCode address code start.state) :
    -- It still holds `code` at the end.
    HoldsCode address code ended.state := by
  let T := stepRules_holdsCode (fork := fork) (Meter := Meter) (address := address) hyp
  induction h with
  | stopped | skipPrecompile => exact hold
  | halt | failedResume => exact T.static (staticStep_exceptionalHalt _ _) hold
  | precompile _ _ hrun => exact T.static (staticStep_runPrecompile hrun) hold
  | next running hstep _ ih =>
    exact ih (fun r hr => apart r (.next running hstep hr)) trivial (T.step hstep hold)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    have there := ihRun (fun r hr => apart r (.childRun running hstep hr))
      (BurnStart.createsAway_child hyp hstep hold)
      (by rw [BurnStart.state_child]; exact (T.step hstep).1 hold)
    have same : after.state = child.state := by
      rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    exact ihTail (fun r hr => apart r (.childTail running hstep run resumed hr)) trivial
      (by simp only [BurnStart.state]; rw [same]; exact there)
  | bodyFrame selected _ ih => exact ih (fun r hr => apart r (.body selected hr)) trivial hold
  | @call message state entry substate entrySubstate meter ended burns entered _ parent ih =>
    have inside := ih (fun r hr => apart r (.call entered hr)) trivial
      ((keepsAt_entered hyp entered hold).1)
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact (keepsAt_restoreTxState parent hold).1
    · exact inside
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact (keepsAt_restoreTxState parent hold).1
  | @createKeep message state prepared substate meter evm after burns preparation run deposit _
      ih =>
    have callApart : NoCollision code (.call message prepared substate meter) :=
      fun r hr => apart r (.create preparation hr)
    have prepared_hold := (keepsAt_prepareCreation hyp preparation (Ne.symm away.1) hold).1
    have blockState : evm.state.blockState = state.blockState := by
      refine Eq.trans ?_ (blockState_prepareCreation preparation)
      cases run with
      | call _ _ same => rw [blockState_rollbackOnError]; exact same
    exact (goodAt_depositCode (Inv := fun _ => True) hyp run run.message_eq blockState callApart
      away.2 away.1 ⟨hold, trivial⟩ ⟨ih callApart trivial prepared_hold, trivial⟩ deposit).1

/-! ## The steps other than SSTORE -/

/-- The frame that a step gives keeps the account that holds `code`, and its whole storage. -/
private def ResultKeepsAt (address : Address) (code : ByteArray) (evm : Evm fork Meter) :
    StepResult fork Meter → Prop
  | .next after => KeepsAt address code evm.state after.state
  | .child caller _ _ => KeepsAt address code evm.state caller.state

omit [GasMeter Meter] in
private theorem ResultKeepsAt.lift {evm e : Evm fork Meter} {result : StepResult fork Meter}
    (one : KeepsAt address code evm.state e.state) (h : ResultKeepsAt address code e result) :
    ResultKeepsAt address code evm result := by
  cases result with
  | next _ => exact one.trans h
  | child _ _ _ => exact one.trans h

private theorem keepsAt_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    ResultKeepsAt address code evm result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl⟩
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact keepsAt_staticStep ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
      (staticStep_skipCall hs))
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
      exact keepsAt_staticStep ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
        (staticStep_skipCall hs))
    · cases h
      exact keepsAt_staticStep pre

private theorem keepsAt_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    ResultKeepsAt address code evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
      exact (keepsAt_finishCall h).lift (keepsAt_staticStep (s4.trans (staticStep_payCall h5)))
    · exact keepsAt_staticStep (s4.trans (staticStep_exceptionalHalt _ _))
  · exact keepsAt_staticStep (s3.trans (staticStep_exceptionalHalt _ _))

private theorem keepsAt_launchCreate (hyp : CodeHyp code) {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : CreateScheme} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) :
    ResultKeepsAt address code evm result := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  have pre : StaticStep evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    (StaticStep.of_sameContext (sameContext_returnData evm .empty)).trans
      (staticStep_recordAccountRead _ _)
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact keepsAt_staticStep (pre.trans (staticStep_skipCall hs))
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  have c0 := (pre.trans (staticStep_accessAddress _ target)).trans
    (staticStep_recordAccountRead _ target)
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, hst, hr⟩ := bind_ok_iff.mp hr
    have c2 : StaticStep evm e2 := c0.trans (.of_sameContext
      ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
    have raised : KeepsAt address code evm.state state :=
      (keepsAt_staticStep c2).trans (keepsAt_incrementNonce hyp (mapError_ok_iff.mp hst))
    split at hr
    · cases hr
      exact raised
    · obtain ⟨e3, h3, hr⟩ := bind_ok_iff.mp hr
      cases hr
      exact raised.trans (keepsAt_staticStep (.of_sameContext
        ((sameContext_refillStateGas { e2 with state } _).trans
          ((pushWord_sameContext h3).trans ⟨rfl, rfl, rfl, rfl⟩))))
  · exact keepsAt_staticStep (c0.trans (staticStep_exceptionalHalt _ _))

private theorem keepsAt_createStep (hyp : CodeHyp code) {createKind : CreateKind}
    {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : createStep createKind evm = .ok result) : ResultKeepsAt address code evm result := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  exact (keepsAt_launchCreate hyp launched).lift
    (keepsAt_staticStep (.of_sameContext run.sameContext))

/-- Each step that sends a message keeps the account that holds `code`, in the caller it gives. -/
private theorem keepsAt_step_eq_child (hyp : CodeHyp code) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    KeepsAt address code evm.state caller.state := by
  rcases step_eq_child_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact keepsAt_callStep (address := address) (code := code) h
  · exact keepsAt_createStep (address := address) hyp h

/-- An instruction other than SSTORE keeps the account that holds `code`, and its storage. -/
private theorem keepsAt_instruction (hyp : CodeHyp code) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (other : op ≠ .sstore) (hrun : instruction fork op = some run) (h : run evm = .ok after) :
    KeepsAt address code evm.state after.state := by
  apply instruction_cases hrun <;> intro hf
  · exact keepsAt_staticStep (.of_sameContext (stackOnlyStep_sameContext hf h))
  · exact keepsAt_staticStep (.of_sameContext (controlFlowStep_sameContext hf h))
  · exact keepsAt_staticStep (.of_sameContext (memoryDataStep_sameContext hf h))
  · exact keepsAt_staticStep (staticStep_returnOpStep hf h)
  · exact keepsAt_staticStep (.of_sameContext (environmentStep_sameContext hf h))
  · exact keepsAt_staticStep (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact keepsAt_staticStep (staticStep_sloadStep h)
    case sstore => exact absurd rfl other
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact keepsAt_staticStep (.of_sameContext (tloadStep_sameContext h))
    · obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · cases h
        exact (keepsAt_staticStep (.of_sameContext ((popWord_sameContext h1).trans
          ((popWord_sameContext h2).trans (chargeGas_sameContext h3))))).trans
          (.of_eq rfl (fun _ => rfl) rfl)
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    rw [hs]
    exact .refl _
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨word, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ :=
      selfdestructStep_eq_ok h
    · obtain ⟨ran, rfl⟩ := finishSelfdestruct_steps finished
      exact (keepsAt_staticStep hpaid).trans (keepsAt_selfdestructTransfer hyp ran.stateOk)
    · obtain ⟨error, rfl⟩ := halted
      exact keepsAt_staticStep (hpaid.trans (staticStep_exceptionalHalt _ _))

/-- A step that writes no slot with an SSTORE at `address` keeps the slot `key` there. -/
private theorem getStorage_step (hyp : CodeHyp code) {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) (hold : HoldsCode address code evm.state)
    (quiet : ¬SlotWrite address key evm) :
    after.state.getStorage address key = evm.state.getStorage address key := by
  by_cases at_ : evm.message.currentTarget = address
  · rcases step_eq_ok_iff.mp h with ⟨-, same⟩ |
        ⟨within, op, decoded, ⟨run, _, hrun, hr, same⟩ | ⟨run, -, hrun, hr⟩⟩
    · cases same
      rfl
    · cases same
      by_cases writes : op = .sstore
      · subst writes
        exact Classical.byContradiction fun changed =>
          quiet ⟨at_, ⟨within, decoded⟩, after, h, changed⟩
      · exact congrFun (keepsAt_instruction hyp writes hrun hr hold).2 key
    · have kept : ResultKeepsAt address code evm (.next after) := by
        rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact keepsAt_callStep hr
        · exact keepsAt_createStep hyp hr
      exact congrFun (kept hold).2 key
  · exact congrFun ((((stepRules_keepsAt (fork := fork) (Meter := Meter) (address := address)
      hyp).step h).2 at_) hold).2 key

/-! ## A run and a call -/

/-- A run in which no SSTORE at `address` changes the slot `key` keeps that slot.

No frame of the run may output a code that collides with `code`, which the account holds. -/
theorem RunBurns.getStorage_eq_of_noSlotWrite (hyp : CodeHyp code)
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    (h : RunBurns fork Meter start ended log)
    -- No frame of the run outputs a colliding code or writes the slot with an SSTORE.
    (quiet : ReachesAll (fun e => ¬Collides code e.output ∧ ¬SlotWrite address key e) start)
    -- A run that starts as a creation goes to another address.
    (away : start.CreatesAway address)
    -- The account at `address` holds `code` at the start.
    (hold : HoldsCode address code start.state) :
    -- The slot holds the same word at the end.
    ended.state.getStorage address key = start.state.getStorage address key := by
  let T := stepRules_holdsCode (fork := fork) (Meter := Meter) (address := address) hyp
  have ofKeeps : ∀ {a b : TransactionState}, KeepsAt address code a b → HoldsCode address code a →
      b.getStorage address key = a.getStorage address key := fun k hold => congrFun (k hold).2 key
  induction h with
  | stopped | skipPrecompile => rfl
  | halt | failedResume => exact ofKeeps (keepsAt_staticStep (staticStep_exceptionalHalt _ _)) hold
  | precompile _ _ hrun => exact ofKeeps (keepsAt_staticStep (staticStep_runPrecompile hrun)) hold
  | next running hstep _ ih =>
    exact (ih (fun r hr => quiet r (.next running hstep hr)) trivial (T.step hstep hold)).trans
      (getStorage_step hyp hstep hold (quiet _ (.here _)).2)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    have childQuiet : ReachesAll (fun e => ¬Collides code e.output ∧ ¬SlotWrite address key e)
        (BurnStart.child caller message) := fun r hr => quiet r (.childRun running hstep hr)
    have childAway := BurnStart.createsAway_child hyp hstep hold
    have callerHold : HoldsCode address code (BurnStart.child caller message).state := by
      rw [BurnStart.state_child]
      exact (T.step hstep).1 hold
    have same : after.state = child.state := by
      rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    have there := run.holdsCode hyp (fun r hr => (childQuiet r hr).1) childAway callerHold
    have inside := ihRun childQuiet childAway callerHold
    have tail := ihTail (fun r hr => quiet r (.childTail running hstep run resumed hr)) trivial
      (by simp only [BurnStart.state]; rw [same]; exact there)
    rw [BurnStart.state_child] at inside
    simp only [BurnStart.state] at tail ⊢
    rw [tail, same, inside]
    exact ofKeeps (keepsAt_step_eq_child hyp hstep) hold
  | bodyFrame selected _ ih => exact ih (fun r hr => quiet r (.body selected hr)) trivial hold
  | @call message state entry substate entrySubstate meter ended burns entered _ parent ih =>
    have k := keepsAt_entered (address := address) hyp entered
    have inside := ih (fun r hr => quiet r (.call entered hr)) trivial (k hold).1
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact ofKeeps (keepsAt_restoreTxState parent) hold
    · exact inside.trans (ofKeeps k hold)
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact ofKeeps (keepsAt_restoreTxState parent) hold
  | @createKeep message state prepared substate meter evm after burns preparation run deposit _
      ih =>
    have callQuiet : ReachesAll (fun e => ¬Collides code e.output ∧ ¬SlotWrite address key e)
        (.call message prepared substate meter) := fun r hr => quiet r (.create preparation hr)
    have k := keepsAt_prepareCreation hyp preparation (Ne.symm away.1)
    have blockState : evm.state.blockState = state.blockState := by
      refine Eq.trans ?_ (blockState_prepareCreation preparation)
      cases run with
      | call _ _ same => rw [blockState_rollbackOnError]; exact same
    have ended := run.holdsCode hyp (fun r hr => (callQuiet r hr).1) trivial (k hold).1
    exact (goodAt_depositCode (Inv := fun s => s key = state.getStorage address key) hyp run
      run.message_eq blockState (fun r hr => (callQuiet r hr).1) away.2 away.1 ⟨hold, rfl⟩
      ⟨ended, (ih callQuiet trivial (k hold).1).trans (ofKeeps k hold)⟩ deposit).2

variable [LawfulGasMeter Meter]

/-- Each call of `code` at `address` keeps the slot `key`, unless an SSTORE there changes it.

No frame of the run of the call may output a code that collides with `code`. -/
theorem framesKeepCodeOn_of_noSlotWrite (hyp : CodeHyp code) (value : U256) :
    FramesKeepCodeOn address code fork Meter (fun storage => storage key = value)
      (fun e => ¬Collides code e.output ∧ ¬SlotWrite address key e) := by
  intro bound runChild runs message state substate meter after within _ _ _ _ good quiet hrun _
  obtain ⟨log, run⟩ := runBurns_runFrame
    (fun caller message lt ended h => runBurns_of_childGoodOn (runs caller message lt ended h)) hrun
  refine ⟨run.holdsCode hyp (fun r hr => (quiet r hr).1) trivial good.1, ?_⟩
  exact (run.getStorage_eq_of_noSlotWrite hyp quiet trivial good.1).trans good.2

end EthLib.Execution.Evm
