module

public import EthLib.Execution.Proofs.Evm.Call.StorageAway

/-!
# Proofs: a run that reaches no frame at an address keeps its transient storage

A run of a call or a creation reaches the frames that its certificate steps through.

Within a run, only TSTORE writes transient storage, at the current target of its frame.

A rollback only restores an earlier state.

When no reached frame runs at an address, the transient storage of that address stays unchanged.

That holds at every reached frame and at the end of the run, including after rollbacks.

Source: [EIP-1153, Specification][eip1153].

[eip1153]: https://eips.ethereum.org/EIPS/eip-1153#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (Account StateError TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-! ## Writes outside a frame at the address -/

/-- A change to an account keeps every slot of transient storage. -/
private theorem transientStorage_modifyState {tx tx' : TransactionState} {target : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork target f = .ok tx') :
    tx'.transientStorage = tx.transientStorage := by
  obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- A move of ether keeps every slot of transient storage. -/
private theorem transientStorage_moveEther {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') :
    tx'.transientStorage = tx.transientStorage := by
  obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (transientStorage_modifyState h2).trans (transientStorage_modifyState h1)

/-- Setting code on an account keeps every slot of transient storage. -/
private theorem transientStorage_setCode {tx tx' : TransactionState} {target : Address}
    {code : ByteArray} (h : tx.setCode fork target code = .ok tx') :
    tx'.transientStorage = tx.transientStorage := by
  have hmod := transientStorage_modifyState h
  dsimp only [storeCode] at hmod
  split at hmod <;> exact hmod

/-- The balance transfer of SELFDESTRUCT keeps every slot of transient storage. -/
private theorem transientStorage_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.transientStorage = tx.transientStorage := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (transientStorage_modifyState h).trans (transientStorage_moveEther h1)
    · cases h
      exact transientStorage_moveEther h1
  · obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (transientStorage_modifyState h).trans (transientStorage_modifyState h1)

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps every slot of transient storage. -/
private theorem transientStorage_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.transientStorage = evm.state.transientStorage := by
  obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
  exact transientStorage_selfdestructTransfer hst

/-- Preparing an account for creation keeps every slot of transient storage. -/
private theorem transientStorage_prepareCreation {target : Address} {tx tx' : TransactionState}
    (h : prepareCreation fork tx target = .ok tx') :
    tx'.transientStorage = tx.transientStorage := by
  unfold prepareCreation at h
  dsimp only at h
  split at h
  · exact (transientStorage_modifyState (Base.mapError_ok_iff.mp h)).trans rfl
  · cases h
    rfl

/-- Entering a message keeps the transient storage of every address. -/
theorem getTransientStorage_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (other : Address) (key : Bytes32) :
    entry.getTransientStorage other key = state.getTransientStorage other key := by
  have hstart : (startState fork message state).transientStorage = state.transientStorage := by
    unfold startState
    split
    · unfold touchAccount
      split <;> rfl
    · rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · simp [getTransientStorage, hstart]
  · simp [getTransientStorage, (transientStorage_moveEther moved).trans hstart]

omit [GasMeter Meter] in
/-- A static step keeps the transient storage of every address. -/
private theorem getTransientStorage_staticStep {a b : Evm fork Meter} (h : StaticStep a b)
    (other : Address) (key : Bytes32) :
    b.state.getTransientStorage other key = a.state.getTransientStorage other key :=
  (h.state other List.not_mem_nil).2.2 key

/-- A successful APPROVE keeps the transient storage of every address. -/
private theorem getTransientStorage_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (other : Address) (key : Bytes32) :
    after.state.getTransientStorage other key = evm.state.getTransientStorage other key :=
  rel_approveStep
    (P := fun a b => b.getTransientStorage other key = a.getTransientStorage other key)
    (fun _ => rfl)
    (fun hab hbc => hbc.trans hab)
    (fun hi => by simp [getTransientStorage, transientStorage_modifyState hi])
    (fun hb => by simp [getTransientStorage, transientStorage_modifyState hb])
    (fun hs => getTransientStorage_setStorage hs other key) h

/-- A successful SSTORE keeps the transient storage of every address. -/
private theorem getTransientStorage_sstoreStep {evm after : Evm fork Meter}
    (h : sstoreStep evm = .ok after) (other : Address) (key : Bytes32) :
    after.state.getTransientStorage other key = evm.state.getTransientStorage other key := by
  unfold Evm.sstoreStep at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  have c2 : StaticStep evm e2 :=
    .of_sameContext ((popWord_sameContext h1).trans (popWord_sameContext h2))
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · have ha := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)).trans
      (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes k))
    rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
      have m5 : StaticStep evm e5 :=
        ((c2.trans ha).trans (staticStep_refillSlotStateGas _ _ _ _)).trans
          ((StaticStep.of_sameContext (chargeGas_sameContext h4)).trans
            (staticStep_chargeSlotStateGas h5))
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (getTransientStorage_setStorage (Base.mapError_ok_iff.mp hst) other key).trans
          (getTransientStorage_staticStep m5 other key)
    · exact getTransientStorage_staticStep
        ((c2.trans ha).trans (staticStep_exceptionalHalt _ _)) other key

/-- A successful TSTORE at another account keeps the transient storage of `address`. -/
private theorem getTransientStorage_tstoreStep_of_ne {evm after : Evm fork Meter}
    (h : tstoreStep evm = .ok after) (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    after.state.getTransientStorage address key = evm.state.getTransientStorage address key := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  have c3 : SameContext evm e3 :=
    (popWord_sameContext h1).trans ((popWord_sameContext h2).trans (chargeGas_sameContext h3))
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    simp only [advance]
    rw [c3.message, c3.state]
    exact getTransientStorage_setTransientStorage_of_ne evm.state _ (.inl (Ne.symm hne))

/-- A successful SELFDESTRUCT keeps the transient storage of every address. -/
private theorem getTransientStorage_selfdestructStep {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) (other : Address) (key : Bytes32) :
    after.state.getTransientStorage other key = evm.state.getTransientStorage other key := by
  obtain ⟨_, -, paid, -, hpaid, -, -, ⟨_, finished⟩ | ⟨_, rfl⟩⟩ := selfdestructStep_eq_ok h
  · have hfin : after.state.getTransientStorage other key =
        paid.state.getTransientStorage other key := by
      simp [getTransientStorage, transientStorage_finishSelfdestruct finished]
    exact hfin.trans (getTransientStorage_staticStep hpaid other key)
  · exact getTransientStorage_staticStep
      (hpaid.trans (staticStep_exceptionalHalt _ _)) other key

/-- A successful SETSELFDELEGATE keeps the transient storage of every address. -/
private theorem getTransientStorage_setselfdelegateStep {evm after : Evm fork Meter}
    (h : Evm.setselfdelegateStep fork evm = .ok after) (other : Address) (key : Bytes32) :
    after.state.getTransientStorage other key = evm.state.getTransientStorage other key := by
  obtain ⟨-, word, _, _, _, e3, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  have c3 : SameContext evm e3 :=
    (popWord_sameContext h1).trans ((chargeGas_sameContext h2).trans (chargeGas_sameContext h3))
  obtain ⟨_, heq⟩ := selfDelegateState_eq e3.state e3.message.currentTarget (toAddressMasked word)
  rw [heq]
  simp only [c3.state, getTransientStorage]

/-- An instruction that sends no message keeps the transient storage of `address`.

Its frame is at another account. -/
private theorem getTransientStorage_instruction_of_ne {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after)
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    after.state.getTransientStorage address key = evm.state.getTransientStorage address key := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · rw [(stackOnlyStep_sameContext hf h).state]
  rcases orElse_eq_some hrun with hf | hrun
  · rw [(controlFlowStep_sameContext hf h).state]
  rcases orElse_eq_some hrun with hf | hrun
  · rw [(memoryDataStep_sameContext hf h).state]
  rcases orElse_eq_some hrun with hf | hrun
  · exact getTransientStorage_staticStep (staticStep_returnOpStep hf h) address key
  rcases orElse_eq_some hrun with hf | hrun
  · rw [(environmentStep_sameContext hf h).state]
  rcases orElse_eq_some hrun with hf | hrun
  · exact getTransientStorage_staticStep (staticStep_accountStep hf h) address key
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload =>
      subst hf
      exact getTransientStorage_staticStep (staticStep_sloadStep h) address key
    case sstore =>
      subst hf
      exact getTransientStorage_sstoreStep h address key
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · rw [(tloadStep_sameContext h).state]
    · exact getTransientStorage_tstoreStep_of_ne h hne key
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    rw [hs]
  rcases orElse_eq_some hrun with hf | hrun
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact getTransientStorage_selfdestructStep h address key
  rcases orElse_eq_some hrun with hf | hf
  · by_cases hop : op = .approve
    · subst hop
      simp only [frameStep] at hf
      split at hf
      · cases hf
        exact getTransientStorage_approveStep h address key
      · cases hf
    · rw [(frameStep_sameContext hf hop h).state]
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact getTransientStorage_setselfdelegateStep h address key

/-- The frame that a step result holds before any child runs. -/
private def StepResult.beforeChild : StepResult fork Meter → Evm fork Meter
  | .next after => after
  | .child caller _ _ => caller

/-- The end of a call instruction keeps the transient storage of every address. -/
private theorem getTransientStorage_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result)
    (other : Address) (key : Bytes32) :
    result.beforeChild.state.getTransientStorage other key =
      evm.state.getTransientStorage other key := by
  unfold Evm.finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl⟩
  split at h
  · obtain ⟨_, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact getTransientStorage_staticStep
      ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
        (staticStep_skipCall hs)) other key
  · unfold Evm.genericCall at h
    split at h
    · obtain ⟨_, hs, rfl⟩ := Base.map_ok_iff.mp h
      exact getTransientStorage_staticStep
        ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
          (staticStep_skipCall hs)) other key
    · cases h
      exact getTransientStorage_staticStep pre other key

/-- A call instruction keeps every transient storage slot up to its next frame or child. -/
private theorem getTransientStorage_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result)
    (other : Address) (key : Bytes32) :
    result.beforeChild.state.getTransientStorage other key =
      evm.state.getTransientStorage other key := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
  · obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
    · obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      exact (getTransientStorage_finishCall h other key).trans
        (getTransientStorage_staticStep (s4.trans (staticStep_payCall h5)) other key)
    · exact getTransientStorage_staticStep
        (s4.trans (staticStep_exceptionalHalt _ _)) other key
  · exact getTransientStorage_staticStep (s3.trans (staticStep_exceptionalHalt _ _)) other key

/-- Launching a creation keeps every transient storage slot up to its next frame or child. -/
private theorem getTransientStorage_launchCreate {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) (other : Address) (key : Bytes32) :
    result.beforeChild.state.getTransientStorage other key =
      evm.state.getTransientStorage other key := by
  unfold Evm.launchCreate launchCreateUsing at h
  dsimp only at h
  have pre : StaticStep evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    (StaticStep.of_sameContext (sameContext_returnData evm .empty)).trans
      (staticStep_recordAccountRead _ _)
  split at h
  · obtain ⟨_, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact getTransientStorage_staticStep (pre.trans (staticStep_skipCall hs)) other key
  obtain ⟨address', -, h⟩ := Base.bind_ok_iff.mp h
  have c0 : StaticStep evm (recordAccountRead (accessAddress (recordAccountRead
      { evm with returnData := .empty } evm.message.currentTarget) address').2 address') :=
    (pre.trans (staticStep_accessAddress _ address')).trans
      (staticStep_recordAccountRead _ address')
  rcases keepReads_eq_ok h with hr | ⟨_, rfl⟩
  · obtain ⟨_, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, hst, hr⟩ := Base.bind_ok_iff.mp hr
    have c2 : StaticStep evm e2 := c0.trans (.of_sameContext
      ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
    have hinc : state.getTransientStorage other key = evm.state.getTransientStorage other key := by
      have hm := transientStorage_modifyState (Base.mapError_ok_iff.mp hst)
      have heq : state.getTransientStorage other key = e2.state.getTransientStorage other key := by
        simp [getTransientStorage, hm]
      exact heq.trans (getTransientStorage_staticStep c2 other key)
    split at hr
    · cases hr
      exact hinc
    · obtain ⟨_, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      simp only [StepResult.beforeChild, advance, (pushWord_sameContext h3).state,
        (sameContext_refillStateGas _ _).state]
      exact hinc
  · exact getTransientStorage_staticStep (c0.trans (staticStep_exceptionalHalt _ _)) other key

/-- A creation instruction keeps every transient storage slot up to its next frame or child. -/
private theorem getTransientStorage_createStep {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result)
    (other : Address) (key : Bytes32) :
    result.beforeChild.state.getTransientStorage other key =
      evm.state.getTransientStorage other key := by
  obtain ⟨_, _, _, _, _, _, -, sc, -, -, -, launched⟩ := createStep_eq_ok h
  exact (getTransientStorage_launchCreate launched other key).trans (by rw [sc.state])

/-- A step in a frame at another account keeps the transient storage of `address`. -/
private theorem getTransientStorage_step_of_ne {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result)
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    result.beforeChild.state.getTransientStorage address key =
      evm.state.getTransientStorage address key := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · rename_i run hop
        cases hr : run evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          exact getTransientStorage_instruction_of_ne hop hr hne key
      · split at h
        · rename_i hcall
          rcases messageInstruction_eq_some hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact getTransientStorage_callStep h address key
          · exact getTransientStorage_createStep h address key
        · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    rfl

/-- A step that sends a child message keeps the transient storage of every address.

Only call and creation instructions send child messages, and neither writes transient storage. -/
theorem getTransientStorage_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (other : Address) (key : Bytes32) :
    caller.state.getTransientStorage other key = evm.state.getTransientStorage other key := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · rename_i run _
        cases hr : run evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after => simp [hr, Functor.map, Except.map] at h
      · split at h
        · rename_i hcall
          rcases messageInstruction_eq_some hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact getTransientStorage_callStep h other key
          · exact getTransientStorage_createStep h other key
        · cases h
  · simp [stopStep, Functor.map, Except.map] at h

/-! ## Runs -/

/-- A certified run that reaches no frame at `address` keeps the transient storage of `address`.

Only TSTORE in a frame at `address` writes there, and rollbacks restore an earlier state. -/
theorem RunBurns.getTransientStorage_eq_of_away {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (away : RunsAway address start) (key : Bytes32) :
    ended.state.getTransientStorage address key = start.state.getTransientStorage address key := by
  induction h with
  | stopped | skipPrecompile | verifierSkip => rfl
  | halt | failedResume | verifierHalt =>
    exact getTransientStorage_staticStep (staticStep_exceptionalHalt _ _) address key
  | precompile _ _ _ hrun =>
    exact getTransientStorage_staticStep (staticStep_runPrecompile hrun) address key
  | next running hstep _ ih =>
    have h1 := getTransientStorage_step_of_ne hstep (away _ (.here _)) key
    exact (ih (fun r hr => away r (.next running hstep hr))).trans h1
  | child running hstep run resumed _ ihRun ihTail =>
    have hc := getTransientStorage_step_child hstep address key
    have hrun := ihRun (fun r hr => away r (.childRun running hstep hr))
    rw [BurnStart.state_child] at hrun
    have htail := ihTail (fun r hr => away r (.childTail running hstep run resumed hr))
    have same := sameContext_of_step_eq_child hstep resumed
    simp only [BurnStart.state] at htail ⊢
    rw [same.state, state_incorporateChild] at htail
    exact htail.trans (hrun.trans hc)
  | bodyFrame selected _ _ ih =>
    exact ih (fun r hr => away r (.body selected hr))
  | @call _ state _ _ _ _ ended _ entered _ _ ih =>
    unfold rollbackOnError
    split
    · exact getTransientStorage_restoreTxState ended.state state address key
    · exact (ih (fun r hr => away r (.call entered hr))).trans
        (getTransientStorage_entered entered address key)
  | createRollback _ _ _ rolled _ _ =>
    rw [rolled]
    exact getTransientStorage_restoreTxState _ _ address key
  | @createKeep _ state prepared _ _ evm after _ preparation _ _ kept ih =>
    have hprep := transientStorage_prepareCreation preparation
    have hrun := ih (fun r hr => away r (.create preparation hr))
    have hstart : prepared.getTransientStorage address key =
        state.getTransientStorage address key := by
      simp [getTransientStorage, hprep]
    rcases kept with hk | hk
    · rw [hk]
      exact hrun.trans hstart
    · have hcode : after.state.getTransientStorage address key =
          evm.state.getTransientStorage address key := by
        simp [getTransientStorage, transientStorage_setCode hk]
      exact hcode.trans (hrun.trans hstart)

/-- Every frame reached by a run away from `address` keeps the transient storage of `address`.

That holds through every nested message, including frames after a message that failed. -/
theorem RunReaches.getTransientStorage_eq_of_away {start : BurnStart fork Meter}
    {reached : Evm fork Meter} (h : RunReaches fork Meter start reached)
    (away : RunsAway address start) (key : Bytes32) :
    reached.state.getTransientStorage address key =
      start.state.getTransientStorage address key := by
  induction h with
  | here => rfl
  | next running hstep _ ih =>
    exact (ih (fun r hr => away r (.next running hstep hr))).trans
      (getTransientStorage_step_of_ne hstep (away _ (.here _)) key)
  | childRun running hstep _ ih =>
    have hc := getTransientStorage_step_child hstep address key
    have hrun := ih (fun r hr => away r (.childRun running hstep hr))
    rw [BurnStart.state_child] at hrun
    exact hrun.trans hc
  | childTail running hstep run resumed _ ih =>
    have hc := getTransientStorage_step_child hstep address key
    have hchild := run.getTransientStorage_eq_of_away
      (fun r hr => away r (.childRun running hstep hr)) key
    rw [BurnStart.state_child] at hchild
    have same := sameContext_of_step_eq_child hstep resumed
    have htail := ih (fun r hr => away r (.childTail running hstep run resumed hr))
    simp only [BurnStart.state] at htail ⊢
    rw [same.state, state_incorporateChild] at htail
    exact htail.trans (hchild.trans hc)
  | body selected _ ih =>
    exact ih (fun r hr => away r (.body selected hr))
  | call entered _ ih =>
    exact (ih (fun r hr => away r (.call entered hr))).trans
      (getTransientStorage_entered entered address key)
  | create preparation _ ih =>
    have hprep := transientStorage_prepareCreation preparation
    exact (ih (fun r hr => away r (.create preparation hr))).trans
      (by simp only [BurnStart.state, getTransientStorage, hprep])

variable [LawfulGasMeter Meter]

/-- A call that reaches no frame at `address` keeps the transient storage of `address`. -/
theorem getTransientStorage_processMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.call message state substate meter)) (key : Bytes32) :
    ended.val.state.getTransientStorage address key = state.getTransientStorage address key := by
  obtain ⟨_, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held
    rfl ended h
  exact run.getTransientStorage_eq_of_away away key

/-- A creation that reaches no frame at `address` keeps the transient storage of `address`. -/
theorem getTransientStorage_processCreateMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.create message state substate meter)) (key : Bytes32) :
    ended.val.state.getTransientStorage address key = state.getTransientStorage address key := by
  obtain ⟨_, run⟩ := (processMessage_runBurns message.gas).2 message state substate meter held
    rfl ended h
  exact run.getTransientStorage_eq_of_away away key

end EthLib.Execution.Evm
