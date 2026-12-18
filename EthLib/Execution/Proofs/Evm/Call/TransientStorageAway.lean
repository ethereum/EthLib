module

public import EthLib.Execution.Proofs.Evm.Call.BurnRun
public import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: a run that reaches no frame at an address keeps its transient storage

A run of a call or a creation reaches the frames that its certificate steps through.

Within a run, only TSTORE writes transient storage, at the current target of its frame.

When no reached frame runs at an address, the transient storage of that address stays unchanged.

That holds at every reached frame and at the end of the run, including after rollbacks.

Source: [EIP-1153, Specification][eip1153].

[eip1153]: https://eips.ethereum.org/EIPS/eip-1153#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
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
  obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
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

/-! ## Steps -/

/-- Each step of a frame at another account keeps the transient storage of `address`.

The steps keep the message, so the frames on the way are not at `address` either. -/
theorem stepRules_transientStorageKept (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.getTransientStorage address key = a.state.getTransientStorage address key)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne key =>
    (hbc.2 (by rw [hab.1]; exact hne) key).trans (hab.2 hne key)⟩
  static h := ⟨h.message, fun _ key => getTransientStorage_staticStep h address key⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun _ key => getTransientStorage_setStorage h address key⟩
  -- TSTORE writes at the account of the frame, which is another one.
  tstore evm _ _ := ⟨rfl, fun hne _ =>
    getTransientStorage_setTransientStorage_of_ne evm.state _ (.inl (Ne.symm hne))⟩
  log _ hs _ hm _ := ⟨hm, fun _ _ => by rw [hs]⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun _ _ => by
    simp only [getTransientStorage, transientStorage_finishSelfdestruct h]⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ _ => by
    simp only [getTransientStorage, transientStorage_modifyState h]⟩
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    exact ⟨rfl, fun _ _ => by simp only [e, getTransientStorage]⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne key => by
    rw [state_incorporateChild]
    exact h.2 hne key⟩

/-- Each step keeps the transient storage of `address` when its frame is at another account.

APPROVE keeps the message and every transient storage slot. -/
private theorem keeps_step (address : Address) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    result.Keeps (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.getTransientStorage address key = a.state.getTransientStorage address key))
      (fun caller _ child => child.message = caller.message ∧
        (caller.message.currentTarget ≠ address → ∀ key,
          child.state.getTransientStorage address key =
            caller.state.getTransientStorage address key)) evm :=
  (stepRules_transientStorageKept address).step_of_approve
    (fun _ ha => ⟨(approveStep_eq_ok ha).2.1,
      fun _ key => getTransientStorage_approveStep ha address key⟩) h

/-- A step to the next frame, in a frame at another account, keeps the transient storage. -/
private theorem getTransientStorage_step_next {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) (hne : evm.message.currentTarget ≠ address)
    (key : Bytes32) :
    after.state.getTransientStorage address key = evm.state.getTransientStorage address key :=
  (keeps_step address h).2 hne key

/-- A step that sends a message, in a frame at another account, keeps the transient storage.

Only call and creation instructions send messages, and neither writes transient storage. -/
theorem getTransientStorage_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    caller.state.getTransientStorage address key = evm.state.getTransientStorage address key :=
  (keeps_step address h).1.2 hne key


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
    have h1 := getTransientStorage_step_next hstep (away _ (.here _)) key
    exact (ih (fun r hr => away r (.next running hstep hr))).trans h1
  | child running hstep run resumed _ ihRun ihTail =>
    have hc := getTransientStorage_step_child hstep (away _ (.here _)) key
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
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]
      exact hrun.trans hstart
    · have hcode : after.state.getTransientStorage address key =
          evm.state.getTransientStorage address key := by
        simp [getTransientStorage, transientStorage_setCode hk]
      exact hcode.trans (hrun.trans hstart)
    · have hcode : after.state.getTransientStorage address key =
          evm.state.getTransientStorage address key := by
        rw [hk]
        simp [getTransientStorage, TransactionState.clearPendingCode]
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
      (getTransientStorage_step_next hstep (away _ (.here _)) key)
  | childRun running hstep _ ih =>
    have hc := getTransientStorage_step_child hstep (away _ (.here _)) key
    have hrun := ih (fun r hr => away r (.childRun running hstep hr))
    rw [BurnStart.state_child] at hrun
    exact hrun.trans hc
  | childTail running hstep run resumed _ ih =>
    have hc := getTransientStorage_step_child hstep (away _ (.here _)) key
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
