module

public import EthLib.Execution.Proofs.Evm.Call.BurnRun
public import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: a run that reaches no frame at an address keeps its transient storage and vouches

A run of a call or a creation reaches the frames that its certificate steps through.

TSTORE and VOUCH each write their own store at the current target of the frame.

An account that no frame runs as keeps both stores throughout the run, including on rollback.

See [EIP-1153][eip1153] and [EIP-8565][eip8565].

[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch-storage

[eip1153]: https://eips.ethereum.org/EIPS/eip-1153#specification
-/

@[expose] public section

namespace EthLib.Execution.State.TransactionState

open EthLib.Base (Address Bytes32 U256)

/-- The two stores that a frame can write without changing persistent state. -/
private inductive LocalStore where
  | transient
  | vouch

/-- The transient or the vouch map. -/
private def LocalStore.select (store : LocalStore) (transient vouch : StorageMap) : StorageMap :=
  match store with
  | .transient => transient
  | .vouch => vouch

/-- Select one store for the common proof of isolation at other accounts. -/
private def localStore (tx : TransactionState) (store : LocalStore) : StorageMap :=
  store.select tx.transientStorage tx.vouchStorage

/-- The word of the selected store at an address and a key, 0 when unset. -/
private def localWord (tx : TransactionState) (store : LocalStore)
    (address : Address) (key : Bytes32) : U256 :=
  ((tx.localStore store).slot address key).getD 0

end EthLib.Execution.State.TransactionState

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (Account StateError TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-! ## Writes outside a frame at the address -/

/-- A change to an account keeps every slot of the selected store. -/
private theorem localStore_modifyState (store : LocalStore)
    {tx tx' : TransactionState} {target : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork target f = .ok tx') :
    tx'.localStore store = tx.localStore store := by
  obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- A move of ether keeps every slot of the selected store. -/
private theorem localStore_moveEther (store : LocalStore) {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') :
    tx'.localStore store = tx.localStore store := by
  obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (localStore_modifyState store h2).trans (localStore_modifyState store h1)

/-- Setting code on an account keeps every slot of the selected store. -/
private theorem localStore_setCode (store : LocalStore)
    {tx tx' : TransactionState} {target : Address}
    {code : ByteArray} (h : tx.setCode fork target code = .ok tx') :
    tx'.localStore store = tx.localStore store := by
  have hmod := localStore_modifyState store h
  dsimp only [storeCode] at hmod
  split at hmod <;> exact hmod

/-- The balance transfer of SELFDESTRUCT keeps every slot of the selected store. -/
private theorem localStore_selfdestructTransfer (store : LocalStore) {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.localStore store = tx.localStore store := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (localStore_modifyState store h).trans (localStore_moveEther store h1)
    · cases h
      exact localStore_moveEther store h1
  · obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (localStore_modifyState store h).trans (localStore_modifyState store h1)

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps every slot of the selected store. -/
private theorem localStore_finishSelfdestruct (store : LocalStore)
    {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.localStore store = evm.state.localStore store := by
  obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
  exact localStore_selfdestructTransfer store hst

/-- Preparing an account for creation keeps every slot of the selected store. -/
private theorem localStore_prepareCreation (store : LocalStore)
    {target : Address} {tx tx' : TransactionState}
    (h : prepareCreation fork tx target = .ok tx') :
    tx'.localStore store = tx.localStore store := by
  unfold prepareCreation at h
  dsimp only at h
  split at h
  · exact (localStore_modifyState store (Base.mapError_ok_iff.mp h)).trans rfl
  · cases h
    rfl

/-- Entering a message keeps the selected store of every address. -/
private theorem localWord_entered (store : LocalStore)
    {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (other : Address) (key : Bytes32) :
    entry.localWord store other key = state.localWord store other key := by
  have hstart : (startState fork message state).localStore store = state.localStore store := by
    unfold startState
    split
    · unfold touchAccount
      split <;> rfl
    · rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · simp [localWord, hstart]
  · simp [localWord, (localStore_moveEther store moved).trans hstart]

omit [GasMeter Meter] in
/-- A static step keeps the selected store of every address. -/
private theorem localWord_staticStep (store : LocalStore)
    {a b : Evm fork Meter} (h : StaticStep a b)
    (other : Address) (key : Bytes32) :
    b.state.localWord store other key = a.state.localWord store other key :=
  by rw [h.tracker.rest]; rfl

/-- A successful APPROVE keeps the selected store of every address. -/
private theorem localWord_approveStep (store : LocalStore) {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (other : Address) (key : Bytes32) :
    after.state.localWord store other key = evm.state.localWord store other key :=
  rel_approveStep
    (P := fun a b => b.localWord store other key = a.localWord store other key)
    (fun _ => rfl)
    (fun hab hbc => hbc.trans hab)
    (fun hi => by simp [localWord, localStore_modifyState store hi])
    (fun hb => by simp [localWord, localStore_modifyState store hb]) h

/-- Changing an account leaves vouch storage alone. -/
theorem vouchStorage_modifyState {tx tx' : TransactionState} {target : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork target f = .ok tx') :
    tx'.vouchStorage = tx.vouchStorage :=
  localStore_modifyState .vouch h

/-- Depositing code keeps every vouch. -/
theorem vouchStorage_setCode {tx tx' : TransactionState} {target : Address}
    {code : ByteArray} (h : tx.setCode fork target code = .ok tx') :
    tx'.vouchStorage = tx.vouchStorage :=
  localStore_setCode .vouch h

/-- A creation enters its init code with the same vouches. -/
theorem vouchStorage_prepareCreation {target : Address} {tx tx' : TransactionState}
    (h : prepareCreation fork tx target = .ok tx') : tx'.vouchStorage = tx.vouchStorage :=
  localStore_prepareCreation .vouch h

omit [GasMeter Meter] in
/-- The transfer at the end of SELFDESTRUCT keeps every vouch. -/
theorem vouchStorage_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.vouchStorage = evm.state.vouchStorage :=
  localStore_finishSelfdestruct .vouch h

/-! ## Steps -/

/-- Each step of a frame at another account keeps the selected store of `address`.

The steps keep the message, so the frames on the way are not at `address` either. -/
private theorem stepRules_localStoreKept (store : LocalStore) (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.localWord store address key = a.state.localWord store address key)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne key =>
    (hbc.2 (by rw [hab.1]; exact hne) key).trans (hab.2 hne key)⟩
  static h := ⟨h.message, fun _ key => localWord_staticStep store h address key⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun _ key => by
    cases store
    · exact getTransientStorage_setStorage h address key
    · exact getVouchStorage_setStorage h address key⟩
  -- Each instruction writes only one of the stores, at the account of its own frame.
  tstore evm _ _ := ⟨rfl, fun hne _ => by
    cases store
    · exact getTransientStorage_setTransientStorage_of_ne evm.state _ (.inl (Ne.symm hne))
    · rfl⟩
  vouch evm _ _ := ⟨rfl, fun hne _ => by
    cases store
    · rfl
    · exact getVouchStorage_setVouchStorage_of_ne evm.state _ (.inl (Ne.symm hne))⟩
  log _ hs _ hm _ := ⟨hm, fun _ _ => by rw [hs]⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun _ _ => by
    simp only [localWord, localStore_finishSelfdestruct store h]⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ _ => by
    simp only [localWord, localStore_modifyState store h]⟩
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    exact ⟨rfl, fun _ _ => by rw [e]; rfl⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne key => by
    rw [state_incorporateChild]
    exact h.2 hne key⟩

/-- Each step keeps the selected store of `address` when its frame is at another account.

APPROVE keeps the message and every selected store slot. -/
private theorem keeps_step (store : LocalStore) (address : Address) {evm : Evm fork Meter}
    -- The step succeeds.
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    -- A direct step preserves the message and every word at other accounts.
    result.Keeps (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.localWord store address key = a.state.localWord store address key))
      -- The same relation holds when a caller resumes after a child.
      (fun caller _ child => child.message = caller.message ∧
        (caller.message.currentTarget ≠ address → ∀ key,
          child.state.localWord store address key =
            caller.state.localWord store address key)) evm :=
  (stepRules_localStoreKept store address).step_of_approve
    (fun _ ha => ⟨(approveStep_eq_ok ha).2.1,
      fun _ key => localWord_approveStep store ha address key⟩) h

/-- A step to the next frame, in a frame at another account, keeps the selected store. -/
private theorem localWord_step_next (store : LocalStore) {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) (hne : evm.message.currentTarget ≠ address)
    (key : Bytes32) :
    after.state.localWord store address key = evm.state.localWord store address key :=
  (keeps_step store address h).2 hne key

/-- A step that sends a message, in a frame at another account, keeps the selected store.

Only call and creation instructions send messages, and neither writes the selected store. -/
private theorem localWord_step_child (store : LocalStore)
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    caller.state.localWord store address key = evm.state.localWord store address key :=
  (keeps_step store address h).1.2 hne key

/-! ## Runs -/

/-- A certified run that reaches no frame at `address` keeps the selected store of `address`.

Only TSTORE and VOUCH write there, each in a frame at `address`. -/
private theorem RunBurns.localWord_eq_of_away (store : LocalStore) {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (away : RunsAway address start) (key : Bytes32) :
    ended.state.localWord store address key = start.state.localWord store address key := by
  induction h with
  | stopped | skipPrecompile | verifierSkip => rfl
  | halt | failedResume | verifierHalt =>
    exact localWord_staticStep store (staticStep_exceptionalHalt _ _) address key
  | precompile _ _ _ hrun =>
    exact localWord_staticStep store (staticStep_runPrecompile hrun) address key
  | next running hstep _ ih =>
    have h1 := localWord_step_next store hstep (away _ (.here _)) key
    exact (ih (fun r hr => away r (.next running hstep hr))).trans h1
  | child running hstep run resumed _ ihRun ihTail =>
    have hc := localWord_step_child store hstep (away _ (.here _)) key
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
    · rfl
    · exact (ih (fun r hr => away r (.call entered hr))).trans
        (localWord_entered store entered address key)
  | createRollback _ _ _ rolled _ _ =>
    rw [rolled]
    rfl
  | @createKeep _ state prepared _ _ evm after _ preparation _ _ kept ih =>
    have hprep := localStore_prepareCreation store preparation
    have hrun := ih (fun r hr => away r (.create preparation hr))
    have hstart : prepared.localWord store address key =
        state.localWord store address key := by
      simp [localWord, hprep]
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]
      exact hrun.trans hstart
    · have hcode : after.state.localWord store address key =
          evm.state.localWord store address key := by
        simp [localWord, localStore_setCode store hk]
      exact hcode.trans (hrun.trans hstart)
    · have hcode : after.state.localWord store address key =
          evm.state.localWord store address key := by
        rw [hk]
        rcases adoptCode_cases evm.state evm.message.currentTarget codeHash with
          heq | ⟨_, -, -, heq⟩ <;> rw [heq] <;> rfl
      exact hcode.trans (hrun.trans hstart)

/-- Every frame reached by a run away from `address` keeps the selected store of `address`.

That holds through every nested message, including frames after a message that failed. -/
private theorem RunReaches.localWord_eq_of_away (store : LocalStore) {start : BurnStart fork Meter}
    {reached : Evm fork Meter} (h : RunReaches fork Meter start reached)
    (away : RunsAway address start) (key : Bytes32) :
    reached.state.localWord store address key =
      start.state.localWord store address key := by
  induction h with
  | here => rfl
  | next running hstep _ ih =>
    exact (ih (fun r hr => away r (.next running hstep hr))).trans
      (localWord_step_next store hstep (away _ (.here _)) key)
  | childRun running hstep _ ih =>
    have hc := localWord_step_child store hstep (away _ (.here _)) key
    have hrun := ih (fun r hr => away r (.childRun running hstep hr))
    rw [BurnStart.state_child] at hrun
    exact hrun.trans hc
  | childTail running hstep run resumed _ ih =>
    have hc := localWord_step_child store hstep (away _ (.here _)) key
    have hchild := RunBurns.localWord_eq_of_away store run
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
      (localWord_entered store entered address key)
  | create preparation _ ih =>
    have hprep := localStore_prepareCreation store preparation
    exact (ih (fun r hr => away r (.create preparation hr))).trans
      (by simp only [BurnStart.state, localWord, hprep])

/-! ## Transient storage and vouch storage -/

/-- Entering a message keeps the transient storage of every address. -/
theorem getTransientStorage_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (other : Address) (key : Bytes32) :
    entry.getTransientStorage other key = state.getTransientStorage other key :=
  localWord_entered .transient h other key

/-- Entering a message keeps the vouch storage of every address. -/
theorem getVouchStorage_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (other : Address) (key : Bytes32) :
    entry.getVouchStorage other key = state.getVouchStorage other key :=
  localWord_entered .vouch h other key

/-- Each step of a frame at another account keeps the transient storage of `address`.

The steps keep the message, so the frames on the way are not at `address` either. -/
theorem stepRules_transientStorageKept (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.getTransientStorage address key = a.state.getTransientStorage address key)) :=
  stepRules_localStoreKept .transient address

/-- Each step of a frame at another account keeps the vouch storage of `address`.

The steps keep the message, so the frames on the way are not at `address` either. -/
theorem stepRules_vouchStorageKept (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → ∀ key,
        b.state.getVouchStorage address key = a.state.getVouchStorage address key)) :=
  stepRules_localStoreKept .vouch address

/-- A step that sends a message, in a frame at another account, keeps the transient storage.

Only call and creation instructions send messages, and neither writes transient storage. -/
theorem getTransientStorage_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    caller.state.getTransientStorage address key = evm.state.getTransientStorage address key :=
  localWord_step_child .transient h hne key

/-- A step that sends a message, in a frame at another account, keeps the vouch storage.

Only call and creation instructions send messages, and neither writes vouch storage. -/
theorem getVouchStorage_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (hne : evm.message.currentTarget ≠ address) (key : Bytes32) :
    caller.state.getVouchStorage address key = evm.state.getVouchStorage address key :=
  localWord_step_child .vouch h hne key

/-- A certified run that reaches no frame at `address` keeps the transient storage of `address`.

Only TSTORE in a frame at `address` writes there, and rollbacks restore an earlier state. -/
theorem RunBurns.getTransientStorage_eq_of_away {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (away : RunsAway address start) (key : Bytes32) :
    ended.state.getTransientStorage address key = start.state.getTransientStorage address key :=
  RunBurns.localWord_eq_of_away .transient h away key

/-- A certified run that reaches no frame at `address` keeps the vouch storage of `address`.

Only VOUCH in a frame at `address` writes there, and rollbacks restore an earlier state. -/
theorem RunBurns.getVouchStorage_eq_of_away {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (away : RunsAway address start) (key : Bytes32) :
    ended.state.getVouchStorage address key = start.state.getVouchStorage address key :=
  RunBurns.localWord_eq_of_away .vouch h away key

/-- Every frame reached by a run away from `address` keeps the transient storage of `address`.

That holds through every nested message, including frames after a message that failed. -/
theorem RunReaches.getTransientStorage_eq_of_away {start : BurnStart fork Meter}
    {reached : Evm fork Meter} (h : RunReaches fork Meter start reached)
    (away : RunsAway address start) (key : Bytes32) :
    reached.state.getTransientStorage address key =
      start.state.getTransientStorage address key :=
  RunReaches.localWord_eq_of_away .transient h away key

/-- Every frame reached by a run away from `address` keeps the vouch storage of `address`.

That holds through every nested message, including frames after a message that failed. -/
theorem RunReaches.getVouchStorage_eq_of_away {start : BurnStart fork Meter}
    {reached : Evm fork Meter} (h : RunReaches fork Meter start reached)
    (away : RunsAway address start) (key : Bytes32) :
    reached.state.getVouchStorage address key =
      start.state.getVouchStorage address key :=
  RunReaches.localWord_eq_of_away .vouch h away key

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

/-- A call that reaches no frame at `address` keeps the vouch storage of `address`. -/
theorem getVouchStorage_processMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.call message state substate meter)) (key : Bytes32) :
    ended.val.state.getVouchStorage address key = state.getVouchStorage address key := by
  obtain ⟨_, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held
    rfl ended h
  exact run.getVouchStorage_eq_of_away away key

/-- A creation that reaches no frame at `address` keeps the vouch storage of `address`. -/
theorem getVouchStorage_processCreateMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.create message state substate meter)) (key : Bytes32) :
    ended.val.state.getVouchStorage address key = state.getVouchStorage address key := by
  obtain ⟨_, run⟩ := (processMessage_runBurns message.gas).2 message state substate meter held
    rfl ended h
  exact run.getVouchStorage_eq_of_away away key

end EthLib.Execution.Evm
