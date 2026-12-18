module

public import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: every message keeps the block of the state

The block of a transaction state is the state before the block, with the writes of the block so far.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The writes of the state -/

/-- A successful move of the balance of a destroyed account keeps the block of the state. -/
theorem parent_selfdestructTransfer {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.parent = tx.parent := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (TransactionState.parent_setAccountBalance h).trans
      (TransactionState.parent_moveEther h1)
  · exact TransactionState.parent_moveEther h1
  · exact (TransactionState.parent_setAccountBalance h).trans
      (TransactionState.parent_createEther h1)

/-- A successful preparation of a creation keeps the block of the state. -/
theorem parent_prepareCreation {tx tx' : TransactionState} {address : Address}
    (h : prepareCreation fork tx address = .ok tx') : tx'.parent = tx.parent := by
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact (TransactionState.parent_incrementNonce h :)
  · rfl

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the block of the state. -/
theorem parent_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.parent = evm.state.parent := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact parent_selfdestructTransfer run.stateOk

/-- A successful APPROVE keeps the block of the state. -/
theorem parent_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.state.parent = evm.state.parent :=
  rel_approveStep (P := fun a b => b.parent = a.parent) (fun _ => rfl)
    (fun hab hbc => hbc.trans hab) TransactionState.parent_incrementNonce
    TransactionState.parent_setAccountBalance TransactionState.parent_setStorage h

/-! ## A step -/

/-- Each write of a step keeps the block of the state, static frame or not. -/
theorem stepRules_parent :
    StepRules fork (fun a b : Evm fork Meter => b.state.parent = a.state.parent) where
  trans hab hbc := hbc.trans hab
  static h := h.parent
  sstore _ _ _ _ h _ := TransactionState.parent_setStorage h
  tstore _ _ _ := rfl
  vouch _ _ _ := rfl
  log _ hs _ _ _ := by rw [hs]
  selfdestruct _ _ h := parent_finishSelfdestruct h
  incrementNonce _ _ _ h := TransactionState.parent_incrementNonce h
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A result of a step from `evm` that keeps the block of the state.

The next frame has the block of `evm`.

A child is sent from a frame with the block of `evm`.

The frame that resumes has it too, when the frame that ends the child has the caller's block. -/
abbrev ParentResult (evm : Evm fork Meter) : StepResult fork Meter → Prop :=
  StepResult.Keeps (fun a b => b.state.parent = a.state.parent)
    (fun caller _ child => child.state.parent = caller.state.parent) evm

/-- Every successful step of every frame keeps the block of the state, at every fork.

That holds in a static frame too. -/
theorem parentResult_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : ParentResult evm result :=
  stepRules_parent.step_of_approve (fun _ ha => parent_approveStep ha) h

/-! ## A run of a frame -/

/-- A runner of messages that keeps the block of the state.

It ends each message that it runs successfully with the block of the frame that sends it. -/
def KeepsParent {bound : Nat} (runChild : MessageRunner fork Meter bound) : Prop :=
  RunnerEnsures (fun caller _ child => child.state.parent = caller.state.parent) runChild

/-- A successful run of a frame keeps the block of the state.

The runner of its messages must keep the block. -/
theorem parent_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} (runs : KeepsParent runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    after.state.parent = evm.state.parent :=
  stepRules_parent.runFrame_of_approve parent_approveStep runs h

/-! ## Messages -/

/-- A successful deposit of code keeps the block of the frame that ends the init code. -/
theorem parent_depositCode {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) :
    after.state.parent = evm.state.parent := by
  rcases (depositCode_cases h).2.2 with hs | hs | hs | ⟨codeHash, hpending, hs⟩
  · rw [hs]
    rfl
  · rw [hs]
  · exact TransactionState.parent_setCode hs
  · rw [hs]
    exact TransactionState.parent_adoptCode _ _ _

/-- The state that a message starts its frame from has the block of the state it is sent from. -/
theorem parent_startState (message : Message fork) (state : TransactionState) :
    (startState fork message state).parent = state.parent := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact TransactionState.parent_touchAccount _ _

/-- The state that a message enters has the block of the state it is sent from. -/
theorem parent_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    entry.parent = state.parent := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact parent_startState _ _
  · exact (TransactionState.parent_moveEther moved).trans (parent_startState _ _)

/-- The rollback of a frame keeps the block of that frame. -/
theorem parent_rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) :
    (rollbackOnError snapshot evm).state.parent = evm.state.parent := by
  unfold rollbackOnError
  split <;> rfl

/-- The rollback of a frame keeps the message of that frame. -/
theorem message_rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) :
    (rollbackOnError snapshot evm).message = evm.message := by
  unfold rollbackOnError
  split <;> rfl

/-- A call ends with the rollback of the frame that ends it, to the state it is sent from. -/
theorem exists_rollbackOnError_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    ∃ last : Evm fork Meter, ended.val = rollbackOnError state last := by
  rw [processMessage_unfold] at h
  obtain ⟨ended0, -, rolled⟩ := Base.map_ok_iff.mp h
  have hval := congrArg Subtype.val rolled
  simp only at hval
  exact ⟨ended0.val, hval.symm⟩

/-- Every successful call and creation keeps the block of the state, at every fork.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_parent [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        ended.val.state.parent = state.parent) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        ended.val.state.parent = state.parent) :=
  stepRules_parent.processMessage_of_approve parent_approveStep
    (M := fun _ state _ _ ended => ended.state.parent = state.parent)
    (fun {message state _ _ _ _ _} hentry hrun => by
      rw [parent_rollbackOnError]
      exact hrun.trans (parent_entered hentry))
    (fun hp hm hd => (parent_depositCode hd).trans (hm.trans (parent_prepareCreation hp)))
    (fun h => h) n

/-- A successful call keeps the block of the state it is sent from, at every fork. -/
theorem parent_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    ended.val.state.parent = state.parent :=
  (processMessage_parent message.gas).1 message state substate meter held rfl ended h

/-- A successful creation keeps the block of the state it is sent from, at every fork. -/
theorem parent_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    ended.val.state.parent = state.parent :=
  (processMessage_parent message.gas).2 message state substate meter held rfl ended h

/-- A call that ends with an error reads as the state it is sent from, at every fork.

That holds for each account and each word of storage and transient storage.

It has the code of that state at each code hash. -/
theorem processMessage_reads_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (herr : ended.val.error.isSome = true) :
    TransactionState.ReadsAs ended.val.state state := by
  have hp := parent_processMessage h
  obtain ⟨last, hl⟩ := exists_rollbackOnError_processMessage h
  rw [hl] at herr hp ⊢
  rcases rollbackOnError_cases state last with ⟨-, hr⟩ | ⟨hn, hr⟩ <;> rw [hr] at herr hp ⊢
  -- A rollback to a snapshot of the same block gives back the snapshot, code included.
  · exact TransactionState.readsAs_restoreTxState hp
  · simp [hn] at herr

/-- A call that ends with an error reads as the state it is sent from, at every address.

That holds for the account, every word of storage and every word of transient storage.

It holds at every fork, whatever the code of the message. -/
theorem processMessage_sameOutside_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (herr : ended.val.error.isSome = true) :
    TransactionState.SameOutside [] state ended.val.state :=
  (processMessage_reads_of_error h herr).1

/-- A call that ends with an error leaves every storage word as it was in the state it is sent from.

That holds at every fork, at every address, whatever the code of the message. -/
theorem getStorage_processMessage_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (herr : ended.val.error.isSome = true) (address : Address) (key : Bytes32) :
    ended.val.state.getStorage address key = state.getStorage address key :=
  (processMessage_sameOutside_of_error h herr address List.not_mem_nil).2.1 key

end EthLib.Execution.Evm
