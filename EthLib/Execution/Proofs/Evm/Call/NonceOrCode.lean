module

public import EthLib.Execution.Proofs.Evm.Call.NonceOrCodeWrites

/-!
# Proofs: every message from Spurious Dragon keeps each nonce or code

An account has a nonce or code when its nonce is positive or it holds code.

Before Spurious Dragon, empty code deposited at an address with code and nonce 0 leaves neither.

So the theorems below start at Spurious Dragon.

[EIP-161][eip161] starts the nonce of a new account at 1.

[eip161]: https://eips.ethereum.org/EIPS/eip-161#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A step -/

/-- Each write of a step keeps each nonce or code, static frame or not.

A step lowers no nonce, and changes the code of no account.

It deletes an account only when it is empty, so the account had no nonce and no code. -/
theorem stepRules_keepsNonceOrCode :
    StepRules fork (fun a b : Evm fork Meter => KeepsNonceOrCode a.state b.state) where
  trans := KeepsNonceOrCode.trans
  static h := keepsNonceOrCode_of_getAccountOptional fun address =>
    (h.state address List.not_mem_nil).1
  sstore _ _ _ _ h _ := keepsNonceOrCode_of_getAccountOptional fun _ =>
    TransactionState.getAccountOptional_setStorage h
  tstore _ _ _ := keepsNonceOrCode_of_getAccountOptional fun _ => rfl
  vouch _ _ _ := keepsNonceOrCode_of_getAccountOptional fun _ => rfl
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact keepsNonceOrCode_selfdestructTransfer run.stateOk
  incrementNonce _ _ hn h := keepsNonceOrCode_incrementNonce hn h
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact keepsNonceOrCode_of_getAccountOptional fun _ => rfl
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps each nonce or code: it raises one nonce and sets one balance. -/
theorem keepsNonceOrCode_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsNonceOrCode evm.state after.state :=
  rel_approveStep_guarded KeepsNonceOrCode.refl KeepsNonceOrCode.trans
    keepsNonceOrCode_incrementNonce keepsNonceOrCode_setAccountBalance h

/-! ## Messages -/

/-- From Spurious Dragon, a deposit of code keeps each nonce or code of the state before a creation.

The init code must run at the address of the creation.

It must keep each nonce or code and the block. -/
private theorem keepsNonceOrCode_depositCode_of_prepared (hfork : .spuriousDragon ≤ fork)
    {state prepared : TransactionState} {address : Address} {evm after : Evm fork Meter}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount address).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state address = .ok prepared)
    (hk : KeepsNonceOrCode prepared evm.state) (hpar : evm.state.blockState = prepared.blockState)
    (htarget : evm.message.currentTarget = address)
    (hd : depositCode fork state evm = .ok after) : KeepsNonceOrCode state after.state := by
  have k0 := keepsNonceOrCode_prepareCreation guard hp
  -- From Spurious Dragon, a creation raises the nonce of its address to 1 before it deposits code.
  --
  -- So the address of the creation has a positive nonce once prepared.
  have hnonce : 1 ≤ (prepared.getAccount address).nonce := nonce_prepareCreation hfork guard hp
  -- So the code it deposits, even empty code, leaves a nonce at the address.
  --
  -- The frame keeps that nonce, so the deposit keeps each nonce or code of the state before.
  refine keepsNonceOrCode_depositCode (k0.trans hk) (hpar.trans
    (blockState_prepareCreation hp)) ?_ hd
  rw [htarget]
  exact UInt64.le_trans hnonce (hk.1 address)

/-- A frame that keeps each nonce or code and the block, with its message and code.

The proofs of the rebuild property and of the slot surplus reuse it.

They also reuse the rules of this relation for a step, a call and a creation. -/
abbrev KeepsNonceOrCodeFrame (a b : Evm fork Meter) : Prop :=
  (KeepsNonceOrCode a.state b.state ∧ b.state.blockState = a.state.blockState) ∧
    b.message = a.message ∧ b.code = a.code

/-- A call that keeps each nonce or code and the block, and ends with its own message.

It reads no substate and no meter, so it fits the shape of a relation of messages. -/
abbrev KeepsNonceOrCodeCall (message : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  (KeepsNonceOrCode state ended.state ∧ ended.state.blockState = state.blockState) ∧
    ended.message = message

/-- A creation that keeps each nonce or code and the block.

It reads no message, no substate and no meter, so it fits the shape of a relation of messages. -/
abbrev KeepsNonceOrCodeCreate (_ : Message fork) (state : TransactionState) (_ : Substate)
    (_ : Meter) (ended : Evm fork Meter) : Prop :=
  KeepsNonceOrCode state ended.state ∧ ended.state.blockState = state.blockState

/-- Each write of a step keeps each nonce or code and the block, with the message and the code. -/
theorem stepRules_keepsNonceOrCodeFrame :
    StepRules fork (KeepsNonceOrCodeFrame (fork := fork) (Meter := Meter)) :=
  (stepRules_keepsNonceOrCode.and stepRules_blockState).and stepRules_messageCode

/-- A child, a call or a creation, keeps each nonce or code and the block state of its caller. -/
private theorem keeps_of_childRelByKind {caller child : Evm fork Meter} {message : Message fork}
    (h : ChildRelByKind (Meter := Meter) KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message
      child) :
    KeepsNonceOrCode caller.state child.state ∧
      child.state.blockState = caller.state.blockState := by
  unfold ChildRelByKind ChildRel at h
  split at h
  · exact h.1
  · exact h

/-- A resumed frame keeps each nonce or code and the block state of the frame before the message.

It also keeps its message and its code. -/
private theorem keepsNonceOrCodeFrame_resume {evm caller child after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (resumed : resume child = .ok after)
    (hcaller : KeepsNonceOrCodeFrame evm caller)
    (hchild : ChildRelByKind (Meter := Meter) KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller
      message child) :
    KeepsNonceOrCodeFrame evm after := by
  have same := sameContext_of_step_eq_child h resumed
  obtain ⟨hk, hp⟩ := keeps_of_childRelByKind hchild
  -- The frame that resumes has the state of the child, and the message and code of the caller.
  have hs : after.state = child.state :=
    same.state.trans (state_incorporateChild caller child)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hs]
    exact hcaller.1.1.trans hk
  · rw [hs]
    exact hp.trans hcaller.1.2
  · rw [same.message, message_incorporateChild]
    exact hcaller.2.1
  · rw [same.code, code_incorporateChild]
    exact hcaller.2.2

/-- Each step keeps each nonce or code and the block, with the message and the code.

A message that the step sends must keep them too, and a call must end with its own message. -/
theorem keepsNonceOrCodeFrame_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    StepResult.Keeps KeepsNonceOrCodeFrame
      (ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate) evm result := by
  have r := stepRules_keepsNonceOrCodeFrame.step_of_approve (fun _ ha =>
    ⟨⟨keepsNonceOrCode_approveStep ha, blockState_approveStep ha⟩, (approveStep_eq_ok ha).2.1,
      (approveStep_eq_ok ha).2.2.1⟩) h
  cases result with
  | next after => exact r
  | child caller message resume =>
    exact ⟨r.1, fun child after hres hc => keepsNonceOrCodeFrame_resume h hres r.1 hc⟩

/-- A call keeps each nonce or code and the block after its rollback, and ends with its message.

Its frame must keep them from the state that the call enters. -/
theorem keepsNonceOrCodeCall_rollbackOnError {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : Meter}
    {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : KeepsNonceOrCodeFrame (startFrame message entry entrySubstate meter) ended) :
    KeepsNonceOrCodeCall message state substate meter (rollbackOnError state ended) :=
  -- A rollback restores the accounts of a snapshot, which kept a nonce or code wherever it had one.
  ⟨⟨keepsNonceOrCode_rollbackOnError ((keepsNonceOrCode_entered hentry).trans hrun.1.1)
      (hrun.1.2.trans (blockState_entered hentry)),
    (blockState_rollbackOnError state ended).trans (hrun.1.2.trans (blockState_entered hentry))⟩,
    (message_rollbackOnError state ended).trans hrun.2.1⟩

/-- From Spurious Dragon, a creation keeps each nonce or code and the block after its deposit.

The call of its init code must keep them from the prepared state. -/
theorem keepsNonceOrCodeCreate_depositCode (hfork : .spuriousDragon ≤ fork)
    {message : Message fork} {state prepared : TransactionState} {substate : Substate}
    {meter : Meter} {evm after : Evm fork Meter}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : KeepsNonceOrCodeCall message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    KeepsNonceOrCodeCreate message state substate meter after :=
  ⟨keepsNonceOrCode_depositCode_of_prepared hfork guard hp hm.1.1 hm.1.2
      (congrArg (·.currentTarget) hm.2) hd,
    (blockState_depositCode hd).trans (hm.1.2.trans (blockState_prepareCreation hp))⟩

/-- From Spurious Dragon, every call and creation keeps each nonce or code, whatever the state. -/
theorem processMessage_keepsNonceOrCode_induction [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter, with no rebuild property assumed.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns the frame `ended`, whether or not it ends with an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The state of `ended` lowers no nonce, and keeps a nonce or code wherever there is one.
        KeepsNonceOrCode state ended.val.state) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns the frame `ended`, whether or not it ends with an error.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- The state of `ended` lowers no nonce, and keeps a nonce or code wherever there is one.
        KeepsNonceOrCode state ended.val.state) := by
  have T := stepRules_keepsNonceOrCodeFrame (fork := fork) (Meter := Meter)
  have both := processMessage_rel_guarded_byKind (fork := fork) (Meter := Meter)
    (R := KeepsNonceOrCodeFrame) (Inv := fun _ => True) (Mcall := KeepsNonceOrCodeCall)
    (Mcreate := KeepsNonceOrCodeCreate)
    T.refl T.trans (fun _ _ => trivial)
    (fun evm error _ => T.static (staticStep_exceptionalHalt evm error))
    (fun _ h => keepsNonceOrCodeFrame_step h)
    (fun _ _ => T.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => T.static (staticStep_runPrecompile h))
    (fun hentry hrun => keepsNonceOrCodeCall_rollbackOnError hentry (hrun trivial))
    (fun guard hp hm hd => keepsNonceOrCodeCreate_depositCode hfork guard hp hm hd)
    n
  exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).1.1,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).1⟩

/-- From Spurious Dragon, a call keeps each nonce or code.

It lowers no nonce, and keeps a nonce or code wherever there is one.

That holds whether or not it ends with an error. -/
theorem keepsNonceOrCode_processMessage [LawfulGasMeter Meter] (hfork : .spuriousDragon ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    KeepsNonceOrCode state ended.val.state :=
  (processMessage_keepsNonceOrCode_induction hfork message.gas).1 message state substate meter
    held rfl ended h

/-- From Spurious Dragon, a creation keeps each nonce or code.

It lowers no nonce, and keeps a nonce or code wherever there is one.

That holds whether or not it ends with an error. -/
theorem keepsNonceOrCode_processCreateMessage [LawfulGasMeter Meter]
    (hfork : .spuriousDragon ≤ fork) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsNonceOrCode state ended.val.state :=
  (processMessage_keepsNonceOrCode_induction hfork message.gas).2 message state substate meter
    held rfl ended h guard

end EthLib.Execution.Evm
