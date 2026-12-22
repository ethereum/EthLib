module

public import EthLib.Execution.Proofs.Evm.Call.BlockState

/-!
# Proofs: no message lowers a nonce

The deletions at the end of a transaction are not part of a message, so they are not covered here.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (Account MAX_NONCE StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The order of nonces -/

/-- Every address has in the second state a nonce at least its nonce in the first. -/
def NonceLe (tx tx' : TransactionState) : Prop :=
  ∀ address, (tx.getAccount address).nonce ≤ (tx'.getAccount address).nonce

/-- A state has every nonce of itself. -/
theorem NonceLe.refl (tx : TransactionState) : NonceLe tx tx := fun _ => UInt64.le_refl _

/-- Two steps that each keep or raise every nonce keep or raise them together. -/
theorem NonceLe.trans {a b c : TransactionState} (hab : NonceLe a b) (hbc : NonceLe b c) :
    NonceLe a c :=
  fun address => UInt64.le_trans (hab address) (hbc address)

/-- A state with the accounts of another has its nonces. -/
theorem NonceLe.of_getAccountOptional {tx tx' : TransactionState}
    (h : ∀ address, tx'.getAccountOptional address = tx.getAccountOptional address) :
    NonceLe tx tx' :=
  fun address => by unfold TransactionState.getAccount; rw [h]; exact UInt64.le_refl _

/-- A state that reads as another at every address has its nonces. -/
theorem NonceLe.of_sameOutside {tx tx' : TransactionState}
    (h : TransactionState.SameOutside [] tx tx') : NonceLe tx tx' :=
  of_getAccountOptional fun address => (h address List.not_mem_nil).1

omit [GasMeter Meter] in
/-- A step that keeps the state up to the records of its reads lowers no nonce. -/
theorem StaticStep.nonceLe {a b : Evm fork Meter} (h : StaticStep a b) :
    NonceLe a.state b.state :=
  NonceLe.of_sameOutside h.state

/-- A rollback to a snapshot on the same block state lowers no nonce of the snapshot. -/
theorem nonceLe_restoreTxState {tx snapshot : TransactionState}
    (h : tx.blockState = snapshot.blockState) : NonceLe snapshot (tx.restoreTxState snapshot) :=
  NonceLe.of_getAccountOptional (TransactionState.getAccountOptional_restoreTxState h)

/-! ## The writes of the state

A transfer of ether, a new code and a write of storage keep every nonce.
-/

/-- A change of one account that keeps or raises its nonce keeps or raises every nonce.

From Paris, a change that leaves an account empty deletes it, but that account had nonce 0. -/
theorem nonceLe_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ account', f (tx.getAccount address) = .ok account' →
      (tx.getAccount address).nonce ≤ account'.nonce)
    (h : tx.modifyState fork address f = .ok tx') : NonceLe tx tx' := by
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  intro other
  by_cases hne : other = address
  · subst hne
    rw [hself]
    exact hf _ hfa
  · rw [hother other hne]
    exact UInt64.le_refl _

/-- A debit keeps the nonce. -/
theorem nonce_le_debit {address : Address} {amount : U256} {account account' : Account}
    (h : Account.debit address amount account = .ok account') :
    account.nonce ≤ account'.nonce := by
  rw [Account.debit_frame h]
  exact UInt64.le_refl _

/-- A credit keeps the nonce. -/
theorem nonce_le_credit {address : Address} {amount : U256} {account account' : Account}
    (h : Account.credit address amount account = .ok account') :
    account.nonce ≤ account'.nonce := by
  rw [Account.credit_frame h]
  exact UInt64.le_refl _

/-- A move of ether lowers no nonce. -/
theorem nonceLe_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    NonceLe tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (nonceLe_modifyState (fun _ => nonce_le_debit) h1).trans
    (nonceLe_modifyState (fun _ => nonce_le_credit) h2)

/-- A creation of ether lowers no nonce. -/
theorem nonceLe_createEther {tx tx' : TransactionState} {address : Address} {amount : U256}
    (h : tx.createEther fork address amount = .ok tx') : NonceLe tx tx' :=
  nonceLe_modifyState (fun _ => nonce_le_credit) h

/-- A new balance lowers no nonce. -/
theorem nonceLe_setAccountBalance {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.setAccountBalance fork address amount = .ok tx') : NonceLe tx tx' :=
  nonceLe_modifyState (fun _ hf => by cases hf; exact UInt64.le_refl _) h

/-- A raise of one nonce keeps or raises every nonce. -/
theorem nonceLe_incrementNonce {tx tx' : TransactionState} {address : Address}
    -- The nonce of the address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE)
    (h : tx.incrementNonce fork address = .ok tx') : NonceLe tx tx' :=
  nonceLe_modifyState (fun _ hf => by
    cases hf
    rw [UInt64.le_iff_toNat_le, State.nonce_add_one_toNat guard]
    exact Nat.le_succ _) h

/-- An adoption of code lowers no nonce. -/
theorem nonceLe_adoptCode (tx : TransactionState) (address : Address)
    (codeHash : EthLib.Base.Hash32) : NonceLe tx (tx.adoptCode address codeHash) := by
  intro other
  unfold TransactionState.getAccount
  by_cases hne : other = address
  · subst hne
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional other <;> exact Nat.le_refl _
  · rw [TransactionState.getAccountOptional_adoptCode_of_ne tx codeHash hne]
    exact Nat.le_refl _

/-- An adoption of code raises no nonce. -/
theorem nonceLe_adoptCode_rev (tx : TransactionState) (address : Address)
    (codeHash : EthLib.Base.Hash32) : NonceLe (tx.adoptCode address codeHash) tx := by
  intro other
  unfold TransactionState.getAccount
  by_cases hne : other = address
  · subst hne
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional other <;> exact Nat.le_refl _
  · rw [TransactionState.getAccountOptional_adoptCode_of_ne tx codeHash hne]
    exact Nat.le_refl _

/-- A new code lowers no nonce. -/
theorem nonceLe_setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') : NonceLe tx tx' := by
  obtain ⟨hself, hother⟩ := TransactionState.getAccount_setCode h
  intro other
  by_cases hne : other = address
  · subst hne
    rw [hself]
    exact UInt64.le_refl _
  · unfold TransactionState.getAccount
    rw [hother other hne]
    exact UInt64.le_refl _

/-- A write of storage lowers no nonce. -/
theorem nonceLe_setStorage {tx tx' : TransactionState} {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx') : NonceLe tx tx' :=
  NonceLe.of_getAccountOptional fun _ => TransactionState.getAccountOptional_setStorage h

/-- A touch of an account lowers no nonce. -/
theorem nonceLe_touchAccount (tx : TransactionState) (address : Address) :
    NonceLe tx (tx.touchAccount address) := by
  intro other
  by_cases hne : other = address
  · subst hne
    rw [TransactionState.getAccount_touchAccount_self]
    exact UInt64.le_refl _
  · rw [TransactionState.getAccount_touchAccount hne]
    exact UInt64.le_refl _

/-- A successful move of the balance of a destroyed account lowers no nonce. -/
theorem nonceLe_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') : NonceLe tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (nonceLe_moveEther h1).trans (nonceLe_setAccountBalance h)
  · exact nonceLe_moveEther h1
  · exact (nonceLe_createEther h1).trans (nonceLe_setAccountBalance h)

/-- A successful preparation of a creation keeps or raises every nonce. -/
theorem nonceLe_prepareCreation {tx tx' : TransactionState} {address : Address}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE)
    (h : prepareCreation fork tx address = .ok tx') : NonceLe tx tx' := by
  have h0 : NonceLe tx ((tx.destroyStorage address).markAccountCreated address) :=
    NonceLe.of_getAccountOptional fun _ => rfl
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  -- From Spurious Dragon, a creation raises the nonce of the new account.
  · exact h0.trans (nonceLe_incrementNonce guard h)
  · exact h0

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT lowers no nonce. -/
theorem nonceLe_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    NonceLe evm.state after.state := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact nonceLe_selfdestructTransfer run.stateOk

/-! ## A step -/

/-- Each write of a step lowers no nonce, static frame or not. -/
theorem stepRules_nonceLe :
    StepRules fork (fun a b : Evm fork Meter => NonceLe a.state b.state) where
  trans := NonceLe.trans
  static h := h.nonceLe
  sstore _ _ _ _ h _ := nonceLe_setStorage h
  tstore _ _ _ := NonceLe.of_getAccountOptional fun _ => rfl
  vouch _ _ _ := NonceLe.of_getAccountOptional fun _ => rfl
  log _ hs _ _ _ := by rw [hs]; exact NonceLe.refl _
  selfdestruct _ _ h := nonceLe_finishSelfdestruct h
  -- A creation raises the nonce of the creator.
  incrementNonce _ _ hn h := nonceLe_incrementNonce hn h
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact NonceLe.refl _
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps or raises every nonce: it increments the nonce of the sender. -/
theorem nonceLe_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    NonceLe evm.state after.state :=
  rel_approveStep_guarded NonceLe.refl NonceLe.trans nonceLe_incrementNonce
    nonceLe_setAccountBalance h

/-- A result of a step from `evm` that keeps or raises every nonce.

The next frame has nonces at least those of `evm`.

A child is sent from a frame with nonces at least those of `evm`.

So has the frame that resumes, when the frame that ends the child has those of the caller. -/
abbrev NonceResult (evm : Evm fork Meter) : StepResult fork Meter → Prop :=
  StepResult.Keeps (fun a b => NonceLe a.state b.state)
    (fun caller _ child => NonceLe caller.state child.state) evm

/-- Every successful step of every frame keeps or raises every nonce, at every fork.

That holds in a static frame too. -/
theorem nonceResult_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : NonceResult evm result :=
  stepRules_nonceLe.step_of_approve (fun _ => nonceLe_approveStep) h

/-! ## A run of a frame -/

/-- A runner of messages that keeps or raises every nonce.

Each message that it runs successfully ends with nonces at least those of its sender. -/
def KeepsNonce {bound : Nat} (runChild : MessageRunner fork Meter bound) : Prop :=
  RunnerEnsures (fun caller _ child => NonceLe caller.state child.state) runChild

/-- A successful run of a frame keeps or raises every nonce.

The runner of its messages must keep or raise every nonce. -/
theorem nonceLe_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} (runs : KeepsNonce runChild)
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    NonceLe evm.state after.state :=
  stepRules_nonceLe.runFrame_of_approve nonceLe_approveStep runs h

/-! ## Messages -/

/-- A successful deposit of code keeps or raises every nonce of the state before the creation.

The frame that ends the init code must have those nonces and the same block state. -/
theorem nonceLe_depositCode {snapshot : TransactionState} {evm after : Evm fork Meter}
    (hle : NonceLe snapshot evm.state) (hp : evm.state.blockState = snapshot.blockState)
    (h : depositCode fork snapshot evm = .ok after) : NonceLe snapshot after.state := by
  rcases (depositCode_cases h).2.2 with hs | hs | hs | ⟨codeHash, hpending, hs⟩
  · rw [hs]
    exact nonceLe_restoreTxState hp
  · rw [hs]
    exact hle
  · exact hle.trans (nonceLe_setCode hs)
  -- Clearing a pending code hash keeps the nonces.
  · have := hle.trans (nonceLe_adoptCode evm.state evm.message.currentTarget codeHash)
    rw [hs]
    exact this

/-- The state that a message starts its frame from has every nonce of the state it is sent from. -/
theorem nonceLe_startState (message : Message fork) (state : TransactionState) :
    NonceLe state (startState fork message state) := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact nonceLe_touchAccount _ _
  · exact NonceLe.refl _

/-- A call that keeps or raises every nonce of the state it enters still does so after its rollback.

It must also keep that block state.

The call then keeps the block state and lowers no nonce from the state it is sent from. -/
theorem nonceLe_rollbackOnError {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : NonceLe entry ended.state ∧ ended.state.blockState = entry.blockState) :
    NonceLe state (rollbackOnError state ended).state ∧
      (rollbackOnError state ended).state.blockState = state.blockState := by
  have h1 : NonceLe state entry ∧ entry.blockState = state.blockState := by
    refine ⟨?_, blockState_entered hentry⟩
    rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
    · exact nonceLe_startState message state
    · exact (nonceLe_startState message state).trans (nonceLe_moveEther hm)
  obtain ⟨hle, hpar⟩ := hrun
  have hp : ended.state.blockState = state.blockState := hpar.trans h1.2
  refine ⟨?_, (blockState_rollbackOnError state ended).trans hp⟩
  rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  -- A frame that fails rolls back to its snapshot, whose nonces are those at its start.
  · exact nonceLe_restoreTxState hp
  · exact h1.1.trans hle

/-- A creation whose init code keeps or raises every nonce does so after its deposit of code.

The init code must also keep the block state it runs from.

The creation then keeps the block state and lowers no nonce from the state it is sent from. -/
theorem nonceLe_prepareCreation_depositCode {state prepared : TransactionState}
    {address : Address} {evm after : Evm fork Meter}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount address).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state address = .ok prepared)
    (hm : NonceLe prepared evm.state ∧ evm.state.blockState = prepared.blockState)
    (hd : depositCode fork state evm = .ok after) :
    NonceLe state after.state ∧ after.state.blockState = state.blockState :=
  ⟨nonceLe_depositCode ((nonceLe_prepareCreation guard hp).trans hm.1)
      (hm.2.trans (blockState_prepareCreation hp)) hd,
    (blockState_depositCode hd).trans (hm.2.trans (blockState_prepareCreation hp))⟩

/-- Every successful call and creation keeps or raises every nonce, at every fork. -/
theorem processMessage_nonceLe [LawfulGasMeter Meter]
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Every address has in the state of `ended` a nonce at least its starting nonce.
        NonceLe state ended.val.state) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- Every address has in the state of `ended` a nonce at least its starting nonce.
        NonceLe state ended.val.state) := by
  have both := (stepRules_nonceLe (fork := fork) (Meter := Meter)).and stepRules_blockState
    |>.processMessage_of_approve_guarded
      (fun h => ⟨nonceLe_approveStep h, blockState_approveStep h⟩)
    (M := fun _ state _ _ ended =>
      NonceLe state ended.state ∧ ended.state.blockState = state.blockState)
    (fun hentry hrun => nonceLe_rollbackOnError hentry hrun)
    (fun guard hp hm hd => nonceLe_prepareCreation_depositCode guard hp hm hd)
    (fun h => h) n
  exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).1,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).1⟩

/-- A call that returns a frame keeps or raises the nonce of every address, at every fork.

That holds whether or not the frame ends with an error. -/
theorem nonce_le_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) (address : Address) :
    (state.getAccount address).nonce ≤ (ended.val.state.getAccount address).nonce :=
  (processMessage_nonceLe message.gas).1 message state substate meter held rfl ended h address

/-- A creation that returns a frame keeps or raises the nonce of every address, at every fork.

The nonce of its new address must not be the greatest.

That holds whether or not the frame ends with an error. -/
theorem nonce_le_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (address : Address) :
    (state.getAccount address).nonce ≤ (ended.val.state.getAccount address).nonce :=
  (processMessage_nonceLe message.gas).2 message state substate meter held rfl ended h guard address

end EthLib.Execution.Evm
