module

public import EthLib.Execution.Proofs.Evm.Call.Settled
public import EthLib.Execution.Proofs.State.NoEmptyAccount

/-!
# Proofs: from Paris, no message adds an empty account

Each change of an account deletes it if the change leaves it empty.

A frame that fails goes back to the accounts of the state before it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open EthLib.Execution.State.TransactionState (AddsNoEmptyAccount addsNoEmptyAccount_modifyState
  addsNoEmptyAccount_moveEther addsNoEmptyAccount_setCode)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- From Paris, a successful transfer of SELFDESTRUCT adds no empty account. -/
private theorem addsNoEmptyAccount_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address} (hfork : .paris ≤ fork)
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx.AddsNoEmptyAccount tx' := by
  rcases selfdestructTransfer_eq_ok h with
    ⟨-, moved, hmove, ⟨-, hburn⟩ | ⟨-, rfl⟩⟩ | ⟨-, credited, hcredit, hburn⟩
  · exact (addsNoEmptyAccount_moveEther hfork hmove).trans
      (addsNoEmptyAccount_modifyState hfork hburn)
  · exact addsNoEmptyAccount_moveEther hfork hmove
  · exact (addsNoEmptyAccount_modifyState hfork hcredit).trans
      (addsNoEmptyAccount_modifyState hfork hburn)

/-- From Paris, each write of a step adds no empty account. -/
theorem stepRules_addsNoEmptyAccount (hfork : .paris ≤ fork) :
    StepRules fork (fun a b : Evm fork Meter => a.state.AddsNoEmptyAccount b.state) where
  trans := AddsNoEmptyAccount.trans
  static h := .of_getAccountOptional fun address => (h.state address List.not_mem_nil).1
  sstore _ _ _ _ h _ :=
    .of_getAccountOptional fun _ => TransactionState.getAccountOptional_setStorage h
  tstore _ _ _ := .of_getAccountOptional fun _ => rfl
  vouch _ _ _ := .of_getAccountOptional fun _ => rfl
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact addsNoEmptyAccount_selfdestructTransfer hfork run.stateOk
  incrementNonce _ _ _ h := addsNoEmptyAccount_modifyState hfork h
  -- SETSELFDELEGATE stores a code and a pending hash, and keeps every account.
  selfDelegate _ evm delegate _ _ _ _ :=
    .of_getAccountOptional (getAccountOptional_selfDelegateState evm.state
      evm.message.currentTarget delegate)
  incorporate h := by rw [state_incorporateChild]; exact h

/-- From Paris, a successful APPROVE adds no empty account: it raises a nonce and sets a balance. -/
private theorem addsNoEmptyAccount_approveStep (hfork : .paris ≤ fork)
    {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    evm.state.AddsNoEmptyAccount after.state :=
  rel_approveStep_guarded (P := fun a b => a.AddsNoEmptyAccount b) AddsNoEmptyAccount.refl
    (fun hab hbc => hab.trans hbc) (fun _ h => addsNoEmptyAccount_modifyState hfork h)
    (fun h => addsNoEmptyAccount_modifyState hfork h) h

/-- From Paris, the start of a creation adds no empty account. -/
private theorem addsNoEmptyAccount_prepareCreation {state prepared : TransactionState}
    {address : Address} (hfork : .paris ≤ fork)
    (h : prepareCreation fork state address = .ok prepared) :
    state.AddsNoEmptyAccount prepared := by
  -- The wipe of the storage and the record of the creation change no account.
  have wiped : state.AddsNoEmptyAccount
      ((state.destroyStorage address).markAccountCreated address) :=
    .of_getAccountOptional fun _ => rfl
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact wiped.trans (addsNoEmptyAccount_modifyState hfork h)
  · exact wiped

/-- The adoption of a pending code hash at an account with a nonce adds no empty account. -/
private theorem addsNoEmptyAccount_adoptCode {tx : TransactionState} {target : Address}
    {codeHash : Base.Hash32} (nonce : (tx.getAccount target).nonce ≠ 0) :
    tx.AddsNoEmptyAccount ((tx.adoptCode target codeHash).clearPendingCode target) := by
  intro address empty
  rw [TransactionState.getAccountOptional_clearPendingCode] at empty
  by_cases same : address = target
  · -- The adopted account keeps its nonce, which is not 0, so it is not empty.
    subst same
    rw [TransactionState.getAccountOptional_adoptCode_self] at empty
    refine absurd ?_ nonce
    unfold TransactionState.getAccount
    cases hacc : tx.getAccountOptional address with
    | none => rfl
    | some account =>
      rw [hacc, Option.map_some, Option.some_inj] at empty
      exact congrArg State.Account.nonce empty
  · rwa [TransactionState.getAccountOptional_adoptCode_of_ne tx codeHash same] at empty

/-- What a step keeps, with no empty account added. -/
private def FrameAddsNone (a b : Evm fork Meter) : Prop :=
  (SettledStep a b ∧ b.message = a.message ∧ b.code = a.code) ∧
    a.state.AddsNoEmptyAccount b.state

/-- What a call keeps, with no empty account added. -/
private def CallAddsNone (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  CallSettled message state substate meter ended ∧ state.AddsNoEmptyAccount ended.state

/-- What a creation keeps, with no empty account added. -/
private def CreateAddsNone (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  CreateSettled message state substate meter ended ∧ state.AddsNoEmptyAccount ended.state

/-- From Paris, by induction on gas, calls and creations add no empty account.

A creation must start from a nonce below the greatest. -/
private theorem addsNoEmptyAccount_induction [LawfulGasMeter Meter] (hfork : .paris ≤ fork)
    -- The gas of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with a frame `ended`, whether that frame fails or not.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- It keeps what a call keeps, and adds no empty account.
        CallAddsNone message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with a frame `ended`, whether that frame fails or not.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- It keeps what a creation keeps, and adds no empty account.
        CreateAddsNone message state substate meter ended.val) := by
  have T := ((stepRules_settledStep (fork := fork) (Meter := Meter)).and
    stepRules_messageCode).and (stepRules_addsNoEmptyAccount hfork)
  refine processMessage_rel_guarded_byKind (R := FrameAddsNone) (Inv := fun _ => True)
    (Mcall := CallAddsNone) (Mcreate := CreateAddsNone) T.refl T.trans (fun _ _ => trivial)
    (fun evm error _ => T.static (staticStep_exceptionalHalt evm error)) ?_
    (fun _ _ => T.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun h _ => T.static (staticStep_runPrecompile h)) ?_ ?_ n
  · intro evm result _ h
    have r := T.step_of_approve (fun _ ha => ⟨⟨⟨⟨settledLe_approveStep ha,
      nonceLe_approveStep ha⟩, blockState_approveStep ha⟩, (approveStep_eq_ok ha).2.1,
      (approveStep_eq_ok ha).2.2.1⟩, addsNoEmptyAccount_approveStep hfork ha⟩) h
    cases result with
    | next after => exact r
    | child caller message resume =>
      refine ⟨r.1, fun child after hres hc => ?_⟩
      have same := sameContext_of_step_eq_child h hres
      -- The child keeps what a creation keeps, and adds no empty account.
      have hk : CreateAddsNone message caller.state caller.substate.child
          (GasMeter.start message.gas message.reservoir) child := by
        unfold ChildRelByKind ChildRel at hc
        split at hc
        · exact ⟨hc.1.1, hc.2⟩
        · exact hc
      obtain ⟨⟨⟨⟨hs, hn⟩, hp⟩, hm, hcode⟩, hadds⟩ := r.1
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [same.state, state_incorporateChild]
        exact hs.trans hk.1.1.1
      · rw [same.state, state_incorporateChild]
        exact hn.trans hk.1.1.2
      · rw [same.state, state_incorporateChild]
        exact hk.1.2.trans hp
      · rw [same.message, message_incorporateChild]
        exact hm
      · rw [same.code, code_incorporateChild]
        exact hcode
      · rw [same.state, state_incorporateChild]
        exact hadds.trans hk.2
  · intro message state entry substate entrySubstate meter ended hentered hrun
    obtain ⟨⟨hsettled, hm, -⟩, hadds⟩ := hrun trivial
    refine ⟨callSettled_rollbackOnError hentered hsettled hm, ?_⟩
    have same := hsettled.2.trans (blockState_entered hentered)
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · exact .of_getAccountOptional (TransactionState.getAccountOptional_restoreTxState same)
    · refine AddsNoEmptyAccount.trans ?_ hadds
      -- From Paris, a message starts from its state, and may then move ether.
      have start : startState fork message state = state :=
        (startState_cases message state).elim
          (fun early => absurd hfork (Nat.not_le_of_lt early.1)) (·.2)
      rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hmove, -⟩
      · rw [start]
        exact .refl _
      · rw [start] at hmove
        exact addsNoEmptyAccount_moveEther hfork hmove
  · intro message state prepared substate meter evm after guard hprep hmcall hdep
    refine ⟨createSettled_depositCode guard hprep hmcall.1 hdep, ?_⟩
    obtain ⟨⟨⟨⟨-, hn⟩, hp⟩, hm⟩, hadds⟩ := hmcall
    have same := hp.trans (blockState_prepareCreation hprep)
    have adds := (addsNoEmptyAccount_prepareCreation hfork hprep).trans hadds
    -- The deposit of code goes back, keeps the state, writes the code, or adopts a pending one.
    rcases (depositCode_cases hdep).2.2 with hst | hst | hst | ⟨codeHash, -, hst⟩
    · rw [hst]
      exact .of_getAccountOptional (TransactionState.getAccountOptional_restoreTxState same)
    · rw [hst]
      exact adds
    · exact adds.trans (addsNoEmptyAccount_setCode hfork hst)
    · -- From Hegotá, the new account takes the pending indicator, and it holds a nonce.
      rw [hst]
      refine adds.trans (addsNoEmptyAccount_adoptCode fun h0 => ?_)
      have h1 := nonce_ne_zero_prepareCreation guard hprep (Nat.le_trans (by decide) hfork)
      have le := hn evm.message.currentTarget
      rw [h0, hm] at le
      exact h1 (UInt64.le_antisymm le UInt64.zero_le)

/-- From Paris, a call adds no empty account, whether its frame fails or not. -/
theorem addsNoEmptyAccount_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The call runs to the frame `ended`, which may have halted with an error.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- Each empty account after the call was already empty before it.
    state.AddsNoEmptyAccount ended.val.state :=
  ((addsNoEmptyAccount_induction hfork _).1 message state substate meter held rfl ended h).2

/-- From Paris, a creation adds no empty account, whether its frame fails or not. -/
theorem addsNoEmptyAccount_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    -- Each empty account after the creation was already empty before it.
    state.AddsNoEmptyAccount ended.val.state :=
  ((addsNoEmptyAccount_induction hfork _).2 message state substate meter held rfl ended h
    guard).2

end EthLib.Execution.Evm
