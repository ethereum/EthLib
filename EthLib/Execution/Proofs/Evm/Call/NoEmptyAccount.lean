module

public import EthLib.Execution.Proofs.Evm.Call.BlockState
public import EthLib.Execution.Proofs.State.NoEmptyAccount

/-!
# Proofs: from Paris, no message adds an empty account

Each change of an account deletes it if the change leaves it empty.

A frame that fails goes back to the accounts of the state before it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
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
  sstore _ _ _ _ h :=
    .of_getAccountOptional fun _ => TransactionState.getAccountOptional_setStorage h
  tstore _ _ _ _ := .of_getAccountOptional fun _ => rfl
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact addsNoEmptyAccount_selfdestructTransfer hfork run.stateOk
  incrementNonce _ _ _ h := addsNoEmptyAccount_modifyState hfork h
  incorporate h := by rw [state_incorporateChild]; exact h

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

/-- From Paris, by induction on gas, calls and creations add no empty account.

They also keep the block state, so a rollback reads the accounts of its snapshot. -/
private theorem addsNoEmptyAccount_induction [LawfulGasMeter Meter] (hfork : .paris ≤ fork)
    -- The gas of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with a frame `ended`, whether that frame fails or not.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Its state adds no empty account to the starting state, on the same block state.
        state.AddsNoEmptyAccount ended.val.state ∧
          ended.val.state.blockState = state.blockState) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with a frame `ended`, whether that frame fails or not.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Its state adds no empty account to the starting state, on the same block state.
        state.AddsNoEmptyAccount ended.val.state ∧
          ended.val.state.blockState = state.blockState) :=
  ((stepRules_addsNoEmptyAccount hfork).and stepRules_blockState).processMessage
    (M := fun _ state _ _ ended =>
      state.AddsNoEmptyAccount ended.state ∧ ended.state.blockState = state.blockState)
    (fun {message state _ _ _ _ ended} hentered hrun => by
      have same := hrun.2.trans (blockState_entered hentered)
      refine ⟨?_, (blockState_rollbackOnError state ended).trans same⟩
      rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
      · exact .of_getAccountOptional (TransactionState.getAccountOptional_restoreTxState same)
      · refine AddsNoEmptyAccount.trans ?_ hrun.1
        -- From Paris, a message starts from its state, and may then move ether.
        have start : startState fork message state = state :=
          (startState_cases message state).elim
            (fun early => absurd hfork (Nat.not_le_of_lt early.1)) (·.2)
        rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hmove, -⟩
        · rw [start]
          exact .refl _
        · rw [start] at hmove
          exact addsNoEmptyAccount_moveEther hfork hmove)
    (fun hprep hrun hdep => by
      have same := hrun.2.trans (blockState_prepareCreation hprep)
      have adds := (addsNoEmptyAccount_prepareCreation hfork hprep).trans hrun.1
      refine ⟨?_, (blockState_depositCode hdep).trans same⟩
      -- The deposit of code goes back to the state before, keeps the state, or writes the code.
      rcases (depositCode_cases hdep).2.2 with hst | hst | hst
      · rw [hst]
        exact .of_getAccountOptional (TransactionState.getAccountOptional_restoreTxState same)
      · rw [hst]
        exact adds
      · exact adds.trans (addsNoEmptyAccount_setCode hfork hst))
    (fun h => h) n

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
  ((addsNoEmptyAccount_induction hfork _).1 message state substate meter held rfl ended h).1

/-- From Paris, a creation adds no empty account, whether its frame fails or not. -/
theorem addsNoEmptyAccount_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    -- Each empty account after the creation was already empty before it.
    state.AddsNoEmptyAccount ended.val.state :=
  ((addsNoEmptyAccount_induction hfork _).2 message state substate meter held rfl ended h).1

end EthLib.Execution.Evm
