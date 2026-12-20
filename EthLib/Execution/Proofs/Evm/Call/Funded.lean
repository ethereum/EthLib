module

public import EthLib.Execution.Proofs.Evm.Call.StateErrors

/-!
# Proofs: a funded call or creation never fails for a balance below an amount

A message whose caller holds its value never fails for a balance below an amount.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A run of a frame -/

omit [GasMeter Meter] in
/-- A push fails with no error of the state. -/
private theorem pushWord_ne_state (evm : Evm fork Meter) (x : Base.U256)
    (s : State.StateError) : pushWord evm x ≠ .error (.state s) := by
  intro h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · cases (Stack.push_eq_error_iff.mp h).2
  · cases h

/-- The resume of a caller after a message it sent fails with no error of the state. -/
theorem resume_ne_state {evm caller child : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (s : State.StateError) :
    resume child ≠ .error (.state s) := by
  intro hr
  rcases step_eq_child_resume h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · rcases Base.bind_eq_error hr with hr | ⟨_, -, hr⟩
    · exact pushWord_ne_state _ _ s hr
    · cases hr
  · rcases Base.bind_eq_error hr with hr | ⟨_, -, hr⟩
    · exact pushWord_ne_state _ _ s hr
    · cases hr

/-! ## Calls and creations -/

/-- The state that a message starts from keeps the balance of every account. -/
private theorem balance_startState (message : Message fork) (state : TransactionState)
    (other : Address) :
    ((startState fork message state).getAccount other).balance =
      (state.getAccount other).balance := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · by_cases same : other = message.currentTarget
    · rw [same, State.TransactionState.getAccount_touchAccount_self]
    · rw [State.TransactionState.getAccount_touchAccount same]

/-- The preparation of a creation keeps the balance of every account. -/
private theorem balance_prepareCreation {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) (other : Address) :
    (prepared.getAccount other).balance = (state.getAccount other).balance := by
  have marked : ((state.destroyStorage address).markAccountCreated address).getAccount other =
      state.getAccount other := rfl
  rcases prepareCreation_eq_ok h with ⟨-, hinc⟩ | ⟨-, rfl⟩
  · by_cases same : other = address
    · subst same
      rw [(State.TransactionState.getAccount_incrementNonce hinc).1, marked]
    · unfold State.TransactionState.getAccount
      rw [(State.TransactionState.getAccount_incrementNonce hinc).2 other same]
      rfl
  · rw [marked]

/-- A move of the value of a funded message fails with no lack of balance. -/
private theorem moveEther_ne_insufficientBalance {message : Message fork}
    {state : TransactionState} (funded : Funded message state)
    (transfers : message.shouldTransferValue = true) (address : Address) :
    state.moveEther fork message.caller message.currentTarget message.value ≠
      .error (.insufficientBalance address) := by
  intro h
  -- The move fails for a lack of balance exactly when the caller holds less than the value.
  have hle := funded transfers
  by_cases same : message.caller = message.currentTarget
  · rw [← same] at h
    exact absurd hle (BitVec.not_le.mpr (State.TransactionState.moveEther_self_eq_error.mp h).1)
  · rcases (State.TransactionState.moveEther_eq_error same).mp h with ⟨hlt, -⟩ | ⟨-, -, hc⟩
    · exact absurd hle (BitVec.not_le.mpr hlt)
    · cases hc

/-- The rules for a funded call or creation never to fail for a balance below an amount.

A funded message is one whose caller holds the value that it moves.

The invariant of a frame is trivial. -/
private theorem fundedRules [LawfulGasMeter Meter] :
    MessageErrorRules fork Meter (fun e => ∀ address, e ≠ .state (.insufficientBalance address))
      Funded Funded (fun _ => True) where
  prepare hk hprep := fun transfers => by
    rw [balance_prepareCreation hprep]
    exact hk transfers
  transfer hf transfers _ hx _ he := by
    cases he
    exact moveEther_ne_insufficientBalance
      (fun t => by rw [balance_startState]; exact hf t) transfers _ hx
  enter _ _ _ := trivial
  stepAbort _ hs _ address he := by
    subst he
    exact step_ne_insufficientBalance _ address hs
  next _ _ := trivial
  send _ hs := by split <;> exact step_eq_child_funded hs
  resumeAbort _ hs hr _ address he := by
    subst he
    exact resume_ne_state hs _ hr
  resumeOk _ _ _ _ := trivial

/-- A funded call or creation never fails for a balance below an amount. -/
theorem processMessage_ne_insufficientBalance_of_gas [LawfulGasMeter Meter]
    -- The gas that the messages below carry.
    (n : Nat) :
    -- Take a call message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The caller holds the value that the message moves, if it moves value.
      Funded message state →
      -- The call does not fail for a balance below an amount, at any address.
      ∀ address, processMessage fork message state substate meter held ≠
        .error (.state (.insufficientBalance address))) ∧
    -- Take a creation message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The caller holds the value that the message moves, if it moves value.
      Funded message state →
      -- The creation does not fail for a balance below an amount, at any address.
      ∀ address, processCreateMessage fork message state substate meter held ≠
        .error (.state (.insufficientBalance address))) :=
  ⟨fun message state substate meter held _ funded address h =>
    (fundedRules.errorsMeet message state substate meter held).1 funded _ h address rfl,
    fun message state substate meter held _ funded address h =>
    (fundedRules.errorsMeet message state substate meter held).2 funded _ h address rfl⟩

/-- A call whose caller holds its value never fails for a balance below an amount. -/
theorem processMessage_ne_insufficientBalance [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (funded : Funded message state)
    (address : Address) :
    processMessage fork message state substate meter held ≠
      .error (.state (.insufficientBalance address)) :=
  (processMessage_ne_insufficientBalance_of_gas message.gas).1 message state substate meter held
    rfl funded address

/-- A creation whose caller holds its value never fails for a balance below an amount. -/
theorem processCreateMessage_ne_insufficientBalance [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (funded : Funded message state)
    (address : Address) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.insufficientBalance address)) :=
  (processMessage_ne_insufficientBalance_of_gas message.gas).2 message state substate meter held
    rfl funded address

end EthLib.Execution.Evm
