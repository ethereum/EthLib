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

/-- A run of a frame never fails for a balance below an amount.

It holds when no funded message that the frame sends fails that way. -/
private theorem runFrame_ne_insufficientBalance [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (never : ∀ caller message lt, Funded message caller.state →
      ∀ address, runChild caller message lt ≠ .error (.state (.insufficientBalance address)))
    {evm : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound} (address : Address) :
    runFrame (step fork) (step_decreases fork) bound runChild evm within ≠
      .error (.state (.insufficientBalance address)) := by
  refine runFrame_induct
    (motive := fun _ _ r => r ≠ .error (.state (.insufficientBalance address)))
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros)
  case case1 _ _ hstep _ =>
    intro h
    cases h
    -- No step fails for a balance below the amount it takes.
    exact step_ne_insufficientBalance _ address hstep
  case case3 hstep _ ih => exact ih
  case case4 hstep _ _ ran =>
    intro h
    cases h
    exact never _ _ _ (step_eq_child_funded hstep) address ran
  case case5 hstep _ _ _ _ _ resumed _ =>
    intro h
    cases h
    exact resume_ne_state hstep _ resumed
  case case7 hstep _ _ _ ran _ resumed _ ih => exact ih
  all_goals nofun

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
        .error (.state (.insufficientBalance address))) := by
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  induction n using Nat.strongRecOn with
  | _ n ih =>
    -- Each message that a frame sends has less gas, so a funded one never fails this way.
    have never : ∀ (caller : Evm fork Meter) (child : Message fork), child.gas < n →
        Funded child caller.state → ∀ address, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) ≠ .error (.state (.insufficientBalance address)) := by
      intro caller child lt funded address h
      split at h
      · exact (ih child.gas lt).1 child _ _ _ _ rfl funded address h
      · exact (ih child.gas lt).2 child _ _ _ _ rfl funded address h
    have call : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
        (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
        Funded message state → ∀ address, processMessage fork message state substate meter held ≠
          .error (.state (.insufficientBalance address)) := by
      intro message state substate meter held hn funded address h
      have start : Funded message (startState fork message state) := fun transfers => by
        rw [balance_startState]
        exact funded transfers
      rw [processMessage_unfold] at h
      simp only [Except.map] at h
      split at h
      · rename_i hdo
        cases h
        -- The run of the frame never fails this way.
        have ran : ∀ {entry : TransactionState} {e} {substate' : Substate}
            (h : runFrame (step fork) (step_decreases fork) message.gas
              (fun caller child _ => match child.target with
                | some _ => processMessage fork child caller.state caller.substate.child
                | none => processCreateMessage fork child caller.state caller.substate.child)
              (startFrame message entry substate' meter) held = .error e),
            e ≠ .state (.insufficientBalance address) := fun hrun he => by
          subst he
          exact runFrame_ne_insufficientBalance
            (fun caller child lt => never caller child (hn ▸ lt)) address hrun
        -- A message that transfers value moves it from its caller to its target when it starts.
        split at hdo
        · rename_i transfers
          rcases Base.bind_eq_error hdo with hm | ⟨entry, -, hdo⟩
          · cases hx : (startState fork message state).moveEther fork message.caller
                message.currentTarget message.value with
            | ok a => rw [hx] at hm; cases hm
            | error e' =>
              rw [hx] at hm
              cases hm
              exact moveEther_ne_insufficientBalance start transfers.1 address hx
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨_, se, hse, he⟩ := runPrecompile_eq_error_code hrun
               cases he; cases State.TransactionState.error_getCode hse)
            | (rename_i hrun; cases hdo; exact ran hrun rfl)
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, -, hdo⟩
          · cases hm
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨_, se, hse, he⟩ := runPrecompile_eq_error_code hrun
               cases he; cases State.TransactionState.error_getCode hse)
            | (rename_i hrun; cases hdo; exact ran hrun rfl)
      · cases h
    refine ⟨call, fun message state substate meter held hn funded address h => ?_⟩
    obtain ⟨prepared, hprep, hm⟩ := processCreateMessage_eq_error_iff.mp h
    -- A creation prepares its new address, and that keeps every balance.
    have ready : Funded message prepared := fun transfers => by
      rw [balance_prepareCreation hprep]
      exact funded transfers
    exact call message prepared substate meter held hn ready address hm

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
