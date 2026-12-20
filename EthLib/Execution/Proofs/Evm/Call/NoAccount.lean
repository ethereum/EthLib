module

public import EthLib.Execution.Proofs.Evm.Call.Settled
public import EthLib.Execution.Proofs.Evm.Call.Funded

/-!
# Proofs: no creation, and no hosted call, fails to write storage for lack of an account

A hosted call is one that runs with code only at a settled address.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Whether a message with code runs at an address that is settled in a state. -/
def Hosts (fork : Fork) (message : Message fork) (state : TransactionState) : Prop :=
  message.code.size ≠ 0 → Settled fork state message.currentTarget

/-! ## A run of a frame -/

/-- Whether a frame with code runs at an address that is settled in its state. -/
private def FrameHosts (evm : Evm fork Meter) : Prop :=
  evm.code.size ≠ 0 → Settled fork evm.state evm.message.currentTarget

omit [GasMeter Meter] in
/-- A frame related to one that runs at a settled address runs at a settled address too.

The relation keeps the settled accounts, the message and the code. -/
private theorem FrameHosts.of_rel {a b : Evm fork Meter} (h : FrameHosts a)
    (r : SettledLe fork a.state b.state ∧ b.message = a.message ∧ b.code = a.code) :
    FrameHosts b := fun hs => by
  rw [r.2.1]
  exact r.1 _ (h (r.2.2 ▸ hs))

/-- A frame with no code takes a step that only stops it. -/
private theorem step_of_size_eq_zero {evm : Evm fork Meter} (h : evm.code.size = 0) :
    step fork evm = .ok (.next (advance { evm with running := false })) :=
  step_of_size_le (by omega)

/-- A step from a frame that runs at a settled address never fails for no account. -/
private theorem step_ne_noAccount [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (hosts : FrameHosts evm) (address : Address) :
    step fork evm ≠ .error (.state (.noAccount address)) := by
  intro h
  rcases step_eq_error_state h with ⟨_, h1⟩ | ⟨-, hnone⟩ | ⟨_, h1⟩
  · cases h1
  -- A frame runs an instruction only when it has code.
  · have hsize : evm.code.size ≠ 0 := fun h0 => by
      rw [step_of_size_eq_zero h0] at h
      cases h
    -- SSTORE writes the storage of the address its frame runs at, and fails when it has no account.
    obtain ⟨account, ha, -⟩ := hosts hsize
    rw [ha] at hnone
    cases hnone
  · cases h1

/-- Each call that a step sends runs with code only at a settled address.

The step must start from a frame that runs at a settled address. -/
private theorem step_eq_child_hosts {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (hosts : FrameHosts evm)
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    Hosts fork message caller.state := by
  intro hsize
  have r := ((stepRules_settledLe.and stepRules_messageCode).step h).1
  have hev : evm.code.size ≠ 0 := fun h0 => by
    rw [step_of_size_eq_zero h0] at h
    cases h
  -- A call with code runs at the account of the frame that calls it, or at one that holds code.
  rcases step_eq_child_staticCode h call with heq | hstatic
  · rw [heq]
    exact r.1 _ (hosts hev)
  · exact r.1 _ (settled_of_getAccount (.inr (hstatic hsize)))

/-! ## Calls and creations -/

/-- A move of ether never fails for no account. -/
private theorem moveEther_ne_noAccount (tx : TransactionState) (sender recipient : Address)
    (amount : Base.U256) (address : Address) :
    (tx.moveEther fork sender recipient amount).mapError EvmError.state ≠
      .error (.state (.noAccount address)) := by
  intro h
  cases hx : tx.moveEther fork sender recipient amount with
  | ok a => rw [hx] at h; cases h
  | error e =>
    rw [hx] at h
    cases h
    rcases State.TransactionState.error_moveEther hx with h | h <;> cases h

/-- The rules for no call or creation to fail for no account. -/
private theorem noAccountRules [LawfulGasMeter Meter] :
    -- No failure of a call or creation is an error for no account, at any address.
    MessageErrorRules fork Meter (fun e => ∀ address, e ≠ .state (.noAccount address))
      -- A call hosts its code only at an address settled in `startState` of its state.
      (fun message state => Hosts fork message (startState fork message state))
      -- A creation meets its condition always.
      (fun _ _ => True)
      -- A frame with code runs at an address settled in its state.
      (FrameHosts (fork := fork) (Meter := Meter)) where
  prepare {message _ prepared} _ hprep := fun _ => by
    rcases startState_cases message prepared with ⟨hlt, hs⟩ | ⟨hge, hs⟩ <;> rw [hs]
    -- Before Paris, the start of the creation touches it.
    · obtain ⟨account, ha⟩ := Option.isSome_iff_exists.mp
        (State.TransactionState.isSome_getAccountOptional_touchAccount prepared
          message.currentTarget)
      exact ⟨account, ha, .inl hlt⟩
    -- From Paris, the start does not touch it.
    --
    -- Its nonce is at least 1 from Spurious Dragon, so it still has an account.
    · exact settled_of_getAccount (.inl (nonce_ne_zero_prepareCreation hprep
        (Nat.le_trans (by decide) hge)))
  transfer _ _ _ hx _ he := by
    cases he
    exact moveEther_ne_noAccount _ _ _ _ _ (by rw [hx]; rfl)
  enter _ hosts hentered := by
    rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hentry, -⟩
    · exact hosts
    · exact fun hs => settledLe_moveEther hentry _ (hosts hs)
  stepAbort inv hs _ address he := by
    subst he
    exact step_ne_noAccount inv address hs
  next inv hs := inv.of_rel
    ((stepRules_settledLe.and stepRules_messageCode).step hs)
  send inv hs := by
    split
    · rename_i ht
      exact fun hsize => settledLe_startState _ _ _
        (step_eq_child_hosts inv hs (by simp [ht]) hsize)
    · trivial
  resumeAbort _ hs hr _ address he := by
    subst he
    exact resume_ne_state hs _ hr
  resumeOk inv hs hc hr := by
    have T := (stepRules_settledLe.and stepRules_messageCode).step hs
    refine inv.of_rel ⟨?_, ?_, ?_⟩
    · rw [(sameContext_of_step_eq_child hs hr).state, state_incorporateChild]
      refine T.1.1.trans ?_
      simp only [messageRunner] at hc
      split at hc
      · exact settledLe_processMessage hc
      · exact settledLe_processCreateMessage hc
    · rw [(sameContext_of_step_eq_child hs hr).message, message_incorporateChild]
      exact T.1.2.1
    · rw [(sameContext_of_step_eq_child hs hr).code, code_incorporateChild]
      exact T.1.2.2

/-- No call or creation fails for a write of storage at an address with no account. -/
theorem processMessage_ne_noAccount_of_gas [LawfulGasMeter Meter]
    -- The gas of the messages, a parameter; the induction is in the rules of message errors.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, which has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs with code only at an address settled in the state.
      Hosts fork message state →
      -- The call does not fail for no account, at any address.
      ∀ address, processMessage fork message state substate meter held ≠
        .error (.state (.noAccount address))) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, which has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation does not fail for no account, at any address.
      ∀ address, processCreateMessage fork message state substate meter held ≠
        .error (.state (.noAccount address))) :=
  ⟨fun message state substate meter held _ hosts address h =>
    (noAccountRules.errorsMeet message state substate meter held).1
      (fun hs => settledLe_startState message state _ (hosts hs)) _ h address rfl,
    fun message state substate meter held _ address h =>
    (noAccountRules.errorsMeet message state substate meter held).2 trivial _ h address rfl⟩

/-- A call whose code runs only at a settled address never fails for no account.

That error comes only from a write of storage at an address with no account. -/
theorem processMessage_ne_noAccount [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hosts : Hosts fork message state)
    (address : Address) :
    processMessage fork message state substate meter held ≠
      .error (.state (.noAccount address)) :=
  (processMessage_ne_noAccount_of_gas message.gas).1 message state substate meter held rfl hosts
    address

/-- No creation fails for a write of storage at an address with no account. -/
theorem processCreateMessage_ne_noAccount [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (address : Address) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.noAccount address)) :=
  (processMessage_ne_noAccount_of_gas message.gas).2 message state substate meter held rfl address

end EthLib.Execution.Evm
