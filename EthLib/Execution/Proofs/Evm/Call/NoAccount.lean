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
open EthLib.Execution.State (MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Whether a message with code runs at an address that is settled in a state. -/
def Hosts (fork : Fork) (message : Message fork) (state : TransactionState) : Prop :=
  message.code.size ≠ 0 → Settled fork state message.currentTarget

/-! ## A run of a frame -/

/-- Whether a frame with code runs at an address that is settled in its state. -/
def FrameHosts (evm : Evm fork Meter) : Prop :=
  evm.code.size ≠ 0 → Settled fork evm.state evm.message.currentTarget

omit [GasMeter Meter] in
/-- A frame related to one that runs at a settled address runs at a settled address too.

The relation keeps the settled accounts, the message and the code. -/
theorem FrameHosts.of_rel {a b : Evm fork Meter} (h : FrameHosts a)
    (r : SettledLe fork a.state b.state ∧ b.message = a.message ∧ b.code = a.code) :
    FrameHosts b := fun hs => by
  rw [r.2.1]
  exact r.1 _ (h (r.2.2 ▸ hs))

/-- A frame with no code takes a step that only stops it. -/
private theorem step_of_size_eq_zero {evm : Evm fork Meter} (h : evm.code.size = 0) :
    step fork evm = .ok (.next (advance { evm with running := false })) :=
  step_of_size_le (by omega)

/-- A step from a frame at a settled address never fails for no account. -/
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
theorem step_eq_child_hosts {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (hosts : FrameHosts evm)
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    Hosts fork message caller.state := by
  intro hsize
  have r := ((stepRules_settledLe.and stepRules_messageCode).step_of_approve (fun _ ha =>
    ⟨settledLe_approveStep ha, (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h).1
  have hev : evm.code.size ≠ 0 := fun h0 => by
    rw [step_of_size_eq_zero h0] at h
    cases h
  -- A call with code runs at the account of the frame that calls it, or at one that holds code.
  rcases step_eq_child_staticCode h call with heq | hstatic
  · rw [heq]
    exact r.1 _ (hosts hev)
  · exact r.1 _ (settled_of_getAccount (.inr (hstatic hsize)))

/-! ## Calls and creations -/

/-- Each step, APPROVE included, keeps the settled accounts, the message and the code. -/
private theorem step_settledLe {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps
      (fun a b => SettledLe fork a.state b.state ∧ b.message = a.message ∧ b.code = a.code)
      (fun caller _ child => SettledLe fork caller.state child.state ∧
        child.message = caller.message ∧ child.code = caller.code) evm :=
  StepRules.step_of_approve ((stepRules_settledLe (fork := fork) (Meter := Meter)).and
    stepRules_messageCode) (fun _ ha => ⟨settledLe_approveStep ha, (approveStep_eq_ok ha).2.1,
      (approveStep_eq_ok ha).2.2.1⟩) h

/-- The rules for no call or creation to fail for no account. -/
private theorem noAccountRules [LawfulGasMeter Meter] :
    -- No failure of a call or creation is an error for no account, at any address.
    MessageErrorRules fork Meter (fun e => ∀ address, e ≠ .state (.noAccount address))
      -- A call runs code only at an address settled in the state that the call starts from.
      (fun message state => Hosts fork message (startState fork message state))
      -- A creation has a new address whose nonce is not the greatest nonce of EIP-2681.
      (fun message state => (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
      -- A frame with code runs at an address settled in its state.
      (FrameHosts (fork := fork) (Meter := Meter)) where
  -- A creation runs at its new address, which has an account once the creation starts.
  prepare {message _ prepared} guard hprep := fun _ => by
    rcases startState_cases message prepared with ⟨hlt, hs⟩ | ⟨hge, hs⟩ <;> rw [hs]
    -- Before Paris, the start of the creation touches it.
    · obtain ⟨account, ha⟩ := Option.isSome_iff_exists.mp
        (State.TransactionState.isSome_getAccountOptional_touchAccount prepared
          message.currentTarget)
      exact ⟨account, ha, .inl hlt⟩
    -- From Paris, the start does not touch it.
    --
    -- Its nonce is at least 1 from Spurious Dragon, so it still has an account.
    · exact settled_of_getAccount (.inl (nonce_ne_zero_prepareCreation guard hprep
        (Nat.le_trans (by decide) hge)))
  transfer _ _ _ hx _ he := by
    cases he
    rcases State.TransactionState.error_moveEther hx with h | h <;> cases h
  enter _ hosts hentered := by
    rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hentry, -⟩
    · exact hosts
    · exact fun hs => settledLe_moveEther hentry _ (hosts hs)
  stepAbort inv hs _ address he := by
    subst he
    exact step_ne_noAccount inv address hs
  -- A precompile fails only for a missing code.
  precompile _ h _ he := by
    obtain ⟨_, rfl⟩ := runPrecompile_eq_error_missingCode h
    cases he
  next inv hs := inv.of_rel
    (step_settledLe hs)
  send inv hs := by
    split
    · rename_i ht
      exact fun hsize => settledLe_startState _ _ _
        (step_eq_child_hosts inv hs (by simp [ht]) hsize)
    · rename_i ht
      exact step_eq_child_create_nonce_ne hs ht
  resumeAbort _ hs hr _ address he := by
    subst he
    exact resume_ne_state hs _ hr
  resumeOk inv hs hc hr := by
    have T := step_settledLe hs
    refine inv.of_rel ⟨?_, ?_, ?_⟩
    · rw [(sameContext_of_step_eq_child hs hr).state, state_incorporateChild]
      refine T.1.1.trans ?_
      simp only [processRunner] at hc
      split at hc
      · exact settledLe_processMessage hc
      · rename_i hnone
        exact settledLe_processCreateMessage (step_eq_child_create_nonce_ne hs hnone) hc
    · rw [(sameContext_of_step_eq_child hs hr).message, message_incorporateChild]
      exact T.1.2.1
    · rw [(sameContext_of_step_eq_child hs hr).code, code_incorporateChild]
      exact T.1.2.2

/-- A call with code only at a settled address never fails for no account.

That error comes only from a write of storage at an address with no account. -/
theorem processMessage_ne_noAccount [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    (hosts : Hosts fork message state) (address : Address) :
    processMessage fork message state substate meter held ≠
      .error (.state (.noAccount address)) :=
  fun h => (noAccountRules.errorsMeet message state substate meter held).1
    (fun hs => settledLe_startState message state _ (hosts hs)) _ h address rfl

/-- No creation fails for a write of storage at an address with no account.

The nonce of its new address must not be the greatest. -/
theorem processCreateMessage_ne_noAccount [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE) (address : Address) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.noAccount address)) :=
  fun h => (noAccountRules.errorsMeet message state substate meter held).2 guard _ h address rfl

end EthLib.Execution.Evm
