module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Evm.Call.Codes
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: no call or creation aborts for a missing code, on a state that holds every code

Every change of the state in a step fails only with an error other than a missing code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork Hash32)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes hasCodes_incrementNonce hasCodes_moveEther
  hasCodes_of_getCode hasCodes_touchAccount)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Results with no missing code -/

/-- The result is not a failure for a missing code. -/
def NoMiss {α : Type} (r : Except EvmError α) : Prop :=
  ErrorsMeet (fun e => ∀ c, e ≠ .state (.missingCode c)) r

/-- A result that never aborts has no missing code. -/
private theorem NoMiss.of_noAbort {α : Type} {r : Except EvmError α}
    (h : Base.ErrorsMeet (·.aborts = false) r) : NoMiss r := by
  rintro e he c rfl
  cases h _ he

/-- A result with no missing code is not a failure for a given missing code. -/
private theorem NoMiss.ne {α : Type} {r : Except EvmError α} (h : NoMiss r) (c : Hash32) :
    r ≠ .error (.state (.missingCode c)) :=
  fun he => h _ he c rfl

/-- A result that is never a failure for a missing code has no missing code. -/
private theorem NoMiss.of_ne {α : Type} {r : Except EvmError α}
    (h : ∀ c, r ≠ .error (.state (.missingCode c))) : NoMiss r :=
  fun _ he c hc => h c (by cases hc; exact he)

/-- A write of the state that fails with no missing code has none as an error of the frame. -/
private theorem NoMiss.mapError_state {α : Type} {x : Except State.StateError α}
    (h : ∀ c, x ≠ .error (.missingCode c)) : NoMiss (x.mapError EvmError.state) := by
  exact ErrorsMeet.mapError fun _ he c hc => h c (by cases hc; exact he)

/-- A change of an account has no missing code when the change to the account has none. -/
theorem modifyState_ne_missingCode {tx : TransactionState} {address : Base.Address}
    {f : State.Account → Except State.StateError State.Account}
    (hf : ∀ account c, f account ≠ .error (.missingCode c)) (c : Hash32) :
    tx.modifyState fork address f ≠ .error (.missingCode c) := by
  intro h
  rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
  · exact hf _ c h
  · dsimp only at h
    split at h <;> cases h

/-- A debit fails with no missing code. -/
private theorem debit_ne_missingCode (address : Base.Address) (amount : Base.U256)
    (account : State.Account) (c : Hash32) :
    State.Account.debit address amount account ≠ .error (.missingCode c) := by
  unfold State.Account.debit
  split <;> nofun

/-- A credit fails with no missing code. -/
private theorem credit_ne_missingCode (address : Base.Address) (amount : Base.U256)
    (account : State.Account) (c : Hash32) :
    State.Account.credit address amount account ≠ .error (.missingCode c) := by
  unfold State.Account.credit
  split <;> nofun

/-- A move of ether fails with no missing code. -/
private theorem moveEther_ne_missingCode (tx : TransactionState) (sender recipient : Base.Address)
    (amount : Base.U256) (c : Hash32) :
    tx.moveEther fork sender recipient amount ≠ .error (.missingCode c) := by
  intro h
  rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
  · exact modifyState_ne_missingCode (debit_ne_missingCode _ _) c h
  · exact modifyState_ne_missingCode (credit_ne_missingCode _ _) c h

/-- A write of storage fails with no missing code. -/
private theorem setStorage_ne_missingCode (tx : TransactionState) (address : Base.Address)
    (key : Base.Bytes32) (value : Base.U256) (c : Hash32) :
    tx.setStorage address key value ≠ .error (.missingCode c) := by
  unfold TransactionState.setStorage
  split <;> nofun

/-- A rise of a nonce fails with no missing code. -/
private theorem incrementNonce_ne_missingCode (tx : TransactionState) (address : Base.Address)
    (c : Hash32) : tx.incrementNonce fork address ≠ .error (.missingCode c) :=
  modifyState_ne_missingCode (fun _ _ h => by cases h) c

/-- A move of the balance of a destroyed account fails with no missing code. -/
private theorem selfdestructTransfer_ne_missingCode (tx : TransactionState)
    (originator beneficiary : Base.Address) (c : Hash32) :
    selfdestructTransfer fork tx originator beneficiary ≠ .error (.missingCode c) := by
  intro h
  unfold selfdestructTransfer at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · exact moveEther_ne_missingCode _ _ _ _ c h
    · split at h
      · exact modifyState_ne_missingCode (fun _ _ h => by cases h) c h
      · cases h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · exact modifyState_ne_missingCode (credit_ne_missingCode _ _) c h
    · exact modifyState_ne_missingCode (fun _ _ h => by cases h) c h

/-- The rest of an instruction that keeps its reads has no missing code when the rest has none. -/
private theorem NoMiss.keepReads {α : Type} {evm : Evm fork Meter} {halted : Evm fork Meter → α}
    {rest : Except EvmError α} (h : NoMiss rest) : NoMiss (keepReads evm halted rest) := by
  intro e hc c he
  unfold Evm.keepReads at hc
  split at hc
  · split at hc
    · cases hc
      exact h _ rfl c he
    · cases hc
  · cases hc

/-- A failure of encoding is not a missing code. -/
private theorem NoMiss.mapError_encoding {α : Type} (x : Except Serialization.Rlp.RlpError α) :
    NoMiss (x.mapError EvmError.encoding) := by
  exact ErrorsMeet.mapError fun _ _ _ hc => by cases hc

/-- Walk a sequence of parts, each with no missing code. -/
local macro "no_miss" : tactic =>
  `(tactic| repeat' (first
    | exact ErrorsMeet.ok _
    | exact ErrorsMeet.pure _
    | exact NoMiss.of_noAbort (errorsMeet_popWord _)
    | exact NoMiss.of_noAbort (errorsMeet_pushWord _ _)
    | exact NoMiss.of_noAbort (errorsMeet_chargeGas _ _)
    | exact NoMiss.of_noAbort (errorsMeet_chargeStateGas _ _)
    | exact NoMiss.of_noAbort (errorsMeet_chargeGasAndMemory _ _ _)
    | exact NoMiss.of_noAbort (errorsMeet_checkGas _ _)
    | exact ErrorsMeet.throw nofun
    | exact ErrorsMeet.error nofun
    | refine ErrorsMeet.bind ?_ fun _ _ => ?_
    | refine ErrorsMeet.map _ ?_
    | refine NoMiss.keepReads ?_
    | exact NoMiss.mapError_state (setStorage_ne_missingCode _ _ _ _)
    | exact NoMiss.mapError_state (incrementNonce_ne_missingCode _ _)
    | exact NoMiss.mapError_state (selfdestructTransfer_ne_missingCode _ _ _)
    | exact NoMiss.mapError_encoding _
    | split))

/-! ## The instructions that read no code -/

/-- Each instruction of the environment has no missing code. -/
private theorem noMiss_environmentStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [environmentStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [blockhashStep, blobhashStep, readNumber, readFrame]; no_miss)

/-- Each instruction of storage has no missing code. -/
private theorem noMiss_storageStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> simp only [sloadStep, sstoreStep] <;> no_miss

/-! ## The instructions that read code

Only EXTCODESIZE, EXTCODECOPY and the call instructions read code.

Each reads the code of an account in the state of its frame, or that of its delegate.
-/

/-- A static step keeps the code of each account available. -/
private theorem hasCodes_static {a b : Evm fork Meter} (h : StaticStep a b)
    (available : HasCodes a.state) : HasCodes b.state :=
  (stepRules_hasCodes.static h).2.1 available

omit [GasMeter Meter] in
/-- A read of code from a state that holds every code has no missing code. -/
private theorem noMiss_getAccountCode {evm : Evm fork Meter} (available : HasCodes evm.state)
    (address : Base.Address) :
    NoMiss ((evm.state.getAccountCode address).mapError EvmError.state) := by
  -- A run aborts with a missing code when it reads the code of a hash that the state lacks.
  obtain ⟨code, hc⟩ := available address
  intro c h
  simp [TransactionState.getAccountCode, hc, Except.mapError] at h

/-- EXTCODESIZE from a state that holds every code has no missing code. -/
private theorem noMiss_extcodesizeStep [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (extcodesizeStep evm) := by
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨w, e1⟩ h1 => ?_
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_chargeGas _ _)) fun e2 h2 => ?_
  refine ErrorsMeet.bind (noMiss_getAccountCode (hasCodes_static ?_ available) _) fun _ _ => ?_
  · exact (((StaticStep.of_sameContext (popWord_sameContext h1)).trans
      (staticStep_accessAddress e1 _)).trans (.of_sameContext (chargeGas_sameContext h2))).trans
      (staticStep_recordAccountRead _ _)
  · no_miss

/-- EXTCODECOPY from a state that holds every code has no missing code. -/
private theorem noMiss_extcodecopyStep [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (extcodecopyStep evm) := by
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e1⟩ h1 => ?_
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e2⟩ h2 => ?_
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e3⟩ h3 => ?_
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e4⟩ h4 => ?_
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_chargeGasAndMemory _ _ _))
    fun e5 h5 => ?_
  refine ErrorsMeet.bind (noMiss_getAccountCode (hasCodes_static ?_ available) _) fun _ _ => ?_
  · exact (((((((StaticStep.of_sameContext (popWord_sameContext h1)).trans
      (.of_sameContext (popWord_sameContext h2))).trans
      (.of_sameContext (popWord_sameContext h3))).trans
      (.of_sameContext (popWord_sameContext h4))).trans (staticStep_accessAddress e4 _)).trans
      (.of_sameContext (chargeGasAndMemory_sameContext h5))).trans
      (staticStep_recordAccountRead _ _))
  · no_miss

/-- Each instruction that reads another account, from a state with every code, has none missing. -/
private theorem noMiss_accountStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some run) {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (run evm) := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | exact noMiss_extcodesizeStep available
    | exact noMiss_extcodecopyStep available
    | (simp only [balanceStep, extcodehashStep, readFrame]; no_miss)

/-- The access to a delegate from a state that holds every code has no missing code. -/
private theorem noMiss_accessDelegation {evm : Evm fork Meter} (available : HasCodes evm.state)
    (address : Base.Address) (known : Nat) : NoMiss (accessDelegation evm address known) := by
  refine ErrorsMeet.bind (noMiss_getAccountCode available _) fun code _ => ?_
  dsimp only
  split
  · refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_checkGas _ _)) fun _ _ => ?_
    refine ErrorsMeet.bind (noMiss_getAccountCode (hasCodes_static
      ((staticStep_accessAddress _ _).trans (staticStep_recordAccountRead _ _)) available) _)
      fun _ _ => ErrorsMeet.pure _
  · exact ErrorsMeet.pure _

/-- SELFDESTRUCT has no missing code. -/
private theorem noMiss_selfdestructOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [selfdestructStep, finishSelfdestruct]
  no_miss

/-- An instruction that gives the next frame, from a state with every code, has none missing. -/
private theorem noMiss_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run)
    {evm : Evm fork Meter} (available : HasCodes evm.state) : NoMiss (run evm) := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact NoMiss.of_noAbort (errorsMeet_stackOnlyStep hf evm)
  rcases orElse_eq_some hrun with hf | hrun
  · exact NoMiss.of_noAbort (errorsMeet_controlFlowStep hf evm)
  rcases orElse_eq_some hrun with hf | hrun
  · exact NoMiss.of_noAbort (errorsMeet_memoryDataStep hf evm)
  rcases orElse_eq_some hrun with hf | hrun
  · exact NoMiss.of_noAbort (errorsMeet_returnOpStep hf evm)
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_environmentStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_accountStep hf available
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_storageStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact NoMiss.of_noAbort (errorsMeet_transientStorageStep hf evm)
  rcases orElse_eq_some hrun with hf | hf
  · exact NoMiss.of_noAbort (errorsMeet_logOpStep hf evm)
  · exact noMiss_selfdestructOpStep hf evm

/-! ## The calls and the creations -/

/-- A step of a call instruction from a state that holds every code has no missing code. -/
private theorem noMiss_callStep [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (callStep kind evm) := by
  simp only [callStep_eq]
  refine ErrorsMeet.bind (by simp only [popCallOperands, popCallValue]; no_miss)
    fun ⟨call, e1⟩ h1 => ?_
  dsimp only
  split
  · exact ErrorsMeet.bind (ErrorsMeet.throw nofun) fun _ h => by cases h
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_checkGas _ _)) fun _ _ => ?_
  refine NoMiss.keepReads (ErrorsMeet.bind
    (noMiss_accessDelegation (hasCodes_static ?_ available) _ _) fun _ _ => ?_)
  · exact (((staticStep_popCallOperands h1).1.trans (staticStep_accessAddress e1 _)).trans
      (staticStep_recordAccountRead _ _))
  · simp only [payCall_eq, finishCall, finishCallUsing, genericCall, skipCall]
    no_miss

/-- A step of CREATE or CREATE2 has no missing code. -/
private theorem noMiss_createStep [LawfulGasMeter Meter] {create2 : Bool} (evm : Evm fork Meter) :
    NoMiss (createStep create2 evm) := by
  simp only [createStep, createStepUsing, popSalt, genericCreateUsing, launchCreateUsing,
    creationAddress, skipCall]
  no_miss

/-- An instruction that may send a message, from a state with every code, has none missing. -/
private theorem noMiss_messageInstruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hrun : messageInstruction fork op = some run) {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (run evm) := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact noMiss_callStep available
  · exact noMiss_createStep evm

/-- A step from a frame whose state holds every code never aborts for a missing code. -/
theorem step_ne_missingCode [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (available : HasCodes evm.state) (codeHash : Hash32) :
    step fork evm ≠ .error (.state (.missingCode codeHash)) := by
  unfold step stepWith
  dsimp (config := { zeta := false }) only [id]
  split
  · dsimp only
    split
    · nofun
    · split
      · exact NoMiss.ne (ErrorsMeet.map _ (noMiss_instruction (by assumption) available)) codeHash
      · split
        · exact (noMiss_messageInstruction (by assumption) available).ne codeHash
        · nofun
  · exact NoMiss.ne (ErrorsMeet.map _ (ErrorsMeet.ok _)) codeHash

/-! ## A run of a frame -/

/-- The resume of a caller after a message it sent has no missing code. -/
private theorem noMiss_resume [LawfulGasMeter Meter] {evm caller child : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) : NoMiss (resume child) := by
  -- A caller resumes from its child with no lookup of code.
  rcases step_eq_child_resume h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp only [resumeCall]
    no_miss
  · simp only [resumeCreate]
    no_miss

/-- A run of a frame from a state that holds every code never aborts for a missing code. -/
private theorem runFrame_ne_missingCode [LawfulGasMeter Meter] {bound : Nat}
    -- The runner of the messages that the frame sends.
    {runChild : MessageRunner fork Meter bound}
    -- Each message that the runner runs from a state with every code never aborts for one.
    (never : ∀ caller message lt, HasCodes caller.state → NoMiss (runChild caller message lt))
    -- Each message that the runner completes from such a state leaves a state with every code.
    (keeps : ∀ caller message lt ended, runChild caller message lt = .ok ended →
      HasCodes caller.state → HasCodes ended.val.state)
    -- The frame holds at most `bound` gas.
    {evm : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The state of the frame holds every code.
    (available : HasCodes evm.state) :
    -- The run of the frame never aborts for a missing code.
    NoMiss (runFrame (step fork) (step_decreases fork) bound runChild evm within) := by
  revert available
  refine runFrame_induct
    (motive := fun evm _ r => HasCodes evm.state → NoMiss r)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i available)
  case case1 _ _ hstep _ =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    exact step_ne_missingCode available c hstep
  case case3 hstep _ ih => exact ih ((stepRules_hasCodes.step hstep).2.1 available)
  case case4 hstep _ _ ran =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    exact NoMiss.ne (never _ _ _ ((stepRules_hasCodes.step hstep).1.2.1 available)) c ran
  case case5 hstep _ _ _ _ _ resumed _ =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    exact NoMiss.ne (noMiss_resume hstep) c resumed
  -- After its child, the caller still holds every code, so every frame of the run does.
  case case7 hstep _ _ _ ran _ resumed _ ih =>
    refine ih ?_
    rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    exact keeps _ _ _ _ ran ((stepRules_hasCodes.step hstep).1.2.1 available)
  all_goals exact ErrorsMeet.ok _

/-- No call or creation from a state that holds every code aborts for a missing code. -/
theorem processMessage_ne_missingCode_of_gas [LawfulGasMeter Meter]
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, which has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The state holds every code.
      HasCodes state →
      -- The call does not abort for a missing code, whatever its hash.
      ∀ codeHash, processMessage fork message state substate meter held ≠
        .error (.state (.missingCode codeHash))) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, which has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The state holds every code.
      HasCodes state →
      -- The creation does not abort for a missing code, whatever its hash.
      ∀ codeHash, processCreateMessage fork message state substate meter held ≠
        .error (.state (.missingCode codeHash))) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    -- Each message that the frame sends has less gas, so it never aborts this way and keeps codes.
    have never : ∀ (caller : Evm fork Meter) (child : Message fork), child.gas < n →
        HasCodes caller.state → NoMiss (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) := by
      intro caller child lt available
      refine NoMiss.of_ne fun c h => ?_
      split at h
      · exact (ih child.gas lt).1 child _ _ _ _ rfl available c h
      · exact (ih child.gas lt).2 child _ _ _ _ rfl available c h
    -- Every call and creation keeps the code of each account available.
    have keeps : ∀ (caller : Evm fork Meter) (child : Message fork) ended, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) = .ok ended → HasCodes caller.state →
        HasCodes ended.val.state := by
      intro caller child ended h available
      split at h
      · exact hasCodes_processMessage h available
      · exact hasCodes_processCreateMessage h available
    have call : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
        (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
        HasCodes state → NoMiss (processMessage fork message state substate meter held) := by
      intro message state substate meter held hn available
      refine NoMiss.of_ne fun c h => ?_
      have start : HasCodes (startState fork message state) := by
        rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
        · exact hasCodes_touchAccount _ available
        · exact available
      rw [processMessage_unfold] at h
      simp only [Except.map] at h
      split at h
      · rename_i hdo
        cases h
        -- The frame starts from a state with every code, so its run never aborts this way.
        have ran : ∀ {entry : TransactionState}, HasCodes entry → ∀ {e} {substate' : Substate}
            (h : runFrame (step fork) (step_decreases fork) message.gas
              (fun caller child _ => match child.target with
                | some _ => processMessage fork child caller.state caller.substate.child
                | none => processCreateMessage fork child caller.state caller.substate.child)
              (startFrame message entry substate' meter) held = .error e),
            e ≠ .state (.missingCode c) := fun entered _ _ hrun he => by
          subst he
          exact runFrame_ne_missingCode (fun caller child lt => never caller child (hn ▸ lt))
            (fun caller child _ ended ran => keeps caller child ended ran) entered _ hrun c rfl
        split at hdo
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · exact NoMiss.ne (NoMiss.mapError_state (moveEther_ne_missingCode _ _ _ _)) c hm
          have entered := hasCodes_moveEther (Base.mapError_ok_iff.mp hentry) start
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo; exact ran entered hrun rfl)
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · cases hm
          cases hentry
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo; exact ran start hrun rfl)
      · cases h
    refine ⟨fun message state substate meter held hn available c =>
      NoMiss.ne (call message state substate meter held hn available) c,
      fun message state substate meter held hn available c h => ?_⟩
    obtain ⟨prepared, hprep, hm⟩ := processCreateMessage_eq_error_iff.mp h
    have marked : HasCodes ((state.destroyStorage message.currentTarget).markAccountCreated
        message.currentTarget) := hasCodes_of_getCode (fun _ => rfl) (fun _ => .inl rfl) available
    have ready : HasCodes prepared := by
      rcases prepareCreation_eq_ok hprep with ⟨-, hprep⟩ | ⟨-, rfl⟩
      · exact hasCodes_incrementNonce hprep marked
      · exact marked
    exact NoMiss.ne (call message prepared substate meter held hn ready) c hm

/-- A call from a state that holds the code of every account never aborts for a missing code. -/
theorem processMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (codeHash : Hash32) :
    processMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  (processMessage_ne_missingCode_of_gas message.gas).1 message state substate meter held rfl
    available codeHash

/-- A creation from a state that holds every code never aborts for a missing code. -/
theorem processCreateMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (codeHash : Hash32) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  (processMessage_ne_missingCode_of_gas message.gas).2 message state substate meter held rfl
    available codeHash

end EthLib.Execution.Evm
