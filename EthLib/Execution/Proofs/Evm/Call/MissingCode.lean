module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Evm.Call.Codes
import EthLib.Execution.Proofs.Evm.Call.Funded
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: no call or creation aborts for a missing code, on a state that holds every code

Every change of the state in a step fails only with an error other than a missing code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork Hash32)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes PendingCodesValid
  pendingCodesValid_modifyState pendingCodesValid_moveEther pendingCodesValid_touchAccount
  hasCodes_incrementNonce hasCodes_moveEther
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

/-- A charge of state gas for a slot has no missing code. -/
private theorem noMiss_chargeSlotStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    NoMiss (chargeSlotStateGas evm address key amount) := by
  unfold chargeSlotStateGas
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_chargeStateGas _ _)) fun _ _ => ?_
  split
  · split <;> exact ErrorsMeet.pure _
  · exact ErrorsMeet.pure _

omit [GasMeter Meter] in
/-- A read of a value of a frame transaction has no missing code. -/
private theorem noMiss_available {α : Type} (x : Option α) : NoMiss (available x) := by
  intro e h c he
  subst he
  cases available_error h

omit [GasMeter Meter] in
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
    | exact noMiss_chargeSlotStateGas _ _ _ _
    | exact noMiss_available _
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

omit [GasMeter Meter] in
/-- A static step keeps the code of each account available. -/
private theorem hasCodes_static {a b : Evm fork Meter} (h : StaticStep a b)
    (available : HasCodes a.state) : HasCodes b.state :=
  hasCodes_of_getCode h.tracker.getCode
    (fun address => .inl (by rw [getAccount_of_staticStep h])) available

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

/-- SETSELFDELEGATE from a state that holds every code has no missing code. -/
private theorem noMiss_setselfdelegateOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setselfdelegateOpStep fork op = some run) {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (run evm) := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold setselfdelegateStep
  -- A static frame halts.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    intro e he c hc
    cases he
    cases hc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_popWord _)) fun ⟨w, e1⟩ h1 => ?_
  have c1 : StaticStep evm e1 := .of_sameContext (popWord_sameContext h1)
  dsimp only
  refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_chargeGas _ _)) fun e2 h2 => ?_
  have c2 : StaticStep evm e2 := c1.trans (.of_sameContext (chargeGas_sameContext h2))
  -- The code of the current account is in the state.
  refine ErrorsMeet.bind (noMiss_getAccountCode (hasCodes_static c2 available) _) fun _ _ => ?_
  split
  · exact NoMiss.of_ne fun c h => by
      simp [throw, throwThe, MonadExceptOf.throw] at h
  split
  · exact NoMiss.of_ne fun c h => by
      simp [throw, throwThe, MonadExceptOf.throw] at h
  · refine ErrorsMeet.bind (NoMiss.of_noAbort (errorsMeet_chargeGas _ _)) fun _ _ => ?_
    no_miss

/-- Each instruction of a frame transaction has no missing code.

APPROVE never aborts. -/
private theorem noMiss_frameStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq] at hstep <;>
      subst hstep
    case approve =>
      intro e h c he
      subst he
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact NoMiss.of_noAbort (errorsMeet_popWord _) _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact NoMiss.of_noAbort (errorsMeet_popWord _) _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact NoMiss.of_noAbort (errorsMeet_popWord _) _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact NoMiss.of_noAbort (errorsMeet_chargeGasAndMemory _ _ _) _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · cases available_error h
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · cases available_error h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      · cases h
      · rename_i heq
        cases h
        cases attemptApproval_aborted heq
      · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
        · exact NoMiss.of_noAbort (errorsMeet_chargeStateGas _ _) _ h c rfl
        · cases h
    case txparam => simp only [txparamStep]; no_miss
    case framedataload => simp only [framedataloadStep]; no_miss
    case frameparam => simp only [frameparamStep]; no_miss
    case hasclaim => simp only [hasclaimStep]; no_miss
    all_goals simp only [frameCopy]; no_miss
  · cases hstep

/-- An instruction that gives the next frame, from a state with every code, has none missing. -/
private theorem noMiss_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run)
    {evm : Evm fork Meter} (available : HasCodes evm.state) : NoMiss (run evm) :=
  errorsMeet_instruction (fun _ h c he => by cases he; cases h) hrun
    (noMiss_environmentStep · evm) (noMiss_accountStep · available) (noMiss_storageStep · evm)
    (noMiss_selfdestructOpStep · evm) (noMiss_frameStep · evm)
    (noMiss_setselfdelegateOpStep · available)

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
private theorem noMiss_createStep [LawfulGasMeter Meter] {kind : CreateKind}
    (evm : Evm fork Meter) :
    NoMiss (createStep kind evm) := by
  simp only [createStep, createStepUsing, CreateKind.popScheme, genericCreateUsing,
    launchCreateUsing,
    CreateScheme.address, skipCall]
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
    step fork evm ≠ .error (.state (.missingCode codeHash)) :=
  NoMiss.ne (errorsMeet_step (fun _ _ => nofun) (fun _ _ => nofun)
    (noMiss_instruction · available) (noMiss_messageInstruction · available)) codeHash

/-- Every successful step keeps the parent state and every code, APPROVE included. -/
private theorem step_hasCodes {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b => CodesKept fork a.state b.state)
      (fun caller _ child => CodesKept fork caller.state child.state) evm :=
  stepRules_hasCodes.step_of_approve (fun _ ha => codesKept_approveStep ha) h

/-! ## Calls and creations -/

/-- The rules for no call or creation to abort for a missing code.

Each condition, and the invariant of a frame, is that the state holds every code.

From Hegotá, the pending code hashes of the state must also be valid. -/
private theorem missingCodeRules [LawfulGasMeter Meter] :
    MessageErrorRules fork Meter (fun e => ∀ c, e ≠ .state (.missingCode c))
      (fun _ state => HasCodes state ∧ (.hegota ≤ fork → PendingCodesValid state))
      (fun _ state => HasCodes state ∧ (.hegota ≤ fork → PendingCodesValid state))
      (fun evm : Evm fork Meter =>
        HasCodes evm.state ∧ (.hegota ≤ fork → PendingCodesValid evm.state)) where
  prepare valid hprep := ⟨(hasCodes_prepareCreation hprep).1 valid.1,
    fun hf => (hasCodes_prepareCreation hprep).2.2 (valid.2 hf)⟩
  transfer _ _ _ hx _ he := by
    cases he
    exact moveEther_ne_missingCode _ _ _ _ _ hx
  enter _ valid hentered := ⟨(hasCodes_entered hentered).1 valid.1,
    fun hf => (hasCodes_entered hentered).2.2 (valid.2 hf)⟩
  stepAbort valid hs _ c he := by
    subst he
    exact step_ne_missingCode valid.1 c hs
  -- A precompile reads only codes that the state holds.
  precompile valid h _ _ := by
    obtain ⟨signer, _, hse, -⟩ := runPrecompile_eq_error_code h
    obtain ⟨_, hc⟩ := valid.1 signer
    exact absurd (hc.symm.trans hse) (by simp)
  next valid hs :=
    ⟨(step_hasCodes hs).2.1 valid.1 valid.2, fun hf => (step_hasCodes hs).2.2.2 (valid.2 hf)⟩
  send valid hs := by
    have kept := (step_hasCodes hs).1
    split <;> exact ⟨kept.2.1 valid.1 valid.2, fun hf => kept.2.2.2 (valid.2 hf)⟩
  resumeAbort _ hs hr _ c he := by
    subst he
    exact resume_ne_state hs _ hr
  resumeOk valid hs hc hr := by
    rw [(sameContext_of_step_eq_child hs hr).state, state_incorporateChild]
    have kept := (step_hasCodes hs).1
    have held := kept.2.1 valid.1 valid.2
    have pending : .hegota ≤ fork → PendingCodesValid _ := fun hf => kept.2.2.2 (valid.2 hf)
    simp only [processRunner] at hc
    split at hc
    · exact ⟨hasCodes_processMessage hc held pending,
        fun hf => pendingCodesValid_processMessage hc (pending hf)⟩
    · exact ⟨hasCodes_processCreateMessage hc held pending,
        fun hf => pendingCodesValid_processCreateMessage hc (pending hf)⟩

/-- A call from a state that holds the code of every account never aborts for a missing code.

From Hegotá, the pending code hashes of the state must be valid. -/
theorem processMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) (codeHash : Hash32) :
    processMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  NoMiss.ne ((missingCodeRules.errorsMeet message state substate meter held).1
    ⟨available, pending⟩)
    codeHash

/-- A creation from a state that holds every code never aborts for a missing code.

From Hegotá, the pending code hashes of the state must be valid. -/
theorem processCreateMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) (codeHash : Hash32) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  NoMiss.ne ((missingCodeRules.errorsMeet message state substate meter held).2
    ⟨available, pending⟩)
    codeHash

end EthLib.Execution.Evm
