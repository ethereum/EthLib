module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Evm.Call.Codes

/-!
# Proofs: no call or creation aborts for a missing code, on a state that holds every code

Every change of the state in a step fails only with an error other than a missing code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork Hash32)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes PendingCodesValid hasCodes_writePendingCodeOf
  pendingCodesValid_modifyState pendingCodesValid_moveEther pendingCodesValid_touchAccount
  hasCodes_incrementNonce hasCodes_moveEther
  hasCodes_of_getCode hasCodes_touchAccount)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Results with no missing code -/

/-- The result is not a failure for a missing code. -/
def NoMiss {α : Type} (r : Except EvmError α) : Prop :=
  ErrorsMeet (fun e => ∀ c, e ≠ .state (.missingCode c)) r

omit [GasMeter Meter] in
/-- A pop has no missing code. -/
private theorem noMiss_popWord (evm : Evm fork Meter) : NoMiss (popWord evm) := by
  refine ErrorsMeet.bind (fun _ h c he => ?_) fun _ _ => ErrorsMeet.pure _
  subst he
  cases (Stack.pop_eq_error_iff.mp h).2

omit [GasMeter Meter] in
/-- A push has no missing code. -/
private theorem noMiss_pushWord (evm : Evm fork Meter) (x : Base.U256) :
    NoMiss (pushWord evm x) := by
  refine ErrorsMeet.bind (fun _ h c he => ?_) fun _ _ => ErrorsMeet.pure _
  subst he
  cases (Stack.push_eq_error_iff.mp h).2

/-- A charge of gas has no missing code. -/
private theorem noMiss_chargeGas [LawfulGasMeter Meter] (evm : Evm fork Meter) (amount : Nat) :
    NoMiss (chargeGas evm amount) := by
  refine ErrorsMeet.bind (fun _ h c he => ?_) fun _ _ => ErrorsMeet.pure _
  subst he
  -- A lawful meter fails a charge only for lack of gas, so no charge fails with a missing code.
  cases LawfulGasMeter.charge_error h

/-- A charge of state gas has no missing code. -/
private theorem noMiss_chargeStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (amount : Nat) : NoMiss (chargeStateGas evm amount) := by
  refine ErrorsMeet.bind (fun _ h c he => ?_) fun _ _ => ErrorsMeet.pure _
  subst he
  cases LawfulGasMeter.chargeState_error h

/-- A charge of state gas for a slot has no missing code. -/
private theorem noMiss_chargeSlotStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    NoMiss (chargeSlotStateGas evm address key amount) := by
  unfold chargeSlotStateGas
  refine ErrorsMeet.bind (noMiss_chargeStateGas _ _) fun _ _ => ?_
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
/-- The view of an assertion frame has no missing code. -/
private theorem noMiss_assertView (evm : Evm fork Meter) : NoMiss (assertView evm) := by
  intro e h c he
  subst he
  cases assertView_error h

/-- A charge of gas and of memory has no missing code. -/
private theorem noMiss_chargeGasAndMemory [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (cost : Nat) (ranges : List (Base.U256 × Base.U256)) :
    NoMiss (chargeGasAndMemory evm cost ranges) :=
  ErrorsMeet.bind (noMiss_chargeGas _ _) fun _ _ => ErrorsMeet.pure _

/-- A check of gas has no missing code. -/
private theorem noMiss_checkGas (evm : Evm fork Meter) (amount : Nat) :
    NoMiss (checkGas evm amount) := by
  unfold checkGas
  split
  · exact ErrorsMeet.throw nofun
  · exact ErrorsMeet.pure _

omit [GasMeter Meter] in
/-- The pops of the topics of a log have no missing code. -/
private theorem noMiss_popTopics (n : Nat) : ∀ evm : Evm fork Meter, NoMiss (popTopics evm n) := by
  induction n with
  | zero => exact fun _ => ErrorsMeet.pure _
  | succ n ih =>
    exact fun _ => ErrorsMeet.bind (noMiss_popWord _) fun _ _ =>
      ErrorsMeet.bind (ih _) fun _ _ => ErrorsMeet.pure _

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

/-- A write of code fails with no missing code. -/
private theorem setCode_ne_missingCode (tx : TransactionState) (address : Base.Address)
    (code : ByteArray) (c : Hash32) : tx.setCode fork address code ≠ .error (.missingCode c) := by
  unfold TransactionState.setCode
  exact modifyState_ne_missingCode (fun _ _ h => by cases h) c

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
    | exact noMiss_popWord _
    | exact noMiss_pushWord _ _
    | exact noMiss_chargeGas _ _
    | exact noMiss_chargeStateGas _ _
    | exact noMiss_chargeSlotStateGas _ _ _ _
    | exact noMiss_available _
    | exact noMiss_assertView _
    | exact noMiss_chargeGasAndMemory _ _ _
    | exact noMiss_checkGas _ _
    | exact noMiss_popTopics _ _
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

/-- Each instruction that only touches the stack has no missing code. -/
private theorem noMiss_stackOnlyStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : stackOnlyStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
        swapN, dupnStep, swapnStep, exchangeStep]
       no_miss)

/-- Each instruction of control flow has no missing code. -/
private theorem noMiss_controlFlowStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : controlFlowStep op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> simp only [stopStep, jumpStep, jumpiStep, readFrame, jumpdestStep] <;> no_miss

/-- Each instruction of memory and of the input data has no missing code. -/
private theorem noMiss_memoryDataStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : memoryDataStep op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;>
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
      returndatacopyStep, readFrame] <;> no_miss

/-- Each instruction that returns has no missing code. -/
private theorem noMiss_returnOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [returnStep, revertStep, haltWithOutput]; no_miss)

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

/-- Each instruction of a log has no missing code. -/
private theorem noMiss_logOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : logOpStep op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [logStep]
  no_miss

/-- Each instruction of transient storage has no missing code. -/
private theorem noMiss_transientStorageStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some run) (evm : Evm fork Meter) :
    NoMiss (run evm) := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep <;>
    simp only [tloadStep, tstoreStep] <;> no_miss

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
private theorem noMiss_accountCode {evm : Evm fork Meter} (available : HasCodes evm.state)
    (address : Base.Address) : NoMiss (accountCode evm address) := by
  -- A run aborts with a missing code when it reads the code of a hash that the state lacks.
  obtain ⟨code, hc⟩ := available address
  intro c h
  simp [accountCode, hc, Except.mapError] at h

/-- EXTCODESIZE from a state that holds every code has no missing code. -/
private theorem noMiss_extcodesizeStep [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (extcodesizeStep evm) := by
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨w, e1⟩ h1 => ?_
  refine ErrorsMeet.bind (noMiss_chargeGas _ _) fun e2 h2 => ?_
  refine ErrorsMeet.bind (noMiss_accountCode (hasCodes_static ?_ available) _) fun _ _ => ?_
  · exact (((StaticStep.of_sameContext (popWord_sameContext h1)).trans
      (staticStep_accessAddress e1 _)).trans (.of_sameContext (chargeGas_sameContext h2))).trans
      (staticStep_recordAccountRead _ _)
  · no_miss

/-- EXTCODECOPY from a state that holds every code has no missing code. -/
private theorem noMiss_extcodecopyStep [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (extcodecopyStep evm) := by
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨_, e1⟩ h1 => ?_
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨_, e2⟩ h2 => ?_
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨_, e3⟩ h3 => ?_
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨_, e4⟩ h4 => ?_
  refine ErrorsMeet.bind (noMiss_chargeGasAndMemory _ _ _) fun e5 h5 => ?_
  refine ErrorsMeet.bind (noMiss_accountCode (hasCodes_static ?_ available) _) fun _ _ => ?_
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
  refine ErrorsMeet.bind (noMiss_accountCode available _) fun code _ => ?_
  dsimp only
  split
  · refine ErrorsMeet.bind (noMiss_checkGas _ _) fun _ _ => ?_
    refine ErrorsMeet.bind (noMiss_accountCode (hasCodes_static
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

omit [GasMeter Meter] in
/-- The check of a source of SETCODEFROM, from a state that holds every code, has none missing. -/
private theorem noMiss_validSource {evm : Evm fork Meter} (available : HasCodes evm.state)
    (source : Base.Address) : NoMiss (validSource evm source) := by
  unfold validSource
  split
  · exact ErrorsMeet.pure _
  · rename_i account hacc
    split
    · exact ErrorsMeet.pure _
    · refine ErrorsMeet.bind ?_ fun _ _ => ErrorsMeet.pure _
      -- The code of the source is the code of its account, which the state holds.
      obtain ⟨code, hc⟩ := available source
      have hget : evm.state.getAccount source = account := by
        simp [TransactionState.getAccount, hacc]
      rw [hget] at hc
      intro c h
      simp [hc, Except.mapError] at h

omit [GasMeter Meter] in
/-- The check of the own code of a frame, from a state that holds every code, has none missing. -/
private theorem noMiss_runsOwnCode {evm : Evm fork Meter} (available : HasCodes evm.state) :
    NoMiss (runsOwnCode evm) := by
  unfold runsOwnCode
  dsimp only
  split
  · exact ErrorsMeet.pure _
  · refine ErrorsMeet.bind ?_ fun _ _ => ?_
    -- The code of the current account is in the state.
    · obtain ⟨code, hc⟩ := available evm.message.currentTarget
      intro c h
      simp [hc, Except.mapError] at h
    · split <;> exact ErrorsMeet.pure _

/-- SETCODEFROM from a state that holds every code has no missing code. -/
private theorem noMiss_setcodefromOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setcodefromOpStep fork op = some run) {evm : Evm fork Meter}
    (available : HasCodes evm.state) : NoMiss (run evm) := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold setcodefromStep
  -- A static frame and the frame of a system contract halt.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    intro e he c hc
    cases he
    cases hc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
  by_cases hsys : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsys)]
    intro e he c hc
    cases he
    cases hc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsys)]
  refine ErrorsMeet.bind (noMiss_popWord _) fun ⟨w, e1⟩ h1 => ?_
  have c1 : StaticStep evm e1 := .of_sameContext (popWord_sameContext h1)
  dsimp only
  refine ErrorsMeet.bind (noMiss_runsOwnCode (hasCodes_static c1 available)) fun ⟨own, e2⟩ h2 => ?_
  -- The check adds at most the read of a delegate.
  have c2 : StaticStep evm e2 := by
    rcases runsOwnCode_frame h2 with rfl | ⟨d, rfl⟩
    · exact c1
    · exact c1.trans (staticStep_recordAccountRead _ _)
  dsimp only
  -- A halt from here on keeps the reads, and the refusal throws a plain error.
  refine NoMiss.keepReads ?_
  split
  rotate_left
  · exact NoMiss.of_ne fun c h => by
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  refine ErrorsMeet.bind (noMiss_chargeGas _ _) fun e3 h3 => ?_
  refine NoMiss.keepReads ?_
  refine ErrorsMeet.bind (noMiss_validSource (hasCodes_static ?_ available) _) fun _ _ => ?_
  · exact ((c2.trans (staticStep_accessAddress e2 _)).trans
      (.of_sameContext (chargeGas_sameContext h3))).trans (staticStep_recordAccountRead _ _)
  · no_miss

/-- Each instruction of a frame transaction has no missing code.

APPROVE aborts only for no account at the nonce manager. -/
private theorem noMiss_frameStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) (evm : Evm fork Meter) : NoMiss (run evm) := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at hstep <;>
      (try replace hstep := hstep.2) <;> subst hstep
    case approve =>
      intro e h c he
      subst he
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact noMiss_popWord _ _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact noMiss_popWord _ _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨⟨_, _⟩, -, h⟩
      · exact noMiss_popWord _ _ h c rfl
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact noMiss_chargeGasAndMemory _ _ _ _ h c rfl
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
        · exact noMiss_chargeStateGas _ _ _ h c rfl
        · cases h
    case txparam => simp only [txparamStep]; no_miss
    case framedataload => simp only [framedataloadStep]; no_miss
    case frameparam => simp only [frameparamStep]; no_miss
    case hasclaim => simp only [hasclaimStep]; no_miss
    case txtrace => simp only [txtraceStep]; no_miss
    case eventdatacopy => simp only [eventdatacopyStep]; no_miss
    all_goals simp only [frameCopy]; no_miss
  · cases hstep

/-- An instruction that gives the next frame, from a state with every code, has none missing. -/
private theorem noMiss_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run)
    {evm : Evm fork Meter} (available : HasCodes evm.state) : NoMiss (run evm) := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_stackOnlyStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_controlFlowStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_memoryDataStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_returnOpStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_environmentStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_accountStep hf available
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_storageStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_transientStorageStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_logOpStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact noMiss_selfdestructOpStep hf evm
  rcases orElse_eq_some hrun with hf | hf
  · exact noMiss_frameStep hf evm
  · exact noMiss_setcodefromOpStep hf available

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
  refine ErrorsMeet.bind (noMiss_checkGas _ _) fun _ _ => ?_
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
  unfold Evm.messageInstruction at hrun
  rcases orElse_eq_some hrun with hc | hc
  · cases op <;> simp only [callInstruction, callInstructionFor,
    Option.some.injEq, reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;>
      (try subst hc)
    all_goals first
      | cases hc
      | exact noMiss_callStep available
  · cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;>
      (try subst hc)
    all_goals first
      | cases hc
      | exact noMiss_createStep evm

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
      · nofun
      split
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


/-- Every successful step keeps the parent state and every code, APPROVE included. -/
private theorem step_hasCodes {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b => CodesKept fork a.state b.state)
      (fun caller _ child => CodesKept fork caller.state child.state) evm :=
  stepRules_hasCodes.step_of_approve (fun _ ha => codesKept_approveStep ha) h

/-- A run of a frame from a state that holds every code never aborts for a missing code.

From Hegotá, the pending code hashes of that state must be valid.

Each message that the runner runs from such a state must never abort for a missing code.

Each message that the runner completes must leave such a state. -/
private theorem runFrame_ne_missingCode [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (never : ∀ caller message lt, HasCodes caller.state →
      (.hegota ≤ fork → PendingCodesValid caller.state) → NoMiss (runChild caller message lt))
    (keeps : ∀ caller message lt ended, runChild caller message lt = .ok ended →
      HasCodes caller.state → (.hegota ≤ fork → PendingCodesValid caller.state) →
      HasCodes ended.val.state ∧ (.hegota ≤ fork → PendingCodesValid ended.val.state))
    {evm : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (available : HasCodes evm.state) (pending : .hegota ≤ fork → PendingCodesValid evm.state) :
    NoMiss (runFrame (step fork) (step_decreases fork) bound runChild evm within) := by
  revert available pending
  refine runFrame_induct
    (motive := fun evm _ r => HasCodes evm.state →
      (.hegota ≤ fork → PendingCodesValid evm.state) → NoMiss r)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i available pending)
  case case1 _ _ hstep _ =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    exact step_ne_missingCode available c hstep
  case case3 hstep _ ih =>
    have kept := (step_hasCodes hstep)
    exact ih (kept.2.1 available pending) fun hf => kept.2.2.2 (pending hf)
  case case4 hstep _ _ ran =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    have kept := (step_hasCodes hstep).1
    exact NoMiss.ne (never _ _ _ (kept.2.1 available pending) fun hf => kept.2.2.2 (pending hf))
      c ran
  case case5 hstep _ _ _ _ _ resumed _ =>
    refine NoMiss.of_ne fun c h => ?_
    cases h
    exact NoMiss.ne (noMiss_resume hstep) c resumed
  -- After its child, the caller still holds every code, so every frame of the run does.
  case case7 hstep _ _ _ ran _ resumed _ ih =>
    have kept := (step_hasCodes hstep).1
    have after := keeps _ _ _ _ ran (kept.2.1 available pending)
      fun hf => kept.2.2.2 (pending hf)
    rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild] at ih
    exact ih after.1 after.2
  all_goals exact ErrorsMeet.ok _

/-- No call or creation from a state that holds every code aborts for a missing code.

From Hegotá, the pending code hashes of that state must be valid.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_ne_missingCode_of_gas [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n → HasCodes state →
      (.hegota ≤ fork → PendingCodesValid state) →
      ∀ codeHash, processMessage fork message state substate meter held ≠
        .error (.state (.missingCode codeHash))) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n → HasCodes state →
      (.hegota ≤ fork → PendingCodesValid state) →
      ∀ codeHash, processCreateMessage fork message state substate meter held ≠
        .error (.state (.missingCode codeHash))) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    -- Each message that the frame sends has less gas, so it never aborts this way and keeps codes.
    have never : ∀ (caller : Evm fork Meter) (child : Message fork), child.gas < n →
        HasCodes caller.state → (.hegota ≤ fork → PendingCodesValid caller.state) →
        NoMiss (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) := by
      intro caller child lt available pending
      refine NoMiss.of_ne fun c h => ?_
      split at h
      · exact (ih child.gas lt).1 child _ _ _ _ rfl available pending c h
      · exact (ih child.gas lt).2 child _ _ _ _ rfl available pending c h
    -- Every call and creation keeps the code of each account available.
    have keeps : ∀ (caller : Evm fork Meter) (child : Message fork) ended, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) = .ok ended → HasCodes caller.state →
        (.hegota ≤ fork → PendingCodesValid caller.state) →
        HasCodes ended.val.state ∧ (.hegota ≤ fork → PendingCodesValid ended.val.state) := by
      intro caller child ended h available pending
      split at h
      · exact ⟨hasCodes_processMessage h available pending,
          fun hf => pendingCodesValid_processMessage h (pending hf)⟩
      · exact ⟨hasCodes_processCreateMessage h available pending,
          fun hf => pendingCodesValid_processCreateMessage h (pending hf)⟩
    have call : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
        (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
        HasCodes state → (.hegota ≤ fork → PendingCodesValid state) →
        NoMiss (processMessage fork message state substate meter held) := by
      intro message state substate meter held hn available pending
      refine NoMiss.of_ne fun c h => ?_
      have start : HasCodes (startState fork message state) ∧
          (.hegota ≤ fork → PendingCodesValid (startState fork message state)) := by
        unfold startState
        split
        · exact ⟨hasCodes_touchAccount _ available,
            fun hf => pendingCodesValid_touchAccount _ (pending hf)⟩
        · exact ⟨available, pending⟩
      rw [processMessage_unfold] at h
      simp only [Except.map] at h
      split at h
      · rename_i hdo
        cases h
        -- The frame starts from a state with every code, so its run never aborts this way.
        have ran : ∀ {entry : TransactionState}, HasCodes entry →
            (.hegota ≤ fork → PendingCodesValid entry) → ∀ {e} {substate' : Substate}
            (h : runFrame (step fork) (step_decreases fork) message.gas
              (fun caller child _ => match child.target with
                | some _ => processMessage fork child caller.state caller.substate.child
                | none => processCreateMessage fork child caller.state caller.substate.child)
              (startFrame message entry substate' meter) held = .error e),
            e ≠ .state (.missingCode c) := fun entered valid _ _ hrun he => by
          subst he
          exact runFrame_ne_missingCode (fun caller child lt => never caller child (hn ▸ lt))
            (fun caller child _ ended ran => keeps caller child ended ran) entered valid _ hrun c
            rfl
        split at hdo
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · exact NoMiss.ne (NoMiss.mapError_state (moveEther_ne_missingCode _ _ _ _)) c hm
          have moved := Base.mapError_ok_iff.mp hentry
          have entered := hasCodes_moveEther moved start.1
          have valid : .hegota ≤ fork → PendingCodesValid entry :=
            fun hf => pendingCodesValid_moveEther moved (start.2 hf)
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨signer, se, hse, -⟩ := runPrecompile_eq_error_code hrun
               obtain ⟨code, hc⟩ := entered signer
               exact absurd (hc.symm.trans hse) (by simp))
            | (rename_i hrun; cases hdo; exact ran entered valid hrun rfl)
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · cases hm
          cases hentry
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨signer, se, hse, -⟩ := runPrecompile_eq_error_code hrun
               obtain ⟨code, hc⟩ := start.1 signer
               exact absurd (hc.symm.trans hse) (by simp))
            | (rename_i hrun; cases hdo; exact ran start.1 start.2 hrun rfl)
      · cases h
    refine ⟨fun message state substate meter held hn available pending c =>
      NoMiss.ne (call message state substate meter held hn available pending) c,
      fun message state substate meter held hn available pending c h => ?_⟩
    rw [processCreateMessage_unfold] at h
    rcases Base.bind_eq_error h with hp | ⟨prepared, hprep, h⟩
    · unfold prepareCreation at hp
      split at hp
      · exact NoMiss.ne (NoMiss.mapError_state (incrementNonce_ne_missingCode _ _)) c hp
      · cases hp
    have marked : HasCodes ((state.destroyStorage message.currentTarget).markAccountCreated
        message.currentTarget) := hasCodes_of_getCode (fun _ => rfl) (fun _ => .inl rfl) available
    have ready : HasCodes prepared ∧ (.hegota ≤ fork → PendingCodesValid prepared) := by
      unfold prepareCreation at hprep
      split at hprep
      · have hn := Base.mapError_ok_iff.mp hprep
        exact ⟨hasCodes_incrementNonce hn marked,
          fun hf => pendingCodesValid_modifyState hn (pending hf)⟩
      · cases hprep
        exact ⟨marked, pending⟩
    rcases Base.bind_eq_error h with hm | ⟨⟨evm, used⟩, hrun, h⟩
    · exact NoMiss.ne (call message prepared substate meter held hn ready.1 ready.2) c hm
    -- The init code keeps every code and valid pending code hashes, so the adopted code is there.
    have hcodes : HasCodes evm.state := hasCodes_processMessage hrun ready.1 ready.2
    have hvalid : .hegota ≤ fork → PendingCodesValid evm.state :=
      fun hf => pendingCodesValid_processMessage hrun (ready.2 hf)
    dsimp only at h
    split at h
    · rename_i hdep
      cases h
      unfold depositCode at hdep
      dsimp only at hdep
      repeat' split at hdep
      all_goals first
        | (cases hdep; done)
        | exact NoMiss.ne (ErrorsMeet.bind (NoMiss.mapError_state (setCode_ne_missingCode _ _ _))
            (fun _ _ => ErrorsMeet.pure _)) c hdep
        | (rename_i hpending _
           rcases Base.bind_eq_error hdep with hs | ⟨_, -, hs⟩
           · obtain ⟨code, hc⟩ := hasCodes_writePendingCodeOf (address := evm.message.currentTarget)
               hcodes (hvalid hpending.1).held evm.message.currentTarget
             rw [hc] at hs
             cases hs
           · cases hs)
    · cases h

/-- A call from a state that holds the code of every account never aborts for a missing code.

From Hegotá, the pending code hashes of the state must be valid. -/
theorem processMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) (codeHash : Hash32) :
    processMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  (processMessage_ne_missingCode_of_gas message.gas).1 message state substate meter held rfl
    available pending codeHash

/-- A creation from a state that holds every code never aborts for a missing code.

From Hegotá, the pending code hashes of the state must be valid. -/
theorem processCreateMessage_ne_missingCode [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (available : HasCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) (codeHash : Hash32) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.missingCode codeHash)) :=
  (processMessage_ne_missingCode_of_gas message.gas).2 message state substate meter held rfl
    available pending codeHash

end EthLib.Execution.Evm
