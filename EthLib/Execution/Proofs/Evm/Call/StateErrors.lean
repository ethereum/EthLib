module

public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Evm.Interpreter

/-!
# Proofs: the errors of the state with which a step fails

A step changes the state only through a few writes, and each write fails in its own way.

So a step fails with an error of the state only for missing code, an absent account or an overflow.

In particular no step fails for a balance below the amount it takes.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.State (StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Results that fail only with the errors of the state of a step -/

/-- The error of the state is one of the three with which a step may fail, or one more.

The account at the target must be absent for its error to count.

An overflow counts only at an address that satisfies `over`.

A failure for no account at the nonce manager counts only when `extra` holds.

That is APPROVE with no account at the nonce manager, a case that EIP-8250 leaves undefined. -/
private def Allowed (target : Address) (account : Option State.Account)
    (over : Address → Prop) (extra : Prop) (e : StateError) : Prop :=
  (∃ codeHash, e = .missingCode codeHash) ∨ (e = .noAccount target ∧ account = none) ∨
    (∃ address, e = .balanceOverflow address ∧ over address) ∨
    (extra ∧ e = .noAccount FrameTransactions.NONCE_MANAGER)

/-- The result fails with an error of the state only in one of the allowed ways. -/
private def Cls (target : Address) (account : Option State.Account)
    (over : Address → Prop) (extra : Prop) {α : Type} (r : Except EvmError α) : Prop :=
  ∀ e, r = .error (.state e) → Allowed target account over extra e

variable {t : Address} {o : Option State.Account} {v : Address → Prop} {p : Prop}

/-- A success is allowed. -/
private theorem Cls.ok {α : Type} (a : α) : Cls t o v p (.ok a : Except EvmError α) :=
  fun _ h => by cases h

/-- A pure result is allowed. -/
private theorem Cls.pure {α : Type} (a : α) : Cls t o v p (Pure.pure a : Except EvmError α) :=
  fun _ h => by cases h

/-- A throw of an error that is not of the state is allowed. -/
private theorem Cls.throw {α : Type} {e : EvmError} (h : ∀ s, e ≠ .state s) :
    Cls t o v p (MonadExcept.throw e : Except EvmError α) :=
  fun s he => (h s (by cases he; rfl)).elim

/-- A failure with an error that is not of the state is allowed. -/
private theorem Cls.error {α : Type} {e : EvmError} (h : ∀ s, e ≠ .state s) :
    Cls t o v p (.error e : Except EvmError α) :=
  fun s he => (h s (by cases he; rfl)).elim

/-- A sequence is allowed when its first part is, and its rest after it. -/
private theorem Cls.bind {α β : Type} {x : Except EvmError α} {f : α → Except EvmError β}
    (hx : Cls t o v p x) (hf : ∀ a, x = .ok a → Cls t o v p (f a)) : Cls t o v p (x >>= f) := by
  intro e h
  rcases Base.bind_eq_error h with h | ⟨a, ha, h⟩
  · exact hx e h
  · exact hf a ha e h

/-- A map of an allowed result is allowed. -/
private theorem Cls.map {α β : Type} {x : Except EvmError α} (f : α → β) (hx : Cls t o v p x) :
    Cls t o v p (f <$> x) := by
  intro e h
  cases hx' : x with
  | error e' => rw [hx'] at h; cases h; exact hx _ hx'
  | ok a => rw [hx'] at h; cases h

/-- A write of the state is allowed when each of its failures is allowed. -/
private theorem Cls.mapError_state {α : Type} {x : Except StateError α}
    (h : ∀ s, x = .error s → Allowed t o v p s) : Cls t o v p (x.mapError EvmError.state) := by
  intro e he
  cases hx : x with
  | error e' => rw [hx] at he; cases he; exact h _ hx
  | ok a => rw [hx] at he; cases he

/-- A failure of encoding is allowed. -/
private theorem Cls.mapError_encoding {α : Type} (x : Except Serialization.Rlp.RlpError α) :
    Cls t o v p (x.mapError EvmError.encoding) := by
  intro e he
  cases hx : x with
  | error e' => rw [hx] at he; cases he
  | ok a => rw [hx] at he; cases he

/-- The rest of an instruction that keeps its reads is allowed when the rest is. -/
private theorem Cls.keepReads {α : Type} {evm : Evm fork Meter} {halted : Evm fork Meter → α}
    {rest : Except EvmError α} (h : Cls t o v p rest) : Cls t o v p (keepReads evm halted rest) :=
  fun e he => h e (keepReads_eq_error.mp he).1

omit [GasMeter Meter] in
/-- A pop is allowed. -/
private theorem cls_popWord (evm : Evm fork Meter) : Cls t o v p (popWord evm) := by
  refine Cls.bind (fun e h => ?_) fun _ _ => Cls.pure _
  cases (Stack.pop_eq_error_iff.mp h).2

omit [GasMeter Meter] in
/-- A push is allowed. -/
private theorem cls_pushWord (evm : Evm fork Meter) (x : Base.U256) :
    Cls t o v p (pushWord evm x) := by
  refine Cls.bind (fun e h => ?_) fun _ _ => Cls.pure _
  cases (Stack.push_eq_error_iff.mp h).2

/-- A charge of gas is allowed. -/
private theorem cls_chargeGas [LawfulGasMeter Meter] (evm : Evm fork Meter) (amount : Nat) :
    Cls t o v p (chargeGas evm amount) := by
  refine Cls.bind (fun e h => ?_) fun _ _ => Cls.pure _
  -- A lawful meter fails a charge only for lack of gas.
  cases LawfulGasMeter.charge_error h

/-- A charge of state gas is allowed. -/
private theorem cls_chargeStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (amount : Nat) : Cls t o v p (chargeStateGas evm amount) := by
  refine Cls.bind (fun e h => ?_) fun _ _ => Cls.pure _
  cases LawfulGasMeter.chargeState_error h

/-- A charge of gas and of memory is allowed. -/
private theorem cls_chargeGasAndMemory [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (cost : Nat) (ranges : List (Base.U256 × Base.U256)) :
    Cls t o v p (chargeGasAndMemory evm cost ranges) :=
  Cls.bind (cls_chargeGas _ _) fun _ _ => Cls.pure _

/-- A check of gas is allowed. -/
private theorem cls_checkGas (evm : Evm fork Meter) (amount : Nat) :
    Cls t o v p (checkGas evm amount) := by
  unfold checkGas
  split
  · exact Cls.throw nofun
  · exact Cls.pure _

omit [GasMeter Meter] in
/-- The pops of the topics of a log are allowed. -/
private theorem cls_popTopics (n : Nat) :
    ∀ evm : Evm fork Meter, Cls t o v p (popTopics evm n) := by
  induction n with
  | zero => exact fun _ => Cls.pure _
  | succ n ih =>
    exact fun _ => Cls.bind (cls_popWord _) fun _ _ =>
      Cls.bind (ih _) fun _ _ => Cls.pure _

/-- A lookup of code fails only for a missing code. -/
private theorem cls_getCode (tx : TransactionState) (codeHash : Hash32) :
    Cls t o v p ((tx.getCode codeHash).mapError EvmError.state) := by
  -- A lookup of code fails when the state lacks the code of a code hash.
  refine Cls.mapError_state fun s h => .inl ?_
  unfold State.TransactionState.getCode at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · unfold State.State.getCode at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact ⟨_, rfl⟩

omit [GasMeter Meter] in
/-- A read of code fails only for a missing code. -/
private theorem cls_accountCode (evm : Evm fork Meter) (address : Address) :
    Cls t o v p (accountCode evm address) :=
  cls_getCode _ _

/-- A rise of a nonce never fails. -/
private theorem cls_incrementNonce (tx : TransactionState) (address : Address) :
    Cls t o v p ((tx.incrementNonce fork address).mapError EvmError.state) := by
  refine Cls.mapError_state fun s h => ?_
  obtain ⟨_, h'⟩ := State.TransactionState.incrementNonce_isOk fork tx address
  rw [h'] at h
  cases h

omit [GasMeter Meter] in
/-- The check of the own code fails with an error of the state only for a missing code. -/
private theorem cls_runsOwnCode (evm : Evm fork Meter) : Cls t o v p (runsOwnCode evm) := by
  unfold runsOwnCode
  dsimp only
  split
  · exact Cls.ok _
  · refine Cls.bind (cls_getCode _ _) fun _ _ => ?_
    split
    · exact Cls.pure _
    · exact Cls.pure _

/-- A move of the balance of a destroyed account fails only when a balance would overflow.

It moves the whole balance that it reads, so it never lacks that amount. -/
private theorem selfdestructTransfer_eq_error (tx : TransactionState)
    (originator beneficiary : Address) {s : StateError}
    (h : selfdestructTransfer fork tx originator beneficiary = .error s) :
    ∃ address, s = .balanceOverflow address := by
  -- SELFDESTRUCT credits its beneficiary, which fails when that balance would reach `2^256`.
  unfold selfdestructTransfer at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · by_cases same : originator = beneficiary
      · subst same
        exact absurd (State.TransactionState.moveEther_self_eq_error.mp h).1
          (BitVec.lt_irrefl _)
      · rcases (State.TransactionState.moveEther_eq_error same).mp h with ⟨hlt, -⟩ | ⟨-, -, rfl⟩
        · exact absurd hlt (BitVec.lt_irrefl _)
        · exact ⟨_, rfl⟩
    · split at h
      · cases State.TransactionState.modifyState_eq_error.mp h
      · cases h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · have h := State.TransactionState.modifyState_eq_error.mp h
      unfold State.Account.credit at h
      split at h
      · cases h
      · cases h
        exact ⟨_, rfl⟩
    · cases State.TransactionState.modifyState_eq_error.mp h

/-- Whether SELFDESTRUCT overflows the balance at an address.

It runs at the target of the frame, from a state that reads as the state of the frame. -/
private def Overflows (evm : Evm fork Meter) (address : Address) : Prop :=
  ∃ tx beneficiary, TransactionState.SameOutside [] evm.state tx ∧
    selfdestructTransfer fork tx evm.message.currentTarget beneficiary =
      .error (.balanceOverflow address)

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT overflows only as it would from an earlier frame.

That frame differs from it only by reads. -/
private theorem cls_finishSelfdestruct {evm after : Evm fork Meter} (static : StaticStep evm after)
    (beneficiary : Address) (refund : Nat) :
    Cls t o (Overflows evm) p (finishSelfdestruct fork beneficiary refund after) := by
  unfold finishSelfdestruct
  split
  · exact Cls.error nofun
  refine Cls.bind (Cls.mapError_state fun s h => ?_) fun _ _ => Cls.pure _
  obtain ⟨address, rfl⟩ := selfdestructTransfer_eq_error _ _ _ h
  rw [static.message] at h
  exact .inr (.inr (.inl ⟨address, rfl, _, _, static.state, h⟩))

/-- A charge of state gas for a slot is allowed. -/
private theorem cls_chargeSlotStateGas [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (address : Address) (key : Base.Bytes32) (amount : Nat) :
    Cls t o v p (chargeSlotStateGas evm address key amount) := by
  unfold chargeSlotStateGas
  refine Cls.bind (cls_chargeStateGas _ _) fun _ _ => ?_
  split
  · split <;> exact Cls.pure _
  · exact Cls.pure _

omit [GasMeter Meter] in
/-- A read of a value of a frame transaction is allowed. -/
private theorem cls_available {α : Type} (x : Option α) : Cls t o v p (available x) := by
  intro s h
  cases available_error h

omit [GasMeter Meter] in
/-- The view of an assertion frame is allowed. -/
private theorem cls_assertView (evm : Evm fork Meter) : Cls t o v p (assertView evm) := by
  intro s h
  cases assertView_error h

/-- Walk a sequence of allowed parts. -/
local macro "cls" : tactic =>
  `(tactic| repeat' (first
    | exact Cls.ok _
    | exact Cls.pure _
    | exact cls_popWord _
    | exact cls_pushWord _ _
    | exact cls_chargeGas _ _
    | exact cls_chargeStateGas _ _
    | exact cls_chargeGasAndMemory _ _ _
    | exact cls_checkGas _ _
    | exact cls_popTopics _ _
    | exact cls_accountCode _ _
    | exact cls_getCode _ _
    | exact cls_incrementNonce _ _
    | exact cls_runsOwnCode _
    | exact cls_chargeSlotStateGas _ _ _ _
    | exact cls_available _
    | exact cls_assertView _
    | exact Cls.mapError_encoding _
    | exact Cls.throw nofun
    | exact Cls.error nofun
    | refine Cls.bind ?_ fun _ _ => ?_
    | refine Cls.map _ ?_
    | refine Cls.keepReads ?_
    | split))

/-! ## SSTORE -/

/-- SSTORE fails with an error of the state only for an absent account at its target.

The pops, the access, the read and the charges before the write keep that account. -/
private theorem cls_sstoreStep [LawfulGasMeter Meter] (evm : Evm fork Meter) :
    Cls evm.message.currentTarget (evm.state.getAccountOptional evm.message.currentTarget) v p
      (sstoreStep evm) := by
  intro s h
  unfold Evm.sstoreStep at h
  split at h
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rcases Base.bind_eq_error h with h | ⟨⟨k, e1⟩, h1, h⟩
  · exact cls_popWord evm s h
  rcases Base.bind_eq_error h with h | ⟨⟨n, e2⟩, h2, h⟩
  · exact cls_popWord e1 s h
  have c2 : StaticStep evm e2 :=
    .of_sameContext ((popWord_sameContext h1).trans (popWord_sameContext h2))
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  have ha := (c2.trans (staticStep_accessStorageKey e2 e2.message.currentTarget
    (Base.U256.toBeBytes k))).trans
    (staticStep_recordStorageRead _ e2.message.currentTarget (Base.U256.toBeBytes k))
  have h := (keepReads_eq_error.mp h).1
  rcases Base.bind_eq_error h with h | ⟨e4, h4, h⟩
  · exact cls_chargeGas _ _ s h
  rcases Base.bind_eq_error h with h | ⟨e5, h5, h⟩
  · exact cls_chargeSlotStateGas _ _ _ _ s h
  have m5 : StaticStep evm e5 :=
    (ha.trans (staticStep_refillSlotStateGas _ _ _ _)).trans
      ((StaticStep.of_sameContext (chargeGas_sameContext h4)).trans
        (staticStep_chargeSlotStateGas h5))
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rcases Base.bind_eq_error h with h | ⟨st, -, h⟩
  · cases hx : e5.state.setStorage e2.message.currentTarget (Base.U256.toBeBytes k) n with
    | ok a => rw [hx] at h; cases h
    | error e' =>
      rw [hx] at h
      cases h
      -- SSTORE fails when the address it runs at has no account in the state.
      obtain ⟨hnone, rfl⟩ :=
        (State.TransactionState.setStorage_eq_error_iff _ _ _ _ _).mp hx
      have hmsg : e2.message = evm.message := c2.message
      refine .inr (.inl ⟨by rw [hmsg], ?_⟩)
      rw [← (m5.state evm.message.currentTarget List.not_mem_nil).1, ← hmsg]
      exact hnone
  · cases h

/-! ## The instructions that give the next frame -/

/-- Each instruction that only touches the stack is allowed. -/
private theorem cls_stackOnlyStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : stackOnlyStep fork op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
        swapN, dupnStep, swapnStep, exchangeStep]
       cls)

/-- Each instruction of control flow is allowed. -/
private theorem cls_controlFlowStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : controlFlowStep op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> simp only [stopStep, jumpStep, jumpiStep, readFrame, jumpdestStep] <;> cls

/-- Each instruction of memory and of the input data is allowed. -/
private theorem cls_memoryDataStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : memoryDataStep op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;>
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
      returndatacopyStep, readFrame] <;> cls

/-- Each instruction that returns is allowed. -/
private theorem cls_returnOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [returnStep, revertStep, haltWithOutput]; cls)

/-- Each instruction of the environment is allowed. -/
private theorem cls_environmentStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some run) (evm : Evm fork Meter) :
    Cls t o v p (run evm) := by
  cases op <;> simp only [environmentStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [blockhashStep, blobhashStep, readNumber, readFrame]; cls)

/-- Each instruction that reads another account is allowed. -/
private theorem cls_accountStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [balanceStep, extcodehashStep, extcodesizeStep, extcodecopyStep, readFrame]; cls)

/-- Each instruction of a log is allowed. -/
private theorem cls_logOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : logOpStep op = some run) (evm : Evm fork Meter) : Cls t o v p (run evm) := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [logStep]
  cls

/-- Each instruction of transient storage is allowed. -/
private theorem cls_transientStorageStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some run) (evm : Evm fork Meter) :
    Cls t o v p (run evm) := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep <;>
    simp only [tloadStep, tstoreStep] <;> cls

/-- Each instruction of storage is allowed, at the target of its frame and the account there. -/
private theorem cls_storageStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some run) (evm : Evm fork Meter) :
    Cls evm.message.currentTarget (evm.state.getAccountOptional evm.message.currentTarget) v p
      (run evm) := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  · simp only [sloadStep]
    cls
  · exact cls_sstoreStep evm

/-- SELFDESTRUCT overflows only from a state that reads as the state of its frame. -/
private theorem cls_selfdestructOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some run) (evm : Evm fork Meter) :
    Cls t o (Overflows evm) p (run evm) := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold selfdestructStep
  split
  · exact Cls.bind (Cls.throw nofun) fun _ h => by cases h
  dsimp only
  refine Cls.bind (cls_popWord _) fun ⟨word, e1⟩ h1 => ?_
  have c1 : StaticStep evm (accessAddress e1 (Base.toAddressMasked word)).2 :=
    (StaticStep.of_sameContext (popWord_sameContext h1)).trans (staticStep_accessAddress _ _)
  refine Cls.bind (cls_checkGas _ _) fun _ _ => Cls.keepReads ?_
  have c2 := c1.trans (staticStep_recordAccountRead _ (Base.toAddressMasked word))
  refine Cls.bind (cls_chargeGas _ _) fun e3 h3 => ?_
  refine Cls.bind (cls_chargeStateGas _ _) fun e4 h4 => ?_
  exact cls_finishSelfdestruct (c2.trans (.of_sameContext
    ((chargeGas_sameContext h3).trans (chargeStateGas_sameContext h4)))) _ _

/-- SETCODEFROM fails with an error of the state only for the code of its source. -/
private theorem cls_setcodefromOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setcodefromOpStep fork op = some run) (evm : Evm fork Meter) :
    Cls t o v p (run evm) := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [setcodefromStep, validSource]
  cls

/-- Whether a frame runs a frame transaction with nonce keys, and the nonce manager has no account.

APPROVE fails for no account at the nonce manager only then. -/
def ApproveAbsent (evm : Evm fork Meter) : Prop :=
  ∃ view, evm.message.txEnv.frame = some view ∧ view.env.tx.nonceKeys ≠ [] ∧
    evm.state.getAccountOptional FrameTransactions.NONCE_MANAGER = none

/-- APPROVE fails with an error of the state only for keyed nonces with no nonce manager.

APPROVE writes the state in a frame transaction, by EIP-8141, and fails only for no account. -/
private theorem cls_approveStep [LawfulGasMeter Meter] (evm : Evm fork Meter) :
    Cls t o v (ApproveAbsent evm) (approveStep evm) := by
  intro s h
  rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
  · exact cls_popWord _ s h
  rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, h2, h⟩
  · exact cls_popWord _ s h
  rcases Base.bind_eq_error h with h | ⟨⟨_, e3⟩, h3, h⟩
  · exact cls_popWord _ s h
  rcases Base.bind_eq_error h with h | ⟨e4, h4, h⟩
  · exact cls_chargeGasAndMemory _ _ _ s h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  rcases Base.bind_eq_error h with h | ⟨view, hv, h⟩
  · cases available_error h
  have framed : evm.message.txEnv.frame = some view := by
    rw [← c.message, available_eq_ok hv]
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
    obtain ⟨keys, absent⟩ := attemptApproval_aborted_absent heq
    refine .inr (.inr (.inr ⟨⟨view, framed, keys, ?_⟩, attemptApproval_aborted heq⟩))
    rw [← c.state]
    exact absent
  · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact cls_chargeStateGas _ _ s h
    · cases h

/-- Each instruction of a frame transaction is allowed.

It fails for no account at the nonce manager only for keyed nonces with no nonce manager. -/
private theorem cls_frameStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) (evm : Evm fork Meter) :
    Cls t o v (ApproveAbsent evm) (run evm) := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at hstep <;>
      (try replace hstep := hstep.2) <;> subst hstep
    case approve => exact cls_approveStep evm
    all_goals
      simp only [txparamStep, framedataloadStep, frameCopy, frameparamStep, hasclaimStep,
        txtraceStep, eventdatacopyStep]
      cls
  · cases hstep

/-- An instruction that gives the next frame is allowed at the target of its frame. -/
private theorem cls_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) (evm : Evm fork Meter) :
    Cls evm.message.currentTarget (evm.state.getAccountOptional evm.message.currentTarget)
      (Overflows evm) (ApproveAbsent evm) (run evm) := by
  unfold Evm.instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_stackOnlyStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_controlFlowStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_memoryDataStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_returnOpStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_environmentStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_accountStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_storageStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_transientStorageStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_logOpStep hf evm
  rcases orElse_eq_some hrun with hf | hrun
  · exact cls_selfdestructOpStep hf evm
  rcases orElse_eq_some hrun with hf | hf
  · exact cls_frameStep hf evm
  · exact cls_setcodefromOpStep hf evm

/-! ## The calls and the creations -/

/-- A step of a call instruction is allowed. -/
private theorem cls_callStep [LawfulGasMeter Meter] {kind : CallKind} (evm : Evm fork Meter) :
    Cls t o v p (callStep kind evm) := by
  simp only [callStep_eq, popCallOperands, popCallValue, accessDelegation,
    bindDelegation, payCall_eq, finishCall, finishCallUsing, genericCall, skipCall]
  cls

/-- A step of CREATE or CREATE2 is allowed. -/
private theorem cls_createStep [LawfulGasMeter Meter] {create2 : Bool} (evm : Evm fork Meter) :
    Cls t o v p (createStep create2 evm) := by
  simp only [createStep, createStepUsing, popSalt, genericCreateUsing, launchCreateUsing,
    creationAddress, skipCall]
  cls

/-- An instruction that may send a message is allowed. -/
private theorem cls_messageInstruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hrun : messageInstruction fork op = some run) (evm : Evm fork Meter) :
    Cls t o v p (run evm) := by
  unfold Evm.messageInstruction at hrun
  rcases orElse_eq_some hrun with hc | hc
  · cases op <;> simp only [callInstruction, callInstructionFor,
    Option.some.injEq, reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;>
      (try subst hc)
    all_goals first
      | cases hc
      | exact cls_callStep evm
  · cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc) <;>
      (try subst hc)
    all_goals first
      | cases hc
      | exact cls_createStep evm

/-! ## A step -/

/-- A step is allowed at the target of its frame, with the overflows of SELFDESTRUCT. -/
private theorem cls_step [LawfulGasMeter Meter] (evm : Evm fork Meter) :
    Cls evm.message.currentTarget (evm.state.getAccountOptional evm.message.currentTarget)
      (Overflows evm) (ApproveAbsent evm) (step fork evm) := by
  unfold step stepWith
  dsimp (config := { zeta := false }) only [id]
  split
  · dsimp only
    split
    · exact Cls.throw nofun
    · split
      · exact Cls.throw nofun
      · split
        · exact Cls.map _ (cls_instruction (by assumption) evm)
        · split
          · exact cls_messageInstruction (by assumption) evm
          · exact Cls.throw nofun
  · exact Cls.map _ (Cls.ok _)

/-- A step fails with an error of the state only in four ways.

It fails for a missing code.

It fails for no account at the address it runs at, which has none in the state of the frame.

It fails for a balance that would reach `2^256`.

APPROVE fails for no account at the nonce manager, a case that EIP-8250 leaves undefined. -/
theorem step_eq_error_state [LawfulGasMeter Meter] {evm : Evm fork Meter} {e : StateError}
    (h : step fork evm = .error (.state e)) :
    (∃ codeHash, e = .missingCode codeHash) ∨
      (e = .noAccount evm.message.currentTarget ∧
        evm.state.getAccountOptional evm.message.currentTarget = none) ∨
      (∃ address, e = .balanceOverflow address) ∨
      e = .noAccount FrameTransactions.NONCE_MANAGER := by
  rcases cls_step evm e h with h | h | ⟨address, he, _⟩ | ⟨-, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨address, he⟩))
  · exact .inr (.inr (.inr he))

/-- A step fails with an error of the state only in the first three ways of the theorem above.

That holds outside a frame transaction, for no nonce key, or when the nonce manager has an account.

Only APPROVE fails at the nonce manager, and only for keyed nonces with no account there. -/
theorem step_eq_error_state_of_ready [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {e : StateError}
    (ready : ∀ view, evm.message.txEnv.frame = some view → view.env.tx.nonceKeys = [] ∨
      evm.state.getAccountOptional FrameTransactions.NONCE_MANAGER ≠ none)
    (h : step fork evm = .error (.state e)) :
    (∃ codeHash, e = .missingCode codeHash) ∨
      (e = .noAccount evm.message.currentTarget ∧
        evm.state.getAccountOptional evm.message.currentTarget = none) ∨
      ∃ address, e = .balanceOverflow address := by
  rcases cls_step evm e h with h | h | ⟨address, he, _⟩ | ⟨⟨view, hview, keys, absent⟩, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨address, he⟩)
  · exact ((ready view hview).elim keys fun present => present absent).elim

/-- Outside a frame transaction, a step fails with an error of the state only in three ways.

These are the first three of the theorem above, since only APPROVE fails at the nonce manager. -/
theorem step_eq_error_state_of_plain [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {e : StateError} (plain : evm.message.txEnv.frame = none)
    (h : step fork evm = .error (.state e)) :
    (∃ codeHash, e = .missingCode codeHash) ∨
      (e = .noAccount evm.message.currentTarget ∧
        evm.state.getAccountOptional evm.message.currentTarget = none) ∨
      ∃ address, e = .balanceOverflow address :=
  step_eq_error_state_of_ready (fun view hview => by rw [plain] at hview; cases hview) h

/-- A step overflows a balance only in the transfer of the balance of SELFDESTRUCT.

That move runs at the target of the frame, from a state that reads as the state of the frame. -/
theorem step_eq_balanceOverflow [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {address : Address} (h : step fork evm = .error (.state (.balanceOverflow address))) :
    ∃ tx beneficiary, TransactionState.SameOutside [] evm.state tx ∧
      selfdestructTransfer fork tx evm.message.currentTarget beneficiary =
        .error (.balanceOverflow address) := by
  rcases cls_step evm _ h with ⟨_, he⟩ | ⟨he, -⟩ | ⟨_, he, over⟩ | ⟨-, he⟩
  · cases he
  · cases he
  · cases he
    exact over
  · cases he

/-- No step fails for a balance below the amount that it takes. -/
theorem step_ne_insufficientBalance [LawfulGasMeter Meter] (evm : Evm fork Meter)
    (address : Address) : step fork evm ≠ .error (.state (.insufficientBalance address)) := by
  intro h
  rcases cls_step evm _ h with ⟨_, h⟩ | ⟨h, -⟩ | ⟨_, h, -⟩ | ⟨-, h⟩ <;> cases h

end EthLib.Execution.Evm
