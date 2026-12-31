module

public import EthLib.Execution.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Evm.Step
public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Proofs.Evm.Machine.Memory
import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: `Evm.Instructions.FrameData`

The instructions of a frame transaction, but APPROVE, read and copy only.

They keep the message, the state, the substate and the code of the frame.

APPROVE stops the frame, and keeps its message and its code.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A value that the transaction has is the value of the option. -/
theorem available_eq_ok {α : Type} {o : Option α} {a : α} (h : available o = .ok a) :
    o = some a := by
  cases o <;> simp only [available, reduceCtorEq, Except.ok.injEq] at h
  rw [h]

/-- A value that the transaction lacks halts with the error of an unavailable value. -/
theorem available_error {α : Type} {o : Option α} {e : EvmError} (h : available o = .error e) :
    e = .unavailable := by
  cases o <;> simp only [available, reduceCtorEq, Except.error.injEq] at h
  exact h.symm

/-- A copy of the bytes of a frame transaction keeps the message, state, substate and code. -/
theorem frameCopy_sameContext {base : Nat} {source : FrameView → U256 → Option ByteArray}
    {evm after : Evm fork Meter} (h : frameCopy base source evm = .ok after) :
    SameContext evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have := ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (popWord_sameContext h4)).trans
    (chargeGasAndMemory_sameContext h5)
  exact ⟨this.message, this.state, this.substate, this.code⟩

/-- A read of one key keeps the message, the state, the substate and the code. -/
theorem txparamStep_sameContext {evm after : Evm fork Meter} (h : txparamStep evm = .ok after) :
    SameContext evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (((popWord_sameContext h1).trans (chargeGas_sameContext h2)).trans
    (pushWord_sameContext h3)).advance

/-- Each read of two words keeps the message, the state, the substate and the code. -/
theorem twoWordRead_sameContext {evm after : Evm fork Meter}
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after) :
    SameContext evm after := by
  rcases h with h | h <;>
  · obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
      (chargeGas_sameContext h3)).trans (pushWord_sameContext h4)).advance

/-- HASCLAIM keeps the message, the state, the substate and the code. -/
theorem hasclaimStep_sameContext {evm after : Evm fork Meter}
    (h : hasclaimStep evm = .ok after) : SameContext evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (((((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)).trans
    (pushWord_sameContext h5)).advance

/-- Each instruction of a frame transaction but APPROVE keeps the message, state, substate and code.
-/
theorem frameStep_sameContext {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some step) (hop : op ≠ .approve) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : SameContext evm after := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq] at hstep <;> try subst hstep
    case approve => exact absurd rfl hop
    case txparam => exact txparamStep_sameContext h
    case framedataload => exact twoWordRead_sameContext (.inl h)
    case frameparam => exact twoWordRead_sameContext (.inr h)
    case hasclaim => exact hasclaimStep_sameContext h
    all_goals exact frameCopy_sameContext h
  · cases hstep

/-- In a static call outside VERIFY, APPROVE halts exceptionally before it can revert or approve. -/
theorem approveStep_error_of_isStatic_of_ne_verify [LawfulGasMeter Meter]
    {evm : Evm fork Meter} {view : FrameView} {frame : FrameTransactions.Frame}
    -- The message identifies the current transaction frame.
    (inFrameTx : evm.message.txEnv.frame = some view) (atFrame : view.frame? = some frame)
    -- The frame runs outside VERIFY.
    (notVerify : frame.mode ≠ .verify)
    -- The current call runs in a static context.
    (static : evm.message.isStatic = true) :
    -- Taking the operands or paying for memory can fail before the static check.
    ∃ e, approveStep evm = .error e ∧
      (e = .stackUnderflow ∨ e = .outOfGas ∨ e = .writeInStaticContext) := by
  -- Fewer than three operands cause a stack underflow.
  rcases hs : evm.stack with ⟨_ | ⟨start, _ | ⟨size, _ | ⟨scope, rest⟩⟩⟩, bound⟩
  all_goals
    simp only [approveStep, popWord, hs, Stack.pop, bind, Except.bind, pure, Except.pure,
      chargeGasAndMemory, chargeGas, available]
  all_goals try exact ⟨_, rfl, .inl rfl⟩
  -- With all three operands, only the memory charge precedes the static check.
  cases hg : GasMeter.charge evm.gas (0 + (extendMemory evm.memory.size [(start, size)]).cost)
  · exact ⟨_, rfl, .inr (.inl (LawfulGasMeter.charge_error hg))⟩
  · simp only [inFrameTx, atFrame]
    rw [ite_eq_left ⟨static, notVerify⟩]
    exact ⟨_, rfl, .inr (.inr rfl)⟩

/-- APPROVE stops the frame, and keeps its message, its code and its destinations.

It succeeds only in a frame transaction. -/
theorem approveStep_eq_ok {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.running = false ∧ after.message = evm.message ∧ after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      ∃ view, evm.message.txEnv.frame = some view := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  have jp : ∀ {a b : Evm fork Meter} {x : U256}, popWord a = .ok (x, b) →
      b.validJumpDestinations = a.validJumpDestinations := by
    intro a b x hp
    obtain ⟨⟨_, _⟩, -, hp⟩ := Base.bind_ok_iff.mp hp
    cases hp
    rfl
  have j4 : e4.validJumpDestinations = evm.validJumpDestinations := by
    obtain ⟨_, hc, h4⟩ := Base.bind_ok_iff.mp h4
    obtain ⟨_, -, hc⟩ := Base.bind_ok_iff.mp hc
    cases hc
    cases h4
    exact ((jp h3).trans (jp h2)).trans (jp h1)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact ⟨rfl, c.message, c.code, j4, view, hview⟩
  split at h
  · cases h
    exact ⟨rfl, c.message, c.code, j4, view, hview⟩
  split at h
  · cases h
    exact ⟨rfl, c.message, c.code, j4, view, hview⟩
  · cases h
  · cases h
  · obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    have c5 := chargeStateGas_sameContext h5
    obtain ⟨_, -, h5⟩ := Base.bind_ok_iff.mp h5
    cases h5
    cases h
    exact ⟨rfl, c.message, c.code, j4, view, hview⟩

/-! ## The failed writes of an approval -/

omit [GasMeter Meter] in
/-- An approval never aborts: the rise of the account nonce and the debit of the payer never fail.
-/
theorem attemptApproval_aborted {state : State.TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {scope : Nat} {e : State.StateError}
    (h : attemptApproval fork state view pool st scope = .aborted e) : False := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       rename_i hc
       obtain ⟨_, h'⟩ := State.TransactionState.incrementNonce_isOk fork state
         view.env.tx.sender
       rw [h'] at hc
       cases hc)
    | (cases h
       rename_i hb
       cases State.TransactionState.modifyState_eq_error.mp hb)

/-! ## The writes of APPROVE -/

omit [GasMeter Meter] in
/-- An approval keeps the state, or raises the nonce of the sender and then lowers one balance.

That is the nonce rise and the escrow of EIP-8141.

The nonce of the sender is then below `2 ^ 64 - 1`. -/
theorem attemptApproval_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    -- The approval accepts and gives the state `state'`.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    -- The approval keeps the state.
    state' = state ∨ ∃ mid target value,
      -- Or it raises the nonce of the sender, which gives `mid`.
      state.incrementNonce fork view.env.tx.sender = .ok mid ∧
        -- Then it sets the balance of `target` to `value`.
        mid.setAccountBalance fork target value = .ok state' ∧
        -- That value is at most the balance of `target` before.
        value.toNat ≤ (state.getAccount target).balance.toNat ∧
        -- The nonce of the sender was below the greatest nonce.
        (state.getAccount view.env.tx.sender).nonce < State.MAX_NONCE := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h; exact h.1.symm)
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, -, -⟩ := h
       refine ⟨_, _, _, by assumption, by assumption, ?_,
         UInt64.not_le.mp (by assumption)⟩
       rw [BitVec.toNat_ofNat]
       exact Nat.le_trans (Nat.mod_le _ _) (Nat.sub_le _ _))

omit [GasMeter Meter] in
/-- An approval keeps the state, the pool and the payer, or sets the payer and pays its nonce.

It pays the nonce state gas from the pool, raises the nonce of the sender and lowers one balance.
-/
theorem attemptApproval_pool {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    -- The approval accepts and gives the state `state'` and the pool `pool'`.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    -- The approval keeps the state, the pool and the payer.
    (state' = state ∧ pool' = pool ∧ st'.payer = st.payer) ∨ ∃ mid target value,
      -- Or the pool holds the nonce state gas, and the approval takes it.
      nonceStateGas state view.env.tx ≤ pool ∧ pool' = pool - nonceStateGas state view.env.tx ∧
        -- It raises the nonce of the sender, which gives `mid`.
        state.incrementNonce fork view.env.tx.sender = .ok mid ∧
        -- Then it sets the balance of `target` to `value`.
        mid.setAccountBalance fork target value = .ok state' ∧
        -- The payer was not set, and the approval sets it.
        st.payer = none ∧ st'.payer.isSome ∧
        -- The nonce of the sender was below the greatest nonce.
        (state.getAccount view.env.tx.sender).nonce < State.MAX_NONCE := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨rfl, rfl, rfl⟩)
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       refine ⟨_, _, _, by omega, rfl, by assumption, by assumption, ?_, rfl,
         UInt64.not_le.mp (by assumption)⟩
       simp_all)

omit [GasMeter Meter] in
/-- An approval relates the states.

The relation holds for every rise of a nonce below the greatest nonce, and every new balance. -/
theorem rel_of_approved_guarded {P : TransactionState → TransactionState → Prop}
    -- The relation is reflexive and transitive.
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    -- It holds for a rise of a nonce below the greatest nonce.
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      (s.getAccount address).nonce ≠ State.MAX_NONCE →
        s.incrementNonce fork address = .ok s' → P s s')
    -- It holds for a new balance.
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    -- The approval accepts and gives the state `state'`.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    -- The approval relates the states.
    P state state' := by
  rcases attemptApproval_approved h with rfl | ⟨mid, target, value, hn, hb, -, below⟩
  · exact refl _
  exact trans (nonce (UInt64.ne_of_lt below) hn) (balance hb)

omit [GasMeter Meter] in
/-- An approval relates the states.

The relations are those that every nonce rise and new balance satisfies. -/
theorem rel_of_approved {P : TransactionState → TransactionState → Prop}
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      s.incrementNonce fork address = .ok s' → P s s')
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    P state state' := by
  rcases attemptApproval_approved h with rfl | ⟨mid, target, value, hn, hb, -, -⟩
  · exact refl _
  exact trans (nonce hn) (balance hb)

/-- APPROVE changes only the records of the frame transaction in the substate.

It keeps the state, or writes it by an approval from the state of the frame.

That approval reads the frame view of the message.

Its frame resolves to the account that runs the code. -/
theorem approveStep_writes_view {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    -- Only the frame records of the substate change.
    after.substate = { evm.substate with frame := after.substate.frame } ∧
      -- The state stays, or an approval writes it.
      (after.state = evm.state ∨ ∃ view frame pool scope pool',
        -- The approval reads the frame view of the message.
        evm.message.txEnv.frame = some view ∧
        -- The current frame of that view resolves to the account that runs the code.
        view.frame? = some frame ∧ view.env.tx.resolveTarget frame = evm.message.currentTarget ∧
        -- The approval accepts from the state and the frame records before it.
        attemptApproval fork evm.state view pool evm.substate.frame scope =
          .approved after.state pool' after.substate.frame) := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨frame, hf, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact ⟨by simp only [c.substate], .inl c.state⟩
  rename_i target
  split at h
  · cases h
    exact ⟨by simp only [c.substate], .inl c.state⟩
  split at h
  · cases h
    exact ⟨by simp only [c.substate], .inl c.state⟩
  · cases h
  · cases h
  · rename_i happ
    obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h5⟩ := Base.bind_ok_iff.mp h5
    cases h5
    cases h
    rw [c.state, c.substate] at happ
    exact ⟨by simp only [c.substate], .inr ⟨view, frame, _, _, _,
      c.message ▸ available_eq_ok hv, available_eq_ok hf,
      by rw [← Classical.not_not.mp target, c.message], happ⟩⟩

/-- APPROVE changes only the records of the frame transaction in the substate.

It keeps the state, or writes it by an approval from the state of the frame. -/
theorem approveStep_writes {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.substate = { evm.substate with frame := after.substate.frame } ∧
      (after.state = evm.state ∨ ∃ view pool scope pool',
        attemptApproval fork evm.state view pool evm.substate.frame scope =
          .approved after.state pool' after.substate.frame) := by
  obtain ⟨hs, hw⟩ := approveStep_writes_view h
  exact ⟨hs, hw.imp_right fun ⟨view, _, pool, scope, pool', _, _, _, ha⟩ =>
    ⟨view, pool, scope, pool', ha⟩⟩

/-- APPROVE relates the states.

The relations are those that every nonce rise and new balance satisfies. -/
theorem rel_approveStep {P : TransactionState → TransactionState → Prop}
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      s.incrementNonce fork address = .ok s' → P s s')
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    {evm after : Evm fork Meter} (h : approveStep evm = .ok after) : P evm.state after.state := by
  rcases (approveStep_writes h).2 with hs | ⟨_, _, _, _, ha⟩
  · rw [hs]
    exact refl _
  · exact rel_of_approved refl trans nonce balance ha

/-- APPROVE relates the states.

The relation holds for every rise of a nonce below the greatest nonce, and every new balance. -/
theorem rel_approveStep_guarded {P : TransactionState → TransactionState → Prop}
    -- The relation is reflexive and transitive.
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    -- It holds for a rise of a nonce below the greatest nonce.
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      (s.getAccount address).nonce ≠ State.MAX_NONCE →
        s.incrementNonce fork address = .ok s' → P s s')
    -- It holds for a new balance.
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    -- APPROVE succeeds from `evm` and gives `after`.
    {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    -- It relates their states.
    P evm.state after.state := by
  rcases (approveStep_writes h).2 with hs | ⟨_, _, _, _, ha⟩
  · rw [hs]
    exact refl _
  · exact rel_of_approved_guarded refl trans nonce balance ha

/-- The frame of a view, if any, may not approve payment. -/
def NoPaymentFrame (frame : Option FrameView) : Prop :=
  ∀ view, frame = some view → ∀ current, view.frame? = some current →
    current.flags.approvePayment = false

/-- The frame of the message, if any, may not approve payment.

An approval with payment is the only one that writes the state, by EIP-8141.

A message of no frame transaction has it, and so does each frame without the flag. -/
def NoPayment (txEnv : TransactionEnvironment fork) : Prop :=
  NoPaymentFrame txEnv.frame

omit [GasMeter Meter] in
/-- A message of no frame transaction approves no payment. -/
theorem NoPayment.of_none {txEnv : TransactionEnvironment fork} (h : txEnv.frame = none) :
    NoPayment txEnv := by
  intro view hv
  rw [h] at hv
  cases hv

omit [GasMeter Meter] in
/-- A message with the frame of a message that approves no payment approves none either. -/
theorem NoPayment.of_frame_eq {txEnv txEnv' : TransactionEnvironment fork} (hp : NoPayment txEnv)
    (h : txEnv'.frame = txEnv.frame) : NoPayment txEnv' := by
  intro view hv
  rw [h] at hv
  exact hp view hv

omit [GasMeter Meter] in
/-- An approval of a frame that may not approve payment keeps the state, the pool and the payer. -/
theorem attemptApproval_of_noPayment {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (hp : ∀ frame, view.frame? = some frame → frame.flags.approvePayment = false)
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    state' = state ∧ pool' = pool ∧ st'.payer = st.payer := by
  rcases attemptApproval_pool h with hk | ⟨_, _, _, -, -, -, -, hnone, hsome, -⟩
  · exact hk
  -- Only an approval with payment sets the payer, and the frame may not approve it.
  exfalso
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       simp_all)

/-- APPROVE keeps the state and the payer when each approval that it may reach does.

It changes only the records of the frame transaction in the substate. -/
theorem approveStep_of_keeps {evm after : Evm fork Meter}
    (keeps : ∀ {view : FrameView} {pool scope pool' : Nat} {state' : TransactionState}
      {st' : FrameTxState}, evm.message.txEnv.frame = some view →
      attemptApproval fork evm.state view pool evm.substate.frame scope =
        .approved state' pool' st' → state' = evm.state ∧ st'.payer = evm.substate.frame.payer)
    (h : approveStep evm = .ok after) :
    after.state = evm.state ∧ after.substate.frame.payer = evm.substate.frame.payer ∧
      after.substate = { evm.substate with frame := after.substate.frame } := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  -- A refusal and a revert keep the state and the substate.
  split at h
  · cases h
    exact ⟨c.state, by rw [c.substate], by simp only [c.substate]⟩
  split at h
  · cases h
    exact ⟨c.state, by rw [c.substate], by simp only [c.substate]⟩
  split at h
  · cases h
    exact ⟨c.state, by rw [c.substate], by simp only [c.substate]⟩
  · cases h
  · cases h
  · rename_i happ
    obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h5⟩ := Base.bind_ok_iff.mp h5
    cases h5
    cases h
    rw [c.state, c.substate] at happ
    obtain ⟨hst, hpay⟩ := keeps hview happ
    exact ⟨hst, hpay, by simp only [c.substate]⟩

/-- APPROVE in a frame that may not approve payment keeps the state and the payer.

It changes only the records of the frame transaction in the substate. -/
theorem approveStep_of_noPayment {evm after : Evm fork Meter}
    (hp : NoPayment evm.message.txEnv) (h : approveStep evm = .ok after) :
    after.state = evm.state ∧ after.substate.frame.payer = evm.substate.frame.payer ∧
      after.substate = { evm.substate with frame := after.substate.frame } :=
  approveStep_of_keeps (fun hview happ => by
    -- An approval without payment keeps the state and the payer.
    obtain ⟨hst, -, hpay⟩ := attemptApproval_of_noPayment (hp _ hview) happ
    exact ⟨hst, hpay⟩) h

/-- APPROVE in a frame whose approval context has a payer keeps the state and the payer.

Only an approval with payment writes the state, and it needs that no payer is set.

It changes only the records of the frame transaction in the substate. -/
theorem approveStep_of_payer {evm after : Evm fork Meter}
    (hp : evm.substate.frame.payer.isSome) (h : approveStep evm = .ok after) :
    after.state = evm.state ∧ after.substate.frame.payer = evm.substate.frame.payer ∧
      after.substate = { evm.substate with frame := after.substate.frame } :=
  approveStep_of_keeps (fun _ happ => by
    rcases attemptApproval_pool happ with ⟨hst, -, hpay⟩ | ⟨-, -, -, -, -, -, -, hnone, -, -⟩
    · exact ⟨hst, hpay⟩
    · rw [hnone] at hp
      cases hp) h

/-! ## The size of memory -/

/-- A read of two words keeps memory. -/
theorem memory_twoWordRead {evm after : Evm fork Meter}
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after) :
    after.memory = evm.memory := by
  rcases h with h | h <;>
  · obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance]
    rw [memory_pushWord h4, memory_chargeGas h3, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]

/-- HASCLAIM keeps the size of memory a multiple of 32. -/
theorem size_hasclaimStep_mod {evm after : Evm fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : hasclaimStep evm = .ok after) : after.memory.size % 32 = 0 := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  simp only [advance]
  rw [memory_pushWord h5]
  refine size_chargeGasAndMemory_mod ?_ h4
  rw [(popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]
  exact hmod

/-- Each instruction of a frame transaction keeps the size of memory a multiple of 32. -/
theorem size_frameStep_mod {op : Op} {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some step) {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : step evm = .ok after) :
    after.memory.size % 32 = 0 := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq] at hstep <;> try subst hstep
    case txparam =>
      obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      simp only [advance]
      rw [memory_pushWord h3, memory_chargeGas h2, (popWord_eq_ok h1).2.1]
      exact hmod
    case framedataload => exact memory_twoWordRead (.inl h) ▸ hmod
    case frameparam => exact memory_twoWordRead (.inr h) ▸ hmod
    case hasclaim => exact size_hasclaimStep_mod hmod h
    case approve =>
      obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have m4 : e4.memory.size % 32 = 0 := by
        refine size_chargeGasAndMemory_mod ?_ h4
        rw [(popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]
        exact hmod
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
        exact m4
      split at h
      · cases h
        exact m4
      split at h
      · cases h
        exact m4
      · cases h
      · cases h
      · obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (memory_chargeStateGas h5).symm ▸ m4
    all_goals
      simp only [frameCopy] at h
      obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
      have m4 : e4.memory.size % 32 = 0 := by
        rw [(popWord_eq_ok h4).2.1, (popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1,
          (popWord_eq_ok h1).2.1]
        exact hmod
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      cases h
      simp only [advance]
      exact size_memoryWrite_chargeGasAndMemory_mod m4 h5 (size_bufferBytes _ _ _)
  · cases hstep

end EthLib.Execution.Evm
