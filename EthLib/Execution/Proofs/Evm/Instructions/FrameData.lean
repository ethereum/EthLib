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

open EthLib.Base (Address Bytes32 Fork U256)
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

omit [GasMeter Meter] in
/-- The view of an assertion frame fails only with the error of an unavailable value. -/
theorem assertView_error {evm : Evm fork Meter} {e : EvmError}
    (h : assertView evm = .error e) : e = .unavailable := by
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact available_error h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact available_error h
  split at h
  · cases h
  · cases h
    rfl

omit [GasMeter Meter] in
/-- The view of an assertion frame comes from the message. -/
theorem assertView_eq_ok {evm : Evm fork Meter} {view : FrameView}
    (h : assertView evm = .ok view) : evm.message.txEnv.frame = some view := by
  obtain ⟨v, hv, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
    exact available_eq_ok hv
  · cases h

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

/-- EVENTDATACOPY keeps the message, the state, the substate and the code. -/
theorem eventdatacopyStep_sameContext {evm after : Evm fork Meter}
    (h : eventdatacopyStep evm = .ok after) : SameContext evm after := by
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
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after ∨
      txtraceStep evm = .ok after) :
    SameContext evm after := by
  rcases h with h | h | h <;>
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
      simp only [Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at hstep <;>
      (try replace hstep := hstep.2) <;> try subst hstep
    case approve => exact absurd rfl hop
    case txparam => exact txparamStep_sameContext h
    case framedataload => exact twoWordRead_sameContext (.inl h)
    case frameparam => exact twoWordRead_sameContext (.inr (.inl h))
    case hasclaim => exact hasclaimStep_sameContext h
    case txtrace => exact twoWordRead_sameContext (.inr (.inr h))
    case eventdatacopy => exact eventdatacopyStep_sameContext h
    all_goals exact frameCopy_sameContext h
  · cases hstep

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
/-- Writes of storage at the nonce manager fail only for no account there. -/
theorem foldlM_setStorage_error {κ : Type} {slot : κ → Base.Bytes32} {value : U256}
    {e : State.StateError} :
    ∀ (keys : List κ) (state : State.TransactionState),
      keys.foldlM (fun s key => s.setStorage FrameTransactions.NONCE_MANAGER (slot key) value)
        state = .error e → e = .noAccount FrameTransactions.NONCE_MANAGER
  | [], _, h => by cases h
  | key :: keys, state, h => by
    rw [List.foldlM_cons] at h
    rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact ((State.TransactionState.setStorage_eq_error_iff _ _ _ _ _).mp h).2
    · exact foldlM_setStorage_error keys _ h

omit [GasMeter Meter] in
/-- The consumption of a nonce domain fails only for no account at the nonce manager. -/
theorem consumeNonceSet_error {state : State.TransactionState}
    {tx : FrameTransactions.FrameTransaction} {e : State.StateError}
    (h : FrameTransactions.consumeNonceSet fork state tx = .error e) :
    e = .noAccount FrameTransactions.NONCE_MANAGER := by
  unfold FrameTransactions.consumeNonceSet at h
  split at h
  · obtain ⟨_, h'⟩ := State.TransactionState.incrementNonce_isOk fork state tx.sender
    rw [h'] at h
    cases h
  · dsimp only at h
    exact foldlM_setStorage_error _ _ h

omit [GasMeter Meter] in
/-- An approval aborts only for no account at the nonce manager.

The rise of the account nonce and the debit of the payer never fail. -/
theorem attemptApproval_aborted {state : State.TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {scope : Nat} {e : State.StateError}
    (h : attemptApproval fork state view pool st scope = .aborted e) :
    e = .noAccount FrameTransactions.NONCE_MANAGER := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact consumeNonceSet_error ‹_›)
    | (cases h
       rename_i hb
       cases State.TransactionState.modifyState_eq_error.mp hb)

omit [GasMeter Meter] in
/-- Writes of storage at the nonce manager fail only when it has no account at the start. -/
theorem foldlM_setStorage_absent {κ : Type} {slot : κ → Base.Bytes32} {value : U256}
    {e : State.StateError} :
    ∀ (keys : List κ) (state : State.TransactionState),
      keys.foldlM (fun s key => s.setStorage FrameTransactions.NONCE_MANAGER (slot key) value)
        state = .error e → state.getAccountOptional FrameTransactions.NONCE_MANAGER = none
  | [], _, h => by cases h
  | key :: keys, state, h => by
    rw [List.foldlM_cons] at h
    rcases Base.bind_eq_error h with h | ⟨mid, hmid, h⟩
    · exact ((State.TransactionState.setStorage_eq_error_iff _ _ _ _ _).mp h).1
    · rw [← State.TransactionState.getAccountOptional_setStorage hmid]
      exact foldlM_setStorage_absent keys _ h

omit [GasMeter Meter] in
/-- An approval aborts only for keyed nonces, when the nonce manager has no account.

EIP-8250 asks that the nonce manager exist from its activation, so this case lies outside it. -/
theorem attemptApproval_aborted_absent {state : State.TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {scope : Nat} {e : State.StateError}
    (h : attemptApproval fork state view pool st scope = .aborted e) :
    view.env.tx.nonceKeys ≠ [] ∧
      state.getAccountOptional FrameTransactions.NONCE_MANAGER = none := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       rename_i hb
       cases State.TransactionState.modifyState_eq_error.mp hb)
    | (cases h
       rename_i hc
       unfold FrameTransactions.consumeNonceSet at hc
       split at hc
       · obtain ⟨_, h'⟩ := State.TransactionState.incrementNonce_isOk fork state
           view.env.tx.sender
         rw [h'] at hc
         cases hc
       · rename_i hkeys
         exact ⟨fun h0 => hkeys (by rw [h0]; rfl), foldlM_setStorage_absent _ _ hc⟩)

/-! ## The writes of APPROVE -/

omit [GasMeter Meter] in
/-- An approval keeps the state, or consumes the nonce domain and then lowers one balance.

That is the nonce consumption of EIP-8250 and the escrow of EIP-8141.

With no nonce key, the nonce of the sender is then below the greatest sequence. -/
theorem attemptApproval_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    state' = state ∨ ∃ mid target value,
      FrameTransactions.consumeNonceSet fork state view.env.tx = .ok mid ∧
        mid.setAccountBalance fork target value = .ok state' ∧
        value.toNat ≤ (state.getAccount target).balance.toNat ∧
        (view.env.tx.nonceKeys = [] →
          (state.getAccount view.env.tx.sender).nonce < FrameTransactions.MAX_NONCE_SEQ) := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h; exact h.1.symm)
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, -, -⟩ := h
       refine ⟨_, _, _, by assumption, by assumption, ?_, ?_⟩
       · rw [BitVec.toNat_ofNat]
         exact Nat.le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)
       · intro he
         apply Nat.lt_of_not_le
         intro hle
         simp_all)

omit [GasMeter Meter] in
/-- An approval keeps the state, the pool and the payer, or sets the payer and pays its nonce.

It pays the nonce state gas from the pool, consumes the nonce domain and lowers one balance. -/
theorem attemptApproval_pool {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    (state' = state ∧ pool' = pool ∧ st'.payer = st.payer) ∨ ∃ mid target value,
      nonceStateGas state view.env.tx ≤ pool ∧ pool' = pool - nonceStateGas state view.env.tx ∧
        FrameTransactions.consumeNonceSet fork state view.env.tx = .ok mid ∧
        mid.setAccountBalance fork target value = .ok state' ∧
        st.payer = none ∧ st'.payer.isSome := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       first
         | exact ⟨rfl, rfl, rfl⟩
         | (refine ⟨rfl, rfl, ?_⟩; split <;> rfl))
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       refine ⟨_, _, _, by omega, rfl, by assumption, by assumption, ?_, rfl⟩
       simp_all)

omit [GasMeter Meter] in
/-- A consumption of the nonce domain relates the states.

The relations are those that every nonce rise and slot write satisfies. -/
theorem rel_consumeNonceSet {P : TransactionState → TransactionState → Prop}
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      s.incrementNonce fork address = .ok s' → P s s')
    (store : ∀ {s s' : TransactionState} {address : Address} {key : Bytes32} {value : U256},
      s.setStorage address key value = .ok s' → P s s')
    {state mid : TransactionState} {tx : FrameTransactions.FrameTransaction}
    (h : FrameTransactions.consumeNonceSet fork state tx = .ok mid) : P state mid := by
  unfold FrameTransactions.consumeNonceSet at h
  split at h
  · exact nonce h
  · -- Each key of the nonce domain writes one slot.
    dsimp only at h
    generalize tx.nonceKeys = keys at h
    induction keys generalizing state with
    | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact refl _
    | cons key keys ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨_, hs, h⟩ := Base.bind_ok_iff.mp h
      exact trans (store hs) (ih h)

omit [GasMeter Meter] in
/-- An approval relates the states.

The relations are those that every nonce rise, new balance and slot write satisfies. -/
theorem rel_of_approved {P : TransactionState → TransactionState → Prop}
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      s.incrementNonce fork address = .ok s' → P s s')
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    (store : ∀ {s s' : TransactionState} {address : Address} {key : Bytes32} {value : U256},
      s.setStorage address key value = .ok s' → P s s')
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    P state state' := by
  rcases attemptApproval_approved h with rfl | ⟨mid, target, value, hc, hb, -, -⟩
  · exact refl _
  exact trans (rel_consumeNonceSet refl trans nonce store hc) (balance hb)

/-- APPROVE changes only the records of the frame transaction in the substate.

It keeps the state, or writes it by an approval from the state of the frame.

That approval reads the frame view of the message. -/
theorem approveStep_writes_view {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.substate = { evm.substate with frame := after.substate.frame } ∧
      (after.state = evm.state ∨ ∃ view pool scope pool',
        evm.message.txEnv.frame = some view ∧
        attemptApproval fork evm.state view pool evm.substate.frame scope =
          .approved after.state pool' after.substate.frame) := by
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
  split at h
  · cases h
    exact ⟨by simp only [c.substate], .inl c.state⟩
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
    exact ⟨by simp only [c.substate], .inr ⟨view, _, _, _, c.message ▸ available_eq_ok hv, happ⟩⟩

/-- APPROVE changes only the records of the frame transaction in the substate.

It keeps the state, or writes it by an approval from the state of the frame. -/
theorem approveStep_writes {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.substate = { evm.substate with frame := after.substate.frame } ∧
      (after.state = evm.state ∨ ∃ view pool scope pool',
        attemptApproval fork evm.state view pool evm.substate.frame scope =
          .approved after.state pool' after.substate.frame) := by
  obtain ⟨hs, hw⟩ := approveStep_writes_view h
  exact ⟨hs, hw.imp_right fun ⟨view, pool, scope, pool', _, ha⟩ => ⟨view, pool, scope, pool', ha⟩⟩

/-- APPROVE relates the states.

The relations are those that every nonce rise, new balance and slot write satisfies. -/
theorem rel_approveStep {P : TransactionState → TransactionState → Prop}
    (refl : ∀ s, P s s) (trans : ∀ {a b c}, P a b → P b c → P a c)
    (nonce : ∀ {s s' : TransactionState} {address : Address},
      s.incrementNonce fork address = .ok s' → P s s')
    (balance : ∀ {s s' : TransactionState} {address : Address} {value : U256},
      s.setAccountBalance fork address value = .ok s' → P s s')
    (store : ∀ {s s' : TransactionState} {address : Address} {key : Bytes32} {value : U256},
      s.setStorage address key value = .ok s' → P s s')
    {evm after : Evm fork Meter} (h : approveStep evm = .ok after) : P evm.state after.state := by
  rcases (approveStep_writes h).2 with hs | ⟨_, _, _, _, ha⟩
  · rw [hs]
    exact refl _
  · exact rel_of_approved refl trans nonce balance store ha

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
  rcases attemptApproval_pool h with hk | ⟨_, _, _, -, -, -, -, hnone, hsome⟩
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
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  -- A refusal and a revert keep the state and the substate.
  split at h
  · cases h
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
    rcases attemptApproval_pool happ with ⟨hst, -, hpay⟩ | ⟨-, -, -, -, -, -, -, hnone, -⟩
    · exact ⟨hst, hpay⟩
    · rw [hnone] at hp
      cases hp) h

/-! ## The size of memory -/

omit [GasMeter Meter] in
/-- The data of an event that EVENTDATACOPY copies has the size asked for. -/
theorem size_eventData {diff : TransactionDiff} {index start size : U256} {value : ByteArray}
    (h : diff.eventData index start size = some value) : value.size = size.toNat := by
  unfold TransactionDiff.eventData at h
  cases he : diff.events[index.toNat]? with
  | none => simp [he] at h
  | some event =>
    simp only [he, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
      simp only [ByteArray.size_extract]
      omega
    · cases h

/-- A read of two words keeps memory. -/
theorem memory_twoWordRead {evm after : Evm fork Meter}
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after ∨
      txtraceStep evm = .ok after) :
    after.memory = evm.memory := by
  rcases h with h | h | h <;>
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
      simp only [Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at hstep <;>
      (try replace hstep := hstep.2) <;> try subst hstep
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
    case frameparam => exact memory_twoWordRead (.inr (.inl h)) ▸ hmod
    case hasclaim => exact size_hasclaimStep_mod hmod h
    case txtrace => exact memory_twoWordRead (.inr (.inr h)) ▸ hmod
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
      first
        | simp only [frameCopy] at h
        | simp only [eventdatacopyStep] at h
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
      obtain ⟨_, hv, h⟩ := Base.bind_ok_iff.mp h
      cases h
      simp only [advance]
      refine size_memoryWrite_chargeGasAndMemory_mod m4 h5 ?_
      first
        | exact size_bufferBytes _ _ _
        | exact size_eventData (available_eq_ok hv)
  · cases hstep

end EthLib.Execution.Evm
