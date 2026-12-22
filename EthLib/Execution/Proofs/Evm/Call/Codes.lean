module

public import EthLib.Execution.Proofs.Evm.Call.BlockState
public import EthLib.Execution.Proofs.State.CodeAvailability

/-!
# Proofs: every message keeps the code of each account available

The code of an account is available when the state holds the code under its code hash.

Every call and creation keeps the code of each account available, by induction on its gas.

The same holds for the accounts before the transaction, whose code hashes stay.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions (HasCodes HasPreCodes PendingCodesValid hasCodes_createEther
  hasCodes_incrementNonce hasCodes_moveEther hasCodes_of_getCode hasCodes_restoreTxState
  hasCodes_setAccountBalance hasCodes_setCode hasCodes_setStorage hasCodes_touchAccount
  hasPreCodes_modifyState hasPreCodes_moveEther
  hasPreCodes_of_getCode hasPreCodes_restoreTxState hasPreCodes_setCode hasPreCodes_setStorage
  hasPreCodes_touchAccount pendingCodesValid_modifyState
  pendingCodesValid_moveEther pendingCodesValid_of_codes pendingCodesValid_restoreTxState
  pendingCodesValid_setCode pendingCodesValid_setStorage
  pendingCodesValid_touchAccount hasCodes_adoptCode hasPreCodes_adoptCode
  pendingCodesValid_adoptCode pendingCodesValid_clearPendingCode)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Two states of the same block, the second keeping the code of each account available.

The current code stays available when the pending code hashes are valid from Hegotá.

The code of each account before the transaction stays available.

Valid pending code hashes stay valid. -/
abbrev CodesKept (fork : Fork) (a b : TransactionState) : Prop :=
  b.blockState = a.blockState ∧ (HasCodes a → (.hegota ≤ fork → PendingCodesValid a) → HasCodes b) ∧
    (HasPreCodes a → HasPreCodes b) ∧ (PendingCodesValid a → PendingCodesValid b)

/-- A change that keeps the three properties at every fork keeps them in this sense. -/
theorem codesKept_of {a b : TransactionState} (parent : b.blockState = a.blockState)
    (codes : HasCodes a → HasCodes b) (preCodes : HasPreCodes a → HasPreCodes b)
    (valid : PendingCodesValid a → PendingCodesValid b) : CodesKept fork a b :=
  ⟨parent, fun h _ => codes h, preCodes, valid⟩

/-- The relation is transitive. -/
theorem CodesKept.trans {a b c : TransactionState} (hab : CodesKept fork a b)
    (hbc : CodesKept fork b c) : CodesKept fork a c :=
  ⟨hbc.1.trans hab.1, fun h v => hbc.2.1 (hab.2.1 h v) (fun hf => hab.2.2.2 (v hf)),
    fun h => hbc.2.2.1 (hab.2.2.1 h), fun v => hbc.2.2.2 (hab.2.2.2 v)⟩

/-! ## The writes of the state -/

/-- A successful move of the balance of a destroyed account keeps the code of each account. -/
private theorem hasCodes_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') (available : HasCodes tx) :
    HasCodes tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact hasCodes_setAccountBalance h (hasCodes_moveEther h1 available)
  · exact hasCodes_moveEther h1 available
  · exact hasCodes_setAccountBalance h (hasCodes_createEther h1 available)

/-- A successful move of the balance of a destroyed account keeps every pre-transaction code. -/
private theorem hasPreCodes_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (available : HasPreCodes tx) : HasPreCodes tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact hasPreCodes_modifyState h (hasPreCodes_moveEther h1 available)
  · exact hasPreCodes_moveEther h1 available
  · exact hasPreCodes_modifyState h (hasPreCodes_modifyState h1 available)

/-- A successful move of the balance of a destroyed account keeps the pending code hashes valid. -/
private theorem pendingCodesValid_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (valid : PendingCodesValid tx) : PendingCodesValid tx' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact pendingCodesValid_modifyState h (pendingCodesValid_moveEther h1 valid)
    · cases h
      exact pendingCodesValid_moveEther h1 valid
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact pendingCodesValid_modifyState h (pendingCodesValid_modifyState h1 valid)

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the block and the code of each account available. -/
private theorem hasCodes_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    CodesKept fork evm.state after.state := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact codesKept_of (blockState_finishSelfdestruct h) (hasCodes_selfdestructTransfer run.stateOk)
    (hasPreCodes_selfdestructTransfer run.stateOk)
    (pendingCodesValid_selfdestructTransfer run.stateOk)

/-- The record of an indicator of EIP-7851 keeps the code under every hash available. -/
private theorem exists_getCode_selfDelegateState (state : TransactionState)
    (authority delegate : Address) {hash : Hash32}
    (available : ∃ old, state.getCode hash = .ok old) :
    ∃ stored, (selfDelegateState state authority delegate).getCode hash = .ok stored := by
  by_cases changed : hash = keccak256 (ecdsaDisabledIndicator delegate)
  · by_cases empty : hash = State.EMPTY_CODE_HASH
    · exact ⟨.empty, by simp [TransactionState.getCode, empty]⟩
    · subst changed
      exact ⟨_, getCode_selfDelegateState_self state authority delegate empty⟩
  · obtain ⟨old, read⟩ := available
    exact ⟨old, (getCode_selfDelegateState_of_ne state authority delegate changed).trans read⟩

/-- The record of an indicator of EIP-7851 keeps the block and the code of each account.

The indicator is stored under its hash, which becomes pending, and no account changes. -/
private theorem codesKept_selfDelegateState (state : TransactionState)
    (authority delegate : Address) :
    CodesKept fork state (selfDelegateState state authority delegate) := by
  refine codesKept_of (selfDelegateState_fields state authority delegate).1
    (fun available address => ?_) (fun available address => ?_) (fun valid a h ha => ?_)
  · rw [getAccount_selfDelegateState]
    exact exists_getCode_selfDelegateState state authority delegate (available address)
  · have pre : (selfDelegateState state authority delegate).getPreStateAccount address =
        state.getPreStateAccount address := by
      simp only [TransactionState.getPreStateAccount, TransactionState.getPreStateAccountOptional,
        (selfDelegateState_fields state authority delegate).1]
    rw [pre]
    exact exists_getCode_selfDelegateState state authority delegate (available address)
  · rw [pendingCode_selfDelegateState] at ha
    -- Naming the hash at the value type of the map lets the insert lemma match it.
    obtain ⟨k, hk⟩ : ∃ k : Hash32, k = keccak256 (ecdsaDisabledIndicator delegate) := ⟨_, rfl⟩
    rw [← hk] at ha
    rw [Std.ExtTreeMap.getElem?_insert] at ha
    split at ha
    · cases ha
      refine ⟨⟨delegate, hk⟩, ?_⟩
      subst hk
      by_cases empty : keccak256 (ecdsaDisabledIndicator delegate) = State.EMPTY_CODE_HASH
      · exact ⟨.empty, by simp [TransactionState.getCode, empty]⟩
      · exact ⟨_, getCode_selfDelegateState_self state authority delegate empty⟩
    · obtain ⟨indicator, held⟩ := valid a h ha
      exact ⟨indicator, exists_getCode_selfDelegateState state authority delegate held⟩

/-! ## A step -/

/-- Each part of a step keeps the block state, and keeps the code of each account available.

That holds for the accounts of the state and for those before the transaction. -/
theorem stepRules_hasCodes :
    StepRules fork (fun a b : Evm fork Meter => CodesKept fork a.state b.state) where
  trans hab hbc := hab.trans hbc
  static h := codesKept_of h.tracker.blockState
    (hasCodes_of_getCode h.tracker.getCode fun address => .inl (by rw [getAccount_of_staticStep h]))
    (hasPreCodes_of_getCode h.tracker.getCode h.tracker.blockState)
    (pendingCodesValid_of_codes ((congrArg TransactionState.pendingCode h.tracker.rest).trans rfl)
      fun hash _ read => (h.tracker.getCode hash).trans read)
  -- A write of storage keeps every code hash.
  sstore _ _ _ _ h _ := codesKept_of (TransactionState.blockState_setStorage h)
    (hasCodes_setStorage h) (hasPreCodes_setStorage h) (pendingCodesValid_setStorage h)
  tstore _ _ _ := codesKept_of rfl (fun h => h) (fun h => h) (fun h => h)
  vouch _ _ _ := codesKept_of rfl (fun h => h) (fun h => h) (fun h => h)
  log _ hs _ _ _ := by
    rw [hs]
    exact codesKept_of rfl (fun h => h) (fun h => h) (fun h => h)
  -- A move of a balance keeps every code hash.
  selfdestruct _ _ h := hasCodes_finishSelfdestruct h
  -- A rise of a nonce keeps every code hash.
  incrementNonce _ _ _ h := codesKept_of (TransactionState.blockState_incrementNonce h)
    (hasCodes_incrementNonce h) (hasPreCodes_modifyState h) (pendingCodesValid_modifyState h)
  -- The indicator is stored under its hash, which becomes pending, and no account changes.
  selfDelegate _ evm delegate _ _ _ _ := codesKept_selfDelegateState evm.state _ delegate
  incorporate h := by
    rw [state_incorporateChild]
    exact h

/-- A successful APPROVE keeps the block and the code of each account available. -/
theorem hasCodes_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    after.state.blockState = evm.state.blockState ∧ (HasCodes evm.state → HasCodes after.state) ∧
      (HasPreCodes evm.state → HasPreCodes after.state) :=
  ⟨blockState_approveStep h,
    rel_approveStep (P := fun a b => (HasCodes a → HasCodes b) ∧ (HasPreCodes a → HasPreCodes b))
      (fun _ => ⟨id, id⟩) (fun hab hbc => ⟨fun h => hbc.1 (hab.1 h), fun h => hbc.2 (hab.2 h)⟩)
      (fun h => ⟨hasCodes_incrementNonce h, hasPreCodes_modifyState h⟩)
      (fun h => ⟨hasCodes_setAccountBalance h, hasPreCodes_modifyState h⟩) h⟩

/-- A successful APPROVE keeps the pending code hashes valid. -/
theorem pendingCodesValid_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (valid : PendingCodesValid evm.state) :
    PendingCodesValid after.state :=
  rel_approveStep (P := fun a b => PendingCodesValid a → PendingCodesValid b) (fun _ => id)
    (fun hab hbc v => hbc (hab v)) pendingCodesValid_modifyState pendingCodesValid_modifyState
    h valid

/-- A successful APPROVE keeps the block and the code of each account available. -/
theorem codesKept_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    CodesKept fork evm.state after.state :=
  codesKept_of (hasCodes_approveStep h).1 (hasCodes_approveStep h).2.1
    (hasCodes_approveStep h).2.2 (pendingCodesValid_approveStep h)

/-! ## Messages -/

/-- The state that a message enters keeps the code of each account of the state it is sent from.

That holds for the accounts of the state and for those before the transaction. -/
theorem hasCodes_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    (HasCodes state → HasCodes entry) ∧ (HasPreCodes state → HasPreCodes entry) ∧
      (PendingCodesValid state → PendingCodesValid entry) := by
  have start : (HasCodes state → HasCodes (startState fork message state)) ∧
      (HasPreCodes state → HasPreCodes (startState fork message state)) ∧
      (PendingCodesValid state → PendingCodesValid (startState fork message state)) := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact ⟨hasCodes_touchAccount _, hasPreCodes_touchAccount _,
        pendingCodesValid_touchAccount _⟩
    · exact ⟨fun h => h, fun h => h, fun h => h⟩
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact ⟨fun h => hasCodes_moveEther moved (start.1 h),
      fun h => hasPreCodes_moveEther moved (start.2.1 h),
      fun h => pendingCodesValid_moveEther moved (start.2.2 h)⟩

/-- The preparation of a creation keeps the code of each account available.

That holds for the accounts of the state and for those before the transaction. -/
theorem hasCodes_prepareCreation {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) :
    (HasCodes state → HasCodes prepared) ∧ (HasPreCodes state → HasPreCodes prepared) ∧
      (PendingCodesValid state → PendingCodesValid prepared) := by
  have marked : (HasCodes state →
      HasCodes ((state.destroyStorage address).markAccountCreated address)) ∧
      (HasPreCodes state →
        HasPreCodes ((state.destroyStorage address).markAccountCreated address)) ∧
      (PendingCodesValid state →
        PendingCodesValid ((state.destroyStorage address).markAccountCreated address)) :=
    ⟨hasCodes_of_getCode (fun _ => rfl) fun _ => .inl rfl,
      hasPreCodes_of_getCode (fun _ => rfl) rfl, fun h => h⟩
  rcases prepareCreation_eq_ok h with ⟨-, hn⟩ | ⟨-, rfl⟩
  · exact ⟨fun h => hasCodes_incrementNonce hn (marked.1 h),
      fun h => hasPreCodes_modifyState hn (marked.2.1 h),
      fun h => pendingCodesValid_modifyState hn (marked.2.2 h)⟩
  · exact marked

omit [GasMeter Meter] in
/-- A rollback to a snapshot on the same block state keeps it, and keeps the snapshot's codes.

The frame must keep the codes of the snapshot too. -/
private theorem hasCodes_rollback {snapshot after : TransactionState} {evm : Evm fork Meter}
    (h : after = evm.state.restoreTxState snapshot ∨ after = evm.state)
    (kept : CodesKept fork snapshot evm.state) : CodesKept fork snapshot after := by
  rcases h with rfl | rfl
  -- A rollback goes back to a snapshot with the same block, which held its codes.
  · exact codesKept_of kept.1 (hasCodes_restoreTxState kept.1)
      (hasPreCodes_restoreTxState kept.1) (pendingCodesValid_restoreTxState kept.1)
  · exact kept

/-- Every successful call and creation keeps the code of each account available.

Pending code hashes must be valid.

That holds for the accounts of the state and for those before the transaction, at every fork.

Valid pending code hashes stay valid.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_hasCodes [LawfulGasMeter Meter]
    -- The gas of the message, at any fork.
    (n : Nat) :
    -- The first part covers every call, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The call succeeds and ends with `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The end state keeps the block, the codes of the accounts and valid pending code hashes.
        CodesKept fork state ended.val.state) ∧
    -- The second part covers every creation, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The creation succeeds and ends with `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The end state keeps the block, the codes of the accounts and valid pending code hashes.
        CodesKept fork state ended.val.state) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  --
  -- Every step keeps the code of each account available, and so does a run of a frame.
  (stepRules_hasCodes (fork := fork) (Meter := Meter)).processMessage_of_approve
    codesKept_approveStep
    (M := fun _ state _ _ ended => CodesKept fork state ended.state)
    (fun {message state _ _ _ _ ended} hentry hrun => by
      obtain ⟨codes, preCodes, valid⟩ := hasCodes_entered hentry
      have entered : CodesKept fork state _ :=
        (codesKept_of (blockState_entered hentry) codes preCodes valid).trans hrun
      refine hasCodes_rollback ?_ entered
      rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
      · exact .inl rfl
      · exact .inr rfl)
    (fun {message state _ _ _ _ _} hp hm hd => by
      obtain ⟨codes, preCodes, valid⟩ := hasCodes_prepareCreation hp
      have ran : CodesKept fork state _ :=
        (codesKept_of (blockState_prepareCreation hp) codes preCodes valid).trans hm
      rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, hpending, hs⟩
      · exact hasCodes_rollback (.inl hs) ran
      · exact hasCodes_rollback (.inr hs) ran
      -- A creation stores its code under the hash that the account receives.
      · exact ran.trans (codesKept_of (TransactionState.blockState_setCode hs) (hasCodes_setCode hs)
          (hasPreCodes_setCode hs) (pendingCodesValid_setCode hs))
      -- An indicator that is pending is stored, and clearing it keeps the others valid.
      · rw [hs]
        obtain ⟨hf, hp⟩ := pendingIndicator_eq_some hpending
        exact ran.trans ⟨TransactionState.blockState_adoptCode _ _ _,
          fun codes valid => hasCodes_adoptCode codes ((valid hf) _ _ hp).2,
          hasPreCodes_adoptCode,
          fun valid => pendingCodesValid_clearPendingCode _ (pendingCodesValid_adoptCode valid)⟩)
    (fun h => h) n

/-- A successful call keeps the code of each account available.

From Hegotá, the pending code hashes must be valid. -/
theorem hasCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) (pending : .hegota ≤ fork → PendingCodesValid state) :
    HasCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).1 message state substate meter held rfl ended h).2.1
    available pending

/-- A successful call keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).1 message state substate meter held rfl ended h).2.2.1
    available

/-- A successful call keeps the pending code hashes valid. -/
theorem pendingCodesValid_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (valid : PendingCodesValid state) : PendingCodesValid ended.val.state :=
  ((processMessage_hasCodes message.gas).1 message state substate meter held rfl ended h).2.2.2
    valid

/-- A successful creation keeps the code of each account available.

From Hegotá, the pending code hashes must be valid. -/
theorem hasCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasCodes state) (pending : .hegota ≤ fork → PendingCodesValid state) :
    HasCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).2 message state substate meter held rfl ended h).2.1
    available pending

/-- A successful creation keeps the pending code hashes valid. -/
theorem pendingCodesValid_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (valid : PendingCodesValid state) : PendingCodesValid ended.val.state :=
  ((processMessage_hasCodes message.gas).2 message state substate meter held rfl ended h).2.2.2
    valid

/-- A successful creation keeps the code of each account before the transaction available. -/
theorem hasPreCodes_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (available : HasPreCodes state) : HasPreCodes ended.val.state :=
  ((processMessage_hasCodes message.gas).2 message state substate meter held rfl ended h).2.2.1
    available

end EthLib.Execution.Evm
