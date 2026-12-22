module

public import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: from Cancun, a message marks for deletion only accounts created in its transaction

From Cancun, SELFDESTRUCT marks its account for deletion only when its transaction created it.

[EIP-6780][e6780] sets this rule.

Take a call or creation that returns a frame, with or without an error.

Each account that frame marks for deletion was marked before the message started.

Otherwise the transaction has created it by the end of the message.

The deletions at the end of a transaction are not part of a message, so they are not covered here.

From Hegotá, a message marks no new account for deletion, by [EIP-4758][e4758].

[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
[e4758]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-4758.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The relation -/

/-- Every account created in the first state is created in the second. -/
def CreatedLe (tx tx' : TransactionState) : Prop :=
  ∀ address ∈ tx.createdAccounts, address ∈ tx'.createdAccounts

/-- From `evm` to `after`, the created accounts only grow.

Each account that `after` marks for deletion was marked by `evm`.

Otherwise it is among the created accounts of `after`. -/
def DeletesCreated (evm after : Evm fork Meter) : Prop :=
  CreatedLe evm.state after.state ∧
    ∀ address ∈ after.substate.accountsToDelete,
      address ∈ evm.substate.accountsToDelete ∨ address ∈ after.state.createdAccounts

omit [GasMeter Meter] in
/-- Two related steps make one. -/
theorem DeletesCreated.trans {a b c : Evm fork Meter} (hab : DeletesCreated a b)
    (hbc : DeletesCreated b c) : DeletesCreated a c :=
  ⟨fun x h => hbc.1 x (hab.1 x h), fun x h => (hbc.2 x h).elim
    (fun hb => (hab.2 x hb).elim .inl fun hc => .inr (hbc.1 x hc)) .inr⟩

omit [GasMeter Meter] in
/-- A step that keeps the created accounts and the accounts to delete keeps the relation. -/
theorem DeletesCreated.of_eq {a b : Evm fork Meter}
    (created : b.state.createdAccounts = a.state.createdAccounts)
    (toDelete : b.substate.accountsToDelete = a.substate.accountsToDelete) :
    DeletesCreated a b :=
  ⟨fun _ h => created ▸ h, fun _ h => .inl (toDelete ▸ h)⟩

omit [GasMeter Meter] in
/-- A static step keeps the relation. -/
theorem DeletesCreated.of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) :
    DeletesCreated a b :=
  of_eq h.created h.toDelete

/-! ## The writes of the state -/

/-- A successful move of the balance of SELFDESTRUCT keeps the created accounts. -/
theorem createdAccounts_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.createdAccounts = tx.createdAccounts := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (TransactionState.createdAccounts_modifyState h).trans
      (TransactionState.createdAccounts_moveEther h1)
  · exact TransactionState.createdAccounts_moveEther h1
  · exact (TransactionState.createdAccounts_modifyState h).trans
      (TransactionState.createdAccounts_modifyState h1)

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the created accounts. -/
theorem createdAccounts_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    after.state.createdAccounts = evm.state.createdAccounts := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact createdAccounts_selfdestructTransfer run.stateOk

/-! ## The frames that keep the relation -/

/-- Taking in a child that is related to the caller keeps the relation from the caller.

A child that succeeds passes its accounts to delete, and one that fails passes none. -/
theorem deletesCreated_incorporateChild {caller child : Evm fork Meter}
    (h : DeletesCreated caller child) :
    DeletesCreated caller (incorporateChild fork caller child) := by
  rw [DeletesCreated, state_incorporateChild]
  refine ⟨h.1, fun x hx => ?_⟩
  -- The caller keeps its own accounts to delete, whether or not the child fails.
  rcases mem_accountsToDelete_incorporateChild.mp hx with hx | ⟨-, hx⟩
  · exact .inl hx
  · exact h.2 x hx

omit [GasMeter Meter] in
/-- From Cancun, the end of a successful SELFDESTRUCT keeps the relation.

It marks for deletion only an account created in the transaction. -/
theorem deletesCreated_finishSelfdestruct (hfork : .dencun ≤ fork) {beneficiary : Address}
    {refund : Nat} {evm after : Evm fork Meter}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    DeletesCreated evm after := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have hc := createdAccounts_selfdestructTransfer run.stateOk
  refine ⟨fun x hx => hc ▸ hx, fun x hx => ?_⟩
  dsimp only at hx ⊢
  split at hx
  · rename_i hd
    rcases Std.ExtTreeSet.mem_insert.mp hx with heq | hx
    · cases Std.LawfulEqCmp.eq_of_compare heq
      exact .inr (hd.resolve_left (Nat.not_lt.mpr hfork)).2
    · exact .inl hx
  · exact .inl hx

/-- A successful APPROVE keeps the created accounts. -/
theorem createdAccounts_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) :
    after.state.createdAccounts = evm.state.createdAccounts :=
  rel_approveStep (P := fun a b => b.createdAccounts = a.createdAccounts) (fun _ => rfl)
    (fun hab hbc => hbc.trans hab) (fun h => TransactionState.createdAccounts_modifyState h)
    (fun h => TransactionState.createdAccounts_modifyState h) h

/-- A successful APPROVE keeps the created accounts and the accounts to delete. -/
theorem deletesCreated_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : DeletesCreated evm after :=
  .of_eq (createdAccounts_approveStep h) (by rw [(approveStep_writes h).1])

/-! ## A step -/

/-- From Cancun, each write of a step keeps the relation. -/
theorem stepRules_deletesCreated (hfork : .dencun ≤ fork) :
    StepRules fork (DeletesCreated (fork := fork) (Meter := Meter)) where
  trans := DeletesCreated.trans
  static := .of_staticStep
  sstore _ _ _ _ h _ := .of_eq (TransactionState.createdAccounts_setStorage h) rfl
  tstore _ _ _ := .of_eq rfl rfl
  vouch _ _ _ := .of_eq rfl rfl
  log _ hs hsub _ _ := .of_eq (by rw [hs]) (by rw [hsub])
  selfdestruct _ _ h := deletesCreated_finishSelfdestruct hfork h
  incrementNonce _ _ _ h := .of_eq (TransactionState.createdAccounts_modifyState h) rfl
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact .of_eq rfl rfl
  incorporate h := deletesCreated_incorporateChild h

/-- From Cancun, every successful step of every frame keeps the relation.

A message that the step sends must end in a frame related to its caller. -/
theorem deletesCreated_step (hfork : .dencun ≤ fork) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    result.Keeps DeletesCreated (fun caller _ child => DeletesCreated caller child) evm :=
  (stepRules_deletesCreated hfork).step_of_approve (fun _ => deletesCreated_approveStep) h

/-! ## Messages -/

/-- A successful preparation of a creation keeps every created account. -/
theorem createdLe_prepareCreation {tx tx' : TransactionState} {address : Address}
    (h : prepareCreation fork tx address = .ok tx') : CreatedLe tx tx' := by
  -- A creation adds its address.
  have h0 : CreatedLe tx ((tx.destroyStorage address).markAccountCreated address) :=
    fun _ hx => Std.ExtTreeSet.mem_insert.mpr (.inr hx)
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · intro x hx
    rw [TransactionState.createdAccounts_modifyState h]
    exact h0 x hx
  · exact h0

/-- The state that a message starts its frame from has the created accounts of the state before. -/
theorem createdAccounts_startState (message : Message fork) (state : TransactionState) :
    (startState fork message state).createdAccounts = state.createdAccounts := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact TransactionState.createdAccounts_touchAccount _ _

/-- The state that a message enters has the created accounts of the state it is sent from. -/
theorem createdAccounts_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    entry.createdAccounts = state.createdAccounts := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact createdAccounts_startState _ _
  · exact (TransactionState.createdAccounts_moveEther moved).trans (createdAccounts_startState _ _)

/-- A rollback keeps the created accounts and the substate of the frame. -/
theorem createdAccounts_rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) :
    (rollbackOnError snapshot evm).state.createdAccounts = evm.state.createdAccounts ∧
      (rollbackOnError snapshot evm).substate = evm.substate := by
  unfold rollbackOnError
  split <;> exact ⟨rfl, rfl⟩

/-- A deposit of code keeps the message of the frame. -/
theorem message_depositCode {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) : after.message = evm.message := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rcases depositIndicator_eq _ evm _ with ⟨_, -, he⟩ | ⟨-, _, -, he⟩
    all_goals rw [he]
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rfl
  split at h
  · cases h
    split <;> rfl
  split at h
  · cases h
    rfl
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- A successful deposit of code keeps the created accounts and the substate of the frame. -/
theorem createdAccounts_depositCode {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) :
    after.state.createdAccounts = evm.state.createdAccounts ∧ after.substate = evm.substate := by
  obtain ⟨hsub, -, hstate⟩ := depositCode_cases h
  refine ⟨?_, hsub⟩
  rcases hstate with hs | hs | hs | ⟨codeHash, hpending, hs⟩
  · rw [hs]
    rfl
  · rw [hs]
  · exact TransactionState.createdAccounts_setCode hs
  · rw [hs]
    exact TransactionState.createdAccounts_adoptCode _ _ _

/-- From Cancun, every call and creation that returns a frame keeps the created accounts.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem deletesCreated_processMessage_induction [LawfulGasMeter Meter]
    -- The fork is Cancun or later.
    (hfork : .dencun ≤ fork)
    -- The gas of the message.
    (n : Nat) :
    -- A call with gas `n` that returns a frame is considered.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Every account that the transaction created at the start stays created.
        CreatedLe state ended.val.state ∧
          -- Each account marked for deletion at the end is in one of the two cases below.
          ∀ address ∈ ended.val.substate.accountsToDelete,
            -- It was marked for deletion at the start.
            address ∈ substate.accountsToDelete ∨
              -- Or the transaction has created it by the end of the message.
              address ∈ ended.val.state.createdAccounts) ∧
    -- A creation with gas `n` that returns a frame is considered.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreatedLe state ended.val.state ∧
          ∀ address ∈ ended.val.substate.accountsToDelete,
            address ∈ substate.accountsToDelete ∨
              address ∈ ended.val.state.createdAccounts) :=
  (stepRules_deletesCreated hfork).processMessage_of_approve deletesCreated_approveStep
    (M := fun _ state substate _ ended => CreatedLe state ended.state ∧
      ∀ address ∈ ended.substate.accountsToDelete,
        address ∈ substate.accountsToDelete ∨ address ∈ ended.state.createdAccounts)
    (fun {message state state1 substate substate1 _ ended} hentry hd => by
      have h12 : state1.createdAccounts = state.createdAccounts ∧
          substate1.accountsToDelete = substate.accountsToDelete := by
        refine ⟨createdAccounts_entered hentry, ?_⟩
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
      -- A rollback keeps the created accounts.
      --
      -- So an account counts as created here even when the frame that created it failed.
      obtain ⟨hc, hs⟩ := createdAccounts_rollbackOnError state ended
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [hc]
        exact hd.1 x (h12.1 ▸ hx)
      · rw [hs] at hx
        rw [hc]
        exact (hd.2 x hx).imp_left fun hx => h12.2 ▸ hx)
    (fun hp hm hd => by
      obtain ⟨hc, hs⟩ := createdAccounts_depositCode hd
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [hc]
        exact hm.1 x (createdLe_prepareCreation hp x hx)
      · rw [hs] at hx
        rw [hc]
        exact hm.2 x hx)
    (fun h => h) n

/-- From Cancun, every call that returns a frame keeps the created accounts of its start.

Each account it marks for deletion was marked before it started.

Otherwise the transaction has created it by the end of the call.

That holds whether or not the call ends with an error. -/
theorem deletesCreated_processMessage [LawfulGasMeter Meter] (hfork : .dencun ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    CreatedLe state ended.val.state ∧
      ∀ address ∈ ended.val.substate.accountsToDelete,
        address ∈ substate.accountsToDelete ∨ address ∈ ended.val.state.createdAccounts :=
  (deletesCreated_processMessage_induction hfork message.gas).1 message state substate meter held
    rfl ended h

/-- From Cancun, every creation that returns a frame keeps the created accounts of its start.

Each account it marks for deletion was marked before it started.

Otherwise the transaction has created it by the end of the creation.

That holds whether or not the creation ends with an error. -/
theorem deletesCreated_processCreateMessage [LawfulGasMeter Meter] (hfork : .dencun ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    CreatedLe state ended.val.state ∧
      ∀ address ∈ ended.val.substate.accountsToDelete,
        address ∈ substate.accountsToDelete ∨ address ∈ ended.val.state.createdAccounts :=
  (deletesCreated_processMessage_induction hfork message.gas).2 message state substate meter held
    rfl ended h

/-- From Cancun, a call that starts with no account to delete marks only created accounts.

That holds whether or not the call ends with an error. -/
theorem mem_createdAccounts_of_processMessage [LawfulGasMeter Meter] (hfork : .dencun ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (empty : ∀ address, address ∉ substate.accountsToDelete) :
    ∀ address ∈ ended.val.substate.accountsToDelete, address ∈ ended.val.state.createdAccounts :=
  fun address mem => ((deletesCreated_processMessage hfork h).2 address mem).resolve_left
    (empty address)

/-! ## From Hegotá -/

/-- Each account marked for deletion after a step was already marked before it. -/
def NoNewMarks (evm after : Evm fork Meter) : Prop :=
  ∀ address ∈ after.substate.accountsToDelete, address ∈ evm.substate.accountsToDelete

/-- From Hegotá, each write of a step marks no new account for deletion. -/
theorem stepRules_noNewMarks (hfork : .hegota ≤ fork) :
    StepRules fork (NoNewMarks (fork := fork) (Meter := Meter)) where
  trans hab hbc x hx := hab x (hbc x hx)
  static h x hx := h.toDelete ▸ hx
  sstore _ _ _ _ _ _ x hx := hx
  tstore _ _ _ x hx := hx
  vouch _ _ _ x hx := hx
  log _ _ hsub _ _ x hx := by rw [hsub] at hx; exact hx
  selfdestruct _ _ h x hx := (finishSelfdestruct_keeps_of_hegota hfork h) ▸ hx
  incrementNonce _ _ _ _ x hx := hx
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact fun x hx => hx
  incorporate h x hx := by
    rcases mem_accountsToDelete_incorporateChild.mp hx with hx | ⟨-, hx⟩
    · exact hx
    · exact h x hx

/-- From Hegotá, a call or a creation that returns a frame marks no new deletion. -/
theorem noNewMarks_processMessage_induction [LawfulGasMeter Meter]
    -- From Hegotá, SENDALL replaces SELFDESTRUCT.
    (hfork : .hegota ≤ fork)
    -- The induction is on the gas of the message.
    (n : Nat) :
    -- Take a call with that much gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns a frame.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Every address marked at its end was marked at its start.
        ∀ address ∈ ended.val.substate.accountsToDelete, address ∈ substate.accountsToDelete) ∧
    -- Take a creation with the same gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns a frame.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Each address marked after creation was already marked before it.
        ∀ address ∈ ended.val.substate.accountsToDelete, address ∈ substate.accountsToDelete) :=
  (stepRules_noNewMarks hfork).processMessage_of_approve
    (fun h x hx => by rwa [(approveStep_writes h).1] at hx)
    (M := fun _ _ substate _ ended =>
      ∀ address ∈ ended.substate.accountsToDelete, address ∈ substate.accountsToDelete)
    (fun {_ state _ substate substate1 _ ended} hentry hd x hx => by
      have h12 : substate1.accountsToDelete = substate.accountsToDelete := by
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
      rw [(createdAccounts_rollbackOnError state ended).2] at hx
      exact h12 ▸ hd x hx)
    (fun _ hm hd x hx => by
      rw [(createdAccounts_depositCode hd).2] at hx
      exact hm x hx)
    (fun h => h) n

/-- From Hegotá, a call that returns a frame marks no new account for deletion.

That holds whether or not the call ends with an error. -/
theorem noNewMarks_processMessage [LawfulGasMeter Meter] (hfork : .hegota ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    ∀ address ∈ ended.val.substate.accountsToDelete, address ∈ substate.accountsToDelete :=
  (noNewMarks_processMessage_induction hfork message.gas).1 message state substate meter held
    rfl ended h

/-- From Hegotá, a creation that returns a frame marks no new account for deletion.

That holds whether or not the creation ends with an error. -/
theorem noNewMarks_processCreateMessage [LawfulGasMeter Meter] (hfork : .hegota ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    ∀ address ∈ ended.val.substate.accountsToDelete, address ∈ substate.accountsToDelete :=
  (noNewMarks_processMessage_induction hfork message.gas).2 message state substate meter held
    rfl ended h

/-- From Hegotá, a call from a substate with no account to delete ends with none.

So the deletions at the end of a transaction delete nothing. -/
theorem not_mem_accountsToDelete_processMessage [LawfulGasMeter Meter] (hfork : .hegota ≤ fork)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (empty : ∀ address, address ∉ substate.accountsToDelete) :
    ∀ address, address ∉ ended.val.substate.accountsToDelete :=
  fun address mem => empty address (noNewMarks_processMessage hfork h address mem)

end EthLib.Execution.Evm
