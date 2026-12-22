module

public import EthLib.Execution.Proofs.Evm.Call.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.StorageAway
public import EthLib.Execution.Proofs.State.EmptyStorage

/-!
# Proofs: from Paris, no call or creation leaves storage at an empty or absent account

SSTORE writes the storage of the account of its frame, which holds a nonce or code when settled.

Every other write keeps each storage, or deletes an empty account together with its storage.

Source: [EIP-7523][eip7523], which allows no empty account from Paris.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (MAX_NONCE TransactionState)
open EthLib.Execution.State.TransactionState (EmptyAt EmptyAccountsHoldNoStorage
  emptyAccountsHoldNoStorage_modifyState emptyAccountsHoldNoStorage_moveEther
  emptyAccountsHoldNoStorage_restoreTxState emptyAccountsHoldNoStorage_setCode)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The writes of a step -/

/-- From Paris, a settled address holds no empty account. -/
theorem Settled.not_emptyAt {tx : TransactionState} {address : Address}
    (h : Settled fork tx address) (hfork : .paris ≤ fork) : ¬EmptyAt address tx :=
  fun e => (h.getAccount hfork).elim (· e.1) (· e.2.1)

/-- From Paris, the transfer of SELFDESTRUCT keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address} (hfork : .paris ≤ fork)
    (empty : tx.EmptyAccountsHoldNoStorage)
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    tx'.EmptyAccountsHoldNoStorage := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact emptyAccountsHoldNoStorage_modifyState hfork
      (emptyAccountsHoldNoStorage_moveEther hfork empty h1) h
  · exact emptyAccountsHoldNoStorage_moveEther hfork empty h1
  · exact emptyAccountsHoldNoStorage_modifyState hfork
      (emptyAccountsHoldNoStorage_modifyState hfork empty h1) h

/-- From Paris, the preparation of a creation keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_prepareCreation {tx tx' : TransactionState}
    {target : Address} (hfork : .paris ≤ fork) (empty : tx.EmptyAccountsHoldNoStorage)
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount target).nonce ≠ MAX_NONCE)
    (h : prepareCreation fork tx target = .ok tx') : tx'.EmptyAccountsHoldNoStorage := by
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  intro address hempty key
  by_cases ht : address = target
  · -- The preparation gives the new account a nonce, so it is not empty.
    subst ht
    exact absurd hempty (Settled.not_emptyAt
      (settled_of_getAccount (.inl (nonce_ne_zero_prepareCreation guard h hsd))) hfork)
  · -- The preparation wipes the storage of the new account only, so the others read as before.
    have away := sameOutside_prepareCreation h
    have k := TransactionState.KeptOrWipedEmpty.of_sameOutside (address := address) away
      (by simpa using ht)
    rw [(away address (by simpa using ht)).2.1 key]
    exact empty address (k.2 hempty) key

/-- A step keeps the settled accounts, and no storage at an empty account from a settled frame. -/
private def KeepsEmpty (fork : Fork) (a b : Evm fork Meter) : Prop :=
  -- The settled accounts, the message and the code are kept.
  (SettledLe fork a.state b.state ∧ b.message = a.message ∧ b.code = a.code) ∧
    -- No empty account holds storage in the second frame, if so in the first at a settled address.
    (a.state.EmptyAccountsHoldNoStorage → Settled fork a.state a.message.currentTarget →
      b.state.EmptyAccountsHoldNoStorage)

/-- From Paris, each write of a step keeps the relation above. -/
private theorem stepRules_keepsEmpty (hfork : .paris ≤ fork) :
    StepRules fork (KeepsEmpty (Meter := Meter) fork) where
  trans hab hbc := by
    refine ⟨⟨hab.1.1.trans hbc.1.1, hbc.1.2.1.trans hab.1.2.1, hbc.1.2.2.trans hab.1.2.2⟩,
      fun empty hs => hbc.2 (hab.2 empty hs) ?_⟩
    rw [hab.1.2.1]
    exact hab.1.1 _ hs
  static h := ⟨⟨stepRules_settledLe.static h, h.message, h.code⟩,
    fun empty _ => empty.of_sameOutside h.state⟩
  sstore evm key value state h _ := by
    refine ⟨⟨settledLe_setStorage h, rfl, rfl⟩, fun empty hs address hempty other => ?_⟩
    -- SSTORE writes at the address of the frame, which is settled, so not empty.
    change EmptyAt address state at hempty
    have hempty' : EmptyAt address evm.state := by
      unfold EmptyAt TransactionState.getAccount at hempty ⊢
      rwa [TransactionState.getAccountOptional_setStorage h] at hempty
    have hne : address ≠ evm.message.currentTarget := by
      rintro rfl
      exact Settled.not_emptyAt hs hfork hempty'
    change state.getStorage address other = 0
    rw [TransactionState.getStorage_setStorage_of_ne h (.inl hne)]
    exact empty address hempty' other
  tstore _ _ _ := ⟨⟨SettledLe.of_getAccountOptional fun _ => rfl, rfl, rfl⟩,
    fun empty _ => empty⟩
  vouch _ _ _ := ⟨⟨SettledLe.of_getAccountOptional fun _ => rfl, rfl, rfl⟩,
    fun empty _ => empty⟩
  log _ hs _ hm hc := ⟨⟨by rw [hs]; exact SettledLe.refl _, hm, hc⟩, fun empty _ => by
    rw [hs]
    exact empty⟩
  selfdestruct _ _ h := ⟨⟨settledLe_finishSelfdestruct h, message_finishSelfdestruct h,
    code_finishSelfdestruct h⟩, fun empty _ => by
      obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
      exact emptyAccountsHoldNoStorage_selfdestructTransfer hfork empty run.stateOk⟩
  incrementNonce _ _ hn h := ⟨⟨settledLe_incrementNonce hn h, rfl, rfl⟩,
    fun empty _ => emptyAccountsHoldNoStorage_modifyState hfork empty h⟩
  -- SETSELFDELEGATE stores a code and a pending hash, and keeps every account and storage.
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨⟨SettledLe.of_getAccountOptional fun _ => rfl, rfl, rfl⟩,
      fun empty _ => empty.of_keptOrWipedEmpty fun _ => .refl _ _⟩
  incorporate h := by
    refine ⟨⟨?_, message_incorporateChild _ _, code_incorporateChild _ _⟩, ?_⟩
    · rw [state_incorporateChild]
      exact h.1.1
    · rw [state_incorporateChild]
      exact h.2

/-- From Paris, APPROVE keeps the relation above: it raises a nonce and sets a balance. -/
private theorem keepsEmpty_approveStep (hfork : .paris ≤ fork) {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsEmpty fork evm after :=
  ⟨⟨settledLe_approveStep h, (approveStep_eq_ok h).2.1, (approveStep_eq_ok h).2.2.1⟩,
    fun empty _ => rel_approveStep_guarded
      (P := fun a b : TransactionState =>
        a.EmptyAccountsHoldNoStorage → b.EmptyAccountsHoldNoStorage)
      (fun _ => id) (fun hab hbc e => hbc (hab e))
      (fun _ h e => emptyAccountsHoldNoStorage_modifyState hfork e h)
      (fun h e => emptyAccountsHoldNoStorage_modifyState hfork e h) h empty⟩

/-- A frame with no code takes no step that sends a message. -/
private theorem size_ne_zero_of_step_eq_child {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) : evm.code.size ≠ 0 := fun h0 => by
  rw [step_of_size_le (by omega)] at h
  cases h

/-! ## A step -/

/-- From Paris, a step in a frame at a settled address keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_step {evm after : Evm fork Meter} (hfork : .paris ≤ fork)
    (hosts : FrameHosts evm) (empty : evm.state.EmptyAccountsHoldNoStorage)
    (h : step fork evm = .ok (.next after)) : after.state.EmptyAccountsHoldNoStorage := by
  by_cases hsize : evm.code.size = 0
  · -- A frame with no code only stops.
    rw [step_of_size_le (by omega)] at h
    cases h
    exact empty
  · exact ((stepRules_keepsEmpty hfork).step_of_approve
      (fun _ ha => keepsEmpty_approveStep hfork ha) h).2 empty (hosts hsize)

/-- From Paris, a settled step that sends a message keeps empty accounts free of storage. -/
theorem emptyAccountsHoldNoStorage_step_child {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hfork : .paris ≤ fork) (hosts : FrameHosts evm)
    (empty : evm.state.EmptyAccountsHoldNoStorage)
    (h : step fork evm = .ok (.child caller message resume)) :
    caller.state.EmptyAccountsHoldNoStorage :=
  ((stepRules_keepsEmpty hfork).step_of_approve (fun _ ha => keepsEmpty_approveStep hfork ha)
    h).1.2 empty (hosts (size_ne_zero_of_step_eq_child h))

/-! ## Calls and creations -/

/-- An adoption of a code hash at an account with a nonce keeps empty accounts free of storage.

The clear of the pending code hash that follows keeps every account and storage. -/
private theorem emptyAccountsHoldNoStorage_adoptCode {tx : TransactionState} {target : Address}
    {codeHash : Base.Hash32} (empty : tx.EmptyAccountsHoldNoStorage)
    (nonce : (tx.getAccount target).nonce ≠ 0) :
    ((tx.adoptCode target codeHash).clearPendingCode target).EmptyAccountsHoldNoStorage := by
  refine empty.of_keptOrWipedEmpty fun address => ?_
  refine TransactionState.KeptOrWipedEmpty.trans ?_
    (.of_eq (TransactionState.getAccount_clearPendingCode _ _ _) fun _ => rfl)
  refine ⟨.inl (TransactionState.getStorage_adoptCode tx target codeHash address), fun e => ?_⟩
  by_cases same : address = target
  · -- The adopted account keeps its nonce, which is not 0, so it is not empty.
    subst same
    refine absurd ?_ nonce
    rw [← e.1]
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional address <;> rfl
  · -- Every other account stays.
    unfold EmptyAt TransactionState.getAccount at e ⊢
    rwa [TransactionState.getAccountOptional_adoptCode_of_ne tx codeHash same] at e

/-- What a step keeps, and no storage at empty accounts when its frame is at a settled address. -/
private def FrameKeepsEmpty (a b : Evm fork Meter) : Prop :=
  (SettledStep a b ∧ b.message = a.message ∧ b.code = a.code) ∧
    (a.state.EmptyAccountsHoldNoStorage → FrameHosts a → b.state.EmptyAccountsHoldNoStorage)

/-- What a call keeps, and no storage at empty accounts when its code runs at a settled address. -/
private def CallKeepsEmpty (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  CallSettled message state substate meter ended ∧
    (Hosts fork message state → state.EmptyAccountsHoldNoStorage →
      ended.state.EmptyAccountsHoldNoStorage)

/-- What a creation keeps, with no storage at an empty account. -/
private def CreateKeepsEmpty (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  CreateSettled message state substate meter ended ∧
    (state.EmptyAccountsHoldNoStorage → ended.state.EmptyAccountsHoldNoStorage)

/-- By induction on gas, from Paris, calls and creations keep empty accounts free of storage. -/
private theorem processMessage_emptyStorage_induction [LawfulGasMeter Meter]
    -- The fork is Paris or later, and `n` is the gas of the message.
    (hfork : .paris ≤ fork) (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`, which satisfies the relation of calls above.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallKeepsEmpty message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`, which satisfies the relation of creations above.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        CreateKeepsEmpty message state substate meter ended.val) := by
  have T := (stepRules_settledStep (fork := fork) (Meter := Meter)).and stepRules_messageCode
  refine processMessage_rel_guarded_byKind (R := FrameKeepsEmpty) (Inv := fun _ => True)
    (Mcall := CallKeepsEmpty) (Mcreate := CreateKeepsEmpty)
    (fun evm => ⟨T.refl evm, fun empty _ => empty⟩)
    (fun hab hbc => ⟨T.trans hab.1 hbc.1, fun empty hosts => hbc.2 (hab.2 empty hosts)
      (hosts.of_rel ⟨hab.1.1.1.1, hab.1.2.1, hab.1.2.2⟩)⟩)
    (fun _ _ => trivial)
    (fun evm error _ => ⟨T.static (staticStep_exceptionalHalt evm error),
      fun empty _ => empty.of_sameOutside (staticStep_exceptionalHalt evm error).state⟩)
    ?_
    (fun _ _ => ⟨T.sameContext ⟨rfl, rfl, rfl, rfl⟩, fun empty _ => empty⟩)
    (fun h _ => ⟨T.static (staticStep_runPrecompile h),
      fun empty _ => empty.of_sameOutside (staticStep_runPrecompile h).state⟩) ?_ ?_ n
  · intro evm result _ h
    have r := T.step_of_approve (fun _ ha => ⟨⟨⟨settledLe_approveStep ha, nonceLe_approveStep ha⟩,
      blockState_approveStep ha⟩, (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h
    cases result with
    | next after =>
      exact ⟨r, fun empty hosts => emptyAccountsHoldNoStorage_step hfork hosts empty h⟩
    | child caller message resume =>
      refine ⟨⟨r.1, fun empty hosts =>
        emptyAccountsHoldNoStorage_step_child hfork hosts empty h⟩,
        fun child after hres hc => ?_⟩
      have same := sameContext_of_step_eq_child h hres
      -- The child keeps what a creation keeps, and empty accounts free of storage if settled.
      have hk : CreateSettled message caller.state caller.substate.child
          (GasMeter.start message.gas message.reservoir) child ∧
          (FrameHosts evm → caller.state.EmptyAccountsHoldNoStorage →
            child.state.EmptyAccountsHoldNoStorage) := by
        unfold ChildRelByKind ChildRel at hc
        split at hc
        · rename_i ht
          exact ⟨hc.1.1, fun hosts empty =>
            hc.2 (step_eq_child_hosts hosts h (by simp [ht])) empty⟩
        · exact ⟨hc.1, fun _ empty => hc.2 empty⟩
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, fun empty hosts => ?_⟩
      · rw [same.state, state_incorporateChild]
        exact r.1.1.1.1.trans hk.1.1.1
      · rw [same.state, state_incorporateChild]
        exact r.1.1.1.2.trans hk.1.1.2
      · rw [same.state, state_incorporateChild]
        exact hk.1.2.trans r.1.1.2
      · rw [same.message, message_incorporateChild]
        exact r.1.2.1
      · rw [same.code, code_incorporateChild]
        exact r.1.2.2
      · rw [same.state, state_incorporateChild]
        exact hk.2 hosts (emptyAccountsHoldNoStorage_step_child hfork hosts empty h)
  · intro message state entry substate entrySubstate meter ended hentered hrun
    obtain ⟨⟨hsettled, hm, -⟩, hkeep⟩ := hrun trivial
    have hcall := callSettled_rollbackOnError hentered hsettled hm
    refine ⟨hcall, fun hosts empty => ?_⟩
    obtain ⟨⟨hs0, -⟩, hp0⟩ := settledLe_entered hentered
    have hblock : ended.state.blockState = state.blockState := hsettled.2.trans hp0
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · -- A failed frame rolls back to the state before the call.
      exact emptyAccountsHoldNoStorage_restoreTxState hblock empty
    -- From Paris, the frame starts from the state, after the move of its value if any.
    have hstart : startState fork message state = state := by
      rcases startState_cases message state with ⟨hlt, -⟩ | ⟨-, h⟩
      · exact absurd hfork (Nat.not_le_of_lt hlt)
      · exact h
    have hentry : entry.EmptyAccountsHoldNoStorage := by
      rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hmove, -⟩
      · rw [hstart]
        exact empty
      · rw [hstart] at hmove
        exact emptyAccountsHoldNoStorage_moveEther hfork empty hmove
    exact hkeep hentry fun hsize => hs0 _ (hosts hsize)
  · intro message state prepared substate meter evm after guard hprep hmcall hdep
    refine ⟨createSettled_depositCode guard hprep hmcall.1 hdep, fun empty => ?_⟩
    obtain ⟨⟨⟨⟨-, raised⟩, hp⟩, hmsg⟩, hkeep⟩ := hmcall
    have hblock : evm.state.blockState = state.blockState :=
      hp.trans (blockState_prepareCreation hprep)
    -- The init code runs at the new account, which has a nonce.
    have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
    have hevm : evm.state.EmptyAccountsHoldNoStorage :=
      hkeep (fun _ => settled_of_getAccount (.inl (nonce_ne_zero_prepareCreation guard hprep hsd)))
        (emptyAccountsHoldNoStorage_prepareCreation hfork empty guard hprep)
    rcases (depositCode_cases hdep).2.2 with hst | hst | hst | ⟨codeHash, -, hst⟩
    · rw [hst]
      exact emptyAccountsHoldNoStorage_restoreTxState hblock empty
    · rw [hst]
      exact hevm
    · exact emptyAccountsHoldNoStorage_setCode hfork hevm hst
    · -- From Hegotá, a pending indicator goes to the new account, which keeps its nonce.
      rw [hst]
      refine emptyAccountsHoldNoStorage_adoptCode hevm fun h0 => ?_
      apply nonce_ne_zero_prepareCreation guard hprep hsd
      have le := raised message.currentTarget
      rw [hmsg] at h0
      rw [h0] at le
      exact UInt64.le_antisymm le UInt64.zero_le

/-- From Paris, a call whose code runs at a settled address keeps empty accounts free of storage. -/
theorem emptyAccountsHoldNoStorage_processMessage [LawfulGasMeter Meter]
    -- The message, its state and substate, and a meter.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- If the message has code, it runs at an address that is settled in `state`.
    (hosts : Hosts fork message state)
    -- No empty or absent account holds a word of storage other than 0 in `state`.
    (empty : state.EmptyAccountsHoldNoStorage)
    -- The call returns the frame `ended`, whether it succeeds or fails.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    ended.val.state.EmptyAccountsHoldNoStorage :=
  ((processMessage_emptyStorage_induction hfork message.gas).1 message state substate meter held
    rfl ended h).2 hosts empty

/-- From Paris, a creation keeps every empty or absent account free of storage. -/
theorem emptyAccountsHoldNoStorage_processCreateMessage [LawfulGasMeter Meter]
    -- The message, its state and substate, and a meter.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 in `state`.
    (empty : state.EmptyAccountsHoldNoStorage)
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation returns the frame `ended`, whether it succeeds or fails.
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    ended.val.state.EmptyAccountsHoldNoStorage :=
  ((processMessage_emptyStorage_induction hfork message.gas).2 message state substate meter held
    rfl ended h guard).2 empty

end EthLib.Execution.Evm
