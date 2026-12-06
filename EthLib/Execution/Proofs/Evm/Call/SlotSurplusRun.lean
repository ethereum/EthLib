module

public import EthLib.Execution.Proofs.Evm.Call.CreatesPlain
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusCalls
public import EthLib.Execution.Proofs.Evm.Call.StorageAt

/-!
# Proofs: from Glamsterdam, a call or a creation pays for the slots it counts

The counted slots are the fresh slots of the accounts with a nonce or code.

A call must run code only at an account with a nonce or code.

A creation must start at an address with no nonce or code, and each nested creation does.

In a frame transaction with no nonce keys, the sender must have a nonce or code, or no storage.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState (KeptOrWiped keptOrWiped_adoptCode
  keptOrWiped_incrementNonce keptOrWiped_setAccountBalance keptOrWiped_setCode
  keptOrWiped_setStorage)

variable {fork : Fork}

/-- The meter keeps its starting reservoir, its committed spill and its baseline. -/
private abbrev MeterKept (a b : StateGasMeter) : Prop :=
  b.grant = a.grant ∧ b.committed = a.committed ∧ b.baseline = a.baseline

/-- Each operation that a frame applies keeps the starting reservoir, the spill and the baseline.

Only a commit changes the baseline, and no frame applies one. -/
private theorem meterRules_kept : MeterRules MeterKept where
  refl _ := ⟨rfl, rfl, rfl⟩
  trans hab hbc := ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩
  charge {meter after amount} h := by
    simp only [GasMeter.charge, StateGasMeter.charge] at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
  chargeState {meter after amount} h := by
    simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
    split at h
    · cases h
      exact ⟨rfl, rfl, rfl⟩
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases h
  refill _ _ := ⟨rfl, rfl, rfl⟩
  exhaust _ := ⟨rfl, rfl, rfl⟩
  rollback _ := ⟨rfl, rfl, rfl⟩
  drain _ := ⟨rfl, rfl, rfl⟩
  credit _ _ _ := ⟨rfl, rfl, rfl⟩
  absorb _ _ succeeded := by
    cases succeeded <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The sender of a frame transaction -/

/-- The transaction is no frame transaction, or a frame transaction with no nonce keys. -/
def Keyless (txEnv : TransactionEnvironment fork) : Prop :=
  ∀ view, txEnv.frame = some view → view.env.tx.nonceKeys = []

/-- A transaction that is no frame transaction meets the condition on the sender. -/
theorem senderStorageReady_of_plain {txEnv : TransactionEnvironment fork}
    (plain : txEnv.frame = none) (state : TransactionState) : SenderStorageReady txEnv state :=
  fun _ hv => by rw [plain] at hv; cases hv

/-- A change that keeps each nonce or code keeps the condition on the sender.

With no nonce keys, it must keep or wipe the storage of each account it leaves with neither. -/
theorem SenderStorageReady.of_kept {txEnv : TransactionEnvironment fork}
    {tx tx' : TransactionState}
    (h : SenderStorageReady txEnv tx)
    (hk : ∀ address, HasNonceOrCode tx address → HasNonceOrCode tx' address)
    (hw : Keyless txEnv → ∀ address, HasNonceOrCode tx' address ∨ KeptOrWiped address tx tx') :
    SenderStorageReady txEnv tx' := by
  intro view hv hkey
  have hkl : Keyless txEnv := fun v hv' => by
    rw [hv] at hv'
    cases hv'
    exact hkey
  rcases hw hkl view.env.tx.sender with hc | hkw
  · exact .inl hc
  rcases h view hv hkey with hc | hz
  · exact .inl (hk _ hc)
  · refine .inr fun key => ?_
    rcases hkw with he | he
    · rw [he]
      exact hz key
    · rw [he]

/-- A rollback to a snapshot on the same block keeps the condition on the sender of the snapshot.
-/
private theorem SenderStorageReady.restoreTxState {txEnv : TransactionEnvironment fork}
    {tx snapshot : TransactionState} (h : SenderStorageReady txEnv snapshot)
    (hparent : tx.parent = snapshot.parent) :
    SenderStorageReady txEnv (tx.restoreTxState snapshot) := by
  intro view hv hkey
  have hacc : (tx.restoreTxState snapshot).getAccount view.env.tx.sender =
      snapshot.getAccount view.env.tx.sender := by
    simp only [TransactionState.getAccount,
      TransactionState.getAccountOptional_restoreTxState hparent]
  rw [HasNonceOrCode.congr hacc]
  simp only [TransactionState.getStorage_restoreTxState hparent]
  exact h view hv hkey

/-- A static step keeps the condition on the sender. -/
private theorem SenderStorageReady.of_static {txEnv : TransactionEnvironment fork}
    {a b : Evm fork StateGasMeter} (ha : SenderStorageReady txEnv a.state) (h : StaticStep a b) :
    SenderStorageReady txEnv b.state :=
  ha.of_kept (stepRules_keepsNonceOrCode.static h).2 fun _ _ =>
    .inr (.of_sameOutside h.state List.not_mem_nil)

/-- Two changes that each give an account a nonce or code, or keep or wipe its storage, do so too.

The second change must keep each nonce or code. -/
private theorem kept_trans {a b c : TransactionState} {address : Address}
    (hbc : KeepsNonceOrCode b c)
    (h1 : HasNonceOrCode b address ∨ KeptOrWiped address a b)
    (h2 : HasNonceOrCode c address ∨ KeptOrWiped address b c) :
    HasNonceOrCode c address ∨ KeptOrWiped address a c := by
  rcases h2 with h2 | h2
  · exact .inl h2
  rcases h1 with h1 | h1
  · exact .inl (hbc.2 _ h1)
  · exact .inr (h1.trans h2)

/-- A step keeps its message and each nonce or code.

It writes storage only at accounts that have a nonce or code after it.

It needs an account with a nonce or code, with no nonce keys. -/
private abbrev SenderStep (a b : Evm fork StateGasMeter) : Prop :=
  b.message = a.message ∧ KeepsNonceOrCode a.state b.state ∧
    (Keyless a.message.txEnv → HasNonceOrCode a.state a.message.currentTarget →
      ∀ address, HasNonceOrCode b.state address ∨ KeptOrWiped address a.state b.state)

/-- Each write of a step keeps the relation.

SSTORE writes the storage of the account of the frame, which keeps its nonce or code. -/
private theorem stepRules_senderStep : StepRules fork SenderStep where
  trans hab hbc := ⟨hbc.1.trans hab.1, hab.2.1.trans hbc.2.1, fun hkl hc address =>
    kept_trans hbc.2.1 (hab.2.2 hkl hc address)
      (hbc.2.2 (by rw [hab.1]; exact hkl) (by rw [hab.1]; exact hab.2.1.2 _ hc) address)⟩
  static h := ⟨h.message, stepRules_keepsNonceOrCode.static h, fun _ _ _ =>
    .inr (.of_sameOutside h.state List.not_mem_nil)⟩
  sstore evm key value state h hr :=
    ⟨rfl, stepRules_keepsNonceOrCode.sstore evm key value state h hr,
    fun _ hc address => by
      by_cases ha : address = evm.message.currentTarget
      · rw [ha]
        exact .inl ((stepRules_keepsNonceOrCode.sstore evm key value state h hr).2 _ hc)
      · exact .inr (keptOrWiped_setStorage h ha)⟩
  tstore evm address key value := ⟨rfl, stepRules_keepsNonceOrCode.tstore evm address key value,
    fun _ _ _ => .inr (.of_eq fun _ => rfl)⟩
  log log hs hsub hm hc := ⟨hm, stepRules_keepsNonceOrCode.log log hs hsub hm hc,
    fun _ _ _ => .inr (by rw [hs]; exact .refl _ _)⟩
  selfdestruct beneficiary refund h := ⟨message_finishSelfdestruct h,
    stepRules_keepsNonceOrCode.selfdestruct beneficiary refund h,
    fun _ _ _ => .inr (keptOrWiped_finishSelfdestruct h)⟩
  incrementNonce evm state hn h := ⟨rfl,
    stepRules_keepsNonceOrCode.incrementNonce evm state hn h,
    fun _ _ _ => .inr (keptOrWiped_incrementNonce h)⟩
  adoptCode hf evm source state hv hr h := ⟨rfl,
    stepRules_keepsNonceOrCode.adoptCode hf evm source state hv hr h,
    fun _ _ _ => .inr (keptOrWiped_adoptCode h)⟩
  incorporate h := ⟨message_incorporateChild _ _, by rw [state_incorporateChild]; exact h.2.1,
    by rw [state_incorporateChild]; exact h.2.2⟩

/-- APPROVE keeps the relation.

With no nonce keys, it raises the nonce of the sender and sets a balance, by EIP-8250. -/
private theorem senderStep_approveStep {evm after : Evm fork StateGasMeter}
    (h : approveStep evm = .ok after) : SenderStep evm after := by
  refine ⟨(approveStep_eq_ok h).2.1, keepsNonceOrCode_approveStep h, fun hkl _ address => .inr ?_⟩
  rcases approveStep_state h with hs | ⟨view, pool, scope, pool', st, hv, happ⟩
  · rw [hs]
    exact .refl _ _
  rcases attemptApproval_approved happ with hs | ⟨mid, target, value, hc, hb, -, -⟩
  · rw [hs]
    exact .refl _ _
  unfold FrameTransactions.consumeNonceSet at hc
  simp only [hkl view hv] at hc
  exact (keptOrWiped_incrementNonce hc).trans (keptOrWiped_setAccountBalance hb)

/-- APPROVE keeps each nonce or code, the block, the message, the code and the created accounts. -/
private theorem keepsPlain_approveStep {evm after : Evm fork StateGasMeter}
    (h : approveStep evm = .ok after) : KeepsPlain evm after :=
  ⟨⟨⟨keepsNonceOrCode_approveStep h, parent_approveStep h⟩, (approveStep_eq_ok h).2.1,
      (approveStep_eq_ok h).2.2.1⟩,
    createsPlain_of_eq (rel_approveStep (P := fun a b => b.createdAccounts = a.createdAccounts)
      (fun _ => rfl) (fun hab hbc => hbc.trans hab) TransactionState.createdAccounts_modifyState
      TransactionState.createdAccounts_modifyState TransactionState.createdAccounts_setStorage h)⟩

/-- The frame `b` keeps the condition on the sender of the frame `a`. -/
private abbrev SenderKept (a b : Evm fork StateGasMeter) : Prop :=
  SenderStorageReady a.message.txEnv a.state → SenderStorageReady a.message.txEnv b.state

/-- A step from an account with a nonce or code keeps the condition on the sender. -/
private theorem senderKept_of_step {a b : Evm fork StateGasMeter}
    (hcur : HasNonceOrCode a.state a.message.currentTarget) (h : SenderStep a b) :
    SenderKept a b :=
  fun ha => ha.of_kept h.2.1.2 fun hkl => h.2.2 hkl hcur

/-- A step past the end of the code keeps the state. -/
private theorem state_of_step_code_empty {evm after : Evm fork StateGasMeter}
    (hc : evm.code.size = 0) (h : step fork evm = .ok (.next after)) : after.state = evm.state := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · omega
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq, StepResult.next.injEq] at h
    subst h
    rfl

/-! ## Frames -/

/-- A frame related to an earlier one keeps its state and its meter, and pays for its slots.

It also keeps the condition on the sender. -/
private abbrev FrameRel (a b : Evm fork StateGasMeter) : Prop :=
  KeepsPlain a b ∧ MeterKept a.gas b.gas ∧ PaysSlots a b ∧ SenderKept a b

/-- What every frame of a run has.

It runs code only at an account with a nonce or code, and meets the condition on the sender. -/
private abbrev FrameInv (evm : Evm fork StateGasMeter) : Prop :=
  CodeAtNonceOrCode evm ∧ SenderStorageReady evm.message.txEnv evm.state

/-- Every frame is related to itself. -/
private theorem frameRel_refl (evm : Evm fork StateGasMeter) : FrameRel evm evm :=
  ⟨stepRules_keepsPlain.refl evm, meterRules_kept.refl _, PaysSlots.refl evm, id⟩

/-- The frame relation is transitive. -/
private theorem frameRel_trans {a b c : Evm fork StateGasMeter} (hab : FrameRel a b)
    (hbc : FrameRel b c) : FrameRel a c := by
  refine ⟨stepRules_keepsPlain.trans hab.1 hbc.1, meterRules_kept.trans hab.2.1 hbc.2.1,
    hab.2.2.1.trans hbc.2.2.1, fun ha => ?_⟩
  -- The middle frame has the message of the first.
  have hb := hab.2.2.2 ha
  have hm : b.message = a.message := hab.1.1.2.1
  rw [← hm] at hb ⊢
  exact hbc.2.2.2 hb

/-- A related frame keeps the invariant. -/
private theorem frameInv_keeps {a b : Evm fork StateGasMeter} (ha : FrameInv a)
    (hab : FrameRel a b) : FrameInv b :=
  ⟨ha.1.keeps hab.1, by rw [hab.1.1.2.1]; exact hab.2.2.2 ha.2⟩

/-- An exceptional halt is related to the frame it halts. -/
private theorem frameRel_halt (evm : Evm fork StateGasMeter) (error : EvmError) :
    FrameRel evm (exceptionalHalt evm error) :=
  ⟨stepRules_keepsPlain.static (staticStep_exceptionalHalt _ _), meterRules_kept.exhaust _,
    paysSlots_exceptionalHalt _ _ _, fun ha => ha.of_static (staticStep_exceptionalHalt _ _)⟩

/-! ## Messages -/

/-- What a call ends with, when its code runs only at an account with a nonce or code.

It keeps its message, each nonce or code, the created accounts, the block and the baseline.

When it fails, its net state gas is that of its meter rolled back.

It pays for its slots, and keeps the condition on the sender. -/
private def CallPays (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  (message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) →
    SenderStorageReady message.txEnv state →
    KeepsNonceOrCodeCall message state substate meter ended ∧
      CreatesPlain state ended.state ∧
      ended.gas.baseline = meter.baseline ∧
      (ended.error ≠ none → ended.gas.stateGasUsed = meter.restore.stateGasUsed) ∧
      MessagePays message state substate meter ended ∧
      SenderStorageReady message.txEnv ended.state

/-- What a creation ends with, at an address with no nonce or code.

It keeps each nonce or code, the created accounts and the block, and pays for its slots.

It keeps the condition on the sender. -/
private def CreatePays (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  ¬HasNonceOrCode state message.currentTarget →
    SenderStorageReady message.txEnv state →
    (KeepsNonceOrCodeCreate message state substate meter ended ∧
      CreatesPlain state ended.state) ∧ MessagePays message state substate meter ended ∧
      SenderStorageReady message.txEnv ended.state

/-- A message that a step sends ends related to its caller, and pays for its slots.

The step must run code only at an account with a nonce or code.

Its caller must meet the condition on the sender. -/
private theorem child_pays {evm caller child : Evm fork StateGasMeter} {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hinv : CodeAtNonceOrCode evm) (hready : SenderStorageReady evm.message.txEnv caller.state)
    (h : step fork evm = .ok (.child caller message resume))
    (hcaller : KeepsNonceOrCode evm.state caller.state)
    (hchild : ChildRelByKind CallPays CreatePays caller message child) :
    ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message child ∧
      CreatesPlain caller.state child.state ∧ ChildRel MessagePays caller message child ∧
      SenderStorageReady evm.message.txEnv child.state := by
  have hcur : HasNonceOrCode evm.state evm.message.currentTarget :=
    hinv (code_size_ne_zero_of_step_child h)
  -- The message has the transaction of the frame that sends it.
  have henv := (env_of_step_eq_child h).2
  rw [← henv] at hready ⊢
  unfold ChildRelByKind ChildRel at hchild ⊢
  rcases ht : message.target with _ | target
  · -- A creation goes to an address with no nonce or code in the state of its caller.
    simp only [ht] at hchild ⊢
    obtain ⟨hn0, hc0⟩ := TransactionState.accountDeployable_eq_true_iff.mp
      (accountDeployable_of_create_step hcur h ht).1
    obtain ⟨⟨hk, hc⟩, hp, hs⟩ := hchild (fun hnc =>
      hnc.elim (fun hn => by omega) (fun hc => hc hc0)) hready
    exact ⟨hk, hc, hp, hs⟩
  · -- A call runs at the current account, or runs code only at an account with code.
    simp only [ht] at hchild ⊢
    have hcode : message.code.size ≠ 0 → HasNonceOrCode caller.state message.currentTarget := by
      intro hne
      rcases step_eq_child_staticCode h (by simp [ht]) with heq | hstatic
      · rw [heq]
        exact hcaller.2 _ hcur
      · exact hcaller.2 _ (.inr (hstatic hne))
    obtain ⟨hk, hc, -, -, hp, hs⟩ := hchild hcode hready
    exact ⟨hk, hc, hp, hs⟩

/-- From Glamsterdam, each step of a running frame keeps the frame relation.

The frame must run code only at an account with a nonce or code.

It must also meet the condition on the sender.

Each message it sends must end as a call or a creation does. -/
private theorem frameRel_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (hinv : FrameInv evm)
    (running : evm.running = true)
    (h : step fork evm = .ok result) :
    StepResult.Keeps FrameRel (ChildRelByKind CallPays CreatePays) evm result := by
  have hs := stepRules_keepsPlain.step_of_approve (fun _ ha => keepsPlain_approveStep ha) h
  have hm := meterRules_kept.step (C := fun _ _ _ => True) h
  -- Each step of the frame pays, given what the messages it sends pay.
  have hp := paysSlots_step hfork running hinv.2 hinv.1 h
  have hk := stepRules_senderStep.step_of_approve (fun _ ha => senderStep_approveStep ha) h
  cases result with
  | next after =>
    refine ⟨hs, hm, hp, ?_⟩
    by_cases hc : evm.code.size = 0
    · -- Past the end of the code, the frame stops and keeps its state.
      rw [SenderKept, state_of_step_code_empty hc h]
      exact id
    · exact senderKept_of_step (hinv.1 hc) hk
  | child caller message resume =>
    have kc : SenderKept evm caller :=
      senderKept_of_step (hinv.1 (code_size_ne_zero_of_step_child h)) hk.1
    refine ⟨⟨hs.1, hm.1, hp.1, kc⟩, fun child after resumed hchild => ?_⟩
    obtain ⟨hk', hc, hpay, hready⟩ := child_pays hinv.1 (kc hinv.2) h hs.1.1.1.1 hchild
    -- The frame that resumes has the state of the child.
    have hst : after.state = child.state :=
      (sameContext_of_step_eq_child h resumed).state.trans (state_incorporateChild caller child)
    exact ⟨⟨(keepsNonceOrCodeFrame_step h).2 child after resumed hk',
        createsPlain_resume h resumed hs.1 hc⟩,
      hm.2 child after resumed trivial, hp.2 child after resumed hpay, fun _ => hst ▸ hready⟩

/-- A precompile pays for its slots from a frame with no error. -/
private theorem paysSlots_runPrecompile {address : Nat} {evm after : Evm fork StateGasMeter}
    (herr : evm.error = none) (h : runPrecompile fork address evm = .ok (some after)) :
    PaysSlots evm after := by
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, hc, rfl | ⟨signer, -, -, -, hk⟩⟩
  · exact paysSlots_exceptionalHalt _ _ _
  · -- A charge of execution gas keeps the net state gas.
    exact Or.inr ⟨fun hf => hf.2.1 herr, fun _ =>
      ⟨herr, by unfold slotSurplus; rw [StateGasMeter.stateGasUsed_charge hc]⟩⟩
  · rcases checkSignerCode_eq_ok hk with ⟨e, -, rfl⟩ | ⟨gas', _, _, hc', rfl⟩
    · exact paysSlots_exceptionalHalt _ _ _
    · -- Two charges of execution gas keep the net state gas.
      exact Or.inr ⟨fun hf => hf.2.1 herr, fun _ => ⟨herr, by
        unfold slotSurplus
        -- The read of the account changes no fresh slot.
        rw [nonceOrCodeFreshSlots_of_readsMore (State.TransactionState.ReadsMore.recordAccountRead
          evm.state signer), StateGasMeter.stateGasUsed_charge hc',
          StateGasMeter.stateGasUsed_charge hc]⟩⟩

/-- The state that a message enters counts the slots of the state it is sent from. -/
private theorem nonceOrCodeFreshSlots_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    nonceOrCodeFreshSlots entry = nonceOrCodeFreshSlots state := by
  have hstart : nonceOrCodeFreshSlots (startState fork message state) =
      nonceOrCodeFreshSlots state := by
    unfold startState
    split
    · exact nonceOrCodeFreshSlots_touchAccount _ _
    · rfl
  rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact (nonceOrCodeFreshSlots_moveEther hm).trans hstart

/-- Two meters with the same starting reservoir, committed spill and baseline roll back alike. -/
private theorem stateGasUsed_restore_congr {a b : StateGasMeter} (h : MeterKept a b) :
    b.restore.stateGasUsed = a.restore.stateGasUsed := by
  simp only [StateGasMeter.restore, StateGasMeter.stateGasUsed, h.1, h.2.1, h.2.2]

/-- A failed frame, once rolled back, has the net state gas of its meter rolled back. -/
private theorem stateGasUsed_rollbackOnError_of_failed {snapshot : TransactionState}
    {ended : Evm fork StateGasMeter} (hf : FailedFrame ended) :
    (rollbackOnError snapshot ended).gas.stateGasUsed = ended.gas.restore.stateGasUsed := by
  obtain ⟨-, herr, hrev⟩ := hf
  unfold rollbackOnError
  simp only [Option.isSome_iff_ne_none.mpr herr, ↓reduceIte]
  rcases hrev with hrev | ⟨hspill, hres⟩
  · simp only [hrev, ↓reduceIte]
    rfl
  · split
    · rfl
    · simp only [StateGasMeter.stateGasUsed, StateGasMeter.restore, hspill, hres]

/-- A call ends as it should, once its frame ends related to its start frame. -/
private theorem callPays_rollbackOnError {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : StateGasMeter}
    {ended : Evm fork StateGasMeter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : FrameInv (startFrame message entry entrySubstate meter) →
      (startFrame message entry entrySubstate meter).error = none →
      FrameRel (startFrame message entry entrySubstate meter) ended) :
    CallPays message state substate meter (rollbackOnError state ended) := by
  intro hcode hready
  have kentry := keepsNonceOrCode_entered hentry
  -- The entry of the call touches an account and moves value, which keep the condition.
  have hentryReady : SenderStorageReady message.txEnv entry :=
    hready.of_kept kentry.2 fun _ _ => .inr (keptOrWiped_entered hentry)
  obtain ⟨⟨hframe, hc⟩, hmeter, hpays, hsender⟩ :=
    hrun ⟨fun hs => kentry.2 _ (hcode hs), hentryReady⟩ rfl
  -- The call keeps each nonce or code and the block, as every call does.
  have kcall := keepsNonceOrCodeCall_rollbackOnError (meter := meter) hentry hframe
  have cplain : CreatesPlain state ended.state :=
    CreatesPlain.trans kentry (createsPlain_of_eq (createdAccounts_entered hentry)) hc
  have hpar' : ended.state.parent = state.parent :=
    hframe.1.2.trans (parent_entered hentry)
  have hkept : MeterKept meter (rollbackOnError state ended).gas :=
    meterRules_kept.trans hmeter (meterRules_kept.rollbackOnError state ended)
  -- The rest depends on whether the frame failed.
  have hend : ((rollbackOnError state ended).error ≠ none →
        (rollbackOnError state ended).gas.stateGasUsed = meter.restore.stateGasUsed) ∧
      min meter.stateGasUsed meter.restore.stateGasUsed +
          GasCosts.STORAGE_SET_STATE_GAS *
            (((nonceOrCodeFreshSlots (rollbackOnError state ended).state).card : Int) -
              (nonceOrCodeFreshSlots state).card) ≤
        (rollbackOnError state ended).gas.stateGasUsed := by
    rcases hpays with hf | ⟨-, hok⟩
    · -- A failed frame rolls back its meter to the floor, and the call puts back the state.
      have hused : (rollbackOnError state ended).gas.stateGasUsed =
          meter.restore.stateGasUsed :=
        (stateGasUsed_rollbackOnError_of_failed hf).trans (stateGasUsed_restore_congr hmeter)
      -- The accounts that the message created had no nonce or code at its start.
      --
      -- So the slots it counts are those of the state it started from.
      have hcard : nonceOrCodeFreshSlots (rollbackOnError state ended).state =
          nonceOrCodeFreshSlots state := by
        unfold rollbackOnError
        simp only [Option.isSome_iff_ne_none.mpr hf.2.1, ↓reduceIte]
        exact nonceOrCodeFreshSlots_restoreTxState hpar' cplain.1 cplain.2
      refine ⟨fun _ => hused, ?_⟩
      rw [hcard, hused, Int.sub_self, Int.mul_zero, Int.add_zero]
      exact Int.min_le_right _ _
    · -- A frame that succeeds ends with a surplus at least that of its start.
      obtain ⟨herr, hle⟩ := hok rfl
      have hE : rollbackOnError state ended = ended := by
        unfold rollbackOnError
        simp [herr]
      rw [hE]
      refine ⟨fun h => absurd herr h, ?_⟩
      have hle' : meter.stateGasUsed - GasCosts.STORAGE_SET_STATE_GAS *
          ((nonceOrCodeFreshSlots entry).card : Int) ≤ slotSurplus ended := hle
      rw [nonceOrCodeFreshSlots_entered hentry] at hle'
      unfold slotSurplus at hle'
      have := Int.min_le_left meter.stateGasUsed meter.restore.stateGasUsed
      rw [Int.mul_sub]
      omega
  -- A failed call puts back the state it started from, which meets the condition.
  have hendReady : SenderStorageReady message.txEnv (rollbackOnError state ended).state := by
    unfold rollbackOnError
    split
    · exact hready.restoreTxState hpar'
    · exact hsender hentryReady
  exact ⟨kcall, cplain.of_created (createdAccounts_rollbackOnError state ended).1, hkept.2.2,
    hend.1, ⟨hkept.1, hkept.2.1, hend.2⟩, hendReady⟩

/-- A charge of a deposit of code does not lower the net state gas. -/
private theorem stateGasUsed_le_chargeCodeDeposit {meter after : StateGasMeter} {size : Nat}
    (h : chargeCodeDeposit fork meter size = .ok after) :
    meter.stateGasUsed ≤ after.stateGasUsed := by
  unfold chargeCodeDeposit at h
  split at h
  · -- A charge of execution gas keeps the net state gas, and one of state gas raises it.
    obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
    rw [StateGasMeter.stateGasUsed_chargeState h2, StateGasMeter.stateGasUsed_charge h1]
    omega
  · exact (StateGasMeter.stateGasUsed_charge h).ge

/-- The frame that ends a creation, after the deposit of code.

It may put back the state, with the meter of an init code that failed, or with a halted meter.

It may keep the state and the meter.

It may store the code, and then its net state gas does not drop. -/
private theorem depositCode_slots {snapshot : TransactionState}
    {evm after : Evm fork StateGasMeter} (h : depositCode fork snapshot evm = .ok after) :
    (after.state = evm.state.restoreTxState snapshot ∧
        (evm.error ≠ none ∧ after.gas = evm.gas ∨ after.gas = evm.gas.halt)) ∨
      (after.state = evm.state ∧ after.gas = evm.gas) ∨
      (evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state ∧
        evm.gas.stateGasUsed ≤ after.gas.stateGasUsed) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · rename_i hs
    cases h
    exact .inl ⟨rfl, .inl ⟨Option.isSome_iff_ne_none.mp hs, rfl⟩⟩
  -- An account whose init code adopted code keeps the state and the gas, by EIP-8298.
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr (.inl ⟨rfl, rfl⟩)
  split at h
  · cases h
    exact .inl ⟨rfl, .inr rfl⟩
  split at h
  · cases h
    exact .inl ⟨rfl, .inr rfl⟩
  split at h
  · cases h
    split
    · exact .inl ⟨rfl, .inr rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
  rename_i hc
  split at h
  · cases h
    exact .inl ⟨rfl, .inr rfl⟩
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact .inr (.inr ⟨Base.mapError_ok_iff.mp hst, stateGasUsed_le_chargeCodeDeposit hc⟩)

/-- From Glamsterdam, a creation ends as it should, once its init code ends as a call does. -/
private theorem createPays_depositCode (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {evm after : Evm fork StateGasMeter}
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : CallPays message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    CreatePays message state substate meter after := by
  intro hnc hready
  -- The start of the creation gives the address a nonce.
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hnonce : 1 ≤ (prepared.getAccount message.currentTarget).nonce := by
    unfold prepareCreation at hp
    simp only [hsd, ↓reduceIte] at hp
    rw [(TransactionState.getAccount_incrementNonce (Base.mapError_ok_iff.mp hp)).1]
    exact Nat.succ_le_of_lt (Nat.succ_pos _)
  -- The start of the creation wipes storage and gives the address a nonce.
  have hprepReady : SenderStorageReady message.txEnv prepared :=
    hready.of_kept (keepsNonceOrCode_prepareCreation hp).2 fun _ _ =>
      .inr (keptOrWiped_prepareCreation hp)
  obtain ⟨kcall, hc, hbase, herr, ⟨hgrant, hcomm, hfloor⟩, hevmReady⟩ :=
    hm (fun _ => .inl hnonce) hprepReady
  -- The creation keeps each nonce or code and the block, as every creation does.
  have kcreate := keepsNonceOrCodeCreate_depositCode hsd hp kcall hd
  obtain ⟨⟨hk, hpar⟩, hmsg⟩ := kcall
  have kprep := keepsNonceOrCode_prepareCreation hp
  have cevm : CreatesPlain state evm.state :=
    CreatesPlain.trans kprep (createsPlain_prepareCreation hnc hp) hc
  have pevm : evm.state.parent = state.parent := hpar.trans (parent_prepareCreation hp)
  have hmeter := meterRules_kept.depositCode hd
  have hnonce_evm : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce := by
    rw [hmsg]
    exact Nat.le_trans hnonce (hk.1 message.currentTarget)
  rw [nonceOrCodeFreshSlots_prepareCreation hnc hp] at hfloor
  rcases depositCode_slots hd with ⟨hs, hg⟩ | ⟨hs, hg⟩ | ⟨hs, hg⟩
  · -- A failed creation puts back the state, and its meter is rolled back.
    have hcard : nonceOrCodeFreshSlots after.state = nonceOrCodeFreshSlots state := by
      rw [hs]
      exact nonceOrCodeFreshSlots_restoreTxState pevm cevm.1 cevm.2
    have hused : after.gas.stateGasUsed = meter.restore.stateGasUsed := by
      rcases hg with ⟨he, hg⟩ | hg
      · rw [hg]
        exact herr he
      · rw [hg]
        simp only [StateGasMeter.halt, StateGasMeter.restore, StateGasMeter.stateGasUsed, hgrant,
          hcomm, hbase]
    refine ⟨⟨kcreate, ?_⟩, ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩, ?_⟩
    · rw [hs]
      exact cevm.of_created rfl
    · rw [hcard, hused, Int.sub_self, Int.mul_zero, Int.add_zero]
      exact Int.min_le_right _ _
    · rw [hs]
      exact hready.restoreTxState pevm
  · -- The state and the meter of the init code stay.
    refine ⟨⟨kcreate, hs ▸ cevm⟩, ?_, hs ▸ hevmReady⟩
    unfold MessagePays
    rw [hs, hg]
    exact ⟨hgrant, hcomm, hfloor⟩
  · -- The code goes to the address, which keeps its nonce, and the deposit charges state gas.
    refine ⟨⟨kcreate, cevm.of_created (TransactionState.createdAccounts_setCode hs)⟩,
      ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩,
      hevmReady.of_kept (keepsNonceOrCode_setCode hnonce_evm hs).2 fun _ _ =>
        .inr (keptOrWiped_setCode hs)⟩
    rw [nonceOrCodeFreshSlots_setCode hnonce_evm hs]
    exact hfloor.trans hg

/-- From Glamsterdam, by induction on gas, every call and creation ends as it should. -/
private theorem pays_induction (hfork : .glamsterdam ≤ fork) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : StateGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        CallPays message state substate meter ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : StateGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        CreatePays message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind
    (F := fun a b => FrameInv a → a.error = none → FrameRel a b)
    (Mcall := CallPays) (Mcreate := CreatePays)
    (fun runs _ h hinv _ =>
      rel_runFrame frameRel_refl frameRel_trans frameInv_keeps
        (fun evm error _ => frameRel_halt evm error)
        (fun hinv running h => frameRel_step hfork hinv running h)
        (fun caller message lt ended _ hran => runs caller message lt ended hran) hinv h)
    (fun _ _ _ _ herr => ⟨stepRules_keepsPlain.sameContext ⟨rfl, rfl, rfl, rfl⟩,
      meterRules_kept.refl _, Or.inr ⟨fun hf => hf.2.1 herr, fun _ => ⟨herr, le_rfl⟩⟩, id⟩)
    (fun _ _ hrp _ herr => ⟨stepRules_keepsPlain.static (staticStep_runPrecompile hrp),
      meterRules_kept.runPrecompile hrp, paysSlots_runPrecompile herr hrp,
      fun ha => ha.of_static (staticStep_runPrecompile hrp)⟩)
    (fun hentry hrun => callPays_rollbackOnError hentry hrun)
    (fun hp hm hd => createPays_depositCode hfork hp hm hd) n

/-- From Glamsterdam, a call pays for the slots it counts.

When it has code, its current account must have a nonce or code.

In a frame transaction with no nonce keys, the sender must have a nonce or code, or no storage.

That holds whether or not it ends with an error. -/
theorem processMessage_messagePays (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    (hready : SenderStorageReady message.txEnv state)
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- Its net state gas is at least a floor plus the state gas of the slots it adds.
    --
    -- The floor is the least of the net state gas of its meter and that of its meter rolled back.
    MessagePays message state substate meter ended.val :=
  ((pays_induction hfork message.gas).1 message state substate meter held rfl ended h
    hcode hready).2.2.2.2.1

/-- From Glamsterdam, a creation pays for the slots it counts.

Its address must have no nonce or code.

In a frame transaction with no nonce keys, the sender must have a nonce or code, or no storage.

That holds whether or not it ends with an error. -/
theorem processCreateMessage_messagePays (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (hcode : ¬HasNonceOrCode state message.currentTarget)
    (hready : SenderStorageReady message.txEnv state)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    MessagePays message state substate meter ended.val :=
  ((pays_induction hfork message.gas).2 message state substate meter held rfl ended h hcode
    hready).2.1

end EthLib.Execution.Evm
