module

public import EthLib.Execution.Proofs.Evm.Call.CreatesPlain
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusCalls
public import EthLib.Execution.Proofs.Evm.Call.StorageAt
public import EthLib.Execution.Proofs.Evm.Call.StorageAway

/-!
# Proofs: from Glamsterdam, a call or a creation pays for the slots it counts

The counted slots are the fresh slots of the accounts with a nonce or code.

A call must run code only at an account with a nonce or code.

A creation must start at an address with no nonce or code, and each nested creation does.

The slots counted leave out the stuck slots at the sender of a frame transaction.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (EMPTY_CODE_HASH MAX_NONCE TransactionState)
open EthLib.Execution.State.TransactionState (KeptOrWipedEmpty)

variable {fork : Fork}

/-- The meter keeps its starting reservoir, its committed spill and its baseline. -/
abbrev MeterStartKept (a b : StateGasMeter) : Prop :=
  b.grant = a.grant ∧ b.committed = a.committed ∧ b.baseline = a.baseline

/-- Each operation of a frame keeps the starting reservoir, the committed spill and the baseline. -/
theorem meterRules_startKept : MeterRules MeterStartKept := by
  simpa only [MeterStartKept, and_assoc] using
    StateGasMeter.meterRules.and StateGasMeter.baselineRules

/-! ## The sender of a frame transaction -/

/-- The second state takes code from no account. -/
def KeepsCode (tx tx' : TransactionState) : Prop :=
  ∀ address, (tx'.getAccount address).codeHash = EMPTY_CODE_HASH →
    (tx.getAccount address).codeHash = EMPTY_CODE_HASH

/-- Two changes that each take code from no account take none together. -/
private theorem KeepsCode.trans {a b c : TransactionState} (hab : KeepsCode a b)
    (hbc : KeepsCode b c) : KeepsCode a c :=
  fun address h => hab address (hbc address h)

/-- Two states with the same accounts take code from no account. -/
private theorem keepsCode_of_getAccount {tx tx' : TransactionState}
    (h : ∀ address, tx'.getAccount address = tx.getAccount address) : KeepsCode tx tx' :=
  fun address hc => by rwa [h address] at hc

/-- The second state keeps the sender of a frame transaction, from Hegotá.

That is asked only when `away` holds of the sender. -/
def SenderKept (txEnv : TransactionEnvironment fork) (away : Address → Prop)
    (tx tx' : TransactionState) : Prop :=
  ∀ view, txEnv.frame = some view → .hegota ≤ fork →
    away view.env.tx.sender → KeepsStuck view.env.tx.sender tx tx'

/-- A change that keeps every account keeps the sender. -/
private theorem SenderKept.of_all {txEnv : TransactionEnvironment fork} {away : Address → Prop}
    {tx tx' : TransactionState} (h : ∀ address, KeepsStuck address tx tx') :
    SenderKept txEnv away tx tx' :=
  fun view _ _ _ => h view.env.tx.sender

/-- Two changes that each keep the sender keep it together. -/
private theorem SenderKept.trans {txEnv : TransactionEnvironment fork} {away : Address → Prop}
    {a b c : TransactionState} (hab : SenderKept txEnv away a b) (hbc : SenderKept txEnv away b c) :
    SenderKept txEnv away a c :=
  fun view hv hf ha => (hab view hv hf ha).trans (hbc view hv hf ha)

/-- A state with more reads keeps every account. -/
private theorem keepsStuck_of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx')
    (address : Address) : KeepsStuck address tx tx' := by
  have hacc : tx'.getAccount address = tx.getAccount address := by
    rw [h.rest]
    rfl
  exact .of_eq (by rw [hacc]) (by rw [hacc]) (fun key => by rw [h.getStorage])
    fun key => by rw [h.getStorageOriginal]

/-- A state with more reads takes code from no account. -/
private theorem keepsCode_of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    KeepsCode tx tx' :=
  keepsCode_of_getAccount fun _ => by
    rw [h.rest]
    rfl

/-- A change of an account that keeps its code hash keeps every code hash. -/
private theorem codeHash_modifyState {tx tx' : TransactionState} {address : Address}
    {f : State.Account → Except State.StateError State.Account}
    (h : tx.modifyState fork address f = .ok tx')
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (other : Address) : (tx'.getAccount other).codeHash = (tx.getAccount other).codeHash := by
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  by_cases ho : other = address
  · subst ho
    rw [hself, hf _ _ hfa]
  · rw [hother other ho]

/-- A new account at an address keeps every account with a nonce. -/
private theorem keepsStuck_touchAccount (tx : TransactionState) (address other : Address) :
    KeepsStuck other tx (tx.touchAccount address) := by
  intro hn hc
  have hacc : (tx.touchAccount address).getAccount other = tx.getAccount other := by
    by_cases ho : other = address
    · subst ho
      exact TransactionState.getAccount_touchAccount_self tx other
    · exact TransactionState.getAccount_touchAccount ho
  have hk := TransactionState.keptOrWipedEmpty_touchAccount (address := other) (tx := tx) address
  refine ⟨hacc ▸ hn, hacc ▸ hc, fun key => ?_, fun key => ?_⟩
  · rcases hk.1 with hs | ⟨-, he⟩
    · exact congrFun hs key
    · rw [he.1] at hn
      exact absurd hn (by decide)
  · unfold TransactionState.touchAccount
    split <;> rfl

/-- The state that a message enters keeps every account with a nonce, and every code hash. -/
private theorem keeps_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    (∀ address, KeepsStuck address state entry) ∧ KeepsCode state entry := by
  have hstart : (∀ address, KeepsStuck address state (startState fork message state)) ∧
      ∀ address, ((startState fork message state).getAccount address).codeHash =
        (state.getAccount address).codeHash := by
    unfold startState
    split
    · refine ⟨keepsStuck_touchAccount state _, fun address => ?_⟩
      by_cases ho : address = message.currentTarget
      · subst ho
        rw [TransactionState.getAccount_touchAccount_self]
      · rw [TransactionState.getAccount_touchAccount ho]
    · exact ⟨fun address => KeepsStuck.refl address state, fun _ => rfl⟩
  rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact ⟨hstart.1, fun address hc => (hstart.2 address).symm.trans hc⟩
  · refine ⟨fun address => (hstart.1 address).trans (keepsStuck_moveEther hm address),
      fun address hc => ?_⟩
    unfold TransactionState.moveEther at hm
    obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp hm
    rw [codeHash_modifyState h2 (fun _ _ hf => by rw [State.Account.credit_frame hf]),
      codeHash_modifyState h1 (fun _ _ hf => by rw [State.Account.debit_frame hf])] at hc
    exact (hstart.2 address).symm.trans hc

/-- A rollback to a snapshot of the same block keeps every account of the snapshot with a nonce.

Each account created since the snapshot must have had no nonce or code there. -/
private theorem keepsStuck_restoreTxState {tx snapshot : TransactionState}
    (hparent : tx.blockState = snapshot.blockState)
    (hkept : ∀ address, address ∈ snapshot.createdAccounts → address ∈ tx.createdAccounts)
    (hnew : ∀ address, address ∈ tx.createdAccounts → address ∉ snapshot.createdAccounts →
      ¬HasNonceOrCode snapshot address) (address : Address) :
    KeepsStuck address snapshot (tx.restoreTxState snapshot) := by
  have hacc : (tx.restoreTxState snapshot).getAccount address = snapshot.getAccount address := by
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_restoreTxState hparent]
  intro hn hc
  refine ⟨hacc ▸ hn, hacc ▸ hc,
    fun key => TransactionState.getStorage_restoreTxState hparent _ key, fun key => ?_⟩
  -- An account with a nonce in the snapshot is created in both states, or in neither.
  have hiff : address ∈ tx.createdAccounts ↔ address ∈ snapshot.createdAccounts :=
    ⟨fun hx => Classical.byContradiction fun hs => hnew _ hx hs (.inl hn), hkept _⟩
  rw [TransactionState.getStorageOriginal_restoreTxState]
  simp only [TransactionState.getStorageOriginal, hiff, hparent]

/-- A rollback to a snapshot of the same block takes code from no account. -/
private theorem keepsCode_restoreTxState {tx snapshot : TransactionState}
    (hparent : tx.blockState = snapshot.blockState) :
    KeepsCode snapshot (tx.restoreTxState snapshot) :=
  keepsCode_of_getAccount fun _ => by
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_restoreTxState hparent]

/-- The start of a creation at an address with no nonce or code keeps every account with a nonce.
-/
private theorem keepsStuck_prepareCreation {state prepared : TransactionState} {target : Address}
    (hnc : ¬HasNonceOrCode state target) (hp : prepareCreation fork state target = .ok prepared)
    (address : Address) : KeepsStuck address state prepared := by
  intro hn hc
  have hne : address ≠ target := fun heq => hnc (heq ▸ .inl hn)
  have hso := sameOutside_prepareCreation hp address (by simpa using hne)
  have hacc : prepared.getAccount address = state.getAccount address := by
    unfold TransactionState.getAccount
    rw [hso.1]
  refine ⟨hacc ▸ hn, hacc ▸ hc, hso.2.1, fun key => ?_⟩
  -- The start creates only its target.
  have hcr := (createsFresh_prepareCreation
    (by rw [(not_hasNonceOrCode_iff.mp hnc).1]; decide) hp).1
  have hiff : address ∈ prepared.createdAccounts ↔ address ∈ state.createdAccounts := by
    refine ⟨fun hx => Classical.byContradiction fun hs => ?_, hcr.created _⟩
    rcases hcr.fresh _ hx hs with h0 | h0
    · rw [h0.1] at hn
      exact absurd hn (by decide)
    · exact hne h0
  simp only [TransactionState.getStorageOriginal, hiff, hcr.blockState]

/-- New code at an address keeps every other account. -/
private theorem keepsStuck_setCode {tx tx' : TransactionState} {address other : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') (hne : other ≠ address) :
    KeepsStuck other tx tx' := by
  have hso := TransactionState.sameOutside_setCode h other (by simpa using hne)
  have hacc : tx'.getAccount other = tx.getAccount other := by
    unfold TransactionState.getAccount
    rw [hso.1]
  refine .of_eq (by rw [hacc]) (by rw [hacc]) hso.2.1 fun key => ?_
  simp only [TransactionState.getStorageOriginal, TransactionState.createdAccounts_setCode h,
    TransactionState.blockState_setCode h]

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

/-! ## The steps of a frame -/

/-- The later frame keeps the message, takes code from no account, and keeps the sender.

It keeps the sender when the earlier frame runs at another address. -/
private abbrev Held (a b : Evm fork StateGasMeter) : Prop :=
  b.message = a.message ∧ KeepsCode a.state b.state ∧
    SenderKept a.message.txEnv (a.message.currentTarget ≠ ·) a.state b.state

/-- The relation is transitive. -/
private theorem held_trans {a b c : Evm fork StateGasMeter} (hab : Held a b) (hbc : Held b c) :
    Held a c := by
  refine ⟨hbc.1.trans hab.1, hab.2.1.trans hbc.2.1, hab.2.2.trans ?_⟩
  have h := hbc.2.2
  rw [hab.1] at h
  exact h

/-- A change that keeps each nonce, the block and the codes but one keeps the relation.

It must keep or wipe the storage of each account other than that of the frame. -/
private theorem held_of {a b : Evm fork StateGasMeter} (hm : b.message = a.message)
    (hn : NonceLe a.state b.state) (hp : b.state.blockState = a.state.blockState)
    (hc : NoNewCodeBut a.message.currentTarget a.state b.state)
    (hw : ∀ address, a.message.currentTarget ≠ address → KeptOrWipedEmpty address a.state b.state) :
    Held a b := by
  refine ⟨hm, fun address hcode => ?_, fun view _ _ hne => ?_⟩
  · by_cases ha : address = a.message.currentTarget
    · subst ha
      exact hc.2.2 hcode
    · exact (hc.2.1 address ha).mp hcode
  · intro hn0 hc0
    refine ⟨Nat.le_trans hn0 (hn _), (hc.2.1 _ (Ne.symm hne)).mpr hc0, fun key => ?_, fun key => ?_⟩
    · -- An empty account has nonce 0, and the sender has a nonce.
      rcases (hw _ hne).1 with hs | ⟨-, he⟩
      · exact congrFun hs key
      · rw [he.1] at hn0
        exact absurd hn0 (by decide)
    · simp only [TransactionState.getStorageOriginal, hc.1, hp]

/-- Each write of a frame keeps the relation. -/
private theorem frameStepRules_held : FrameStepRules fork (Held (fork := fork)) :=
  have T := ((stepRules_nonceLe (fork := fork) (Meter := StateGasMeter)).and
    stepRules_blockState).and stepRules_noNewCode
  have conv : ∀ {a b : Evm fork StateGasMeter},
      (NonceLe a.state b.state ∧ b.state.blockState = a.state.blockState) ∧
        (b.message = a.message ∧ NoNewCodeBut a.message.currentTarget a.state b.state) →
      (∀ address, a.message.currentTarget ≠ address →
        KeptOrWipedEmpty address a.state b.state) → Held a b :=
    fun h hw => held_of h.2.1 h.1.1 h.1.2 h.2.2 hw
  { trans := held_trans
    static := fun h => conv (T.static h) fun x => ((stepRules_keptOrWipedEmpty x).static h).2
    sstore := fun evm key value state h hr => conv (T.sstore evm key value state h hr)
      fun x => ((stepRules_keptOrWipedEmpty x).sstore evm key value state h hr).2
    tstore := fun evm key value => conv (T.tstore evm key value)
      fun x => ((stepRules_keptOrWipedEmpty x).tstore evm key value).2
    vouch := fun evm key value => conv (T.vouch evm key value)
      fun x => ((stepRules_keptOrWipedEmpty x).vouch evm key value).2
    log := fun log hs hsub hm hc => conv (T.log log hs hsub hm hc)
      fun x => ((stepRules_keptOrWipedEmpty x).log log hs hsub hm hc).2
    incrementNonce := fun evm state hn h => conv (T.incrementNonce evm state hn h)
      fun x => ((stepRules_keptOrWipedEmpty x).incrementNonce evm state hn h).2
    selfDelegate := fun hf evm delegate code hc hd hz =>
      conv (T.selfDelegate hf evm delegate code hc hd hz)
        fun x => ((stepRules_keptOrWipedEmpty x).selfDelegate hf evm delegate code hc hd hz).2 }

/-- The end of a successful SELFDESTRUCT keeps the relation. -/
private theorem held_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork StateGasMeter}
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after) : Held evm after :=
  have T := ((stepRules_nonceLe (fork := fork) (Meter := StateGasMeter)).and
    stepRules_blockState).and stepRules_noNewCode
  have r := T.selfdestruct beneficiary refund h
  held_of r.2.1 r.1.1 r.1.2 r.2.2
    fun x => ((stepRules_keptOrWipedEmpty x).selfdestruct beneficiary refund h).2

/-- APPROVE keeps the relation.

It raises the nonce of the sender and sets a balance, by EIP-8141. -/
private theorem held_approveStep {evm after : Evm fork StateGasMeter}
    (h : approveStep evm = .ok after) : Held evm after := by
  refine ⟨(approveStep_eq_ok h).2.1, fun x hx => (createsFresh_approveStep h).kept x id hx,
    fun view hv _ _ => ?_⟩
  rcases approveStep_state h with hs | ⟨view', pool, scope, pool', st, hv', happ⟩
  · rw [hs]
    exact .refl _ _
  rcases attemptApproval_approved happ with hs | ⟨mid, target, value, hc, hb, -, below⟩
  · rw [hs]
    exact .refl _ _
  rw [hv] at hv'
  cases hv'
  exact (keepsStuck_incrementNonce (UInt64.ne_of_lt below) hc _).trans
    (keepsStuck_setAccountBalance hb _)

/-- Each step of a frame keeps the relation, but the frame that resumes after a message. -/
private theorem held_step {evm : Evm fork StateGasMeter} {result : StepResult fork StateGasMeter}
    (h : step fork evm = .ok result) :
    StepResult.Keeps Held (fun _ _ _ => False) evm result := by
  rcases frameStepRules_held.step_of_approveSince (C := fun _ _ _ => False) (fun h => h.elim)
      (fun _ _ ha => held_approveStep ha) h with ⟨-, after, rfl, hsd⟩ | ⟨-, hr⟩
  · exact frameStepRules_held.selfdestructStep (fun _ _ h => held_finishSelfdestruct h) hsd
  · exact hr

/-! ## Frames -/

/-- A frame related to an earlier one keeps its state and its meter, and pays for its slots.

It takes code from no account, and keeps the sender when it runs no code at it. -/
abbrev FramePaysSlots (a b : Evm fork StateGasMeter) : Prop :=
  KeepsPlain a b ∧ MeterStartKept a.gas b.gas ∧ PaysSlots a b ∧ KeepsCode a.state b.state ∧
    SenderKept a.message.txEnv (fun sender => a.message.currentTarget ≠ sender ∨ a.code.size = 0)
      a.state b.state

/-- What every frame of a run has: it runs code only at an account with a nonce or code. -/
private abbrev FrameInv (evm : Evm fork StateGasMeter) : Prop :=
  CodeAtNonceOrCode evm

/-- A frame with more reads is related to its frame, when it pays for its slots. -/
private theorem framePaysSlots_of_staticStep {a b : Evm fork StateGasMeter} (h : StaticStep a b)
    (hm : MeterStartKept a.gas b.gas) (hp : PaysSlots a b) : FramePaysSlots a b :=
  ⟨stepRules_keepsPlain.static h, hm, hp, keepsCode_of_readsMore h.tracker,
    .of_all (keepsStuck_of_readsMore h.tracker)⟩

/-- Every frame is related to itself. -/
theorem framePaysSlots_refl (evm : Evm fork StateGasMeter) : FramePaysSlots evm evm :=
  ⟨stepRules_keepsPlain.refl evm, meterRules_startKept.refl _, PaysSlots.refl evm, fun _ h => h,
    .of_all fun address => KeepsStuck.refl address _⟩

/-- The frame relation is transitive. -/
theorem framePaysSlots_trans {a b c : Evm fork StateGasMeter} (hab : FramePaysSlots a b)
    (hbc : FramePaysSlots b c) : FramePaysSlots a c := by
  refine ⟨stepRules_keepsPlain.trans hab.1 hbc.1, meterRules_startKept.trans hab.2.1 hbc.2.1,
    hab.2.2.1.trans hbc.2.2.1, hab.2.2.2.1.trans hbc.2.2.2.1, hab.2.2.2.2.trans ?_⟩
  -- The middle frame has the message and the code of the first.
  have h := hbc.2.2.2.2
  rw [hab.1.1.2.1, hab.1.1.2.2] at h
  exact h

/-- A frame related to one that runs code only at an account with a nonce or code does too. -/
theorem codeAtNonceOrCode_of_framePaysSlots {a b : Evm fork StateGasMeter}
    (ha : CodeAtNonceOrCode a) (hab : FramePaysSlots a b) : CodeAtNonceOrCode b :=
  ha.keeps hab.1

/-- An exceptional halt is related to the frame it halts. -/
private theorem framePaysSlots_halt (evm : Evm fork StateGasMeter) (error : EvmError) :
    FramePaysSlots evm (exceptionalHalt evm error) :=
  framePaysSlots_of_staticStep (staticStep_exceptionalHalt _ _) (meterRules_startKept.exhaust _)
    (paysSlots_exceptionalHalt _ _ _)

/-! ## Messages -/

/-- What a call ends with, when its code runs only at an account with a nonce or code.

It keeps its message, each nonce or code, the created accounts, the block and the baseline.

When it fails, its net state gas is that of its meter rolled back.

It pays for its slots, takes code from no account, and keeps the sender when it runs no code at it.
-/
def CallPaysSlots (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  (message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) →
    KeepsNonceOrCodeCall message state substate meter ended ∧
      CreatesPlain state ended.state ∧
      ended.gas.baseline = meter.baseline ∧
      (ended.error ≠ none → ended.gas.stateGasUsed = meter.restore.stateGasUsed) ∧
      MessagePays message state substate meter ended ∧
      KeepsCode state ended.state ∧
      SenderKept message.txEnv
        (fun sender => message.currentTarget ≠ sender ∨ message.code.size = 0) state ended.state

/-- What a creation ends with, at an address with no nonce or code.

It keeps each nonce or code, the created accounts and the block, and pays for its slots.

It takes code from no account but its own, and keeps the sender. -/
def CreatePaysSlots (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  ¬HasNonceOrCode state message.currentTarget →
    (KeepsNonceOrCodeCreate message state substate meter ended ∧
      CreatesPlain state ended.state) ∧ MessagePays message state substate meter ended ∧
      (∀ address, address ≠ message.currentTarget →
        (ended.state.getAccount address).codeHash = EMPTY_CODE_HASH →
          (state.getAccount address).codeHash = EMPTY_CODE_HASH) ∧
      SenderKept message.txEnv (fun _ => True) state ended.state

/-- A message that a step sends ends related to its caller, and pays for its slots.

The step must run code only at an account with a nonce or code.

The message takes code from no account, and keeps the sender unless both frames run at it. -/
private theorem child_pays {evm caller child : Evm fork StateGasMeter} {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hinv : CodeAtNonceOrCode evm) (h : step fork evm = .ok (.child caller message resume))
    (hcaller : KeepsNonceOrCode evm.state caller.state) (hheld : Held evm caller)
    (hchild : ChildRelByKind CallPaysSlots CreatePaysSlots caller message child) :
    ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message child ∧
      CreatesPlain caller.state child.state ∧ ChildPays caller message child ∧
      KeepsCode evm.state child.state ∧
      SenderKept evm.message.txEnv
        (fun sender => evm.message.currentTarget ≠ sender ∨ message.currentTarget ≠ sender)
        caller.state child.state := by
  have hcur : HasNonceOrCode evm.state evm.message.currentTarget :=
    hinv (code_size_ne_zero_of_step_child h)
  -- The message has the transaction of the frame that sends it.
  have henv := (env_of_step_eq_child h).2
  have hmsg : caller.message = evm.message := hheld.1
  -- What both kinds of message give.
  have parts : (ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message child ∧
      CreatesPlain caller.state child.state ∧ ChildRel MessagePays caller message child) ∧
      (∀ address, address ≠ message.currentTarget ∨ message.target ≠ none →
        (child.state.getAccount address).codeHash = EMPTY_CODE_HASH →
          (caller.state.getAccount address).codeHash = EMPTY_CODE_HASH) ∧
      (message.target = none → evm.state.accountDeployable message.currentTarget = true) ∧
      SenderKept evm.message.txEnv
        (fun sender => message.currentTarget ≠ sender ∨ message.target = none ∨
          message.code.size = 0) caller.state child.state := by
    unfold ChildRelByKind ChildRel at hchild ⊢
    rcases ht : message.target with _ | target
    · -- A creation goes to an address with no nonce or code in the state of its caller.
      simp only [ht] at hchild ⊢
      have hdep := (accountDeployable_of_create_step hcur h ht).1
      obtain ⟨hn0, hc0⟩ := TransactionState.accountDeployable_eq_true_iff.mp hdep
      obtain ⟨⟨hk, hc⟩, hp, hcode, hs⟩ := hchild (fun hnc =>
        hnc.elim (fun hn => absurd (hn0 ▸ hn) (by decide)) (fun hc => hc hc0))
      refine ⟨⟨hk, hc, hp⟩, fun address ha => hcode address (ha.resolve_right (by simp)),
        fun _ => step_eq_child_deployable h ht, ?_⟩
      rw [← henv]
      exact fun view hv hf _ => hs view hv hf trivial
    · -- A call runs at the current account, or runs code only at an account with code.
      simp only [ht] at hchild ⊢
      have hcode : message.code.size ≠ 0 → HasNonceOrCode caller.state message.currentTarget := by
        intro hne
        rcases step_eq_child_staticCode h (by simp [ht]) with heq | hstatic
        · rw [heq]
          exact hcaller.2 _ hcur
        · exact hcaller.2 _ (.inr (hstatic hne))
      obtain ⟨hk, hc, -, -, hp, hcodeK, hs⟩ := hchild hcode
      refine ⟨⟨hk, hc, hp⟩, fun address _ => hcodeK address, nofun, ?_⟩
      rw [← henv]
      exact fun view hv hf ha => hs view hv hf (ha.imp_right fun h => h.resolve_left nofun)
  obtain ⟨⟨hk, hc, hp⟩, hcodeK, hdep, hs⟩ := parts
  -- The sender is kept unless both frames run at it.
  have hkept : SenderKept evm.message.txEnv
      (fun sender => evm.message.currentTarget ≠ sender ∨ message.currentTarget ≠ sender)
      caller.state child.state := by
    intro view hv hf ha hn hcs
    by_cases hc' : message.currentTarget = view.env.tx.sender
    · -- A call to the sender from another frame runs no code: the sender has none.
      have hne := ha.resolve_right (not_not.mpr hc')
      refine hs view hv hf (.inr ?_) hn hcs
      by_cases ht : message.target = none
      · exact .inl ht
      · right
        rcases step_eq_child_staticCode h ht with heq | hstatic
        · exact absurd (heq.symm.trans hc') hne
        · refine Classical.byContradiction fun hsz => hstatic hsz ?_
          rw [hc']
          exact hheld.2.1 _ hcs
    · exact hs view hv hf (.inl hc') hn hcs
  refine ⟨hk, hc, ⟨hp, ?_⟩, fun address hcode => ?_, hkept⟩
  · -- The stuck slots counted by the message and by its caller grow alike.
    unfold ChildStuckLe
    rw [hmsg, henv]
    cases hv : evm.message.txEnv.frame with
    | none => simp only [stuckFreshSlots_of_none hv, Finset.card_empty, le_refl]
    | some view =>
      by_cases hg : .hegota ≤ fork
      · by_cases hpc : evm.message.currentTarget = view.env.tx.sender ↔
            message.currentTarget = view.env.tx.sender
        · rw [stuckFreshSlots_congr_here (here := message.currentTarget)
            (here' := evm.message.currentTarget)
            (fun view' hv' => by rw [hv] at hv'; cases hv'; exact hpc.symm),
            stuckFreshSlots_congr_here (here := message.currentTarget)
            (here' := evm.message.currentTarget)
            (fun view' hv' => by rw [hv] at hv'; cases hv'; exact hpc.symm)]
        · by_cases hp' : evm.message.currentTarget = view.env.tx.sender
          · -- The caller runs at the sender, and the message elsewhere.
            have hc' : message.currentTarget ≠ view.env.tx.sender := fun h => hpc ⟨fun _ => h,
              fun _ => hp'⟩
            rw [hp', stuckFreshSlots_self hv, stuckFreshSlots_self hv]
            have hsub : stuckFreshSlots fork evm.message.txEnv message.currentTarget child.state ⊆
                stuckFreshSlots fork evm.message.txEnv message.currentTarget caller.state := by
              refine stuckFreshSlots_subset_of fun view' hv' _ hne => ⟨hne, ?_⟩
              rw [hv] at hv'
              cases hv'
              by_cases hst : 1 ≤ (caller.state.getAccount view.env.tx.sender).nonce ∧
                  (caller.state.getAccount view.env.tx.sender).codeHash = EMPTY_CODE_HASH
              · exact (hkept view hv hg (.inr hc')).symm_of hst.1 hst.2
              · -- The sender runs code, so it has code, and the message keeps it.
                intro _ hcc
                have hcs := hcaller.2 _ hcur
                rw [hp'] at hcs
                have hcc' := hcodeK _ (.inl (Ne.symm hc')) hcc
                rcases hcs with hn | hcd
                · exact absurd ⟨hn, hcc'⟩ hst
                · exact absurd hcc' hcd
            have := Finset.card_le_card hsub
            simp only [Finset.card_empty, Int.natCast_zero, Int.sub_zero]
            omega
          · -- The message runs at the sender, and the caller elsewhere.
            have hc' : message.currentTarget = view.env.tx.sender :=
              Classical.byContradiction fun h =>
                hpc ⟨fun h' => absurd h' hp', fun h' => absurd h' h⟩
            rw [hc', stuckFreshSlots_self hv, stuckFreshSlots_self hv]
            have hsub : stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget
                caller.state ⊆
                stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget child.state :=
              stuckFreshSlots_subset_of fun view' hv' hf hne =>
                ⟨hne, hkept view' hv' hf (.inl hne)⟩
            have := Finset.card_le_card hsub
            simp only [Finset.card_empty, Int.natCast_zero, Int.sub_self]
            omega
      · simp only [stuckFreshSlots_of_lt_hegota (Nat.lt_of_not_le hg), Finset.card_empty, le_refl]
  · -- An address created by the message had no code where the step sends it.
    by_cases ha : address ≠ message.currentTarget ∨ message.target ≠ none
    · exact hheld.2.1 _ (hcodeK address ha hcode)
    · obtain ⟨rfl, ht⟩ : address = message.currentTarget ∧ message.target = none := by
        simpa only [not_or, not_not] using ha
      exact (TransactionState.accountDeployable_eq_true_iff.mp (hdep ht)).2

/-- From Glamsterdam, each step of a running frame keeps the frame relation.

The frame must run code only at an account with a nonce or code.

Each message it sends must end as a call or a creation does. -/
theorem framePaysSlots_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (hinv : CodeAtNonceOrCode evm)
    (running : evm.running = true)
    (h : step fork evm = .ok result) :
    StepResult.Keeps FramePaysSlots (ChildRelByKind CallPaysSlots CreatePaysSlots) evm result := by
  have hs := stepRules_keepsPlain.step_of_approve (fun _ ha => keepsPlain_approveStep ha) h
  have hm := meterRules_startKept.step (C := fun _ _ _ => True) h
  -- Each step of the frame pays, given what the messages it sends pay.
  have hp := paysSlots_step hfork running hinv h
  have hh := held_step h
  cases result with
  | next after =>
    refine ⟨hs, hm, hp, hh.2.1, fun view hv hf haway => ?_⟩
    by_cases hc : evm.code.size = 0
    · -- Past the end of the code, the frame stops and keeps its state.
      rw [state_of_step_code_empty hc h]
      exact .refl _ _
    · exact hh.2.2 view hv hf (haway.resolve_right hc)
  | child caller message resume =>
    have hcode := code_size_ne_zero_of_step_child h
    refine ⟨⟨hs.1, hm.1, hp.1, hh.1.2.1,
      fun view hv hf haway => hh.1.2.2 view hv hf (haway.resolve_right hcode)⟩,
      fun child after resumed hchild => ?_⟩
    obtain ⟨hk', hc, hpay, hcodeK, hkept⟩ := child_pays hinv h hs.1.1.1.1 hh.1 hchild
    -- The frame that resumes has the state of the child.
    have hst : after.state = child.state :=
      (sameContext_of_step_eq_child h resumed).state.trans (state_incorporateChild caller child)
    refine ⟨⟨(keepsNonceOrCodeFrame_step h).2 child after resumed hk',
        createsPlain_resume h resumed hs.1 hc⟩,
      hm.2 child after resumed trivial, hp.2 child after resumed hpay, hst ▸ hcodeK,
      fun view hv hf haway => ?_⟩
    have hne := haway.resolve_right hcode
    rw [hst]
    exact (hh.1.2.2 view hv hf hne).trans (hkept view hv hf (.inl hne))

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
          evm.state signer), stuckFreshSlots_of_readsMore
          (State.TransactionState.ReadsMore.recordAccountRead evm.state signer),
          StateGasMeter.stateGasUsed_charge hc',
          StateGasMeter.stateGasUsed_charge hc]⟩⟩

/-- The state that a message enters counts the slots of the state it is sent from. -/
theorem nonceOrCodeFreshSlots_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    nonceOrCodeFreshSlots entry = nonceOrCodeFreshSlots state := by
  have hstart : nonceOrCodeFreshSlots (startState fork message state) =
      nonceOrCodeFreshSlots state := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact nonceOrCodeFreshSlots_touchAccount _ _
  rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact (nonceOrCodeFreshSlots_moveEther hm).trans hstart

/-- Two meters with the same starting reservoir, committed spill and baseline roll back alike. -/
private theorem stateGasUsed_restore_congr {a b : StateGasMeter} (h : MeterStartKept a b) :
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
private theorem callPaysSlots_rollbackOnError {message : Message fork}
    -- The states before and after entry, the substates, and the meter.
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : StateGasMeter}
    -- The frame that ends the run of the call.
    {ended : Evm fork StateGasMeter}
    -- The start frame has the state and substate before or after the transfer of value.
    (hentry : Entered fork message state substate entry entrySubstate)
    -- The start frame relates to `ended`, if its code runs only at an account with a nonce or code.
    (hrun : FrameInv (startFrame message entry entrySubstate meter) →
      -- The start frame must also have no error.
      (startFrame message entry entrySubstate meter).error = none →
      FramePaysSlots (startFrame message entry entrySubstate meter) ended) :
    -- The call ends as it should, after its rollback.
    CallPaysSlots message state substate meter (rollbackOnError state ended) := by
  intro hcode
  have kentry := keepsNonceOrCode_entered hentry
  obtain ⟨hstuckE, hcodeE⟩ := keeps_entered hentry
  obtain ⟨⟨hframe, hc⟩, hmeter, hpays, hcodeF, hsenderF⟩ :=
    hrun (fun hs => kentry.2 _ (hcode hs)) rfl
  -- The call keeps each nonce or code and the block, as every call does.
  have kcall := keepsNonceOrCodeCall_rollbackOnError (meter := meter) hentry hframe
  have cplain : CreatesPlain state ended.state :=
    CreatesPlain.trans kentry (createsPlain_of_eq (createdAccounts_entered hentry)) hc
  have hpar' : ended.state.blockState = state.blockState :=
    hframe.1.2.trans (blockState_entered hentry)
  have hkept : MeterStartKept meter (rollbackOnError state ended).gas :=
    meterRules_startKept.trans hmeter (meterRules_startKept.rollbackOnError state ended)
  have hmsg : ended.message = message := hframe.2.1
  -- A rollback keeps the accounts of the state it puts back.
  have hres := keepsStuck_restoreTxState hpar' cplain.1 cplain.2
  -- The rest depends on whether the frame failed.
  have hend : ((rollbackOnError state ended).error ≠ none →
        (rollbackOnError state ended).gas.stateGasUsed = meter.restore.stateGasUsed) ∧
      MessagePays message state substate meter (rollbackOnError state ended) := by
    refine ⟨?_, hkept.1, hkept.2.1, ?_⟩ <;> rcases hpays with hf | ⟨-, hok⟩
    · exact fun _ =>
        (stateGasUsed_rollbackOnError_of_failed hf).trans (stateGasUsed_restore_congr hmeter)
    · obtain ⟨herr, -⟩ := hok rfl
      intro h
      unfold rollbackOnError at h
      simp [herr] at h
    · -- A failed frame rolls back its meter to the floor, and the call puts back the state.
      have hused : (rollbackOnError state ended).gas.stateGasUsed =
          meter.restore.stateGasUsed :=
        (stateGasUsed_rollbackOnError_of_failed hf).trans (stateGasUsed_restore_congr hmeter)
      have hroll : (rollbackOnError state ended).state = ended.state.restoreTxState state := by
        unfold rollbackOnError
        simp only [Option.isSome_iff_ne_none.mpr hf.2.1, ↓reduceIte]
      -- The accounts that the message created had no nonce or code at its start.
      --
      -- So the slots it counts are those of the state it started from, and it keeps the stuck ones.
      have hcard := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
        (here' := message.currentTarget)
        (nonceOrCodeFreshSlots_restoreTxState hpar' cplain.1 cplain.2)
        (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hres _⟩)
      rw [hroll, hused]
      simp only [Int.mul_sub] at hcard ⊢
      have := Int.min_le_right meter.stateGasUsed meter.restore.stateGasUsed
      omega
    · -- A frame that succeeds ends with a surplus at least that of its start.
      obtain ⟨herr, hle⟩ := hok rfl
      have hE : rollbackOnError state ended = ended := by
        unfold rollbackOnError
        simp [herr]
      rw [hE]
      -- The entry keeps the counted slots and the stuck ones.
      have hcard := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
        (here' := message.currentTarget) (nonceOrCodeFreshSlots_entered hentry)
        (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hstuckE _⟩)
      unfold slotSurplus at hle
      rw [hmsg] at hle
      dsimp only [startFrame] at hle
      have := Int.min_le_left meter.stateGasUsed meter.restore.stateGasUsed
      simp only [Int.mul_sub] at hcard hle ⊢
      omega
  -- A failed call puts back the state it started from; a call that succeeds keeps its frame.
  have hstate : KeepsCode state (rollbackOnError state ended).state ∧
      SenderKept message.txEnv
        (fun sender => message.currentTarget ≠ sender ∨ message.code.size = 0) state
        (rollbackOnError state ended).state := by
    unfold rollbackOnError
    split
    · exact ⟨keepsCode_restoreTxState hpar', .of_all hres⟩
    · exact ⟨hcodeE.trans hcodeF, (SenderKept.of_all hstuckE).trans hsenderF⟩
  exact ⟨kcall, cplain.of_created (createdAccounts_rollbackOnError state ended).1, hkept.2.2,
    hend.1, hend.2, hstate.1, hstate.2⟩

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
        evm.gas.stateGasUsed ≤ after.gas.stateGasUsed) ∨
      (∃ codeHash, after.state =
          (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
            evm.message.currentTarget ∧
        evm.gas.stateGasUsed ≤ after.gas.stateGasUsed) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · rename_i hs
    cases h
    exact .inl ⟨rfl, .inl ⟨Option.isSome_iff_ne_none.mp hs, rfl⟩⟩
  split at h
  · -- A deposit of an indicator fails and halts, or charges state gas and points the account to it.
    cases h
    rcases depositIndicator_eq _ evm _ with ⟨_, -, he⟩ | ⟨-, _, hc, he⟩
    · rw [he]
      exact .inl ⟨rfl, .inr rfl⟩
    · rw [he]
      exact .inr (.inr (.inr ⟨_, rfl, stateGasUsed_le_chargeCodeDeposit hc⟩))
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
  exact .inr (.inr (.inl ⟨Base.mapError_ok_iff.mp hst, stateGasUsed_le_chargeCodeDeposit hc⟩))

/-- From Glamsterdam, a creation ends as it should, once its init code ends as a call does. -/
private theorem createPaysSlots_depositCode (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {evm after : Evm fork StateGasMeter}
    (hp : prepareCreation fork state message.currentTarget = .ok prepared)
    (hm : CallPaysSlots message prepared substate meter evm)
    (hd : depositCode fork state evm = .ok after) :
    CreatePaysSlots message state substate meter after := by
  intro hnc
  -- An address with no nonce or code has nonce 0, so it is below the greatest nonce.
  have guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE := by
    rw [(not_hasNonceOrCode_iff.mp hnc).1]
    decide
  -- The start of the creation gives the address a nonce.
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hnonce : 1 ≤ (prepared.getAccount message.currentTarget).nonce :=
    nonce_prepareCreation hsd guard hp
  obtain ⟨kcall, hc, hbase, herr, ⟨hgrant, hcomm, hfloor⟩, hcodeM, hsenderM⟩ :=
    hm (fun _ => .inl hnonce)
  -- The creation keeps each nonce or code and the block, as every creation does.
  have kcreate := keepsNonceOrCodeCreate_depositCode hsd guard hp kcall hd
  obtain ⟨⟨hk, hpar⟩, hmsg⟩ := kcall
  have kprep := keepsNonceOrCode_prepareCreation guard hp
  have cevm : CreatesPlain state evm.state :=
    CreatesPlain.trans kprep (createsPlain_prepareCreation hnc hp) hc
  have pevm : evm.state.blockState = state.blockState := hpar.trans (blockState_prepareCreation hp)
  have hmeter := meterRules_startKept.depositCode hd
  have hnonce_evm : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce := by
    rw [hmsg]
    exact UInt64.le_trans hnonce (hk.1 message.currentTarget)
  -- The start of the creation keeps every account with a nonce, so the stuck slots too.
  have hstuckP := keepsStuck_prepareCreation hnc hp
  have hother := (createsFresh_prepareCreation guard hp).2
  have hprep := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
    (here' := message.currentTarget) (nonceOrCodeFreshSlots_prepareCreation hnc hp)
    (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hstuckP _⟩)
  -- The init code keeps the sender, which is not the address of the creation.
  have hsenderE : SenderKept message.txEnv (fun _ => True) state evm.state := by
    intro view hv hf _ hn hcs
    have hne : message.currentTarget ≠ view.env.tx.sender := fun heq => hnc (heq ▸ .inl hn)
    exact (hstuckP _).trans (hsenderM view hv hf (.inl hne)) hn hcs
  -- The init code takes code from no account, and the start of the creation from no other one.
  have hcodeE : ∀ address, address ≠ message.currentTarget →
      (evm.state.getAccount address).codeHash = EMPTY_CODE_HASH →
        (state.getAccount address).codeHash = EMPTY_CODE_HASH := fun address hne hcd => by
    rw [← hother address hne]
    exact hcodeM address hcd
  simp only [Int.mul_sub] at hprep hfloor
  rcases depositCode_slots hd with ⟨hs, hg⟩ | ⟨hs, hg⟩ | ⟨hs, hg⟩ | ⟨codeHash, hs, hg⟩
  · -- A failed creation puts back the state, and its meter is rolled back.
    have hres := keepsStuck_restoreTxState pevm cevm.1 cevm.2
    have hcard := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
      (here' := message.currentTarget) (nonceOrCodeFreshSlots_restoreTxState pevm cevm.1 cevm.2)
      (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hres _⟩)
    have hused : after.gas.stateGasUsed = meter.restore.stateGasUsed := by
      rcases hg with ⟨he, hg⟩ | hg
      · rw [hg]
        exact herr he
      · rw [hg]
        simp only [StateGasMeter.halt, StateGasMeter.restore, StateGasMeter.stateGasUsed, hgrant,
          hcomm, hbase]
    refine ⟨⟨kcreate, ?_⟩, ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩, ?_, ?_⟩
    · rw [hs]
      exact cevm.of_created rfl
    · rw [hs, hused]
      simp only [Int.mul_sub] at hcard ⊢
      have := Int.min_le_right meter.stateGasUsed meter.restore.stateGasUsed
      omega
    · rw [hs]
      exact fun address _ => keepsCode_restoreTxState pevm address
    · rw [hs]
      exact .of_all hres
  · -- The state and the meter of the init code stay.
    refine ⟨⟨kcreate, hs ▸ cevm⟩, ?_, hs ▸ hcodeE, hs ▸ hsenderE⟩
    refine ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩
    rw [hs, hg]
    simp only [Int.mul_sub]
    omega
  · -- The code goes to the address, which keeps its nonce, and the deposit charges state gas.
    have htarget : evm.message.currentTarget = message.currentTarget := by rw [hmsg]
    have hset : ∀ address, address ≠ message.currentTarget →
        KeepsStuck address evm.state after.state :=
      fun address hne => keepsStuck_setCode hs (by rw [htarget]; exact hne)
    have hcard := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
      (here' := message.currentTarget) (nonceOrCodeFreshSlots_setCode hnonce_evm hs)
      (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hset _ (Ne.symm hne)⟩)
    refine ⟨⟨kcreate, cevm.of_created (TransactionState.createdAccounts_setCode hs)⟩,
      ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩, fun address hne hcd => ?_, ?_⟩
    · simp only [Int.mul_sub] at hcard ⊢
      omega
    · -- The deposit changes only the address of the creation.
      apply hcodeE address hne
      have hacc : after.state.getAccount address = evm.state.getAccount address := by
        unfold TransactionState.getAccount
        rw [(TransactionState.getAccount_setCode hs).2 address (by rw [htarget]; exact hne)]
      rwa [hacc] at hcd
    · intro view hv hf _ hn hcs
      have hne : view.env.tx.sender ≠ message.currentTarget := fun heq => hnc (heq ▸ .inl hn)
      exact (hsenderE view hv hf trivial).trans (hset _ hne) hn hcs
  · -- An indicator goes to the address the same way, and its deposit charges state gas too.
    have htarget : evm.message.currentTarget = message.currentTarget := by rw [hmsg]
    have hset : ∀ address, address ≠ message.currentTarget →
        KeepsStuck address evm.state after.state := fun address hne => by
      rw [hs]
      exact keepsStuck_adoptCode _ (by rw [htarget]; exact hne)
    have hfresh : nonceOrCodeFreshSlots after.state = nonceOrCodeFreshSlots evm.state := by
      rw [hs]
      exact nonceOrCodeSlots_adoptCode_of slotsOf_freshSlots (.inl hnonce_evm) (.inr hnonce_evm)
    have hcreated : after.state.createdAccounts = evm.state.createdAccounts := by
      rw [hs]
      exact TransactionState.createdAccounts_adoptCode _ _ _
    have hcard := counted_le_of (txEnv := message.txEnv) (here := message.currentTarget)
      (here' := message.currentTarget) hfresh
      (stuckFreshSlots_subset_of fun _ _ _ hne => ⟨hne, hset _ (Ne.symm hne)⟩)
    refine ⟨⟨kcreate, cevm.of_created hcreated⟩,
      ⟨hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩, fun address hne hcd => ?_, ?_⟩
    · simp only [Int.mul_sub] at hcard ⊢
      omega
    · -- The deposit changes only the address of the creation.
      apply hcodeE address hne
      have hacc : after.state.getAccount address = evm.state.getAccount address := by
        rw [hs]
        unfold TransactionState.getAccount
        rw [TransactionState.getAccountOptional_clearPendingCode,
          TransactionState.getAccountOptional_adoptCode_of_ne _ _ (by rw [htarget]; exact hne)]
      rwa [hacc] at hcd
    · intro view hv hf _ hn hcs
      have hne : view.env.tx.sender ≠ message.currentTarget := fun heq => hnc (heq ▸ .inl hn)
      exact (hsenderE view hv hf trivial).trans (hset _ hne) hn hcs

/-- From Glamsterdam, by induction on gas, every call and creation ends as it should. -/
theorem paysSlots_induction
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : StateGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- When its code runs only at an account with a nonce or code, the call ends as it should.
        CallPaysSlots message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : StateGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- At an address with no nonce or code, the creation ends as it should.
        CreatePaysSlots message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind
    (F := fun a b => FrameInv a → a.error = none → FramePaysSlots a b)
    (Mcall := CallPaysSlots) (Mcreate := CreatePaysSlots)
    (fun runs _ _ h hinv _ =>
      rel_runFrame framePaysSlots_refl framePaysSlots_trans codeAtNonceOrCode_of_framePaysSlots
        (fun evm error _ => framePaysSlots_halt evm error)
        (fun hinv running h => framePaysSlots_step hfork hinv running h)
        (fun caller message lt ended _ hran => runs caller message lt ended hran) hinv h)
    (fun _ _ _ _ _ herr => framePaysSlots_of_staticStep (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      (meterRules_startKept.refl _) (Or.inr ⟨fun hf => hf.2.1 herr, fun _ => ⟨herr, le_rfl⟩⟩))
    (fun _ _ _ hrp _ herr => framePaysSlots_of_staticStep (staticStep_runPrecompile hrp)
      (meterRules_startKept.runPrecompile hrp) (paysSlots_runPrecompile herr hrp))
    (fun _ _ _ _ herr => framePaysSlots_of_staticStep (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
      (meterRules_startKept.refl _) (Or.inr ⟨fun hf => hf.2.1 herr, fun _ => ⟨herr, le_rfl⟩⟩))
    (fun evm _ _ _ _ => framePaysSlots_halt evm _)
    (fun hentry hrun => callPaysSlots_rollbackOnError hentry hrun)
    (fun hp hm hd => createPaysSlots_depositCode hfork hp hm hd) n

/-- From Glamsterdam, a call pays for the slots it counts. -/
theorem processMessage_messagePays
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The message of the call.
    {message : Message fork}
    -- The state, substate and meter that the message starts from.
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    -- The meter holds at most the gas of the message, and `ended` is the frame that ends the call.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- When the message has code, its current account has a nonce or code.
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    -- The call ends with the frame `ended`, with or without an error.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- The frame keeps its reservoir and committed spill, and pays state gas for each slot it adds.
    MessagePays message state substate meter ended.val :=
  ((paysSlots_induction hfork message.gas).1 message state substate meter held rfl ended h
    hcode).2.2.2.2.1

/-- From Glamsterdam, a creation pays for the slots it counts.

Its address must have no nonce or code.

That holds whether or not it ends with an error. -/
theorem processCreateMessage_messagePays (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (hcode : ¬HasNonceOrCode state message.currentTarget)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    MessagePays message state substate meter ended.val :=
  ((paysSlots_induction hfork message.gas).2 message state substate meter held rfl ended h
    hcode).2.1

end EthLib.Execution.Evm
