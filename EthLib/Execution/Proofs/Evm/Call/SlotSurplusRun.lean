module

public import EthLib.Execution.Proofs.Evm.Call.CreatesPlain
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusCalls

/-!
# Proofs: from Glamsterdam, a call or a creation pays for the slots it counts

The counted slots are the fresh slots of the accounts with a nonce or code.

A call must run code only at an account with a nonce or code.

A creation must start at an address with no nonce or code, and each nested creation does.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (MAX_NONCE TransactionState)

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

/-- A frame related to an earlier one keeps its state and its meter, and pays for its slots. -/
private abbrev FrameRel (a b : Evm fork StateGasMeter) : Prop :=
  KeepsPlain a b ∧ MeterKept a.gas b.gas ∧ PaysSlots a b

/-- Every frame is related to itself. -/
private theorem frameRel_refl (evm : Evm fork StateGasMeter) : FrameRel evm evm :=
  ⟨stepRules_keepsPlain.refl evm, meterRules_kept.refl _, PaysSlots.refl evm⟩

/-- The frame relation is transitive. -/
private theorem frameRel_trans {a b c : Evm fork StateGasMeter} (hab : FrameRel a b)
    (hbc : FrameRel b c) : FrameRel a c :=
  ⟨stepRules_keepsPlain.trans hab.1 hbc.1, meterRules_kept.trans hab.2.1 hbc.2.1,
    hab.2.2.trans hbc.2.2⟩

/-- A related frame keeps the invariant. -/
private theorem frameInv_keeps {a b : Evm fork StateGasMeter} (ha : CodeAtNonceOrCode a)
    (hab : FrameRel a b) : CodeAtNonceOrCode b :=
  ha.keeps hab.1

/-- An exceptional halt is related to the frame it halts. -/
private theorem frameRel_halt (evm : Evm fork StateGasMeter) (error : EvmError) :
    FrameRel evm (exceptionalHalt evm error) :=
  ⟨stepRules_keepsPlain.static (staticStep_exceptionalHalt _ _), meterRules_kept.exhaust _,
    paysSlots_exceptionalHalt _ _ _⟩

/-! ## Messages -/

/-- What a call ends with, when its code runs only at an account with a nonce or code.

It keeps its message, each nonce or code, the created accounts, the block and the baseline.

When it fails, its net state gas is that of its meter rolled back.

It pays for its slots. -/
private def CallPays (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  (message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) →
    KeepsNonceOrCodeCall message state substate meter ended ∧
      CreatesPlain state ended.state ∧
      ended.gas.baseline = meter.baseline ∧
      (ended.error ≠ none → ended.gas.stateGasUsed = meter.restore.stateGasUsed) ∧
      MessagePays message state substate meter ended

/-- What a creation ends with, at an address with no nonce or code.

It keeps each nonce or code, the created accounts and the block, and pays for its slots. -/
private def CreatePays (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : StateGasMeter) (ended : Evm fork StateGasMeter) : Prop :=
  ¬HasNonceOrCode state message.currentTarget →
    (KeepsNonceOrCodeCreate message state substate meter ended ∧
      CreatesPlain state ended.state) ∧ MessagePays message state substate meter ended

/-- A message that a step sends ends related to its caller, and pays for its slots.

The step must run code only at an account with a nonce or code. -/
private theorem child_pays {evm caller child : Evm fork StateGasMeter} {message : Message fork}
    {resume : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    (hinv : CodeAtNonceOrCode evm) (h : step fork evm = .ok (.child caller message resume))
    (hcaller : KeepsNonceOrCode evm.state caller.state)
    (hchild : ChildRelByKind CallPays CreatePays caller message child) :
    ChildRelByKind KeepsNonceOrCodeCall KeepsNonceOrCodeCreate caller message child ∧
      CreatesPlain caller.state child.state ∧ ChildRel MessagePays caller message child := by
  have hcur : HasNonceOrCode evm.state evm.message.currentTarget :=
    hinv (code_size_ne_zero_of_step_child h)
  unfold ChildRelByKind ChildRel at hchild ⊢
  rcases ht : message.target with _ | target
  · -- A creation goes to an address with no nonce or code in the state of its caller.
    simp only [ht] at hchild ⊢
    obtain ⟨hn0, hc0⟩ := TransactionState.accountDeployable_eq_true_iff.mp
      (accountDeployable_of_create_step hcur h ht).1
    obtain ⟨⟨hk, hc⟩, hp⟩ := hchild fun hnc =>
      hnc.elim (fun hn => absurd (hn0 ▸ hn) (by decide)) (fun hc => hc hc0)
    exact ⟨hk, hc, hp⟩
  · -- A call runs at the current account, or runs code only at an account with code.
    simp only [ht] at hchild ⊢
    have hcode : message.code.size ≠ 0 → HasNonceOrCode caller.state message.currentTarget := by
      intro hne
      rcases step_eq_child_staticCode h (by simp [ht]) with heq | hstatic
      · rw [heq]
        exact hcaller.2 _ hcur
      · exact hcaller.2 _ (.inr (hstatic hne))
    obtain ⟨hk, hc, -, -, hp⟩ := hchild hcode
    exact ⟨hk, hc, hp⟩

/-- From Glamsterdam, each step of a running frame keeps the frame relation.

The frame must run code only at an account with a nonce or code.

Each message it sends must end as a call or a creation does. -/
private theorem frameRel_step (hfork : .glamsterdam ≤ fork) {evm : Evm fork StateGasMeter}
    {result : StepResult fork StateGasMeter} (hinv : CodeAtNonceOrCode evm)
    (running : evm.running = true)
    (h : step fork evm = .ok result) :
    StepResult.Keeps FrameRel (ChildRelByKind CallPays CreatePays) evm result := by
  have hs := stepRules_keepsPlain.step h
  have hm := meterRules_kept.step (C := fun _ _ _ => True) h
  -- Each step of the frame pays, given what the messages it sends pay.
  have hp := paysSlots_step hfork running hinv h
  cases result with
  | next after => exact ⟨hs, hm, hp⟩
  | child caller message resume =>
    refine ⟨⟨hs.1, hm.1, hp.1⟩, fun child after resumed hchild => ?_⟩
    obtain ⟨hk, hc, hpay⟩ := child_pays hinv h hs.1.1.1.1 hchild
    exact ⟨⟨(keepsNonceOrCodeFrame_step h).2 child after resumed hk,
        createsPlain_resume h resumed hs.1 hc⟩,
      hm.2 child after resumed trivial, hp.2 child after resumed hpay⟩

/-- A precompile pays for its slots from a frame with no error. -/
private theorem paysSlots_runPrecompile {address : Nat} {evm after : Evm fork StateGasMeter}
    (herr : evm.error = none) (h : runPrecompile fork address evm = some after) :
    PaysSlots evm after := by
  rcases runPrecompile_eq_some_iff.mp h with
    ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, hc, rfl⟩
  · exact paysSlots_exceptionalHalt _ _ _
  · exact paysSlots_exceptionalHalt _ _ _
  · -- A charge of execution gas keeps the net state gas.
    exact Or.inr ⟨fun hf => hf.2.1 herr, fun _ =>
      ⟨herr, by unfold slotSurplus; rw [StateGasMeter.stateGasUsed_charge hc]⟩⟩

/-- The state that a message enters counts the slots of the state it is sent from. -/
private theorem nonceOrCodeFreshSlots_entered {message : Message fork}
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
    -- The states before and after entry, the substates, and the meter.
    {state entry : TransactionState} {substate entrySubstate : Substate} {meter : StateGasMeter}
    -- The frame that ends the run of the call.
    {ended : Evm fork StateGasMeter}
    -- The start frame has the state and substate before or after the transfer of value.
    (hentry : Entered fork message state substate entry entrySubstate)
    -- The start frame relates to `ended`, if its code runs only at an account with a nonce or code.
    (hrun : CodeAtNonceOrCode (startFrame message entry entrySubstate meter) →
      -- The start frame must also have no error.
      (startFrame message entry entrySubstate meter).error = none →
      FrameRel (startFrame message entry entrySubstate meter) ended) :
    -- The call ends as it should, after its rollback.
    CallPays message state substate meter (rollbackOnError state ended) := by
  intro hcode
  have kentry := keepsNonceOrCode_entered hentry
  obtain ⟨⟨hframe, hc⟩, hmeter, hpays⟩ := hrun (fun hs => kentry.2 _ (hcode hs)) rfl
  -- The call keeps each nonce or code and the block, as every call does.
  have kcall := keepsNonceOrCodeCall_rollbackOnError (meter := meter) hentry hframe
  have cplain : CreatesPlain state ended.state :=
    CreatesPlain.trans kentry (createsPlain_of_eq (createdAccounts_entered hentry)) hc
  have hpar' : ended.state.blockState = state.blockState :=
    hframe.1.2.trans (blockState_entered hentry)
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
  refine ⟨kcall, cplain.of_created (createdAccounts_rollbackOnError state ended).1, hkept.2.2,
    hend.1, ?_⟩
  exact ⟨hkept.1, hkept.2.1, hend.2⟩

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
  intro hnc
  -- An address with no nonce or code has nonce 0, so it is below the greatest nonce.
  have guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE := by
    rw [(not_hasNonceOrCode_iff.mp hnc).1]
    decide
  -- The start of the creation gives the address a nonce.
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hnonce : 1 ≤ (prepared.getAccount message.currentTarget).nonce :=
    nonce_prepareCreation hsd guard hp
  obtain ⟨kcall, hc, hbase, herr, hgrant, hcomm, hfloor⟩ := hm (fun _ => .inl hnonce)
  -- The creation keeps each nonce or code and the block, as every creation does.
  have kcreate := keepsNonceOrCodeCreate_depositCode hsd guard hp kcall hd
  obtain ⟨⟨hk, hpar⟩, hmsg⟩ := kcall
  have kprep := keepsNonceOrCode_prepareCreation guard hp
  have cevm : CreatesPlain state evm.state :=
    CreatesPlain.trans kprep (createsPlain_prepareCreation hnc hp) hc
  have pevm : evm.state.blockState = state.blockState := hpar.trans (blockState_prepareCreation hp)
  have hmeter := meterRules_kept.depositCode hd
  have hnonce_evm : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce := by
    rw [hmsg]
    exact UInt64.le_trans hnonce (hk.1 message.currentTarget)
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
    refine ⟨⟨kcreate, ?_⟩, hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩
    · rw [hs]
      exact cevm.of_created rfl
    · rw [hcard, hused, Int.sub_self, Int.mul_zero, Int.add_zero]
      exact Int.min_le_right _ _
  · -- The state and the meter of the init code stay.
    refine ⟨⟨kcreate, hs ▸ cevm⟩, ?_⟩
    unfold MessagePays
    rw [hs, hg]
    exact ⟨hgrant, hcomm, hfloor⟩
  · -- The code goes to the address, which keeps its nonce, and the deposit charges state gas.
    refine ⟨⟨kcreate, cevm.of_created (TransactionState.createdAccounts_setCode hs)⟩,
      hmeter.1.trans hgrant, hmeter.2.1.trans hcomm, ?_⟩
    rw [nonceOrCodeFreshSlots_setCode hnonce_evm hs]
    exact hfloor.trans hg

/-- From Glamsterdam, by induction on gas, every call and creation ends as it should. -/
private theorem pays_induction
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
        CallPays message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : StateGasMeter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- At an address with no nonce or code, the creation ends as it should.
        CreatePays message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind
    (F := fun a b => CodeAtNonceOrCode a → a.error = none → FrameRel a b)
    (Mcall := CallPays) (Mcreate := CreatePays)
    (fun runs _ h hinv _ =>
      rel_runFrame frameRel_refl frameRel_trans frameInv_keeps
        (fun evm error _ => frameRel_halt evm error)
        (fun hinv running h => frameRel_step hfork hinv running h)
        (fun caller message lt ended _ hran => runs caller message lt ended hran) hinv h)
    (fun _ _ _ _ herr => ⟨stepRules_keepsPlain.sameContext ⟨rfl, rfl, rfl, rfl⟩,
      meterRules_kept.refl _, Or.inr ⟨fun hf => hf.2.1 herr, fun _ => ⟨herr, le_rfl⟩⟩⟩)
    (fun _ _ hrp _ herr => ⟨stepRules_keepsPlain.static (staticStep_runPrecompile hrp),
      meterRules_kept.runPrecompile hrp, paysSlots_runPrecompile herr hrp⟩)
    (fun hentry hrun => callPays_rollbackOnError hentry hrun)
    (fun hp hm hd => createPays_depositCode hfork hp hm hd) n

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
  ((pays_induction hfork message.gas).1 message state substate meter held rfl ended h
    hcode).2.2.2.2

/-- From Glamsterdam, a creation pays for the slots it counts.

Its address must have no nonce or code.

That holds whether or not it ends with an error. -/
theorem processCreateMessage_messagePays (hfork : .glamsterdam ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : StateGasMeter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (hcode : ¬HasNonceOrCode state message.currentTarget)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    MessagePays message state substate meter ended.val :=
  ((pays_induction hfork message.gas).2 message state substate meter held rfl ended h hcode).2

end EthLib.Execution.Evm
