module

public import EthLib.Execution.Proofs.Evm.Call.RebaseMessage
public import EthLib.Execution.Proofs.Evm.Call.SlotSurplusRun
public import EthLib.Execution.Proofs.Evm.Call.StateGasRepaid
public import EthLib.Execution.Proofs.Evm.Call.StateGasRestore

/-!
# Proofs: from Glamsterdam, a first message runs as from a fresh meter

A message from a meter with charges runs as from a fresh meter, with those charges put back.

That needs a state that counts no fresh slot of an account with a nonce or code.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ExceptRel Fork)
open EthLib.Execution.State (MAX_NONCE TransactionState)

variable {fork : Fork} (first : StateGasMeter) (gas : Nat)

/-! ## The invariant of the fresh run -/

/-- The invariant of a frame of the fresh run from the start frame `start`.

It makes each refill of the frame take back no spill of `first`. -/
def TopFrameInv (start evm : Evm fork StateGasMeter) : Prop :=
  -- The first meter has no spill to take back.
  first.spill = 0 ∨
    -- Or the frame pays for its slots from the start frame.
    (FramePaysSlots start evm ∧
      -- It runs code only at an account with a nonce or code.
      CodeAtNonceOrCode evm ∧
      -- Its reservoir or its spill is empty.
      evm.gas.Repaid)

/-- What a message that a frame of the fresh run sends ends with.

It pays for its slots, as a call or a creation does.

When it fails, it has no spill, and the reservoir that it carried. -/
def TopChildEnds (caller : Evm fork StateGasMeter) (message : Message fork)
    (ended : Evm fork StateGasMeter) : Prop :=
  ChildRelByKind CallPaysSlots CreatePaysSlots caller message ended ∧
    (ended.error ≠ none → ended.gas.spill = 0 ∧ ended.gas.reservoir = message.reservoir)

/-- From Glamsterdam, each message that the runner ends pays for its slots, and fails restored. -/
theorem topChildEnds_processRunner (hfork : .glamsterdam ≤ fork) (bound : Nat) :
    RunnerEnsures TopChildEnds (processRunner (Meter := StateGasMeter) fork bound) := by
  intro caller message lt ended h
  unfold TopChildEnds ChildRelByKind ChildRel
  simp only [processRunner] at h
  rcases ht : message.target with _ | target <;> simp only [ht] at h ⊢
  · exact ⟨(paysSlots_induction hfork message.gas).2 message caller.state _ _ _ rfl ended h,
      StateGasMeter.processCreateMessage_of_error h⟩
  · exact ⟨(paysSlots_induction hfork message.gas).1 message caller.state _ _ _ rfl ended h,
      StateGasMeter.processMessage_of_error h⟩

/-- The start frame of the fresh run on the reservoir of `first`.

It has no error, a fresh meter, and runs code only at an account with a nonce or code.

Its state counts no fresh slot of an account with a nonce or code. -/
structure TopStart (start : Evm fork StateGasMeter) : Prop where
  /-- The frame has no error. -/
  noError : start.error = none
  /-- The meter is fresh, with the gas left and the reservoir of `first`. -/
  fresh : start.gas = StateGasMeter.start first.gasLeft first.reservoir
  /-- The frame runs code only at an account with a nonce or code. -/
  code : CodeAtNonceOrCode start
  /-- The state counts no fresh slot of an account with a nonce or code. -/
  noSlots : nonceOrCodeFreshSlots start.state = ∅

/-- The start frame has the invariant. -/
theorem TopStart.inv {start : Evm fork StateGasMeter} (h : TopStart first start) :
    TopFrameInv first start start := by
  refine .inr ⟨framePaysSlots_refl start, h.code, .inr ?_⟩
  rw [h.fresh]
  rfl

/-- A frame that pays for its slots and did not fail has a spill that covers its reservoir.

It also covers the state gas of a new slot for each slot that the frame counts.

The meter `first` must be repaid and have a spill. -/
theorem TopStart.le_spill {start evm : Evm fork StateGasMeter} (h : TopStart first start)
    (repaid : first.Repaid) (spilled : first.spill ≠ 0)
    (hrel : FramePaysSlots start evm) (notFailed : ¬FailedFrame evm) :
    (evm.gas.reservoir : Int) +
        GasCosts.STORAGE_SET_STATE_GAS * (((nonceOrCodeFreshSlots evm.state).card : Int) -
          (stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state).card) ≤
      evm.gas.spill := by
  have hres : first.reservoir = 0 := by
    rcases repaid with h | h
    · exact h
    · exact absurd h spilled
  obtain ⟨-, ⟨hgrant, hcommitted, -⟩, hpays⟩ := hrel
  rcases hpays with hf | ⟨-, hok⟩
  · exact absurd hf notFailed
  obtain ⟨-, hle⟩ := hok h.noError
  -- The start frame counts no fresh slot, so none of its slots is stuck either.
  have hstuck : stuckFreshSlots fork start.message.txEnv start.message.currentTarget
      start.state = ∅ :=
    Finset.subset_empty.mp (h.noSlots ▸ stuckFreshSlots_subset _ _ _)
  have hstart : slotSurplus start = 0 := by
    unfold slotSurplus
    rw [hstuck, h.noSlots, h.fresh, hres]
    simp [StateGasMeter.stateGasUsed, StateGasMeter.start]
  rw [hstart] at hle
  have hg : evm.gas.grant = 0 := by
    rw [hgrant, h.fresh, hres]
    rfl
  have hc : evm.gas.committed = 0 := by
    rw [hcommitted, h.fresh]
    rfl
  simp only [slotSurplus, StateGasMeter.stateGasUsed, hg, hc] at hle
  omega

/-- A frame with the invariant takes back no spill of `first`, unless it failed. -/
theorem TopStart.noSpillBack {start : Evm fork StateGasMeter} (h : TopStart first start)
    (repaid : first.Repaid) (evm : Evm fork StateGasMeter) (hinv : TopFrameInv first start evm) :
    first.spill = 0 ∨ evm.gas.reservoir = 0 ∨ (evm.running = false ∧ evm.error ≠ none) := by
  rcases hinv with h0 | ⟨hrel, -, hrepaid⟩
  · exact .inl h0
  by_cases spilled : first.spill = 0
  · exact .inl spilled
  by_cases failed : FailedFrame evm
  · exact .inr (.inr ⟨failed.1, failed.2.1⟩)
  have hle := h.le_spill first repaid spilled hrel failed
  refine .inr (.inl ?_)
  rcases hrepaid with hr | hs
  · exact hr
  · rw [hs] at hle
    -- The stuck slots are among the fresh slots, so the count is not negative.
    have sub := Finset.card_le_card (stuckFreshSlots_subset evm.message.txEnv
      evm.message.currentTarget evm.state)
    have : (0 : Int) ≤ GasCosts.STORAGE_SET_STATE_GAS *
        (((nonceOrCodeFreshSlots evm.state).card : Int) -
          (stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state).card) :=
      Int.mul_nonneg (by decide) (by omega)
    omega

/-- In a running frame with code and the invariant, the fresh spill covers the refill of SSTORE. -/
theorem TopStart.covered {start : Evm fork StateGasMeter} (h : TopStart first start)
    (repaid : first.Repaid) (evm : Evm fork StateGasMeter) (hinv : TopFrameInv first start evm)
    (running : evm.running = true) (hcode : evm.code.size ≠ 0) : RefillCovered first evm := by
  rcases hinv with h0 | ⟨hrel, hat, -⟩
  · exact .inl h0
  by_cases spilled : first.spill = 0
  · exact .inl spilled
  refine .inr fun key horiginal hcurrent => ?_
  have notFailed : ¬FailedFrame evm := fun hf => by simp [hf.1] at running
  have hle := h.le_spill first repaid spilled hrel notFailed
  -- The slot is a fresh slot of the current account, which has a nonce or code.
  have hmem : (evm.message.currentTarget, key) ∈ nonceOrCodeFreshSlots evm.state :=
    mem_nonceOrCodeFreshSlots.mpr ⟨hat hcode, horiginal, hcurrent⟩
  -- The slot of the current account is not stuck: stuck slots belong to another account.
  have hfree : (evm.message.currentTarget, key) ∉
      stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state := by
    unfold stuckFreshSlots
    split
    · split
      · rename_i hif
        simp only [Finset.mem_filter, not_and]
        exact fun _ same => hif.2.1 same
      · exact Finset.notMem_empty _
    · exact Finset.notMem_empty _
  have hcard : 1 ≤ ((nonceOrCodeFreshSlots evm.state).card : Int) -
      (stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state).card := by
    have sub := stuckFreshSlots_subset evm.message.txEnv evm.message.currentTarget evm.state
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub, fun heq => hfree (heq ▸ hmem)⟩)
    omega
  have hspill : (GasCosts.STORAGE_SET_STATE_GAS : Int) ≤ evm.gas.spill := by
    have : (GasCosts.STORAGE_SET_STATE_GAS : Int) * 1 ≤
        GasCosts.STORAGE_SET_STATE_GAS * (((nonceOrCodeFreshSlots evm.state).card : Int) -
          (stuckFreshSlots fork evm.message.txEnv evm.message.currentTarget evm.state).card) :=
      Int.mul_le_mul_of_nonneg_left hcard (by decide)
    omega
  exact_mod_cast hspill

/-- From Glamsterdam, each step from a running frame with the invariant keeps it. -/
theorem topFrameInv_step (hfork : .glamsterdam ≤ fork) {start : Evm fork StateGasMeter}
    {evm : Evm fork StateGasMeter} {result : StepResult fork StateGasMeter}
    (hinv : TopFrameInv first start evm) (running : evm.running = true)
    (hstep : step fork evm = .ok result) :
    StepResult.Keeps (fun _ after => TopFrameInv first start after) TopChildEnds evm result := by
  rcases hinv with h0 | ⟨hrel, hat, hrepaid⟩
  · cases result with
    | next _ => exact .inl h0
    | child _ _ _ => exact ⟨.inl h0, fun _ _ _ _ => .inl h0⟩
  have hp := framePaysSlots_step hfork hat running hstep
  cases result with
  | next after =>
    exact .inr ⟨framePaysSlots_trans hrel hp, codeAtNonceOrCode_of_framePaysSlots hat hp,
      StateGasMeter.repaid_of_step_eq_next hstep hrepaid⟩
  | child caller message resume =>
    refine ⟨.inr ⟨framePaysSlots_trans hrel hp.1, codeAtNonceOrCode_of_framePaysSlots hat hp.1,
      .inl (StateGasMeter.reservoir_of_step_eq_child hstep)⟩, fun child after resumed hchild => ?_⟩
    have hafter := hp.2 child after resumed hchild.1
    exact .inr ⟨framePaysSlots_trans hrel hafter, codeAtNonceOrCode_of_framePaysSlots hat hafter,
      StateGasMeter.repaid_of_step_eq_child hstep hrepaid hchild.2 resumed⟩

/-! ## The run of the frame -/

/-- From Glamsterdam, the run of the rebased start frame ends as the rebased end of the fresh run.

The two ends agree up to the meter of a failure.

The meter `first` must be repaid, and the fresh start frame must have the reservoir of `first`. -/
theorem runFrame_rebased_of_topStart
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The meter `first` has an empty reservoir or an empty spill.
    (repaid : first.Repaid)
    -- The start frame of the fresh run, from the reservoir of `first`.
    {start : Evm fork StateGasMeter} (hstart : TopStart first start)
    -- The bounds of the two runs, which each start frame holds at most.
    {boundFresh boundRebased : Nat} {rebased : Evm fork StateGasMeter}
    -- The fresh start frame holds at most its bound.
    (withinFresh : GasMeter.gasHeld start.gas ≤ boundFresh)
    -- The start frame `rebased` of the run from `first` is the rebased fresh start frame.
    (hrebased : start.rebaseTop first gas = rebased)
    -- The start frame of the run from `first` holds at most its bound.
    (withinRebased : GasMeter.gasHeld rebased.gas ≤ boundRebased) :
    -- The two runs fail alike, or end in frames that agree up to the meter of a failure.
    ExceptRel (SettlesRebased first gas)
      (runFrame (step fork) (step_decreases fork) boundFresh (processRunner fork boundFresh) start
        withinFresh)
      (runFrame (step fork) (step_decreases fork) boundRebased (processRunner fork boundRebased)
        rebased withinRebased) := by
  subst hrebased
  exact runFrame_rebased first gas
    (fun _ _ _ _ => by simp only [processRunner, Evm.state_rebaseTop, Evm.substate_rebaseTop])
    (fun hinv running hstep => topFrameInv_step first hfork hinv running hstep)
    (fun caller message lt ended _ h => topChildEnds_processRunner hfork boundFresh caller message
      lt ended h)
    (hstart.covered first repaid) (hstart.noSpillBack first repaid) start (hstart.inv first)
    withinFresh withinRebased

/-! ## The message -/

/-- The start frame of a fresh call or creation has what the invariant needs. -/
theorem topStart_startFrame {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (hentered : Entered fork message state substate entry entrySubstate)
    (noSlots : nonceOrCodeFreshSlots state = ∅)
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) :
    TopStart first (startFrame { message with gas := first.gasLeft } entry entrySubstate
      (StateGasMeter.start first.gasLeft first.reservoir)) :=
  ⟨rfl, rfl, fun hs => (keepsNonceOrCode_entered hentered).2 _ (hcode hs),
    (nonceOrCodeFreshSlots_entered hentered).trans noSlots⟩

/-- From Glamsterdam, a call from a repaid meter `first` runs as from a fresh meter.

The state must count no fresh slot of an account with a nonce or code, and code must run at one.

The fresh meter has the gas left and the reservoir of `first`, and the fresh message that gas.

The call from `first` ends as the fresh call, with the charges of `first` put back on its end. -/
theorem processMessage_rebase
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The meter `first` has an empty reservoir or an empty spill.
    (repaid : first.Repaid)
    -- The message, and the state and the substate that it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The state counts no fresh slot of an account with a nonce or code.
    (noSlots : nonceOrCodeFreshSlots state = ∅)
    -- A message with code runs at an account with a nonce or code.
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    -- The meter `first` holds at most the gas of the message.
    (held : GasMeter.gasHeld first ≤ message.gas) :
    -- The call from `first` is the fresh call, with each end rebased on `first`.
    Subtype.val <$> processMessage fork message state substate first held =
      (fun ended => { ended.rebaseTop first message.gas with
          gas := first.rebaseEnd ended.error ended.gas }) <$>
        Subtype.val <$> processMessage fork { message with gas := first.gasLeft } state substate
          (StateGasMeter.start first.gasLeft first.reservoir)
          (StateGasMeter.gasHeld_start_gasLeft first) :=
  map_eq_of_endsRebased first message.gas
    (processMessage_endsRebased first held
      fun _ _ hentered _ withinFresh withinRebased =>
        runFrame_rebased_of_topStart first message.gas hfork repaid
          (topStart_startFrame first hentered noSlots hcode) withinFresh
          (startFrame_rebaseTop first message _ _) withinRebased)
    fun _ h => settle_processMessage h

/-- From Glamsterdam, a creation from a repaid meter `first` runs as from a fresh meter.

The state must count no fresh slot of an account with a nonce or code, and the address has neither.

The fresh meter has the gas left and the reservoir of `first`, and the fresh message that gas.

The creation from `first` ends as the fresh creation, with the charges of `first` put back. -/
theorem processCreateMessage_rebase
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The meter `first` has an empty reservoir or an empty spill.
    (repaid : first.Repaid)
    -- The message, and the state and the substate that it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate}
    -- The state counts no fresh slot of an account with a nonce or code.
    (noSlots : nonceOrCodeFreshSlots state = ∅)
    -- The creation runs at an address with no nonce or code.
    (hfresh : ¬HasNonceOrCode state message.currentTarget)
    -- The meter `first` holds at most the gas of the message.
    (held : GasMeter.gasHeld first ≤ message.gas) :
    -- The creation from `first` is the fresh creation, with each end rebased on `first`.
    Subtype.val <$> processCreateMessage fork message state substate first held =
      (fun ended => { ended.rebaseTop first message.gas with
          gas := first.rebaseEnd ended.error ended.gas }) <$>
        Subtype.val <$> processCreateMessage fork { message with gas := first.gasLeft } state
          substate (StateGasMeter.start first.gasLeft first.reservoir)
          (StateGasMeter.gasHeld_start_gasLeft first) := by
  refine map_eq_of_endsRebased first message.gas
    (processCreateMessage_endsRebased first held
      fun prepared hprepared _ _ hentered _ withinFresh withinRebased => ?_)
    fun _ h => settle_processCreateMessage h
  -- The preparation gives the address a nonce, and counts no new slot.
  have guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE := by
    rw [(not_hasNonceOrCode_iff.mp hfresh).1]
    decide
  have hnonce : 1 ≤ (prepared.getAccount message.currentTarget).nonce :=
    nonce_prepareCreation (Nat.le_trans (by decide) hfork) guard hprepared
  have hslots : nonceOrCodeFreshSlots prepared = ∅ :=
    (nonceOrCodeFreshSlots_prepareCreation hfresh hprepared).trans noSlots
  exact runFrame_rebased_of_topStart first message.gas hfork repaid
    (topStart_startFrame first hentered hslots fun _ => .inl hnonce) withinFresh
    (startFrame_rebaseTop first message _ _) withinRebased

end EthLib.Execution.Evm
