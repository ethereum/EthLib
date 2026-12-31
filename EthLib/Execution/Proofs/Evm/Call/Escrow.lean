module

public import EthLib.Execution.Proofs.Evm.Call.AccessesRun
public import EthLib.Execution.Proofs.Evm.Call.Supply

/-!
# Proofs: a message keeps the supply of ether plus the escrow

From Glamsterdam, no step of a message burns ether.

In a frame transaction, an approval of payment moves the escrow out of the balance of the payer.

So the supply plus the escrow that the approval context holds stays the same, by [EIP-8141][e8141].

A message that fails gives back the supply it started from.

[e8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The escrow that an approval context holds, for an escrow `cost`. -/
def escrowOf (cost : Nat) (st : FrameTxState) : Nat :=
  if st.payer.isSome then cost else 0

omit [GasMeter Meter] in
/-- An approval keeps the supply plus the escrow.

An approval of payment moves the escrow out of the balance of the payer, which covers it. -/
theorem attemptApproval_escrow {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    state'.supply + escrowOf view.env.maxCost st' =
      state.supply + escrowOf view.env.maxCost st := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  split at h
  rotate_left
  · simp [pure] at h
  rename_i frame _
  split at h
  · simp [pure] at h
  split at h
  · simp [pure] at h
  split at h
  · simp [pure] at h
  rename_i hcover
  split at h
  · rename_i hpay
    split at h
    · simp [pure] at h
    split at h
    · simp [pure] at h
    split at h
    · simp [pure] at h
    rename_i mid hc
    split at h
    · simp [pure] at h
    rename_i hb
    simp only [pure, ApprovalOutcome.approved.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    -- A payment needs no payer yet, and a balance of the payer that covers the escrow.
    have hnone : st.payer.isSome = false := by
      cases hp : st.payer.isSome
      · rfl
      · exact absurd ⟨hpay, .inl hp⟩ hcover
    have hcost : view.env.maxCost ≤
        (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat :=
      Nat.le_of_not_lt fun hlt => hcover ⟨hpay, .inr (.inr hlt)⟩
    -- The nonce increment keeps every balance, and the escrow lowers the balance of the payer.
    have hsum := TransactionState.supply_setAccountBalance hb
    have hmid : mid.supply = state.supply := TransactionState.supply_incrementNonce hc
    have hbal := TransactionState.balanceOf_incrementNonce hc (view.env.tx.resolveTarget frame)
    have hlt := (state.getAccount (view.env.tx.resolveTarget frame)).balance.isLt
    simp only [escrowOf, hnone, Option.isSome_some, ite_true, BitVec.toNat_ofNat,
      Bool.false_eq_true, ite_false] at hsum ⊢
    unfold TransactionState.balanceOf at hbal hsum
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)] at hsum
    omega
  · simp only [pure, ApprovalOutcome.approved.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    unfold escrowOf
    split <;> rfl

/-- Two approval contexts with the same payer hold the same escrow. -/
theorem escrowOf_congr {cost : Nat} {st st' : FrameTxState} (h : st'.payer = st.payer) :
    escrowOf cost st' = escrowOf cost st := by
  unfold escrowOf
  rw [h]

/-- APPROVE keeps the supply plus the escrow, when the frame view has the escrow `cost`. -/
theorem approveStep_escrow {cost : Nat} {evm after : Evm fork Meter}
    (hq : ∀ view, evm.message.txEnv.frame = some view → view.env.maxCost = cost)
    (h : approveStep evm = .ok after) :
    after.state.supply + escrowOf cost after.substate.frame =
      evm.state.supply + escrowOf cost evm.substate.frame := by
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
  -- A revert keeps the state and the substate.
  split at h
  · cases h
    show e4.state.supply + _ = _
    rw [c.state, c.substate]
  split at h
  · cases h
    show e4.state.supply + _ = _
    rw [c.state, c.substate]
  split at h
  · cases h
    show e4.state.supply + _ = _
    rw [c.state, c.substate]
  · cases h
  · cases h
  -- An approval writes the state and the approval context; its charge of state gas keeps them.
  · rename_i happ
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    have c5 := chargeStateGas_sameContext h5
    cases h
    show e5.state.supply + _ = _
    rw [c5.state]
    rw [c.state, c.substate] at happ
    rw [← hq view (c.message ▸ available_eq_ok hv)]
    exact attemptApproval_escrow happ

/-- Each write of a step other than SELFDESTRUCT keeps the supply plus the escrow, and the block. -/
theorem frameStepRules_escrow (cost : Nat) :
    FrameStepRules fork (fun a b : Evm fork Meter =>
      b.state.supply + escrowOf cost b.substate.frame =
        a.state.supply + escrowOf cost a.substate.frame ∧
      b.state.blockState = a.state.blockState) where
  trans hab hbc := ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩
  static h := ⟨by rw [TransactionState.supply_eq_of_sameOutside h.state, escrowOf_congr h.payer],
    h.blockState⟩
  sstore evm key value state h hr :=
    ⟨by rw [ordinaryStepRules_supply.sstore evm key value state h hr]; rfl,
      stepRules_blockState.sstore evm key value state h hr⟩
  tstore evm key value :=
    ⟨by rw [ordinaryStepRules_supply.tstore evm key value]; rfl,
      stepRules_blockState.tstore evm key value⟩
  vouch evm key value :=
    ⟨by rw [ordinaryStepRules_supply.vouch evm key value]; rfl,
      stepRules_blockState.vouch evm key value⟩
  log log hs hsub hm hc :=
    ⟨by rw [ordinaryStepRules_supply.log log hs hsub hm hc, hsub],
      stepRules_blockState.log log hs hsub hm hc⟩
  incrementNonce evm state hn h :=
    ⟨by rw [ordinaryStepRules_supply.incrementNonce evm state hn h],
      stepRules_blockState.incrementNonce evm state hn h⟩
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨rfl, rfl⟩

/-! ## Messages -/

/-- A message from `state` and `substate` that ends in `ended` keeps the supply plus the escrow.

It keeps the block of the state.

A message that succeeds keeps the supply plus the escrow of its approval context.

A message that fails keeps the supply. -/
def EscrowKept (cost : Nat) (state : TransactionState) (substate : Substate)
    (ended : Evm fork Meter) : Prop :=
  ended.state.blockState = state.blockState ∧
    (ended.error = none → ended.state.supply + escrowOf cost ended.substate.frame =
      state.supply + escrowOf cost substate.frame) ∧
    (ended.error ≠ none → ended.state.supply = state.supply)

/-- The substate that a message enters has the approval context of the substate it is sent with. -/
theorem frame_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    entrySubstate.frame = substate.frame := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- A caller takes in the approval context of a child that succeeds, and keeps its own otherwise. -/
theorem frame_incorporateChild (caller child : Evm fork Meter) :
    (incorporateChild fork caller child).substate.frame =
      if child.error.isNone then child.substate.frame else caller.substate.frame := by
  unfold incorporateChild
  split <;> simp_all

/-- No step but APPROVE replaces a payer that is already set; APPROVE is treated apart. -/
theorem stepRules_payer_kept (A : Address) :
    StepRules fork (fun a b : Evm fork Meter =>
      a.substate.frame.payer = some A → b.substate.frame.payer = some A) where
  trans hab hbc hp := hbc (hab hp)
  static h hp := h.payer.trans hp
  sstore _ _ _ _ _ _ hp := hp
  tstore _ _ _ hp := hp
  vouch _ _ _ hp := hp
  log _ _ hs _ _ hp := by rw [hs]; exact hp
  selfdestruct _ _ h hp := by
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    exact hp
  incrementNonce _ _ _ _ hp := hp
  selfDelegate _ _ _ _ _ _ _ hp := hp
  incorporate h hp := by
    rw [frame_incorporateChild]
    split
    · exact h hp
    · exact hp

/-- A run of a message keeps the payer that its start already holds, through every rollback. -/
theorem RunBurns.payer_kept {A : Address} {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    -- The approval context at the start already names `A` as the payer.
    (hp : start.substate.frame.payer = some A) :
    -- The run ends with the same payer.
    ended.substate.frame.payer = some A := by
  -- A step keeps the payer, since APPROVE refuses once a payer is set.
  have keeps := fun {evm : Evm fork Meter} {result} (stepOk : step fork evm = .ok result) =>
    (stepRules_payer_kept A).step_of_approve (fun _ ha paid =>
      (approveStep_of_payer (by rw [paid]; rfl) ha).2.1.trans paid) stepOk
  induction h with
  | stopped | halt | failedResume | skipPrecompile | verifierSkip | verifierHalt => exact hp
  | precompile _ _ _ hr => exact (staticStep_runPrecompile hr).payer.trans hp
  | next _ hs _ ih => exact ih (keeps hs hp)
  | @child evm caller child after ended message resume middle rest _ hs _ resumed _ ihRun ihTail =>
    apply ihTail
    refine (keeps hs).2 _ _ resumed ?_ hp
    intro hc
    apply ihRun
    unfold BurnStart.child
    split <;> exact hc
  | bodyFrame _ _ _ ih => exact ih hp
  | call entered _ _ ih =>
    have paid := ih (by
      simp only [BurnStart.substate, startFrame, frame_entered entered]
      exact hp)
    unfold rollbackOnError
    split <;> exact paid
  | createRollback _ _ deposit _ _ ih | createKeep _ _ deposit _ ih =>
    rw [(depositCode_cases deposit).1]
    exact ih hp

/-- A successful deposit of code puts back the snapshot and fails.

Or it keeps the error and the supply.

The supply that it keeps is that of the frame of the init code. -/
theorem depositCode_restores {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) :
    (after.state = evm.state.restoreTxState snapshot ∧ after.error ≠ none) ∨
      (after.error = evm.error ∧ after.state.supply = evm.state.supply) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    rename_i herr
    exact .inl ⟨rfl, by simpa [Option.isSome_iff_ne_none] using herr⟩
  split at h
  · -- A deposit of an indicator fails, or points the account to it and keeps the supply.
    cases h
    rcases depositIndicator_eq _ evm _ with ⟨_, -, he⟩ | ⟨-, _, -, he⟩
    · rw [he]
      exact .inl ⟨rfl, nofun⟩
    · rw [he]
      exact .inr ⟨rfl, TransactionState.supply_adoptCode _ _ _⟩
  split at h
  · cases h
    exact .inl ⟨rfl, nofun⟩
  split at h
  · cases h
    exact .inl ⟨rfl, nofun⟩
  split at h
  · split at h <;> cases h
    · exact .inl ⟨rfl, nofun⟩
    · exact .inr ⟨rfl, rfl⟩
  split at h
  · cases h
    exact .inl ⟨rfl, nofun⟩
  obtain ⟨_, hs, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact .inr ⟨rfl, TransactionState.supply_setCode (Base.mapError_ok_iff.mp hs)⟩

/-- A call keeps the supply plus the escrow, after its rollback.

Its frame must keep them, and the block, from the state and the substate that the call enters. -/
theorem escrowKept_rollbackOnError {cost : Nat} {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    {ended : Evm fork Meter} (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : ended.state.supply + escrowOf cost ended.substate.frame =
        entry.supply + escrowOf cost entrySubstate.frame ∧
      ended.state.blockState = entry.blockState) :
    EscrowKept cost state substate (rollbackOnError state ended) := by
  have hp : ended.state.blockState = state.blockState := hrun.2.trans (blockState_entered hentry)
  have he : (rollbackOnError state ended).error = ended.error := by
    unfold rollbackOnError
    split <;> rfl
  refine ⟨(blockState_rollbackOnError state ended).trans hp, fun hnone => ?_, fun herr => ?_⟩
  -- A frame that succeeds is not rolled back.
  · rw [he] at hnone
    unfold rollbackOnError
    rw [ite_eq_right (by simp [hnone]), hrun.1, supply_entered hentry, frame_entered hentry]
  -- A frame that fails rolls back to its snapshot, which gives back the supply of its start.
  · rw [he] at herr
    unfold rollbackOnError
    rw [ite_eq_left (Option.isSome_iff_ne_none.mpr herr)]
    exact TransactionState.supply_restoreTxState hp

/-- A creation keeps the supply plus the escrow, when the call of its init code does.

Its preparation keeps the supply.

The deposit of code fails back to the snapshot, or keeps the supply. -/
theorem escrowKept_depositCode {cost : Nat} {state prepared : TransactionState}
    {substate : Substate} {address : Address} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state address = .ok prepared)
    (hm : EscrowKept cost prepared substate evm) (hd : depositCode fork state evm = .ok after) :
    EscrowKept cost state substate after := by
  have hpar : evm.state.blockState = state.blockState := hm.1.trans (blockState_prepareCreation hp)
  have hsub := (depositCode_cases hd).1
  have hsp := supply_prepareCreation hp
  refine ⟨(blockState_depositCode hd).trans hpar, fun hnone => ?_, fun herr => ?_⟩
  · rcases depositCode_restores hd with ⟨-, hfail⟩ | ⟨he, hs⟩
    · exact absurd hnone hfail
    · rw [hs, hsub, hm.2.1 (he ▸ hnone), hsp]
  · rcases depositCode_restores hd with ⟨hs, -⟩ | ⟨he, hs⟩
    · rw [hs]
      exact TransactionState.supply_restoreTxState hpar
    · rw [hs, hm.2.2 (he ▸ herr), hsp]

/-- A caller that takes in a child that keeps the supply plus the escrow keeps them too. -/
theorem escrow_incorporateChild {cost : Nat} {caller ended : Evm fork Meter}
    (h : EscrowKept cost caller.state caller.substate.child ended) :
    (incorporateChild fork caller ended).state.supply +
        escrowOf cost (incorporateChild fork caller ended).substate.frame =
      caller.state.supply + escrowOf cost caller.substate.frame ∧
      (incorporateChild fork caller ended).state.blockState = caller.state.blockState := by
  rw [state_incorporateChild, frame_incorporateChild]
  refine ⟨?_, h.1⟩
  cases he : ended.error with
  -- A child that succeeds passes on its approval context, which it started from the caller's.
  | none => exact h.2.1 he
  -- A child that fails gives back the supply, and the caller keeps its approval context.
  | some e =>
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
    rw [h.2.2 (by rw [he]; exact nofun)]

/-- From Glamsterdam, every call and creation that returns a frame keeps the supply plus the escrow.

The escrow is `cost`, which every frame view of the transaction holds as its escrow.

A message that succeeds keeps the supply plus the escrow of its approval context.

A message that fails keeps the supply, and every message keeps the block of the state.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
theorem processMessage_escrow [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork) (cost : Nat)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        (∀ view, message.txEnv.frame = some view → view.env.maxCost = cost) →
        EscrowKept cost state substate ended.val) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        (∀ view, message.txEnv.frame = some view → view.env.maxCost = cost) →
        EscrowKept cost state substate ended.val) :=
  (frameStepRules_escrow (fork := fork) (Meter := Meter) cost).processMessage_of_incorporate
    -- From Glamsterdam, SELFDESTRUCT keeps the supply and the approval context.
    (fun _ _ h => by
      obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
      exact ⟨congrArg (· + _) ((supplyLe_finishSelfdestruct h).2.2 (.inl hfork)),
        stepRules_blockState.selfdestruct _ _ h⟩)
    (Q := fun frame => ∀ view, frame = some view → view.env.maxCost = cost)
    (fun hq h => ⟨approveStep_escrow hq h, blockState_approveStep h⟩)
    (M := fun _ state substate _ ended => EscrowKept cost state substate ended)
    (fun hentry hrun => escrowKept_rollbackOnError hentry hrun)
    (fun hp hm hd => escrowKept_depositCode hp hm hd)
    (fun h => escrow_incorporateChild h) n

/-- From Glamsterdam, a call that returns a frame keeps the supply plus the escrow.

Every frame view of the transaction must hold the escrow `cost`. -/
theorem escrowKept_processMessage [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork)
    {cost : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (hcost : ∀ view, message.txEnv.frame = some view → view.env.maxCost = cost) :
    EscrowKept cost state substate ended.val :=
  (processMessage_escrow hfork cost message.gas).1 message state substate meter held rfl ended h
    hcost

/-- From Glamsterdam, a creation that returns a frame keeps the supply plus the escrow.

Every frame view of the transaction must hold the escrow `cost`. -/
theorem escrowKept_processCreateMessage [LawfulGasMeter Meter] (hfork : .glamsterdam ≤ fork)
    {cost : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (hcost : ∀ view, message.txEnv.frame = some view → view.env.maxCost = cost) :
    EscrowKept cost state substate ended.val :=
  (processMessage_escrow hfork cost message.gas).2 message state substate meter held rfl ended h
    hcost

end EthLib.Execution.Evm
