module

public import EthLib.Execution.Proofs.Evm.Call.RebaseInstructions

/-!
# Proofs: calls and creations on a rebased frame

A call or a creation sends the same message from the rebased frame as from the fresh frame.

The caller resumes alike, unless a refill or a merge takes back spill of the first meter.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address ExceptRel Fork U256)

variable {fork : Fork} (first : StateGasMeter) (gas : Nat)

/-- A result of a step of the run from `first` agrees with that of the fresh run.

The next frames agree, or the two steps send the same message from the rebased caller.

Then the callers that resume from the same child agree, and the fresh one fails with no revert. -/
def RebasedResult : StepResult fork StateGasMeter → StepResult fork StateGasMeter → Prop
  -- The next frames agree.
  | .next fresh, .next after => RebasedFrame first gas fresh after
  -- The caller is the rebased caller, the message is the same, and the resumes agree.
  | .child caller message resume, .child caller' message' resume' =>
    caller' = caller.rebaseTop first gas ∧ message' = message ∧
      ∀ child, NoRevert (resume child) ∧
        ExceptRel (RebasedFrame first gas) (resume child) (resume' child)
  -- A next frame never agrees with a message.
  | _, _ => False

/-! ## The parts of a call -/

/-- The caller of a paid call commutes with the rebase of the frame. -/
theorem callerFrame_rebaseTop (e : Evm fork StateGasMeter) (expandBy : Nat) :
    callerFrame (e.rebaseTop first gas) expandBy =
      (callerFrame e expandBy).rebaseTop first gas := by
  cases e; rfl

/-- The message of a call reads no gas of the frame, so the rebased frame sends the same. -/
theorem callMessage_rebaseTop (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall reservoir : Nat) (e : Evm fork StateGasMeter) :
    callMessage kind call callee subCall reservoir (e.rebaseTop first gas) =
      callMessage kind call callee subCall reservoir e := by
  cases e; rfl

/-- A caller that takes in a child is the rebase, with the meter of the merge into the rebase. -/
theorem incorporateChild_rebaseTop (caller child : Evm fork StateGasMeter) :
    incorporateChild fork (caller.rebaseTop first gas) child =
      { (incorporateChild fork caller child).rebaseTop first gas with
        gas := StateGasMeter.absorb (first.rebase caller.gas) child.gas child.error.isNone } := by
  rw [incorporateChild_eq, incorporateChild_eq]
  cases caller; rfl

/-- A frame agrees with the rebase of `fresh` when it is that rebase with another meter.

Its meter must be the rebased one when the fresh frame takes back no spill of `first`.

A rollback must see it as the rebased one. -/
theorem rebasedFrame_of_eq {fresh after : Evm fork StateGasMeter} {meter : StateGasMeter}
    (hafter : after = { fresh.rebaseTop first gas with gas := meter })
    (commutes : first.spill = 0 ∨ fresh.gas.reservoir = 0 → meter = first.rebase fresh.gas)
    (restores : meter.restore = (first.rebase fresh.gas).restore) :
    RebasedFrame first gas fresh after :=
  hafter ▸ rebasedFrame_of_meter first gas commutes restores

/-- A call that runs no message agrees on the rebased frame, after the refill of a new account.

The refill takes back spill of the first meter only when it leaves a reservoir. -/
theorem skipCall_rebased (e : Evm fork StateGasMeter) (amount subCall reservoir : Nat) :
    ExceptRel (RebasedFrame first gas) (skipCall (refillStateGas e amount) subCall reservoir)
      (skipCall (refillStateGas (e.rebaseTop first gas) amount) subCall reservoir) := by
  unfold skipCall pushWord
  simp only [refillStateGas, Evm.stack_rebaseTop]
  cases e.stack.push 0 with
  | error => rfl
  | ok stack =>
    simp only [Base.ok_bind, Base.pure_eq_ok, ExceptRel.ok_ok]
    refine rebasedFrame_of_eq first gas
      (meter := StateGasMeter.cancel ((first.rebase e.gas).refill amount)
        (.start subCall reservoir)) (by cases e; rfl) (fun h => ?_) ?_
    · have h' : first.spill = 0 ∨ amount ≤ e.gas.spill := h.imp_right fun h =>
        StateGasMeter.le_spill_of_refill (Nat.eq_zero_of_le_zero
          (Nat.le_trans (StateGasMeter.reservoir_le_cancel _ (.start subCall reservoir))
            (Nat.le_of_eq h)))
      rw [StateGasMeter.refill_rebase first _ h', StateGasMeter.cancel_rebase]
      rfl
    · rw [show first.rebase (advance _).gas =
          StateGasMeter.cancel (first.rebase (e.gas.refill amount)) (.start subCall reservoir)
          from rfl]
      exact StateGasMeter.restore_cancel_congr (StateGasMeter.restore_refill_rebase first _ _) _

/-- The meter that a caller resumes with commutes with a rebase when it leaves no reservoir.

It merges a child that succeeded. -/
theorem absorb_rebase_of_reservoir (caller child : StateGasMeter)
    (h : first.spill = 0 ∨ (caller.absorb child true).reservoir = 0) :
    (first.rebase caller).absorb child true = first.rebase (caller.absorb child true) :=
  StateGasMeter.absorb_rebase first caller child
    (h.imp_right fun h => .inr (StateGasMeter.le_spill_of_absorb h))

/-- The meter that a caller resumes with commutes with a rebase when it leaves no reservoir.

It merges a child that failed, then refills the state gas `amount` of a new account. -/
theorem refill_absorb_rebase_of_reservoir (caller child : StateGasMeter) (amount : Nat)
    (h : first.spill = 0 ∨ ((caller.absorb child false).refill amount).reservoir = 0) :
    ((first.rebase caller).absorb child false).refill amount =
      first.rebase ((caller.absorb child false).refill amount) := by
  rw [StateGasMeter.absorb_rebase first caller child (.inr (.inl rfl))]
  exact StateGasMeter.refill_rebase first _ (h.imp_right StateGasMeter.le_spill_of_refill)

/-- A rollback sees the meter that a rebased caller resumes with as the rebased one.

It merges a child that failed, then refills the state gas `amount` of a new account. -/
theorem restore_refill_absorb_rebase (caller child : StateGasMeter) (amount : Nat) :
    (((first.rebase caller).absorb child false).refill amount).restore =
      (first.rebase ((caller.absorb child false).refill amount)).restore := by
  rw [StateGasMeter.absorb_rebase first caller child (.inr (.inl rfl))]
  exact StateGasMeter.restore_refill_rebase first _ _

/-- A caller that resumes from a call agrees on the rebased frame. -/
theorem resumeCall_rebased (caller child : Evm fork StateGasMeter) (newAccount : Nat)
    (outputStart outputSize : U256) :
    ExceptRel (RebasedFrame first gas)
      (resumeCall fork caller newAccount outputStart outputSize child)
      (resumeCall fork (caller.rebaseTop first gas) newAccount outputStart outputSize child) := by
  unfold resumeCall
  rw [incorporateChild_rebaseTop]
  unfold pushWord
  have hinc : (incorporateChild fork caller child).gas =
      StateGasMeter.absorb caller.gas child.gas child.error.isNone := by
    rw [incorporateChild_eq]; rfl
  generalize incorporateChild fork caller child = inc at hinc ⊢
  cases hok : child.error.isNone
  all_goals
    simp only [hok, Bool.false_eq_true, ↓reduceIte, refillStateGas, Evm.stack_rebaseTop] at hinc ⊢
    cases inc.stack.push _
    · rfl
    simp only [Base.ok_bind, Base.pure_eq_ok, ExceptRel.ok_ok]
    refine rebasedFrame_of_eq first gas (by rfl) (fun h => ?_) ?_
  · simp only [advance, hinc] at h ⊢
    exact refill_absorb_rebase_of_reservoir first _ _ _ h
  · simp only [advance, hinc]
    exact restore_refill_absorb_rebase first _ _ _
  · simp only [advance, hinc] at h ⊢
    exact absorb_rebase_of_reservoir first _ _ h
  · simp only [advance, hinc]
    exact StateGasMeter.restore_absorb_rebase first _ _ _

/-- A creator that resumes from a creation agrees on the rebased frame. -/
theorem resumeCreate_rebased (caller child : Evm fork StateGasMeter) (newAccount : Nat)
    (address : Address) :
    ExceptRel (RebasedFrame first gas) (resumeCreate fork caller newAccount address child)
      (resumeCreate fork (caller.rebaseTop first gas) newAccount address child) := by
  unfold resumeCreate
  rw [incorporateChild_rebaseTop]
  unfold pushWord
  have hinc : (incorporateChild fork caller child).gas =
      StateGasMeter.absorb caller.gas child.gas child.error.isNone := by
    rw [incorporateChild_eq]; rfl
  generalize incorporateChild fork caller child = inc at hinc ⊢
  cases hok : child.error.isNone
  all_goals
    simp only [hok, Bool.false_eq_true, ↓reduceIte, refillStateGas, Evm.stack_rebaseTop] at hinc ⊢
    cases inc.stack.push _
    · rfl
    simp only [Base.ok_bind, Base.pure_eq_ok, ExceptRel.ok_ok]
    refine rebasedFrame_of_eq first gas (by rfl) (fun h => ?_) ?_
  · simp only [advance, hinc] at h ⊢
    exact refill_absorb_rebase_of_reservoir first _ _ _ h
  · simp only [advance, hinc]
    exact restore_refill_absorb_rebase first _ _ _
  · simp only [advance, hinc] at h ⊢
    exact absorb_rebase_of_reservoir first _ _ h
  · simp only [advance, hinc]
    exact StateGasMeter.restore_absorb_rebase first _ _ _

/-- A creation that collides agrees on the rebased frame, after the refill of its new account. -/
theorem collision_rebased (e : Evm fork StateGasMeter) (amount : Nat) :
    ExceptRel (RebasedResult first gas)
      (pushWord (refillStateGas e amount) 0 >>= fun evm => .ok (.next (advance evm)))
      (pushWord (refillStateGas (e.rebaseTop first gas) amount) 0 >>= fun evm =>
        .ok (.next (advance evm))) := by
  unfold pushWord
  simp only [refillStateGas, Evm.stack_rebaseTop]
  cases e.stack.push 0 with
  | error => rfl
  | ok stack =>
    simp only [Base.ok_bind, Base.pure_eq_ok, ExceptRel.ok_ok]
    refine rebasedFrame_of_eq first gas (meter := (first.rebase e.gas).refill amount)
      (by cases e; rfl) (fun h => ?_) (StateGasMeter.restore_refill_rebase first _ _)
    exact StateGasMeter.refill_rebase first _ (h.imp_right StateGasMeter.le_spill_of_refill)

/-! ## The step of a call or a creation -/

/-- Two next frames that agree give step results that agree. -/
theorem rebasedResult_next {x y : Except EvmError (Evm fork StateGasMeter)}
    (h : ExceptRel (RebasedFrame first gas) x y) :
    ExceptRel (RebasedResult first gas) (StepResult.next <$> x) (StepResult.next <$> y) :=
  ExceptRel.map h fun h => h

/-- The rest of a call or a creation that keeps its reads agrees on the rebased frame.

The rest of the fresh run must fail with no revert. -/
theorem keepReads_rebasedResult (e : Evm fork StateGasMeter)
    {low high : Except EvmError (StepResult fork StateGasMeter)}
    (h : ExceptRel (RebasedResult first gas) low high) (noRevert : NoRevert low) :
    ExceptRel (RebasedResult first gas) (keepReads e .next low)
      (keepReads (e.rebaseTop first gas) .next high) := by
  cases low with
  | error err =>
    cases high with
    | ok => exact absurd h id
    | error err' =>
      cases (h : err = err')
      unfold keepReads
      have hne : err ≠ .revert := noRevert err rfl
      by_cases aborts : err.aborts <;> simp only [aborts, ↓reduceIte, Bool.false_eq_true,
        ExceptRel.error_error, ExceptRel.ok_ok]
      intro _
      rw [Evm.settleFailure_exceptionalHalt, exceptionalHalt_rebaseTop first gas e hne]
  | ok y =>
    cases high with
    | error => exact absurd h id
    | ok z => exact h

/-- A paid call agrees on the rebased frame: it skips the message, or sends the same one. -/
theorem genericCall_rebased (e : Evm fork StateGasMeter) (message : Message fork)
    (newAccount : Nat) (outputStart outputSize : U256) :
    ExceptRel (RebasedResult first gas)
      (genericCall e message newAccount outputStart outputSize)
      (genericCall (e.rebaseTop first gas) message newAccount outputStart outputSize) := by
  unfold genericCall
  simp only [Evm.message_rebaseTop]
  split
  · exact rebasedResult_next first gas (skipCall_rebased first gas _ _ _ _)
  · refine ExceptRel.ok_ok.mpr ⟨rfl, rfl, fun child => ⟨?_, resumeCall_rebased first gas _ _ _ _ _⟩⟩
    simp only [resumeCall, incorporateChild]
    no_revert

/-- The pops of the operands of a call commute with the rebase of the frame. -/
theorem popCallOperands_rebaseTop (kind : CallKind) (e : Evm fork StateGasMeter) :
    popCallOperands kind (e.rebaseTop first gas) =
      (fun p => (p.1, p.2.rebaseTop first gas)) <$> popCallOperands kind e := by
  unfold popCallOperands popCallValue
  split <;> simp [popWord_rebaseTop, bind_map_left, map_bind, Base.ok_bind]

/-- The access to a delegate commutes with the rebase of the frame. -/
theorem accessDelegation_rebaseTop (e : Evm fork StateGasMeter) (address : Address) (known : Nat) :
    accessDelegation (e.rebaseTop first gas) address known =
      (fun p => (p.1, p.2.rebaseTop first gas)) <$> accessDelegation e address known := by
  unfold accessDelegation bindDelegation
  simp only [Evm.state_rebaseTop]
  cases (e.state.getAccountCode address).mapError EvmError.state with
  | error => rfl
  | ok code =>
    simp only [Base.ok_bind]
    split
    · simp [accessAddress_rebaseTop, checkGas_rebaseTop, recordAccountRead_rebaseTop, map_bind]
    · rfl

/-- The payment of a call commutes with the rebase of the frame. -/
theorem payCall_rebaseTop (kind : CallKind) (call : CallOperands)
    (memoryCost extraGas newAccount : Nat) (e : Evm fork StateGasMeter) :
    payCall kind call memoryCost extraGas newAccount (e.rebaseTop first gas) =
      (fun p => (p.1, p.2.rebaseTop first gas)) <$>
        payCall kind call memoryCost extraGas newAccount e := by
  rw [payCall_eq, payCall_eq]
  split <;> simp [chargeGas_rebaseTop, chargeStateGas_rebaseTop, bind_map_left, map_bind]

/-- The end of a paid call agrees on the rebased frame: it skips, or sends the same message. -/
theorem finishCall_rebased (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (e : Evm fork StateGasMeter) :
    ExceptRel (RebasedResult first gas) (finishCall kind call callee subCall newAccount expandBy e)
      (finishCall kind call callee subCall newAccount expandBy (e.rebaseTop first gas)) := by
  unfold finishCall finishCallUsing
  simp only [Evm.message_rebaseTop, callerFrame_rebaseTop, Evm.state_rebaseTop,
    callMessage_rebaseTop]
  split
  · rfl
  · split
    · exact rebasedResult_next first gas (skipCall_rebased first gas _ _ _ _)
    · exact genericCall_rebased first gas _ _ _ _ _

/-- Each call instruction agrees on the rebased frame. -/
theorem callStep_rebased (kind : CallKind) (e : Evm fork StateGasMeter) :
    ExceptRel (RebasedResult first gas) (callStep kind e)
      (callStep kind (e.rebaseTop first gas)) := by
  rw [callStep_eq, callStep_eq, popCallOperands_rebaseTop, bind_map_left]
  refine ExceptRel.bind_same fun ⟨call, x⟩ _ => ?_
  simp only [Evm.message_rebaseTop, Evm.memory_rebaseTop, accessAddress_rebaseTop]
  split
  · rfl
  -- A pure context fails the same way on both frames when it calls an impure address.
  split
  · rfl
  refine ExceptRel.bind_same fun _ _ => ?_
  simp only [recordAccountRead_rebaseTop]
  refine keepReads_rebasedResult first gas _ ?_ (by
    simp only [accessDelegation, bindDelegation, payCall_eq, finishCall, finishCallUsing,
      genericCall, skipCall]
    no_revert)
  rw [accessDelegation_rebaseTop, bind_map_left]
  refine ExceptRel.bind_same fun ⟨callee, y⟩ _ => ?_
  refine keepReads_rebasedResult first gas _ ?_ (by
    simp only [payCall_eq, finishCall, finishCallUsing, genericCall, skipCall]
    no_revert)
  simp only [Evm.state_rebaseTop]
  rw [payCall_rebaseTop, bind_map_left]
  exact ExceptRel.bind_same fun _ _ => finishCall_rebased first gas _ _ _ _ _ _ _

/-- A call or creation that runs no message and refills nothing commutes with the rebase. -/
theorem skipCall_rebaseTop (e : Evm fork StateGasMeter) (subCall reservoir : Nat) :
    skipCall (e.rebaseTop first gas) subCall reservoir =
      Evm.rebaseTop first gas <$> skipCall e subCall reservoir := by
  unfold skipCall pushWord
  simp only [Evm.stack_rebaseTop]
  cases e.stack.push 0 <;> cases e <;> rfl

/-- A drain of the reservoir commutes with a rebase. -/
theorem drain_rebase (meter : StateGasMeter) :
    GasMeter.drain (first.rebase meter) = first.rebase (GasMeter.drain meter) :=
  rfl

/-- Next frames of a step that commutes with the rebase agree. -/
theorem rebasedResult_next_map (x : Except EvmError (Evm fork StateGasMeter)) :
    ExceptRel (RebasedResult first gas) ((fun after => StepResult.next after) <$> x)
      ((fun after => StepResult.next after) <$> (Evm.rebaseTop first gas <$> x)) := by
  cases x <;> simp [Base.map_ok, Base.map_error, RebasedResult]

/-- A creation sends the same message from the rebased creator, which resumes alike. -/
theorem rebasedResult_create (caller : Evm fork StateGasMeter) (message : Message fork)
    (newAccount : Nat) (address : Address) :
    RebasedResult first gas (.child caller message (resumeCreate fork caller newAccount address))
      (.child (caller.rebaseTop first gas) message
        (resumeCreate fork (caller.rebaseTop first gas) newAccount address)) :=
  ⟨rfl, rfl, fun child => ⟨by simp only [resumeCreate, incorporateChild]; no_revert,
    resumeCreate_rebased first gas caller child newAccount address⟩⟩

/-- A creation that has paid agrees on the rebased frame. -/
theorem launchCreate_rebased (e : Evm fork StateGasMeter) (value : U256) (initCode : ByteArray)
    (scheme : CreateScheme) :
    ExceptRel (RebasedResult first gas) (launchCreate e value initCode scheme)
      (launchCreate (e.rebaseTop first gas) value initCode scheme) := by
  unfold launchCreate launchCreateUsing
  repeat' (first
    | (rw [skipCall_rebaseTop]; exact rebasedResult_next_map first gas _)
    | exact rebasedResult_create first gas _ _ _ _
    | exact collision_rebased first gas _ _
    | (simp only [drain_rebase, Evm.mk_rebaseTop])
    | rebase_top_simp
    | (refine keepReads_rebasedResult first gas _ ?_ (by no_revert))
    | (refine ExceptRel.bind_same fun _ _ => ?_)
    | split)

/-- Each creation instruction agrees on the rebased frame. -/
theorem createStep_rebased (kind : CreateKind) (e : Evm fork StateGasMeter) :
    ExceptRel (RebasedResult first gas) (createStep kind e)
      (createStep kind (e.rebaseTop first gas)) := by
  unfold createStep createStepUsing genericCreateUsing CreateKind.popScheme
  simp only [Evm.message_rebaseTop]
  split
  · rfl
  rw [popWord_rebaseTop, bind_map_left]
  refine ExceptRel.bind_same fun ⟨value, x1⟩ _ => ?_
  rw [popWord_rebaseTop, bind_map_left]
  refine ExceptRel.bind_same fun ⟨start, x2⟩ _ => ?_
  rw [popWord_rebaseTop, bind_map_left]
  refine ExceptRel.bind_same fun ⟨size, x3⟩ _ => ?_
  repeat' (first
    | exact launchCreate_rebased first gas _ _ _ _
    | rebase_top_simp
    | (refine ExceptRel.bind_same fun _ _ => ?_)
    | split)

/-! ## A step -/

/-- A step past the end of the code, which stops the frame, agrees on the rebased frame. -/
theorem stopStep_rebased (e : Evm fork StateGasMeter) :
    ExceptRel (RebasedFrame first gas) (stopStep e) (stopStep (e.rebaseTop first gas)) := by
  unfold stopStep
  rebase_top_step

/-- Each step agrees on the rebased frame.

A frame with code needs a fresh spill that covers the refill of SSTORE.

That need goes away when the first meter has no spill. -/
theorem step_rebased (e : Evm fork StateGasMeter)
    (covered : e.code.size ≠ 0 → RefillCovered first e) :
    ExceptRel (RebasedResult first gas) (step fork e) (step fork (e.rebaseTop first gas)) := by
  unfold step stepWith
  simp only [Evm.pc_rebaseTop, Evm.code_rebaseTop, id]
  split
  · rename_i inCode
    have covered := covered (by omega)
    rcases Op.ofByte fork _ with _ | op
    · rfl
    · simp only [Evm.message_rebaseTop]
      -- A pure context fails the same way on both frames at an opcode it does not admit.
      split
      · rfl
      rcases hrun : instruction fork op with _ | run
      · simp only
        rcases hmsg : messageInstruction fork op with _ | run
        · rfl
        · rcases messageInstruction_eq_some hmsg with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
          · exact callStep_rebased first gas kind e
          · exact createStep_rebased first gas kind e
      · exact rebasedResult_next first gas (instruction_rebased first gas hrun e covered)
  · exact rebasedResult_next first gas (stopStep_rebased first gas e)

end EthLib.Execution.Evm
