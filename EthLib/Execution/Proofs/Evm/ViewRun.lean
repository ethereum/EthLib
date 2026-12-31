module

public import EthLib.Execution.Proofs.Evm.ViewStep
import EthLib.Execution.Proofs.Evm.Call.MessageCall

/-!
# Frame views and recorded reads throughout a message call

A change to the view and earlier reads commutes with calls at every depth.

Source: [EIP-8141, Introspection][eip].

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm.ViewReadMap

open EthLib.Execution.State
open EthLib.Base (Address Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] (v : ViewReadMap)

private theorem checkSignerCode_eq (signer : Address) (e : Evm fork Meter) :
    checkSignerCode signer (v.evm e) = v.evm <$> checkSignerCode signer e := by
  simp only [checkSignerCode, accessAddress_evm, chargeGas_evm]
  cases chargeGas (accessAddress e signer).2 (externalBaseCost fork (accessAddress e signer).1)
  · rfl
  rename_i paid
  have code (s : TransactionState) :
      (v.reads.state s).getAccountCode signer = s.getAccountCode signer := rfl
  simp only [evm, message, ViewMap.message, recordAccountRead, Functor.map, Except.map,
    ReadMap.recordAccountRead_state, code, bind, Except.bind]
  split
  · rfl
  split
  · rfl
  by_cases h : (paid.state.recordAccountRead signer).getVouchStorage signer
      (Precompiles.Ecrecover.vouchSlot e.message.calldata) ≠ 0
  · erw [ite_eq_left h, ite_eq_left h]
    rfl
  · erw [ite_eq_right h, ite_eq_right h]
    rfl

private theorem runPrecompile_eq (address : Nat) (e : Evm fork Meter) :
    runPrecompile fork address (v.evm e) =
      Option.map v.evm <$> runPrecompile fork address e := by
  simp only [runPrecompile, evm, message, ViewMap.message]
  split
  · rfl
  · rfl
  split
  · rfl
  rename_i output _ _ gas _
  split
  · split
    · rename_i signer _
      have h := v.checkSignerCode_eq signer
        { e with gas, running := false, output }
      erw [h]
      cases checkSignerCode signer { e with gas, running := false, output } <;> rfl
    · rfl
  · rfl

private theorem depositCode_eq (s : TransactionState) (e : Evm fork Meter) :
    depositCode fork (v.reads.state s) (v.evm e) = v.evm <$> depositCode fork s e := by
  have pending : pendingIndicator fork (v.evm e) = pendingIndicator fork e := rfl
  have err : (v.evm e).error = e.error := rfl
  simp only [depositCode, pending, err]
  split
  · rfl
  split
  · simp only [depositIndicator, evm, message, ViewMap.message, ReadMap.adoptCode_state]
    split
    · rfl
    split <;> rfl
  simp only [evm, message, ViewMap.message, ReadMap.setCode_state, Base.map_mapError,
    bind_map_left]
  dsimp only [bind, Except.bind, pure, Except.pure]
  repeat' first | rfl | split | contradiction

private theorem rollback_eq (s : TransactionState) (e : Evm fork Meter) :
    rollbackOnError (v.reads.state s) (v.evm e) = v.evm (rollbackOnError s e) := by
  dsimp only [rollbackOnError, evm]
  split <;> rfl

variable [LawfulGasMeter Meter]

private theorem runFrame_eq
    -- The gas bound and the runner of child messages below that bound.
    {bound : Nat} {run : MessageRunner fork Meter bound}
    -- Each child run commutes with the changes to the view and recorded reads.
    (children : ∀ caller msg lt,
      run (v.evm caller) (v.message msg) lt = v.ended <$> run caller msg lt)
    -- The initial frame holds at most the bound.
    (e : Evm fork Meter) (held : GasMeter.gasHeld e.gas ≤ bound) :
    -- Changing the view and earlier reads before the run equals changing them at the end.
    runFrame (step fork) (step_decreases fork) bound run (v.evm e) held =
      v.evm <$> runFrame (step fork) (step_decreases fork) bound run e held := by
  -- Each step decreases the measure, including the step that resumes after a child.
  induction he : measure e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  subst he
  cases hr : e.running with
  | false =>
    have hr' : (v.evm e).running = false := hr
    erw [runFrame_of_running_eq_false hr', runFrame_of_running_eq_false hr]
    rfl
  | true =>
  have hr' : (v.evm e).running = true := hr
  have same := v.step_related e
  cases ha : step fork e <;> cases hb : step fork (v.evm e) <;>
    simp only [ha, hb, Steps, Base.ExceptRel] at same
  · rename_i err _
    subst same
    cases h : err.aborts
    · erw [runFrame_of_step_eq_error hr' hb h, runFrame_of_step_eq_error hr ha h]
      rfl
    · erw [runFrame_of_step_eq_abort hr' hb h, runFrame_of_step_eq_abort hr ha h]
      rfl
  cases same with
  | next after =>
    erw [runFrame_of_step_eq_next hr' hb, runFrame_of_step_eq_next hr ha]
    exact ih _ (step_decreases fork hr ha) _ _ rfl
  | child caller msg resume resume' commutes =>
    have lower := step_decreases fork hr ha
    have lt := Nat.lt_of_lt_of_le lower.1 held
    have hchild := children caller msg lt
    cases h : run caller msg lt with
    | error err =>
      rw [h] at hchild
      erw [runFrame_of_runChild_eq_error hr' hb lt hchild, runFrame_of_runChild_eq_error hr ha lt h]
      rfl
    | ok child =>
      rw [h] at hchild
      have hx := commutes child.val
      cases hy : resume child.val with
      | error err =>
        rw [hy] at hx
        cases ab : err.aborts
        · erw [runFrame_of_step_eq_child_error hr' hb lt hchild hx ab,
            runFrame_of_step_eq_child_error hr ha lt h hy ab]
          rfl
        · erw [runFrame_of_step_eq_child_abort hr' hb lt hchild hx ab,
            runFrame_of_step_eq_child_abort hr ha lt h hy ab]
          rfl
      | ok after =>
        rw [hy] at hx
        erw [runFrame_of_step_eq_child hr' hb lt hchild hx, runFrame_of_step_eq_child hr ha lt h hy]
        exact ih _ (lower.2 child.val after child.property hy) _ _ rfl

private theorem map_commutes {α : Type} {x y : Except EvmError α}
    {f g : α → α} (commute : ∀ a, f (g a) = g (f a)) (same : y = g <$> x) :
    Except.map f y = g <$> Except.map f x := by
  rw [same]
  cases x with
  | error _ => rfl
  | ok a => exact congrArg Except.ok (commute a)

private theorem bind_commutes {α β : Type} {f g : α → Except EvmError β}
    {x y : Except EvmError α} {change : β → β} {before : α → α}
    (hx : y = before <$> x) (same : ∀ a, g (before a) = change <$> f a) :
    (y >>= g) = change <$> (x >>= f) := by
  rw [hx]
  cases x with
  | error _ => rfl
  | ok a => exact same a

private theorem if_bind_commutes {α β : Type} {f g : α → Except EvmError β}
    {p : Prop} [Decidable p] {x y x' y' : Except EvmError α} {change : β → β} {before : α → α}
    (hx : x' = before <$> x) (hy : y' = before <$> y)
    (same : ∀ a, g (before a) = change <$> f a) :
    (if p then x' >>= g else y' >>= g) = change <$> (if p then x >>= f else y >>= f) := by
  split
  · exact bind_commutes hx same
  · exact bind_commutes hy same

private theorem start_eq (s : TransactionState) (m : Message fork) :
    startState fork (v.message m) (v.reads.state s) = v.reads.state (startState fork m s) := by
  simp only [startState, TransactionState.touchAccount, apply_ite v.reads.state]
  exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)

private theorem prepare_eq (s : TransactionState) (a : Address) :
    prepareCreation fork (v.reads.state s) a = v.reads.state <$> prepareCreation fork s a := by
  have mark (s : TransactionState) :
      (v.reads.state s).markAccountCreated a = v.reads.state (s.markAccountCreated a) := rfl
  simp only [prepareCreation, ReadMap.destroyStorage_state, mark, ReadMap.incrementNonce_state,
    Base.map_mapError, apply_ite (Functor.map _)]
  rfl

private theorem process_eq
    -- Induct on the gas of the message.
    (n : Nat) :
    -- For any message with this much gas, consider both ways to run it.
    ∀ m : Message fork, m.gas = n →
      -- In a call, only the final view and recorded reads change.
      (∀ s sub (meter : Meter) held,
        processMessage fork (v.message m) (v.reads.state s) sub meter held =
          v.ended <$> processMessage fork m s sub meter held) ∧
      -- In a creation, this still holds after the code deposit.
      (∀ s sub (meter : Meter) held,
        processCreateMessage fork (v.message m) (v.reads.state s) sub meter held =
          v.ended <$> processCreateMessage fork m s sub meter held) := by
  -- A creation runs its init code with the same bound.
  --
  -- Every message that the code sends has a smaller gas bound.
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m gas
  have call : ∀ s sub (meter : Meter) held,
      processMessage fork (v.message m) (v.reads.state s) sub meter held =
        v.ended <$> processMessage fork m s sub meter held := by
    intro s sub meter held
    erw [processMessage_unfold, processMessage_unfold fork m]
    apply map_commutes
    · intro a
      exact Subtype.ext (v.rollback_eq s a.val)
    -- The transfer moves the same value and emits the same logs.
    apply if_bind_commutes (before := v.reads.state)
    · simp only [start_eq, ReadMap.moveEther_state, Base.map_mapError]
      rfl
    · rw [v.start_eq]
      rfl
    intro state
    let logs := if m.shouldTransferValue ∧ m.value ≠ 0 then
        { sub with
          logs := pushTransferLog fork sub.logs m.caller m.currentTarget m.value
          simulatedLogs := pushSimulatedTransferLog fork sub.simulatedLogs
            m.caller m.currentTarget m.value m.isCallCode }
      else sub
    let e := startFrame m state logs meter
    have hcode : (v.message m).codeAddress = m.codeAddress := rfl
    have hd : (v.message m).disablePrecompiles = m.disablePrecompiles := rfl
    have hp : precompileAddress fork (v.message m) = precompileAddress fork m := rfl
    erw [hcode, hd, hp]
    cases m.codeAddress.filter (isProtocolVerifier fork) with
    | some address => cases m.disablePrecompiles <;> rfl
    | none =>
    cases precompileAddress fork m with
    | some address =>
      cases m.disablePrecompiles
      · have h := v.runPrecompile_eq address e
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> rename_i hx <;> erw [hx] at h
        all_goals symm
        all_goals split <;> rename_i hy <;> erw [hy] at h
        all_goals cases h <;> rfl
      · rfl
    | none =>
      -- Calls and creations start from the same state and child substate.
      let run : MessageRunner fork Meter m.gas := fun caller child _ =>
        match child.target with
        | some _ => processMessage fork child caller.state caller.substate.child
        | none => processCreateMessage fork child caller.state caller.substate.child
      have children : ∀ caller child lt,
          run (v.evm caller) (v.message child) lt = v.ended <$> run caller child lt := by
        intro caller child lt
        have h := ih child.gas (gas ▸ lt) child rfl
        have target : (v.message child).target = child.target := rfl
        simp only [run, target]
        cases child.target
        · exact h.2 _ _ _ _
        · exact h.1 _ _ _ _
      have h := v.runFrame_eq children e held
      dsimp only [message]
      split <;> rename_i hx <;> erw [hx] at h
      all_goals symm
      all_goals split <;> rename_i hy <;> erw [hy] at h
      all_goals cases h <;> rfl
  -- A creation deposits the output after the call returns.
  refine ⟨call, ?_⟩
  intro s sub meter held
  erw [processCreateMessage_unfold, processCreateMessage_unfold fork m]
  apply bind_commutes (v.prepare_eq s m.currentTarget)
  intro state
  rw [call]
  cases processMessage fork m state sub meter held with
  | error _ => rfl
  | ok a =>
    simp only [bind, Except.bind, Base.map_ok, ended]
    have h := v.depositCode_eq s a.val
    split <;> rename_i hx <;> erw [hx] at h
    all_goals symm
    all_goals split <;> rename_i hy <;> erw [hy] at h
    all_goals cases h <;> rfl

/-- Changing the view and earlier reads commutes with a message call. -/
theorem processMessage_map
    (m : Message fork) (s : TransactionState) (sub : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ m.gas) :
    processMessage fork (v.message m) (v.reads.state s) sub meter held =
      v.ended <$> processMessage fork m s sub meter held :=
  (v.process_eq m.gas m rfl).1 s sub meter held

end EthLib.Execution.Evm.ViewReadMap

namespace EthLib.Execution.Evm.ViewMap

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] (v : ViewMap)
variable [LawfulGasMeter Meter]

/-- Changing the view before a message call changes only the view of the final machine. -/
theorem processMessage_message
    (m : Message fork) (s : TransactionState) (sub : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ m.gas) :
    processMessage fork (v.message m) s sub meter held =
      v.ended <$> processMessage fork m s sub meter held :=
  v.toViewReadMap.processMessage_map m s sub meter held

end EthLib.Execution.Evm.ViewMap

namespace EthLib.Execution.State.ReadMap

open EthLib.Base (Fork)
open EthLib.Execution.Evm

private def preserveView (r : ReadMap) : ViewReadMap where
  map := _root_.id
  index_map _ := rfl
  mode_target_map w := by
    cases h : w.frame? with
    | none => exact .inl ⟨rfl, h⟩
    | some f => exact .inr ⟨f, f, rfl, h, rfl, rfl⟩
  attemptApproval_map _ _ _ _ _ _ := rfl
  txParam_map _ _ _ := rfl
  frameParam_map _ _ _ _ := rfl
  frameData_map _ _ := rfl
  hasClaim_map _ _ _ := rfl
  reads := r

private theorem preserveView_message (r : ReadMap) {fork : Fork} (m : Message fork) :
    (preserveView r).message m = m := by
  simp only [ViewReadMap.message, ViewMap.message, preserveView, Option.map_id, id_eq]

/-- A change to earlier reads carries through a call, including its children and any rollback. -/
theorem processMessage_state (r : ReadMap) {fork : Fork} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter]
    (m : Message fork) (s : TransactionState) (sub : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ m.gas) :
    processMessage fork m (r.state s) sub meter held =
      (fun e => ⟨{ e.val with state := r.state e.val.state }, e.property⟩) <$>
        processMessage fork m s sub meter held := by
  have h := (preserveView r).processMessage_map m s sub meter held
  have f : (preserveView r).ended (fork := fork) (Meter := Meter) (bound := m.gas) =
      fun e => ⟨{ e.val with state := r.state e.val.state }, e.property⟩ := by
    funext e
    apply Subtype.ext
    simp only [ViewReadMap.ended, ViewReadMap.evm, preserveView_message]
    rfl
  rw [f] at h
  refine Eq.trans ?_ h
  simp only [ViewReadMap.message, ViewMap.message, preserveView]
  have frames : m.txEnv.frame.map _root_.id = m.txEnv.frame := by
    cases m.txEnv.frame <;> rfl
  let call : Option FrameView →
      Except EvmError { e : Evm fork Meter // GasMeter.gasHeld e.gas ≤ m.gas } :=
    fun frame => processMessage fork { m with txEnv := { m.txEnv with frame } }
      (r.state s) sub meter held
  exact congrArg call frames.symm

end EthLib.Execution.State.ReadMap
