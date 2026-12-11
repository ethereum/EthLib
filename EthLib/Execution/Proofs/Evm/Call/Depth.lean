module

public import EthLib.Execution.Proofs.Evm.Call.MemoryPaid
public import EthLib.Execution.Proofs.Evm.Call.ObserveMap
public import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: every frame of a run has a depth of at most 1024

A call or a creation runs its message one level below its frame, and only within the limit.

So every frame that an observer sees in a run that succeeds has a depth of at most 1024.

A record that an observer keeps then needs to hold only of such frames.

Every such frame also holds at most the gas of its message, with the price of its memory.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {σ : Type}

/-! ## The depth of the messages that a step sends -/

omit [LawfulGasMeter Meter] in
/-- The end of a call instruction sends only a message within the depth limit. -/
private theorem depth_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) : message.depth ≤ STACK_DEPTH_LIMIT := by
  unfold Evm.finishCall finishCallUsing at h
  split at h
  · cases h
  simp only at h
  split at h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
    cases hc
  · unfold Evm.genericCall at h
    split at h
    · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
      cases hc
    · rename_i within
      cases h
      -- The child is one level below the caller frame, which the check bounds.
      simp only [callMessage]
      exact Nat.le_of_not_gt within

omit [LawfulGasMeter Meter] in
/-- A step of a call instruction sends only a message within the depth limit. -/
private theorem depth_callStep {kind : CallKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    message.depth ≤ STACK_DEPTH_LIMIT := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨⟨callee, e4⟩, -, h⟩ := Base.bind_ok_iff.mp h
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨_, hc⟩
    · obtain ⟨⟨subCall, e5⟩, -, h⟩ := Base.bind_ok_iff.mp h
      exact depth_finishCall h
    · cases hc
  · cases hc

omit [LawfulGasMeter Meter] in
/-- A launch of a creation sends only a message within the depth limit.

The charges between its check of the depth and the message keep the message of the frame. -/
private theorem depth_launchCreate {evm caller : Evm fork Meter} {value : Base.U256}
    {initCode : ByteArray} {salt : Option Base.U256} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : launchCreate evm value initCode salt = .ok (.child caller message resume)) :
    message.depth ≤ STACK_DEPTH_LIMIT := by
  unfold Evm.launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
    cases hc
  rename_i hcheck
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨_, hc⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    split at hr
    · cases hr
      -- The two charges keep the message whose depth the launch checked.
      have c2 : StaticStep
          (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) e2 :=
        ((staticStep_accessAddress _ address).trans (staticStep_recordAccountRead _ address)).trans
          (.of_sameContext ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
      have m2 : e2.message = evm.message := c2.message
      dsimp only
      rw [m2]
      exact Nat.le_of_not_gt fun hgt => hcheck (.inr (.inr hgt))
    · obtain ⟨_, -, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
  · cases hc

omit [LawfulGasMeter Meter] in
/-- A step of CREATE or CREATE2 sends only a message within the depth limit. -/
private theorem depth_createStep {create2 : Bool} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep create2 evm = .ok (.child caller message resume)) :
    message.depth ≤ STACK_DEPTH_LIMIT := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, launched⟩ := createStep_eq_ok h
  exact depth_launchCreate launched

omit [LawfulGasMeter Meter] in
/-- An instruction that may send a message sends only one within the depth limit. -/
private theorem depth_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok (.child caller message resume)) : message.depth ≤ STACK_DEPTH_LIMIT := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact depth_callStep h
  · exact depth_createStep h

omit [LawfulGasMeter Meter] in
/-- Each message that a successful step sends is within the depth limit.

So the depth check on entry to a message that a step sends never fails. -/
theorem depth_le_of_step_eq_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.depth ≤ STACK_DEPTH_LIMIT := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
        cases hc
      · split at h
        · exact depth_messageInstruction (by assumption) h
        · cases h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
    cases hc

/-! ## A run of a frame -/

/-- An observed run of a frame with `G` keeps an invariant that the record keeps at such frames.

Assume that the record keeps the invariant at each such frame, and at the end of every message.

Assume that `G` passes to the next frame, and to a caller resuming after a message ending by `E`.

Assume that each message that such a frame sends keeps the invariant, and ends by `E`. -/
private theorem runFrameWith_frames (G : Evm fork Meter → Prop)
    (E : Evm fork Meter → Message fork → Evm fork Meter → Prop) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, G evm → inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (next : ∀ {evm after}, G evm → evm.running = true → step fork evm = .ok (.next after) →
      G after)
    (resumes : ∀ {evm caller message resume child after}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → E caller message child →
      resume child = .ok after → G after)
    {bound : Nat} {runChild : MessageRunnerIn (StateT σ (Except EvmError)) fork Meter bound}
    (children : ∀ evm caller (message : Message fork) resume lt s r, G evm →
      evm.running = true → step fork evm = .ok (.child caller message resume) → inv s →
      runChild caller message lt s = .ok r → inv r.2 ∧ E caller message r.1.val)
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound) (holds : G evm) {s : σ}
    (start : inv s)
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × σ}
    (run : runFrameWith (fun event => modify (f event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    inv r.2 := by
  induction h : measure evm using Nat.strongRecOn generalizing evm s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (f event)) (step fork)
    (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      exact keeps _ _ _ holds start
    · rename_i after
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      exact ih _ (step_decreases fork running hs) _ _ (next holds running hs)
        (keeps _ _ _ holds start) run rfl
    · rename_i caller message resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      have mid := keeps evm (.ok (.child caller message resume)) s holds start
      cases hr : runChild caller message lt (f (.step evm (.ok (.child caller message resume))) s)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, s'⟩ := a
      obtain ⟨back, ended⟩ := children _ _ _ _ _ _ _ holds running hs mid hr
      have back := ends child s' back
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact back
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        exact ih _ ((step_decreases fork running hs).2 child _ used hres) _ _
          (resumes holds running hs ended hres) back run rfl
  · simp only [running] at hm
    subst hm
    cases run
    exact start

/-! ## A run of a message and of a creation -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A run of a precompile, whose two branches return at once, keeps the state of the record. -/
private theorem precompile_match_state {α : Type} {x : Option (Evm fork Meter)}
    {g : (after : Evm fork Meter) → x = some after → α} {b : x = none → α} {s : σ} {r : α × σ}
    (h : processMessageWith.match_1 fork (fun _ => StateT σ (Except EvmError) α) x
      (fun after h => StateT.pure (g after h)) (fun h => StateT.pure (b h)) s = .ok r) :
    r.2 = s := by
  cases x <;> cases h <;> rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A deposit of code, which fails or returns at once, keeps the state of the record. -/
private theorem deposit_match_state {α : Type} {x : Except EvmError (Evm fork Meter)}
    {g : (after : Evm fork Meter) → x = .ok after → α} {s : σ} {r : α × σ}
    (h : processCreateMessageWith.match_1 fork (fun _ => StateT σ (Except EvmError) α) x
      (fun e _ => throw e) (fun after h => StateT.pure (g after h)) s = .ok r) :
    r.2 = s := by
  cases x <;> cases h <;> rfl

omit [LawfulGasMeter Meter] in
/-- A message starts with aligned memory, and a potential of at most its gas. -/
private theorem startFrame_paid {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} (held : GasMeter.gasHeld meter ≤ message.gas) :
    (startFrame message state substate meter).memory.size % 32 = 0 ∧
      framePotential (startFrame message state substate meter) ≤
        (startFrame message state substate meter).message.gas := by
  refine ⟨rfl, ?_⟩
  rw [framePotential_startFrame]
  exact held

/-- An observed call ends with a potential of at most the gas of its message. -/
private theorem framePotential_processMessageWith {f : RunEvent fork Meter → σ → σ}
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {s : σ}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (h : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    framePotential r.1.val ≤ message.gas := by
  have e := processMessageWith_modify f message state substate meter held s
  rw [h] at e
  exact Nat.le_trans (processMessage_framePotential e.symm) held

/-- An observed creation ends with a potential of at most the gas of its message. -/
private theorem framePotential_processCreateMessageWith {f : RunEvent fork Meter → σ → σ}
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {s : σ}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (h : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    framePotential r.1.val ≤ message.gas := by
  have e := processCreateMessageWith_modify f message state substate meter held s
  rw [h] at e
  exact Nat.le_trans (processCreateMessage_framePotential e.symm) held

/-- An observed run that succeeds keeps an invariant that the record keeps at frames with `G`.

Assume that a call starts with `L` of its message, state, substate and meter.

A creation starts with `L` of the state that its preparation gives.

Assume that the first frame has `G`, and that each step and each resume keep `G`.

Assume that each message that a frame with `G` sends starts with `L`, and ends by `E`. -/
theorem process_inv_of_frames
    (L : Message fork → TransactionState → Substate → Meter → Prop) (G : Evm fork Meter → Prop)
    (E : Evm fork Meter → Message fork → Evm fork Meter → Prop) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, G evm → inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The first frame of a message that selects no precompile has `G`.
    (starts : ∀ {message state substate meter entry entrySubstate},
      L message state substate meter →
      Entered fork message state substate entry entrySubstate →
      precompileAddress fork message = none → G (startFrame message entry entrySubstate meter))
    (next : ∀ {evm after}, G evm → evm.running = true → step fork evm = .ok (.next after) →
      G after)
    (resumes : ∀ {evm caller message resume child after}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → E caller message child →
      resume child = .ok after → G after)
    -- A call or a creation that a frame with `G` sends starts with `L`.
    (launchCall : ∀ {evm caller message resume}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → message.target ≠ none →
      L message caller.state caller.substate.child (GasMeter.start message.gas message.reservoir))
    (launchCreate : ∀ {evm caller message resume prepared}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → message.target = none →
      prepareCreation fork caller.state message.currentTarget = .ok prepared →
      L message prepared caller.substate.child (GasMeter.start message.gas message.reservoir))
    -- The message that a caller sends ends by `E`.
    (callEnds : ∀ {caller : Evm fork Meter} {message : Message fork} {held} {s : σ} {r},
      message.target ≠ none →
      processMessageWith (M := StateT σ (Except EvmError)) fork (fun event => modify (f event))
        message caller.state caller.substate.child
        (GasMeter.start message.gas message.reservoir) held s = .ok r →
      E caller message r.1.val)
    (createEnds : ∀ {caller : Evm fork Meter} {message : Message fork} {held} {s : σ} {r},
      message.target = none →
      processCreateMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message caller.state caller.substate.child
        (GasMeter.start message.gas message.reservoir) held s = .ok r →
      E caller message r.1.val) :
    ∀ message : Message fork,
      (∀ state substate (meter : Meter) held s r, L message state substate meter → inv s →
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      (∀ state substate (meter : Meter) held s r,
        (∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
          L message prepared substate meter) → inv s →
        processCreateMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) := by
  -- The induction runs on the gas of the message, which each child message lowers.
  suffices ∀ n, ∀ message : Message fork, message.gas = n →
      (∀ state substate (meter : Meter) held s r, L message state substate meter → inv s →
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      (∀ state substate (meter : Meter) held s r,
        (∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
          L message prepared substate meter) → inv s →
        processCreateMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) from
    fun message => this _ message rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Meter) held s r, L message state substate meter →
      inv s → processMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message state substate meter held s =
          .ok r → inv r.2 := by
    intro state substate meter held s r launched start run
    rw [processMessageWith] at run
    obtain ⟨r', run, hr⟩ := Base.stateT_map_eq_ok run
    rw [hr]
    dsimp only at run
    split at run
    case' isTrue =>
      cases hmv : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value
      case' error =>
        simp [hmv, liftExcept, Except.mapError, bind, StateT.bind, throw, throwThe,
          MonadExceptOf.throw, StateT.lift, Except.bind] at run
      simp only [hmv, liftExcept, Except.mapError, pure, bind, StateT.bind,
        StateT.pure, Except.bind, Except.pure] at run
    case' isFalse =>
      simp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at run
    -- Either way, the precompile runs no observer, and a frame of code runs the observed loop.
    all_goals
      rcases hp : precompileAddress fork message with _ | address
      · simp only [hp] at run
        refine runFrameWith_frames (bound := message.gas) G E inv f keeps ends next resumes
          (fun evm caller child resume lt s' r'' holds running hs st h => ?_) _ held ?_
          start run
        · have lt' : child.gas < n := gas ▸ lt
          cases ht : child.target <;> simp only [ht] at h
          · exact ⟨(ih _ lt' child rfl).2 _ _ _ _ _ _
              (fun _ prepared => launchCreate holds running hs ht prepared) st h,
              createEnds ht h⟩
          · exact ⟨(ih _ lt' child rfl).1 _ _ _ _ _ _
              (launchCall holds running hs (by simp [ht])) st h,
              callEnds (by simp [ht]) h⟩
        · first
            | exact starts launched (.inr ⟨‹_›, hmv, rfl⟩) hp
            | exact starts launched (.inl ⟨‹_›, rfl, rfl⟩) hp
      · simp only [hp] at run
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd] at run
          cases run
          exact start
        · rw [ite_eq_right hd] at run
          rw [precompile_match_state run]
          exact start
  refine ⟨call, ?_⟩
  intro state substate meter held s r launched start run
  rw [processCreateMessageWith] at run
  cases hpc : prepareCreation fork state message.currentTarget
  · simp [hpc, liftExcept, bind, StateT.bind, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, Except.bind] at run
  rename_i prepared
  simp only [hpc, liftExcept, pure, bind, StateT.bind, StateT.pure, Except.bind,
    Except.pure] at run
  cases hpm : processMessageWith (M := StateT σ (Except EvmError)) fork
    (fun event => modify (f event)) message prepared substate meter held s
  · rw [hpm] at run
    cases run
  rename_i ended
  obtain ⟨⟨evm, used⟩, s'⟩ := ended
  rw [hpm] at run
  have back : inv s' := call _ _ _ _ _ _ (launched _ hpc) start hpm
  dsimp only at run
  rw [deposit_match_state run]
  exact back

/-- An observed run of a message or a creation with a property `Q` keeps an invariant.

The record must keep it at each frame whose message has `Q`, given its gas bound.

That bound counts the gas the frame holds plus the price of its memory. -/
private theorem process_inv (Q : Message fork → Prop) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, Q evm.message → framePotential evm ≤ evm.message.gas →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (closed : ∀ (evm caller : Evm fork Meter) message resume, Q evm.message →
      framePotential evm ≤ evm.message.gas →
      step fork evm = .ok (.child caller message resume) → Q message) :
    ∀ message : Message fork, Q message →
      (∀ state substate (meter : Meter) held s r, inv s →
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      (∀ state substate (meter : Meter) held s r, inv s →
        processCreateMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) := by
  intro message holds
  have both := process_inv_of_frames
    (L := fun message _ _ meter => Q message ∧ GasMeter.gasHeld meter ≤ message.gas)
    (G := fun evm => Q evm.message ∧ evm.memory.size % 32 = 0 ∧
      framePotential evm ≤ evm.message.gas)
    (E := fun _ message child => framePotential child ≤ message.gas) inv f
    (fun _ _ _ g start => keeps _ _ _ g.1 g.2.2 start) ends
    (fun launched _ _ => ⟨launched.1, (startFrame_paid launched.2).1, (startFrame_paid
      launched.2).2⟩)
    (fun {evm after} g running hs => by
      -- The next frame keeps the message, aligned memory and no more potential.
      have kept : after.message = evm.message := (stepRules_messageCode.step hs).1
      have k := potentialKept_step running hs g.2.1
      exact ⟨kept ▸ g.1, k.1, kept ▸ Nat.le_trans k.2 g.2.2⟩)
    (fun {evm caller message resume child after} g running hs ended hres => by
      -- The caller resumes with its own message, within its gas once the child ends within its own.
      have kept : after.message = evm.message := by
        rw [(sameContext_of_step_eq_child hs hres).message, message_incorporateChild]
        exact (stepRules_messageCode.step hs).1.1
      have k := (potentialKept_step running hs).2 child after hres ended g.2.1
      exact ⟨kept ▸ g.1, k.1, kept ▸ Nat.le_trans k.2 g.2.2⟩)
    (fun g _ hs _ => ⟨closed _ _ _ _ g.1 g.2.2 hs, Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)⟩)
    (fun g _ hs _ _ => ⟨closed _ _ _ _ g.1 g.2.2 hs,
      Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)⟩)
    (fun _ h => framePotential_processMessageWith h)
    (fun _ h => framePotential_processCreateMessageWith h) message
  exact ⟨fun state substate meter held s r => both.1 state substate meter held s r ⟨holds, held⟩,
    fun state substate meter held s r => both.2 state substate meter held s r
      fun _ _ => ⟨holds, held⟩⟩

/-- From a message within the depth limit, a run that succeeds keeps an invariant of its record.

The record needs to keep the invariant only at frames within the limit.

It must keep it at the end of every message too.

So no step that the observer sees is on a frame deeper than the limit. -/
theorem processMessageWith_inv_of_depth_le (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, evm.message.depth ≤ STACK_DEPTH_LIMIT → inv s →
      inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    {message : Message fork} (within : message.depth ≤ STACK_DEPTH_LIMIT)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv (fun message => message.depth ≤ STACK_DEPTH_LIMIT) inv f
    (fun evm result s depth _ start => keeps evm result s depth start) ends
    (fun _ _ _ _ _ _ h => depth_le_of_step_eq_child h) message within).1
    state substate meter held s r start run

/-- From a creation within the depth limit, a run that succeeds keeps an invariant of its record.

The record needs to keep the invariant only at frames within the limit.

It must keep it at the end of every message too. -/
theorem processCreateMessageWith_inv_of_depth_le (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, evm.message.depth ≤ STACK_DEPTH_LIMIT → inv s →
      inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    {message : Message fork} (within : message.depth ≤ STACK_DEPTH_LIMIT)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv (fun message => message.depth ≤ STACK_DEPTH_LIMIT) inv f
    (fun evm result s depth _ start => keeps evm result s depth start) ends
    (fun _ _ _ _ _ _ h => depth_le_of_step_eq_child h) message within).2
    state substate meter held s r start run

/-- From a message with a property `Q`, a run that succeeds keeps an invariant of its record.

The record needs to keep the invariant only at frames whose message has `Q`.

It must keep it at the end of every message too.

It may use that the frame holds at most the gas of its message, with the price of its memory.

Each message that such a frame sends must have `Q`. -/
theorem processMessageWith_inv_of (Q : Message fork → Prop) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, Q evm.message → framePotential evm ≤ evm.message.gas →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (closed : ∀ (evm caller : Evm fork Meter) message resume, Q evm.message →
      framePotential evm ≤ evm.message.gas →
      step fork evm = .ok (.child caller message resume) → Q message)
    {message : Message fork} (holds : Q message)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv Q inv f keeps ends closed message holds).1 state substate meter held s r start
    run

/-- From a creation with a property `Q`, a run that succeeds keeps an invariant of its record.

The rules are those of a message. -/
theorem processCreateMessageWith_inv_of (Q : Message fork → Prop) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, Q evm.message → framePotential evm ≤ evm.message.gas →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (closed : ∀ (evm caller : Evm fork Meter) message resume, Q evm.message →
      framePotential evm ≤ evm.message.gas →
      step fork evm = .ok (.child caller message resume) → Q message)
    {message : Message fork} (holds : Q message)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv Q inv f keeps ends closed message holds).2 state substate meter held s r start
    run

end EthLib.Execution.Evm
