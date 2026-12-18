module

public import EthLib.Execution.Proofs.Evm.Call.Observe
public import EthLib.Execution.Proofs.Evm.Call.Run

/-!
# Proofs: an observed run keeps an invariant of the frames that it steps

A run that succeeds keeps an invariant of its record when the record keeps it at each step.

Each step needs it only at a frame with a property that the run passes on from frame to frame.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {σ : Type}

/-! ## A run of a frame -/

/-- An observed run of a frame with `G` keeps an invariant that the record keeps at such frames. -/
private theorem runFrameWith_frames
    -- A property `G` of frames.
    (G : Evm fork Meter → Prop)
    -- A relation `E` of a caller, its message and the frame that ends it, and an invariant.
    (E : Evm fork Meter → Message fork → Evm fork Meter → Prop) (inv : σ → Prop)
    -- The record `f` of the observer at each event of the run.
    (f : RunEvent fork Meter → σ → σ)
    -- The record keeps the invariant at each step of a frame with `G`.
    (keeps : ∀ evm result s, G evm → inv s → inv (f (.step evm result) s))
    -- The record keeps the invariant at the end of every message.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- `G` passes from a running frame to the next frame of its step.
    (next : ∀ {evm after}, G evm → evm.running = true → step fork evm = .ok (.next after) →
      G after)
    -- `G` passes to a caller resuming after a message that ends by `E`.
    (resumes : ∀ {evm caller message resume child after}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → E caller message child →
      resume child = .ok after → G after)
    -- The gas bound and an observed runner of messages below it.
    {bound : Nat} {runChild : MessageRunnerIn (StateT σ (Except EvmError)) fork Meter bound}
    -- Each message that a running frame with `G` sends keeps the invariant, and ends by `E`.
    (children : ∀ evm caller (message : Message fork) resume lt s r, G evm →
      evm.running = true → step fork evm = .ok (.child caller message resume) → inv s →
      runChild caller message lt s = .ok r → inv r.2 ∧ E caller message r.1.val)
    -- The frame, within the gas `bound`.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The frame has `G`.
    (holds : G evm)
    -- The starting state of the observer.
    {s : σ}
    -- The invariant holds at the start.
    (start : inv s)
    -- The end of the run: a frame within the gas `bound`, and the state of the observer.
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × σ}
    -- The observed run of the frame succeeds with `r`.
    (run : runFrameWith (fun event => modify (f event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    -- The invariant holds at the end.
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
/-- A run of a precompile, whose branches return at once or fail, keeps the state of the record. -/
private theorem precompile_match_state {α : Type} {x : Except EvmError (Option (Evm fork Meter))}
    {g : (after : Evm fork Meter) → x = .ok (some after) → α} {b : x = .ok none → α} {s : σ}
    {r : α × σ}
    (h : processMessageWith.match_1 fork (fun _ => StateT σ (Except EvmError) α) x
      (fun after h => StateT.pure (g after h)) (fun h => StateT.pure (b h)) (fun e _ => throw e) s =
        .ok r) :
    r.2 = s := by
  rcases x with _ | _ | _ <;> cases h <;> rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A deposit of code, which fails or returns at once, keeps the state of the record. -/
private theorem deposit_match_state {α : Type} {x : Except EvmError (Evm fork Meter)}
    {g : (after : Evm fork Meter) → x = .ok after → α} {s : σ} {r : α × σ}
    (h : processCreateMessageWith.match_1 fork (fun _ => StateT σ (Except EvmError) α) x
      (fun e _ => throw e) (fun after h => StateT.pure (g after h)) s = .ok r) :
    r.2 = s := by
  cases x <;> cases h <;> rfl

/-- An observed run that succeeds keeps an invariant that the record keeps at frames with `G`. -/
theorem process_inv_of_frames
    -- A property `L` that a message starts with, and a property `G` of frames.
    (L : Message fork → TransactionState → Substate → Meter → Prop) (G : Evm fork Meter → Prop)
    -- A relation `E` of a caller, its message and the frame that ends it, and an invariant.
    (E : Evm fork Meter → Message fork → Evm fork Meter → Prop) (inv : σ → Prop)
    -- The record `f` of the observer at each event of the run.
    (f : RunEvent fork Meter → σ → σ)
    -- The record keeps the invariant at each step of a frame with `G`.
    (keeps : ∀ evm result s, G evm → inv s → inv (f (.step evm result) s))
    -- The record keeps the invariant at the end of every message.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The first frame of each message that starts with `L` and selects no precompile has `G`.
    (starts : ∀ {message state substate meter entry entrySubstate},
      L message state substate meter →
      Entered fork message state substate entry entrySubstate →
      precompileAddress fork message = none → G (startFrame message entry entrySubstate meter))
    -- `G` passes from a running frame to the next frame of its step.
    (next : ∀ {evm after}, G evm → evm.running = true → step fork evm = .ok (.next after) →
      G after)
    -- `G` passes to a caller resuming after a message that ends by `E`.
    (resumes : ∀ {evm caller message resume child after}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → E caller message child →
      resume child = .ok after → G after)
    -- A call that a running frame with `G` sends starts with `L`, from a new meter.
    (launchCall : ∀ {evm caller message resume}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → message.target ≠ none →
      L message caller.state caller.substate.child (GasMeter.start message.gas message.reservoir))
    -- A creation that such a frame sends starts with `L`, from its prepared state.
    (launchCreate : ∀ {evm caller message resume prepared}, G evm → evm.running = true →
      step fork evm = .ok (.child caller message resume) → message.target = none →
      prepareCreation fork caller.state message.currentTarget = .ok prepared →
      L message prepared caller.substate.child (GasMeter.start message.gas message.reservoir))
    -- A call that a running frame with `G` sends ends by `E` when its observed run succeeds.
    (callEnds : ∀ {evm caller : Evm fork Meter} {message : Message fork} {resume held} {s : σ} {r},
      G evm → evm.running = true → step fork evm = .ok (.child caller message resume) →
      message.target ≠ none →
      processMessageWith (M := StateT σ (Except EvmError)) fork (fun event => modify (f event))
        message caller.state caller.substate.child
        (GasMeter.start message.gas message.reservoir) held s = .ok r →
      E caller message r.1.val)
    -- A creation that such a frame sends ends by `E` when its observed run succeeds.
    (createEnds : ∀ {evm caller : Evm fork Meter} {message : Message fork} {resume held} {s : σ}
      {r}, G evm → evm.running = true → step fork evm = .ok (.child caller message resume) →
      message.target = none →
      processCreateMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message caller.state caller.substate.child
        (GasMeter.start message.gas message.reservoir) held s = .ok r →
      E caller message r.1.val) :
    -- Take any message.
    ∀ message : Message fork,
      -- A call from `L` and the invariant ends with the invariant if its observed run succeeds.
      (∀ state substate (meter : Meter) held s r, L message state substate meter → inv s →
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      -- A creation whose prepared state has `L` keeps the invariant in the same way.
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
      -- From Hegotá, a message to a protocol verifier halts at once, with no observer.
      rcases hv : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
      rotate_left
      · simp only [hv] at run
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd] at run
          cases run
          exact start
        · rw [ite_eq_right hd] at run
          cases run
          exact start
      simp only [hv] at run
      rcases hp : precompileAddress fork message with _ | address
      · simp only [hp] at run
        refine runFrameWith_frames (bound := message.gas) G E inv f keeps ends next resumes
          (fun evm caller child resume lt s' r'' holds running hs st h => ?_) _ held ?_
          start run
        · have lt' : child.gas < n := gas ▸ lt
          cases ht : child.target <;> simp only [ht] at h
          · exact ⟨(ih _ lt' child rfl).2 _ _ _ _ _ _
              (fun _ prepared => launchCreate holds running hs ht prepared) st h,
              createEnds holds running hs ht h⟩
          · exact ⟨(ih _ lt' child rfl).1 _ _ _ _ _ _
              (launchCall holds running hs (by simp [ht])) st h,
              callEnds holds running hs (by simp [ht]) h⟩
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

end EthLib.Execution.Evm
