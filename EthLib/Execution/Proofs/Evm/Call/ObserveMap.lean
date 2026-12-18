module

public import EthLib.Execution.Proofs.Evm.Call.Observe

/-!
# Proofs: observed runs related by a map of their states

Two observers that record each step in a state can be related by a map of the states.

When the map sends each record of the first to the record of the second, so do the runs.

Each observed run of the first, with its state mapped, is the observed run of the second.

The same holds of a message and of a creation.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {σ τ : Type}

/-- An observed run of a frame, with its state mapped, is the run of the observer it maps to. -/
theorem runFrameWith_map
    -- The map `h` of the states of the two observers.
    (h : σ → τ)
    -- The records `f` of the first observer and `g` of the second.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map must send each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- The step of a frame.
    {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    -- Each successful step of a running frame decreases its measure.
    {decreases : ∀ {evm result}, evm.running = true → step evm = .ok result →
      result.Decreases evm}
    -- The gas bound and the observed runners of messages of the two observers.
    {bound : Nat}
    {runChild : MessageRunnerIn (StateT σ (Except EvmError)) fork Meter bound}
    {runChild' : MessageRunnerIn (StateT τ (Except EvmError)) fork Meter bound}
    -- Each observed run of a message, with its state mapped, must be that of the second runner.
    (children : ∀ caller message lt s,
      Prod.map id h <$> runChild caller message lt s = runChild' caller message lt (h s))
    -- The frame, within the gas `bound`, and the starting state of the first observer.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound) (s : σ) :
    -- The first observed run, with its state mapped, is the run of the second observer.
    Prod.map id h <$> runFrameWith (fun event => modify (f event)) step decreases
        bound runChild evm within s =
      runFrameWith (fun event => modify (g event)) step decreases bound runChild'
        evm within (h s) := by
  induction hm : measure evm using Nat.strongRecOn generalizing evm s with
  | _ n ih =>
  subst hm
  generalize hl : runFrameWith (fun event => modify (f event)) step decreases
    bound runChild evm within = l
  generalize hr : runFrameWith (fun event => modify (g event)) step decreases
    bound runChild' evm within = r
  rw [runFrameWith] at hl hr
  by_cases running : evm.running
  · simp only [running, dite_true] at hl hr
    split at hl <;> rename_i hs <;> subst hl <;> split at hr <;> rename_i hs' <;>
      rw [hs] at hs' <;> cases hs' <;> subst hr
    · rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift, Functor.map, Except.map, hfg]
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure]
      rw [← hfg]
      exact ih _ (decreases running hs) _ _ _ rfl
    · rename_i caller message resume
      have run := children caller message
        (Nat.lt_of_lt_of_le (decreases running hs).1 within)
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure]
      rw [← hfg]
      generalize Nat.lt_of_lt_of_le (decreases running hs).1 within = lt at run ⊢
      have run := run (f (.step evm (.ok (.child caller message resume))) s)
      rw [← run]
      cases hc : runChild caller message lt (f (.step evm (.ok (.child caller message resume))) s)
      · rfl
      · rename_i a
        obtain ⟨⟨child, used⟩, s'⟩ := a
        dsimp only [Functor.map, Except.map, Prod.map, id]
        obtain ⟨e, hres⟩ | ⟨after, hres⟩ :
            (∃ e, resume child = .error e) ∨ ∃ after, resume child = .ok after := by
          cases resume child <;> simp
        · rw [runFrameWith_match_error hres, runFrameWith_match_error hres]
          by_cases aborts : e.aborts <;>
            simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
              StateT.lift, bind, Except.bind, Except.pure, hfg]
        · rw [runFrameWith_match_ok hres, runFrameWith_match_ok hres, ← hfg]
          exact ih _ ((decreases running hs).2 child _ used hres) _ _ _ rfl
  · simp only [running] at hl hr
    subst hl hr
    rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A map of the state passes through the match on a precompile run whose branches are pure.

Its error branch throws. -/
private theorem precompile_map {α : Type} (h : σ → τ)
    (x : Except EvmError (Option (Evm fork Meter)))
    (k : (after : Evm fork Meter) → x = .ok (some after) → α) (d : α) (s : σ) :
    Prod.map id h <$> processMessageWith.match_1 fork (fun _ => StateT σ (Except EvmError) α) x
        (fun after hx => StateT.pure (k after hx)) (fun _ => StateT.pure d)
        (fun e _ => throw e) s =
      processMessageWith.match_1 fork (fun _ => StateT τ (Except EvmError) α) x
        (fun after hx => StateT.pure (k after hx)) (fun _ => StateT.pure d)
        (fun e _ => throw e) (h s) := by
  rcases x with e | (_ | after) <;> rfl

/-- Mapping the state commutes with a map of the result. -/
private theorem map_map_of {α β : Type} (h : σ → τ) (k : α → β)
    (x : StateT σ (Except EvmError) α) (y : StateT τ (Except EvmError) α) (s : σ)
    (hxy : Prod.map id h <$> x s = y (h s)) :
    Prod.map id h <$> (k <$> x) s = (k <$> y) (h s) := by
  simp only [Functor.map, StateT.map, Except.map] at hxy ⊢
  rw [← hxy]
  cases x s <;> rfl

/-- An observed run of a message or a creation, with its state mapped, is the mapped run. -/
private theorem process_map
    -- The map `h` of the states of the two observers.
    (h : σ → τ)
    -- The records `f` of the first observer and `g` of the second.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map must send each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- The gas of the message, the measure of the induction.
    (n : Nat) :
    -- Take a message with gas `n`.
    ∀ message : Message fork, message.gas = n →
      -- From any start, the observed call with its state mapped is the call of the second observer.
      (∀ state substate (meter : Meter) held s,
        Prod.map id h <$> processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
        processMessageWith (M := StateT τ (Except EvmError)) fork
          (fun event => modify (g event)) message state substate meter held (h s)) ∧
      -- In the same way, the mapped observed creation is the creation of the second observer.
      (∀ state substate (meter : Meter) held s,
        Prod.map id h <$> processCreateMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
        processCreateMessageWith (M := StateT τ (Except EvmError)) fork
          (fun event => modify (g event)) message state substate meter held
          (h s)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Meter) held s,
      Prod.map id h <$> processMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message state substate meter held s =
      processMessageWith (M := StateT τ (Except EvmError)) fork
        (fun event => modify (g event)) message state substate meter held (h s) := by
    intro state substate meter held s
    rw [processMessageWith, processMessageWith]
    refine map_map_of h _ _ _ _ ?_
    split <;> rename_i ht
    rotate_left
    simp only [ht, ite_false, pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure]
    rotate_left
    have ht' := eq_true ht
    cases hmv : (startState fork message state).moveEther fork message.caller
      message.currentTarget message.value
    · simp only [liftExcept, Except.mapError, bind, StateT.bind, Function.comp, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Except.bind]
      rfl
    simp only [ht', ite_true, liftExcept, Except.mapError, pure, bind, StateT.bind,
      StateT.pure, Except.bind, Except.pure]
    all_goals
      -- A protocol verifier stops or halts the frame, with no event.
      obtain hv | ⟨verifier, hv⟩ : message.codeAddress.filter (isProtocolVerifier fork) = none ∨
          ∃ address, message.codeAddress.filter (isProtocolVerifier fork) = some address := by
        cases message.codeAddress.filter (isProtocolVerifier fork) <;> simp
      rotate_left
      · rw [hv]
        dsimp only
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd, ite_eq_left hd]
          rfl
        · rw [ite_eq_right hd, ite_eq_right hd]
          rfl
      rw [hv]
      dsimp only
      obtain hp | ⟨address, hp⟩ : precompileAddress fork message = none ∨
          ∃ address, precompileAddress fork message = some address := by
        cases precompileAddress fork message <;> simp
      rotate_left
      · rw [hp]
        dsimp only
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd, ite_eq_left hd]
          rfl
        · rw [ite_eq_right hd, ite_eq_right hd]
          exact precompile_map h _ _ _ _
      · rw [hp]
        refine runFrameWith_map h f g hfg (fun caller child lt s' => ?_) _ _ _
        have lt' : child.gas < n := gas ▸ lt
        cases child.target <;> dsimp only
        · exact (ih _ lt' child rfl).2 _ _ _ _ _
        · exact (ih _ lt' child rfl).1 _ _ _ _ _
  refine ⟨call, ?_⟩
  intro state substate meter held s
  rw [processCreateMessageWith, processCreateMessageWith]
  cases hpc : prepareCreation fork state message.currentTarget
  · simp only [liftExcept, bind, StateT.bind, Function.comp, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind]
    rfl
  rename_i prepared
  have run := call prepared substate meter held s
  simp only [liftExcept, pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure]
  rw [← run]
  cases hpm : processMessageWith (M := StateT σ (Except EvmError)) fork
    (fun event => modify (f event)) message prepared substate meter held s
  · rfl
  rename_i ended
  obtain ⟨⟨evm, used⟩, s'⟩ := ended
  dsimp only [Functor.map, Except.map, Prod.map, id]
  obtain ⟨e, hd⟩ | ⟨after, hd⟩ : (∃ e, depositCode fork state evm = .error e) ∨
      ∃ after, depositCode fork state evm = .ok after := by
    cases depositCode fork state evm <;> simp
  · rw [processCreateMessageWith_match_error hd, processCreateMessageWith_match_error hd]
    rfl
  · rw [processCreateMessageWith_match_ok hd, processCreateMessageWith_match_ok hd]
    rfl

/-- An observed run of a message, with its state mapped, is the run of the observer it maps to. -/
theorem processMessageWith_map
    -- The map `h` of the states of the two observers.
    (h : σ → τ)
    -- The records `f` of the first observer and `g` of the second.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map must send each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- The message, the state, the substate and the meter it starts from.
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message, and `s` starts the first observer.
    (held : GasMeter.gasHeld meter ≤ message.gas) (s : σ) :
    -- The first observed run, with its state mapped, is the run of the second observer.
    Prod.map id h <$> processMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message state substate meter held s =
      processMessageWith (M := StateT τ (Except EvmError)) fork
        (fun event => modify (g event)) message state substate meter held (h s) :=
  (process_map h f g hfg _ message rfl).1 state substate meter held s

/-- An observed run of a creation, with its state mapped, is the run of the observer it maps to. -/
theorem processCreateMessageWith_map
    -- The map `h` of the states of the two observers.
    (h : σ → τ)
    -- The records `f` of the first observer and `g` of the second.
    (f : RunEvent fork Meter → σ → σ)
    (g : RunEvent fork Meter → τ → τ)
    -- The map must send each record of the first observer to the record of the second.
    (hfg : ∀ event s, h (f event s) = g event (h s))
    -- The message, the state, the substate and the meter it starts from.
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message, and `s` starts the first observer.
    (held : GasMeter.gasHeld meter ≤ message.gas) (s : σ) :
    -- The first observed run, with its state mapped, is the run of the second observer.
    Prod.map id h <$> processCreateMessageWith (M := StateT σ (Except EvmError)) fork
        (fun event => modify (f event)) message state substate meter held s =
      processCreateMessageWith (M := StateT τ (Except EvmError)) fork
        (fun event => modify (g event)) message state substate meter held (h s) :=
  (process_map h f g hfg _ message rfl).2 state substate meter held s

end EthLib.Execution.Evm
