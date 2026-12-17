module

public import EthLib.Execution.Proofs.Evm.Call.BurnRun
public import EthLib.Execution.Proofs.Evm.Call.ObserveFrames

/-!
# Proofs: every frame that a run of a message steps is a frame that the run reaches

In a run that succeeds, each frame that a call or a creation steps is reached from its start.

So a fact of every reached frame holds of every frame that the interpreter steps.

This is a fact of the run of this interpreter, not a protocol rule.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {σ : Type}

/-- A call that succeeds has a certificate of its run from the start of the child. -/
private theorem runBurns_of_processMessageWith {f : RunEvent fork Meter → σ → σ}
    {caller : Evm fork Meter} {message : Message fork} {held} {s : σ} {r}
    (target : message.target ≠ none)
    (h : processMessageWith (M := StateT σ (Except EvmError)) fork (fun event => modify (f event))
      message caller.state caller.substate.child (GasMeter.start message.gas message.reservoir)
      held s = .ok r) :
    ∃ log, RunBurns fork Meter (BurnStart.child caller message) r.1.val log := by
  have e := processMessageWith_modify f message caller.state caller.substate.child
    (GasMeter.start message.gas message.reservoir) held s
  rw [h] at e
  rw [BurnStart.child_eq_call target]
  exact (processMessage_runBurns _).1 _ _ _ _ _ rfl _ e.symm

/-- A creation that succeeds has a certificate of its run from the start of the child. -/
private theorem runBurns_of_processCreateMessageWith {f : RunEvent fork Meter → σ → σ}
    {caller : Evm fork Meter} {message : Message fork} {held} {s : σ} {r}
    (target : message.target = none)
    (h : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) held s = .ok r) :
    ∃ log, RunBurns fork Meter (BurnStart.child caller message) r.1.val log := by
  have e := processCreateMessageWith_modify f message caller.state caller.substate.child
    (GasMeter.start message.gas message.reservoir) held s
  rw [h] at e
  rw [BurnStart.child_eq_create target]
  exact (processMessage_runBurns _).2 _ _ _ _ _ rfl _ e.symm

/-- In a run that succeeds, every frame that the observed run of a message steps is reached. -/
private theorem process_inv_of_reaches
    -- The start `top` that the frames are reached from, and an invariant.
    (top : BurnStart fork Meter) (inv : σ → Prop)
    -- The record `f` of the observer at each event of the run.
    (f : RunEvent fork Meter → σ → σ)
    -- The record keeps the invariant at each step of a frame reached from `top`.
    (keeps : ∀ evm result s, RunReaches fork Meter top evm → inv s →
      inv (f (.step evm result) s))
    -- The record keeps the invariant at the end of every message.
    (ends : ∀ child s, inv s → inv (f (.ended child) s)) :
    -- Take any message.
    ∀ message : Message fork,
      -- Take a call that reaches only frames reached from `top`, with the invariant at the start.
      (∀ state substate (meter : Meter) held s r,
        (∀ x, RunReaches fork Meter (.call message state substate meter) x →
          RunReaches fork Meter top x) → inv s →
        -- If its observed run succeeds, the invariant holds at the end.
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      -- Take a creation whose prepared calls reach only frames reached from `top`, and `inv s`.
      (∀ state substate (meter : Meter) held s r,
        (∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
          ∀ x, RunReaches fork Meter (.call message prepared substate meter) x →
            RunReaches fork Meter top x) → inv s →
        -- If its observed run succeeds, the invariant holds at the end.
        processCreateMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) :=
  process_inv_of_frames
    (L := fun message state substate meter => ∀ x,
      RunReaches fork Meter (.call message state substate meter) x → RunReaches fork Meter top x)
    (G := RunReaches fork Meter top)
    (E := fun caller message child => ∃ log,
      RunBurns fork Meter (BurnStart.child caller message) child log)
    inv f keeps ends
    -- The first frame of a message that selects no precompile is reached from its call.
    (fun launched entered selected => launched _ (.call entered (.body selected (.here _))))
    (fun reached running hs => reached.trans (.next running hs (.here _)))
    -- A caller that resumes after its message is reached through the certificate of that message.
    (fun reached running hs ⟨_, run⟩ resumed =>
      reached.trans (.childTail running hs run resumed (.here _)))
    -- A message that a reached frame sends reaches only frames that the run reaches.
    (fun reached running hs target _ child => reached.trans (.childRun running hs (by
      rw [BurnStart.child_eq_call target]
      exact child)))
    (fun reached running hs target preparation _ child => reached.trans (.childRun running hs (by
      rw [BurnStart.child_eq_create target]
      exact .create preparation child)))
    (fun _ _ _ target h => runBurns_of_processMessageWith target h)
    (fun _ _ _ target h => runBurns_of_processCreateMessageWith target h)

/-- A record keeps an invariant over a successful call if it keeps it at each reached frame. -/
theorem processMessageWith_inv_of_reaches
    -- The invariant and the record `f` of the observer at each event of the run.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- The message, and the state, the substate and the meter it starts from.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The record keeps the invariant at each step of a frame reached from the call.
    (keeps : ∀ evm result s, RunReaches fork Meter (.call message state substate meter) evm →
      inv s → inv (f (.step evm result) s))
    -- The record keeps the invariant at the end of every message.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas)
    -- The starting state of the observer.
    {s : σ}
    -- The invariant holds at the start.
    (start : inv s)
    -- The end of the call: a frame within its gas, and the state of the observer.
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    -- The observed run of the call succeeds with `r`.
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    -- The invariant holds at the end, as each frame that the run steps is reached from the call.
    inv r.2 :=
  (process_inv_of_reaches _ inv f keeps ends message).1 state substate meter held s r
    (fun _ reached => reached) start run

/-- A record keeps an invariant over a successful creation if it keeps it at each reached frame. -/
theorem processCreateMessageWith_inv_of_reaches
    -- The invariant and the record `f` of the observer at each event of the run.
    (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    -- The message, and the state, the substate and the meter it starts from.
    {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    -- The record keeps the invariant at each step of a frame reached from the creation.
    (keeps : ∀ evm result s, RunReaches fork Meter (.create message state substate meter) evm →
      inv s → inv (f (.step evm result) s))
    -- The record keeps the invariant at the end of every message.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas)
    -- The starting state of the observer.
    {s : σ}
    -- The invariant holds at the start.
    (start : inv s)
    -- The end of the creation: a frame within its gas, and the state of the observer.
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    -- The observed run of the creation succeeds with `r`.
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    -- The invariant holds at the end, as each frame the run steps is reached from the creation.
    inv r.2 :=
  (process_inv_of_reaches _ inv f keeps ends message).2 state substate meter held s r
    (fun _ preparation _ reached => .create preparation reached) start run

end EthLib.Execution.Evm
