module

public import EthLib.Execution.Proofs.Evm.Call.BurnRun
public import EthLib.Execution.Proofs.Evm.Call.Depth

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

/-- A call that a run of a message ends has a certificate from the start of the child. -/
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
  obtain ⟨_, some⟩ := Option.ne_none_iff_exists'.mp target
  unfold BurnStart.child
  rw [some]
  exact (processMessage_runBurns _).1 _ _ _ _ _ rfl _ e.symm

/-- A creation that a run of a message ends has a certificate from the start of the child. -/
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
  unfold BurnStart.child
  rw [target]
  exact (processMessage_runBurns _).2 _ _ _ _ _ rfl _ e.symm

/-- In a run that succeeds, every frame that the observed run of a message steps is reached.

It is reached from `top`, which reaches the start of the message. -/
private theorem process_inv_of_reaches (top : BurnStart fork Meter) (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ)
    (keeps : ∀ evm result s, RunReaches fork Meter top evm → inv s →
      inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s)) :
    ∀ message : Message fork,
      (∀ state substate (meter : Meter) held s r,
        (∀ x, RunReaches fork Meter (.call message state substate meter) x →
          RunReaches fork Meter top x) → inv s →
        processMessageWith (M := StateT σ (Except EvmError)) fork
          (fun event => modify (f event)) message state substate meter held s =
            .ok r → inv r.2) ∧
      (∀ state substate (meter : Meter) held s r,
        (∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
          ∀ x, RunReaches fork Meter (.call message prepared substate meter) x →
            RunReaches fork Meter top x) → inv s →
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
    (fun {_ caller message _} reached running hs target x child => by
      refine reached.trans (.childRun running hs ?_)
      obtain ⟨_, some⟩ := Option.ne_none_iff_exists'.mp target
      unfold BurnStart.child
      rw [some]
      exact child)
    (fun {_ caller message _ _} reached running hs target preparation x child => by
      refine reached.trans (.childRun running hs ?_)
      unfold BurnStart.child
      rw [target]
      exact .create preparation child)
    runBurns_of_processMessageWith runBurns_of_processCreateMessageWith

/-- In a call that succeeds, every frame that the observed run steps is reached from the call.

So a record keeps an invariant that it keeps at each reached frame and at each end of a message. -/
theorem processMessageWith_inv_of_reaches (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    (keeps : ∀ evm result s, RunReaches fork Meter (.call message state substate meter) evm →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv_of_reaches _ inv f keeps ends message).1 state substate meter held s r
    (fun _ reached => reached) start run

/-- In a creation that succeeds, every frame that the observed run steps is reached from it.

So a record keeps an invariant that it keeps at each reached frame and at each end of a message. -/
theorem processCreateMessageWith_inv_of_reaches (inv : σ → Prop)
    (f : RunEvent fork Meter → σ → σ) {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    (keeps : ∀ evm result s, RunReaches fork Meter (.create message state substate meter) evm →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    (held : GasMeter.gasHeld meter ≤ message.gas) {s : σ} (start : inv s)
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × σ}
    (run : processCreateMessageWith (M := StateT σ (Except EvmError)) fork
      (fun event => modify (f event)) message state substate meter held s = .ok r) :
    inv r.2 :=
  (process_inv_of_reaches _ inv f keeps ends message).2 state substate meter held s r
    (fun _ preparation _ reached => .create preparation reached) start run

end EthLib.Execution.Evm
