module

public import EthLib.Execution.Proofs.Evm.Logic.Loop
public import EthLib.Execution.Proofs.Evm.Logic.Wp
public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Call.BlockState

/-!
# Proofs: the frames that a frame reaches through its messages

A step of a frame can ask for a message, a call or a creation, before the frame goes on.

The loop of the interpreter hands each such message to a runner of messages.

The runner ends the message with a frame, and the frame of the caller goes on from it.

The runner can also fail, and then the whole run fails with its error.

The code that a message runs is arbitrary, and a triple does not reason about it.

It takes an assumption instead, on each frame that ends a message.

This file has no rule for an opcode that sends a message, only the rule for a step that sends one.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A message that differs from `low` at most in its gas, which is no less, and its reservoir.

The state gas meter sends such a message where one counter sends `low`. -/
def MessageCovers (low high : Message fork) : Prop :=
  low.gas ≤ high.gas ∧ high = { low with gas := high.gas, reservoir := high.reservoir }

/-! ## Steps under a runner of messages -/

/-- One step of a running frame under a runner of messages, which ends each message with a frame.

The step sends no message, or the runner runs its message, and the frame goes on or halts.

So the frames reached depend on the runner, and on its bound on the gas of messages. -/
inductive StepBy (fork : Fork) (bound : Nat) (runChild : MessageRunner fork Meter bound) :
    Evm fork Meter → Evm fork Meter → Prop where
  /-- A step that sends no message. -/
  | step {evm after : Evm fork Meter} : Step fork evm after → StepBy fork bound runChild evm after
  -- A step can ask for a message, a call or a creation, which the loop hands to the runner.
  /-- The runner ends the message with `child`, and the frame goes on from the resumed frame. -/
  | child {evm caller after : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
      {child : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }} :
      evm.running = true → step fork evm = .ok (.child caller message resume) →
      ∀ lt : message.gas < bound, runChild caller message lt = .ok child →
      resume child.1 = .ok after → StepBy fork bound runChild evm after
  /-- The runner ends the message, and the resume fails with an error that does not abort. -/
  | childHalt {evm caller : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
      {child : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }}
      {e : EvmError} :
      evm.running = true → step fork evm = .ok (.child caller message resume) →
      ∀ lt : message.gas < bound, runChild caller message lt = .ok child →
      resume child.1 = .error e → e.aborts = false →
      StepBy fork bound runChild evm (exceptionalHalt evm e)

variable {bound : Nat} {runChild : MessageRunner fork Meter bound}

/-- A stopped frame takes no step. -/
theorem StepBy.running {a b : Evm fork Meter} (h : StepBy fork bound runChild a b) :
    a.running = true := by
  cases h with
  | step hs => exact hs.running
  | child running => exact running
  | childHalt running => exact running

/-- A step under a runner lowers the measure of the frame. -/
theorem StepBy.measure_lt [LawfulGasMeter Meter] {a b : Evm fork Meter}
    (h : StepBy fork bound runChild a b) : Evm.measure b < Evm.measure a := by
  cases h with
  | step hs =>
    cases hs with
    | next running sent => exact step_decreases fork running sent
    | halt running _ _ => rw [measure_exceptionalHalt, Evm.measure, running]; simp
  | @child _ _ _ _ child running sent _ _ resumed =>
    exact (step_decreases fork running sent).2 child.val _ child.property resumed
  | childHalt running _ _ _ _ _ => rw [measure_exceptionalHalt, Evm.measure, running]; simp

/-- A step under a runner holds at most the gas of the frame it starts from. -/
theorem StepBy.gasHeld_le [LawfulGasMeter Meter] {a b : Evm fork Meter}
    (h : StepBy fork bound runChild a b) : GasMeter.gasHeld b.gas ≤ GasMeter.gasHeld a.gas :=
  gasHeld_le_of_measure_lt h.measure_lt

/-- A step that sends no message is not a step that sends one. -/
theorem Step.not_child {a b caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (h : Step fork a b)
    (sent : step fork a = .ok (.child caller message resume)) : False := by
  cases h with
  | next _ h => rw [sent] at h; cases h
  | halt _ h _ => rw [sent] at h; cases h

/-- A step under a runner gives one frame, as the loop does. -/
theorem StepBy.deterministic {a b c : Evm fork Meter} (hb : StepBy fork bound runChild a b)
    (hc : StepBy fork bound runChild a c) : b = c := by
  cases hb with
  | step hb =>
    cases hc with
    | step hc => exact hb.deterministic hc
    | child _ sent => exact (hb.not_child sent).elim
    | childHalt _ sent => exact (hb.not_child sent).elim
  | child _ sent lt ran resumed =>
    cases hc with
    | step hc => exact (hc.not_child sent).elim
    | child _ sent' lt' ran' resumed' =>
      rw [sent] at sent'
      cases sent'
      rw [ran] at ran'
      cases ran'
      rw [resumed] at resumed'
      cases resumed'
      rfl
    | childHalt _ sent' lt' ran' failed =>
      rw [sent] at sent'
      cases sent'
      rw [ran] at ran'
      cases ran'
      rw [resumed] at failed
      cases failed
  | childHalt _ sent lt ran failed =>
    cases hc with
    | step hc => exact (hc.not_child sent).elim
    | child _ sent' lt' ran' resumed =>
      rw [sent] at sent'
      cases sent'
      rw [ran] at ran'
      cases ran'
      rw [resumed] at failed
      cases failed
    | childHalt _ sent' lt' ran' failed' =>
      rw [sent] at sent'
      cases sent'
      rw [ran] at ran'
      cases ran'
      rw [failed] at failed'
      cases failed'
      rfl

/-- A step under a runner is a step under any runner that gives each frame the first one gives. -/
theorem StepBy.of_runner {other : MessageRunner fork Meter bound}
    (same : ∀ caller message lt child, runChild caller message lt = .ok child →
      other caller message lt = .ok child)
    {a b : Evm fork Meter} (h : StepBy fork bound runChild a b) : StepBy fork bound other a b := by
  cases h with
  | step hs => exact .step hs
  | child running sent lt ran resumed => exact .child running sent lt (same _ _ lt _ ran) resumed
  | childHalt running sent lt ran failed halts =>
    exact .childHalt running sent lt (same _ _ lt _ ran) failed halts

/-! ## The weakest precondition under a runner of messages -/

/-- A step of a running frame ends in `Q` exactly when it reaches, in one step, a frame of `Q`.

The step may send a message, which the runner ends. -/
theorem endsBy_iff {runChild : MessageRunner fork Meter bound} {evm : Evm fork Meter}
    {Q : Evm fork Meter → Prop} (running : evm.running = true) :
    EndsBy runChild evm Q (step fork evm) ↔
      ∃ after, StepBy fork bound runChild evm after ∧ Q after := by
  constructor
  · intro h
    cases hs : step fork evm with
    | error e =>
      rw [hs] at h
      exact ⟨_, .step (.halt running hs h.1), h.2⟩
    | ok r =>
      rw [hs] at h
      cases r with
      | next after => exact ⟨after, .step (.next running hs), h⟩
      | child caller message resume =>
        obtain ⟨lt, child, ran, h⟩ := h
        cases hr : resume child.1 with
        | ok after =>
          rw [hr] at h
          exact ⟨after, .child running hs lt ran hr, h⟩
        | error e =>
          rw [hr] at h
          exact ⟨_, .childHalt running hs lt ran hr h.1, h.2⟩
  · rintro ⟨after, h, hq⟩
    cases h with
    | step h =>
      cases h with
      | next _ hs => rw [hs]; exact hq
      | halt _ hs ha => rw [hs]; exact ⟨ha, hq⟩
    | child _ hs lt ran hr =>
      rw [hs]
      exact ⟨lt, _, ran, by rw [hr]; exact hq⟩
    | childHalt _ hs lt ran hr ha =>
      rw [hs]
      exact ⟨lt, _, ran, by rw [hr]; exact ⟨ha, hq⟩⟩

/-- The weakest precondition of an opcode, at every fork: the theorem of the program logic.

The frame runs, and its byte at the program counter decodes to `op`.

Then it holds exactly when one step under the runner reaches a frame that `Q` holds of.

That step continues, halts exceptionally, or sends a message that the runner ends. -/
theorem wp_iff {runChild : MessageRunner fork Meter bound} {evm : Evm fork Meter}
    {Q : Evm fork Meter → Prop} {op : Op} (running : evm.running = true)
    (hlt : evm.pc < evm.code.size) (hop : Op.ofByte fork evm.code[evm.pc] = some op) :
    wp fork runChild op Q evm ↔ ∃ after, StepBy fork bound runChild evm after ∧ Q after :=
  (wp_iff_endsBy hlt hop).trans (endsBy_iff running)

/-- The weakest precondition of the step of a running frame, at every fork.

It holds exactly when one step under the runner of messages reaches a frame that `Q` holds of. -/
theorem wpFrame_iff {runChild : MessageRunner fork Meter bound} {evm : Evm fork Meter}
    {Q : Evm fork Meter → Prop} (running : evm.running = true) :
    wpFrame fork runChild Q evm ↔ ∃ after, StepBy fork bound runChild evm after ∧ Q after :=
  wpFrame_iff_endsBy.trans (endsBy_iff running)

/-- The frame sends a message, and the runner fails to run it. -/
def AbortsBy (fork : Fork) (bound : Nat) (runChild : MessageRunner fork Meter bound)
    (evm : Evm fork Meter) : Prop :=
  evm.running = true ∧ ∃ caller message resume,
    step fork evm = .ok (.child caller message resume) ∧
      -- Then the whole run fails with the error of the runner.
      ∃ lt e, runChild caller message lt = .error e

/-- A frame whose runner fails on its message takes no step under that runner. -/
theorem AbortsBy.not_stepBy {a b : Evm fork Meter} (h : AbortsBy fork bound runChild a)
    (hs : StepBy fork bound runChild a b) : False := by
  obtain ⟨_, caller, message, resume, sent, lt, e, failed⟩ := h
  cases hs with
  | step hs => exact hs.not_child sent
  | child _ sent' _ ran =>
    rw [sent] at sent'
    cases sent'
    rw [failed] at ran
    cases ran
  | childHalt _ sent' _ ran =>
    rw [sent] at sent'
    cases sent'
    rw [failed] at ran
    cases ran

/-! ## The loop of the interpreter -/

/-- The loop runs a frame as it runs the frame that its step under the runner gives. -/
theorem StepBy.runFrame_eq [LawfulGasMeter Meter] {a b : Evm fork Meter}
    (h : StepBy fork bound runChild a b) (within : GasMeter.gasHeld a.gas ≤ bound) :
    runFrame (Evm.step fork) (step_decreases fork) bound runChild a within =
      runFrame (Evm.step fork) (step_decreases fork) bound runChild b
        (Nat.le_trans h.gasHeld_le within) := by
  cases h with
  | step hs => exact hs.runFrame_eq within
  | child running sent lt ran resumed => exact runFrame_of_step_eq_child running sent lt ran resumed
  | childHalt running sent lt ran failed halts =>
    rw [runFrame_of_step_eq_child_error running sent lt ran failed halts,
      runFrame_of_running_eq_false rfl]

/-- A frame whose runner fails on its message makes the loop fail with the error of the runner.

The error aborts the run when the runner fails only with such errors. -/
theorem runFrame_of_abortsBy [LawfulGasMeter Meter]
    (aborts : ∀ caller message lt e, runChild caller message lt = .error e → e.aborts = true)
    {evm : Evm fork Meter} (h : AbortsBy fork bound runChild evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ e, runFrame (step fork) (step_decreases fork) bound runChild evm within = .error e ∧
      e.aborts = true := by
  obtain ⟨running, caller, message, resume, sent, lt, e, failed⟩ := h
  exact ⟨e, runFrame_of_runChild_eq_error running sent lt failed,
    aborts caller message lt e failed⟩

/-! ## Triples under an assumption on the frames that end messages -/

/-- The runner meets an assumption on the frames that end its messages.

Each frame that it gives meets the assumption, and it fails only with an error that aborts. -/
structure Meets (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (runChild : MessageRunner fork Meter bound) : Prop where
  /-- The frame that ends a message, from a caller, meets the assumption. -/
  ok : RunnerEnsures callee runChild
  /-- The runner fails only with an error that aborts the run. -/
  aborts : ∀ caller message lt e, runChild caller message lt = .error e → e.aborts = true

/-- The runner of the messages of a frame of a message meets the assumption that always holds.

It runs a call or a creation, as the code of a message runs them, for every bound on their gas.

It fails only with an error that aborts, such as an error of the state. -/
theorem meets_process [LawfulGasMeter Meter] (fork : Fork) (bound : Nat) :
    Meets (bound := bound) (fun _ _ _ => True) (processRunner fork (Meter := Meter) bound) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun caller message _ e h => ?_⟩
  unfold processRunner at h
  split at h
  · exact (aborts_of_process_eq_error message.gas message rfl).1 _ _ _ _ _ h
  · exact (aborts_of_process_eq_error message.gas message rfl).2 _ _ _ _ _ h

/-- The runner of the messages of a frame of a message keeps the block state.

It ends each call or creation that succeeds with the block state of its caller.

That holds for every bound on the gas of messages. -/
theorem keepsBlockState_processRunner [LawfulGasMeter Meter] (fork : Fork) (bound : Nat) :
    KeepsBlockState (processRunner fork (Meter := Meter) bound) := by
  intro caller message _ ended h
  unfold processRunner at h
  split at h
  · exact blockState_processMessage h
  · exact blockState_processCreateMessage h

/-- Under every runner that meets the assumption, each frame of `P` reaches a frame of `Q`.

Or it reaches a frame whose runner fails on its message, so that the run aborts.

That holds for every bound on the gas of messages, at least the gas of the frame. -/
def HoareUnder (fork : Fork) (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (P Q : Evm fork Meter → Prop) : Prop :=
  -- The code of a message is arbitrary, so a triple assumes a fact of each frame that ends one.
  --
  -- The message may change the state, and may even call the caller again.
  --
  -- So a triple says about the state after a message only what the assumption says.
  --
  -- With the assumption that always holds, it says nothing of the frame that ends a message.
  ∀ bound (runChild : MessageRunner fork Meter bound), Meets callee runChild →
    ∀ evm, P evm → GasMeter.gasHeld evm.gas ≤ bound →
      ∃ after, Reaches (StepBy fork bound runChild) evm after ∧
        (Q after ∨ AbortsBy fork bound runChild after)

/-- A triple under an assumption whose postcondition is a stopped frame. -/
def SpecUnder (fork : Fork) (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (P Q : Evm fork Meter → Prop) : Prop :=
  HoareUnder fork callee P fun evm => evm.running = false ∧ Q evm

/-- The frame meets `P` and its gas is within the bound, or its runner fails on its message. -/
def OrAborts (fork : Fork) (bound : Nat) (runChild : MessageRunner fork Meter bound)
    (P : Evm fork Meter → Prop) (evm : Evm fork Meter) : Prop :=
  (P evm ∧ GasMeter.gasHeld evm.gas ≤ bound) ∨ AbortsBy fork bound runChild evm

variable {callee : Evm fork Meter → Message fork → Evm fork Meter → Prop}

/-- A triple under an assumption is a triple over the steps under each runner that meets it.

Its conditions also hold of a frame whose runner fails, and ask for the gas within the bound. -/
theorem hoareUnder_iff_triple [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop} :
    HoareUnder fork callee P Q ↔ ∀ bound (runChild : MessageRunner fork Meter bound),
      Meets callee runChild →
        Triple (StepBy fork bound runChild) (OrAborts fork bound runChild P)
          (OrAborts fork bound runChild Q) := by
  constructor
  · intro h bound runChild meets evm hp
    rcases hp with ⟨hp, within⟩ | aborted
    · obtain ⟨after, hreach, hq⟩ := h bound runChild meets evm hp within
      refine ⟨after, hreach, hq.imp_left fun hq => ⟨hq, ?_⟩⟩
      exact Nat.le_trans (hreach.gasHeld_le StepBy.gasHeld_le) within
    · exact ⟨evm, .refl evm, .inr aborted⟩
  · intro h bound runChild meets evm hp within
    obtain ⟨after, hreach, hq⟩ := h bound runChild meets evm (.inl ⟨hp, within⟩)
    exact ⟨after, hreach, hq.imp_left And.left⟩

namespace HoareUnder

/-- A triple with no message holds under every assumption. -/
theorem of_hoare {P Q : Evm fork Meter → Prop} (h : Hoare fork P Q) :
    HoareUnder fork callee P Q := fun _ _ _ evm hp _ =>
  let ⟨after, hreach, hq⟩ := h evm hp
  ⟨after, hreach.mono fun hs => .step hs, .inl hq⟩

/-- A step that sends a message, to a frame of `Q` from every frame that ends it. -/
theorem of_child [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop}
    -- Each frame of `P` is running, with a caller, a message and a resume.
    (h : ∀ evm, P evm → evm.running = true ∧ ∃ caller message resume,
      -- Its step asks for the message, from the caller, to go on with the resume.
      step fork evm = .ok (.child caller message resume) ∧
      -- Each frame that ends the message with at most its gas, and meets the assumption, resumes.
      ∀ child, GasMeter.gasHeld child.gas ≤ message.gas → callee caller message child →
        -- The resume gives a frame of `Q`.
        (∃ after, resume child = .ok after ∧ Q after) ∨
          -- Or it fails with an error `e` that does not abort.
          ∃ e, resume child = .error e ∧ e.aborts = false ∧
            -- The frame `evm` halted on `e` is in `Q`.
            Q (exceptionalHalt evm e)) :
    -- Under the assumption, each frame of `P` reaches a frame of `Q`, or one whose run aborts.
    HoareUnder fork callee P Q := by
  intro bound runChild meets evm hp within
  obtain ⟨running, caller, message, resume, sent, hresume⟩ := h evm hp
  have lt : message.gas < bound := by
    have := (step_decreases fork running sent).1
    omega
  cases ran : runChild caller message lt with
  | error e => exact ⟨evm, .refl evm, .inr ⟨running, caller, message, resume, sent, lt, e, ran⟩⟩
  | ok child =>
    -- The resume from the frame that ends the message ends in `Q`.
    have ends : Ends evm Q (resume child.1) := by
      rcases hresume child.1 child.2 (meets.ok caller message lt child ran) with
        ⟨after, resumed, hq⟩ | ⟨e, failed, halts, hq⟩
      · rw [resumed]; exact hq
      · rw [failed]; exact ⟨halts, hq⟩
    -- So the frame meets the weakest precondition of its step, and one step reaches `Q`.
    obtain ⟨after, hstep, hq⟩ :=
      (wpFrame_iff running).mp (wpFrame_iff_endsBy.mpr (by rw [sent]; exact ⟨lt, child, ran, ends⟩))
    exact ⟨after, .single hstep, .inl hq⟩

/-- A stronger assumption on the frames that end messages keeps a triple. -/
theorem assumption {callee' : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    {P Q : Evm fork Meter → Prop} (h : HoareUnder fork callee P Q)
    (stronger : ∀ caller message child, callee' caller message child →
      callee caller message child) :
    HoareUnder fork callee' P Q := fun bound runChild meets =>
  h bound runChild
    ⟨fun caller message lt child ran => stronger _ _ _ (meets.ok caller message lt child ran),
      meets.aborts⟩

/-- A precondition that gives a witness, with a triple from the condition of each witness. -/
theorem of_exists {α : Type} {P Q : Evm fork Meter → Prop} {R : α → Evm fork Meter → Prop}
    (h : ∀ evm, P evm → ∃ x, R x evm) (each : ∀ x, HoareUnder fork callee (R x) Q) :
    HoareUnder fork callee P Q := fun bound runChild meets evm hp within =>
  let ⟨x, hx⟩ := h evm hp
  each x bound runChild meets evm hx within

variable [LawfulGasMeter Meter]

/-- Sequence: reach the middle condition, then the postcondition from it. -/
theorem seq {P Q R : Evm fork Meter → Prop} (first : HoareUnder fork callee P Q)
    (second : HoareUnder fork callee Q R) : HoareUnder fork callee P R :=
  hoareUnder_iff_triple.mpr fun bound runChild meets =>
    (hoareUnder_iff_triple.mp first bound runChild meets).seq
      (hoareUnder_iff_triple.mp second bound runChild meets)

/-- Consequence: a stronger precondition and a weaker postcondition. -/
theorem consequence {P P' Q Q' : Evm fork Meter → Prop} (h : HoareUnder fork callee P Q)
    (pre : ∀ evm, P' evm → P evm) (post : ∀ evm, Q evm → Q' evm) :
    HoareUnder fork callee P' Q' :=
  hoareUnder_iff_triple.mpr fun bound runChild meets =>
    (hoareUnder_iff_triple.mp h bound runChild meets).consequence
      (fun evm => Or.imp_left (And.imp_left (pre evm)))
      (fun evm => Or.imp_left (And.imp_left (post evm)))

/-- Each case of the precondition with its own triple. -/
theorem cases {P₁ P₂ Q : Evm fork Meter → Prop} (h₁ : HoareUnder fork callee P₁ Q)
    (h₂ : HoareUnder fork callee P₂ Q) :
    HoareUnder fork callee (fun evm => P₁ evm ∨ P₂ evm) Q :=
  hoareUnder_iff_triple.mpr fun bound runChild meets =>
    ((hoareUnder_iff_triple.mp h₁ bound runChild meets).cases
      (hoareUnder_iff_triple.mp h₂ bound runChild meets)).consequence
      (fun _ hp => match hp with
        | .inl ⟨.inl hp, within⟩ => .inl (.inl ⟨hp, within⟩)
        | .inl ⟨.inr hp, within⟩ => .inr (.inl ⟨hp, within⟩)
        | .inr aborted => .inl (.inr aborted))
      fun _ hq => hq

/-- A loop whose body may lower the measure by more than one. -/
theorem loop_lt {I : Nat → Evm fork Meter → Prop} {Q : Evm fork Meter → Prop}
    (body : ∀ k, HoareUnder fork callee (I (k + 1)) fun evm => ∃ j < k + 1, I j evm)
    (exit : HoareUnder fork callee (I 0) Q) (n : Nat) : HoareUnder fork callee (I n) Q :=
  hoareUnder_iff_triple.mpr fun bound runChild meets =>
    Triple.loop_lt (I := fun k => OrAborts fork bound runChild (I k))
      (fun k => (hoareUnder_iff_triple.mp (body k) bound runChild meets).consequence
        (fun _ hp => hp)
        fun _ hq => match hq with
          | .inl ⟨⟨j, hj, hi⟩, within⟩ => ⟨j, hj, .inl ⟨hi, within⟩⟩
          | .inr aborted => ⟨0, Nat.succ_pos k, .inr aborted⟩)
      (hoareUnder_iff_triple.mp exit bound runChild meets) n

/-- A loop: each run of the body lowers the measure by one, and the exit ends it at 0. -/
theorem loop {I : Nat → Evm fork Meter → Prop} {Q : Evm fork Meter → Prop}
    (body : ∀ k, HoareUnder fork callee (I (k + 1)) (I k))
    (exit : HoareUnder fork callee (I 0) Q) (n : Nat) : HoareUnder fork callee (I n) Q :=
  hoareUnder_iff_triple.mpr fun bound runChild meets =>
    Triple.loop (I := fun k => OrAborts fork bound runChild (I k))
      (fun k => hoareUnder_iff_triple.mp (body k) bound runChild meets)
      (hoareUnder_iff_triple.mp exit bound runChild meets) n

end HoareUnder

namespace SpecUnder

/-- A triple to a frame from which the specification holds. -/
theorem seq [LawfulGasMeter Meter] {P Q R : Evm fork Meter → Prop}
    (first : HoareUnder fork callee P Q) (second : SpecUnder fork callee Q R) :
    SpecUnder fork callee P R := HoareUnder.seq first second

/-- Consequence for a specification. -/
theorem consequence [LawfulGasMeter Meter] {P P' Q Q' : Evm fork Meter → Prop}
    (h : SpecUnder fork callee P Q) (pre : ∀ evm, P' evm → P evm)
    (post : ∀ evm, Q evm → Q' evm) : SpecUnder fork callee P' Q' :=
  HoareUnder.consequence h pre fun evm ⟨hs, hq⟩ => ⟨hs, post evm hq⟩

/-- A specification with no message holds under every assumption. -/
theorem of_spec {P Q : Evm fork Meter → Prop} (h : Spec fork P Q) : SpecUnder fork callee P Q :=
  HoareUnder.of_hoare h

/-- From a frame of the precondition, the loop gives a frame of the postcondition, or aborts.

It holds for every runner that meets the assumption.

The loop aborts only when the runner fails, with an error that aborts the run.

The bound on the gas of messages is any bound that holds the gas of the frame. -/
theorem runFrame [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop}
    (h : SpecUnder fork callee P Q) (meets : Meets callee runChild) {evm : Evm fork Meter}
    (hp : P evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    (∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Q stopped) ∨
    ∃ e, runFrame (step fork) (step_decreases fork) bound runChild evm within = .error e ∧
      e.aborts = true := by
  obtain ⟨after, hreach, ⟨halted, hq⟩ | aborted⟩ := h bound runChild meets evm hp within
  -- A frame that reaches a stopped frame under the runner is the result of the loop.
  --
  -- That loop runs with the same runner.
  · rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within,
      runFrame_of_running_eq_false halted]
    exact .inl ⟨after, rfl, hq⟩
  · rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within]
    exact .inr (runFrame_of_abortsBy meets.aborts aborted _)

/-! ## A runner chosen at each step -/

/-- A caller that resumes from a child had room on its stack, and the measure bounds the result. -/
private theorem resume_measure_le [LawfulGasMeter Meter]
    {x a c y : Evm fork Meter} {m : Message fork}
    {k : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (sent : step fork x = .ok (.child a m k)) (ok : k c = .ok y) :
    a.stack.val.length ≠ STACK_LIMIT ∧
    Evm.measure y ≤ 2 * (GasMeter.gasHeld a.gas + GasMeter.gasHeld c.gas) + a.running.toNat := by
  rcases step_eq_child_resume sent with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · have ⟨_, r⟩ := resumeCall_gasHeld ok
    refine ⟨?_, by unfold Evm.measure; rw [r]; omega⟩
    obtain ⟨_, p, _⟩ := Base.bind_ok_iff.mp ok
    obtain ⟨_, q, _⟩ := Base.bind_ok_iff.mp p
    intro full
    cases he : c.error <;> simp [he, refillStateGas, Stack.push, incorporateChild_eq, full] at q
  · have ⟨_, r⟩ := resumeCreate_gasHeld ok
    refine ⟨?_, by unfold Evm.measure; rw [r]; omega⟩
    obtain ⟨_, p, _⟩ := Base.bind_ok_iff.mp ok
    obtain ⟨_, q, _⟩ := Base.bind_ok_iff.mp p
    intro full
    cases he : c.error <;> simp [he, refillStateGas, Stack.push, incorporateChild_eq, full] at q

/-- A caller with room on its stack resumes from every child without error, with this measure. -/
private theorem resume_clean_measure [LawfulGasMeter Meter]
    {x a : Evm fork Meter} {m : Message fork}
    {k : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (sent : step fork x = .ok (.child a m k)) (room : a.stack.val.length ≠ STACK_LIMIT)
    (c : Evm fork Meter) (clean : c.error = none) :
    ∃ y, k c = .ok y ∧
      Evm.measure y = 2 * (GasMeter.gasHeld a.gas + GasMeter.gasHeld c.gas) + a.running.toNat := by
  have fits : (incorporateChild fork a c).stack.val.length ≠ STACK_LIMIT := by
    rw [incorporateChild_eq]; exact room
  rcases step_eq_child_resume sent with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
  · simp only [resumeCall, resumeCreate, clean, Option.isNone, ↓reduceIte, pushWord, Stack.push,
      fits, ↓reduceDIte, Except.bind, Bind.bind, Pure.pure, Except.pure]
    exact ⟨_, rfl, by
      change Evm.measure (incorporateChild fork a c) = _
      rw [Evm.measure, gasHeld_incorporateChild, running_incorporateChild]⟩

/-- The two runners agree on each message that a running frame of measure at most `n` sends. -/
private def RunnerAgreeBelow (n : Nat) (r s : MessageRunner fork Meter bound) : Prop :=
  ∀ {x a : Evm fork Meter} {m k}, x.running = true → Evm.measure x ≤ n →
    step fork x = .ok (.child a m k) → ∀ lt, r a m lt = s a m lt

/-- A step under `r` is a step under a meeting runner that agrees with `s` up to its measure. -/
private theorem splice_runner [LawfulGasMeter Meter]
    {r s : MessageRunner fork Meter bound} {x y : Evm fork Meter}
    (hr : Meets callee r) (hs : Meets callee s) (h : StepBy fork bound r x y) :
    ∃ t : MessageRunner fork Meter bound,
      Meets callee t ∧ StepBy fork bound t x y ∧ RunnerAgreeBelow (Evm.measure y) s t := by
  classical
  cases h with
  | step h => exact ⟨s, hs, .step h, fun _ _ _ _ => rfl⟩
  | childHalt live sent lt ran err h =>
    refine ⟨r, hr, .childHalt live sent lt ran err h, ?_⟩
    intro z a m k active le
    rw [measure_exceptionalHalt, Evm.measure, active] at le
    simp at le
  | @child a y m k child live sent lt ran ok =>
    -- The runner `r` on the message of this step, and `s` on every other message.
    let t : MessageRunner fork Meter bound := fun u v p =>
      if u = a ∧ v = m then r u v p else s u v p
    refine ⟨t, ?_, .child live sent lt (by simpa [t] using ran) ok, ?_⟩
    · constructor
      · intro u v p c e
        unfold t at e
        split at e
        · exact hr.ok u v p c e
        · exact hs.ok u v p c e
      · intro u v p c e
        unfold t at e
        split at e
        · exact hr.aborts u v p c e
        · exact hs.aborts u v p c e
    · intro z u v f active le request p
      unfold t
      split
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := eq
        -- A frame that sends this message again resumes above `y`, so its measure exceeds `y`'s.
        obtain ⟨room, bnd⟩ := resume_measure_le sent ok
        obtain ⟨w, hw, size⟩ :=
          resume_clean_measure request room { child.val with error := none } rfl
        have drop :=
          (step_decreases fork active request).2
            { child.val with error := none } w child.property hw
        rw [size] at drop
        exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans le bnd)) drop)
      · rfl

/-- A step under `r` is a step under `s` when both agree on the messages of its frame. -/
private theorem stepBy_of_agreeBelow {r s : MessageRunner fork Meter bound} {x y : Evm fork Meter}
    (h : StepBy fork bound r x y) (eq : RunnerAgreeBelow (Evm.measure x) r s) :
    StepBy fork bound s x y := by
  cases h with
  | step ht => exact .step ht
  | child live sent lt ran ok =>
    exact .child live sent lt ((eq live (Nat.le_refl _) sent lt).symm.trans ran) ok
  | childHalt live sent lt ran err h =>
    exact .childHalt live sent lt ((eq live (Nat.le_refl _) sent lt).symm.trans ran) err h

/-- A path under `r` is a path under `s` when both agree below its first frame. -/
private theorem reaches_of_agreeBelow [LawfulGasMeter Meter]
    {r s : MessageRunner fork Meter bound} {x z : Evm fork Meter}
    (path : Reaches (StepBy fork bound r) x z) (eq : RunnerAgreeBelow (Evm.measure x) r s) :
    Reaches (StepBy fork bound s) x z ∧ RunnerAgreeBelow (Evm.measure z) r s := by
  induction path with
  | refl => exact ⟨.refl _, eq⟩
  | step h _ ih =>
    have ⟨rest, last⟩ :=
      ih (fun live le => eq live (Nat.le_trans le (Nat.le_of_lt h.measure_lt)))
    exact ⟨.step (stepBy_of_agreeBelow h eq) rest, last⟩

/-- A path with a runner at each step is a path under one runner that agrees with `s` at its end. -/
private theorem reaches_one_runner [LawfulGasMeter Meter] {x z : Evm fork Meter}
    (path : Reaches (fun u v => ∃ r : MessageRunner fork Meter bound, Meets callee r ∧
      StepBy fork bound r u v) x z)
    {s : MessageRunner fork Meter bound} (hs : Meets callee s) :
    ∃ t : MessageRunner fork Meter bound, Meets callee t ∧ Reaches (StepBy fork bound t) x z ∧
      RunnerAgreeBelow (Evm.measure z) s t := by
  induction path with
  | refl => exact ⟨s, hs, .refl _, fun _ _ _ _ => rfl⟩
  | step h _ ih =>
    obtain ⟨r, hr, edge⟩ := h
    obtain ⟨u, hu, tail, last⟩ := ih
    obtain ⟨t, ht, first, eq⟩ := splice_runner hr hu edge
    obtain ⟨rest, finalEq⟩ := reaches_of_agreeBelow tail eq
    exact ⟨t, ht, .step first rest, fun live le sent lt =>
      (last live le sent lt).trans (finalEq live le sent lt)⟩

/-- Under one runner, every frame reaches a frame that takes no step. -/
private theorem exists_terminal_reaches [LawfulGasMeter Meter]
    {r : MessageRunner fork Meter bound} (x : Evm fork Meter) :
    ∃ z, Reaches (StepBy fork bound r) x z ∧ ∀ y, ¬ StepBy fork bound r z y := by
  classical
  by_cases h : ∃ y, StepBy fork bound r x y
  · obtain ⟨y, edge⟩ := h
    have drop := edge.measure_lt
    obtain ⟨z, tail, stop⟩ := exists_terminal_reaches (r := r) y
    exact ⟨z, .step edge tail, stop⟩
  · exact ⟨x, .refl _, fun y edge => h ⟨y, edge⟩⟩
termination_by Evm.measure x
decreasing_by exact drop

/-- A specification under an assumption holds exactly when each step can use its own runner. -/
theorem iff_independent_runners [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop} :
    -- The specification holds under each runner that meets the assumption.
    SpecUnder fork callee P Q ↔
      -- Take any bound on the gas of messages, and frames `x` and `z`.
      ∀ (bound : Nat) (x z : Evm fork Meter),
        -- The frame `x` is in the precondition.
        P x →
        -- The gas of `x` is within the bound.
        GasMeter.gasHeld x.gas ≤ bound →
        -- `x` reaches `z`, with a runner that meets the assumption chosen at each step.
        Reaches (fun u v => ∃ r : MessageRunner fork Meter bound,
          Meets callee r ∧ StepBy fork bound r u v) x z →
        -- The runner `s` meets the assumption.
        ∀ s : MessageRunner fork Meter bound, Meets callee s →
          -- `z` takes no step under `s`.
          (∀ y, ¬ StepBy fork bound s z y) →
          -- Then `z` is a stopped frame of the postcondition.
          (z.running = false ∧ Q z) ∨
          -- Or `z` sends a message that `s` fails to run.
          AbortsBy fork bound s z := by
  constructor
  · intro spec bound x z start within path s hs stop
    obtain ⟨t, ht, trace, agree⟩ := reaches_one_runner path hs
    obtain ⟨w, run, res⟩ := spec bound t ht x start within
    -- Under `t`, the frame `w` of the specification takes no step, so it is the end `z`.
    have final : ∀ y, ¬ StepBy fork bound t w y := by
      intro y h
      rcases res with ⟨halt, _⟩ | abort
      · simp [h.running] at halt
      · exact abort.not_stepBy h
    have same : z = w := by
      cases Reaches.of_final (S := StepBy fork bound t) (fun h => h) StepBy.deterministic trace
          run final with
      | refl => rfl
      | step h _ =>
        exact (stop _ (stepBy_of_agreeBelow h fun live le sent lt =>
          (agree live le sent lt).symm)).elim
    subst w
    rcases res with done | ⟨live, a, m, k, sent, lt, e, err⟩
    · exact .inl done
    · exact .inr ⟨live, a, m, k, sent, lt, e, (agree live (Nat.le_refl _) sent lt).trans err⟩
  · intro endsWell bound r hr x start within
    obtain ⟨z, path, stop⟩ := exists_terminal_reaches (r := r) x
    refine ⟨z, path, endsWell bound x z start within ?_ r hr stop⟩
    clear stop start within
    induction path with
    | refl => exact .refl _
    | step edge _ ih => exact .step ⟨r, hr, edge⟩ ih

/-! ## Completeness of the message rules -/

/-- The runner that fails on every message, with an error that aborts the run. -/
private def failAll (bound : Nat) : MessageRunner fork Meter bound :=
  fun _ _ _ => .error (.unspecifiedOpcode 0)

/-- The runner that fails on every message meets every assumption. -/
private theorem failAll_meets (bound : Nat) :
    Meets callee (failAll (fork := fork) (Meter := Meter) bound) := by
  constructor
  · intro _ _ _ _ h
    cases h
  · intro _ _ _ _ h
    cases h
    rfl

/-- A runner under one bound, seen under another bound.

It runs a message within the old bound as the runner does, and fails on every other message. -/
private def liftRunner {bound : Nat} (higher : Nat) (r : MessageRunner fork Meter bound) :
    MessageRunner fork Meter higher :=
  fun a m _ => if h : m.gas < bound then r a m h else .error (.unspecifiedOpcode 0)

private theorem liftRunner_eq {bound higher : Nat} (r : MessageRunner fork Meter bound)
    {a : Evm fork Meter} {m : Message fork} (lt' : m.gas < higher) (lt : m.gas < bound) :
    liftRunner higher r a m lt' = r a m lt :=
  dite_eq_left lt

private theorem liftRunner_ne {bound higher : Nat} (r : MessageRunner fork Meter bound)
    {a : Evm fork Meter} {m : Message fork} (lt' : m.gas < higher) (ge : ¬ m.gas < bound) :
    liftRunner higher r a m lt' = .error (.unspecifiedOpcode 0) :=
  dite_eq_right ge

/-- A lifted runner meets the assumption that the original runner meets. -/
private theorem liftRunner_meets {bound higher : Nat} {r : MessageRunner fork Meter bound}
    (meets : Meets callee r) : Meets callee (liftRunner higher r) := by
  constructor
  · intro a m lt' c h
    by_cases lt : m.gas < bound
    · rw [liftRunner_eq r lt' lt] at h
      exact meets.ok a m lt c h
    · rw [liftRunner_ne r lt' lt] at h
      cases h
  · intro a m lt' e h
    by_cases lt : m.gas < bound
    · rw [liftRunner_eq r lt' lt] at h
      exact meets.aborts a m lt e h
    · rw [liftRunner_ne r lt' lt] at h
      cases h
      rfl

/-- A step under a runner is a step under the runner lifted to a bound that holds the frame. -/
private theorem stepBy_liftRunner [LawfulGasMeter Meter] {bound higher : Nat}
    {r : MessageRunner fork Meter bound} {u v : Evm fork Meter}
    (edge : StepBy fork bound r u v) (within : GasMeter.gasHeld u.gas ≤ higher) :
    StepBy fork higher (liftRunner higher r) u v := by
  cases edge with
  | step hs => exact .step hs
  | child live sent lt ran ok =>
    have lt' := Nat.lt_of_lt_of_le (step_decreases fork live sent).1 within
    exact .child live sent lt' ((liftRunner_eq r lt' lt).trans ran) ok
  | childHalt live sent lt ran err halts =>
    have lt' := Nat.lt_of_lt_of_le (step_decreases fork live sent).1 within
    exact .childHalt live sent lt' ((liftRunner_eq r lt' lt).trans ran) err halts

/-- A step under a lifted runner, from a frame within the old bound, is a step under the runner. -/
private theorem stepBy_of_liftRunner [LawfulGasMeter Meter] {bound higher : Nat}
    {r : MessageRunner fork Meter bound} {u v : Evm fork Meter}
    (edge : StepBy fork higher (liftRunner higher r) u v)
    (within : GasMeter.gasHeld u.gas ≤ bound) :
    StepBy fork bound r u v := by
  cases edge with
  | step hs => exact .step hs
  | child live sent lt' ran ok =>
    have lt := Nat.lt_of_lt_of_le (step_decreases fork live sent).1 within
    exact .child live sent lt ((liftRunner_eq r lt' lt).symm.trans ran) ok
  | childHalt live sent lt' ran err halts =>
    have lt := Nat.lt_of_lt_of_le (step_decreases fork live sent).1 within
    exact .childHalt live sent lt ((liftRunner_eq r lt' lt).symm.trans ran) err halts

/-- A failure of a lifted runner, at a frame within the old bound, is a failure of the runner. -/
private theorem abortsBy_of_liftRunner [LawfulGasMeter Meter] {bound higher : Nat}
    {r : MessageRunner fork Meter bound} {z : Evm fork Meter}
    (abort : AbortsBy fork higher (liftRunner higher r) z)
    (within : GasMeter.gasHeld z.gas ≤ bound) :
    AbortsBy fork bound r z := by
  obtain ⟨live, a, m, k, sent, lt', e, err⟩ := abort
  have lt := Nat.lt_of_lt_of_le (step_decreases fork live sent).1 within
  exact ⟨live, a, m, k, sent, lt, e, (liftRunner_eq r lt' lt).symm.trans err⟩

/-- A path with an admissible runner at each step lifts to any larger bound. -/
private theorem liftIndependentPath [LawfulGasMeter Meter] {bound higher : Nat}
    -- The new bound is at least the old bound.
    (le : bound ≤ higher) {y z : Evm fork Meter}
    -- The path chooses an admissible runner at each step under the old bound.
    (path : Reaches (fun u v => ∃ r : MessageRunner fork Meter bound,
      Meets callee r ∧ StepBy fork bound r u v) y z)
    -- The starting frame fits within the old bound.
    (within : GasMeter.gasHeld y.gas ≤ bound) :
    -- The same frames form a path under the new bound.
    Reaches (fun u v => ∃ r : MessageRunner fork Meter higher,
      Meets callee r ∧ StepBy fork higher r u v) y z ∧
      -- The final frame still fits within the old bound.
      GasMeter.gasHeld z.gas ≤ bound := by
  induction path with
  | refl => exact ⟨.refl _, within⟩
  | step h _ ih =>
    obtain ⟨r, meets, edge⟩ := h
    obtain ⟨rest, last⟩ := ih (Nat.le_trans edge.gasHeld_le within)
    exact ⟨.step ⟨liftRunner higher r, liftRunner_meets meets,
      stepBy_liftRunner edge (Nat.le_trans within le)⟩ rest, last⟩

open Classical in
/-- The runner that answers one message with a fixed frame and fails on every other message. -/
private noncomputable def answerOne {bound : Nat} (a : Evm fork Meter) (m : Message fork)
    (c : Evm fork Meter) (hc : GasMeter.gasHeld c.gas ≤ m.gas) : MessageRunner fork Meter bound :=
  fun a' m' _ => if h : a' = a ∧ m' = m then .ok ⟨c, h.2 ▸ hc⟩ else .error (.unspecifiedOpcode 0)

private theorem answerOne_self {bound : Nat} {a : Evm fork Meter} {m : Message fork}
    {c : Evm fork Meter} (hc : GasMeter.gasHeld c.gas ≤ m.gas) (lt : m.gas < bound) :
    answerOne (bound := bound) a m c hc a m lt = .ok ⟨c, hc⟩ :=
  dite_eq_left ⟨rfl, rfl⟩

private theorem answerOne_other {bound : Nat} {a a' : Evm fork Meter} {m m' : Message fork}
    {c : Evm fork Meter} (hc : GasMeter.gasHeld c.gas ≤ m.gas) (lt : m'.gas < bound)
    (ne : ¬ (a' = a ∧ m' = m)) :
    answerOne (bound := bound) a m c hc a' m' lt = .error (.unspecifiedOpcode 0) :=
  dite_eq_right ne

/-- The runner that answers one message with a related frame meets the assumption. -/
private theorem answerOne_meets {bound : Nat} {a : Evm fork Meter} {m : Message fork}
    {c : Evm fork Meter} {hc : GasMeter.gasHeld c.gas ≤ m.gas} (rel : callee a m c) :
    Meets callee (answerOne (bound := bound) a m c hc) := by
  constructor
  · intro a' m' lt ended h
    by_cases same : a' = a ∧ m' = m
    · obtain ⟨rfl, rfl⟩ := same
      rw [answerOne_self hc lt] at h
      cases h
      exact rel
    · rw [answerOne_other hc lt same] at h
      cases h
  · intro a' m' lt e h
    by_cases same : a' = a ∧ m' = m
    · obtain ⟨rfl, rfl⟩ := same
      rw [answerOne_self hc lt] at h
      cases h
    · rw [answerOne_other hc lt same] at h
      cases h
      rfl

/-- An admissible runner with no step leaves a contracted frame stopped or aborts on its message. -/
private theorem outcome_at_start [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {x : Evm fork Meter} (spec : SpecUnder fork callee (fun e => e = x) Q) {bound : Nat}
    (within : GasMeter.gasHeld x.gas ≤ bound) {s : MessageRunner fork Meter bound}
    (meets : Meets callee s) (stop : ∀ y, ¬ StepBy fork bound s x y) :
    (x.running = false ∧ Q x) ∨ AbortsBy fork bound s x :=
  (iff_independent_runners.mp spec) bound x x rfl within (.refl x) s meets stop

/-- A stopped frame with a contract is in the postcondition. -/
private theorem post_of_stopped [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {x : Evm fork Meter} (spec : SpecUnder fork callee (fun e => e = x) Q)
    (stopped : x.running = false) : Q x := by
  have stop : ∀ y, ¬ StepBy fork (GasMeter.gasHeld x.gas) (failAll _) x y := by
    intro y h
    rw [h.running] at stopped
    cases stopped
  rcases outcome_at_start spec (Nat.le_refl _) (failAll_meets (callee := callee) _) stop with
    ⟨_, q⟩ | ⟨live, _⟩
  · exact q
  · rw [live] at stopped
    cases stopped

/-- A frame with a contract never steps to an error that aborts the run. -/
private theorem not_abort_step [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {x : Evm fork Meter} {e : EvmError} (spec : SpecUnder fork callee (fun e => e = x) Q)
    (running : x.running = true) (stepped : step fork x = .error e) (aborts : e.aborts = true) :
    False := by
  have stop : ∀ y, ¬ StepBy fork (GasMeter.gasHeld x.gas) (failAll _) x y := by
    intro y h
    cases h with
    | step h =>
      cases h with
      | next _ h =>
        rw [stepped] at h
        cases h
      | halt _ h halts =>
        rw [stepped] at h
        cases h
        rw [aborts] at halts
        cases halts
    | child _ sent =>
      rw [stepped] at sent
      cases sent
    | childHalt _ sent =>
      rw [stepped] at sent
      cases sent
  rcases outcome_at_start spec (Nat.le_refl _) (failAll_meets (callee := callee) _) stop with
    ⟨stopped, _⟩ | ⟨_, _, _, _, sent, _⟩
  · rw [running] at stopped
    cases stopped
  · rw [stepped] at sent
    cases sent

/-- No admissible reply to a frame with a contract resumes with an error that aborts the run. -/
private theorem not_abort_reply [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {x caller child : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {e : EvmError}
    (spec : SpecUnder fork callee (fun e => e = x) Q) (running : x.running = true)
    (sent : step fork x = .ok (.child caller message resume))
    (within : GasMeter.gasHeld child.gas ≤ message.gas) (rel : callee caller message child)
    (resumed : resume child = .error e) (aborts : e.aborts = true) : False := by
  have stop : ∀ y, ¬ StepBy fork (GasMeter.gasHeld x.gas) (answerOne caller message child within)
      x y := by
    intro y h
    cases h with
    | step h => exact h.not_child sent
    | child _ sent' lt ran ok =>
      rw [sent] at sent'
      cases sent'
      rw [answerOne_self within lt] at ran
      cases ran
      rw [resumed] at ok
      cases ok
    | childHalt _ sent' lt ran err halts =>
      rw [sent] at sent'
      cases sent'
      rw [answerOne_self within lt] at ran
      cases ran
      rw [resumed] at err
      cases err
      rw [aborts] at halts
      cases halts
  rcases outcome_at_start spec (Nat.le_refl _) (answerOne_meets (hc := within) rel) stop with
    ⟨stopped, _⟩ | ⟨_, _, _, _, sent', lt, _, err⟩
  · rw [running] at stopped
    cases stopped
  · rw [sent] at sent'
    cases sent'
    rw [answerOne_self within lt] at err
    cases err

/-- Every admissible one-step successor of a frame with a contract also has the contract. -/
private theorem of_stepBy [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {x y : Evm fork Meter} (spec : SpecUnder fork callee (fun e => e = x) Q)
    {bound : Nat} {r : MessageRunner fork Meter bound} (meets : Meets callee r)
    (edge : StepBy fork bound r x y) : SpecUnder fork callee (fun e => e = y) Q := by
  have test := iff_independent_runners.mp spec
  refine iff_independent_runners.mpr ?_
  intro b y' z hy within path s hs stop
  subst hy
  have hb : b ≤ max b (GasMeter.gasHeld x.gas) := Nat.le_max_left _ _
  have hx : GasMeter.gasHeld x.gas ≤ max b (GasMeter.gasHeld x.gas) := Nat.le_max_right _ _
  obtain ⟨path', hz⟩ := liftIndependentPath hb path within
  rcases test (max b (GasMeter.gasHeld x.gas)) x z rfl hx
      (.step ⟨liftRunner _ r, liftRunner_meets meets, stepBy_liftRunner edge hx⟩ path')
      (liftRunner _ s) (liftRunner_meets hs) (fun w hw => stop w (stepBy_of_liftRunner hw hz)) with
    done | aborted
  · exact .inl done
  · exact .inr (abortsBy_of_liftRunner aborted hz)

/-- An exceptional halt strictly lowers the measure of a running frame. -/
private theorem measure_exceptionalHalt_lt [LawfulGasMeter Meter] {x : Evm fork Meter}
    (e : EvmError)
    (running : x.running = true) :
    Evm.measure (exceptionalHalt x e) < Evm.measure x := by
  rw [measure_exceptionalHalt]
  show 0 < 2 * GasMeter.gasHeld x.gas + x.running.toNat
  rw [running]
  exact Nat.succ_pos _

/-- Every contracted frame below measure `n` is derived by the four rules. -/
private theorem derive_of_measure_lt [LawfulGasMeter Meter] {Q : Evm fork Meter → Prop}
    {R : (Evm fork Meter → Prop) → (Evm fork Meter → Prop) → Prop}
    -- The relation contains every triple of steps that send no message.
    (ofHoare : ∀ A B, Hoare fork A B → R A B)
    -- The relation is closed under a step that sends a message.
    (ofChild : ∀ A B, (∀ evm, A evm → evm.running = true ∧ ∃ caller message resume,
        step fork evm = .ok (.child caller message resume) ∧
        ∀ child, GasMeter.gasHeld child.gas ≤ message.gas → callee caller message child →
          (∃ after, resume child = .ok after ∧ B after) ∨
          ∃ e, resume child = .error e ∧ e.aborts = false ∧ B (exceptionalHalt evm e)) →
      R A B)
    -- The relation is closed under sequence.
    (seqRule : ∀ A B D, R A B → R B D → R A D)
    -- The relation is closed under introducing a witness from the precondition.
    (ofExists : ∀ (α : Type) (A B : Evm fork Meter → Prop) (W : α → Evm fork Meter → Prop),
      (∀ evm, A evm → ∃ a, W a evm) → (∀ a, R (W a) B) → R A B) (n : Nat) :
    -- Every contracted frame with measure below `n` is related to the stopped postcondition.
    ∀ x : Evm fork Meter, Evm.measure x < n → SpecUnder fork callee (fun e => e = x) Q →
      R (fun e => e = x) (fun evm => evm.running = false ∧ Q evm) := by
  induction n with
  | zero =>
    intro x lt
    exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro x lt spec
    cases running : x.running with
    | false =>
      have q := post_of_stopped spec running
      exact ofHoare _ _ fun e he => by
        subst he
        exact ⟨_, .refl _, running, q⟩
    | true =>
      cases stepped : step fork x with
      | error e =>
        cases aborts : e.aborts with
        | false =>
          have st : Step fork x (exceptionalHalt x e) := .halt running stepped aborts
          have q := post_of_stopped
            (of_stepBy spec (failAll_meets (callee := callee) 0) (.step st)) rfl
          exact ofHoare _ _ fun e' he' => by
            subst he'
            exact ⟨_, .single st, rfl, q⟩
        | true => exact (not_abort_step spec running stepped aborts).elim
      | ok res =>
        cases res with
        | next y =>
          have st : Step fork x y := .next running stepped
          have dec : Evm.measure y < Evm.measure x := step_decreases fork running stepped
          refine seqRule _ (fun e => e = y) _ (ofHoare _ _ fun e he => ?_)
            (ih y (Nat.lt_of_lt_of_le dec (Nat.le_of_lt_succ lt))
              (of_stepBy spec (failAll_meets (callee := callee) 0) (.step st)))
          subst he
          exact ⟨y, .single st, rfl⟩
        | child caller message resume =>
          have dec := step_decreases fork running stepped
          refine seqRule _
            (fun y => SpecUnder fork callee (fun e => e = y) Q ∧ Evm.measure y < Evm.measure x) _
            (ofChild _ _ fun e he => ?_)
            (ofExists { y // SpecUnder fork callee (fun e => e = y) Q ∧
                Evm.measure y < Evm.measure x } _ _
              (fun a e => e = a.1) (fun e he => ⟨⟨e, he⟩, rfl⟩)
              fun a => ih a.1 (Nat.lt_of_lt_of_le a.2.2 (Nat.le_of_lt_succ lt)) a.2.1)
          subst he
          refine ⟨running, caller, message, resume, stepped, fun child within rel => ?_⟩
          cases resumed : resume child with
          | ok y =>
            exact .inl ⟨y, rfl, of_stepBy spec (answerOne_meets (hc := within) rel)
              (.child running stepped dec.1 (answerOne_self within dec.1) resumed),
              dec.2 child y within resumed⟩
          | error e' =>
            cases aborts : e'.aborts with
            | false =>
              exact .inr ⟨e', rfl, aborts, of_stepBy spec (answerOne_meets (hc := within) rel)
                (.childHalt running stepped dec.1 (answerOne_self within dec.1) resumed aborts),
                measure_exceptionalHalt_lt e' running⟩
            | true => exact (not_abort_reply spec running stepped within rel resumed aborts).elim

/-- A specification under an assumption holds exactly when the four rules derive it. -/
theorem iff_derivable [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop} :
    -- The specification holds under each runner that meets the assumption.
    SpecUnder fork callee P Q ↔
      -- Take any relation between frame predicates.
      ∀ R : (Evm fork Meter → Prop) → (Evm fork Meter → Prop) → Prop,
        -- It contains every triple of steps that send no message.
        (∀ A B, Hoare fork A B → R A B) →
        -- It is closed under a step that sends a message.
        (∀ A B, (∀ evm, A evm → evm.running = true ∧ ∃ caller message resume,
            step fork evm = .ok (.child caller message resume) ∧
            ∀ child, GasMeter.gasHeld child.gas ≤ message.gas → callee caller message child →
              (∃ after, resume child = .ok after ∧ B after) ∨
              ∃ e, resume child = .error e ∧ e.aborts = false ∧ B (exceptionalHalt evm e)) →
          R A B) →
        -- It is closed under sequence.
        (∀ A B D, R A B → R B D → R A D) →
        -- It is closed under introducing a witness from the precondition.
        (∀ (α : Type) (A B : Evm fork Meter → Prop) (W : α → Evm fork Meter → Prop),
          (∀ evm, A evm → ∃ a, W a evm) → (∀ a, R (W a) B) → R A B) →
        -- Then it relates the precondition to the stopped frames of the postcondition.
        R P (fun evm => evm.running = false ∧ Q evm) := by
  constructor
  · intro spec R ofHoare ofChild seqRule ofExists
    exact ofExists { a // P a } P _ (fun a e => e = a.1) (fun e he => ⟨⟨e, he⟩, rfl⟩) fun a =>
      derive_of_measure_lt ofHoare ofChild seqRule ofExists (Evm.measure a.1 + 1) a.1
        (Nat.lt_succ_self _)
        fun bound r meets e he within => spec bound r meets e (he ▸ a.2) within
  · intro h
    exact h (HoareUnder fork callee) (fun _ _ => HoareUnder.of_hoare)
      (fun _ _ => HoareUnder.of_child) (fun _ _ _ => HoareUnder.seq)
      (fun _ _ _ _ => HoareUnder.of_exists)

end SpecUnder

end EthLib.Execution.Evm.Logic
