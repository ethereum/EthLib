module

public import EthLib.Execution.Proofs.Evm.Logic.Message

/-!
# Proofs: triples whose runner may fail, on a named set of messages

A triple under an assumption asks the runner of messages to fail only with an error that aborts.

The triples here ask nothing of the errors of the runner.

They name instead the messages on which the runner may fail.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The running frame sends a message of `S`, and the runner fails on that message.

`S` is a condition on the frame that the step hands to the runner, and on the message. -/
def FailsOn (S : Evm fork Meter → Message fork → Prop) (bound : Nat)
    (runChild : MessageRunner fork Meter bound) (evm : Evm fork Meter) : Prop :=
  evm.running = true ∧ ∃ caller message resume,
    -- The step hands the frame `caller` to the runner, after it pays for the message.
    step fork evm = .ok (.child caller message resume) ∧ S caller message ∧
      ∃ lt e, runChild caller message lt = .error e

/-- Each frame that the runner gives meets the assumption `callee`.

The runner may fail on every message, with an error of any kind. -/
def MeetsOk {bound : Nat} (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (runChild : MessageRunner fork Meter bound) : Prop :=
  ∀ caller message lt child, runChild caller message lt = .ok child →
    callee caller message child.1

/-- Under every runner whose frames meet `callee`, each frame of `P` reaches a frame of `Q`.

Or it reaches a frame that sends a message of `S`, and the runner fails on that message.

That holds for every bound on the gas of messages, at least the gas of the frame. -/
def HoareOn (fork : Fork) (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (S : Evm fork Meter → Message fork → Prop) (P Q : Evm fork Meter → Prop) : Prop :=
  ∀ bound (runChild : MessageRunner fork Meter bound), MeetsOk callee runChild →
    ∀ evm, P evm → GasMeter.gasHeld evm.gas ≤ bound →
      ∃ after, Reaches (StepBy fork bound runChild) evm after ∧
        (Q after ∨ FailsOn S bound runChild after)

/-- A triple whose runner may fail on the messages of `S`, to a stopped frame of `Q`. -/
def SpecOn (fork : Fork) (callee : Evm fork Meter → Message fork → Evm fork Meter → Prop)
    (S : Evm fork Meter → Message fork → Prop) (P Q : Evm fork Meter → Prop) : Prop :=
  HoareOn fork callee S P fun evm => evm.running = false ∧ Q evm

/-- The frame meets `P` and its gas is within the bound.

Or the runner fails on the message of `S` that the frame sends. -/
def OrFailsOn (S : Evm fork Meter → Message fork → Prop) (bound : Nat)
    (runChild : MessageRunner fork Meter bound) (P : Evm fork Meter → Prop)
    (evm : Evm fork Meter) : Prop :=
  (P evm ∧ GasMeter.gasHeld evm.gas ≤ bound) ∨ FailsOn S bound runChild evm

variable {callee : Evm fork Meter → Message fork → Evm fork Meter → Prop}
  {S : Evm fork Meter → Message fork → Prop}

/-- A runner that meets an assumption also gives only frames that meet it. -/
theorem Meets.meetsOk {bound : Nat} {runChild : MessageRunner fork Meter bound}
    (h : Meets callee runChild) : MeetsOk callee runChild :=
  h.ok

/-- A frame whose runner fails on a message of `S` is a frame whose runner fails on its message. -/
theorem FailsOn.abortsBy {bound : Nat} {runChild : MessageRunner fork Meter bound}
    {evm : Evm fork Meter} (h : FailsOn S bound runChild evm) : AbortsBy fork bound runChild evm :=
  let ⟨running, caller, message, resume, sent, _, lt, e, failed⟩ := h
  ⟨running, caller, message, resume, sent, lt, e, failed⟩

/-- A frame whose runner fails on its message fails on a message of the set of every message. -/
theorem AbortsBy.failsOn {bound : Nat} {runChild : MessageRunner fork Meter bound}
    {evm : Evm fork Meter} (h : AbortsBy fork bound runChild evm) :
    FailsOn (fun _ _ => True) bound runChild evm :=
  let ⟨running, caller, message, resume, sent, lt, e, failed⟩ := h
  ⟨running, caller, message, resume, sent, trivial, lt, e, failed⟩

/-- A triple whose runner may fail is a triple over the steps under each runner.

The runner is one whose frames meet the assumption.

Its conditions also hold of a frame whose runner fails on a message of `S`.

They ask for the gas within the bound. -/
theorem hoareOn_iff_triple [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop} :
    HoareOn fork callee S P Q ↔ ∀ bound (runChild : MessageRunner fork Meter bound),
      MeetsOk callee runChild →
        Triple (StepBy fork bound runChild) (OrFailsOn S bound runChild P)
          (OrFailsOn S bound runChild Q) := by
  constructor
  · intro h bound runChild meets evm hp
    rcases hp with ⟨hp, within⟩ | failed
    · obtain ⟨after, hreach, hq⟩ := h bound runChild meets evm hp within
      refine ⟨after, hreach, hq.imp_left fun hq => ⟨hq, ?_⟩⟩
      exact Nat.le_trans (hreach.gasHeld_le StepBy.gasHeld_le) within
    · exact ⟨evm, .refl evm, .inr failed⟩
  · intro h bound runChild meets evm hp within
    obtain ⟨after, hreach, hq⟩ := h bound runChild meets evm (.inl ⟨hp, within⟩)
    exact ⟨after, hreach, hq.imp_left And.left⟩

namespace HoareOn

/-- A triple with no message holds under every assumption and for every set of messages. -/
theorem of_hoare {P Q : Evm fork Meter → Prop} (h : Hoare fork P Q) : HoareOn fork callee S P Q :=
  fun _ _ _ evm hp _ =>
    let ⟨after, hreach, hq⟩ := h evm hp
    ⟨after, hreach.mono fun hs => .step hs, .inl hq⟩

/-- A step that sends a message of `S`, to a frame of `Q` from every frame that ends it. -/
theorem of_child [LawfulGasMeter Meter] {P Q : Evm fork Meter → Prop}
    -- Each frame of `P` is running, and its step asks for a message.
    (h : ∀ evm, P evm → evm.running = true ∧ ∃ caller message resume,
      -- The step hands the frame `caller` and the message to the runner.
      step fork evm = .ok (.child caller message resume) ∧
      -- The message is in `S`.
      S caller message ∧
      -- Each frame that ends the message with at most its gas, and meets the assumption, resumes.
      ∀ child, GasMeter.gasHeld child.gas ≤ message.gas → callee caller message child →
        -- The resume gives a frame of `Q`.
        (∃ after, resume child = .ok after ∧ Q after) ∨
          -- Or it fails with an error `e` that does not abort.
          ∃ e, resume child = .error e ∧ e.aborts = false ∧
            -- The frame `evm` halted on `e` is in `Q`.
            Q (exceptionalHalt evm e)) :
    -- Each frame of `P` reaches one of `Q`, or the runner fails on a message of `S`.
    HoareOn fork callee S P Q := by
  intro bound runChild meets evm hp within
  obtain ⟨running, caller, message, resume, sent, hS, hresume⟩ := h evm hp
  have lt : message.gas < bound := by
    have := (step_decreases fork running sent).1
    omega
  cases ran : runChild caller message lt with
  | error e =>
    exact ⟨evm, .refl evm, .inr ⟨running, caller, message, resume, sent, hS, lt, e, ran⟩⟩
  | ok child =>
    -- The resume from the frame that ends the message ends in `Q`.
    have ends : Ends evm Q (resume child.1) := by
      rcases hresume child.1 child.2 (meets caller message lt child ran) with
        ⟨after, resumed, hq⟩ | ⟨e, failed, halts, hq⟩
      · rw [resumed]; exact hq
      · rw [failed]; exact ⟨halts, hq⟩
    -- So the frame meets the weakest precondition of its step, and one step reaches `Q`.
    obtain ⟨after, hstep, hq⟩ :=
      (wpFrame_iff running).mp (wpFrame_iff_endsBy.mpr (by rw [sent]; exact ⟨lt, child, ran, ends⟩))
    exact ⟨after, .single hstep, .inl hq⟩

/-- A stronger assumption on the frames that end messages keeps a triple. -/
theorem assumption {callee' : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    {P Q : Evm fork Meter → Prop} (h : HoareOn fork callee S P Q)
    (stronger : ∀ caller message child, callee' caller message child →
      callee caller message child) :
    HoareOn fork callee' S P Q := fun bound runChild meets =>
  h bound runChild fun caller message lt child ran =>
    stronger _ _ _ (meets caller message lt child ran)

/-- A larger set of messages keeps a triple. -/
theorem mono {S' : Evm fork Meter → Message fork → Prop} {P Q : Evm fork Meter → Prop}
    (h : HoareOn fork callee S P Q)
    (larger : ∀ caller message, S caller message → S' caller message) :
    HoareOn fork callee S' P Q := fun bound runChild meets evm hp within =>
  let ⟨after, hreach, hq⟩ := h bound runChild meets evm hp within
  ⟨after, hreach, hq.imp_right fun ⟨running, caller, message, resume, sent, hS, rest⟩ =>
    ⟨running, caller, message, resume, sent, larger caller message hS, rest⟩⟩

/-- A precondition that gives a witness, with a triple from the condition of each witness. -/
theorem of_exists {α : Type} {P Q : Evm fork Meter → Prop} {R : α → Evm fork Meter → Prop}
    (h : ∀ evm, P evm → ∃ x, R x evm) (each : ∀ x, HoareOn fork callee S (R x) Q) :
    HoareOn fork callee S P Q := fun bound runChild meets evm hp within =>
  let ⟨x, hx⟩ := h evm hp
  each x bound runChild meets evm hx within

/-- Consequence: a stronger precondition and a weaker postcondition. -/
theorem consequence {P P' Q Q' : Evm fork Meter → Prop} (h : HoareOn fork callee S P Q)
    (pre : ∀ evm, P' evm → P evm) (post : ∀ evm, Q evm → Q' evm) :
    HoareOn fork callee S P' Q' := fun bound runChild meets evm hp within =>
  let ⟨after, hreach, hq⟩ := h bound runChild meets evm (pre evm hp) within
  ⟨after, hreach, hq.imp_left (post after)⟩

/-- Such a triple is a triple under the same assumption.

A runner that meets the assumption meets it in the weak sense.

A frame whose runner fails on a message of `S` is a frame whose runner fails on its message. -/
theorem toUnder {P Q : Evm fork Meter → Prop} (h : HoareOn fork callee S P Q) :
    HoareUnder fork callee P Q := fun bound runChild meets evm hp within =>
  let ⟨after, hreach, hq⟩ := h bound runChild meets.meetsOk evm hp within
  ⟨after, hreach, hq.imp_right FailsOn.abortsBy⟩

variable [LawfulGasMeter Meter]

/-- Sequence: reach the middle condition, then the postcondition from it. -/
theorem seq {P Q R : Evm fork Meter → Prop}
    (first : HoareOn fork callee S P Q) (second : HoareOn fork callee S Q R) :
    HoareOn fork callee S P R :=
  hoareOn_iff_triple.mpr fun bound runChild meets =>
    (hoareOn_iff_triple.mp first bound runChild meets).seq
      (hoareOn_iff_triple.mp second bound runChild meets)

/-- Each case of the precondition with its own triple. -/
theorem cases {P₁ P₂ Q : Evm fork Meter → Prop} (h₁ : HoareOn fork callee S P₁ Q)
    (h₂ : HoareOn fork callee S P₂ Q) :
    HoareOn fork callee S (fun evm => P₁ evm ∨ P₂ evm) Q :=
  hoareOn_iff_triple.mpr fun bound runChild meets =>
    ((hoareOn_iff_triple.mp h₁ bound runChild meets).cases
      (hoareOn_iff_triple.mp h₂ bound runChild meets)).consequence
      (fun _ hp => match hp with
        | .inl ⟨.inl hp, within⟩ => .inl (.inl ⟨hp, within⟩)
        | .inl ⟨.inr hp, within⟩ => .inr (.inl ⟨hp, within⟩)
        | .inr failed => .inl (.inr failed))
      fun _ hq => hq

/-- A loop whose body may lower the measure by more than one. -/
theorem loop_lt {I : Nat → Evm fork Meter → Prop} {Q : Evm fork Meter → Prop}
    (body : ∀ k, HoareOn fork callee S (I (k + 1)) fun evm => ∃ j < k + 1, I j evm)
    (exit : HoareOn fork callee S (I 0) Q) (n : Nat) : HoareOn fork callee S (I n) Q :=
  hoareOn_iff_triple.mpr fun bound runChild meets =>
    Triple.loop_lt (I := fun k => OrFailsOn S bound runChild (I k))
      (fun k => (hoareOn_iff_triple.mp (body k) bound runChild meets).consequence
        (fun _ hp => hp)
        fun _ hq => match hq with
          | .inl ⟨⟨j, hj, hi⟩, within⟩ => ⟨j, hj, .inl ⟨hi, within⟩⟩
          | .inr failed => ⟨0, Nat.succ_pos k, .inr failed⟩)
      (hoareOn_iff_triple.mp exit bound runChild meets) n

/-- A loop: each run of the body lowers the measure by one, and the exit ends it at 0. -/
theorem loop {I : Nat → Evm fork Meter → Prop} {Q : Evm fork Meter → Prop}
    (body : ∀ k, HoareOn fork callee S (I (k + 1)) (I k))
    (exit : HoareOn fork callee S (I 0) Q) (n : Nat) : HoareOn fork callee S (I n) Q :=
  hoareOn_iff_triple.mpr fun bound runChild meets =>
    Triple.loop (I := fun k => OrFailsOn S bound runChild (I k))
      (fun k => hoareOn_iff_triple.mp (body k) bound runChild meets)
      (hoareOn_iff_triple.mp exit bound runChild meets) n

/-- A run that succeeds through a triple goes on from a frame of the postcondition. -/
theorem runFrame_of_ok {bound : Nat}
    -- The runner of messages, and the precondition and the postcondition.
    {runChild : MessageRunner fork Meter bound} {P Q : Evm fork Meter → Prop}
    -- The triple holds, and its runner may fail on the messages of `S`.
    (h : HoareOn fork callee S P Q)
    -- Every frame that the runner gives meets the assumption.
    (meets : MeetsOk callee runChild)
    -- A frame, and a stopped frame.
    {evm stopped : Evm fork Meter}
    -- The frame `evm` meets the precondition.
    (hp : P evm)
    -- The gas of the frame is at most the bound on the gas of messages.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the stopped frame `stopped`, and returns no error.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    -- Some frame `after` meets the postcondition.
    ∃ after, Q after ∧
      -- The gas of `after` is at most the bound.
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
      -- The loop runs `after` to `stopped` too.
      runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok stopped := by
  obtain ⟨after, hreach, hq | ⟨running, caller, message, resume, sent, -, lt, e, failed⟩⟩ :=
    h bound runChild meets evm hp within
  · rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within] at hs
    exact ⟨after, hq, _, hs⟩
  · rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within,
      runFrame_of_runChild_eq_error running sent lt failed] at hs
    cases hs

end HoareOn

/-- A successful run through a triple over the steps goes on from a frame of the postcondition. -/
theorem Hoare.runFrame_of_ok [LawfulGasMeter Meter] {bound : Nat}
    -- Any runner of messages, and the precondition and the postcondition.
    {runChild : MessageRunner fork Meter bound} {P Q : Evm fork Meter → Prop}
    -- The triple over the steps holds.
    (h : Hoare fork P Q)
    -- A frame, and a stopped frame.
    {evm stopped : Evm fork Meter}
    -- The frame `evm` meets the precondition.
    (hp : P evm)
    -- The gas of the frame is at most the bound, which may be any such bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the stopped frame `stopped`, and returns no error.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok stopped) :
    -- Some frame `after` meets the postcondition.
    ∃ after, Q after ∧
      -- The gas of `after` is at most the bound.
      ∃ within' : GasMeter.gasHeld after.gas ≤ bound,
      -- The loop runs `after` to `stopped` too.
      runFrame (step fork) (step_decreases fork) bound runChild after within' = .ok stopped :=
  HoareOn.runFrame_of_ok (callee := fun _ _ _ => True) (S := fun _ _ => False)
    (HoareOn.of_hoare h) (fun _ _ _ _ _ => trivial) hp within hs

/-- A triple under an assumption is a triple whose runner may fail on every message.

A runner whose frames meet the assumption becomes one that meets it, when its errors abort.

That change keeps its steps, and the frames on which it fails. -/
theorem HoareUnder.toOn {P Q : Evm fork Meter → Prop} (h : HoareUnder fork callee P Q) :
    HoareOn fork callee (fun _ _ => True) P Q := by
  intro bound runChild meets evm hp within
  let aborting : MessageRunner fork Meter bound := fun caller message lt =>
    match runChild caller message lt with
    | .ok child => .ok child
    | .error _ => .error (.unknownBlockHash 0)
  have same : ∀ caller message lt child,
      aborting caller message lt = .ok child → runChild caller message lt = .ok child := by
    intro caller message lt child ran
    simp only [aborting] at ran
    split at ran <;> simp_all
  have meets' : Meets callee aborting := by
    refine ⟨fun caller message lt child ran => meets caller message lt child
      (same caller message lt child ran), fun caller message lt e ran => ?_⟩
    simp only [aborting] at ran
    split at ran
    · cases ran
    · cases ran
      rfl
  have steps : ∀ {a b : Evm fork Meter}, StepBy fork bound aborting a b →
      StepBy fork bound runChild a b := by
    intro a b hs
    cases hs with
    | step hs => exact .step hs
    | child running sent lt ran resumed =>
      exact .child running sent lt (same _ _ lt _ ran) resumed
    | childHalt running sent lt ran failed halts =>
      exact .childHalt running sent lt (same _ _ lt _ ran) failed halts
  obtain ⟨after, hreach, hq | ⟨running, caller, message, resume, sent, lt, e, failed⟩⟩ :=
    h bound aborting meets' evm hp within
  · exact ⟨after, hreach.mono steps, .inl hq⟩
  · refine ⟨after, hreach.mono steps,
      .inr ⟨running, caller, message, resume, sent, trivial, lt, ?_⟩⟩
    simp only [aborting] at failed
    split at failed
    · cases failed
    · exact ⟨_, by assumption⟩

/-- A triple whose runner may fail on every message is a triple under the same assumption.

So a triple under an assumption is the case of the set of every message. -/
theorem hoareOn_true_iff {P Q : Evm fork Meter → Prop} :
    HoareOn fork callee (fun _ _ => True) P Q ↔ HoareUnder fork callee P Q :=
  ⟨HoareOn.toUnder, HoareUnder.toOn⟩

namespace SpecOn

/-- Sequence: reach the middle condition, then a stopped frame of the postcondition from it. -/
theorem seq [LawfulGasMeter Meter] {P Q R : Evm fork Meter → Prop}
    (first : HoareOn fork callee S P Q) (second : SpecOn fork callee S Q R) :
    SpecOn fork callee S P R := HoareOn.seq first second

/-- Consequence for a specification. -/
theorem consequence {P P' Q Q' : Evm fork Meter → Prop} (h : SpecOn fork callee S P Q)
    (pre : ∀ evm, P' evm → P evm) (post : ∀ evm, Q evm → Q' evm) : SpecOn fork callee S P' Q' :=
  HoareOn.consequence h pre fun evm ⟨hs, hq⟩ => ⟨hs, post evm hq⟩

/-- A specification with no message holds under every assumption and for every set of messages. -/
theorem of_spec {P Q : Evm fork Meter → Prop} (h : Spec fork P Q) : SpecOn fork callee S P Q :=
  HoareOn.of_hoare h

/-- A larger set of messages keeps a specification. -/
theorem mono {S' : Evm fork Meter → Message fork → Prop} {P Q : Evm fork Meter → Prop}
    (h : SpecOn fork callee S P Q)
    (larger : ∀ caller message, S caller message → S' caller message) :
    SpecOn fork callee S' P Q := HoareOn.mono h larger

/-- Such a specification is a specification under the same assumption. -/
theorem toUnder {P Q : Evm fork Meter → Prop} (h : SpecOn fork callee S P Q) :
    SpecUnder fork callee P Q := HoareOn.toUnder h

/-- From a frame of the precondition, the loop stops in a frame of the postcondition, or fails. -/
theorem runFrame [LawfulGasMeter Meter] {bound : Nat} {runChild : MessageRunner fork Meter bound}
    -- The precondition and the postcondition.
    {P Q : Evm fork Meter → Prop}
    -- The specification holds, and its runner may fail on the messages of `S`.
    (h : SpecOn fork callee S P Q)
    -- Every frame that the runner gives meets the assumption.
    (meets : MeetsOk callee runChild)
    -- A frame.
    {evm : Evm fork Meter}
    -- The frame `evm` meets the precondition.
    (hp : P evm)
    -- The gas of the frame is at most the bound, which may be any such bound.
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    -- The loop gives a stopped frame `stopped`.
    (∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧
      -- The frame `stopped` meets the postcondition.
      Q stopped) ∨
    -- Or the steps reach a frame `after` from `evm`.
    ∃ after caller message resume lt e, Reaches (StepBy fork bound runChild) evm after ∧
      -- The frame `after` is running.
      after.running = true ∧
      -- Its step hands the frame `caller` and a message to the runner.
      step fork after = .ok (.child caller message resume) ∧
      -- The message is in `S`.
      S caller message ∧
      -- The runner fails on that message with the error `e`.
      runChild caller message lt = .error e ∧
      -- The loop fails with the same error.
      runFrame (step fork) (step_decreases fork) bound runChild evm within = .error e := by
  obtain ⟨after, hreach, ⟨halted, hq⟩ | failed⟩ := h bound runChild meets evm hp within
  · rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within,
      runFrame_of_running_eq_false halted]
    exact .inl ⟨after, rfl, hq⟩
  · obtain ⟨running, caller, message, resume, sent, hS, lt, e, ran⟩ := failed
    rw [runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq hreach within]
    exact .inr ⟨after, caller, message, resume, lt, e, hreach, running, sent, hS, ran,
      runFrame_of_runChild_eq_error running sent lt ran⟩

/-- A frame whose runner fails on a named message cannot take a step. -/
private theorem stepBy_false_of_failsOn {S : Evm fork Meter → Message fork → Prop}
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {a b : Evm fork Meter}
    (bad : FailsOn S bound runChild a) (move : StepBy fork bound runChild a b) : False := by
  obtain ⟨_, c, m, k, sent, _, lt, e, failed⟩ := bad
  cases move with
  | step h => exact h.not_child sent
  | child _ other _ ran _ =>
    rw [sent] at other
    cases other
    rw [failed] at ran
    cases ran
  | childHalt _ other _ ran _ _ =>
    rw [sent] at other
    cases other
    rw [failed] at ran
    cases ran

/-- A named-failure triple holds exactly when it holds under the same assumption and bounds calls.

The runner only needs to meet the callee condition on the named set. -/
theorem iff_specUnder_and_child {callee : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    {S : Evm fork Meter → Message fork → Prop} {P Q : Evm fork Meter → Prop} :
    -- A specification that may fail on messages of `S`.
    SpecOn fork callee S P Q ↔
    -- Holds under the same callee assumption,
    SpecUnder fork callee P Q ∧
    -- and every reachable running frame that sends a child message sends one in `S`,
    ∀ bound (runChild : MessageRunner fork Meter bound),
      -- whenever the runner meets the callee assumption on `S`.
      MeetsOk (fun caller message result => S caller message → callee caller message result)
        runChild →
      -- Starting from any frame in the precondition within the gas bound.
      ∀ start, P start → GasMeter.gasHeld start.gas ≤ bound →
      -- At any reachable running frame that issues a child message,
      ∀ reached, Reaches (StepBy fork bound runChild) start reached → reached.running = true →
      ∀ caller message resume, step fork reached = .ok (.child caller message resume) →
      -- that outgoing request lies in `S`.
      S caller message := by
  constructor
  · intro spec
    refine ⟨spec.toUnder, ?_⟩
    intro bound runChild localOk start hp within reached path active caller message resume sent
    classical
    let cut : MessageRunner fork Meter bound := fun x y lt =>
      if S x y then runChild x y lt else .error (.outOfGas)
    have allowed : ∀ x y lt v, cut x y lt = .ok v → S x y ∧ runChild x y lt = .ok v := by
      intro x y lt v ok
      unfold cut at ok
      split at ok
      · exact ⟨by assumption, ok⟩
      · cases ok
    have meets : MeetsOk callee cut := by
      intro x y lt v ok
      obtain ⟨inside, ran⟩ := allowed x y lt v ok
      exact localOk x y lt v ran inside
    have lift : ∀ {u v}, StepBy fork bound cut u v → StepBy fork bound runChild u v := by
      intro u v move
      cases move with
      | step h => exact .step h
      | child live call lt ran back =>
        exact .child live call lt (allowed _ _ lt _ ran).2 back
      | childHalt live call lt ran err halt =>
        exact .childHalt live call lt (allowed _ _ lt _ ran).2 err halt
    obtain ⟨last, trail, done⟩ := spec bound cut meets start hp within
    have follow : Reaches (StepBy fork bound cut) reached last := by
      clear hp within
      induction path with
      | refl => exact trail
      | step move _ ih =>
        cases trail with
        | refl =>
          rcases done with ⟨stop, _⟩ | bad
          · rw [move.running] at stop
            cases stop
          · obtain ⟨live, x, y, f, call, inside, lt, e, failure⟩ := bad
            have err : runChild x y lt = .error e := by simpa [cut, inside] using failure
            exact (stepBy_false_of_failsOn (S := S)
              ⟨live, x, y, f, call, inside, lt, e, err⟩ move).elim
        | step first rest =>
          cases move.deterministic (lift first)
          exact ih active sent rest
    cases follow with
    | refl =>
      rcases done with ⟨stop, _⟩ | ⟨_, x, y, f, call, inside, _⟩
      · rw [active] at stop
        cases stop
      · rw [sent] at call
        cases call
        exact inside
    | step first _ =>
      cases first with
      | step h => exact (h.not_child sent).elim
      | child _ call lt ran _ =>
        rw [sent] at call
        cases call
        exact (allowed _ _ lt _ ran).1
      | childHalt _ call lt ran _ _ =>
        rw [sent] at call
        cases call
        exact (allowed _ _ lt _ ran).1
  · rintro ⟨under, all⟩ bound runChild meets start hp within
    obtain ⟨reached, path, stop | bad⟩ := HoareUnder.toOn under bound runChild meets start hp within
    · exact ⟨reached, path, .inl stop⟩
    obtain ⟨live, caller, message, resume, call, _, failed⟩ := bad
    have inside := all bound runChild (fun x y lt v ok _ => meets x y lt v ok)
      start hp within reached path live caller message resume call
    exact ⟨reached, path, .inr ⟨live, caller, message, resume, call, inside, failed⟩⟩

end SpecOn

end EthLib.Execution.Evm.Logic
