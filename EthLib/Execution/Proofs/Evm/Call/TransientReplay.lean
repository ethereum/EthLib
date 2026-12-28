module

public import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Call.Reads
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Instructions.Static
import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage

/-!
# Proofs: replay transient storage from the trace of a message

An observer of a run records each step and the end of each message that a step sends.

From that trace alone, a replay rebuilds the word of one transient slot.

TSTORE writes the word, and a message that fails puts back the word it started from (EIP-1153).

Every step of the run starts from the replayed word, so each TLOAD reads it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

set_option autoImplicit false

open EthLib EthLib.Execution EthLib.Execution.Evm
open EthLib.Base (Fork U256 Address Bytes32)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter]
variable {f g : Evm fork Meter}

private def sameSlot (f g : Evm fork Meter) : Prop :=
  ∀ a k, g.state.getTransientStorage a k = f.state.getTransientStorage a k

omit [GasMeter Meter] in
private theorem of_static (h : StaticStep f g) : sameSlot f g :=
  fun a k => (h.state a List.not_mem_nil).2.2 k

private theorem modified {t u : TransactionState} {a : Address}
    {f : State.Account → Except State.StateError State.Account}
    (h : t.modifyState fork a f = .ok u) : u.transientStorage = t.transientStorage := by
  obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  split <;> rfl

private theorem kept_sstore (h : sstoreStep f = .ok g) : sameSlot f g := by
  obtain ⟨-, x, _, _, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have ha := (staticStep_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes x)).trans
    (staticStep_recordStorageRead _ e2.message.currentTarget (U256.toBeBytes x))
  rcases h with ⟨e4, e5, st, h4, h5, -, hst, rfl⟩ | ⟨e, -, rfl⟩
  · have hs5 : e5.state = (recordStorageRead (accessStorageKey e2 e2.message.currentTarget
        (U256.toBeBytes x)).2 e2.message.currentTarget (U256.toBeBytes x)).state := by
      have h4s : e4.state = (refillStateGas (recordStorageRead (accessStorageKey e2
          e2.message.currentTarget (U256.toBeBytes x)).2 e2.message.currentTarget
          (U256.toBeBytes x)) _).state := (chargeGas_sameContext h4).state
      have h5s : e5.state = e4.state := by
        unfold chargeStateGas at h5
        cases hcs : GasMeter.chargeState e4.gas _ with
        | error e => rw [hcs] at h5; cases h5
        | ok g' => rw [hcs] at h5; cases h5; rfl
      exact h5s.trans h4s
    exact fun a k => (getTransientStorage_setStorage (Base.mapError_ok_iff.mp hst) a k).trans
      (by rw [hs5]; exact of_static ((StaticStep.of_sameContext c2).trans ha) a k)
  · exact of_static ((StaticStep.of_sameContext c2).trans
      (ha.trans (staticStep_exceptionalHalt _ _)))

private theorem kept_selfdestruct (h : selfdestructStep fork f = .ok g) : sameSlot f g := by
  obtain ⟨word, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ :=
    selfdestructStep_eq_ok h
  · suffices g.state.transientStorage = paid.state.transientStorage by
      intro a k
      exact Eq.trans (by simp only [getTransientStorage, this]) (of_static hpaid a k)
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps finished
    unfold selfdestructTransfer at hst
    split at hst
    · obtain ⟨_, h1, hst⟩ := Base.bind_ok_iff.mp hst
      obtain ⟨_, h2, h3⟩ := Base.bind_ok_iff.mp h1
      have hm := (modified h3).trans (modified h2)
      split at hst
      · exact (modified hst).trans hm
      · cases hst
        exact hm
    · obtain ⟨_, h1, hst⟩ := Base.bind_ok_iff.mp hst
      exact (modified hst).trans (modified h1)
  · obtain ⟨error, rfl⟩ := halted
    exact of_static (hpaid.trans (staticStep_exceptionalHalt _ _))

-- The step of an instruction is TSTORE or keeps every transient word; TLOAD runs its own step.
private theorem slot_instruction {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hr : instruction fork op = some run) (h : run f = .ok g) :
    (op = .tstore ∧ tstoreStep f = .ok g) ∨
      (op ≠ .tstore ∧ sameSlot f g ∧ (op = .tload → tloadStep f = .ok g)) := by
  -- Every other table holds neither TSTORE nor TLOAD.
  have other (kept : sameSlot f g) (ns : op ≠ .tstore) (nl : op ≠ .tload) :
      (op = .tstore ∧ tstoreStep f = .ok g) ∨
        (op ≠ .tstore ∧ sameSlot f g ∧ (op = .tload → tloadStep f = .ok g)) :=
    .inr ⟨ns, kept, fun e => absurd e nl⟩
  apply instruction_cases hr <;> intro hf
  · refine other (of_static (.of_sameContext (stackOnlyStep_sameContext hf h))) ?_ ?_ <;>
      rintro rfl <;> simp [stackOnlyStep] at hf
  · refine other (of_static (.of_sameContext (controlFlowStep_sameContext hf h))) ?_ ?_ <;>
      rintro rfl <;> simp [controlFlowStep] at hf
  · refine other (of_static (.of_sameContext (memoryDataStep_sameContext hf h))) ?_ ?_ <;>
      rintro rfl <;> simp [memoryDataStep] at hf
  · refine other (of_static (staticStep_returnOpStep hf h)) ?_ ?_ <;>
      rintro rfl <;> simp [returnOpStep] at hf
  · refine other (of_static (.of_sameContext (environmentStep_sameContext hf h))) ?_ ?_ <;>
      rintro rfl <;> simp [environmentStep] at hf
  · refine other (of_static (staticStep_accountStep hf h)) ?_ ?_ <;>
      rintro rfl <;> simp [accountStep] at hf
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact other (of_static (staticStep_sloadStep h)) nofun nofun
    case sstore => subst hf; exact other (kept_sstore h) nofun nofun
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact .inr ⟨nofun, of_static (.of_sameContext (tloadStep_sameContext h)), fun _ => h⟩
    · exact .inl ⟨rfl, h⟩
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    exact other (fun a k => by rw [hs]) nofun nofun
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact other (kept_selfdestruct h) nofun nofun

-- No opcode of transient storage sends a call or a creation.
private theorem not_transient_of_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hm : messageInstruction fork op = some run) : op ≠ .tstore ∧ op ≠ .tload := by
  constructor <;> rintro rfl <;>
    simp [messageInstruction, callInstruction, callInstructionFor, createInstruction] at hm

-- The state of the frame that a step goes on with, or that sends the message.
private def launchState : StepResult fork Meter → TransactionState
  | .next g | .child g _ _ => g.state

variable {r : StepResult fork Meter}

private theorem kept_call {kind : CallKind}
    (h : callStep kind f = .ok r) :
    (launchState r).transientStorage = f.state.transientStorage := by
  have hc := h
  rw [callStep_eq] at hc
  obtain ⟨⟨call, popped⟩, pop, -⟩ := Base.bind_ok_iff.mp hc
  have st := state_callStep pop h
  cases r <;> dsimp only [launchState] at st ⊢
  case' next =>
    rcases st with ⟨-, -, hh, -⟩ | ⟨hh, -⟩ | hh <;> rw [hh]
    · rfl
  case' child => rw [st]
  all_goals
    cases ((f.state.getAccountCode call.address).mapError EvmError.state).toOption.bind
      (delegateOf f.message.txEnv call.address) <;> rfl

private theorem kept_create {two : CreateKind}
    (h : createStep two f = .ok r) :
    (launchState r).transientStorage = f.state.transientStorage := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  rw [← run.sameContext.state]
  rcases state_launchCreate launched with ⟨-, after, rfl, hs⟩ | ⟨-, -, -, _, -, rest⟩
  · simp only [launchState, hs]
    rfl
  · cases r <;> dsimp only [launchState] at rest ⊢
    · rcases rest with ⟨hs, -⟩ | ⟨-, hi⟩
      · rw [hs]; rfl
      · exact (modified hi).trans rfl
    · exact (modified rest.2).trans rfl

-- A step that sends a message keeps the transient storage in the frame that sends it.
private theorem kept_child {caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (s : step fork f = .ok (.child caller message resume)) :
    caller.state.transientStorage = f.state.transientStorage := by
  rcases step_eq_ok_iff.mp s with ⟨-, h⟩ | ⟨-, op, -, ⟨_, _, -, -, h⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases h
  · cases h
  · rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact kept_call hrun
    · exact kept_create hrun

/-- The word of one transient slot after a trace whose newest event comes first.

The second part lists the words that the open messages saved, newest first.

Of a step, it reads only the opcode, the stack, the current account and the kind of its result.

Of the end of a message, it reads only whether the frame failed.

It is meant for the trace of one run, where each end of a message follows the step that sent it. -/
def transientReplay (entry : U256) (address : Address) (key : Bytes32) :
    List (RunEvent fork Meter) → U256 × List U256
  | [] => (entry, [])
  | .step evm result :: earlier =>
    let prev := transientReplay entry address key earlier
    match result, evm.stack.val with
    -- EIP-1153: TSTORE writes its value at its key in the transient storage of the current account.
    | .ok (.next _), slot :: value :: _ =>
      if (∃ h : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some .tstore) ∧
          evm.message.currentTarget = address ∧ U256.toBeBytes slot = key then
        (value, prev.2)
      else prev
    -- A step that sends a message saves the word, for the message to put back if it fails.
    | .ok (.child _ _ _), _ => (prev.1, prev.1 :: prev.2)
    | _, _ => prev
  | .ended child :: earlier =>
    let prev := transientReplay entry address key earlier
    match prev.2 with
    -- EIP-1153: a message that fails reverts its writes of transient storage.
    | old :: saved => (if child.error.isSome then old else prev.1, saved)
    | [] => prev

/-- A trace, newest event first, of a run that ends with the frame `ended` replays each slot.

The replay of a transient slot starts from its word in the state `state` the run is sent from. -/
def ReplaysTransientStorage (state : TransactionState) (ended : Evm fork Meter)
    (trace : List (RunEvent fork Meter)) : Prop :=
  ∀ address key,
    let replay := transientReplay (state.getTransientStorage address key) address key;
    -- Each step starts from the word that the events before it replay.
    (∀ later evm result earlier, trace = later ++ .step evm result :: earlier →
      evm.state.getTransientStorage address key = (replay earlier).1) ∧
    -- A TLOAD of the slot pushes that word in place of its key.
    (∀ later evm after earlier, trace = later ++ .step evm (.ok (.next after)) :: earlier →
      (∃ h : evm.pc < evm.code.size, Op.ofByte fork evm.code[evm.pc] = some .tload) →
      ∀ slot rest, evm.stack.val = slot :: rest → evm.message.currentTarget = address →
        U256.toBeBytes slot = key → after.stack.val = (replay earlier).1 :: rest) ∧
    -- The run ends with the replayed word, or with the starting word if it fails.
    ended.state.getTransientStorage address key =
      if ended.error.isSome then state.getTransientStorage address key else (replay trace).1

variable {entry : U256} {address : Address} {key : Bytes32} {p : List (RunEvent fork Meter)}

omit [GasMeter Meter] in
private theorem replay_error {e : EvmError} :
    transientReplay entry address key (.step f (.error e) :: p) =
      transientReplay entry address key p := by
  simp only [transientReplay]

omit [GasMeter Meter] in
private theorem replay_child {caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} :
    transientReplay entry address key (.step f (.ok (.child caller message resume)) :: p) =
      ((transientReplay entry address key p).1,
        (transientReplay entry address key p).1 :: (transientReplay entry address key p).2) := by
  simp only [transientReplay]

omit [GasMeter Meter] in
private theorem replay_ended {c : Evm fork Meter} {old : U256} {tail : List U256}
    (h : (transientReplay entry address key p).2 = old :: tail) :
    transientReplay entry address key (.ended c :: p) =
      (if c.error.isSome then old else (transientReplay entry address key p).1, tail) := by
  simp only [transientReplay, h]

omit [GasMeter Meter] in
private theorem replay_next_snd :
    (transientReplay entry address key (.step f (.ok (.next g)) :: p)).2 =
      (transientReplay entry address key p).2 := by
  simp only [transientReplay]
  split <;> (try split) <;> first | rfl | simp_all

omit [GasMeter Meter] in
private theorem replay_keep
    (no : ¬∃ h : f.pc < f.code.size, Op.ofByte fork f.code[f.pc] = some .tstore) :
    transientReplay entry address key (.step f (.ok (.next g)) :: p) =
      transientReplay entry address key p := by
  simp only [transientReplay]
  split
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun h => no h.1)
  all_goals first | rfl | simp_all

omit [GasMeter Meter] in
private theorem replay_tstore {x v : U256} {rest : List U256}
    (yes : ∃ h : f.pc < f.code.size, Op.ofByte fork f.code[f.pc] = some .tstore)
    (hs : f.stack.val = x :: v :: rest) :
    (transientReplay entry address key (.step f (.ok (.next g)) :: p)).1 =
      if f.message.currentTarget = address ∧ U256.toBeBytes x = key then v
      else (transientReplay entry address key p).1 := by
  simp only [transientReplay, hs]
  by_cases hm : f.message.currentTarget = address ∧ U256.toBeBytes x = key
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨yes, hm⟩), ite_eq_left_of_eq_true _ _ (eq_true hm)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hm h.2),
      ite_eq_right_of_eq_false _ _ (eq_false hm)]

-- A step that goes on in its frame leaves the replayed word in the next frame.
private theorem slot_next (s : step fork f = .ok (.next g))
    (start : f.state.getTransientStorage address key = (transientReplay entry address key p).1) :
    g.state.getTransientStorage address key =
      (transientReplay entry address key (.step f (.ok (.next g)) :: p)).1 := by
  rcases step_eq_ok_iff.mp s with ⟨past, he⟩ |
      ⟨within, op, dec, ⟨run, after, hr, hrun, he⟩ | ⟨run, -, hm, hrun⟩⟩
  · cases he
    rw [replay_keep fun ⟨h, _⟩ => absurd h (Nat.not_lt.mpr past)]
    exact start
  · cases he
    -- When the replay sees TSTORE, the step runs TSTORE.
    have decodes : (∃ h : f.pc < f.code.size, Op.ofByte fork f.code[f.pc] = some .tstore) →
        op = .tstore := fun ⟨_, d⟩ => Option.some.inj (dec.symm.trans d)
    rcases slot_instruction hr hrun with ⟨rfl, h⟩ | ⟨ne, kept, -⟩
    · obtain ⟨⟨x, _⟩, h1, h'⟩ := Base.bind_ok_iff.mp h
      obtain ⟨⟨v, r⟩, h2, -⟩ := Base.bind_ok_iff.mp h'
      have hs : f.stack.val = x :: v :: r.stack.val := by
        rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1]
      rw [replay_tstore ⟨within, dec⟩ hs]
      split
      · rename_i eq
        rw [← eq.1, ← eq.2]
        exact tstoreStep_getTransientStorage hs h
      · rename_i ne
        rw [← start]
        apply tstoreStep_getTransientStorage_of_ne hs h
        by_cases ha : address = f.message.currentTarget
        · exact .inr fun hk => ne ⟨ha.symm, hk.symm⟩
        · exact .inl ha
    · rw [replay_keep fun d => ne (decodes d), kept address key]
      exact start
  · have ne := (not_transient_of_messageInstruction hm).1
    rw [replay_keep fun ⟨_, d⟩ => ne (Option.some.inj (dec.symm.trans d))]
    have eq : g.state.transientStorage = f.state.transientStorage := by
      rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact kept_call hrun
      · exact kept_create hrun
    simpa only [getTransientStorage, eq] using start

private abbrev Trace (fork : Fork) (Meter : Type) := List (RunEvent fork Meter)

variable (t : TransactionState) (a : Address) (k : Bytes32)

-- The replay of one slot from its word in the state `t` that the message is sent from.
private abbrev replayed (p : Trace fork Meter) : U256 × List U256 :=
  transientReplay (t.getTransientStorage a k) a k p

-- An event agrees with the replay of the events before it, and a step is the real step.
private def Agrees (p : Trace fork Meter) : RunEvent fork Meter → Prop
  | .step f r => f.state.getTransientStorage a k = (replayed t a k p).1 ∧ step fork f = r
  | .ended c => ∃ old tail, (replayed t a k p).2 = old :: tail ∧
      c.state.getTransientStorage a k = if c.error.isSome then old else (replayed t a k p).1

-- Every event of the trace agrees with the replay of the events before it.
private def AllAgree (l : Trace fork Meter) : Prop :=
  ∀ q e p, l = q ++ e :: p → Agrees t a k p e

-- The trace agrees, and the state `u` holds the replayed word.
private def Ready (l : Trace fork Meter) (u : TransactionState) : Prop :=
  AllAgree t a k l ∧ u.getTransientStorage a k = (replayed t a k l).1

-- A frame run from the trace `l` to `p` keeps the saved words, and holds the word with no error.
private def FrameEnd (l : Trace fork Meter) (f : Evm fork Meter) (p : Trace fork Meter) : Prop :=
  AllAgree t a k p ∧ (replayed t a k p).2 = (replayed t a k l).2 ∧
    (f.error = none → f.state.getTransientStorage a k = (replayed t a k p).1)

-- A message run from `l` to `p` ends with the replayed word, or the word of `l` after an error.
private def MessageEnd (l : Trace fork Meter) (f : Evm fork Meter) (p : Trace fork Meter) :
    Prop :=
  AllAgree t a k p ∧ (replayed t a k p).2 = (replayed t a k l).2 ∧
    f.state.getTransientStorage a k =
      if f.error.isSome then (replayed t a k l).1 else (replayed t a k p).1

variable {t a k}

private theorem extend {l : Trace fork Meter} {e : RunEvent fork Meter}
    (v : AllAgree t a k l) (j : Agrees t a k l e) : AllAgree t a k (e :: l) := by
  intro q e' p h
  cases q with
  | nil => cases h; exact j
  | cons x q => exact v q e' p (List.cons.inj h).2

private theorem rollback_ok {l p : Trace fork Meter} {u : TransactionState}
    (hr : Ready t a k l u) (h : FrameEnd t a k l f p) :
    MessageEnd t a k l (rollbackOnError u f) p := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold rollbackOnError
  cases he : f.error with
  | some e => exact hr.2
  | none => simpa only [he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using h.2.2 he

variable [LawfulGasMeter Meter]

private theorem loop {bound : Nat}
    {runChild : MessageRunnerIn (StateT (Trace fork Meter) (Except EvmError)) fork Meter bound}
    -- Each message that a step sends ends as the replay says.
    (children : ∀ caller message lt s r, Ready t a k s caller.state →
      runChild caller message lt s = .ok r → MessageEnd t a k s r.1.val r.2)
    -- The frame starts within its gas bound.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    {s : Trace fork Meter}
    -- The frame holds the replayed word of the trace so far.
    (start : Ready t a k s evm.state)
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × Trace fork Meter}
    -- The observer records the run.
    (run : runFrameWith (fun event => modify (List.cons event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    -- The frame ends as the replay says.
    FrameEnd t a k s r.1.val r.2 := by
  induction h : measure evm using Nat.strongRecOn generalizing evm s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (List.cons event)) (step fork)
    (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
      exact ⟨extend start.1 ⟨start.2, hs⟩, by simp only [replayed, replay_error],
        by intro he; cases he⟩
    · rename_i after
      have st : Ready t a k (.step evm (.ok (.next after)) :: s) after.state :=
        ⟨extend start.1 ⟨start.2, hs⟩, slot_next hs start.2⟩
      obtain ⟨ok, saved, endEq⟩ := ih _ (step_decreases fork running hs) _ _ st run rfl
      exact ⟨ok, saved.trans replay_next_snd, endEq⟩
    · rename_i caller message resume
      obtain ⟨_, hobs, run⟩ := Base.stateT_bind_eq_ok run
      cases hobs
      obtain ⟨⟨⟨child, used⟩, s'⟩, hr, run⟩ := Base.stateT_bind_eq_ok run
      obtain ⟨_, hend, run⟩ := Base.stateT_bind_eq_ok run
      cases hend
      have mid : Ready t a k (.step evm (.ok (.child caller message resume)) :: s) caller.state :=
        ⟨extend start.1 ⟨start.2, hs⟩, by
          simpa only [replayed, replay_child, getTransientStorage, kept_child hs] using start.2⟩
      obtain ⟨v, stack, eq⟩ := children _ _ _ _ _ mid hr
      simp only [replayed, replay_child] at stack eq
      have back : Ready t a k (.ended child :: s') child.state :=
        ⟨extend v ⟨_, _, stack, eq⟩, by simpa only [replayed, replay_ended stack] using eq⟩
      have pop : (replayed t a k (.ended child :: s')).2 = (replayed t a k s).2 := by
        simp only [replayed, replay_ended stack]
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
        exact ⟨back.1, pop, by intro he; cases he⟩
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        have cont : Ready t a k (.ended child :: s') after.state := by
          rw [(sameContext_of_step_eq_child hs hres).state, state_incorporateChild]
          exact back
        obtain ⟨ok, st, endEq⟩ := ih _ ((step_decreases fork running hs).2 child _ used hres) _ _
          cont run rfl
        exact ⟨ok, st.trans pop, endEq⟩
  · simp only [running] at hm
    subst hm
    cases run
    exact ⟨start.1, rfl, fun _ => start.2⟩

omit [LawfulGasMeter Meter] in
private theorem kept_code {u v : TransactionState} {target : Address} {code : ByteArray}
    (h : u.setCode fork target code = .ok v) : v.transientStorage = u.transientStorage := by
  unfold TransactionState.setCode at h
  dsimp only at h
  have hmod := modified h
  split at hmod <;> exact hmod

omit [LawfulGasMeter Meter] in
private theorem deposited {l p : Trace fork Meter} {u : TransactionState}
    (hr : Ready t a k l u) (h : MessageEnd t a k l f p) (hd : depositCode fork u f = .ok g) :
    MessageEnd t a k l g p := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases depositCode_cases_error hd with ⟨hs, he⟩ | ⟨fe, ge, -, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Option.isSome_iff_ne_none.mpr he)), hs,
      getTransientStorage_restoreTxState]
    exact hr.2
  · have kept : g.state.transientStorage = f.state.transientStorage := by
      rcases hs with hs | hs
      · rw [hs]
      · exact kept_code hs
    have word := h.2.2
    simp only [fe, ge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at word ⊢
    simpa only [getTransientStorage, kept] using word

private theorem precompile_cases {Meter : Type} (fork : Fork) {α : Type}
    {x : Option (Evm fork Meter)}
    -- Handle a returned frame.
    {g : (after : Evm fork Meter) → x = some after → α}
    -- Handle no frame.
    {b : x = none → α}
    -- The match on `x` satisfies `P`.
    (P : α → Prop) (h : P (match (generalizing := false) eq : x with
      | some after => g after eq
      | none => b eq)) :
    -- So `P` holds for the branch that `x` selects.
    (∃ after h, P (g after h)) ∨ ∃ h, P (b h) := by
  rcases x with _ | _
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨_, rfl, h⟩

private theorem messages (t : TransactionState) (a : Address) (k : Bytes32) (n : Nat) :
    -- At gas `n`, a call ends as the replay says.
    ∀ m : Message fork, m.gas = n →
    (∀ u v (b : Meter) held s r, Ready t a k s u →
      processMessageWith (M := StateT (Trace fork Meter) (Except EvmError)) fork
        (fun e => modify (List.cons e)) m u v b held s = .ok r → MessageEnd t a k s r.1.val r.2) ∧
    -- So does a creation, with its code deposited.
    (∀ u v (b : Meter) held s r, Ready t a k s u →
      processCreateMessageWith (M := StateT (Trace fork Meter) (Except EvmError)) fork
        (fun e => modify (List.cons e)) m u v b held s = .ok r →
          MessageEnd t a k s r.1.val r.2) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m gas
  -- A creation runs its init code as a call with the same gas.
  refine (and_iff_left_of_imp ?_).mpr ?_
  rotate_left
  · intro u v b held s r st wrapped
    rw [processMessageWith] at wrapped
    obtain ⟨r', run, -⟩ := Base.stateT_map_eq_ok wrapped
    simp only [Functor.map, StateT.map] at wrapped
    rw [run] at wrapped
    cases wrapped
    apply rollback_ok st
    dsimp only at run
    have hstart : (startState fork m u).transientStorage = u.transientStorage := by
      rcases startState_cases m u with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
      simp only [TransactionState.touchAccount]
      split <;> rfl
    split at run <;> rename_i ht <;> obtain ⟨_, he, run⟩ := Base.stateT_bind_eq_ok run
    case' isTrue =>
      rcases hmv : (startState fork m u).moveEther fork m.caller m.currentTarget m.value with
        e | moved
      · rw [hmv] at he; cases he
      rw [hmv] at he; cases he
      have hmove : moved.transientStorage = (startState fork m u).transientStorage := by
        unfold TransactionState.moveEther at hmv
        obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp hmv
        exact (modified h2).trans (modified h1)
      have eq : moved.getTransientStorage a k = (replayed t a k s).1 := by
        simp only [getTransientStorage, hmove, hstart]
        exact st.2
    case' isFalse =>
      cases he
      have eq : (startState fork m u).getTransientStorage a k = (replayed t a k s).1 := by
        simp only [getTransientStorage, hstart]
        exact st.2
    all_goals
      dsimp only at run
      rcases hp : precompileAddress fork m with _ | address
      · simp only [hp] at run
        refine loop (bound := m.gas) (fun caller child lt s' r'' mid h => ?_) _ held
          ⟨st.1, eq⟩ run
        have lt' : child.gas < n := gas ▸ lt
        cases ht' : child.target <;> simp only [ht'] at h
        · exact (ih _ lt' child rfl).2 _ _ _ _ _ _ mid h
        · exact (ih _ lt' child rfl).1 _ _ _ _ _ _ mid h
      · simp only [hp] at run
        split at run
        · cases run
          exact ⟨st.1, rfl, fun _ => eq⟩
        rcases precompile_cases fork (fun x : StateT _ (Except EvmError) _ => x s = .ok r') run with
          ⟨after, hr, h⟩ | ⟨-, h⟩ <;> cases h
        · exact ⟨st.1, rfl, fun _ => (of_static (staticStep_runPrecompile hr) a k).trans eq⟩
        · exact ⟨st.1, rfl, fun _ => eq⟩
  intro call u v b held s r st run
  rw [processCreateMessageWith] at run
  obtain ⟨_, hp, run⟩ := Base.stateT_bind_eq_ok run
  cases hpc : prepareCreation fork u m.currentTarget <;> rw [hpc] at hp <;> cases hp
  rename_i prepared
  have eq : prepared.transientStorage = u.transientStorage := by
    rcases prepareCreation_eq_ok hpc with ⟨-, hi⟩ | ⟨-, rfl⟩
    · exact (modified hi).trans rfl
    · rfl
  have mid : Ready t a k s prepared := ⟨st.1, by simpa only [getTransientStorage, eq] using st.2⟩
  obtain ⟨⟨⟨evm, used⟩, s'⟩, hpm, run⟩ := Base.stateT_bind_eq_ok run
  have back : MessageEnd t a k s evm s' := call _ _ _ _ _ _ mid hpm
  dsimp only at run
  cases hd : depositCode fork u evm with
  | error e => rw [processCreateMessageWith_match_error hd] at run; cases run
  | ok g =>
    rw [processCreateMessageWith_match_ok hd] at run
    cases run
    exact deposited st back hd

omit [LawfulGasMeter Meter] in
-- The trace of a whole message gives each step its word, each TLOAD its result, and the end.
private theorem conclude {trace : Trace fork Meter} {ended : Evm fork Meter}
    (ends : ∀ a k, MessageEnd t a k [] ended trace) : ReplaysTransientStorage t ended trace := by
  intro a k
  have h := ends a k
  refine ⟨fun later evm result earlier cut => (h.1 later _ earlier cut).1, ?_, h.2.2⟩
  intro later evm after earlier cut ⟨within, dec⟩ slot rest hs ht hk
  obtain ⟨before, stepEq⟩ := h.1 later _ earlier cut
  rcases step_eq_ok_iff.mp stepEq with ⟨past, -⟩ |
      ⟨_, op, decoded', ⟨run, after', hr, hrun, he⟩ | ⟨run, -, hm, -⟩⟩
  · exact absurd within (Nat.not_lt.mpr past)
  · cases he
    obtain rfl : op = .tload := Option.some.inj (decoded'.symm.trans dec)
    rcases slot_instruction hr hrun with ⟨h, -⟩ | ⟨-, -, loaded⟩
    · cases h
    rw [tloadStep_stack hs (loaded rfl), ht, hk, before]
  · exact absurd (Option.some.inj (decoded'.symm.trans dec))
      (not_transient_of_messageInstruction hm).2

/-- The trace of a message replays each transient slot, so each TLOAD reads the replayed word. -/
theorem processMessage_transientStorage_replay
    -- The message, the state and substate it is sent from, and the meter of its frame.
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas)
    -- The frame that ends the message, which may carry an error.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The run of the message returns that frame.
    (run : processMessage fork message state substate meter held = .ok ended) :
    -- The observer that records each event, newest first, sees the same end with a trace.
    ∃ trace, processMessageWith (M := StateT (List (RunEvent fork Meter)) (Except EvmError)) fork
        (fun event => modify (List.cons event)) message state substate meter held [] =
          .ok (ended, trace) ∧
      -- That trace replays every transient slot.
      ReplaysTransientStorage state ended.val trace := by
  have h := processMessageWith_modify (σ := List (RunEvent fork Meter)) List.cons message state
    substate meter held []
  rw [run] at h
  obtain ⟨⟨result, trace⟩, hr, eq⟩ := Base.map_ok_iff.mp h
  cases eq
  exact ⟨trace, hr, conclude fun address key => (messages state address key _ message rfl).1
    _ _ _ _ _ _ ⟨fun q _ _ cut => absurd cut (by simp), rfl⟩ hr⟩

/-- The trace of a creation replays each transient slot in the same way, its init code included. -/
theorem processCreateMessage_transientStorage_replay
    -- The message, the state and substate it is sent from, and the meter of its frame.
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas)
    -- The frame that ends the creation, which may carry an error.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The run of the creation returns that frame.
    (run : processCreateMessage fork message state substate meter held = .ok ended) :
    -- The observer that records each event, newest first, sees the same end with a trace.
    ∃ trace, processCreateMessageWith (M := StateT (List (RunEvent fork Meter)) (Except EvmError))
        fork (fun event => modify (List.cons event)) message state substate meter held [] =
          .ok (ended, trace) ∧
      -- That trace replays every transient slot.
      ReplaysTransientStorage state ended.val trace := by
  have h := processCreateMessageWith_modify (σ := List (RunEvent fork Meter)) List.cons message
    state substate meter held []
  rw [run] at h
  obtain ⟨⟨result, trace⟩, hr, eq⟩ := Base.map_ok_iff.mp h
  cases eq
  exact ⟨trace, hr, conclude fun address key => (messages state address key _ message rfl).2
    _ _ _ _ _ _ ⟨fun q _ _ cut => absurd cut (by simp), rfl⟩ hr⟩

end EthLib.Execution.Evm
