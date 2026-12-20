module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Evm.Call.MessageCall

/-!
# Proofs: a property of each step holds for a whole run of a message

A property of a run is a reflexive and transitive relation between two frames of the same message.

When each step keeps it, so does a whole run of a frame.

The frame that resumes after a message needs a fact about the frame that ends that message.

That fact relates the message, its start state, substate and meter, and the frame that ends it.

This fact, and a property of the errors of calls and creations, hold by induction on the gas.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A step -/

/-- What a step from `evm` gives, for a relation `R` of frames and a relation `C` of messages.

A step that sends a message relates `evm` to the caller frame and to the frame that resumes. -/
def StepResult.Keeps (R : Evm fork Meter → Evm fork Meter → Prop)
    (C : Evm fork Meter → Message fork → Evm fork Meter → Prop) (evm : Evm fork Meter) :
    StepResult fork Meter → Prop
  -- The next frame is related to `evm`.
  | .next after => R evm after
  -- A message is sent from a frame related to `evm`.
  | .child caller message resume => R evm caller ∧
      -- The frame that resumes is related to `evm` too.
      --
      -- This needs `C` to hold of the caller, the message and the frame that ends the message.
      ∀ child after, resume child = .ok after → C caller message child → R evm after

/-- What a step from `evm` reaches, for a relation `R` of frames and a relation `C` of messages.

A step that sends a message reaches the frame that resumes, which `C` of the message gives.

It asks no relation between `evm` and the caller frame. -/
def StepResult.Reaches (R : Evm fork Meter → Evm fork Meter → Prop)
    (C : Evm fork Meter → Message fork → Evm fork Meter → Prop) (evm : Evm fork Meter) :
    StepResult fork Meter → Prop
  | .next after => R evm after
  | .child caller message resume =>
    ∀ child after, resume child = .ok after → C caller message child → R evm after

omit [GasMeter Meter] in
/-- A result related to a frame is related to each frame before it. -/
theorem StepResult.Keeps.lift {R : Evm fork Meter → Evm fork Meter → Prop}
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (trans : ∀ {a b c}, R a b → R b c → R a c) {evm evm' : Evm fork Meter}
    {result : StepResult fork Meter} (h : R evm evm') (r : StepResult.Keeps R C evm' result) :
    StepResult.Keeps R C evm result := by
  cases result with
  | next after => exact trans h r
  | child caller message resume =>
    obtain ⟨c, m⟩ := r
    exact ⟨trans h c, fun child after hres p => trans h (m child after hres p)⟩

omit [GasMeter Meter] in
/-- A result that keeps a relation under a fact of each message keeps it under a stronger fact. -/
theorem StepResult.Keeps.of_child {R : Evm fork Meter → Evm fork Meter → Prop}
    {C D : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (stronger : ∀ {caller message child}, D caller message child → C caller message child)
    {evm : Evm fork Meter} {result : StepResult fork Meter} (r : StepResult.Keeps R C evm result) :
    StepResult.Keeps R D evm result := by
  cases result with
  | next after => exact r
  | child caller message resume =>
    exact ⟨r.1, fun child after hres p => r.2 child after hres (stronger p)⟩

/-! ## A run of a frame -/

/-- A runner of messages ends each message that it runs successfully in a frame that `C` relates.

`C` relates the frame that sends the message, the message and the frame that ends it. -/
def RunnerEnsures (C : Evm fork Meter → Message fork → Evm fork Meter → Prop) {bound : Nat}
    (runChild : MessageRunner fork Meter bound) : Prop :=
  ∀ caller message lt ended, runChild caller message lt = .ok ended → C caller message ended.val

section Frame

variable {R : Evm fork Meter → Evm fork Meter → Prop}
  {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {Inv : Evm fork Meter → Prop}
  {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
  {decreases : ∀ {evm result}, evm.running = true → step evm = .ok result →
    result.Decreases evm}
  {bound : Nat} {runChild : MessageRunner fork Meter bound}

/-- A successful run of a frame is related to the frame it starts from.

The relation must be reflexive and transitive, and each step must reach it.

It asks nothing of the relation between a frame and its caller. -/
theorem rel_runFrame_of_reaches [LawfulGasMeter Meter] (refl : ∀ evm, R evm evm)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- The relation keeps the invariant.
    (keeps : ∀ {a b}, Inv a → R a b → Inv b)
    -- The relation holds of each exceptional halt, from a frame with the invariant.
    (halt : ∀ evm error, Inv evm → R evm (exceptionalHalt evm error))
    -- Each step starts from a running frame with the invariant, and must reach the relation.
    (steps : ∀ {evm result}, Inv evm → evm.running = true → step evm = .ok result →
      StepResult.Reaches R C evm result)
    -- Each message must end in a frame that `C` relates.
    (runs : RunnerEnsures C runChild)
    -- The run must start from a frame with the invariant.
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound} (start : Inv evm)
    (h : runFrame step decreases bound runChild evm within = .ok after) : R evm after := by
  revert start h
  refine runFrame_induct
    (motive := fun evm _ r => Inv evm → r = .ok after → R evm after)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i start h)
  case case1 => cases h
  case case2 => cases h; exact halt _ _ start
  case case3 =>
    rename_i running _ result _ ih
    have r : R _ _ := steps start running result
    exact trans r (ih (keeps start r) h)
  case case4 => cases h
  case case5 => cases h
  case case6 => cases h; exact halt _ _ start
  case case7 =>
    rename_i running _ _ _ hchild _ _ _ hran _ resumed _ ih
    have r := steps start running hchild _ _ resumed (runs _ _ _ _ hran)
    exact trans r (ih (keeps start r) h)
  case case8 => cases h; exact refl _

/-- A successful run of a frame is related to the frame it starts from. -/
theorem rel_runFrame [LawfulGasMeter Meter]
    -- The relation must be reflexive.
    (refl : ∀ evm, R evm evm)
    -- It must be transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- The relation keeps the invariant.
    (keeps : ∀ {a b}, Inv a → R a b → Inv b)
    -- The relation holds of each exceptional halt, from a frame with the invariant.
    (halt : ∀ evm error, Inv evm → R evm (exceptionalHalt evm error))
    -- Each step starts from a running frame with the invariant, and must keep the relation.
    (steps : ∀ {evm result}, Inv evm → evm.running = true → step evm = .ok result →
      StepResult.Keeps R C evm result)
    -- From a caller with the invariant, each message must end in a frame that `C` relates.
    (runs : ∀ caller message lt ended, Inv caller → runChild caller message lt = .ok ended →
      C caller message ended.val)
    -- The start and end frames, and the start frame holds at most the gas bound.
    {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- The run must start from a frame with the invariant.
    (start : Inv evm)
    -- The run of the frame succeeds with the frame `after`.
    (h : runFrame step decreases bound runChild evm within = .ok after) :
    -- The end frame is related to the start frame.
    R evm after :=
  -- A message ends in a frame related to a caller that has the invariant.
  rel_runFrame_of_reaches (C := fun caller message ended => Inv caller → C caller message ended)
    refl trans keeps halt
    (fun {evm result} inv running hs => by
      have k := steps inv running hs
      cases result with
      | next after => exact k
      | child caller message resume =>
        exact fun child after hres p => k.2 child after hres (p (keeps inv k.1)))
    (fun caller message lt ended hran inv => runs caller message lt ended inv hran) start h

end Frame

/-! ## Messages -/

/-- The state and the substate that the frame of a message starts from, after those of its caller.

Before Paris, the target of the message is touched first. -/
def Entered (fork : Fork) (message : Message fork) (state : TransactionState)
    (substate : Substate) (entry : TransactionState) (entrySubstate : Substate) : Prop :=
  -- A message that moves no value starts there, with the substate of its caller.
  (¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
      entry = startState fork message state ∧ entrySubstate = substate) ∨
    -- A message that moves a value then moves it from its sender to its target.
    ((message.shouldTransferValue = true ∧ message.value ≠ 0) ∧
      (startState fork message state).moveEther fork message.caller message.currentTarget
        message.value = .ok entry ∧
      -- From Glamsterdam, it also logs a move to another account, by EIP-7708.
      entrySubstate = { substate with
        logs := pushTransferLog fork substate.logs message.caller message.currentTarget
          message.value
        simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
          message.currentTarget message.value message.isCallCode })

/-- A message that moves no value starts from the start state and the substate of its caller. -/
theorem Entered.of_not_transfers {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (hno : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0)) :
    entry = startState fork message state ∧ entrySubstate = substate := by
  rcases h with ⟨-, h⟩ | ⟨ht, -⟩
  · exact h
  · exact absurd ht hno

/-- A message enters one state with one substate. -/
theorem Entered.unique {message : Message fork} {state entry entry' : TransactionState}
    {substate entrySubstate entrySubstate' : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (h' : Entered fork message state substate entry' entrySubstate') :
    entry' = entry ∧ entrySubstate' = entrySubstate := by
  rcases h with ⟨hn, rfl, rfl⟩ | ⟨ht, he, rfl⟩ <;>
    rcases h' with ⟨hn', rfl, rfl⟩ | ⟨ht', he', rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd ht' hn
  · exact absurd ht hn'
  · rw [he] at he'
    exact ⟨(Except.ok.inj he').symm, rfl⟩

/-- The runner of the messages that a frame sends: it runs each call or creation as a message.

Each message runs from the state of its caller and a child of the substate of its caller. -/
abbrev processRunner [LawfulGasMeter Meter] (fork : Fork) (bound : Nat) :
    MessageRunner fork Meter bound := fun caller child _ =>
  match child.target with
  | some _ => processMessage fork child caller.state caller.substate.child
  | none => processCreateMessage fork child caller.state caller.substate.child

/-- A call that fails either fails to move its value, or fails in its frame or its precompile. -/
theorem processMessage_eq_error_cases [LawfulGasMeter Meter] {message : Message fork}
    -- The state, the substate and the meter that the message starts from.
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {e : EvmError}
    -- The run of the message ends with the error `e`.
    (h : processMessage fork message state substate meter held = .error e) :
    -- Either the message moves a value, and that move fails with the error `e'` that gives `e`.
    (message.shouldTransferValue = true ∧ message.value ≠ 0 ∧
        ∃ e', (startState fork message state).moveEther fork message.caller
          message.currentTarget message.value = .error e' ∧ e = .state e') ∨
      -- Or the frame starts from an entry state and substate, with no precompile selected.
      (∃ (entry : TransactionState) (entrySubstate : Substate),
        Entered fork message state substate entry entrySubstate ∧
        precompileAddress fork message = none ∧
        -- And its run, by the runner of the children of the message, ends with `e`.
        runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message entry entrySubstate meter) held = .error e) ∨
      -- Or the frame starts from an entry state and substate, and runs the precompile `address`.
      ∃ (entry : TransactionState) (entrySubstate : Substate) (address : Nat),
        Entered fork message state substate entry entrySubstate ∧
        precompileAddress fork message = some address ∧
        -- That precompile fails with `e`.
        runPrecompile fork address (startFrame message entry entrySubstate meter) = .error e := by
  rw [processMessage_unfold] at h
  dsimp only at h
  have hdo := Base.map_eq_error_iff.mp h
  split at hdo
  · rename_i transfers
    rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
    · obtain ⟨e', hx, he⟩ := Base.mapError_eq_error hm
      exact Or.inl ⟨transfers.1, transfers.2, e', hx, he.symm⟩
    refine Or.inr ?_
    -- A call to a protocol verifier halts and never fails.
    rcases hpv : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
    · simp only [hpv] at hdo
      rcases hpa : precompileAddress fork message with _ | addr
      · simp only [hpa] at hdo
        split at hdo
        · rename_i hrun
          cases hdo
          exact Or.inl ⟨_, _, Or.inr ⟨transfers, Base.mapError_ok_iff.mp hentry,
            by split <;> first | rfl | contradiction⟩, rfl, hrun⟩
        · cases hdo
      · simp only [hpa] at hdo
        split at hdo
        · cases hdo
        · split at hdo
          · cases hdo
          · cases hdo
          · rename_i hrun
            cases hdo
            exact Or.inr ⟨_, _, addr, Or.inr ⟨transfers, Base.mapError_ok_iff.mp hentry,
              by split <;> first | rfl | contradiction⟩, rfl, hrun⟩
    · simp only [hpv] at hdo
      split at hdo <;> cases hdo
  · rename_i transfers
    rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
    · cases hm
    cases hentry
    refine Or.inr ?_
    -- A call to a protocol verifier halts and never fails.
    rcases hpv : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
    · simp only [hpv] at hdo
      rcases hpa : precompileAddress fork message with _ | addr
      · simp only [hpa] at hdo
        split at hdo
        · rename_i hrun
          cases hdo
          exact Or.inl ⟨_, _, Or.inl ⟨transfers, rfl, by split <;> first | rfl | contradiction⟩,
            rfl, hrun⟩
        · cases hdo
      · simp only [hpa] at hdo
        split at hdo
        · cases hdo
        · split at hdo
          · cases hdo
          · cases hdo
          · rename_i hrun
            cases hdo
            exact Or.inr ⟨_, _, addr, Or.inl ⟨transfers, rfl,
              by split <;> first | rfl | contradiction⟩, rfl, hrun⟩
    · simp only [hpv] at hdo
      split at hdo <;> cases hdo

/-- The rules for every failure of a call or a creation to meet a property `P` of errors. -/
structure MessageErrorRules (fork : Fork) (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    -- The property of errors.
    (P : EvmError → Prop)
    -- `A` is the condition of a call on its message and the state it is given, before it starts.
    --
    -- `K` is the condition of a creation on its message and its state before its preparation.
    --
    -- A successful preparation establishes `A` on the prepared state.
    (A K : Message fork → TransactionState → Prop)
    -- `I` is the invariant of a running frame that a message starts, and that its steps keep.
    (I : Evm fork Meter → Prop) : Prop where
  /-- A creation that meets `K` and prepares its new address starts a call that meets `A`. -/
  prepare : ∀ {message : Message fork} {state prepared : TransactionState},
    K message state → prepareCreation fork state message.currentTarget = .ok prepared →
    A message prepared
  /-- A call that meets `A` and fails to move its value fails with an error that meets `P`.

  The move is from the caller to the target, from the start state of the message. -/
  transfer : ∀ {message : Message fork} {state : TransactionState} {e : State.StateError},
    A message state → message.shouldTransferValue = true → message.value ≠ 0 →
    (startState fork message state).moveEther fork message.caller message.currentTarget
      message.value = .error e → P (.state e)
  /-- A call that meets `A` starts a frame with the invariant.

  The frame starts from each state and substate that the call enters, with any meter. -/
  enter : ∀ {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} (meter : Meter), A message state →
    Entered fork message state substate entry entrySubstate →
    I (startFrame message entry entrySubstate meter)
  /-- An error with which a step from a frame with the invariant aborts meets `P`. -/
  stepAbort : ∀ {evm : Evm fork Meter} {e : EvmError}, I evm → step fork evm = .error e →
    e.aborts = true → P e
  /-- A precompile that runs on a frame with the invariant fails only with an error that meets `P`.

  From Hegotá, a precompile reads the code of a signer. -/
  precompile : ∀ {evm : Evm fork Meter} {address : Nat} {e : EvmError}, I evm →
    runPrecompile fork address evm = .error e → P e
  /-- A step from a frame with the invariant that gives the next frame keeps the invariant. -/
  next : ∀ {evm after : Evm fork Meter}, I evm → step fork evm = .ok (.next after) → I after
  /-- A step from a frame with the invariant that sends a message sends one that meets `A` or `K`.

  A call meets `A` and a creation meets `K`, on the state of the caller. -/
  send : ∀ {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}, I evm →
    step fork evm = .ok (.child caller message resume) →
    match message.target with
    | some _ => A message caller.state
    | none => K message caller.state
  /-- A step from a frame with the invariant sends a message, and the resume of its caller aborts.

  The error that it aborts with meets `P`. -/
  resumeAbort : ∀ {evm caller child : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {e : EvmError}, I evm →
    step fork evm = .ok (.child caller message resume) → resume child = .error e →
    e.aborts = true → P e
  /-- A step from a frame with the invariant sends a message, and the runner ends it in `ended`.

  If the resume of the caller then succeeds, its frame has the invariant. -/
  resumeOk : ∀ {evm caller after : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {bound : Nat}
    {lt : message.gas < bound} {ended : { child : Evm fork Meter //
      GasMeter.gasHeld child.gas ≤ message.gas }}, I evm →
    step fork evm = .ok (.child caller message resume) →
    processRunner (Meter := Meter) fork bound caller message lt = .ok ended →
    resume ended.val = .ok after → I after

/-- Every failure of a call that meets `A`, and of a creation that meets `K`, meets `P`. -/
theorem MessageErrorRules.errorsMeet [LawfulGasMeter Meter] {P : EvmError → Prop}
    {A K : Message fork → TransactionState → Prop} {I : Evm fork Meter → Prop}
    -- The rules for the property `P`, the conditions `A` and `K` and the invariant `I`.
    (rules : MessageErrorRules fork Meter P A K I)
    -- The message, and the state, the substate and the meter that it starts from.
    (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas) :
    -- A call that meets `A` fails only with errors that meet `P`.
    (A message state → ErrorsMeet P (processMessage fork message state substate meter held)) ∧
    -- A creation that meets `K` fails only with errors that meet `P`.
    (K message state →
      ErrorsMeet P (processCreateMessage fork message state substate meter held)) := by
  suffices ∀ n (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      (A message state → ErrorsMeet P (processMessage fork message state substate meter held)) ∧
      (K message state →
        ErrorsMeet P (processCreateMessage fork message state substate meter held)) from
    this _ message state substate meter held rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro message state substate meter held hn
    -- Each message that a frame sends has less gas, so the induction covers it.
    have sent : ∀ (caller : Evm fork Meter) (child : Message fork) (lt : child.gas < message.gas),
        (match child.target with
          | some _ => A child caller.state
          | none => K child caller.state) →
        ErrorsMeet P (processRunner (Meter := Meter) fork message.gas caller child lt) := by
      intro caller child lt ok
      simp only [processRunner]
      split
      · rename_i ht
        simp only [ht] at ok
        exact (ih child.gas (hn ▸ lt) child _ _ _ _ rfl).1 ok
      · rename_i ht
        simp only [ht] at ok
        exact (ih child.gas (hn ▸ lt) child _ _ _ _ rfl).2 ok
    -- The run of a frame with the invariant fails only with an error that meets `P`.
    have ran : ∀ (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ message.gas),
        I evm → ErrorsMeet P (runFrame (step fork) (step_decreases fork) message.gas
          (processRunner (Meter := Meter) fork message.gas) evm within) := by
      intro evm within
      refine runFrame_induct (motive := fun evm _ r => I evm → ErrorsMeet P r)
        ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
      case case1 => exact fun _ _ _ _ hs ab inv => ErrorsMeet.error (rules.stepAbort inv hs ab)
      case case2 => exact fun _ _ _ _ _ _ _ => ErrorsMeet.ok _
      case case3 => exact fun _ _ _ _ hs _ ih inv => ih (rules.next inv hs)
      case case4 =>
        exact fun _ _ _ _ _ _ hs _ _ hr inv =>
          ErrorsMeet.error (sent _ _ _ (rules.send inv hs) _ hr)
      case case5 =>
        exact fun _ _ _ _ _ _ hs _ _ _ _ _ hr ab inv =>
          ErrorsMeet.error (rules.resumeAbort inv hs hr ab)
      case case6 => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ErrorsMeet.ok _
      case case7 =>
        exact fun _ _ _ _ _ _ hs _ _ _ hc _ hr _ ih inv => ih (rules.resumeOk inv hs hc hr)
      case case8 => exact fun _ _ _ _ => ErrorsMeet.ok _
    have call : ∀ (state : TransactionState) (substate : Substate) (meter : Meter)
        (held : GasMeter.gasHeld meter ≤ message.gas), A message state →
        ErrorsMeet P (processMessage fork message state substate meter held) := by
      intro state substate meter held ha e h
      rcases processMessage_eq_error_cases h with
        ⟨transfers, nonzero, e', hx, he⟩ | ⟨entry, entrySubstate, hentered, -, hrun⟩ |
          ⟨entry, entrySubstate, address, hentered, -, hrun⟩
      · cases he
        exact rules.transfer ha transfers nonzero hx
      · exact ran _ _ (rules.enter meter ha hentered) e hrun
      · exact rules.precompile (rules.enter meter ha hentered) hrun
    refine ⟨call state substate meter held, fun hk e h => ?_⟩
    obtain ⟨prepared, hprep, hm⟩ := processCreateMessage_eq_error_iff.mp h
    exact call prepared substate meter held (rules.prepare hk hprep) e hm

/-- A relation `M` of messages, as a relation of a caller, a message and the frame that ends it.

The message starts from the caller's state, a child of the caller's substate and a new meter. -/
def ChildRel
    (M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop)
    (caller : Evm fork Meter) (message : Message fork) (ended : Evm fork Meter) : Prop :=
  M message caller.state caller.substate.child (GasMeter.start message.gas message.reservoir)
    ended

/-- A relation of a caller and a child: by `Mcall` for a call, by `Mcreate` for a creation.

A message with a target is a call, and one with none is a creation. -/
def ChildRelByKind
    (Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop)
    (caller : Evm fork Meter) (message : Message fork) (ended : Evm fork Meter) : Prop :=
  match message.target with
  | some _ => ChildRel Mcall caller message ended
  | none => ChildRel Mcreate caller message ended

/-- At every fork, every successful call satisfies `Mcall`, and every creation `Mcreate`. -/
theorem processMessage_frame_byKind [LawfulGasMeter Meter]
    -- `F` relates the start frame of a call to the frame that ends its code or precompile.
    {F : Evm fork Meter → Evm fork Meter → Prop}
    -- The relations that each call and each creation must satisfy.
    {Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- The fact must hold of each run of a frame whose message selects no precompile.
    -- That message calls no protocol verifier.
    -- That run may use a runner that ends each call by `Mcall` and each creation by `Mcreate`.
    (frame : ∀ {bound : Nat} {runChild : MessageRunner fork Meter bound}
      {evm after : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound},
      RunnerEnsures (ChildRelByKind Mcall Mcreate) runChild →
      precompileAddress fork evm.message = none →
      evm.message.codeAddress.filter (isProtocolVerifier fork) = none →
      runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after →
      F evm after)
    -- It must hold of each precompile skipped, whose frame just stops.
    -- A message to a protocol verifier runs no precompile.
    (skip : ∀ {address : Nat} (evm : Evm fork Meter),
      precompileAddress fork evm.message = some address →
      evm.message.codeAddress.filter (isProtocolVerifier fork) = none →
      (evm.message.disablePrecompiles = true ∨ runPrecompile fork address evm = .ok none) →
      F evm { evm with running := false })
    -- It must hold of each precompile that runs.
    (precompile : ∀ {address : Nat} {evm after : Evm fork Meter},
      precompileAddress fork evm.message = some address →
      evm.message.codeAddress.filter (isProtocolVerifier fork) = none →
      evm.message.disablePrecompiles = false → runPrecompile fork address evm = .ok (some after) →
      F evm after)
    -- It must hold of each message to a protocol verifier, from Hegotá, by EIP-8141.
    -- Its frame just stops when the message disables precompiles.
    (verifierSkip : ∀ {address : Base.Address} (evm : Evm fork Meter),
      evm.message.codeAddress.filter (isProtocolVerifier fork) = some address →
      evm.message.disablePrecompiles = true → F evm { evm with running := false })
    -- Otherwise its frame halts in the verifier.
    (verifierHalt : ∀ {address : Base.Address} (evm : Evm fork Meter),
      evm.message.codeAddress.filter (isProtocolVerifier fork) = some address →
      evm.message.disablePrecompiles = false →
      F evm (exceptionalHalt evm (.protocolVerifierCall address)))
    -- A call must satisfy `Mcall` after its rollback, when the fact relates its start to its end.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- Its start frame has the state and substate before or after the transfer of value.
      Entered fork message state substate entry entrySubstate →
      F (startFrame message entry entrySubstate meter) ended →
      Mcall message state substate meter (rollbackOnError state ended))
    -- When its init code satisfies `Mcall`, a creation must satisfy `Mcreate` after its deposit.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      Mcall message prepared substate meter evm → depositCode fork state evm = .ok after →
      Mcreate message state substate meter after)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The call satisfies `Mcall`.
        Mcall message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The creation satisfies `Mcreate`.
        Mcreate message state substate meter ended.val) := by
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have callCase : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
        (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
        ∀ ended, processMessage fork message state substate meter held = .ok ended →
          Mcall message state substate meter ended.val := by
      intro message state substate meter held hn ended h
      rw [processMessage_unfold] at h
      obtain ⟨ended0, hdo, rolled⟩ := Base.map_ok_iff.mp h
      have hval := congrArg Subtype.val rolled
      simp only at hval
      rw [← hval]
      dsimp only at hdo
      split at hdo
      all_goals obtain ⟨state1, hm, hdo⟩ := Base.bind_ok_iff.mp hdo
      all_goals
        rcases hv : message.codeAddress.filter (isProtocolVerifier fork) with _ | vaddr
        rotate_left
        · simp only [hv] at hdo
          split at hdo
          · cases hdo
            exact call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
              (verifierSkip _ hv ‹_›)
          · cases hdo
            exact call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
              (verifierHalt _ hv (Bool.eq_false_iff.mpr ‹_›))
        simp only [hv] at hdo
        rcases hpa : precompileAddress fork message with _ | addr
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
          · rename_i after hrun
            cases hdo
            refine call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
              (frame ?_ hpa hv hrun)
            rintro caller' message' lt ⟨c, used⟩ hrun'
            dsimp only at hrun'
            unfold ChildRelByKind
            split at hrun'
            · rename_i ht
              simp only [ht]
              exact (ih message'.gas (by omega)).1 message' caller'.state _ _ _ rfl ⟨c, used⟩
                hrun'
            · rename_i ht
              simp only [ht]
              exact (ih message'.gas (by omega)).2 message' caller'.state _ _ _ rfl ⟨c, used⟩
                hrun'
        · simp only [hpa] at hdo
          split at hdo
          · cases hdo
            exact call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
              (skip _ hpa hv (.inl ‹_›))
          · split at hdo
            · rename_i after hrp
              cases hdo
              exact call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
                (precompile hpa hv (Bool.eq_false_iff.mpr ‹_›) hrp)
            · rename_i hnone
              cases hdo
              exact call (by first
                | exact Or.inr ⟨‹message.shouldTransferValue = true ∧ message.value ≠ 0›,
                    Base.mapError_ok_iff.mp hm,
                    by first | rfl | (split <;> first | rfl | contradiction)⟩
                | (cases hm
                   exact Or.inl ⟨‹_›, rfl,
                     by first | rfl | (split <;> first | rfl | contradiction)⟩))
                (skip _ hpa hv (.inr (by split at hnone <;> first | exact hnone | contradiction)))
            · cases hdo
    refine ⟨callCase, ?_⟩
    intro message state substate meter held hn ended h
    obtain ⟨prepared, ran, hp, hrun, hd⟩ := processCreateMessage_eq_ok_iff.mp h
    exact create hp (callCase message prepared substate meter held hn _ hrun) hd

/-- At every fork, every successful call satisfies `Mcall`, and every creation `Mcreate`. -/
theorem processMessage_rel_byKind [LawfulGasMeter Meter]
    -- A relation `R` of frames, and an invariant `Inv` of frames.
    {R : Evm fork Meter → Evm fork Meter → Prop} {Inv : Evm fork Meter → Prop}
    -- The relations that each call and each creation must satisfy.
    {Mcall Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- The relation `R` of frames must be reflexive.
    (refl : ∀ evm, R evm evm)
    -- It must be transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- It must keep the invariant `Inv`.
    (keeps : ∀ {a b}, Inv a → R a b → Inv b)
    -- It must hold of each exceptional halt, from a frame with the invariant.
    (halt : ∀ evm error, Inv evm → R evm (exceptionalHalt evm error))
    -- Each step from a frame with the invariant must keep `R`.
    -- It may use `Mcall` for the calls it sends, and `Mcreate` for the creations.
    (steps : ∀ {evm result}, Inv evm → step fork evm = .ok result →
      StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result)
    -- It must hold of each stop, from a frame with the invariant.
    (stop : ∀ evm : Evm fork Meter, Inv evm → R evm { evm with running := false })
    -- It must hold of each precompile that runs, from a frame with the invariant.
    (precompile : ∀ {address : Nat} {evm after : Evm fork Meter},
      runPrecompile fork address evm = .ok (some after) → Inv evm → R evm after)
    -- A call must satisfy `Mcall` after its rollback, when its frame ends related to its start.
    -- A call may use that relation only when its start frame has the invariant.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- Its start frame has the state and substate before or after the transfer of value.
      Entered fork message state substate entry entrySubstate →
      (Inv (startFrame message entry entrySubstate meter) →
        R (startFrame message entry entrySubstate meter) ended) →
      Mcall message state substate meter (rollbackOnError state ended))
    -- When its init code satisfies `Mcall`, a creation must satisfy `Mcreate` after its deposit.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      Mcall message prepared substate meter evm → depositCode fork state evm = .ok after →
      Mcreate message state substate meter after)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The call satisfies `Mcall`.
        Mcall message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The creation satisfies `Mcreate`.
        Mcreate message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind (F := fun a b => Inv a → R a b)
    (fun runs _ _ h hinv =>
      rel_runFrame refl trans keeps halt (fun hinv _ h => steps hinv h)
        (fun caller message lt ended _ hran => runs caller message lt ended hran) hinv h)
    (fun evm _ _ _ hinv => stop evm hinv) (fun _ _ _ h hinv => precompile h hinv)
    (fun evm _ _ hinv => stop evm hinv) (fun evm _ _ hinv => halt evm _ hinv) call create n

/-- A relation of messages, as a relation of a caller and a child, is the same for both kinds. -/
theorem childRelByKind_self
    (M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop) :
    ChildRelByKind M M = ChildRel M := by
  funext caller message ended
  unfold ChildRelByKind
  split <;> rfl

/-- A relation of a caller and a child gives one for weaker relations of calls and creations. -/
theorem ChildRelByKind.mono
    -- Relations of calls and creations, and the weaker relations.
    {Mcall Mcreate Mcall' Mcreate' :
      Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- Each call that satisfies `Mcall` satisfies `Mcall'`.
    (hcall : ∀ message state substate meter ended,
      Mcall message state substate meter ended → Mcall' message state substate meter ended)
    -- Each creation that satisfies `Mcreate` satisfies `Mcreate'`.
    (hcreate : ∀ message state substate meter ended,
      Mcreate message state substate meter ended → Mcreate' message state substate meter ended)
    -- The caller, the message, and the frame that ends the message.
    {caller : Evm fork Meter} {message : Message fork} {ended : Evm fork Meter}
    -- They are related by `Mcall` for a call, and by `Mcreate` for a creation.
    (h : ChildRelByKind Mcall Mcreate caller message ended) :
    -- They are related by `Mcall'` for a call, and by `Mcreate'` for a creation.
    ChildRelByKind Mcall' Mcreate' caller message ended := by
  revert h
  unfold ChildRelByKind ChildRel
  split
  · exact hcall _ _ _ _ _
  · exact hcreate _ _ _ _ _

/-- Every successful call and creation satisfies a relation `M` of messages, at every fork. -/
theorem processMessage_rel [LawfulGasMeter Meter]
    -- A relation `R` of frames, and an invariant `Inv` of frames.
    {R : Evm fork Meter → Evm fork Meter → Prop} {Inv : Evm fork Meter → Prop}
    -- The relation that each call and each creation must satisfy.
    {M : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop}
    -- The relation `R` of frames must be reflexive.
    (refl : ∀ evm, R evm evm)
    -- It must be transitive.
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    -- It must keep the invariant `Inv`.
    (keeps : ∀ {a b}, Inv a → R a b → Inv b)
    -- It must hold of each exceptional halt, from a frame with the invariant.
    (halt : ∀ evm error, Inv evm → R evm (exceptionalHalt evm error))
    -- Each step from a frame with the invariant must keep `R`, given `M` for the messages it sends.
    (steps : ∀ {evm result}, Inv evm → step fork evm = .ok result →
      StepResult.Keeps R (ChildRel M) evm result)
    -- It must hold of each stop, from a frame with the invariant.
    (stop : ∀ evm : Evm fork Meter, Inv evm → R evm { evm with running := false })
    -- It must hold of each precompile that runs, from a frame with the invariant.
    (precompile : ∀ {address : Nat} {evm after : Evm fork Meter},
      runPrecompile fork address evm = .ok (some after) → Inv evm → R evm after)
    -- A call must satisfy `M` after its rollback, when its frame ends related to its start frame.
    -- A call may use that relation only when its start frame has the invariant.
    (call : ∀ {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter},
      -- Its start frame has the state and substate before or after the transfer of value.
      Entered fork message state substate entry entrySubstate →
      (Inv (startFrame message entry entrySubstate meter) →
        R (startFrame message entry entrySubstate meter) ended) →
      M message state substate meter (rollbackOnError state ended))
    -- A creation must satisfy `M` when the call of its init code does, after its deposit of code.
    (create : ∀ {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter},
      prepareCreation fork state message.currentTarget = .ok prepared →
      M message prepared substate meter evm → depositCode fork state evm = .ok after →
      M message state substate meter after)
    -- The gas `n` of the message.
    (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The call satisfies `M`.
        M message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The creation satisfies `M`.
        M message state substate meter ended.val) :=
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  processMessage_rel_byKind refl trans keeps halt
    (fun hinv h => childRelByKind_self M ▸ steps hinv h) stop precompile call create n

end EthLib.Execution.Evm
