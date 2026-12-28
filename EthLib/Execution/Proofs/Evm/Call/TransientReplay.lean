module

public import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Call.Reads
import EthLib.Execution.Proofs.Evm.Instructions.Static
import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage
import EthLib.Execution.Proofs.Evm.Logic.Accounts
import EthLib.Execution.Proofs.Evm.Logic.Callee

/-!
# Proofs: replay transient storage reads from message traces

Every observed run of `processMessage` tracks each transient storage slot across nested calls.

Only a matching `TSTORE` updates the word, and a matching `TLOAD` reads it.

Failed child frames restore the saved word on rollback.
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

private theorem kept_instruction {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (ht : op ≠ .tstore)
    (hr : instruction fork op = some run) (h : run f = .ok g) : sameSlot f g := by
  apply instruction_cases hr <;> intro hf
  · exact of_static (.of_sameContext (stackOnlyStep_sameContext hf h))
  · exact of_static (.of_sameContext (controlFlowStep_sameContext hf h))
  · exact of_static (.of_sameContext (memoryDataStep_sameContext hf h))
  · exact of_static (staticStep_returnOpStep hf h)
  · exact of_static (.of_sameContext (environmentStep_sameContext hf h))
  · exact of_static (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact of_static (staticStep_sloadStep h)
    case sstore => subst hf; exact kept_sstore h
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact of_static (.of_sameContext (tloadStep_sameContext h))
    · exact (ht rfl).elim
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    intro a k
    rw [hs]
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact kept_selfdestruct h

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

private def decoded (f : Evm fork Meter) (op : Op) : Prop :=
  ∃ h : f.pc < f.code.size, Op.ofByte fork f.code[f.pc] = some op

private theorem kept_step
    (s : step fork f = .ok r) (no : ∀ g, r = .next g → ¬decoded f .tstore)
    (a : Address) (k : Bytes32) :
    (launchState r).getTransientStorage a k = f.state.getTransientStorage a k := by
  unfold step stepWith at s
  dsimp (config := { zeta := false }) only [id] at s
  split at s
  · rename_i within
    dsimp only at s
    cases hdec : Op.ofByte fork f.code[f.pc] <;> simp only [hdec] at s
    · cases s
    rename_i op
    cases hr : instruction (Meter := Meter) fork op <;> simp only [hr] at s
    · cases hm : messageInstruction (Meter := Meter) fork op <;> simp only [hm] at s
      · cases s
      have eq : (launchState r).transientStorage = f.state.transientStorage := by
        rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact kept_call s
        · exact kept_create s
      simp only [getTransientStorage, eq]
    · obtain ⟨_, h, rfl⟩ := Base.map_ok_iff.mp s
      exact kept_instruction (fun e => no _ rfl ⟨within, e ▸ hdec⟩) hr h a k
  · cases s
    rfl

private theorem ran_op {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (s : step fork f = .ok (.next g)) (d : decoded f op) (ins : instruction fork op = some run) :
    run f = .ok g := by
  obtain ⟨i, hd⟩ := d
  unfold step stepWith at s
  simp only [dite_eq_left i, hd, id] at s
  rw [ins] at s
  obtain ⟨_, h, he⟩ := Base.map_ok_iff.mp s
  cases he
  exact h

private abbrev Hist (fork : Fork) (Meter : Type) := List (RunEvent fork Meter)

variable (t : TransactionState) (a : Address) (k : Bytes32)

-- Read the latest event in reverse order, or the entry state before any event.
private def now : Hist fork Meter → U256
  | [] => t.getTransientStorage a k
  | .step _ (.ok (.next g)) :: _ => g.state.getTransientStorage a k
  | .step f _ :: _ => f.state.getTransientStorage a k
  | .ended c :: _ => c.state.getTransientStorage a k

private def saved : Hist fork Meter → List U256
  | [] => []
  | .step f (.ok (.child _ _ _)) :: p => f.state.getTransientStorage a k :: saved p
  | .step _ _ :: p => saved p
  | .ended _ :: p => (saved p).tail

private def justified (p : Hist fork Meter) : RunEvent fork Meter → Prop
  | .step f r => f.state.getTransientStorage a k = now t a k p ∧ step fork f = r
  | .ended c => ∃ old tail, saved a k p = old :: tail ∧
      c.state.getTransientStorage a k = if c.error.isSome then old else now t a k p

private def valid (l : Hist fork Meter) : Prop :=
  ∀ q e p, l = q ++ e :: p → justified t a k p e

private def ready (l : Hist fork Meter) (u : TransactionState) : Prop :=
  valid t a k l ∧ u.getTransientStorage a k = now t a k l

-- When the raw frame has no error, its slot agrees with replay before rollback.
private def frameEnd (l : Hist fork Meter) (f : Evm fork Meter) (p : Hist fork Meter) : Prop :=
  valid t a k p ∧ saved a k p = saved a k l ∧
    (f.error = none → f.state.getTransientStorage a k = now t a k p)

private def msgEnd (l : Hist fork Meter) (f : Evm fork Meter) (p : Hist fork Meter) : Prop :=
  valid t a k p ∧ saved a k p = saved a k l ∧
    f.state.getTransientStorage a k = if f.error.isSome then now t a k l else now t a k p

variable {t a k}

private theorem extend {l : Hist fork Meter} {e : RunEvent fork Meter}
    (v : valid t a k l) (j : justified t a k l e) : valid t a k (e :: l) := by
  intro q e' p h
  cases q with
  | nil => cases h; exact j
  | cons x q => exact v q e' p (List.cons.inj h).2

private theorem rollback_ok {l p : Hist fork Meter} {u : TransactionState}
    (hr : ready t a k l u) (h : frameEnd t a k l f p) :
    msgEnd t a k l (rollbackOnError u f) p := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold rollbackOnError
  cases he : f.error with
  | some e => exact hr.2
  | none => simpa [he] using h.2.2 he

variable [LawfulGasMeter Meter]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem step_cases {β : Type} {x : Except EvmError (StepResult fork Meter)}
    -- Handle a step error.
    {bad : (e : EvmError) → x = .error e → β}
    -- Continue in the same frame.
    {next : (f : Evm fork Meter) → x = .ok (.next f) → β}
    -- Launch a message and resume.
    {child : (f : Evm fork Meter) → (m : Message fork) →
      (res : Evm fork Meter → Except EvmError (Evm fork Meter)) → x = .ok (.child f m res) → β}
    -- The frame loop chooses the computation w.
    {w : β} (h : (match (generalizing := false) eq : x with
      | .error e => bad e eq
      | .ok (.next f) => next f eq
      | .ok (.child f m res) => child f m res eq) = w) :
    -- Recover the step equality for the chosen branch.
    (∃ e he, bad e he = w) ∨ (∃ g hg, next g hg = w) ∨ ∃ f m res hs, child f m res hs = w := by
  rcases x with e | (g | ⟨f, m, res⟩)
  · exact .inl ⟨e, rfl, h⟩
  · exact .inr (.inl ⟨g, rfl, h⟩)
  · exact .inr (.inr ⟨f, m, res, rfl, h⟩)

private theorem loop {bound : Nat}
    {runChild : MessageRunnerIn (StateT (Hist fork Meter) (Except EvmError)) fork Meter bound}
    -- Each child returns with its entry stack of saved words.
    (children : ∀ caller message lt s r, ready t a k s caller.state →
      runChild caller message lt s = .ok r → msgEnd t a k s r.1.val r.2)
    -- The frame starts within its gas bound.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    {s : Hist fork Meter}
    -- The frame and history agree.
    (start : ready t a k s evm.state)
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × Hist fork Meter}
    -- The observer records the run.
    (run : runFrameWith (fun event => modify (List.cons event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    -- The frame ends with its entry stack of saved words.
    frameEnd t a k s r.1.val r.2 := by
  induction h : measure evm using Nat.strongRecOn generalizing evm s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (List.cons event)) (step fork)
    (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    rcases step_cases hm with ⟨e, hs, he⟩ | ⟨after, hs, he⟩ | ⟨caller, message, resume, hs, he⟩
    all_goals clear hm; subst m
    · by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
      exact ⟨extend start.1 (e := .step evm (.error e)) ⟨start.2, hs⟩, rfl, by intro he; cases he⟩
    · have st : ready t a k (.step evm (.ok (.next after)) :: s) after.state :=
        ⟨extend start.1 ⟨start.2, hs⟩, rfl⟩
      exact ih _ (step_decreases fork running hs) _ _ st run rfl
    · obtain ⟨_, hobs, run⟩ := Base.stateT_bind_eq_ok run
      cases hobs
      obtain ⟨⟨⟨child, used⟩, s'⟩, hr, run⟩ := Base.stateT_bind_eq_ok run
      obtain ⟨_, hend, run⟩ := Base.stateT_bind_eq_ok run
      cases hend
      have mid : ready t a k (.step evm (.ok (.child caller message resume)) :: s) caller.state :=
        ⟨extend start.1 ⟨start.2, hs⟩, kept_step hs (by simp) a k⟩
      obtain ⟨v, stack, eq⟩ := children _ _ _ _ _ mid hr
      have back : ready t a k (.ended child :: s') child.state :=
        ⟨extend v ⟨_, _, stack, eq⟩, rfl⟩
      have pop : saved a k (.ended child :: s') = saved a k s := by
        change (saved a k s').tail = _
        rw [stack]
        rfl
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at run <;> cases run
        exact ⟨back.1, pop, by intro he; cases he⟩
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        have cont : ready t a k (.ended child :: s') after.state := by
          rw [(sameContext_of_step_eq_child hs hres).state, state_incorporateChild]
          exact back
        obtain ⟨ok, st, endEq⟩ := ih _ ((step_decreases fork running hs).2 child _ used hres) _ _
          cont run rfl
        exact ⟨ok, st.trans pop, endEq⟩
  · simp only [running] at hm
    subst hm
    cases run
    exact ⟨start.1, rfl, fun _ => start.2⟩

private theorem kept_code {u v : TransactionState} {target : Address} {code : ByteArray}
    (h : u.setCode fork target code = .ok v) : v.transientStorage = u.transientStorage := by
  unfold TransactionState.setCode at h
  dsimp only at h
  have hmod := modified h
  split at hmod <;> exact hmod

omit [LawfulGasMeter Meter] in
private theorem deposited {l p : Hist fork Meter} {u : TransactionState}
    (hr : ready t a k l u) (h : msgEnd t a k l f p) (hd : depositCode fork u f = .ok g) :
    msgEnd t a k l g p := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold depositCode at hd
  dsimp only at hd
  split at hd
  · rename_i bad
    cases hd
    simp only [bad, ite_true, getTransientStorage_restoreTxState, hr.2]
  split at hd
  · cases hd
    exact hr.2
  split at hd
  · cases hd
    exact hr.2
  cases hdg : chargeCodeDeposit fork f.gas f.output.size <;> simp only [hdg] at hd
  · split at hd <;> cases hd
    · exact hr.2
    · exact h.2.2
  split at hd
  · cases hd
    exact hr.2
  obtain ⟨_, hs, hd⟩ := Base.bind_ok_iff.mp hd
  cases hd
  simpa only [getTransientStorage, kept_code (Base.mapError_ok_iff.mp hs)] using h.2.2

private theorem precompile_cases {Meter : Type} (fork : Fork) {α : Type}
    {x : Option (Evm fork Meter)}
    -- Handle a returned frame.
    {g : (after : Evm fork Meter) → x = some after → α}
    -- Handle no frame.
    {b : x = none → α}
    -- The precompile branch satisfies P.
    (P : α → Prop) (h : P (match (generalizing := false) eq : x with
      | some after => g after eq
      | none => b eq)) :
    -- Identify the result that gives P.
    (∃ after h, P (g after h)) ∨ ∃ h, P (b h) := by
  rcases x with _ | _
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨_, rfl, h⟩

private theorem messages (t : TransactionState) (a : Address) (k : Bytes32) (n : Nat) :
    -- At gas n, both runners preserve the history invariant.
    ∀ m : Message fork, m.gas = n →
    (∀ u v (b : Meter) held s r, ready t a k s u →
      processMessageWith (M := StateT (Hist fork Meter) (Except EvmError)) fork
        (fun e => modify (List.cons e)) m u v b held s = .ok r → msgEnd t a k s r.1.val r.2) ∧
    -- Creation includes the code deposit.
    (∀ u v (b : Meter) held s r, ready t a k s u →
      processCreateMessageWith (M := StateT (Hist fork Meter) (Except EvmError)) fork
        (fun e => modify (List.cons e)) m u v b held s = .ok r → msgEnd t a k s r.1.val r.2) := by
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
    split at run <;> rename_i ht <;> obtain ⟨_, he, run⟩ := Base.stateT_bind_eq_ok run
    case' isTrue =>
      rcases hmv : (startState fork m u).moveEther fork m.caller m.currentTarget m.value with
        e | moved
      · rw [hmv] at he; cases he
      rw [hmv] at he; cases he
      have hstart : (startState fork m u).transientStorage = u.transientStorage := by
        unfold startState
        split
        · simp only [TransactionState.touchAccount]
          split <;> rfl
        · rfl
      have hmove : ∀ {s1 s2 : TransactionState},
          s1.moveEther fork m.caller m.currentTarget m.value = .ok s2 →
          s2.transientStorage = s1.transientStorage := by
        intro s1 s2 hm
        unfold TransactionState.moveEther at hm
        obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp hm
        exact (modified h2).trans (modified h1)
      have eq : moved.getTransientStorage a k = now t a k s := by
        simp only [getTransientStorage, hmove hmv, hstart]
        exact st.2
    case' isFalse =>
      cases he
      have hstart : (startState fork m u).transientStorage = u.transientStorage := by
        unfold startState
        split
        · simp only [TransactionState.touchAccount]
          split <;> rfl
        · rfl
      have eq : (startState fork m u).getTransientStorage a k = now t a k s := by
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
  have mid : ready t a k s prepared := ⟨st.1, by simpa only [getTransientStorage, eq] using st.2⟩
  obtain ⟨⟨⟨evm, used⟩, s'⟩, hpm, run⟩ := Base.stateT_bind_eq_ok run
  have back : msgEnd t a k s evm s' := call _ _ _ _ _ _ mid hpm
  dsimp only at run
  cases hd : depositCode fork u evm with
  | error e => rw [processCreateMessageWith_match_error hd] at run; cases run
  | ok g =>
    rw [processCreateMessageWith_match_ok hd] at run
    cases run
    exact deposited st back hd

/-- A message trace determines each TLOAD and the final word, including rollbacks. -/
theorem processMessage_transientStorage_replay {fork : Fork}
    {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (m : Message fork) (t : TransactionState) (u : Substate) (b : Meter)
    -- The lawful meter holds at most the gas of the message.
    (held : GasMeter.gasHeld b ≤ m.gas)
    (ended : { f : Evm fork Meter // GasMeter.gasHeld f.gas ≤ m.gas })
    -- The run returns a frame, which may carry an error.
    (run : processMessage fork m t u b held = .ok ended) :
    -- One reverse trace gives the same result for the whole message.
    ∃ rev : List (RunEvent fork Meter),
      let L := List (RunEvent fork Meter)
      let Bounded := { f : Evm fork Meter // GasMeter.gasHeld f.gas ≤ m.gas }
      let observed : Except EvmError (Bounded × L) :=
        processMessageWith (M := StateT L (Except EvmError)) fork
          (fun e => modify (List.cons e)) m t u b held []
      let root := ended.val
      observed = .ok (ended, rev) ∧
      -- Track one word and the values saved by open calls and creations.
      ∀ (a : Address) (k : Bytes32), ∃ (w : L → U256) (s : L → List U256),
        let slot (f : Evm fork Meter) := f.state.getTransientStorage a k
        w [] = t.getTransientStorage a k ∧
        s [] = [] ∧
        s rev = [] ∧
        -- The root has no end event, so its error restores the entry word here.
        slot root = (if root.error.isSome then w [] else w rev) ∧
        -- At each event, p holds exactly the earlier events.
        ∀ (q : L) (e : RunEvent fork Meter) (p : L), rev = List.append q (e :: p) →
          let word := w p
          let stack := s p
          let word' := w (e :: p)
          let stack' := s (e :: p)
          -- Each step starts with the tracked word and records the actual result.
          (∀ f r, e = .step f r →
            step fork f = r ∧
            slot f = word ∧
            -- A failed step changes neither value.
            (∀ err, r = .error err → word' = word ∧ stack' = stack) ∧
            -- A launch saves the word and leaves it in the caller.
            (∀ caller child resume, r = .ok (.child caller child resume) →
              word' = word ∧ stack' = word :: stack ∧ slot caller = word) ∧
            (∀ g, r = .ok (.next g) →
              let runs (op : Op) := ∃ h : f.pc < f.code.size,
                Op.ofByte fork (f.code.get f.pc h) = some op
              let target := f.message.currentTarget
              let args := f.stack.val
              -- The next frame has the updated word and the same saved words.
              stack' = stack ∧ slot g = word' ∧
              -- Only a matching TSTORE updates the word.
              (runs .tstore → ∃ x v rest, args = x :: v :: rest ∧
                word' = if target = a ∧ U256.toBeBytes x = k then v else word) ∧
              (¬runs .tstore → word' = word) ∧
              -- A matching TLOAD replaces its key with the tracked word.
              (runs .tload → ∃ x rest, args = x :: rest ∧
                (target = a → U256.toBeBytes x = k → g.stack.val = word :: rest)))) ∧
          -- A child pops the saved word and restores it exactly on error.
          (∀ c, e = .ended c → ∃ old tail, stack = old :: tail ∧ stack' = tail ∧
            word' = (if c.error.isSome then old else word) ∧
            slot c = word') := by
  have h := processMessageWith_modify (σ := List (RunEvent fork Meter)) List.cons m t u b held []
  rw [run] at h
  obtain ⟨⟨result, rev⟩, hr, eq⟩ := Base.map_ok_iff.mp h
  change result = ended at eq
  subst result
  refine ⟨rev, hr, ?_⟩
  intro a k
  have init : ready t a k ([] : Hist fork Meter) t := by
    simp [ready, valid]
    rfl
  obtain ⟨ok, st, last⟩ := (messages (Meter := Meter) t a k _ m rfl).1 _ _ _ _ _ _ init hr
  refine ⟨now t a k, saved a k, init.2.symm, rfl, st, last, ?_⟩
  intro q e p cut
  have hp := ok q e p cut
  constructor
  · rintro f r rfl
    obtain ⟨before, stepEq⟩ := hp
    refine ⟨stepEq, before, ?_, ?_, ?_⟩
    · rintro err rfl
      change f.state.getTransientStorage a k = now t a k p ∧ saved a k p = saved a k p
      simp [before]
    · rintro caller child resume rfl
      exact ⟨before, congrArg (fun x => x :: saved a k p) before,
        (kept_step stepEq (by simp) a k).trans before⟩
    · rintro g rfl
      rw [← before]
      change saved a k p = saved a k p ∧
        g.state.getTransientStorage a k = g.state.getTransientStorage a k ∧ _
      simp only [true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro hd
        have since : Fork.dencun ≤ fork :=
          hd.elim fun _ dec => of_decide_eq_true (Option.filter_eq_some_iff.mp dec).2
        have h := ran_op stepEq hd (Logic.instruction_tstore since)
        obtain ⟨⟨x, _⟩, h1, h'⟩ := Base.bind_ok_iff.mp h
        obtain ⟨⟨v, r⟩, h2, -⟩ := Base.bind_ok_iff.mp h'
        have hs : f.stack.val = x :: v :: r.stack.val := by
          rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1]
        refine ⟨x, v, _, hs, ?_⟩
        split
        · rename_i eq
          rw [← eq.1, ← eq.2]
          exact tstoreStep_getTransientStorage hs h
        · rename_i ne
          apply tstoreStep_getTransientStorage_of_ne hs h
          by_cases ha : a = f.message.currentTarget
          · exact .inr fun hk => ne ⟨ha.symm, hk.symm⟩
          · exact .inl ha
      · exact fun hd => kept_step stepEq (fun _ _ => hd) a k
      · intro hd
        have since : Fork.dencun ≤ fork :=
          hd.elim fun _ dec => of_decide_eq_true (Option.filter_eq_some_iff.mp dec).2
        have h := ran_op stepEq hd (Logic.instruction_tload since)
        obtain ⟨⟨x, r⟩, h1, -⟩ := Base.bind_ok_iff.mp h
        have hs := (popWord_eq_ok h1).1
        refine ⟨x, _, hs, ?_⟩
        intro h1 h2
        rw [← h1, ← h2]
        exact tloadStep_stack hs h
  · rintro c rfl
    obtain ⟨old, tail, hstack, hword⟩ := hp
    exact ⟨old, tail, hstack, congrArg List.tail hstack, hword, rfl⟩

end EthLib.Execution.Evm
