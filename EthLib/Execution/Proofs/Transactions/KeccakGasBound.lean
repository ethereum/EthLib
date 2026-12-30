module

public import EthLib.Execution.Proofs.Transactions.Observe
public import EthLib.Execution.Proofs.Transactions.Process
import all EthLib.Execution.Proofs.Evm.Call.ChildGas
import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
import EthLib.Execution.Proofs.Evm.Call.ObserveFrames
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.OpTables.Stack
import EthLib.Execution.Proofs.Transactions.Settlement

/-!
# Proofs: KECCAK256 work is bounded by gas in calls, creations, and transactions

The EVM prices KECCAK256 at 30 gas plus 6 gas per 32-byte word (Yellow Paper, Appendix H.1).

The Keccak-256 sponge absorbs padded input in 136-byte blocks.

Every block costs at least 25.5 gas with 4.5 gas to spare, tight at 544-byte multiples.

The bound lifts to every message call, creation, and pre-Glamsterdam transaction.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Blocks

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Twice the KECCAK256 price on `n` bytes is at least 51 per absorbed block plus 9. -/
private theorem perm_law (n : Nat) :
    51 * EthLib.Cryptography.Hash.Keccak.blockCount EthLib.Cryptography.Hash.Keccak.RATE_256 n + 9 ≤
      2 * (OPCODE_KECCAK256_BASE + OPCODE_KECCAK256_PER_WORD * wordCount n) := by
  unfold EthLib.Cryptography.Hash.Keccak.blockCount EthLib.Cryptography.Hash.Keccak.RATE_256
    OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD wordCount WORD_BYTES
  unfold Nat.ceilDiv
  omega

/-- Observer state step adding absorbed Keccak-256 blocks and step count on KECCAK256. -/
private noncomputable def rec (e : RunEvent fork Meter) (s : Nat × Nat) : Nat × Nat :=
  RunEvent.casesOn (motive := fun _ => Nat × Nat) e
    (fun evm result => Except.casesOn (motive := fun _ => Nat × Nat) result (fun _ => s)
      (fun res => StepResult.casesOn (motive := fun _ => Nat × Nat) res
        (fun _ => if (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256 then
            (s.1 + EthLib.Cryptography.Hash.Keccak.blockCount
              EthLib.Cryptography.Hash.Keccak.RATE_256 (evm.stack.val.getD 1 0).toNat, s.2 + 1)
          else s)
        (fun _ _ _ => s)))
    (fun _ => s)

/-- The potential of a record and a frame. -/
private def pot (s : Nat × Nat) (evm : Evm fork Meter) : Nat :=
  51 * s.1 + 9 * s.2 + 2 * GasMeter.gasHeld evm.gas

/-- KECCAK256 pays its whole price, and the growth of memory, out of the gas held. -/
private theorem keccak_pays {evm after : Evm fork Meter} {start size : U256} {rest : List U256}
    (hs : evm.stack.val = start :: size :: rest) (h : keccak256Step evm = .ok after) :
    GasMeter.gasHeld after.gas + keccak256Cost size ≤ GasMeter.gasHeld evm.gas := by
  rw [keccak256Step_cons hs] at h
  cases hc : GasMeter.charge evm.gas (keccak256Cost size +
      (extendMemory evm.memory.size [(start, size)]).cost) with
  | error e => rw [hc] at h; cases h
  | ok gas =>
    rw [hc] at h
    injection h with h
    subst h
    have := LawfulGasMeter.gasHeld_charge hc
    dsimp only
    omega

/-- A succeeding step at a KECCAK256 opcode runs `keccak256Step`. -/
private theorem step_keccak {M' : Type} [GasMeter M'] [LawfulGasMeter M'] {evm after : Evm fork M'}
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    (h : step fork evm = .ok (.next after)) : keccak256Step evm = .ok after := by
  rcases hb : evm.code[evm.pc]? with _ | b
  · rw [hb] at hk; cases hk
  rw [hb] at hk
  have hpc : evm.pc < evm.code.size := by
    rcases Nat.lt_or_ge evm.pc evm.code.size with h' | h'
    · exact h'
    · simp [h'] at hb
  have hbyte : evm.code[evm.pc] = b := by
    simp [hpc] at hb; exact hb
  have dec : Op.ofByte fork evm.code[evm.pc] = some .keccak256 := by rw [hbyte]; exact hk
  rw [step_of_instruction (run := keccak256Step) hpc dec rfl] at h
  obtain ⟨a, ha, he⟩ := Base.map_ok_iff.mp h
  injection he with he
  subst he
  exact ha

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem rec_next (evm after : Evm fork Meter) (s : Nat × Nat) :
    rec (.step evm (.ok (.next after))) s =
      if (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256 then
        (s.1 + EthLib.Cryptography.Hash.Keccak.blockCount
          EthLib.Cryptography.Hash.Keccak.RATE_256 (evm.stack.val.getD 1 0).toNat, s.2 + 1)
      else s := rfl

/-- A step that goes on to a next frame raises no potential. -/
private theorem step_next {evm after : Evm fork Meter} (running : evm.running = true)
    (h : step fork evm = .ok (.next after)) (s : Nat × Nat) :
    pot (rec (.step evm (.ok (.next after))) s) after ≤ pot s evm := by
  have lower : Evm.measure after < Evm.measure evm := step_decreases fork running h
  have gle : GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
    unfold Evm.measure at lower; simp only [running, Bool.toNat_true] at lower; omega
  rw [rec_next]
  unfold pot
  by_cases hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256
  · rw [ite_eq_left hk]
    have ha := step_keccak hk h
    have mv := keccak256Step_moves ha
    rcases hst : evm.stack.val with _ | ⟨start, _ | ⟨size, rest⟩⟩
    · have := mv.enough; rw [hst] at this; simp at this
    · have := mv.enough; rw [hst] at this; simp at this
    have hg : (start :: size :: rest).getD 1 0 = size := rfl
    rw [hg]
    dsimp only
    have := keccak_pays hst ha
    have law := perm_law size.toNat
    simp only [keccak256Cost] at this
    omega
  · rw [ite_eq_right hk]; omega


/-- Zero log price whose potential equals the gas held. -/
private def p0 : LogPrice where
  weight _ := 0
  factor := 0
  transfer := 0
  logPaid _ := Nat.zero_le _
  transferPaid _ _ _ := Nat.le_refl 0
  transfer_le := by decide

omit [LawfulGasMeter Meter] in
private theorem p0_pot (e : Evm fork Meter) : p0.potential e = GasMeter.gasHeld e.gas := by
  show 0 * _ + _ = _
  rw [Nat.zero_mul, Nat.zero_add]

/-- Gas accounting invariant for a step that launches a child message. -/
private def CG (evm caller : Evm fork Meter) (message : Message fork)
    (resume : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  GasMeter.gasHeld caller.gas + message.gas ≤ GasMeter.gasHeld evm.gas ∧
    ∀ child after, resume child = .ok after →
      GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas

/-- The end of a CALL-family step that sends a message. -/
private theorem cg_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm e caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (gas : GasMeter.gasHeld e.gas + subCall ≤ GasMeter.gasHeld evm.gas)
    (h : finishCall kind call callee subCall newAccount expandBy e =
      .ok (.child caller message resume)) : CG evm caller message resume := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, he⟩ := Base.map_ok_iff.mp h
    cases he
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, he⟩ := Base.map_ok_iff.mp h
      cases he
    · cases h
      refine ⟨?_, fun child after hres => ?_⟩
      · simp only [gas_callerFrame, gas_callMessage, LawfulGasMeter.gasHeld_drain]
        omega
      · have := p0.potential_resumeCall hres
        rw [p0_pot, p0_pot, p0_pot] at this
        exact this

/-- A step of CALL, CALLCODE, DELEGATECALL or STATICCALL that sends a message. -/
private theorem cg_callStep {kind : CallKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    CG evm caller message resume := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have g1 := (popCallOperands_pays h1).gasHeld
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have g2 := (accessAddress_pays e1 call.address).gasHeld
  rcases hacc : accessAddress e1 call.address with ⟨kindAcc, e2⟩
  rw [hacc] at g2
  dsimp only at g2
  simp only [hacc] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, he⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have g4 := (accessDelegation_pays h4).gasHeld
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, he⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have above : callValueCost fork call.value ≤
          callExtraGas fork kind e4.state call kindAcc callee := by
        unfold callExtraGas
        omega
      have g5 := payCall_gasHeld_le above h5
      refine cg_finishCall ?_ h
      simp only [recordAccountRead] at g4
      dsimp only
      omega
    · cases he
  · cases he

/-- The launch of a creation that sends its message. -/
private theorem cg_launchCreate {evm e caller : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : CreateScheme}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (gas : GasMeter.gasHeld e.gas ≤ GasMeter.gasHeld evm.gas)
    (h : launchCreate e value initCode salt = .ok (.child caller message resume)) :
    CG evm caller message resume := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, he⟩ := Base.map_ok_iff.mp h
    cases he
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have g0 : GasMeter.gasHeld (recordAccountRead (accessAddress (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).2 address).gas ≤
      GasMeter.gasHeld e.gas :=
    Nat.le_trans (Nat.le_add_right _ _) (accessAddress_pays (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).gasHeld
  rcases keepReads_eq_ok h with hr | ⟨err, he⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have g2 := ((chargeStateGas_pays h1).trans (chargeGas_pays h2)).gasHeld
    split at hr
    · cases hr
      refine ⟨?_, fun child after hres => ?_⟩
      · simp only [LawfulGasMeter.gasHeld_drain]
        omega
      · have := p0.potential_resumeCreate hres
        rw [p0_pot, p0_pot, p0_pot] at this
        exact this
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
  · cases he

/-- A step of CREATE or CREATE2 that sends a message. -/
private theorem cg_createStep {kind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep kind evm = .ok (.child caller message resume)) :
    CG evm caller message resume := by
  obtain ⟨_, _, _, _, _, _, _, _, e5, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have paid := (((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popScheme_pays h4)).trans (chargeGasAndMemory_pays h5)).gasHeld
  exact cg_launchCreate (by omega) (genericCreateUsing_eq_ok h).2.2

/-- Every step that sends a message keeps the gas as `CG` says. -/
private theorem step_child {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) : CG evm caller message resume := by
  rcases step_eq_child_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact cg_callStep h
  · exact cg_createStep h


private abbrev OM := StateT (Nat × Nat) (Except EvmError)

omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem rec_child (evm caller : Evm fork Meter) (message : Message fork) resume
    (s : Nat × Nat) :
    rec (.step evm (.ok (.child caller message resume))) s = s := rfl
omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem rec_error (evm : Evm fork Meter) (e : EvmError) (s : Nat × Nat) :
    rec (.step evm (.error e)) s = s := rfl
omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem rec_ended (child : Evm fork Meter) (s : Nat × Nat) :
    rec (.ended child) s = s := rfl

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The match of `runFrameWith` on an error step result. -/
private theorem m5_error {β : Sort _} {x : Except EvmError (StepResult fork Meter)} {e : EvmError}
    (h : x = .error e) (h1 : (e : EvmError) → x = .error e → β)
    (h2 : (after : Evm fork Meter) → x = .ok (.next after) → β)
    (h3 : (caller : Evm fork Meter) → (message : Message fork) →
      (resume : Evm fork Meter → Except EvmError (Evm fork Meter)) →
      x = .ok (.child caller message resume) → β) :
    runFrameWith.match_5 (fun _ => β) x h1 h2 h3 = h1 e h := by subst h; rfl
omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem m5_next {β : Sort _} {x : Except EvmError (StepResult fork Meter)}
    {after : Evm fork Meter}
    -- The step result is a next frame.
    (h : x = .ok (.next after))
    -- The error arm.
    (h1 : (e : EvmError) → x = .error e → β)
    -- The next-frame arm.
    (h2 : (after : Evm fork Meter) → x = .ok (.next after) → β)
    -- The child-call arm.
    (h3 : (caller : Evm fork Meter) → (message : Message fork) →
      (resume : Evm fork Meter → Except EvmError (Evm fork Meter)) →
      x = .ok (.child caller message resume) → β) :
    -- The matcher reduces to the next-frame arm.
    runFrameWith.match_5 (fun _ => β) x h1 h2 h3 = h2 after h := by subst h; rfl
omit [GasMeter Meter] [LawfulGasMeter Meter] in
private theorem m5_child {β : Sort _} {x : Except EvmError (StepResult fork Meter)}
    {caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step result is a child call.
    (h : x = .ok (.child caller message resume))
    -- The error arm.
    (h1 : (e : EvmError) → x = .error e → β)
    -- The next-frame arm.
    (h2 : (after : Evm fork Meter) → x = .ok (.next after) → β)
    -- The child-call arm.
    (h3 : (caller : Evm fork Meter) → (message : Message fork) →
      (resume : Evm fork Meter → Except EvmError (Evm fork Meter)) →
      x = .ok (.child caller message resume) → β) :
    -- The matcher reduces to the child arm.
    runFrameWith.match_5 (fun _ => β) x h1 h2 h3 = h3 caller message resume h := by subst h; rfl

/-- An observed run of a frame keeps the potential, given the messages keep it. -/
private theorem frame_pot {bound : Nat} {runChild : MessageRunnerIn OM fork Meter bound}
    -- Child runs preserve the potential bound.
    (children : ∀ evm caller (message : Message fork) resume lt s r,
      evm.running = true → step fork evm = .ok (.child caller message resume) →
      runChild caller message lt s = .ok r →
      51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤
        51 * s.1 + 9 * s.2 + 2 * message.gas)
    -- Starting frame and gas bound.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound) {s : Nat × Nat}
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × (Nat × Nat)}
    -- The observed frame run succeeds.
    (run : runFrameWith (fun event => modify (rec event)) (step fork)
      (step_decreases fork) bound runChild evm within s = .ok r) :
    -- The final potential does not exceed the initial potential.
    pot r.2 r.1.val ≤ pot s evm := by
  induction h : Evm.measure evm using Nat.strongRecOn generalizing evm s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (rec event)) (step fork)
    (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · rw [dite_eq_left running] at hm
    rcases hs : step fork evm with e | (after | ⟨caller, message, resume⟩)
    · rw [m5_error hs] at hm
      subst hm
      dsimp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      by_cases aborts : e.aborts = true
      · rw [ite_eq_left aborts] at run
        dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind,
          StateT.bind] at run
        cases run
      · rw [ite_eq_right aborts] at run
        dsimp only [pure, StateT.pure, Except.pure] at run
        injection run with run
        subst run
        rw [rec_error]
        unfold pot
        dsimp only
        rw [gasHeld_exceptionalHalt]
        omega
    · rw [m5_next hs] at hm
      subst hm
      dsimp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      exact Nat.le_trans (ih _ (step_decreases fork running hs) _ _ run rfl)
        (step_next running hs s)
    · rw [m5_child hs] at hm
      subst hm
      dsimp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      have cg := step_child hs
      cases hr : runChild caller message lt (rec (.step evm (.ok (.child caller message resume))) s)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, s'⟩ := a
      have hc := children _ _ _ _ _ _ _ running hs hr
      rw [rec_child] at hc
      dsimp only at hc
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts = true
        · rw [ite_eq_left aborts] at run
          dsimp only [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind,
            StateT.bind] at run
          cases run
        · rw [ite_eq_right aborts] at run
          dsimp only [pure, StateT.pure, Except.pure] at run
          injection run with run
          subst run
          rw [rec_ended]
          unfold pot
          dsimp only
          rw [gasHeld_exceptionalHalt]
          have := cg.1
          omega
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        have ih' := ih _ ((step_decreases fork running hs).2 child _ used hres) _ _ run rfl
        have := cg.1
        have g := cg.2 child after hres
        rw [rec_ended] at ih'
        unfold pot at ih' ⊢
        omega
  · rw [dite_eq_right running] at hm
    subst hm
    cases run
    unfold pot
    dsimp only
    omega


omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- A mapped run of the observer monad succeeds exactly when the run under it does. -/
private theorem map_ok {α β : Type} {g : α → β} {x : OM α} {s : Nat × Nat} {r : β × (Nat × Nat)}
    (h : (g <$> x) s = .ok r) : ∃ r' : α × (Nat × Nat), x s = .ok r' ∧ r = (g r'.1, r'.2) := by
  cases hx : x s with
  | error e =>
    have h2 : (g <$> x) s = (Except.error e : Except EvmError (β × (Nat × Nat))) := by
      show (do let (a, s) ← x s; pure (g a, s)) = _
      rw [hx]; rfl
    rw [h2] at h
    cases h
  | ok r' =>
    refine ⟨r', rfl, ?_⟩
    obtain ⟨a, t⟩ := r'
    have h2 : (g <$> x) s = Except.ok (g a, t) := by
      show (do let (a, s) ← x s; pure (g a, s)) = _
      rw [hx]; rfl
    rw [h2] at h
    injection h with h
    exact h.symm

/-- The end of a message after a revert or a halt holds no more gas. -/
private theorem gh_rollback (snapshot : TransactionState) (e : Evm fork Meter) :
    GasMeter.gasHeld (rollbackOnError snapshot e).gas ≤ GasMeter.gasHeld e.gas := by
  unfold rollbackOnError
  split
  · dsimp only
    split
    · exact LawfulGasMeter.gasHeld_rollback _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The match on the run of a precompile records nothing. -/
private theorem precompile_match {α : Type} {x : Option (Evm fork Meter)}
    {g : (after : Evm fork Meter) → x = some after → α} {b : x = none → α} {s : Nat × Nat}
    {r : α × (Nat × Nat)}
    (h : processMessageWith.match_1 fork (fun _ => OM α) x
      (fun after h => StateT.pure (g after h)) (fun h => StateT.pure (b h)) s = .ok r) :
    r.2 = s ∧ ((∃ after hx, r.1 = g after hx) ∨ ∃ hx, r.1 = b hx) := by
  cases x with
  | none => cases h; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | some after => cases h; exact ⟨rfl, .inl ⟨after, rfl, rfl⟩⟩

/-- Calls and creations keep the potential: the main induction, on the gas of the message. -/
private theorem msg_pot (n : Nat) :
    -- For any message of gas `n`,
    ∀ message : Message fork, message.gas = n →
      -- message calls preserve the potential bound,
      (∀ state substate (meter : Meter) held s r,
        processMessageWith (M := OM) fork (fun event => modify (rec event))
          message state substate meter held s = .ok r →
        51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤
          51 * s.1 + 9 * s.2 + 2 * GasMeter.gasHeld meter) ∧
      -- and creation calls preserve the potential bound.
      (∀ state substate (meter : Meter) held s r,
        processCreateMessageWith (M := OM) fork (fun event => modify (rec event))
          message state substate meter held s = .ok r →
        51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤
          51 * s.1 + 9 * s.2 + 2 * GasMeter.gasHeld meter) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Meter) held s r,
      processMessageWith (M := OM) fork (fun event => modify (rec event))
        message state substate meter held s = .ok r →
      51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤
        51 * s.1 + 9 * s.2 + 2 * GasMeter.gasHeld meter := by
    intro state substate meter held s r run
    rw [processMessageWith] at run
    obtain ⟨r', run2, hr⟩ := map_ok run
    subst hr
    clear run
    rename_i run_unused
    revert run2
    intro run
    suffices hs : 51 * r'.2.1 + 9 * r'.2.2 + 2 * GasMeter.gasHeld r'.1.val.gas ≤
        51 * s.1 + 9 * s.2 + 2 * GasMeter.gasHeld meter by
      have := gh_rollback state r'.1.val
      dsimp only
      omega
    dsimp only at run
    split at run
    case' isTrue =>
      cases hmv : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value
      case' error =>
        rw [hmv] at run
        dsimp only [liftExcept, Except.mapError, bind, StateT.bind, throw, throwThe,
          MonadExceptOf.throw, StateT.lift, Except.bind] at run
        cases run
      rw [hmv] at run
      dsimp only [liftExcept, Except.mapError, pure, bind, StateT.bind,
        StateT.pure, Except.bind, Except.pure] at run
    case' isFalse =>
      dsimp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at run
    all_goals
      rcases hp : precompileAddress fork message with _ | address
      · rw [hp] at run
        dsimp only at run
        refine Nat.le_trans (frame_pot (bound := message.gas)
          (fun evm caller child resume lt s' r'' running hs h => ?_) _ held run) ?_
        · have lt' : child.gas < n := gas ▸ lt
          cases ht : child.target <;> rw [ht] at h <;> dsimp only at h
          · have := (ih _ lt' child rfl).2 _ _ _ _ _ _ h
            rw [LawfulGasMeter.gasHeld_start] at this
            exact this
          · have := (ih _ lt' child rfl).1 _ _ _ _ _ _ h
            rw [LawfulGasMeter.gasHeld_start] at this
            exact this
        · simp [pot, startFrame]
      · rw [hp] at run
        dsimp only at run
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd] at run
          cases run
          simp [startFrame]
          try omega
        · rw [ite_eq_right hd] at run
          obtain ⟨h2, h1⟩ := precompile_match run
          rw [h2]
          rcases h1 with ⟨after, hx, h1⟩ | ⟨hx, h1⟩ <;> rw [h1]
          · have := gasHeld_runPrecompile_le hx
            simp only [startFrame] at this
            dsimp only
            omega
          · simp [startFrame]
            try omega
  refine ⟨call, ?_⟩
  intro state substate meter held s r run
  rw [processCreateMessageWith] at run
  cases hpc : prepareCreation fork state message.currentTarget
  · rw [hpc] at run
    dsimp only [liftExcept, bind, StateT.bind, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, Except.bind] at run
    cases run
  rename_i prepared
  rw [hpc] at run
  dsimp only [liftExcept, pure, bind, StateT.bind, StateT.pure, Except.bind,
    Except.pure] at run
  cases hpm : processMessageWith (M := OM) fork
    (fun event => modify (rec event)) message prepared substate meter held s
  · rw [hpm] at run
    cases run
  rename_i ended
  obtain ⟨⟨evm, used⟩, s'⟩ := ended
  rw [hpm] at run
  have back := call _ _ _ _ _ _ hpm
  dsimp only at run back
  cases hd : depositCode fork state evm with
  | error e =>
    rw [processCreateMessageWith_match_error hd] at run
    cases run
  | ok after =>
    rw [processCreateMessageWith_match_ok hd] at run
    cases run
    have := gasHeld_depositCode_le hd
    dsimp only
    omega


/-- The per-instruction bound is an equality exactly at sizes that are multiples of 544. -/
private theorem exact_iff (n : Nat) :
    2 * (OPCODE_KECCAK256_BASE + OPCODE_KECCAK256_PER_WORD * wordCount n) =
        51 * EthLib.Cryptography.Hash.Keccak.blockCount
          EthLib.Cryptography.Hash.Keccak.RATE_256 n + 9 ↔
      n % 544 = 0 := by
  unfold EthLib.Cryptography.Hash.Keccak.blockCount EthLib.Cryptography.Hash.Keccak.RATE_256
    OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD wordCount WORD_BYTES
  unfold Nat.ceilDiv
  omega

/-- On the one-counter meter, KECCAK256 with no growth of memory charges exactly its price. -/
private theorem nat_exact {evm after : Evm fork Nat} {start size : U256} {rest : List U256}
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    (hs : evm.stack.val = start :: size :: rest)
    (hm : extendMemory evm.memory.size [(start, size)] = ⟨0, 0⟩)
    (h : step fork evm = .ok (.next after)) :
    evm.gas = after.gas + keccak256Cost size := by
  have h2 := step_keccak hk h
  rw [keccak256Step_of_extendMemory_eq_zero hs hm] at h2
  simp only [GasMeter.charge] at h2
  split at h2
  · cases h2
  · rename_i hlt
    injection h2 with h2
    subst h2
    dsimp only
    omega

/-! ## The message of a transaction, and the transaction, before Glamsterdam -/


private theorem sb_ok {α β : Type} {m : OM α} {f : α → OM β} {s : Nat × Nat} {r : β × (Nat × Nat)}
    (h : (m >>= f) s = .ok r) : ∃ p, m s = .ok p ∧ f p.1 p.2 = .ok r := by
  have h' : (m s >>= fun p => f p.1 p.2) = .ok r := h
  cases hm : m s with
  | error e => rw [hm] at h'; cases h'
  | ok p => rw [hm] at h'; exact ⟨p, rfl, h'⟩

private theorem lift_ok {α β : Type} {x : Except EvmError α} {f : α → OM β} {s : Nat × Nat}
    {r : β × (Nat × Nat)} (h : (liftExcept x >>= f) s = .ok r) :
    ∃ a, x = .ok a ∧ f a s = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The first frame of a message holds at most its gas (one-counter meter). -/
private theorem gasHeld_first {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Nat}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    GasMeter.gasHeld first.meter ≤ message.gas := by
  have := meter_prepareFirstFrame (Q := fun a b => GasMeter.gasHeld b ≤ GasMeter.gasHeld a)
    (fun _ => Nat.le_refl _) (fun h₁ h₂ => Nat.le_trans h₂ h₁)
    (fun h => by have := LawfulGasMeter.gasHeld_charge h; omega)
    (fun h => LawfulGasMeter.gasHeld_chargeState h) (fun _ => Nat.le_refl _) h
  rwa [LawfulGasMeter.gasHeld_start] at this

private theorem ofFrame_gas (evm : Evm fork Nat) (refund : Nat) (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).gasLeft = evm.gas ∧
      (CallOutput.ofFrame evm refund touched).reservoir = 0 := by
  unfold CallOutput.ofFrame
  by_cases he : evm.error.isSome = true
  · rw [ite_eq_left he]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right he]; exact ⟨rfl, rfl⟩

/-- The observed message of a transaction keeps the potential (one-counter meter). -/
private theorem call_pot {chainId : Nat} {message : Message fork} {state : TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {s : Nat × Nat} {r : CallOutput × (Nat × Nat)}
    (h : processMessageCallWith (Meter := Nat) (M := OM) (fun event => modify (rec event))
      chainId message state substate auths paid (fun _ => pure ()) s = .ok r) :
    51 * r.2.1 + 9 * r.2.2 + 2 * (r.1.gasLeft + r.1.reservoir) ≤
      51 * s.1 + 9 * s.2 + 2 * (message.gas + message.reservoir) := by
  rw [processMessageCallWith] at h
  cases hp : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid with
  | error er =>
    obtain ⟨e, read⟩ := er
    rw [hp] at h
    dsimp only at h
    by_cases aborts : e.aborts = true
    · rw [ite_eq_left aborts] at h
      cases h
    · rw [ite_eq_right aborts] at h
      injection h with h
      subst h
      show 51 * s.1 + 9 * s.2 + 2 * (0 + message.reservoir) ≤ _
      omega
  | ok first =>
    rw [hp] at h
    dsimp only at h
    have hg := gasHeld_first hp
    obtain ⟨⟨u, s0⟩, hu, h⟩ := sb_ok h
    cases hu
    dsimp only at h
    cases ht : message.target with
    | none =>
      rw [ht] at h
      dsimp only at h
      obtain ⟨⟨⟨evm, used⟩, s'⟩, hrun, h⟩ := sb_ok h
      dsimp only at h
      injection h with h
      subst h
      have := (msg_pot first.message.gas first.message rfl).2 _ _ _ _ _ _ hrun
      obtain ⟨g1, g2⟩ := ofFrame_gas evm 0 evm.substate.touchedAccounts
      dsimp only at this ⊢
      rw [g1, g2]
      change 51 * s'.1 + 9 * s'.2 + 2 * evm.gas ≤ 51 * s.1 + 9 * s.2 + 2 * first.meter at this
      change first.meter ≤ message.gas at hg
      omega
    | some target =>
      rw [ht] at h
      dsimp only at h
      obtain ⟨⟨⟨evm, used⟩, s'⟩, hrun, h⟩ := sb_ok h
      dsimp only at h
      injection h with h
      subst h
      have := (msg_pot first.message.gas first.message rfl).1 _ _ _ _ _ _ hrun
      obtain ⟨g1, g2⟩ := ofFrame_gas evm first.refund (if fork ≥ .spuriousDragon ∧ fork < .paris ∧
        evm.state.accountExistsAndIsEmpty target then evm.substate.touchedAccounts.insert target
        else evm.substate.touchedAccounts)
      dsimp only at this ⊢
      rw [g1, g2]
      change 51 * s'.1 + 9 * s'.2 + 2 * evm.gas ≤ 51 * s.1 + 9 * s.2 + 2 * first.meter at this
      change first.meter ≤ message.gas at hg
      omega

private theorem gasUsed_ge (fork : Fork) (sender : Address) (tx : Transaction) (g : Nat) :
    tx.gas.toNat - g ≤ gasUsed fork sender tx g 0 := by
  have h0 : gasRefund fork (tx.gas.toNat - g) 0 = 0 := rfl
  unfold gasUsed
  dsimp only
  rw [h0]
  by_cases hp : fork ≥ .pectra
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- An observed transaction on the one-counter meter keeps the potential. -/
private theorem tx_pot {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {precompiles : Address → Option Address} {lifted : LiftedRules}
    {r : TransactionOutput × (Nat × Nat)}
    (h : runTransactionWith Nat (M := OM) (fun event => modify (rec event)) env block included tx
      precompiles lifted (fun _ => pure ()) (0, 0) = .ok r) :
    51 * r.2.1 + 9 * r.2.2 ≤ 2 * (r.1.gasBeforeRefund - included.intrinsicGas) := by
  rw [runTransactionWith] at h
  dsimp only at h
  obtain ⟨target, -, h⟩ := lift_ok h
  obtain ⟨state1, -, h⟩ := lift_ok h
  obtain ⟨message, hm, h⟩ := lift_ok h
  obtain ⟨⟨output, s1⟩, hc, h⟩ := sb_ok h
  dsimp only at h
  obtain ⟨⟨st, gu⟩, -, h⟩ := lift_ok h
  obtain ⟨st2, -, h⟩ := lift_ok h
  injection h with h
  subst h
  have hp := call_pot hc
  have hgas := gas_transactionMessage hm
  have hadd := allocateGas_add fork tx included.intrinsicGas
  have hge := gasUsed_ge fork included.sender tx (output.gasLeft + output.reservoir)
  dsimp only at hp hgas ⊢
  have hr : (allocateGas fork tx included.intrinsicGas lifted).execution +
      (allocateGas fork tx included.intrinsicGas lifted).reservoir =
      tx.gas.toNat - included.intrinsicGas := by
    unfold allocateGas
    dsimp only
    split
    · split <;> dsimp only <;> omega
    · dsimp only; omega
  rw [hgas] at hp
  omega

/-! ## Public KECCAK256 gas bounds -/

/-- State transition of an observer counting absorbed Keccak-256 blocks and KECCAK256 steps. -/
def keccakWorkStep {fork : Fork} {Meter : Type} [GasMeter Meter]
    (event : RunEvent fork Meter) (counts : Nat × Nat) : Nat × Nat :=
  match event with
  | .step evm (.ok (.next _)) =>
    if (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256 then
      (counts.1 + EthLib.Cryptography.Hash.Keccak.blockCount
        EthLib.Cryptography.Hash.Keccak.RATE_256 (evm.stack.val.getD 1 0).toNat,
        counts.2 + 1)
    else counts
  | _ => counts

private theorem observer_eq {fork : Fork} {Meter : Type} [GasMeter Meter] :
    (fun event => modify (keccakWorkStep event) : RunObserver OM fork Meter) =
      (fun event => modify (rec event)) := by
  funext event
  have hstep : keccakWorkStep event = rec event := by
    funext s
    cases event with
    | step evm result =>
      cases result with
      | error _ => rfl
      | ok res => cases res <;> rfl
    | ended _ => rfl
  rw [hstep]

/-- Every observed message call pays at least 25.5 gas per absorbed Keccak-256 block. -/
theorem processMessageWith_keccak_gas_bound {fork : Fork} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    -- The starting meter holds at most the message gas.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × (Nat × Nat)}
    -- The message runs under the Keccak work observer.
    (h : processMessageWith (M := StateT (Nat × Nat) (Except EvmError)) fork
      (fun event => modify (keccakWorkStep event)) message state substate meter held (0, 0) =
        .ok r) :
    -- 51 times blocks plus 9 times calls plus twice remaining gas is at most twice initial gas.
    51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤ 2 * GasMeter.gasHeld meter := by
  rw [observer_eq] at h
  have := (msg_pot message.gas message rfl).1 state substate meter held (0, 0) r h
  dsimp only at this
  omega

/-- Every observed creation call pays at least 25.5 gas per absorbed Keccak-256 block. -/
theorem processCreateMessageWith_keccak_gas_bound {fork : Fork} {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    -- The starting meter holds at most the message gas.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × (Nat × Nat)}
    -- The creation runs under the Keccak work observer.
    (h : processCreateMessageWith (M := StateT (Nat × Nat) (Except EvmError)) fork
      (fun event => modify (keccakWorkStep event)) message state substate meter held (0, 0) =
        .ok r) :
    -- 51 times blocks plus 9 times calls plus twice remaining gas is at most twice initial gas.
    51 * r.2.1 + 9 * r.2.2 + 2 * GasMeter.gasHeld r.1.val.gas ≤ 2 * GasMeter.gasHeld meter := by
  rw [observer_eq] at h
  have := (msg_pot message.gas message rfl).2 state substate meter held (0, 0) r h
  dsimp only at this
  omega

/-- Before Glamsterdam, every observed transaction pays at least 25.5 gas per Keccak-256 block. -/
theorem processTransactionWith_keccak_gas_bound {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {r : TransactionOutput × (Nat × Nat)}
    -- The fork is before Glamsterdam.
    (hf : fork < .glamsterdam)
    -- The transaction runs under the Keccak work observer.
    (h : processTransactionWith (M := StateT (Nat × Nat) (Except EvmError))
      (fun event => modify (keccakWorkStep event)) env block included tx precompiles lifted
      (fun _ => pure ()) (0, 0) = .ok r) :
    -- 51 times blocks plus 9 times calls is at most twice the execution gas spent.
    51 * r.2.1 + 9 * r.2.2 ≤ 2 * (r.1.gasBeforeRefund - included.intrinsicGas) := by
  rw [processTransactionWith, withForkMeter] at h
  have hn : ¬ (fork ≥ Fork.glamsterdam) := fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hf h')
  rw [ite_eq_right hn] at h
  rw [observer_eq] at h
  exact tx_pot h

/-- Without memory expansion, KECCAK256 saturates the 25.5 gas/block bound at 544-byte multiples. -/
theorem step_keccak256_gas_exact_iff {fork : Fork} {evm after : Evm fork Nat}
    {start size : U256} {rest : List U256}
    -- The current instruction is KECCAK256.
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    -- The top two stack words are `start` and `size`.
    (hs : evm.stack.val = start :: size :: rest)
    -- No memory expansion is charged.
    (hm : extendMemory evm.memory.size [(start, size)] = ⟨0, 0⟩)
    -- The step succeeds to `after`.
    (h : step fork evm = .ok (.next after)) :
    -- Gas does not increase, and equality holds exactly when `size` is a multiple of 544 bytes.
    after.gas ≤ evm.gas ∧
      (2 * (evm.gas - after.gas) = 51 * EthLib.Cryptography.Hash.Keccak.blockCount
        EthLib.Cryptography.Hash.Keccak.RATE_256 size.toNat + 9 ↔ size.toNat % 544 = 0) := by
  have e := nat_exact hk hs hm h
  refine ⟨by omega, ?_⟩
  have x := exact_iff size.toNat
  simp only [keccak256Cost] at e
  rw [e, Nat.add_sub_cancel_left]
  exact x

end EthLib.Execution.Transactions
