module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Evm.Logic.RunMono
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: runs with less gas that never abort

The loop of the interpreter returns an error only for an error that aborts the whole run.

The steps here come from frames that are monotone in gas.

The steps here also ask that no step from such a frame with less gas aborts.

Take a specification over these steps from a frame, with every gas from some bound on.

Then a run of the frame never aborts.

With any gas, also below the bound, the loop of the interpreter returns a frame, never an error.

The facts here are for the meter of one counter of gas, the meter of every fork before Glamsterdam.

At a later fork they hold of that meter, not of the meter of the fork.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (ErrorsMeet Fork U256)
open GasCosts

variable {fork : Fork}

/-! ## Results that do not abort

No instruction of `Logic/RunMono.lean` aborts, but SSTORE, EXTCODESIZE and the reads of numbers.

The write of SSTORE may fail, and so may the read of code of EXTCODESIZE.

A number from the environment that fits no word aborts, after its read.
-/

/-- The result `r` is no error that aborts the whole run. -/
def NoAbort {α : Type} (r : Except EvmError α) : Prop :=
  -- The loop of the interpreter returns only such an error.
  --
  -- An error of the state aborts, and so does an opcode with no instruction.
  --
  -- An encoding error aborts too, and so does a fork with no specification.
  --
  -- So does a number from the environment that no word holds, which an instruction would push.
  ErrorsMeet (·.aborts = false) r

/-- A success does not abort. -/
theorem NoAbort.ok {α : Type} (a : α) : NoAbort (.ok a : Except EvmError α) :=
  ErrorsMeet.ok a

/-- A sequence of two results that do not abort does not abort. -/
theorem NoAbort.bind {α β : Type} {x : Except EvmError α} {f : α → Except EvmError β}
    (hx : NoAbort x) (hf : ∀ a, NoAbort (f a)) : NoAbort (x >>= f) :=
  ErrorsMeet.bind hx fun a _ => hf a

/-- A map of a result that does not abort does not abort. -/
theorem NoAbort.map {α β : Type} {x : Except EvmError α} (f : α → β) (hx : NoAbort x) :
    NoAbort (f <$> x) :=
  ErrorsMeet.map f hx

/-- PUSHn fails only out of gas or of stack. -/
theorem noAbort_pushN (n : Fin 33) (evm : Evm fork Nat) : NoAbort (pushN n evm) :=
  NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
    NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- A one-operand instruction of the stack fails only out of gas or of stack. -/
theorem noAbort_unaryOp (cost : Nat) (f : U256 → U256) (evm : Evm fork Nat) :
    NoAbort (unaryOp cost f evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
      NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- A two-operand instruction of the stack fails only out of gas or of stack. -/
theorem noAbort_binaryOp (cost : Nat) (f : U256 → U256 → U256) (evm : Evm fork Nat) :
    NoAbort (binaryOp cost f evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
        NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- POP fails only out of gas or of stack. -/
theorem noAbort_pop (evm : Evm fork Nat) : NoAbort (popStep evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGas _ _) fun _ => NoAbort.ok _

/-- JUMPDEST fails only out of gas. -/
theorem noAbort_jumpdest (evm : Evm fork Nat) : NoAbort (jumpdestStep evm) :=
  NoAbort.bind (errorsMeet_chargeGas _ _) fun _ => NoAbort.ok _

/-- CALLDATALOAD fails only out of gas or of stack. -/
theorem noAbort_calldataload (evm : Evm fork Nat) : NoAbort (calldataloadStep evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
      NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- MLOAD fails only out of gas or of stack. -/
theorem noAbort_mload (evm : Evm fork Nat) : NoAbort (mloadStep evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ =>
      NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- MSTORE fails only out of gas or of stack. -/
theorem noAbort_mstore (evm : Evm fork Nat) : NoAbort (mstoreStep evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ => NoAbort.ok _

/-- MSTORE8 fails only out of gas or of stack. -/
theorem noAbort_mstore8 (evm : Evm fork Nat) : NoAbort (mstore8Step evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ => NoAbort.ok _

/-- A copy of a buffer to memory fails only out of gas or of stack. -/
theorem noAbort_copyToMemory (base : Nat) (source : ByteArray) (evm : Evm fork Nat) :
    NoAbort (copyToMemory base source evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_popWord _) fun _ =>
        NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ => NoAbort.ok _

/-- KECCAK256 fails only out of gas or of stack. -/
theorem noAbort_keccak256 (evm : Evm fork Nat) : NoAbort (keccak256Step evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ =>
        NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- SLOAD fails only out of gas or of stack. -/
theorem noAbort_sload (evm : Evm fork Nat) : NoAbort (sloadStep evm) :=
  errorsMeet_sloadStep evm

/-- RETURN fails only out of gas or of stack. -/
theorem noAbort_return (evm : Evm fork Nat) : NoAbort (returnStep evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ => NoAbort.ok _

/-- STOP never fails. -/
theorem noAbort_stop (evm : Evm fork Nat) : NoAbort (stopStep evm) := NoAbort.ok _

/-- An error that halts only its frame is no error that aborts.

An instruction that runs out of gas or of stack halts its frame instead.

So do a jump to an invalid destination and a write in a static frame.

That halt is no error of the loop. -/
theorem NoAbort.error {α : Type} {e : EvmError} (h : e.aborts = false) :
    NoAbort (.error e : Except EvmError α) :=
  ErrorsMeet.error h

/-- A three-operand instruction of the stack fails only out of gas or of stack. -/
theorem noAbort_ternaryOp (cost : Nat) (f : U256 → U256 → U256 → U256) (evm : Evm fork Nat) :
    NoAbort (ternaryOp cost f evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_popWord _) fun _ =>
        NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
          NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- EXP fails only out of gas or of stack. -/
theorem noAbort_exp (evm : Evm fork Nat) : NoAbort (expStep fork evm) :=
  NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popWord _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGas _ _) fun _ =>
        NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- An instruction that pushes a word of the frame fails only out of gas or of stack. -/
theorem noAbort_readFrame (cost : Nat) (f : Evm fork Nat → U256) (evm : Evm fork Nat) :
    NoAbort (readFrame cost f evm) :=
  errorsMeet_readFrame cost f evm

/-- DUPn fails only out of gas or of stack. -/
theorem noAbort_dupN (n : Fin 16) (evm : Evm fork Nat) : NoAbort (dupN n evm) := by
  refine NoAbort.bind (errorsMeet_chargeGas _ _) fun b => ?_
  split
  · exact NoAbort.error rfl
  · exact NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _

/-- SWAPn fails only out of gas or of stack. -/
theorem noAbort_swapN (n : Fin 16) (evm : Evm fork Nat) : NoAbort (swapN n evm) := by
  refine NoAbort.bind (errorsMeet_chargeGas _ _) fun b => ?_
  split
  · split
    · exact NoAbort.error rfl
    · exact NoAbort.ok _
  · exact NoAbort.error rfl

/-- DUPN fails only out of gas, out of stack, or on an immediate byte that encodes no depth. -/
theorem noAbort_dupn (evm : Evm fork Nat) : NoAbort (dupnStep evm) := by
  refine NoAbort.bind (errorsMeet_chargeGas _ _) fun b => ?_
  split
  · split
    · exact NoAbort.error rfl
    · exact NoAbort.bind (errorsMeet_pushWord _ _) fun _ => NoAbort.ok _
  · exact NoAbort.error rfl

/-- SWAPN fails only out of gas, out of stack, or on an immediate byte that encodes no depth. -/
theorem noAbort_swapn (evm : Evm fork Nat) : NoAbort (swapnStep evm) := by
  refine NoAbort.bind (errorsMeet_chargeGas _ _) fun b => ?_
  split
  · split
    · exact NoAbort.ok _
    · exact NoAbort.error rfl
  · exact NoAbort.error rfl

/-- EXCHANGE fails only out of gas, out of stack, or on an immediate byte that encodes no pair. -/
theorem noAbort_exchange (evm : Evm fork Nat) : NoAbort (exchangeStep evm) := by
  refine NoAbort.bind (errorsMeet_chargeGas _ _) fun b => ?_
  split
  · split
    · exact NoAbort.ok _
    · exact NoAbort.error rfl
  · exact NoAbort.error rfl

/-- JUMP fails only out of gas or of stack, or at an invalid destination. -/
theorem noAbort_jump (evm : Evm fork Nat) : NoAbort (jumpStep evm) := by
  refine NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGas _ _) fun _ => ?_
  split
  · exact NoAbort.ok _
  · exact NoAbort.error rfl

/-- JUMPI fails only out of gas or of stack, or at an invalid destination. -/
theorem noAbort_jumpi (evm : Evm fork Nat) : NoAbort (jumpiStep evm) := by
  refine NoAbort.bind (errorsMeet_popWord _) fun _ => NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_chargeGas _ _) fun _ => ?_
  split
  · exact NoAbort.ok _
  · split
    · exact NoAbort.ok _
    · exact NoAbort.error rfl

/-- LOGn fails only out of gas or of stack, or in a static frame. -/
theorem noAbort_log (n : Nat) (evm : Evm fork Nat) : NoAbort (logStep n evm) := by
  refine NoAbort.bind (errorsMeet_popWord _) fun _ => NoAbort.bind (errorsMeet_popWord _) fun _ =>
    NoAbort.bind (errorsMeet_popTopics _ _) fun _ =>
      NoAbort.bind (errorsMeet_chargeGasAndMemory _ _ _) fun _ => ?_
  split
  · exact NoAbort.error rfl
  · exact NoAbort.ok _

/-- REVERT fails only out of gas or of stack. -/
theorem noAbort_revert (evm : Evm fork Nat) : NoAbort (revertStep evm) :=
  NoAbort.bind (noAbort_return evm) fun _ => NoAbort.ok _

/-! ## Steps that do not abort with less gas -/

/-- From every frame with less gas than `evm`, the step is no error that aborts. -/
def NoAbortLow (evm : Evm fork Nat) : Prop :=
  ∀ k low, evm = addGas k low → NoAbort (step fork low)

/-- A step from a frame that is monotone in gas, and from which no step with less gas aborts.

A triple over steps monotone in gas says how a run with less gas ends on success.

With less gas, a step may still fail with any error. -/
def StepGA (fork : Fork) (evm after : Evm fork Nat) : Prop := StepG fork evm after ∧ NoAbortLow evm

/-- A triple over the steps from frames that are monotone in gas and do not abort with less gas. -/
abbrev HoareGA (fork : Fork) (P Q : Evm fork Nat → Prop) : Prop := Triple (StepGA fork) P Q

/-- A specification over the steps from frames monotone in gas that do not abort with less gas. -/
def SpecGA (fork : Fork) (P Q : Evm fork Nat → Prop) : Prop :=
  HoareGA fork P fun evm => evm.running = false ∧ Q evm

/-- A triple over these steps is a triple over the steps from frames that are monotone in gas. -/
theorem HoareGA.toG {P Q : Evm fork Nat → Prop} (h : HoareGA fork P Q) : HoareG fork P Q :=
  fun evm hp =>
    let ⟨after, hr, hq⟩ := h evm hp
    ⟨after, hr.mono And.left, hq⟩

/-- A specification over these steps is one over the steps from frames that are monotone in gas. -/
theorem SpecGA.toG {P Q : Evm fork Nat → Prop} (h : SpecGA fork P Q) : SpecG fork P Q :=
  HoareGA.toG h

/-- A triple to a frame from which the specification holds. -/
theorem SpecGA.seq {P Q R : Evm fork Nat → Prop} (first : HoareGA fork P Q)
    (second : SpecGA fork Q R) : SpecGA fork P R := Triple.seq first second

/-- Consequence for a specification over these steps. -/
theorem SpecGA.consequence {P P' Q Q' : Evm fork Nat → Prop} (h : SpecGA fork P Q)
    (pre : ∀ evm, P' evm → P evm) (post : ∀ evm, Q evm → Q' evm) : SpecGA fork P' Q' :=
  Triple.consequence h pre fun evm ⟨hs, hq⟩ => ⟨hs, post evm hq⟩

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The rule of an opcode whose instruction never aborts. -/
theorem At.ruleGA_of_follows {byte : UInt8} {op : Op}
    -- Take the instruction of the opcode, and the postcondition.
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {post : Evm fork Nat → Prop}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is `byte`.
    (hbyte : code[pc] = byte)
    -- That byte decodes to `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode runs the instruction `run`.
    (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- On each frame of the rule, with `k` less gas the instruction fails or ends `k` gas lower.
    (mono : ∀ evm, At code message pc stack memory gas state substate returnData evm →
      ∀ k low, evm = Logic.addGas k low → Follows k (run low) (run evm))
    -- The instruction never aborts, from any frame.
    (never : ∀ evm, NoAbort (run evm))
    -- On each frame of the rule, the instruction succeeds with a frame of `post`.
    (h : ∀ evm, At code message pc stack memory gas state substate returnData evm →
      ∃ after, run evm = .ok after ∧ post after) :
    -- The triple holds to `post` over steps monotone in gas that never abort with less gas.
    HoareGA fork (At code message pc stack memory gas state substate returnData) post := by
  apply Triple.of_step
  intro evm hp
  obtain ⟨after, ok, hpost⟩ := h evm hp
  have hmono := mono evm hp
  have running := hp.2.2.2.2.2.2.2.1
  have hadm := hp.2.2.1 ▸ admitted
  obtain ⟨hcode, -, -, hpc, -⟩ := hp
  subst hcode hpc
  have hdec : Op.ofByte fork evm.code[evm.pc] = some op := by rw [hbyte]; exact decoded
  refine ⟨after, ⟨⟨Step.of_instruction running hlt hdec hrun hadm ok,
    gasMono_of_follows hlt hdec hrun hmono⟩, ?_⟩, hpost⟩
  rintro k low hlow
  have hc : low.code = evm.code := by rw [hlow]; rfl
  have hp' : low.pc = evm.pc := by rw [hlow]; rfl
  have hm : low.message = evm.message := by rw [hlow]; rfl
  have hlt' : low.pc < low.code.size := by rw [hc, hp']; exact hlt
  have hdec' : Op.ofByte fork low.code[low.pc] = some op := by simp only [hc, hp', hdec]
  rw [step_of_instruction hlt' hdec' hrun (hm ▸ hadm)]
  exact NoAbort.map _ (never low)

/-- The rule of an opcode whose instruction is monotone in gas and never aborts.

It comes from the instruction that its byte runs on a frame of the code. -/
theorem At.ruleGA {byte : UInt8} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)} {post : Evm fork Nat → Prop}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true) (mono : RunMono run)
    (never : ∀ evm, NoAbort (run evm))
    (h : ∀ evm, At code message pc stack memory gas state substate returnData evm →
      ∃ after, run evm = .ok after ∧ post after) :
    HoareGA fork (At code message pc stack memory gas state substate returnData) post :=
  At.ruleGA_of_follows hlt hbyte decoded hrun admitted
    (fun _ _ k low h => by subst h; exact mono low k) never h

/-! ## The loop never returns an error -/

section Loop

variable {bound : Nat} {runChild : MessageRunner fork Nat bound}

/-- A chain of these steps from `low` with `k` more gas to a stopped frame.

The loop then runs `low` to a frame, never to an error.

With less gas, each step halts the frame, or follows the chain. -/
theorem no_error_of_reaches {hi z : Evm fork Nat} (hr : Reaches (StepGA fork) hi z)
    (hz : z.running = false) :
    ∀ (k : Nat) (low : Evm fork Nat), hi = addGas k low →
      ∀ (within : GasMeter.gasHeld low.gas ≤ bound) (e : EvmError),
        Evm.runFrame (step fork) (step_decreases fork) bound runChild low within ≠ .error e := by
  induction hr with
  | refl =>
    rintro k low rfl within e h
    rw [runFrame_of_running_eq_false (by simpa using hz)] at h
    cases h
  | step hs _ ih =>
    rintro k low rfl within e h
    obtain ⟨⟨hstep, mono⟩, never⟩ := hs
    have running : low.running = true := by simpa using hstep.running
    rcases mono k low rfl with (⟨e', he⟩ | ⟨b, hb, hbr, -⟩) | ⟨b, hb, hh⟩
    · rw [runFrame_of_step_eq_error running he (never k low rfl e' he)] at h
      cases h
    · rw [runFrame_of_step_eq_next running hb, runFrame_of_running_eq_false hbr] at h
      cases h
    · rw [runFrame_of_step_eq_next running hb] at h
      cases hstep with
      | next _ hn =>
        rw [hh] at hn
        cases hn
        exact ih hz k b rfl _ e h
      | halt _ hn _ =>
        rw [hh] at hn
        cases hn

/-- A frame of a code that meets a specification over these steps with every gas from `B` on.

The loop runs the frame with any gas, also below `B`, to a frame, never to an error. -/
theorem no_error {B : Nat} {Q : Nat → Evm fork Nat → Prop}
    (h : ∀ g, B ≤ g →
      SpecGA fork (At code message pc stack memory g state substate returnData) (Q g))
    {evm : Evm fork Nat} (start : At code message pc stack memory gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) (e : EvmError) :
    Evm.runFrame (step fork) (step_decreases fork) bound runChild evm within ≠ .error e := by
  obtain ⟨z, hr, hz, -⟩ := h (gas + B) (Nat.le_add_left B gas) _ (start.addGas B)
  exact no_error_of_reaches hr hz B evm rfl within e

end Loop

end EthLib.Execution.Evm.Logic
