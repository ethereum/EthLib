module

public import EthLib.Execution.Proofs.Evm.Logic.Fault

/-!
# Proofs: runs with less gas

By steps that are monotone in gas, a run with less gas follows the run with more gas, or it fails.

A run that reverts fails too, so these facts say nothing of its gas.

The facts here are for the meter of one counter of gas, the meter of every fork before Glamsterdam.

GAS is not monotone in gas, since it pushes the gas left.

A step that sends a message is no step of the logic.

So no fact here covers GAS, the calls and the creations.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork}

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-! ## A run with less gas -/

/-- A running frame whose step fails runs in the loop to a frame with an error and no output.

It holds under any lawful gas meter. -/
theorem failed_of_stepFails {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {low s : Evm fork Meter}
    (running : low.running = true)
    (fails : StepFails (step fork low)) {within : GasMeter.gasHeld low.gas ≤ bound}
    (hs : runFrame (step fork) (step_decreases fork) bound runChild low within = .ok s) :
    s.error ≠ none ∧ s.output = .empty := by
  rcases fails with ⟨e, he⟩ | ⟨b, hb, hbr, hbe⟩
  · cases ab : e.aborts
    · rw [runFrame_of_step_eq_error running he ab] at hs
      cases hs
      exact ⟨by simp [exceptionalHalt], rfl⟩
    · rw [runFrame_of_step_eq_abort running he ab] at hs
      cases hs
  · rw [runFrame_of_step_eq_next running hb, runFrame_of_running_eq_false hbr] at hs
    cases hs
    exact hbe

/-- A running frame whose step fails does not run to a frame with no error in the loop.

It holds under any lawful gas meter. -/
theorem error_ne_none_of_stepFails {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {low s : Evm fork Meter}
    (running : low.running = true)
    (fails : StepFails (step fork low)) {within : GasMeter.gasHeld low.gas ≤ bound}
    (hs : runFrame (step fork) (step_decreases fork) bound runChild low within = .ok s) :
    s.error ≠ none :=
  (failed_of_stepFails running fails hs).1

section Loop

variable {bound : Nat} {runChild : MessageRunner fork Nat bound}

/-- A chain of steps from frames monotone in gas, from `low` with `k` more gas to `z`.

Suppose the loop runs `low` to a frame `s` with no error or with an output.

Then `z` is a frame `m` with `k` more gas.

The loop runs `m` to `s` too. -/
theorem reaches_low {hi z : Evm fork Nat} (hr : Reaches (StepG fork) hi z) :
    ∀ (k : Nat) (low : Evm fork Nat), hi = addGas k low →
      ∀ (within : GasMeter.gasHeld low.gas ≤ bound) {s : Evm fork Nat},
        runFrame (step fork) (step_decreases fork) bound runChild low within = .ok s →
        (s.error = none ∨ s.output ≠ .empty) → ∃ m within', z = addGas k m ∧
          runFrame (step fork) (step_decreases fork) bound runChild m within' = .ok s := by
  induction hr with
  | refl =>
    rintro k low rfl within s hs -
    exact ⟨low, within, rfl, hs⟩
  | step hstep _ ih =>
    rintro k low rfl within s hs hok
    obtain ⟨hstep, mono⟩ := hstep
    have running : low.running = true := by simpa using hstep.running
    rcases mono k low rfl with fails | ⟨b, hb, hh⟩
    · have failed := failed_of_stepFails running fails hs
      rcases hok with hok | hok
      · exact absurd hok failed.1
      · exact absurd failed.2 hok
    · rw [runFrame_of_step_eq_next running hb] at hs
      cases hstep with
      | next _ hn =>
        rw [hh] at hn
        cases hn
        exact ih k b rfl _ hs hok
      | halt _ hn _ =>
        rw [hh] at hn
        cases hn

/-- A chain of steps from frames monotone in gas, from `low` with `k` more gas to a stopped `z`.

Suppose the loop runs `low` to a frame `s` with no error or with an output.

Then `z` is `s` with `k` more gas. -/
theorem low_of_reaches {hi z : Evm fork Nat} (hr : Reaches (StepG fork) hi z)
    (hz : z.running = false) :
    ∀ (k : Nat) (low : Evm fork Nat), hi = addGas k low →
      ∀ (within : GasMeter.gasHeld low.gas ≤ bound) {s : Evm fork Nat},
        runFrame (step fork) (step_decreases fork) bound runChild low within = .ok s →
        (s.error = none ∨ s.output ≠ .empty) → z = addGas k s := by
  intro k low e within s hs hok
  obtain ⟨m, _, rfl, hm⟩ := reaches_low hr k low e within hs hok
  rw [runFrame_of_running_eq_false (by simpa using hz)] at hm
  cases hm
  rfl

/-- A specification over steps from frames monotone in gas, from `l` with `k` more gas.

When the loop runs `l` to a frame `s` with no error, `s` with `k` more gas meets the postcondition.
-/
theorem SpecG.low {P Q : Evm fork Nat → Prop} (h : SpecG fork P Q) {k : Nat} {l : Evm fork Nat}
    (hp : P (addGas k l)) (within : GasMeter.gasHeld l.gas ≤ bound) {s : Evm fork Nat}
    (hs : Evm.runFrame (step fork) (step_decreases fork) bound runChild l within = .ok s)
    (hok : s.error = none) : Q (addGas k s) := by
  obtain ⟨z, hr, hz, hq⟩ := h _ hp
  rw [← low_of_reaches hr hz k l rfl within hs (.inl hok)]
  exact hq

/-- A specification to a normal halt, from a frame with `k` more gas than the frame `l`. -/
theorem SpecG.halted
    -- Take the output, the gas, the state and the substate of the halt, and the extra gas `k`.
    {out : ByteArray} {gas' : Nat} {state' : State.TransactionState}
    {substate' : Substate} {k : Nat}
    -- From the frame with `gas + k` gas, the steps reach a normal halt with these values.
    (h : SpecG fork (At code message pc stack memory (gas + k) state substate returnData)
      (Halted false out gas' state' substate'))
    -- The frame `l` is that frame with the gas `gas`.
    {l : Evm fork Nat} (hl : At code message pc stack memory gas state substate returnData l)
    -- The gas that `l` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld l.gas ≤ bound) {s : Evm fork Nat}
    -- The loop runs `l` to the frame `s`.
    (hs : Evm.runFrame (step fork) (step_decreases fork) bound runChild l within = .ok s)
    -- The frame `s` has no error.
    (hok : s.error = none) :
    -- The frame `s` is stopped.
    s.running = false ∧
      -- It has the output of the halt.
      s.output = out ∧
      -- It has `k` less gas than the halt.
      s.gas + k = gas' ∧
      -- It has the state and the substate of the halt.
      s.state = state' ∧
      s.substate = substate' := by
  obtain ⟨hr, -, ho, hg, hst, hss⟩ := SpecG.low h (hl.addGas k) within hs hok
  exact ⟨hr, ho, hg, hst, hss⟩

/-- A specification to frames with an error, from `l` with `k` more gas.

Every frame that the loop runs `l` to then has an error. -/
theorem SpecG.not_ok {P Q : Evm fork Nat → Prop} (h : SpecG fork P Q)
    (herr : ∀ evm, Q evm → evm.error ≠ none) {k : Nat} {l : Evm fork Nat} (hp : P (addGas k l))
    (within : GasMeter.gasHeld l.gas ≤ bound) {s : Evm fork Nat}
    (hs : Evm.runFrame (step fork) (step_decreases fork) bound runChild l within = .ok s) :
    s.error ≠ none := by
  intro hok
  exact herr _ (SpecG.low h hp within hs hok) (by simpa using hok)

/-- A specification to a normal halt that pays `cost`, from a frame with any gas from `B` on. -/
theorem halted_of_specG
    -- Take the bound `B`, the price `cost`, and the output, the state and the substate of the halt.
    {B cost : Nat} {out : ByteArray} {state' : State.TransactionState} {substate' : Substate}
    -- With any gas `g` of at least `B` and at least `cost`, the frame halts with `g - cost` gas.
    (h : ∀ g, B ≤ g → cost ≤ g →
      SpecG fork (At code message pc stack memory g state substate returnData)
        (Halted false out (g - cost) state' substate'))
    -- The frame to run, and the frame `s` that the loop ends at.
    {evm s : Evm fork Nat}
    -- The frame `evm` is that frame with any gas `gas`.
    (start : At code message pc stack memory gas state substate returnData evm)
    -- The gas that `evm` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the frame `s`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    -- The frame `s` has no error.
    (hok : s.error = none) :
    -- The frame `evm` had at least `cost` gas.
    cost ≤ gas ∧
      -- The frame `s` is stopped.
      s.running = false ∧
      -- It has the output of the halt.
      s.output = out ∧
      -- It has exactly `cost` less gas than `evm`.
      s.gas = gas - cost ∧
      -- It has the state and the substate of the halt.
      s.state = state' ∧
      s.substate = substate' := by
  have hB : B ≤ gas + max B cost := Nat.le_trans (Nat.le_max_left B cost) (Nat.le_add_left _ _)
  have hcost : cost ≤ max B cost := Nat.le_max_right B cost
  obtain ⟨hr, ho, hg, hst, hss⟩ :=
    SpecG.halted (h _ hB (Nat.le_trans hcost (Nat.le_add_left _ _))) start within hs hok
  exact ⟨by omega, hr, ho, by omega, hst, hss⟩

/-- A specification to frames with an error, from a frame with any gas from `B` on. -/
theorem no_ok_of_specG {B : Nat} {Q : Nat → Evm fork Nat → Prop}
    -- With any gas `g` of at least `B`, the frame reaches a stopped frame of `Q g`.
    (h : ∀ g, B ≤ g →
      SpecG fork (At code message pc stack memory g state substate returnData) (Q g))
    -- Every frame of `Q g` has an error.
    (herr : ∀ g evm, Q g evm → evm.error ≠ none) {evm s : Evm fork Nat}
    -- The frame `evm` is that frame with any gas `gas`.
    (start : At code message pc stack memory gas state substate returnData evm)
    -- The gas that `evm` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the frame `s`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    -- The frame `s` has an error.
    s.error ≠ none :=
  SpecG.not_ok (h (gas + B) (Nat.le_add_left B gas)) (herr (gas + B)) (start.addGas B) within hs

/-! ## Stuck frames -/

/-- A running frame from which the step fails, and from it with any less gas. -/
def Stuck (evm : Evm fork Nat) : Prop :=
  evm.running = true ∧ ∀ k low, evm = addGas k low → StepFails (step fork low)

/-- A chain of steps from frames monotone in gas, from `low` with `k` more gas to a stuck frame.

Every frame that the loop runs `low` to has an error and no output. -/
theorem not_ok_of_reaches {hi z : Evm fork Nat} (hr : Reaches (StepG fork) hi z) (hz : Stuck z) :
    ∀ (k : Nat) (low : Evm fork Nat), hi = addGas k low →
      ∀ (within : GasMeter.gasHeld low.gas ≤ bound) {s : Evm fork Nat},
        runFrame (step fork) (step_decreases fork) bound runChild low within = .ok s →
        s.error ≠ none ∧ s.output = .empty := by
  intro k low e within s hs
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨m, _, rfl, hm⟩ := reaches_low hr k low e within hs
    ((Classical.em (s.error = none)).imp id fun h o => hno ⟨h, o⟩)
  exact hno (failed_of_stepFails (by simpa using hz.1) (hz.2 k m rfl) hm)

/-- A frame that, with any gas from `B` on, reaches a stuck frame by steps monotone in gas. -/
theorem no_ok_stuck {B : Nat}
    -- With any gas `g` of at least `B`, the frame reaches a stuck frame.
    (h : ∀ g, B ≤ g →
      HoareG fork (At code message pc stack memory g state substate returnData) Stuck)
    -- The frame to run, and the frame `s` that the loop ends at.
    {evm s : Evm fork Nat}
    -- The frame `evm` is that frame with any gas `gas`.
    (start : At code message pc stack memory gas state substate returnData evm)
    -- The gas that `evm` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the frame `s`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    -- The frame `s` has an error and no output.
    s.error ≠ none ∧ s.output = .empty := by
  obtain ⟨z, hr, hz⟩ := h (gas + B) (Nat.le_add_left B gas) _ (start.addGas B)
  exact not_ok_of_reaches hr hz B evm rfl within hs

/-- With any gas from `B` on, a frame halts with `Q` or gets stuck by steps monotone in gas. -/
theorem low_of_halts_or_stuck {B : Nat} {Q : Evm fork Nat → Prop}
    -- With any gas `g` of at least `B`, the frame reaches a stopped frame of `Q` or a stuck one.
    (h : ∀ g, B ≤ g → HoareG fork (At code message pc stack memory g state substate returnData)
      fun z => (z.running = false ∧ Q z) ∨ Stuck z)
    -- The frame to run, and the frame `s` that the loop ends at.
    {evm s : Evm fork Nat}
    -- The frame `evm` is that frame with any gas `gas`.
    (start : At code message pc stack memory gas state substate returnData evm)
    -- The gas that `evm` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the frame `s`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    -- The frame `s` has no error, or it has an output.
    (hok : s.error = none ∨ s.output ≠ .empty) :
    -- The frame `s` with `B` more gas meets `Q`.
    Q (addGas B s) := by
  obtain ⟨z, hr, hz⟩ := h (gas + B) (Nat.le_add_left B gas) _ (start.addGas B)
  rcases hz with ⟨hzr, hq⟩ | hst
  · rw [← low_of_reaches hr hzr B evm rfl within hs hok]
    exact hq
  · have failed := not_ok_of_reaches hr hst B evm rfl within hs
    rcases hok with hok | hok
    · exact absurd hok failed.1
    · exact absurd failed.2 hok

/-- A frame that, with its own gas, reaches a stuck frame by steps monotone in gas.

Every frame that the loop runs it to has an error and no output. -/
theorem no_ok_stuck_at
    (h : HoareG fork (At code message pc stack memory gas state substate returnData) Stuck)
    {evm s : Evm fork Nat}
    (start : At code message pc stack memory gas state substate returnData evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s) :
    s.error ≠ none ∧ s.output = .empty := by
  obtain ⟨z, hr, hz⟩ := h evm start
  exact not_ok_of_reaches hr hz 0 evm (addGas_zero evm).symm within hs

end Loop

/-! ## Stuck frames -/

/-- A frame of a code is stuck at an opcode whose instruction fails on some frames.

These are the frames with the message, the stack and the state of the rule, and at most its gas. -/
theorem At.stuck {byte : UInt8} {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hrun : instruction fork op = some run)
    (fails : ∀ low : Evm fork Nat, low.message = message → low.stack.val = stack →
      low.state = state → low.gas ≤ gas → Fails (run low)) :
    HoareG fork (At code message pc stack memory gas state substate returnData) Stuck := by
  refine Triple.of_imp fun evm hat => ⟨hat.2.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨hcode, -, hm, hpc, hst, -, hg, -, -, -, hs, -⟩ := hat
  rintro k low rfl
  have hc : low.code = code := hcode
  have hp : low.pc = pc := hpc
  subst hc hp
  have hdec : Op.ofByte fork low.code[low.pc] = some op := by rw [hbyte]; exact decoded
  -- A pure context halts on an opcode that it does not admit, which fails too.
  by_cases impure : low.message.txEnv.pure = true ∧ op.pureAdmitted = false
  · refine .inl ⟨.impureInstruction low.code[low.pc], ?_⟩
    simp only [step, stepWith, hlt, ↓reduceDIte, hdec, impure.1, impure.2, Bool.not_false,
      Bool.and_self, ite_true]
    rfl
  rw [step_of_instruction hlt hdec hrun fun hpure => by
    cases hadm : op.pureAdmitted
    · exact absurd ⟨hpure, hadm⟩ impure
    · rfl]
  rcases fails low hm hst hs (by rw [← hg]; exact Nat.le_add_right _ _) with
    ⟨e, he⟩ | ⟨b, hb, hbr, hbe⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · exact .inr ⟨b, by rw [hb]; rfl, hbr, hbe⟩

/-- In a pure frame, an opcode that the pure context does not admit is stuck.

It halts with an error at every fork and with any gas. -/
theorem impure_stuck {byte : UInt8} {op : Op}
    (hlt : pc < code.size) (hbyte : code[pc] = byte) (decoded : Op.ofByte fork byte = some op)
    (hpure : message.txEnv.pure = true) (hadmitted : op.pureAdmitted = false) :
    HoareG fork (At code message pc stack memory gas state substate returnData) Stuck := by
  refine Triple.of_imp fun evm hat => ⟨hat.2.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨hcode, -, hm, hpc, -⟩ := hat
  rintro k low rfl
  have hc : low.code = code := hcode
  have hp : low.pc = pc := hpc
  have hpl : low.message.txEnv.pure = true := by
    rw [show low.message = message from hm]
    exact hpure
  subst hc hp
  have hdec : Op.ofByte fork low.code[low.pc] = some op := by rw [hbyte]; exact decoded
  refine .inl ⟨.impureInstruction low.code[low.pc], ?_⟩
  simp only [step, stepWith, hlt, ↓reduceDIte, hdec, hpl, hadmitted, Bool.not_false,
    Bool.and_self, ite_true]
  rfl

/-- SSTORE in a static frame, or when the current address has no account, is stuck.

It fails, or halts with an error, at every fork and with any gas. -/
theorem sstore_stuck {key new : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    (bad : message.isStatic = true ∨ state.getAccountOptional message.currentTarget = none) :
    -- A frame at SSTORE with at least two words on its stack is stuck.
    HoareG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      Stuck := by
  refine At.stuck hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore fun low hm _ hs _ => ?_
  rcases h : sstoreStep low with e | b
  · exact .inl ⟨e, rfl⟩
  · obtain ⟨hbr, hbe, hbo⟩ := sstoreStep_halts_empty (by rw [hm, hs]; exact bad) h
    exact .inr ⟨b, rfl, hbr, by simpa [Option.isSome_iff_ne_none] using hbe, hbo⟩

/-- NUMBER is stuck when the number of the block does not fit a word.

It fails at every fork and with any gas. -/
theorem number_stuck (hlt : pc < code.size) (hbyte : code[pc] = 0x43)
    (hbig : 2 ^ 256 ≤ message.blockEnv.number) :
    HoareG fork (At code message pc stack memory gas state substate returnData) Stuck := by
  refine At.stuck hlt hbyte (ofByte_of_decode (op := .number) rfl (Fork.frontier_le _)) rfl
    fun low hm _ _ _ => .inl ?_
  have hnot : ¬low.message.blockEnv.number < 2 ^ 256 := by rw [hm]; omega
  simp only [readNumber, hnot, ↓reduceIte]
  cases chargeGas low OPCODE_NUMBER with
  | error e => exact ⟨e, rfl⟩
  | ok _ => exact ⟨_, rfl⟩

/-- From Istanbul, SSTORE with at most 2300 gas is stuck, by EIP-2200.

This holds of one counter of gas.

From Glamsterdam, that is not the meter of the fork.

It fails with every gas up to 2300. -/
theorem sstore_low_stuck (hist : Fork.istanbul ≤ fork) {key new : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x55) (hstipend : gas ≤ CALL_STIPEND) :
    -- A frame at SSTORE with at least two words on its stack is stuck.
    HoareG fork (At code message pc (key :: new :: rest) memory gas state substate returnData)
      Stuck := by
  refine At.stuck hlt hbyte (ofByte_of_decode (op := .sstore) rfl (Fork.frontier_le _))
    instruction_sstore fun l _ _ _ hg => .inl ?_
  obtain ⟨e, -, he⟩ :=
    sstoreStep_fails_of_gasLeft_le (evm := l) hist (by simp only [GasMeter.gasLeft]; omega)
  exact ⟨e, he⟩

end EthLib.Execution.Evm.Logic
