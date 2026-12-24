module

public import EthLib.Execution.Proofs.Evm.Call.CounterMeterParts
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode

/-!
# Proofs: exact runs under the state gas meter

Some opcodes are monotone in gas and charge only execution gas, at every fork.

On them, a step under the state gas meter of [EIP-8037][eip8037] is the step under one counter.

A meter that holds the counter runs every step alike, a revert and an exceptional halt included.

A meter with more gas left runs a clean step alike, with the gas left shifted by its offset.

Runs of such steps carry too, so the gas left under the state gas meter is exact.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork byteAtOrZero)

variable {fork : Fork}

/-! ## The opcodes that charge only execution gas -/

/-- The opcodes monotone in gas that charge only execution gas, at every fork. -/
def meterExactOp (op : Op) : Bool :=
  -- GAS, the calls, the creations and SELFDESTRUCT are not monotone in gas.
  --
  -- From Glamsterdam, SSTORE charges and refills state gas.
  gasMonoOp op && op != .sstore

/-- A frame whose opcode charges only execution gas, if it is in the code and exists at the fork.

Past the end of the code, or on a byte of no opcode, nothing is asked. -/
def MeterExactAt (evm : Evm fork Nat) : Prop :=
  ∀ (inside : evm.pc < evm.code.size) (op : Op),
    Op.ofByte fork evm.code[evm.pc] = some op → meterExactOp op = true

/-- A step from a frame whose opcode charges only execution gas. -/
def ExactStep (fork : Fork) (evm after : Evm fork Nat) : Prop :=
  Step fork evm after ∧ MeterExactAt evm

/-- A frame whose opcode charges only execution gas is monotone in gas. -/
theorem MeterExactAt.gasMono {evm : Evm fork Nat} (h : MeterExactAt evm) : GasMono evm := by
  by_cases inside : evm.pc < evm.code.size
  · cases decoded : Op.ofByte fork evm.code[evm.pc] with
    -- A byte of no opcode at the fork fails with any gas.
    | none => exact gasMono_of_none inside decoded
    | some op =>
      have mono : gasMonoOp op = true := (Bool.and_eq_true _ _ ▸ h inside op decoded).1
      obtain ⟨run, dispatch⟩ := Option.isSome_iff_exists.mp
        (instruction_isSome_of_meterSupported (meterSupported_of_gasMonoOp mono)
          (callKindOf_of_gasMonoOp mono) (since_le_of_ofByte_eq_some decoded))
      exact gasMono_of_run inside decoded dispatch (runMono_of_gasMonoOp mono dispatch)
  -- Past the end of the code, the step stops as STOP does.
  · exact gasMono_of_size_le (by omega)

/-! ## One step -/

/-- A step whose opcode charges only execution gas runs one instruction, alike under a meter.

The meter holds the counter, so each result of the step is the same under it. -/
theorem step_onMeter {evm : Evm fork Nat} (h : MeterExactAt evm) (base : StateGasMeter) :
    -- The step is a run `r` that gives a next frame or fails.
    ∃ r : Except EvmError (Evm fork Nat), step fork evm = StepResult.next <$> r ∧
      -- Under the meter, the step gives that result, under the meter.
      step fork (evm.onMeter base) = StepResult.next <$> (Evm.onMeter base <$> r) := by
  by_cases inside : evm.pc < evm.code.size
  · cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none =>
      refine ⟨.error (.invalidOpcode evm.code[evm.pc]), step_of_ofByte_eq_none inside decoded, ?_⟩
      exact step_of_ofByte_eq_none (evm := evm.onMeter base) inside decoded
    | some op =>
      have exact := Bool.and_eq_true _ _ ▸ h inside op decoded
      have mono : gasMonoOp op = true := exact.1
      have notStore : op ≠ .sstore := by simpa using exact.2
      -- SELFDESTRUCT is not monotone in gas, so it is not here either.
      have notDestruct : op ≠ .selfdestruct := by rintro rfl; cases mono
      -- Nor are APPROVE and TXPARAM, which read the state gas pool from Hegotá.
      have notApprove : op ≠ .approve := by rintro rfl; cases mono
      have notTxparam : op ≠ .txparam := by rintro rfl; cases mono
      by_cases impure : evm.message.txEnv.pure = true ∧ op.pureAdmitted = false
      · -- A pure context that does not admit the opcode halts alike under the meter.
        obtain ⟨hpure, hadm⟩ := impure
        refine ⟨.error (.impureInstruction evm.code[evm.pc]), ?_, ?_⟩ <;>
          simp [step, stepWith, Evm.onMeter, inside, decoded, hpure, hadm, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map]
      have admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true := fun hpure => by
        cases hadm : op.pureAdmitted
        · exact absurd ⟨hpure, hadm⟩ impure
        · rfl
      obtain ⟨run, dispatch⟩ := Option.isSome_iff_exists.mp
        (instruction_isSome_of_meterSupported (meterSupported_of_gasMonoOp mono)
          (callKindOf_of_gasMonoOp mono) (since_le_of_ofByte_eq_some decoded))
      have commutes := instruction_commutesWithStateGasMeter (fork := fork)
        (.inr ⟨notStore, notDestruct, notApprove, notTxparam⟩) base
      cases dispatchMeter : instruction (Meter := StateGasMeter) fork op with
      | none => simp only [dispatch, dispatchMeter, OptionCommutesWithStateGasMeter] at commutes
      | some runMeter =>
        simp only [dispatch, dispatchMeter, OptionCommutesWithStateGasMeter,
          CommutesWithStateGasMeter] at commutes
        refine ⟨run evm, step_of_instruction inside decoded dispatch admitted, ?_⟩
        rw [step_of_instruction (evm := evm.onMeter base) inside decoded dispatchMeter admitted,
          commutes evm]
  -- Past the end of the code, both steps stop as STOP does.
  · refine ⟨.ok (advance { evm with running := false }), step_of_size_le (by omega), ?_⟩
    rw [step_of_size_le (evm := evm.onMeter base) (by simpa using Nat.le_of_not_gt inside)]
    cases evm
    rfl

/-- A step whose opcode charges only execution gas gives the same next frame under a meter. -/
theorem step_onMeter_of_next {evm after : Evm fork Nat} (h : MeterExactAt evm)
    (base : StateGasMeter) (next : step fork evm = .ok (.next after)) :
    step fork (evm.onMeter base) = .ok (.next (after.onMeter base)) := by
  obtain ⟨r, low, high⟩ := step_onMeter h base
  rw [high]
  rw [low] at next
  cases r <;> simp_all [Base.map_ok, Base.map_error]

/-- A step whose opcode charges only execution gas fails with the same error under a meter. -/
theorem step_onMeter_of_error {evm : Evm fork Nat} {e : EvmError} (h : MeterExactAt evm)
    (base : StateGasMeter) (failed : step fork evm = .error e) :
    step fork (evm.onMeter base) = .error e := by
  obtain ⟨r, low, high⟩ := step_onMeter h base
  rw [high]
  rw [low] at failed
  cases r <;> simp_all [Base.map_ok, Base.map_error]

/-- **A run that charges only execution gas, under a meter that holds the counter.**

A run of steps whose opcodes charge only execution gas carries to the state gas meter, exactly.

It holds for every end of the run, a revert or an exceptional halt included. -/
theorem Reaches.onMeter {low z : Evm fork Nat} (base : StateGasMeter)
    -- Under one counter, steps whose opcodes charge only execution gas lead to `z`.
    (path : Reaches (ExactStep fork) low z) :
    -- Under the meter that holds the counter, the run leads to `z`, under that meter.
    Reaches (Step fork) (low.onMeter base) (z.onMeter base) := by
  induction path with
  | refl => exact .refl _
  | step first _ ih =>
    obtain ⟨hs, exact⟩ := first
    refine .step ?_ ih
    cases hs with
    | next running next => exact .next running (step_onMeter_of_next exact base next)
    | halt running failed aborts =>
      rw [← exceptionalHalt_onMeter]
      exact .halt running (step_onMeter_of_error exact base failed) aborts

/-- A meter with no state gas drawn from its gas left, and a baseline at its reservoir, holds it. -/
private theorem holding_eq {meter : StateGasMeter} (spill : meter.spill = 0)
    (baseline : meter.baseline = meter.reservoir) (n : Nat) :
    meter.holding n = { meter with gasLeft := n } := by
  cases meter
  simp only at spill baseline
  subst spill baseline
  rfl

/-- A frame under the state gas meter is under a meter that holds its counter, when it has one.

The meter has the counter as its gas left, no spill and its baseline at its reservoir. -/
theorem withStateGas_eq_onMeter {low : Evm fork Nat} {meter : StateGasMeter}
    -- The meter has drawn no state gas from its gas left, and its baseline is its reservoir.
    (spill : meter.spill = 0) (baseline : meter.baseline = meter.reservoir)
    -- Its gas left is the counter.
    (gas : low.gas = meter.gasLeft) :
    -- The frame under the state gas meter is the frame under the meter that holds its counter.
    withStateGas low meter = low.onMeter meter := by
  rw [Evm.onMeter, holding_eq spill baseline, gas]

/-- **A step that charges only execution gas, under the state gas meter.**

From a frame whose opcode charges only execution gas, the step under the state gas meter is exact.

It is the step under one counter, with the gas left shifted by the same offset as before.

The step must end with no error, or run on. -/
theorem step_withStateGas_of_next {low after : Evm fork Nat} {meter : StateGasMeter}
    -- The opcode of the frame under one counter charges only execution gas.
    (exact : MeterExactAt low)
    -- The execution gas left of the meter covers the counter.
    (below : low.gas ≤ meter.gasLeft)
    -- The meter has drawn no state gas from its gas left, and its baseline is its reservoir.
    --
    -- A frame starts with such a meter, and the proof goes through a meter that holds a counter.
    (spill : meter.spill = 0) (baseline : meter.baseline = meter.reservoir)
    -- The step under one counter gives the frame `after`.
    (next : step fork low = .ok (.next after))
    -- The frame `after` halts only with no error, or with an output.
    (clean : after.running = false → after.error = none ∨ after.output ≠ .empty) :
    -- The step under the state gas meter gives `after`, with the gas left shifted alike.
    step fork (withStateGas low meter) = .ok (.next (withStateGas after
      { meter with gasLeft := after.gas + (meter.gasLeft - low.gas) })) := by
  -- The frame with the gas left of the meter as its counter steps to `after` with as much more.
  have exactHigh : MeterExactAt (addGas (meter.gasLeft - low.gas) low) := exact
  rcases exactHigh.gasMono _ low rfl with (⟨e, failed⟩ | ⟨b, failed, stopped, error⟩) |
    ⟨b, hb, higher⟩
  · rw [next] at failed; cases failed
  · rw [next] at failed
    cases failed
    rcases clean stopped with e | o
    · exact absurd e error.1
    · exact absurd error.2 o
  rw [next] at hb
  cases hb
  -- That frame, under the meter that holds its counter, is the frame under the state gas meter.
  have start : withStateGas low meter = (addGas (meter.gasLeft - low.gas) low).onMeter meter := by
    simp only [Evm.onMeter, gas_addGas, holding_eq spill baseline,
      show low.gas + (meter.gasLeft - low.gas) = meter.gasLeft by omega]
    rfl
  rw [start, step_onMeter_of_next exactHigh meter higher]
  simp only [Evm.onMeter, gas_addGas, holding_eq spill baseline]
  rfl

/-! ## Runs -/

/-- **A run that charges only execution gas, under the state gas meter.**

A run of steps whose opcodes charge only execution gas carries to the state gas meter, exactly.

The run ends at the same frame, with the gas left shifted by the same offset as at the start.

The run must end with no error, or run on. -/
theorem Reaches.withStateGas {low z : Evm fork Nat} {meter : StateGasMeter}
    -- Under one counter, steps whose opcodes charge only execution gas lead to `z`.
    (path : Reaches (ExactStep fork) low z)
    -- The execution gas left of the meter covers the counter.
    (below : low.gas ≤ meter.gasLeft)
    -- The meter has drawn no state gas from its gas left, and its baseline is its reservoir.
    (spill : meter.spill = 0) (baseline : meter.baseline = meter.reservoir)
    -- The frame `z` halts only with no error.
    (clean : z.running = false → z.error = none) :
    -- Under the state gas meter, the run leads to `z`, with the gas left shifted alike.
    Reaches (Step fork) (withStateGas low meter)
      (withStateGas z { meter with gasLeft := z.gas + (meter.gasLeft - low.gas) }) := by
  induction path generalizing meter with
  | refl x =>
    have same : { meter with gasLeft := x.gas + (meter.gasLeft - x.gas) } = meter := by
      cases meter
      simp only at below ⊢
      congr 1
      omega
    rw [same]
    exact .refl _
  | @step a b c first rest ih =>
    -- The frame after the first step halts only with no error: it is `z`, or it steps on.
    have cleanMid : b.running = false → b.error = none ∨ b.output ≠ .empty := by
      cases rest with
      | refl => exact fun stopped => .inl (clean stopped)
      | step second _ => intro stopped; rw [second.1.running] at stopped; cases stopped
    have next : Evm.step fork a = .ok (.next b) := by
      cases first.1 with
      | next _ hs => exact hs
      | halt _ _ _ => exact absurd (cleanMid rfl) (by simp [exceptionalHalt])
    have moved := step_withStateGas_of_next first.2 below spill baseline next cleanMid
    have tail := ih (meter := { meter with gasLeft := b.gas + (meter.gasLeft - a.gas) })
      (Nat.le_add_right _ _) spill baseline clean
    have shift : b.gas + (meter.gasLeft - a.gas) - b.gas = meter.gasLeft - a.gas := by omega
    simp only [shift] at tail
    exact .step (.next first.1.running moved) tail

/-- **A specification that charges only execution gas, under a meter that holds the counter.**

A specification over steps whose opcodes charge only execution gas carries to the state gas meter.

The loop runs the frame under the meter to the stopped frame of the postcondition, under it.

That frame may revert or halt exceptionally. -/
theorem Triple.runFrame_onMeter {P Q : Evm fork Nat → Prop} {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {low : Evm fork Nat}
    -- Under one counter, such steps lead from each frame of `P` to a stopped frame of `Q`.
    (h : Triple (ExactStep fork) P fun z => z.running = false ∧ Q z)
    -- The frame `low` meets `P`, and `base` is the meter to hold its counter.
    (pre : P low) (base : StateGasMeter)
    -- The gas that the meter holds is at most the bound of the loop.
    (within : GasMeter.gasHeld (low.onMeter base).gas ≤ bound) :
    -- The loop runs the frame under the meter to a frame `z` of `Q`, under the meter.
    ∃ z, Q z ∧ runFrame (step fork) (step_decreases fork) bound runChild (low.onMeter base)
      within = .ok (z.onMeter base) := by
  obtain ⟨z, path, stopped, hq⟩ := h low pre
  exact ⟨z, hq, runFrame_of_reaches (path.onMeter base) stopped within⟩

/-- **A specification that charges only execution gas, under the state gas meter.**

A specification over steps whose opcodes charge only execution gas carries to the state gas meter.

The loop runs the frame under the state gas meter to a frame of the postcondition, exactly.

That frame stops with no error, with the gas left shifted by the same offset as at the start. -/
theorem Triple.runFrame_withStateGas {P Q : Evm fork Nat → Prop} {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {low : Evm fork Nat}
    {meter : StateGasMeter}
    -- Under one counter, such steps lead from each frame of `P` to a frame of `Q`.
    --
    -- That frame stops with no error.
    (h : Triple (ExactStep fork) P fun z => z.running = false ∧ z.error = none ∧ Q z)
    -- The frame `low` meets `P`, and the execution gas left of the meter covers its counter.
    (pre : P low) (below : low.gas ≤ meter.gasLeft)
    -- The meter has drawn no state gas from its gas left, and its baseline is its reservoir.
    (spill : meter.spill = 0) (baseline : meter.baseline = meter.reservoir)
    -- The gas that the meter holds is at most the bound of the loop.
    (within : GasMeter.gasHeld (withStateGas low meter).gas ≤ bound) :
    -- The loop runs the frame under the meter to a frame `z` of `Q`, with the gas left shifted.
    ∃ z, Q z ∧ runFrame (step fork) (step_decreases fork) bound runChild
      (withStateGas low meter) within =
        .ok (withStateGas z { meter with gasLeft := z.gas + (meter.gasLeft - low.gas) }) := by
  obtain ⟨z, path, stopped, clean, hq⟩ := h low pre
  exact ⟨z, hq, runFrame_of_reaches (path.withStateGas below spill baseline fun _ => clean)
    stopped within⟩

/-! ## Triples over such steps -/

/-- A triple whose frames keep an invariant with such opcodes is a triple over such steps. -/
theorem Hoare.toExact {P Q R : Evm fork Nat → Prop} (h : Hoare fork P Q)
    -- The invariant holds of each frame of the precondition.
    (start : ∀ evm, P evm → R evm)
    -- Each step keeps it.
    (keeps : ∀ evm after, Step fork evm after → R evm → R after)
    -- A running frame of the invariant has an opcode that charges only execution gas.
    (exact : ∀ evm, R evm → evm.running = true → MeterExactAt evm) :
    -- The triple holds over the steps from frames whose opcodes charge only execution gas.
    Triple (ExactStep fork) P Q := by
  intro evm hp
  obtain ⟨after, reach, hq⟩ := h evm hp
  refine ⟨after, ?_, hq⟩
  have held := start evm hp
  clear hp hq
  induction reach with
  | refl => exact .refl _
  | step hs _ ih => exact .step ⟨hs, exact _ held hs.running⟩ (ih (keeps _ _ hs held))

/-- Every opcode position of `code` holds an opcode that charges only execution gas, or no opcode.

It reads the byte of each opcode position, whatever the fork. -/
def MeterExactCode (code : ByteArray) : Bool :=
  (opcodePositions code).all fun pc => (Op.decode (byteAtOrZero code pc)).all meterExactOp

/-- A code whose opcodes charge only execution gas holds only opcodes monotone in gas. -/
theorem gasMonoCode_of_meterExactCode {code : ByteArray} (h : MeterExactCode code = true) :
    GasMonoCode code = true := by
  refine List.all_eq_true.mpr fun pc mem => ?_
  have hpc := List.all_eq_true.mp h pc mem
  cases hd : Op.decode (byteAtOrZero code pc) with
  | none => rfl
  | some op =>
    rw [hd, Option.all_some] at hpc
    rw [Option.all_some]
    exact (Bool.and_eq_true _ _ ▸ hpc).1

/-- A triple from frames of a code whose opcodes charge only execution gas is over such steps.

Each frame of the precondition has the jump destinations of its code.

When such a frame runs, its counter is at an opcode position or past the end of the code. -/
theorem Hoare.toExact_of_code {P Q : Evm fork Nat → Prop} (h : Hoare fork P Q)
    -- A frame of the precondition has code whose opcodes charge only execution gas.
    (ready : ∀ evm, P evm → MeterExactCode evm.code = true ∧
      -- It has the jump destinations of its code.
      evm.validJumpDestinations = validJumpDestinations evm.code ∧
      -- A running frame is at an opcode position or past the end.
      AtOpcode evm) :
    -- The triple holds over the steps from frames whose opcodes charge only execution gas.
    Triple (ExactStep fork) P Q := by
  -- Such code has no TXPARAM, so a frame at an opcode position reads no state gas pool.
  have unread : ∀ evm : Evm fork Nat, MeterExactCode evm.code = true → AtOpcode evm →
      PoolUnread evm := by
    intro evm checked boundary running txparam
    rcases boundary running with past | mem
    · rw [EthLib.Base.byteAtOrZero_of_size_le past] at txparam
      exact absurd txparam (by decide)
    · have hpc := List.all_eq_true.mp checked _ mem
      rw [txparam] at hpc
      exact absurd hpc (by decide)
  -- The code passes the scan of the state gas meter, so such a frame is ready for it.
  refine h.toExact (R := fun evm => MeterExactCode evm.code = true ∧ MeterReady evm)
    (fun evm hp => ⟨(ready evm hp).1, supportedCode_of_gasMonoCode
      (gasMonoCode_of_meterExactCode (ready evm hp).1), (ready evm hp).2.1, (ready evm hp).2.2,
      unread evm (ready evm hp).1 (ready evm hp).2.2⟩)
    (fun _ _ hs held => ?_) fun evm held running => ?_
  -- A step keeps the code, and the scan of the state gas meter keeps the rest.
  · exact ⟨by rw [hs.keepsCode.1]; exact held.1, (step_meterReady hs held.2).1⟩
  · obtain ⟨checked, -, -, boundary, -⟩ := held
    intro inside op decoded
    have mem := (boundary running).resolve_left (by omega)
    have decodedAt : Op.ofByte fork (byteAtOrZero evm.code evm.pc) = some op := by
      simpa only [byteAtOrZero, dite_eq_left inside] using decoded
    have hpc := List.all_eq_true.mp checked _ mem
    rwa [(Option.filter_eq_some_iff.mp decodedAt).1, Option.all_some] at hpc

end EthLib.Execution.Evm.Logic
