module

public import EthLib.Execution.Proofs.Evm.Logic.Triple

/-!
# Proofs: gas monotonicity and stuck-state exclusion for the EIP-8037 state gas meter

Under EIP-8037, a state-gas charge spills into execution gas when the reservoir is too small.

A spill-absorption dominance relation on the state gas meter holds across non-child instructions.

It excludes `GAS` and carries reachability and stuck-state exclusion to lower-funded runs.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.Evm

/-- Replace only the gas meter of a frame. -/
private def setMeter {fork : Fork} {M : Type} (evm : Evm fork M) (g : M) : Evm fork M :=
  { evm with gas := g }

/-- Two-dimensional spill-absorption dominance on the EIP-8037 state gas meter.

The lower meter has at most as much gas and reservoir, at least as much spill, and fixed gaps. -/
def StateGasDom (k r : Nat) (low hi : StateGasMeter) : Prop :=
  -- Execution gas is monotone.
  low.gasLeft ≤ hi.gasLeft ∧
  -- Reservoir gas is monotone.
  low.reservoir ≤ hi.reservoir ∧
  -- Higher funding never increases spill.
  hi.spill ≤ low.spill ∧
  -- Gas plus spill differs by exactly `k`.
  hi.gasLeft + hi.spill = low.gasLeft + low.spill + k ∧
  -- Total execution gas plus reservoir differs by exactly `k + r`.
  hi.gasLeft + hi.reservoir = low.gasLeft + low.reservoir + (k + r) ∧
  -- When no extra reservoir is added, accounting metadata agrees.
  (r = 0 →
    hi.baseline = low.baseline ∧ hi.committed = low.committed ∧ hi.grant = low.grant)

/-- Two `StateGasMeter` frames agree on every field except gas, which satisfies `StateGasDom`. -/
def StateGasRelated {fork : Fork} (k r : Nat) (low hi : Evm fork StateGasMeter) : Prop :=
  hi = { low with gas := hi.gas } ∧ StateGasDom k r low.gas hi.gas

/-- A step result under `StateGasMeter` fails: an error or a stopped frame with an error. -/
def StateGasStepFails {fork : Fork}
    (res : Except EvmError (StepResult fork StateGasMeter)) : Prop :=
  (∃ e, res = .error e) ∨
  ∃ b, res = .ok (.next b) ∧ b.running = false ∧ b.error ≠ none

/-- A frame whose next decoded opcode is a non-child instruction other than `GAS`. -/
def StateGasAllowed {fork : Fork} (evm : Evm fork StateGasMeter) : Prop :=
  ∀ (h : evm.pc < evm.code.size) (op : Op),
    Op.ofByte fork (evm.code.get evm.pc h) = some op →
    op ≠ .gas ∧ (instruction (Meter := StateGasMeter) fork op).isSome = true

section Laws

variable {f : Fork} {M : Type} [GasMeter M]

private def Pres {M : Type} (R : M → M → Prop) (charge : M → Nat → Except EvmError M) : Prop :=
  ∀ (n : Nat) {a b c : M}, R a b → charge a n = .ok c → ∃ d, charge b n = .ok d ∧ R c d

private structure MeterDomLaws {M : Type} [GasMeter M] (R : M → M → Prop) : Prop where
  charge : Pres R GasMeter.charge
  state : Pres R GasMeter.chargeState
  refill : ∀ {a b}, R a b → ∀ n, R (GasMeter.refill a n) (GasMeter.refill b n)
  gas : ∀ {a b}, R a b → GasMeter.gasLeft a ≤ GasMeter.gasLeft b

variable {R : M → M → Prop}

private def Rel {f : Fork} {M : Type} (R : M → M → Prop) (low hi : Evm f M) : Prop :=
  hi = setMeter low hi.gas ∧ R low.gas hi.gas

-- Only a stopped successor with an error can be discarded after a successful bind.
private def Sim (R : M → M → Prop) (a b : Except EvmError (Evm f M)) : Prop :=
  ∀ x, a = .ok x → (x.running = false → x.error = none) → ∃ y, b = .ok y ∧ Rel R x y

section
omit [GasMeter M]

private theorem doneSim {a b : Evm f M} (same : b = setMeter a b.gas) (rel : R a.gas b.gas) :
    Sim R (.ok a) (.ok b) := by
  rintro _ h _
  cases h
  exact ⟨_, rfl, same, rel⟩

private theorem failSim {e : EvmError} {b : Except EvmError (Evm f M)} : Sim R (.error e) b := by
  intro x h
  cases h

-- Meter-independent reads give the same input to the two continuations.
private theorem common {α : Type} {x : Except EvmError α} {u v : α → Except EvmError (Evm f M)}
    (rest : ∀ a, Sim R (u a) (v a)) : Sim R (x >>= u) (x >>= v) := by
  cases x with
  | error => exact failSim
  | ok a => exact rest a

-- Charges instead pass related meters to the continuations.
private theorem pay {op : M → Nat → Except EvmError M} (law : Pres R op)
    {a b : M} {n : Nat} {u v : M → Except EvmError (Evm f M)} (rel : R a b)
    (rest : ∀ x y, R x y → Sim R (u x) (v y)) :
    Sim R (op a n >>= u) (op b n >>= v) := by
  cases h : op a n with
  | error => exact failSim
  | ok x =>
    obtain ⟨y, hy, hr⟩ := law n rel h
    rw [hy]
    exact rest x y hr

end

private theorem kept {a b : Evm f M} {x y : Except EvmError (Evm f M)} (h : Sim R x y) :
    Sim R (keepReads a id x) (keepReads b id y) := by
  intro c hc clean
  cases x with
  | error e =>
    simp only [keepReads] at hc
    split at hc
    · cases hc
    · cases hc
      cases clean rfl
  | ok x =>
    obtain ⟨z, hz, rel⟩ := h c hc clean
    exact ⟨z, by rw [hz]; rfl, rel⟩

private def Safe (R : M → M → Prop) (run : Evm f M → Except EvmError (Evm f M)) : Prop :=
  ∀ (a : Evm f M) (b : M), R a.gas b → Sim R (run a) (run (setMeter a b))


variable {op : Op} {run : Evm f M → Except EvmError (Evm f M)}

private theorem bin (L : MeterDomLaws R) (n : Nat) (fn : U256 → U256 → U256) :
    Safe (f := f) R (binaryOp n fn) := by
  intro a b h
  simp only [binaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  apply common; intro x
  apply common; intro y
  apply pay L.charge h; intro i j hr
  apply common; intro s
  exact doneSim rfl hr

private theorem unary (L : MeterDomLaws R) (n : Nat) (fn : U256 → U256) :
    Safe (f := f) R (unaryOp n fn) := by
  intro a b h
  simp only [unaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  apply common; intro x
  apply pay L.charge h; intro i j hr
  apply common; intro s
  exact doneSim rfl hr

private theorem ternary (L : MeterDomLaws R) (n : Nat) (fn : U256 → U256 → U256 → U256) :
    Safe (f := f) R (ternaryOp n fn) := by
  intro a b h
  simp only [ternaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  iterate 3 (apply common; intro x)
  apply pay L.charge h; intro i j hr
  apply common; intro s
  exact doneSim rfl hr

private theorem stackSafe (L : MeterDomLaws R) (ho : stackOnlyStep f op = some run) :
    Safe R run := by
  cases op <;> first | cases ho | (simp only [stackOnlyStep] at ho; split at ho <;> cases ho)
  all_goals first | apply bin L | apply unary L | apply ternary L | skip
  all_goals
    intro a b h
    simp only [expStep, keccak256Step, popStep, pushN, dupN, swapN, dupnStep, swapnStep,
      exchangeStep, popWord, chargeGasAndMemory, chargeGas, pushWord, bind_assoc, pure_bind,
      setMeter]
    repeat (apply common; intro x)
    apply pay L.charge h
    intro i j hr
  case' dup.refl n => cases a.stack.val[n.val]?
  case swap.refl n =>
    generalize a.stack = s
    rcases s with ⟨_ | ⟨top, rest⟩, hs⟩
    · exact failSim
    · dsimp only
      cases rest[n.val]? <;> first | exact failSim | exact doneSim rfl hr
  case dupn.isTrue.refl =>
    cases decodeSingle (immediateByte a.code a.pc)
    · exact failSim
    · rename_i n
      dsimp only
      cases a.stack.val[n - 1]?
      · exact failSim
      · apply common; intro s; exact doneSim rfl hr
  case swapn.isTrue.refl =>
    cases decodeSingle (immediateByte a.code a.pc)
    · exact failSim
    · rename_i n
      dsimp only
      cases exchangeItems a.stack 0 n <;> first | exact failSim | exact doneSim rfl hr
  case exchange.isTrue.refl =>
    cases decodePair (immediateByte a.code a.pc) with
    | none => exact failSim
    | some pair =>
      dsimp only
      cases exchangeItems a.stack pair.1 pair.2 <;> first | exact failSim | exact doneSim rfl hr
  all_goals first
    | exact failSim
    | exact doneSim rfl hr
    | apply common; intro s; exact doneSim rfl hr

private theorem controlSafe (L : MeterDomLaws R) (hg : op ≠ .gas)
    (ho : controlFlowStep op = some run) :
    Safe R run := by
  cases op <;> cases ho
  · exact fun _ _ hr => doneSim rfl hr
  case gas.refl => exact absurd rfl hg
  all_goals
    intro a b h
    simp only [jumpStep, jumpiStep, jumpdestStep, readFrame, popWord, chargeGas, pushWord,
      bind_assoc, pure_bind, setMeter]
    repeat (apply common; intro x)
    apply pay L.charge h
    intro i j hr
    repeat' split
    all_goals first
      | exact failSim
      | exact doneSim rfl hr
      | apply common; intro s; exact doneSim rfl hr

private theorem memorySafe (L : MeterDomLaws R) (ho : memoryDataStep op = some run) :
    Safe R run := by
  cases op <;> cases ho
  all_goals
    intro a b h
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, readFrame, calldataloadStep,
      copyToMemory, returndatacopyStep, popWord, pushWord, chargeGasAndMemory, chargeGas,
      bind_assoc, pure_bind, setMeter]
    repeat (apply common; intro x)
    apply pay L.charge h
    intro i j hr
    first
    | exact doneSim rfl hr
    | apply common; intro s; exact doneSim rfl hr
    | split <;> first | exact failSim | exact doneSim rfl hr

private theorem returnSafe (L : MeterDomLaws R) (ho : returnOpStep f op = some run) :
    Safe R run := by
  cases op <;> first | cases ho | (simp only [returnOpStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    simp only [returnStep, revertStep, haltWithOutput, popWord, chargeGasAndMemory, chargeGas,
      bind_assoc, pure_bind, setMeter]
    iterate 2 (apply common; intro x)
    apply pay L.charge h
    intro i j hr
    exact doneSim rfl hr

private theorem envSafe (L : MeterDomLaws R) (ho : environmentStep f op = some run) :
    Safe R run := by
  cases op <;> first | cases ho | (simp only [environmentStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    simp only [blockhashStep, blobhashStep, readNumber, readFrame, popWord, chargeGas,
      pushWord, bind_assoc, pure_bind, setMeter]
    try split
    all_goals
      try apply common; intro x
      apply pay L.charge h
      intro i j hr
      first | exact failSim | apply common; intro s; exact doneSim rfl hr

private theorem transientSafe (L : MeterDomLaws R) (ho : transientStorageStep f op = some run) :
    Safe R run := by
  cases op <;> first
    | cases ho
    | simp only [transientStorageStep] at ho; split at ho <;> cases ho
  all_goals
    intro a b h
    simp only [tloadStep, tstoreStep, popWord, chargeGas, pushWord, bind_assoc, pure_bind,
      setMeter]
    repeat (apply common; intro x)
    apply pay L.charge h
    intro i j hr
    first
    | apply common; intro s; exact doneSim rfl hr
    | split <;> first | exact failSim | exact doneSim rfl hr

private theorem accountSafe (L : MeterDomLaws R) (ho : accountStep f op = some run) :
    Safe R run := by
  cases op <;> first | cases ho | (simp only [accountStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    by_cases hf : Fork.berlin ≤ f
    all_goals
      simp only [balanceStep, readFrame, extcodesizeStep, extcodecopyStep, extcodehashStep,
        popWord, pushWord, accessAddress, hf, ite_true, ite_false, recordAccountRead,
        chargeGasAndMemory, chargeGas, bind_assoc, pure_bind, setMeter]
      repeat (apply common; intro x)
      apply pay L.charge h
      intro i j hr
      repeat (apply common; intro s)
      exact doneSim rfl hr

private theorem loadSafe (L : MeterDomLaws R) : Safe (f := f) R sloadStep := by
  intro a b h
  by_cases hf : Fork.berlin ≤ f
  all_goals
    simp only [sloadStep, popWord, pushWord, accessStorageKey, hf, ite_true,
      ite_false, recordStorageRead, chargeGas, bind_assoc, pure_bind, setMeter]
    apply common; intro x
    apply pay L.charge h; intro i j hr
    apply common; intro s
    exact doneSim rfl hr

omit [GasMeter M] in
private theorem topics (n : Nat) (a : Evm f M) (b : M)
    {u v : List Bytes32 × Evm f M → Except EvmError (Evm f M)}
    (rest : ∀ ts (c : Evm f M), c.gas = a.gas → Sim R (u (ts, c)) (v (ts, setMeter c b))) :
    Sim R (popTopics a n >>= u) (popTopics (setMeter a b) n >>= v) := by
  induction n generalizing a u v with
  | zero => exact rest [] a rfl
  | succ n ih =>
    simp only [popTopics, popWord, setMeter, bind_assoc, pure_bind]
    apply common; intro x
    apply ih
    intro ts c hc
    exact rest _ c hc

private theorem logSafe (L : MeterDomLaws R) (ho : logOpStep op = some run) : Safe R run := by
  cases op <;> cases ho
  intro a b h
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, bind_assoc, pure_bind, setMeter]
  iterate 2 (apply common; intro x)
  apply topics
  intro ts c hc
  dsimp only [setMeter]
  have rel : R c.gas b := hc.symm ▸ h
  apply pay L.charge rel
  intro i j hr
  split <;> first | exact failSim | exact doneSim rfl hr

private theorem storeSafe (L : MeterDomLaws R) : Safe (f := f) R sstoreStep := by
  intro a b h
  have le := L.gas h
  by_cases hf : Fork.berlin ≤ f
  all_goals
    simp only [sstoreStep, popWord, accessStorageKey, hf, ite_true, ite_false,
      recordStorageRead, refillStateGas, chargeGas, chargeStateGas, bind_assoc, pure_bind,
      setMeter]
    split
    · exact failSim
    iterate 2 (apply common; intro x)
    split
    · exact failSim
    rename_i low
    rw [ite_eq_right (fun high => low ⟨high.1, Nat.le_trans le high.2⟩)]
    apply kept
    apply pay L.charge (L.refill h _)
    intro i j hr
    apply pay L.state hr
    intro g p hs
    split
    · exact failSim
    apply common
    intro s
    exact doneSim rfl hs

private theorem destructSafe (L : MeterDomLaws R) (ho : selfdestructOpStep f op = some run) :
    Safe R run := by
  cases op <;> cases ho
  intro a b h
  have le := L.gas h
  by_cases hf : Fork.berlin ≤ f
  all_goals
    simp only [selfdestructStep, popWord, accessAddress, hf, ite_true, ite_false, checkGas,
      recordAccountRead, chargeGas, chargeStateGas, bind_assoc, pure_bind, setMeter]
    split
    · exact failSim
    apply common; intro x
    split
    · exact failSim
    rename_i low
    have guard : ∀ n, ¬(f ≥ .glamsterdam ∧ GasMeter.gasLeft a.gas < n) →
        ¬(f ≥ .glamsterdam ∧ GasMeter.gasLeft b < n) :=
      fun _ no high => no ⟨high.1, Nat.lt_of_le_of_lt le high.2⟩
    rw [ite_eq_right (guard _ low)]
    simp only [pure_bind]
    apply kept
    apply pay L.charge h
    intro i j hr
    apply pay L.state hr
    intro g p hs
    simp only [finishSelfdestruct]
    split
    · exact failSim
    apply common; intro s
    exact doneSim rfl hs

private theorem instrSafe (L : MeterDomLaws R) (ho : instruction f op = some run)
    (a : Evm f M) (b : M)
    (h : R a.gas b) (hg : op ≠ .gas) :
    Sim R (run a) (run (setMeter a b)) := by
  apply instruction_cases ho
  · exact fun e => stackSafe L e a b h
  · exact fun e => controlSafe L hg e a b h
  · exact fun e => memorySafe L e a b h
  · exact fun e => returnSafe L e a b h
  · exact fun e => envSafe L e a b h
  · exact fun e => accountSafe L e a b h
  · intro e
    cases op <;> cases e
    · exact loadSafe L a b h
    · exact storeSafe L a b h
  · exact fun e => transientSafe L e a b h
  · exact fun e => logSafe L e a b h
  · exact fun e => destructSafe L e a b h

omit [GasMeter M] in
private theorem nextSim {x y : Except EvmError (Evm f M)} (h : Sim R x y) :
    ((∃ e, StepResult.next <$> x = .error e) ∨
      ∃ b, StepResult.next <$> x = .ok (.next b) ∧ b.running = false ∧ b.error ≠ none) ∨
    ∃ c d, (StepResult.next <$> x) = .ok (.next c) ∧
      (StepResult.next <$> y) = .ok (.next d) ∧ Rel R c d := by
  cases x with
  | error => exact .inl (.inl ⟨_, rfl⟩)
  | ok a =>
    by_cases ok : a.running = false → a.error = none
    · obtain ⟨d, rfl, rel⟩ := h a rfl ok
      exact .inr ⟨a, d, rfl, rfl, rel⟩
    · exact .inl (.inr ⟨a, rfl, Classical.byContradiction fun ne => ok fun hf => (ne hf).elim,
        fun he => ok fun _ => he⟩)

end Laws

-- `StateGasDom k r` satisfies the three meter preservation laws and execution-gas monotonicity.
private theorem stateGasDom_charge (k r : Nat) :
    Pres (StateGasDom k r) StateGasMeter.charge := by
  intro n a b c rel hc
  rcases rel with ⟨gl, res, spill, held, tot, extra⟩
  unfold StateGasMeter.charge at hc ⊢
  split at hc
  · cases hc
  cases hc
  split
  · omega
  exact ⟨_, rfl, by dsimp; omega, res, spill, by dsimp; omega, by dsimp; omega, extra⟩

private theorem stateGasDom_chargeState (k r : Nat) :
    Pres (StateGasDom k r) StateGasMeter.chargeState := by
  intro n a b c rel hc
  rcases rel with ⟨gl, res, spill, held, tot, extra⟩
  simp only [StateGasMeter.chargeState] at hc ⊢
  split at hc <;> try split at hc
  all_goals cases hc
  all_goals split <;> try split
  all_goals first
    | solve | omega
    | refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, extra⟩ <;> dsimp <;> omega

private theorem stateGasDom_refill (k r : Nat) {a b : StateGasMeter} (h : StateGasDom k r a b)
    (n : Nat) : StateGasDom k r (a.refill n) (b.refill n) := by
  rcases h with ⟨gl, res, spill, held, tot, extra⟩
  simp only [StateGasDom, StateGasMeter.refill]
  exact ⟨by omega, by omega, by omega, by omega, by omega, extra⟩

private theorem stateGasDom_laws (k r : Nat) : MeterDomLaws (StateGasDom k r) where
  charge := stateGasDom_charge k r
  state := stateGasDom_chargeState k r
  refill := stateGasDom_refill k r
  gas h := h.1

/-- Every non-child, non-`GAS` step either fails on the lower frame or preserves dominance. -/
theorem step_stateGasMono {fork : Fork} {k r : Nat} {low hi : Evm fork StateGasMeter}
    -- The two frames are related by `StateGasDom k r`.
    (rel : StateGasRelated k r low hi)
    -- The next opcode of `low` is a non-child instruction other than `GAS`.
    (ok : StateGasAllowed low) :
    -- Either `low` fails, or both frames step to related frames.
    StateGasStepFails (step fork low) ∨
    ∃ b₁ b₂, step fork low = .ok (.next b₁) ∧ step fork hi = .ok (.next b₂) ∧
      StateGasRelated k r b₁ b₂ := by
  obtain ⟨eq, hr⟩ := rel
  rw [eq]
  simp only [step, stepWith, id_eq]
  split
  · rename_i pc
    cases dec : Op.ofByte fork (low.code.get low.pc pc) with
    | none => exact .inl (.inl ⟨_, rfl⟩)
    | some op =>
      obtain ⟨hg, has⟩ := ok pc op dec
      dsimp only
      cases ho : instruction (Meter := StateGasMeter) fork op with
      | some run => exact nextSim (instrSafe (stateGasDom_laws k r) ho low hi.gas hr hg)
      | none => rw [ho] at has; cases has
  · exact .inr ⟨_, _, rfl, rfl, rfl, hr⟩

-- Helper: a halted frame ends at itself under `runFrame`.
private theorem runFrame_halted {fork : Fork} {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {a s : Evm fork StateGasMeter}
    (w : GasMeter.gasHeld a.gas ≤ bound)
    (run : runFrame (step fork) (step_decreases fork) bound runChild a w = .ok s)
    (halt : a.running = false) : a = s := by
  rw [runFrame_of_running_eq_false halt] at run
  exact Except.ok.inj run

-- Helper: a running frame whose `runFrame` ends cleanly cannot fail on its next step.
private theorem not_stateGasStepFails_of_runFrame {fork : Fork} {bound : Nat}
    {runChild : MessageRunner fork StateGasMeter bound} {a s : Evm fork StateGasMeter}
    (w : GasMeter.gasHeld a.gas ≤ bound)
    (run : runFrame (step fork) (step_decreases fork) bound runChild a w = .ok s)
    (go : a.running = true) (clean : s.error = none) :
    ¬StateGasStepFails (step fork a) := by
  rintro (⟨e, he⟩ | ⟨b, nx, halt, err⟩)
  · cases ha : e.aborts with
    | false =>
      rw [runFrame_of_step_eq_error go he ha] at run
      cases run
      cases clean
    | true =>
      rw [runFrame_of_step_eq_abort go he ha] at run
      cases run
  · have edge : Step fork a b := .next go nx
    have nextRun : runFrame (step fork) (step_decreases fork) bound runChild b
        (Nat.le_trans edge.gasHeld_le w) = .ok s :=
      (edge.runFrame_eq w).symm.trans run
    exact err ((runFrame_halted _ nextRun halt).symm ▸ clean)

/-- A multi-step allowed path from a higher frame is shadowed by a dominated clean run. -/
theorem reaches_of_stateGasDom {fork : Fork} {bound k r : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    {hi z low s : Evm fork StateGasMeter}
    -- The higher frame reaches `z` via allowed steps.
    (path : Reaches (fun a b => Step fork a b ∧ StateGasAllowed a) hi z)
    -- `low` is dominated by `hi`.
    (rel : StateGasRelated k r low hi)
    -- `low` fits within the fuel bound.
    (w : GasMeter.gasHeld low.gas ≤ bound)
    -- `low` runs to `s`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild low w = .ok s)
    -- `s` ends without error.
    (clean : s.error = none) :
    -- Some intermediate frame `m` dominated by `z` continues cleanly to `s`.
    ∃ (m : Evm fork StateGasMeter) (wm : GasMeter.gasHeld m.gas ≤ bound),
      StateGasRelated k r m z ∧
      runFrame (step fork) (step_decreases fork) bound runChild m wm = .ok s := by
  induction path generalizing low with
  | refl => exact ⟨low, w, rel, run⟩
  | @step x y z first _ ih =>
    have go : low.running = true := (congrArg Evm.running rel.1).symm.trans first.1.running
    have safe : StateGasAllowed low := by
      have h := first.2
      rw [rel.1] at h
      exact h
    obtain ⟨c, d, nx, ny, cd⟩ :=
      (step_stateGasMono rel safe).resolve_left (not_stateGasStepFails_of_runFrame w run go clean)
    have eq : d = y := Step.deterministic (.next first.1.running ny) first.1
    subst d
    have edge : Step fork low c := .next go nx
    exact ih cd (Nat.le_trans edge.gasHeld_le w) ((edge.runFrame_eq w).symm.trans run)

/-- Stuck-state exclusion for the EIP-8037 state gas meter.

If a higher frame reaches a halted postcondition or a stuck state, any clean lower run halts too.

Its final frame is dominated by a halted frame meeting the postcondition. -/
theorem low_of_halts_or_stuck_stateGas {fork : Fork} {bound k r : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    {Pre Q : Evm fork StateGasMeter → Prop} {low hi s : Evm fork StateGasMeter}
    -- The triple reaches a halted `Q`-state or a state stuck for every dominated frame.
    (triple : Triple (fun a b => Step fork a b ∧ StateGasAllowed a) Pre fun z =>
      (z.running = false ∧ Q z) ∨
      (z.running = true ∧ ∀ a, StateGasRelated k r a z → StateGasStepFails (step fork a)))
    -- The precondition holds on `hi`.
    (hp : Pre hi)
    -- `low` is dominated by `hi`.
    (rel : StateGasRelated k r low hi)
    -- `low` fits within the fuel bound.
    (w : GasMeter.gasHeld low.gas ≤ bound)
    -- `low` runs to `s`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild low w = .ok s)
    -- `s` ends without error.
    (clean : s.error = none) :
    -- `s` has stopped and is dominated by a halted frame `z` satisfying `Q`.
    s.running = false ∧ ∃ z, StateGasRelated k r s z ∧ z.running = false ∧ Q z := by
  obtain ⟨z, path, hz⟩ := triple hi hp
  obtain ⟨m, wm, mr, ms⟩ := reaches_of_stateGasDom path rel w run clean
  have same : m.running = z.running := (congrArg Evm.running mr.1).symm
  rcases hz with ⟨stop, q⟩ | ⟨go, stuck⟩
  · have hm := same.trans stop
    have eq := runFrame_halted wm ms hm
    subst m
    exact ⟨hm, z, mr, stop, q⟩
  · exact False.elim (not_stateGasStepFails_of_runFrame wm ms (same.trans go) clean (stuck m mr))

end EthLib.Execution.Evm.Logic
