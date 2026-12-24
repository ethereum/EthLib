module

public import EthLib.Execution.Proofs.Evm.Logic.LessGas

/-!
# Proofs: runs with less gas under the state gas meter

A frame related below a richer one, as one with less gas or reservoir, steps alike or fails.

A charge of state gas past the reservoir draws on the gas left ([EIP-8037][eip8037]).

EIP-8037 states it in Transaction-level gas accounting (reservoir model).

A run that reverts fails too.

GAS pushes the gas left, and a call or a creation sends a message, so no fact here covers them.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.Evm

/-- Replace only the gas meter of a frame. -/
private def setMeter {fork : Fork} {M : Type} (evm : Evm fork M) (g : M) : Evm fork M :=
  { evm with gas := g }

/-- The gas left of `low`, with the state gas drawn from it, is `extraGas` below that of `hi`.

Its reservoir is no larger, and it may have drawn at most `extraReservoir` more state gas. -/
def StateGasDom (extraGas extraReservoir : Nat) (low hi : StateGasMeter) : Prop :=
  -- The reservoir of the lower meter is at most that of the higher one.
  low.reservoir ≤ hi.reservoir ∧
  -- The lower meter has drawn at least as much state gas from its gas left.
  hi.spill ≤ low.spill ∧
  -- The gas left plus the state gas drawn from it differs by exactly `extraGas`.
  hi.gasHeld = low.gasHeld + extraGas ∧
  -- The gas left and the reservoir together differ by exactly `extraGas + extraReservoir`.
  hi.gasLeft + hi.reservoir = low.gasLeft + low.reservoir + (extraGas + extraReservoir)

/-- Two frames that differ only in their meters, which are related as above. -/
def StateGasRelated {fork : Fork} (extraGas extraReservoir : Nat)
    (low hi : Evm fork StateGasMeter) : Prop :=
  -- Every field other than the meter agrees.
  hi = { low with gas := hi.gas } ∧
  -- The meters are related.
  StateGasDom extraGas extraReservoir low.gas hi.gas

/-- The next opcode, if any, is not GAS, TXPARAM, APPROVE, nor one that sends a message. -/
def StateGasAllowed {fork : Fork} (evm : Evm fork StateGasMeter) : Prop :=
  ∀ (h : evm.pc < evm.code.size) (op : Op),
    Op.ofByte fork (evm.code.get evm.pc h) = some op →
    op ≠ .gas ∧ op ≠ .txparam ∧ op ≠ .approve ∧
      (instruction (Meter := StateGasMeter) fork op).isSome = true

/-- A running frame such that the step of every frame related below it, by these amounts, fails. -/
def StateGasStuck {fork : Fork} (extraGas extraReservoir : Nat)
    (evm : Evm fork StateGasMeter) : Prop :=
  evm.running = true ∧
    ∀ low, StateGasRelated extraGas extraReservoir low evm → StepFails (step fork low)

section Laws

variable {fork : Fork} {M : Type} [GasMeter M]

private def Preserves (R : M → M → Prop) (charge : M → Nat → Except EvmError M) : Prop :=
  ∀ (n : Nat) {a b c : M}, R a b → charge a n = .ok c → ∃ d, charge b n = .ok d ∧ R c d

private structure MeterDomLaws (R : M → M → Prop) : Prop where
  charge : Preserves R GasMeter.charge
  state : Preserves R GasMeter.chargeState
  refill : ∀ {a b}, R a b → ∀ n, R (GasMeter.refill a n) (GasMeter.refill b n)
  gas : ∀ {a b}, R a b → GasMeter.gasLeft a ≤ GasMeter.gasLeft b

variable {R : M → M → Prop}

private def DomRel (R : M → M → Prop) (low hi : Evm fork M) : Prop :=
  hi = setMeter low hi.gas ∧ R low.gas hi.gas

-- The higher run matches each lower result but an error, or a halt with an error and no output.
private def DomSim (R : M → M → Prop) (a b : Except EvmError (Evm fork M)) : Prop :=
  ∀ x, a = .ok x → (x.running = false → x.error = none ∨ x.output ≠ .empty) →
    ∃ y, b = .ok y ∧ DomRel R x y

section
omit [GasMeter M]

private theorem doneSim {a b : Evm fork M} (same : b = setMeter a b.gas) (rel : R a.gas b.gas) :
    DomSim R (.ok a) (.ok b) := by
  rintro _ h _
  cases h
  exact ⟨_, rfl, same, rel⟩

private theorem failSim {e : EvmError} {b : Except EvmError (Evm fork M)} :
    DomSim R (.error e) b := by
  intro x h
  cases h

-- Meter-independent reads give the same input to the two continuations.
private theorem bindSame {α : Type} {x : Except EvmError α} {u v : α → Except EvmError (Evm fork M)}
    (rest : ∀ a, DomSim R (u a) (v a)) : DomSim R (x >>= u) (x >>= v) := by
  cases x with
  | error => exact failSim
  | ok a => exact rest a

-- Charges instead pass related meters to the continuations.
private theorem bindCharge {op : M → Nat → Except EvmError M} (law : Preserves R op)
    {a b : M} {n : Nat} {u v : M → Except EvmError (Evm fork M)} (rel : R a b)
    (rest : ∀ x y, R x y → DomSim R (u x) (v y)) :
    DomSim R (op a n >>= u) (op b n >>= v) := by
  cases h : op a n with
  | error => exact failSim
  | ok x =>
    obtain ⟨y, hy, hr⟩ := law n rel h
    rw [hy]
    exact rest x y hr

end

private theorem keepReadsSim {a b : Evm fork M} {x y : Except EvmError (Evm fork M)}
    (h : DomSim R x y) :
    DomSim R (keepReads a id x) (keepReads b id y) := by
  intro c hc clean
  cases x with
  | error e =>
    simp only [keepReads] at hc
    split at hc
    · cases hc
    · cases hc
      rcases clean rfl with h | h
      · cases h
      · exact absurd rfl h
  | ok x =>
    obtain ⟨z, hz, rel⟩ := h c hc clean
    exact ⟨z, by rw [hz]; rfl, rel⟩

private def RunKeeps (R : M → M → Prop) (run : Evm fork M → Except EvmError (Evm fork M)) : Prop :=
  ∀ (a : Evm fork M) (b : M), R a.gas b → DomSim R (run a) (run (setMeter a b))

-- A refill for a slot gives related meters, and changes nothing else that depends on the meter.
private theorem refillSlotSim (laws : MeterDomLaws R) {e : Evm fork M} {b : M} (h : R e.gas b)
    (address : Address) (key : Bytes32) (n : Nat) :
    ∃ g, refillSlotStateGas (setMeter e b) address key n =
        setMeter (refillSlotStateGas e address key n) g ∧
      R (refillSlotStateGas e address key n).gas g := by
  unfold refillSlotStateGas
  simp only [setMeter]
  cases e.message.txEnv.frame with
  | none => exact ⟨GasMeter.refill b n, rfl, laws.refill h n⟩
  | some view =>
    by_cases zero : (e.substate.frame.refillSlot address key view.index n).2 = 0
    · simp only [zero, ↓reduceIte]
      exact ⟨b, rfl, h⟩
    · simp only [zero, ↓reduceIte]
      exact ⟨_, rfl, laws.refill h _⟩

-- A charge of gas passes related frames to the continuations.
private theorem chargeGasSim (laws : MeterDomLaws R) {e : Evm fork M} {b : M} (h : R e.gas b)
    (n : Nat) {u v : Evm fork M → Except EvmError (Evm fork M)}
    (rest : ∀ x g, R x.gas g → DomSim R (u x) (v (setMeter x g))) :
    DomSim R (chargeGas e n >>= u) (chargeGas (setMeter e b) n >>= v) := by
  simp only [chargeGas, bind_assoc, pure_bind]
  exact bindCharge laws.charge h fun i j hr => rest _ _ hr

-- A refill for a slot, then a charge of gas, passes related frames to the continuations.
private theorem refillChargeSim (laws : MeterDomLaws R) {e : Evm fork M} {b : M} (h : R e.gas b)
    (address : Address) (key : Bytes32) (n cost : Nat)
    {u v : Evm fork M → Except EvmError (Evm fork M)}
    (rest : ∀ x g, R x.gas g → DomSim R (u x) (v (setMeter x g))) :
    DomSim R (chargeGas (refillSlotStateGas e address key n) cost >>= u)
      (chargeGas (refillSlotStateGas (setMeter e b) address key n) cost >>= v) := by
  obtain ⟨g, refilled, hg⟩ := refillSlotSim laws h address key n
  rw [refilled]
  exact chargeGasSim laws hg cost rest

-- A charge of state gas for a slot passes related frames to the continuations.
private theorem chargeSlotSim (laws : MeterDomLaws R) {e : Evm fork M} {b : M} (h : R e.gas b)
    (address : Address) (key : Bytes32) (n : Nat)
    {u v : Evm fork M → Except EvmError (Evm fork M)}
    (rest : ∀ x g, R x.gas g → DomSim R (u x) (v (setMeter x g))) :
    DomSim R (chargeSlotStateGas e address key n >>= u)
      (chargeSlotStateGas (setMeter e b) address key n >>= v) := by
  simp only [chargeSlotStateGas, chargeStateGas, bind_assoc, pure_bind]
  refine bindCharge laws.state h fun i j hr => ?_
  simp only [setMeter]
  cases e.message.txEnv.frame with
  | none => exact rest _ _ hr
  | some view =>
    by_cases zero : n = 0
    · simp only [zero, ↓reduceIte, pure_bind]
      exact rest _ _ hr
    · simp only [zero, ↓reduceIte, pure_bind]
      exact rest _ _ hr


variable {op : Op} {run : Evm fork M → Except EvmError (Evm fork M)}

private theorem binarySafe (laws : MeterDomLaws R) (n : Nat) (fn : U256 → U256 → U256) :
    RunKeeps (fork := fork) R (binaryOp n fn) := by
  intro a b h
  simp only [binaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  apply bindSame; intro x
  apply bindSame; intro y
  apply bindCharge laws.charge h; intro i j hr
  apply bindSame; intro s
  exact doneSim rfl hr

private theorem unarySafe (laws : MeterDomLaws R) (n : Nat) (fn : U256 → U256) :
    RunKeeps (fork := fork) R (unaryOp n fn) := by
  intro a b h
  simp only [unaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  apply bindSame; intro x
  apply bindCharge laws.charge h; intro i j hr
  apply bindSame; intro s
  exact doneSim rfl hr

private theorem ternarySafe (laws : MeterDomLaws R) (n : Nat) (fn : U256 → U256 → U256 → U256) :
    RunKeeps (fork := fork) R (ternaryOp n fn) := by
  intro a b h
  simp only [ternaryOp, popWord, chargeGas, pushWord, bind_assoc, pure_bind, setMeter]
  iterate 3 (apply bindSame; intro x)
  apply bindCharge laws.charge h; intro i j hr
  apply bindSame; intro s
  exact doneSim rfl hr

private theorem stackSafe (laws : MeterDomLaws R) (ho : stackOnlyStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> first | cases ho | (simp only [stackOnlyStep] at ho; split at ho <;> cases ho)
  all_goals first | apply binarySafe laws | apply unarySafe laws | apply ternarySafe laws | skip
  all_goals
    intro a b h
    simp only [expStep, keccak256Step, popStep, pushN, dupN, swapN, dupnStep, swapnStep,
      exchangeStep, popWord, chargeGasAndMemory, chargeGas, pushWord, bind_assoc, pure_bind,
      setMeter]
    repeat (apply bindSame; intro x)
    apply bindCharge laws.charge h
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
      · apply bindSame; intro s; exact doneSim rfl hr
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
    | apply bindSame; intro s; exact doneSim rfl hr

private theorem controlSafe (laws : MeterDomLaws R) (hg : op ≠ .gas)
    (ho : controlFlowStep op = some run) :
    RunKeeps R run := by
  cases op <;> cases ho
  · exact fun _ _ hr => doneSim rfl hr
  case gas.refl => exact absurd rfl hg
  all_goals
    intro a b h
    simp only [jumpStep, jumpiStep, jumpdestStep, readFrame, popWord, chargeGas, pushWord,
      bind_assoc, pure_bind, setMeter]
    repeat (apply bindSame; intro x)
    apply bindCharge laws.charge h
    intro i j hr
    repeat' split
    all_goals first
      | exact failSim
      | exact doneSim rfl hr
      | apply bindSame; intro s; exact doneSim rfl hr

private theorem memorySafe (laws : MeterDomLaws R) (ho : memoryDataStep op = some run) :
    RunKeeps R run := by
  cases op <;> cases ho
  all_goals
    intro a b h
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, readFrame, calldataloadStep,
      copyToMemory, returndatacopyStep, popWord, pushWord, chargeGasAndMemory, chargeGas,
      bind_assoc, pure_bind, setMeter]
    repeat (apply bindSame; intro x)
    apply bindCharge laws.charge h
    intro i j hr
    first
    | exact doneSim rfl hr
    | apply bindSame; intro s; exact doneSim rfl hr
    | split <;> first | exact failSim | exact doneSim rfl hr

private theorem returnSafe (laws : MeterDomLaws R) (ho : returnOpStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> first | cases ho | (simp only [returnOpStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    simp only [returnStep, revertStep, haltWithOutput, popWord, chargeGasAndMemory, chargeGas,
      bind_assoc, pure_bind, setMeter]
    iterate 2 (apply bindSame; intro x)
    apply bindCharge laws.charge h
    intro i j hr
    exact doneSim rfl hr

private theorem envSafe (laws : MeterDomLaws R) (ho : environmentStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> first | cases ho | (simp only [environmentStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    simp only [blockhashStep, blobhashStep, readNumber, readFrame, popWord, chargeGas,
      pushWord, bind_assoc, pure_bind, setMeter]
    try split
    all_goals
      try apply bindSame; intro x
      apply bindCharge laws.charge h
      intro i j hr
      first | exact failSim | apply bindSame; intro s; exact doneSim rfl hr

private theorem transientSafe (laws : MeterDomLaws R)
    (ho : transientStorageStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> first
    | cases ho
    | simp only [transientStorageStep] at ho; split at ho <;> cases ho
  all_goals
    intro a b h
    simp only [tloadStep, tstoreStep, vouchStep, popWord, chargeGas, pushWord, bind_assoc,
      pure_bind, setMeter]
    repeat (apply bindSame; intro x)
    apply bindCharge laws.charge h
    intro i j hr
    first
    | apply bindSame; intro s; exact doneSim rfl hr
    | split <;> first | exact failSim | exact doneSim rfl hr

private theorem accountSafe (laws : MeterDomLaws R) (ho : accountStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> first | cases ho | (simp only [accountStep] at ho; split at ho <;> cases ho)
  all_goals
    intro a b h
    by_cases hf : Fork.berlin ≤ fork
    all_goals
      simp only [balanceStep, readFrame, extcodesizeStep, extcodecopyStep, extcodehashStep,
        popWord, pushWord, accessAddress, hf, ite_true, ite_false, recordAccountRead,
        chargeGasAndMemory, chargeGas, bind_assoc, pure_bind, setMeter]
      repeat (apply bindSame; intro x)
      apply bindCharge laws.charge h
      intro i j hr
      repeat (apply bindSame; intro s)
      exact doneSim rfl hr

private theorem loadSafe (laws : MeterDomLaws R) : RunKeeps (fork := fork) R sloadStep := by
  intro a b h
  by_cases hf : Fork.berlin ≤ fork
  all_goals
    simp only [sloadStep, popWord, pushWord, accessStorageKey, hf, ite_true,
      ite_false, recordStorageRead, chargeGas, bind_assoc, pure_bind, setMeter]
    apply bindSame; intro x
    apply bindCharge laws.charge h; intro i j hr
    apply bindSame; intro s
    exact doneSim rfl hr

omit [GasMeter M] in
private theorem topicsSim (n : Nat) (a : Evm fork M) (b : M)
    {u v : List Bytes32 × Evm fork M → Except EvmError (Evm fork M)}
    (rest : ∀ ts (c : Evm fork M), c.gas = a.gas → DomSim R (u (ts, c)) (v (ts, setMeter c b))) :
    DomSim R (popTopics a n >>= u) (popTopics (setMeter a b) n >>= v) := by
  induction n generalizing a u v with
  | zero => exact rest [] a rfl
  | succ n ih =>
    simp only [popTopics, popWord, setMeter, bind_assoc, pure_bind]
    apply bindSame; intro x
    apply ih
    intro ts c hc
    exact rest _ c hc

private theorem logSafe (laws : MeterDomLaws R) (ho : logOpStep op = some run) :
    RunKeeps R run := by
  cases op <;> cases ho
  intro a b h
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, bind_assoc, pure_bind, setMeter]
  iterate 2 (apply bindSame; intro x)
  apply topicsSim
  intro ts c hc
  dsimp only [setMeter]
  have rel : R c.gas b := hc.symm ▸ h
  apply bindCharge laws.charge rel
  intro i j hr
  split <;> first | exact failSim | exact doneSim rfl hr

private theorem storeSafe (laws : MeterDomLaws R) : RunKeeps (fork := fork) R sstoreStep := by
  intro a b h
  have le := laws.gas h
  by_cases hf : Fork.berlin ≤ fork
  all_goals
    simp only [sstoreStep, popWord, accessStorageKey, hf, ite_true, ite_false,
      recordStorageRead, bind_assoc, pure_bind, setMeter]
    split
    · exact failSim
    iterate 2 (apply bindSame; intro x)
    split
    · exact failSim
    rename_i low
    -- The lower meter has no more gas left, so the higher one passes the same guard.
    rw [ite_eq_right (fun high => low ⟨high.1, Nat.le_trans le high.2⟩)]
    apply keepReadsSim
    refine refillChargeSim laws ?_ _ _ _ _ fun x g hx => ?_
    · exact h
    refine chargeSlotSim laws hx _ _ _ fun y g' hy => ?_
    simp only [setMeter]
    by_cases static : y.message.isStatic = true
    · simp only [static, ↓reduceIte]
      exact failSim
    · simp only [static, Bool.false_eq_true, ↓reduceIte]
      apply bindSame
      intro s
      exact doneSim rfl hy

private theorem destructSafe (laws : MeterDomLaws R) (ho : selfdestructOpStep fork op = some run) :
    RunKeeps R run := by
  cases op <;> cases ho
  intro a b h
  have le := laws.gas h
  by_cases hf : Fork.berlin ≤ fork
  all_goals
    simp only [selfdestructStep, popWord, accessAddress, hf, ite_true, ite_false, checkGas,
      recordAccountRead, chargeGas, chargeStateGas, bind_assoc, pure_bind, setMeter]
    split
    · exact failSim
    apply bindSame; intro x
    split
    · exact failSim
    rename_i low
    -- The lower meter has no more gas left, so the higher one passes the same guard.
    have guard : ∀ n, ¬(fork ≥ .glamsterdam ∧ GasMeter.gasLeft a.gas < n) →
        ¬(fork ≥ .glamsterdam ∧ GasMeter.gasLeft b < n) :=
      fun _ no high => no ⟨high.1, Nat.lt_of_le_of_lt le high.2⟩
    rw [ite_eq_right (guard _ low)]
    simp only [pure_bind]
    apply keepReadsSim
    apply bindCharge laws.charge h
    intro i j hr
    apply bindCharge laws.state hr
    intro g p hs
    simp only [finishSelfdestruct]
    split
    · exact failSim
    apply bindSame; intro s
    exact doneSim rfl hs

-- Each instruction of a frame transaction but TXPARAM and APPROVE reads no meter but to charge.
private theorem frameSafe (laws : MeterDomLaws R) (ht : op ≠ .txparam) (ha : op ≠ .approve)
    (ho : frameStep fork op = some run) : RunKeeps R run := by
  unfold frameStep at ho
  split at ho
  · split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho
    · exact absurd rfl ha
    · exact absurd rfl ht
    all_goals
      intro a b h
      simp only [framedataloadStep, frameCopy, frameparamStep, hasclaimStep, popWord, pushWord,
        chargeGasAndMemory, chargeGas, bind_assoc, pure_bind, setMeter]
      repeat (apply bindSame; intro x)
      apply bindCharge laws.charge h
      intro i j hr
      repeat (apply bindSame; intro s)
      exact doneSim rfl hr
  · cases ho

-- SETSELFDELEGATE reads no meter but to charge.
private theorem selfdelegateSafe (laws : MeterDomLaws R)
    (ho : setselfdelegateOpStep fork op = some run) : RunKeeps R run := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at ho
  subst ho
  intro a b h
  simp only [setselfdelegateStep, popWord, chargeGas, bind_assoc, pure_bind, setMeter]
  split
  · exact failSim
  apply bindSame; intro x
  apply bindCharge laws.charge h; intro i j hr
  apply bindSame; intro code
  split
  · exact failSim
  split
  · exact failSim
  apply bindCharge laws.charge hr; intro k l hk
  exact doneSim rfl hk

private theorem instrSafe (laws : MeterDomLaws R) (ho : instruction fork op = some run)
    (a : Evm fork M) (b : M)
    (h : R a.gas b) (hg : op ≠ .gas) (ht : op ≠ .txparam) (ha : op ≠ .approve) :
    DomSim R (run a) (run (setMeter a b)) := by
  apply instruction_cases ho
  · exact fun e => stackSafe laws e a b h
  · exact fun e => controlSafe laws hg e a b h
  · exact fun e => memorySafe laws e a b h
  · exact fun e => returnSafe laws e a b h
  · exact fun e => envSafe laws e a b h
  · exact fun e => accountSafe laws e a b h
  · intro e
    cases op <;> cases e
    · exact loadSafe laws a b h
    · exact storeSafe laws a b h
  · exact fun e => transientSafe laws e a b h
  · exact fun e => logSafe laws e a b h
  · exact fun e => destructSafe laws e a b h
  · exact fun e => frameSafe laws ht ha e a b h
  · exact fun e => selfdelegateSafe laws e a b h

omit [GasMeter M] in
private theorem nextSim {x y : Except EvmError (Evm fork M)} (h : DomSim R x y) :
    ((∃ e, StepResult.next <$> x = .error e) ∨
      ∃ b, StepResult.next <$> x = .ok (.next b) ∧ b.running = false ∧ b.error ≠ none ∧
        b.output = .empty) ∨
    ∃ c d, (StepResult.next <$> x) = .ok (.next c) ∧
      (StepResult.next <$> y) = .ok (.next d) ∧ DomRel R c d := by
  cases x with
  | error => exact .inl (.inl ⟨_, rfl⟩)
  | ok a =>
    by_cases ok : a.running = false → a.error = none ∨ a.output ≠ .empty
    · obtain ⟨d, rfl, rel⟩ := h a rfl ok
      exact .inr ⟨a, d, rfl, rfl, rel⟩
    · exact .inl (.inr ⟨a, rfl, Classical.byContradiction fun ne => ok fun hf => (ne hf).elim,
        fun he => ok fun _ => .inl he, Classical.byContradiction fun ho => ok fun _ => .inr ho⟩)

end Laws

-- A charge of execution gas keeps the relation of meters.
private theorem stateGasDom_charge (extraGas extraReservoir : Nat) :
    Preserves (StateGasDom extraGas extraReservoir) StateGasMeter.charge := by
  intro n a b c rel hc
  rcases rel with ⟨res, spill, held, tot⟩
  simp only [StateGasMeter.gasHeld] at held
  unfold StateGasMeter.charge at hc ⊢
  split at hc
  · cases hc
  cases hc
  split
  · omega
  refine ⟨_, rfl, res, spill, ?_, ?_⟩ <;> simp only [StateGasMeter.gasHeld] <;> omega

private theorem stateGasDom_chargeState (extraGas extraReservoir : Nat) :
    Preserves (StateGasDom extraGas extraReservoir) StateGasMeter.chargeState := by
  intro n a b c rel hc
  rcases rel with ⟨res, spill, held, tot⟩
  simp only [StateGasMeter.gasHeld] at held
  simp only [StateGasMeter.chargeState] at hc ⊢
  split at hc <;> try split at hc
  all_goals cases hc
  all_goals split <;> try split
  all_goals first
    | solve | omega
    | refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [StateGasMeter.gasHeld] <;> omega

private theorem stateGasDom_refill (extraGas extraReservoir : Nat) {a b : StateGasMeter}
    (h : StateGasDom extraGas extraReservoir a b) (n : Nat) :
    StateGasDom extraGas extraReservoir (a.refill n) (b.refill n) := by
  rcases h with ⟨res, spill, held, tot⟩
  simp only [StateGasMeter.gasHeld] at held
  simp only [StateGasDom, StateGasMeter.refill, StateGasMeter.gasHeld]
  omega

-- The relation keeps under the three charges, and the lower meter has no more gas left.
private theorem stateGasDom_laws (extraGas extraReservoir : Nat) :
    MeterDomLaws (StateGasDom extraGas extraReservoir) where
  charge := stateGasDom_charge extraGas extraReservoir
  state := stateGasDom_chargeState extraGas extraReservoir
  refill := stateGasDom_refill extraGas extraReservoir
  gas h := by
    rcases h with ⟨_, spill, held, _⟩
    simp only [GasMeter.gasLeft, StateGasMeter.gasHeld] at held ⊢
    omega

/-- A step from a frame that runs neither GAS nor a message fails, or keeps the relation. -/
theorem StateGasRelated.stepFails_or_step {fork : Fork} {extraGas extraReservoir : Nat}
    {low hi : Evm fork StateGasMeter}
    -- The two frames are related.
    (rel : StateGasRelated extraGas extraReservoir low hi)
    -- The next opcode of `low` is neither GAS nor an instruction that sends a message.
    (allowed : StateGasAllowed low) :
    -- Either the step of `low` fails, or both frames step to related frames.
    StepFails (step fork low) ∨
    ∃ b1 b2, step fork low = .ok (.next b1) ∧ step fork hi = .ok (.next b2) ∧
      StateGasRelated extraGas extraReservoir b1 b2 := by
  obtain ⟨eq, hr⟩ := rel
  rw [eq]
  simp only [step, stepWith, id_eq]
  split
  · rename_i pc
    cases dec : Op.ofByte fork (low.code.get low.pc pc) with
    | none => exact .inl (.inl ⟨_, rfl⟩)
    | some op =>
      obtain ⟨hg, ht, ha, has⟩ := allowed pc op dec
      dsimp only
      -- A pure context fails on an opcode that it does not admit.
      by_cases impure : (low.message.txEnv.pure && !op.pureAdmitted) = true
      · simp only [impure, ↓reduceIte]
        exact .inl (.inl ⟨_, rfl⟩)
      simp only [impure, Bool.false_eq_true, ↓reduceIte]
      cases ho : instruction (Meter := StateGasMeter) fork op with
      | some run =>
        exact nextSim
          (instrSafe (stateGasDom_laws extraGas extraReservoir) ho low hi.gas hr hg ht ha)
      | none => rw [ho] at has; cases has
  · exact .inr ⟨_, _, rfl, rfl, rfl, hr⟩

/-- A path of allowed steps from the higher frame is matched by a lower run that does not fail.

The run reaches a frame related to the end of the path, and the loop runs it to the same frame. -/
theorem StateGasRelated.reaches_low {fork : Fork} {bound extraGas extraReservoir : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    {hi z low s : Evm fork StateGasMeter}
    -- The higher frame reaches `z` by steps that run neither GAS nor a message.
    (path : Reaches (fun a b => Step fork a b ∧ StateGasAllowed a) hi z)
    -- The frame `low` is related to the higher frame.
    (rel : StateGasRelated extraGas extraReservoir low hi)
    -- The gas that `low` holds is at most the bound of the loop.
    (w : GasMeter.gasHeld low.gas ≤ bound)
    -- The loop runs `low` to the frame `s`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild low w = .ok s)
    -- The frame `s` has no error, or it has an output.
    (clean : s.error = none ∨ s.output ≠ .empty) :
    -- A frame `m` related to `z` runs to `s` too.
    ∃ (m : Evm fork StateGasMeter) (wm : GasMeter.gasHeld m.gas ≤ bound),
      StateGasRelated extraGas extraReservoir m z ∧
      runFrame (step fork) (step_decreases fork) bound runChild m wm = .ok s := by
  induction path generalizing low with
  | refl => exact ⟨low, w, rel, run⟩
  | @step x y z first _ ih =>
    have go : low.running = true := (congrArg Evm.running rel.1).symm.trans first.1.running
    have allowed : StateGasAllowed low := by
      have h := first.2
      rw [rel.1] at h
      exact h
    obtain ⟨c, d, nx, ny, cd⟩ :=
      (rel.stepFails_or_step allowed).resolve_left fun fails =>
        let failed := failed_of_stepFails go fails run
        clean.elim failed.1 fun o => o failed.2
    have eq : d = y := Step.deterministic (.next first.1.running ny) first.1
    subst d
    have edge : Step fork low c := .next go nx
    exact ih cd (Nat.le_trans edge.gasHeld_le w) ((edge.runFrame_eq w).symm.trans run)

/-- If allowed steps halt with `Q` or get stuck, a poorer clean run ends beside a halt of `Q`.

The run ends at a frame related to a stopped frame of `Q`. -/
theorem StateGasRelated.low_of_halts_or_stuck {fork : Fork} {bound extraGas extraReservoir : Nat}
    {runChild : MessageRunner fork StateGasMeter bound}
    {Pre Q : Evm fork StateGasMeter → Prop} {low hi s : Evm fork StateGasMeter}
    -- From `Pre`, allowed steps reach a stopped frame of `Q`, or a stuck frame.
    (triple : Triple (fun a b => Step fork a b ∧ StateGasAllowed a) Pre fun z =>
      (z.running = false ∧ Q z) ∨ StateGasStuck extraGas extraReservoir z)
    -- The higher frame meets `Pre`.
    (pre : Pre hi)
    -- The frame `low` is related to the higher frame.
    (rel : StateGasRelated extraGas extraReservoir low hi)
    -- The gas that `low` holds is at most the bound of the loop.
    (w : GasMeter.gasHeld low.gas ≤ bound)
    -- The loop runs `low` to the frame `s`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild low w = .ok s)
    -- The frame `s` has no error, or it has an output.
    (clean : s.error = none ∨ s.output ≠ .empty) :
    -- The frame `s` is related to a stopped frame `z` of `Q`.
    ∃ z, StateGasRelated extraGas extraReservoir s z ∧ z.running = false ∧ Q z := by
  obtain ⟨z, path, hz⟩ := triple hi pre
  obtain ⟨m, wm, mr, ms⟩ := rel.reaches_low path w run clean
  have same : m.running = z.running := (congrArg Evm.running mr.1).symm
  rcases hz with ⟨stop, q⟩ | ⟨go, stuck⟩
  · have eq : m = s :=
      Except.ok.inj ((runFrame_of_running_eq_false (same.trans stop)).symm.trans ms)
    subst m
    exact ⟨z, mr, stop, q⟩
  · have failed := failed_of_stepFails (same.trans go) (stuck m mr) ms
    exact absurd failed.2 (clean.elim (fun e => absurd e failed.1) id)

end EthLib.Execution.Evm.Logic
