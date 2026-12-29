module

public import EthLib.Execution.Proofs.Evm.Call.ChildGas
public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Rpc.Trace
import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Gas.StateGas
import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Evm.Machine.Frame
import EthLib.Execution.Proofs.Evm.OpTables.Covers
import EthLib.Execution.Proofs.Evm.Step
import EthLib.Execution.Proofs.Transactions.Observe
import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: the gas of the entries of the opcode trace

Take two consecutive entries at one depth, the first a completed step, no call or creation.

The gas falls by its cost and, from Glamsterdam, by the change of the spill of state gas.

Sources: from Glamsterdam, the [reservoir model][reservoir] and [SSTORE][sstore] of EIP-8037.

[reservoir]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
[sstore]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

/-- The mnemonics of the steps that can start a message. -/
private abbrev messageOps : List String :=
  ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"]

section StateGas

variable {fork : Fork}

/-- A step that completes, and is no call or creation, costs the gas held that it takes.

The gas held counts the state gas paid from the gas left, so moves of state gas keep it. -/
theorem stepCost_next {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter} {op : Op}
    (hop : stepOp evm = some op)
    (plain : op ∉ [.call, .callcode, .delegatecall, .staticcall, .create, .create2])
    (ok : stepError (.ok (.next after) : Except EvmError (StepResult fork Meter)) = none) :
    stepCost evm (.ok (.next after)) = GasMeter.gasHeld evm.gas - GasMeter.gasHeld after.gas := by
  simp only [stepCost, ok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hop]
  split <;> simp_all

/-- Two frames with the same substate find a slot equally cold. -/
private theorem accessStorageKey_fst_of_substate {Meter : Type} [GasMeter Meter]
    {a b : Evm fork Meter} (h : a.substate = b.substate) (address : Address) (key : Bytes32) :
    (accessStorageKey a address key).1 = (accessStorageKey b address key).1 := by
  unfold accessStorageKey
  split <;> simp [h]

/-- Two frames with the same substate find an address equally cold. -/
private theorem accessAddress_fst_of_substate {Meter : Type} [GasMeter Meter]
    {a b : Evm fork Meter} (h : a.substate = b.substate) (address : Address) :
    (accessAddress a address).1 = (accessAddress b address).1 := by
  unfold accessAddress
  split <;> simp [h]

/-- With the meter of Glamsterdam, an SSTORE that completes lowers the gas held by its price. -/
theorem gasHeld_sstoreStep
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The gas held falls by the price for the slot, as the frame finds it, and the new value.
    GasMeter.gasHeld after.gas + sstoreCost fork
        (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
        (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
        (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 =
      GasMeter.gasHeld evm.gas := by
  -- Charged or refilled, from the reservoir or spilled, a new slot's state gas keeps the gas held.
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  obtain ⟨rfl, s1, -, -⟩ := popWord_of_stack stack h1
  obtain ⟨rfl, -, -, -⟩ := popWord_of_stack s1 h2
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have g2 : e2.gas = evm.gas := (gas_popWord h2).trans (gas_popWord h1)
  -- A halt sets an error, so the write ran to its end.
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at ok
  obtain ⟨m4, hm4, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h4
  obtain ⟨m5, hm5, h5'⟩ := Base.bind_ok_iff.mp h5
  cases h5'
  have hc : (accessStorageKey e2 evm.message.currentTarget (U256.toBeBytes key)).1 =
      (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 :=
    accessStorageKey_fst_of_substate c2.substate _ _
  simp only [refillStateGas, recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message,
    hc] at hm4
  simp only at hm5
  simp only [advance]
  -- The refill, then the charge of the price, then the charge of state gas.
  change StateGasMeter.charge (StateGasMeter.refill evm.gas _) _ = .ok m4 at hm4
  change StateGasMeter.chargeState m4 _ = .ok m5 at hm5
  obtain ⟨_, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm4
  have b5 := StateGasMeter.budget_chargeState hm5
  have br := StateGasMeter.budget_refill evm.gas
    (sstoreStateRefill fork (evm.state.getStorageOriginal evm.message.currentTarget key.toBeBytes)
      (evm.state.getStorage evm.message.currentTarget key.toBeBytes) new)
  simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at b5 br ⊢
  omega

/-- With the meter of Glamsterdam, the cost of an SSTORE that completes is its price. -/
theorem stepCost_sstore
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The cost is the price alone, without the state gas that the write charges or refills.
    stepCost evm (.ok (.next after)) = sstoreCost fork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
      (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 := by
  have held := gasHeld_sstoreStep stack h ok
  rw [stepCost_next op (by simp) (by simp [stepError, ok])]
  omega

/-- From Glamsterdam, the cost of an SSTORE that sets a new slot is the access and 10000. -/
theorem stepCost_sstore_fill
    -- The fork is Glamsterdam or later.
    (glamsterdam : fork ≥ .glamsterdam)
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none)
    -- The slot held 0 at the start of the transaction.
    (original : evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The slot holds 0 now.
    (current : evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The new value is not 0.
    (set : new ≠ 0) :
    -- The cost is the access of EIP-8038, 2100 when cold and 100 when warm, plus the write, 10000.
    stepCost evm (.ok (.next after)) =
      (if (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 = .cold then
        GasCosts.COLD_STORAGE_ACCESS else GasCosts.WARM_ACCESS) + GasCosts.STORAGE_WRITE := by
  -- The state gas of the new slot does not count, even when it spills into the gas left.
  have writes : (0 : U256) = 0 ∧ (0 : U256) ≠ new := ⟨rfl, Ne.symm set⟩
  rw [stepCost_sstore stack op h ok, sstoreCost_eq, ite_eq_left glamsterdam, original, current,
    ite_eq_left writes]

/-- From Glamsterdam, the cost of a warm SSTORE that clears a slot new in the transaction is 100. -/
theorem stepCost_sstore_refill
    -- The fork is Glamsterdam or later.
    (glamsterdam : fork ≥ .glamsterdam)
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none)
    -- The slot held 0 at the start of the transaction.
    (original : evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The slot does not hold 0 now.
    (current : evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ≠ 0)
    -- The new value is 0.
    (cleared : new = 0)
    -- The access to the slot is warm, as the earlier write that set it makes it in a run.
    (warm : (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 = .warm) :
    -- The cost is the warm access, 100, without the state gas that the write refills.
    stepCost evm (.ok (.next after)) = GasCosts.WARM_ACCESS := by
  have dirty :
      ¬((0 : U256) = evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ∧
        evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ≠ 0) :=
    fun same => current same.1.symm
  rw [stepCost_sstore stack op h ok, sstoreCost_eq, ite_eq_left glamsterdam, original, cleared,
    warm, ite_eq_right dirty]
  rfl

/-- With the meter of Glamsterdam, a completed SELFDESTRUCT lowers the gas held by its price. -/
theorem gasHeld_selfdestructStep
    -- Take the frames before and after, the word of the beneficiary and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {word : U256} {rest : List U256}
    -- The stack starts with the word of the beneficiary.
    (stack : evm.stack.val = word :: rest)
    -- The SELFDESTRUCT completes with the frame `after`.
    (h : selfdestructStep fork evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The gas held falls by the price for the beneficiary, as the frame finds it.
    GasMeter.gasHeld after.gas + selfdestructCost fork
        (accessAddress evm (toAddressMasked word)).1
        (selfdestructCreatesAccount fork evm.state evm.message.currentTarget
          (toAddressMasked word)) =
      GasMeter.gasHeld evm.gas := by
  -- The state gas of a new account for the beneficiary keeps the gas held, even when it spills.
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨rfl, -, -, -⟩ := popWord_of_stack stack h1
  have c1 := popWord_sameContext h1
  have g1 : e1.gas = evm.gas := gas_popWord h1
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  -- A halt sets an error, so the instruction ran to its end.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at ok
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  obtain ⟨m2, hm2, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h2
  obtain ⟨m3, hm3, h3'⟩ := Base.bind_ok_iff.mp h3
  cases h3'
  have hc : (accessAddress e1 (toAddressMasked word)).1 =
      (accessAddress evm (toAddressMasked word)).1 :=
    accessAddress_fst_of_substate c1.substate _
  -- The record of the read leaves the accounts that decide a new account as they were.
  have hca : selfdestructCreatesAccount fork
      (recordAccountRead (accessAddress e1 (toAddressMasked word)).2 (toAddressMasked word)).state
      (recordAccountRead (accessAddress e1 (toAddressMasked word)).2
        (toAddressMasked word)).message.currentTarget (toAddressMasked word) =
      selfdestructCreatesAccount fork evm.state evm.message.currentTarget
        (toAddressMasked word) := by
    obtain ⟨_, ha⟩ := accessAddress_snd e1 (toAddressMasked word)
    rw [ha, ← c1.state, ← c1.message]
    rfl
  have hg : (recordAccountRead (accessAddress e1 (toAddressMasked word)).2
      (toAddressMasked word)).gas = evm.gas := by
    simp only [recordAccountRead, gas_accessAddress, g1]
  rw [hca, hg, hc] at hm2
  simp only at hm3
  simp only
  -- The charge of the price, then the charge of state gas.
  change StateGasMeter.charge evm.gas _ = .ok m2 at hm2
  change StateGasMeter.chargeState m2 _ = .ok m3 at hm3
  obtain ⟨_, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm2
  have b3 := StateGasMeter.budget_chargeState hm3
  simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at b3 ⊢
  omega

/-- With the meter of Glamsterdam, the cost of a SELFDESTRUCT that completes is its price. -/
theorem stepCost_selfdestruct
    -- Take the frames before and after, the word of the beneficiary and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {word : U256} {rest : List U256}
    -- The stack starts with the word of the beneficiary.
    (stack : evm.stack.val = word :: rest)
    -- The step of the frame `evm` runs SELFDESTRUCT.
    (op : stepOp evm = some .selfdestruct)
    -- The SELFDESTRUCT completes with the frame `after`.
    (h : selfdestructStep fork evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The cost is the price alone, without the state gas of a new account for the beneficiary.
    stepCost evm (.ok (.next after)) = selfdestructCost fork
      (accessAddress evm (toAddressMasked word)).1
      (selfdestructCreatesAccount fork evm.state evm.message.currentTarget
        (toAddressMasked word)) := by
  have held := gasHeld_selfdestructStep stack h ok
  rw [stepCost_next op (by simp) (by simp [stepError, ok])]
  omega


end StateGas

section Logger

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- An opcode with a call or a creation has the mnemonic of a message. -/
private theorem message_name {op : Op} {f : Evm fork Meter → _}
    (h : messageInstruction fork op = some f) : opMnemonic fork op ∈ messageOps := by
  cases op <;> simp [messageInstruction, callInstruction, callInstructionFor,
    createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, opMnemonic, messageOps] at h ⊢

/-- A step that succeeds runs a call or a creation, or an instruction that gives the next frame. -/
private theorem step_ok_cases {v : Evm fork Meter} {r : StepResult fork Meter}
    (hs : step fork v = .ok r) :
    (v.code.size ≠ 0 ∧ mnemonicOf fork (stepByte v) (stepOp v) ∈ messageOps) ∨
    ∃ op f w, stepOp v = some op ∧ instruction fork op = some f ∧
      f v = .ok w ∧ r = .next w := by
  unfold Evm.step Evm.stepWith at hs
  dsimp (config := { zeta := false }) only [id] at hs
  split at hs
  · rename_i hpc
    dsimp only at hs
    cases hop : Op.ofByte fork (v.code[v.pc]) <;> simp only [hop] at hs
    · cases hs
    rename_i op
    cases hf : instruction (Meter := Meter) fork op <;> simp only [hf] at hs
    · cases hm : messageInstruction (Meter := Meter) fork op <;> simp only [hm] at hs
      · cases hs
      exact .inl ⟨by omega, by simp [stepOp, hpc, hop, mnemonicOf, message_name hm]⟩
    · rename_i f
      obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
      exact .inr ⟨op, f, w, by simp [stepOp, hpc, hop], hf, hr, h.symm⟩
  · rename_i hpc
    obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
    exact .inr ⟨.stop, stopStep, w, by simp [stepOp, hpc], rfl, hr, h.symm⟩

/-- The entry `x` logs the step of the running frame `v` to its successor `w`. -/
private def LoggedStep (x : StructLog) (v w : Evm fork Meter) : Prop :=
  v.running = true ∧ step fork v = .ok (.next w) ∧
  x.gas = GasMeter.gasLeft v.gas ∧ x.gasCost = stepCost v (.ok (.next w)) ∧
  stepError (.ok (.next w) : Except EvmError (StepResult fork Meter)) = none ∧
  x.op = mnemonicOf fork (stepByte v) (stepOp v)

/-- A logged step that is no call or creation runs an instruction and costs the gas it takes. -/
private theorem LoggedStep.plain [LawfulGasMeter Meter] {x : StructLog} {v w : Evm fork Meter}
    (logged : LoggedStep x v w) (plain : x.op ∉ messageOps) :
    x.gasCost = GasMeter.gasHeld v.gas - GasMeter.gasHeld w.gas ∧
      GasMeter.gasHeld w.gas ≤ GasMeter.gasHeld v.gas ∧
      ∃ op f, stepOp v = some op ∧ instruction fork op = some f ∧ f v = .ok w := by
  obtain ⟨run, hs, -, cost, err, name⟩ := logged
  rw [name] at plain
  rcases step_ok_cases hs with ⟨-, bad⟩ | ⟨op, f, w', hop, hf, hr, he⟩
  · contradiction
  cases he
  have outside : op ∉ [.call, .callcode, .delegatecall, .staticcall, .create, .create2] := by
    rw [hop] at plain
    intro mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mnemonicOf, opMnemonic, messageOps] at plain
  exact ⟨cost.trans (stepCost_next hop outside err),
    gasHeld_le_of_measure_lt (step_decreases fork run hs), op, f, hop, hf, hr⟩

/-- The logger state paired with the list of every event of the run. -/
private abbrev PairState (fork : Fork) (Meter : Type) := Tracer × List (RunEvent fork Meter)

/-- Record an event in the logger and at the end of the list. -/
private def recordBoth (cfg : TraceConfig) (e : RunEvent fork Meter) (s : PairState fork Meter) :
    PairState fork Meter := (Tracer.observe cfg e s.1, s.2 ++ [e])

/-- The recorded steps of frames with code, which the logger turns into entries. -/
private def loggedSteps (s : PairState fork Meter) := s.2.filter (fun e => countSteps e 0 == 1)

/-- Each two consecutive plain entries at one depth log consecutive steps of one frame. -/
private def Linked (logs : Array StructLog) (l : List (RunEvent fork Meter)) : Prop :=
  ∀ i x y, logs[i]? = some x → logs[i+1]? = some y → x.depth = y.depth →
    x.error = none → x.op ∉ messageOps → ∃ v w z,
      l[i]? = some (.step v (.ok (.next w))) ∧ l[i+1]? = some (.step w z) ∧
      LoggedStep x v w ∧ w.running = true ∧ y.gas = GasMeter.gasLeft w.gas

/-- More events after the logged ones keep the links. -/
private theorem Linked.append {logs : Array StructLog} {l : List (RunEvent fork Meter)}
    (h : Linked logs l) (tail : List (RunEvent fork Meter)) : Linked logs (l ++ tail) := by
  intro i x y hx hy hd he hp
  obtain ⟨v, w, z, hv, hw, hr⟩ := h i x y hx hy hd he hp
  exact ⟨v, w, z, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose).trans hv,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).choose).trans hw, hr⟩

/-- Until the log fills, its length counts the logged steps.

If its last entry has no error and is no call or creation, that entry must satisfy `p`.

Once the log fills, only the pairs already in the log matter. -/
private def Ready (cfg : TraceConfig) (s : PairState fork Meter) (p : Nat → StructLog → Prop) :
    Prop :=
  Linked s.1.logs (loggedSteps s) ∧ ((cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size) ∨
    s.1.logs.size = (loggedSteps s).length ∧ ∀ i x, i + 1 = s.1.logs.size →
      s.1.logs[i]? = some x → x.error = none → x.op ∉ messageOps → p i x)

/-- A deeper entry can precede a resumed caller.

At equal depth the last plain step must have produced this very frame. -/
private def Pending (s : PairState fork Meter) (v : Evm fork Meter) (i : Nat)
    (x : StructLog) : Prop :=
  v.message.depth + 1 < x.depth ∨ (x.depth = v.message.depth + 1 ∧ v.code.size ≠ 0 ∧
    ∃ u, (loggedSteps s)[i]? = some (.step u (.ok (.next v))) ∧ LoggedStep x u v)

/-- A weaker condition on the last entry keeps the log ready. -/
private theorem Ready.weaken {cfg : TraceConfig} {s : PairState fork Meter}
    {p q : Nat → StructLog → Prop} (h : Ready cfg s p) (imp : ∀ i x, p i x → q i x) :
    Ready cfg s q :=
  ⟨h.1, h.2.imp id fun g => ⟨g.1, fun i x a b c d => imp i x (g.2 i x a b c d)⟩⟩

/-- A step of a frame with code, with room in the log, adds one entry with its fields. -/
private theorem record_fields (cfg : TraceConfig) (s : PairState fork Meter)
    (v : Evm fork Meter) (r : Except EvmError (StepResult fork Meter))
    (nonempty : v.code.size ≠ 0) (space : ¬(cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size)) :
    ∃ x, (recordBoth cfg (.step v r) s).1.logs = s.1.logs.push x ∧
      x.gas = GasMeter.gasLeft v.gas ∧ x.gasCost = stepCost v r ∧
      x.depth = v.message.depth + 1 ∧ x.error = stepError r ∧
      x.op = mnemonicOf fork (stepByte v) (stepOp v) := by
  simp only [recordBoth, Tracer.observe, Tracer.record, nonempty, false_or, space, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording a step keeps the links, including the pair that ends in the new entry. -/
private theorem ready_record {cfg : TraceConfig} {s : PairState fork Meter} {v : Evm fork Meter}
    {r : Except EvmError (StepResult fork Meter)} {p : Nat → StructLog → Prop}
    -- The next step starts in a running frame that fits the last entry.
    (h : Ready cfg s (Pending s v)) (run : v.running = true)
    -- Empty code gives no entry and cannot follow a step of this frame.
    (skip : v.code.size = 0 → ∀ i x, v.message.depth + 1 < x.depth → p i x)
    -- A new last entry must satisfy the next condition on the log.
    (last : ∀ i x, x.gas = GasMeter.gasLeft v.gas → x.gasCost = stepCost v r →
      x.depth = v.message.depth + 1 → stepError r = none →
      x.op = mnemonicOf fork (stepByte v) (stepOp v) → x.op ∉ messageOps → v.code.size ≠ 0 →
      (loggedSteps (recordBoth cfg (.step v r) s))[i]? = some (.step v r) → p i x) :
    -- Every pair remains linked.
    Ready cfg (recordBoth cfg (.step v r) s) p := by
  by_cases empty : v.code.size = 0
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, empty]
    have same : loggedSteps (recordBoth cfg (.step v r) s) = loggedSteps s := by
      simp [recordBoth, loggedSteps, countSteps]; simpa using empty
    unfold Ready
    rw [logs, same]
    exact h.weaken fun i x a => skip empty i x (a.resolve_right fun b => b.2.1 empty)
  have next : loggedSteps (recordBoth cfg (.step v r) s) = loggedSteps s ++ [.step v r] := by
    simp [recordBoth, loggedSteps, countSteps]; simpa using empty
  by_cases full : cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, full]
    unfold Ready
    rw [logs, next]
    exact ⟨h.1.append _, .inl full⟩
  obtain ⟨length, prev⟩ := h.2.resolve_left full
  obtain ⟨e, logs, gas, cost, depth, err, name⟩ := record_fields cfg s v r empty full
  have atEnd : (loggedSteps (recordBoth cfg (.step v r) s))[s.1.logs.size]? =
      some (.step v r) := by
    rw [next, length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  unfold Ready
  rw [logs, next]
  refine ⟨?_, .inr ⟨by simp [length], ?_⟩⟩
  · intro i x y hx hy hd he hp
    have lt := (Array.getElem?_eq_some_iff.mp hy).choose
    rw [Array.size_push] at lt
    rw [Array.getElem?_push, ite_eq_right (by omega)] at hx
    rw [Array.getElem?_push] at hy
    split at hy
    · rename_i eq
      cases hy
      rcases prev i x eq hx he hp with bad | ⟨-, -, u, hu, logged⟩
      · omega
      rw [next] at atEnd
      exact ⟨u, v, r, (List.getElem?_append_left (by omega)).trans hu, eq.symm ▸ atEnd,
        logged, run, gas⟩
    · exact h.1.append _ i x y hx hy hd he hp
  · intro i x hi hx he hp
    rw [Array.size_push, Nat.succ.injEq] at hi
    subst i
    rw [Array.getElem?_push, ite_eq_left rfl] at hx
    cases hx
    exact last _ _ gas cost depth (err.symm.trans he) name hp empty atEnd

/-- A step to the next frame leaves the log ready for that frame. -/
private theorem ready_next {cfg : TraceConfig} {s : PairState fork Meter}
    {v w : Evm fork Meter} (h : Ready cfg s (Pending s v)) (run : v.running = true)
    (hs : step fork v = .ok (.next w)) :
    let t := recordBoth cfg (.step v (.ok (.next w))) s
    Ready cfg t (Pending t w) := by
  have keep := stepRules_messageCode.step hs
  apply ready_record h run
  · intro _ i x lt
    exact .inl (by rw [keep.1]; exact lt)
  · intro i x gas cost depth err name _ code event
    exact .inr ⟨by rw [keep.1]; exact depth, by rw [keep.2]; exact code,
      v, event, run, hs, gas, cost, err, name⟩

/-- A step that sends a message leaves a last entry that is a call or a creation. -/
private theorem ready_child {cfg : TraceConfig} {s : PairState fork Meter}
    {v caller : Evm fork Meter} {message resume}
    (h : Ready cfg s (Pending s v)) (run : v.running = true)
    (hs : step fork v = .ok (.child caller message resume)) :
    Ready cfg (recordBoth cfg (.step v (.ok (.child caller message resume))) s)
      (fun _ _ => False) := by
  rcases step_ok_cases hs with ⟨code, op⟩ | ⟨_, _, _, -, -, -, bad⟩
  · refine ready_record h run (fun empty => absurd empty code) ?_
    intro i x _ _ _ _ name outside _ _
    exact outside (name.symm ▸ op)
  · cases bad

/-- The end of a message adds no entry and keeps the log ready. -/
private theorem ready_ended {cfg : TraceConfig} {s : PairState fork Meter}
    {p : Nat → StructLog → Prop} (h : Ready cfg s p) (child : Evm fork Meter) :
    Ready cfg (recordBoth cfg (.ended child) s) p := by
  simpa [Ready, recordBoth, Tracer.observe, loggedSteps, countSteps] using h

omit [GasMeter Meter] in
/-- A step result selects one of three branches: an error, the next frame, or a child. -/
private theorem frame_cases {α : Type} {x : Except EvmError (StepResult fork Meter)}
    -- Keep the step result as an argument of the branch selector.
    {pick : ∀ r : Except EvmError (StepResult fork Meter),
      (∀ e, r = .error e → α) → (∀ w, r = .ok (.next w) → α) →
      (∀ c m f, r = .ok (.child c m f) → α) → α}
    -- An error ends the frame and a direct step continues in its successor.
    {err : ∀ e, x = .error e → α} {next : ∀ w, x = .ok (.next w) → α}
    -- The third branch runs a child before it resumes the caller.
    {child : ∀ c m f, x = .ok (.child c m f) → α} {a : α}
    -- The interpreter returns the value of the selected branch.
    (h : pick x err next child = a)
    -- An error selects the first branch.
    (fail : ∀ e g u v, pick (.error e) g u v = g e rfl)
    -- A direct step selects the second branch.
    (direct : ∀ w g u v, pick (.ok (.next w)) g u v = u w rfl)
    -- A call or creation selects the third branch.
    (enter : ∀ c m f g u v, pick (.ok (.child c m f)) g u v = v c m f rfl) :
    -- Each branch identifies the event to record.
    (∃ e hs, err e hs = a) ∨ (∃ w hs, next w hs = a) ∨ (∃ c m f hs, child c m f hs = a) := by
  cases x with
  | error e => exact .inl ⟨e, rfl, (fail ..).symm.trans h⟩
  | ok r =>
    cases r with
    | next w => exact .inr (.inl ⟨w, rfl, (direct ..).symm.trans h⟩)
    | child c m f => exact .inr (.inr ⟨c, m, f, rfl, (enter ..).symm.trans h⟩)

variable [LawfulGasMeter Meter]

/-- A frame run leaves a last plain entry at the depth of the frame or deeper. -/
private theorem runFrameWith_ready (cfg : TraceConfig) {bound : Nat}
    {runChild : MessageRunnerIn (StateT (PairState fork Meter) (Except EvmError))
      fork Meter bound}
    -- Until the log fills, a child leaves no eligible last entry at its caller's depth.
    (children : ∀ caller (message : Message fork) lt s r,
      Ready cfg s (fun _ _ => False) →
      runChild caller message lt s = .ok r → Ready cfg r.2 (fun _ x => message.depth < x.depth))
    -- The frame holds at most the gas bound.
    (v : Evm fork Meter) (within : GasMeter.gasHeld v.gas ≤ bound)
    -- The log is ready for this step.
    {s : PairState fork Meter} (pre : Ready cfg s (Pending s v))
    {r : { w : Evm fork Meter // GasMeter.gasHeld w.gas ≤ bound } × PairState fork Meter}
    -- The observed frame returns a result and a final record.
    (run : runFrameWith (fun e => modify (recordBoth cfg e)) (step fork)
      (step_decreases fork) bound runChild v within s = .ok r) :
    -- If the log has space and its last entry qualifies, it is at least as deep as this frame.
    Ready cfg r.2 (fun _ x => v.message.depth < x.depth) := by
  induction h : measure v using Nat.strongRecOn generalizing v s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun e => modify (recordBoth cfg e)) (step fork)
    (step_decreases fork) bound runChild v within = m at run
  rw [runFrameWith] at hm
  by_cases running : v.running
  · simp only [running, dite_true] at hm
    rcases frame_cases (x := step fork v) hm
        (by intros; rfl) (by intros; rfl) (by intros; rfl) with
      ⟨e, hs, rfl⟩ | ⟨w, hs, rfl⟩ | ⟨caller, message, resume, hs, rfl⟩
    · by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      refine ready_record pre running (fun _ _ _ lt => by omega) ?_
      intro i x _ _ _ err; cases err
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      have same : w.message = v.message := (stepRules_messageCode.step hs).1
      have post := ih _ (step_decreases fork running hs) w _
        (ready_next pre running hs) run rfl
      rwa [same] at post
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      cases hr : runChild caller message lt
          (recordBoth cfg (.step v (.ok (.child caller message resume))) s)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, mid⟩ := a
      have back := children _ _ _ _ _ (ready_child pre running hs) hr
      rw [depth_of_step_eq_child hs] at back
      have done' := ready_ended back child
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact done'.weaken fun i x lt => by omega
      | ok w =>
        rw [runFrameWith_match_ok hres] at run
        have same : w.message = v.message := by
          rcases stepRules_messageCode.toFrameStepRules.step (C := fun _ _ _ => True)
            (fun _ => ⟨message_incorporateChild _ _, code_incorporateChild _ _⟩) hs with
            ⟨_, _, hne, _⟩ | ⟨-, hkeep⟩
          · cases hne
          · exact (hkeep.2 _ _ hres trivial).1
        have post := ih _ ((step_decreases fork running hs).2 child _ used hres) w _
          (done'.weaken fun i x lt => .inl (by rw [same]; exact lt))
          run rfl
        rwa [same] at post
  · simp only [running] at hm
    subst hm
    cases run
    refine pre.weaken fun i x hx => ?_
    rcases hx with lt | ⟨eq, -⟩ <;> omega

/-- Unless the log fills, a message or creation leaves a last plain entry at its depth or deeper. -/
private theorem process_ready (cfg : TraceConfig) (n : Nat) :
    -- The message has the induction gas.
    ∀ m : Message fork, m.gas = n →
      -- Unless the log fills, its last eligible entry is at this depth or deeper.
      (∀ st sub (gas : Meter) held s r, Ready cfg s (fun _ _ => False) →
        processMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ x => m.depth < x.depth)) ∧
      -- The same holds for creation, including code deposit.
      (∀ st sub (gas : Meter) held s r, Ready cfg s (fun _ _ => False) →
        processCreateMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ x => m.depth < x.depth)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m size
  have call : ∀ st sub (gas : Meter) held s r, Ready cfg s (fun _ _ => False) →
      processMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
        (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
      Ready cfg r.2 (fun _ x => m.depth < x.depth) := by
    intro st sub gas held s r fresh h
    have done' : Ready cfg s (fun _ x => m.depth < x.depth) := fresh.weaken fun _ _ a => a.elim
    rw [processMessageWith] at h
    obtain ⟨r', run, hr⟩ := Base.stateT_map_eq_ok h
    rw [hr]
    dsimp only at run
    split at run
    case' isTrue => obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    case' isFalse =>
      simp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at run
    all_goals
      cases hp : precompileAddress fork m with
      | some a =>
        simp only [hp] at run
        split at run
        · cases run; exact done'
        · obtain rfl := processMessageWith_match_state (fun _ _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) run
          exact done'
      | none =>
        simp only [hp] at run
        refine runFrameWith_ready cfg (bound := m.gas) ?_ _ held
          (fresh.weaken fun _ _ a => a.elim) run
        intro caller child lt t b start running
        have rec' := ih _ (size ▸ lt : child.gas < n) child rfl
        cases ht : child.target <;> simp only [ht] at running
        · exact rec'.2 _ _ _ _ _ _ start running
        · exact rec'.1 _ _ _ _ _ _ start running
  refine ⟨call, ?_⟩
  intro st sub gas held s r fresh h
  rw [processCreateMessageWith] at h
  obtain ⟨_, -, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨⟨⟨evm, used⟩, mid⟩, body, dep⟩ := Base.stateT_bind_eq_ok h
  dsimp only at dep
  cases hd : depositCode fork st evm with
  | error e => rw [processCreateMessageWith_match_error hd] at dep; cases dep
  | ok w =>
    rw [processCreateMessageWith_match_ok hd] at dep
    cases dep
    exact call _ _ _ _ _ (⟨evm, used⟩, mid) fresh body

/-- Record the refund of the authorizations in the logger only. -/
private def authorizeBoth (n : Nat) (s : PairState fork Meter) : PairState fork Meter :=
  (Tracer.authorize n s.1, s.2)

/-- The message of a transaction links the entries of a fresh log. -/
private theorem processMessageCallWith_linked {cfg : TraceConfig} {m : Message fork}
    {id st sub a paid} {r : CallOutput × PairState fork Meter}
    (run : processMessageCallWith (Meter := Meter)
      (M := StateT (PairState fork Meter) (Except EvmError)) (fun e => modify (recordBoth cfg e))
      id m st sub a paid (fun n => modify (authorizeBoth n)) ({}, []) = .ok r) :
    Linked r.2.1.logs (loggedSteps r.2) := by
  have fresh : Ready cfg (({}, []) : PairState fork Meter) (fun _ _ => False) :=
    ⟨by intro i x y h; simp at h, .inr ⟨rfl, by intro i x h; simp at h⟩⟩
  rw [processMessageCallWith] at run
  rcases hp : prepareFirstFrame (Meter := Meter) id m st sub a paid with ⟨e, read⟩ | first
  · rw [hp] at run
    by_cases aborts : e.aborts <;>
      simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        bind, Except.bind, Except.pure] at run
    subst run
    exact fresh.1
  · rw [hp] at run
    have both := process_ready (Meter := Meter) cfg first.message.gas first.message rfl
    have initial : Ready cfg (authorizeBoth first.refund (({}, []) : PairState fork Meter))
        (fun _ _ => False) := fresh
    obtain ⟨⟨_, s⟩, ha, run⟩ := Base.stateT_bind_eq_ok run
    cases ha
    cases ht : m.target <;> simp only [ht] at run
    all_goals
      obtain ⟨⟨⟨v, used⟩, mid⟩, h, rest⟩ := Base.stateT_bind_eq_ok run
      cases rest
      first
      | exact (both.1 _ _ _ _ _ _ initial h).1
      | exact (both.2 _ _ _ _ _ _ initial h).1

/-- The entries of a logged transaction log the steps of the same run, recorded in full. -/
private theorem runTransactionWith_linked (cfg : TraceConfig)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The logged run of the transaction gives the output and the logger `tracer`.
    (h : (runTransactionWith Meter (M := StateT Tracer (Except EvmError))
      (fun e => modify (Tracer.observe cfg e)) env block included tx precompiles lifted
      (fun n => modify (Tracer.authorize n))).run {} = .ok (output, tracer)) :
    -- The run that records every event gives the same output.
    ∃ events : List (RunEvent fork Meter),
      (runTransactionWith Meter (M := StateT (List (RunEvent fork Meter)) (Except EvmError))
        (fun e => modify (fun es : List (RunEvent fork Meter) => es ++ [e])) env block included
        tx precompiles lifted).run [] = .ok (output, events) ∧
      -- Its steps of frames with code link the consecutive entries.
      Linked tracer.logs (events.filter (fun e => countSteps e 0 == 1)) := by
  -- The authorization refund belongs to the logger only.
  have first := runTransactionWith_map (Meter := Meter) Prod.fst (recordBoth cfg)
    (Tracer.observe cfg) (fun _ _ => rfl) authorizeBoth Tracer.authorize (fun _ _ => rfl)
    env block included tx precompiles lifted ({}, [])
  have second := runTransactionWith_map (Meter := Meter) Prod.snd (recordBoth cfg)
    (fun e es => es ++ [e]) (fun _ _ => rfl) authorizeBoth (fun _ es => es) (fun _ _ => rfl)
    env block included tx precompiles lifted ({}, [])
  obtain ⟨⟨_, _, events⟩, run, heq⟩ := Base.map_ok_iff.mp (first.trans h)
  cases heq
  refine ⟨events, ?_, ?_⟩
  · rw [run] at second
    exact second.symm
  · rw [runTransactionWith] at run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨⟨_, mid⟩, body, run⟩ := Base.stateT_bind_eq_ok run
    have linked := processMessageCallWith_linked body
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    cases run
    exact linked

end Logger

/-- Before Glamsterdam, between two entries at one depth, the gas falls by the cost of the first. -/
theorem traceRun_gas
    -- Take the fork and the configuration of the trace.
    {fork : Fork} (config : TraceConfig)
    -- The fork is before Glamsterdam.
    (early : fork < .glamsterdam)
    -- Take the block environment, the block state and the inclusion data.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    -- Take the transaction, the precompiles and the lifted rules.
    {tx : Transaction} {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The traced run of the transaction gives the output and the logger `tracer`.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer))
    -- Take the position of the first entry.
    (i : Nat)
    -- The entry after it exists.
    (hi : i + 1 < tracer.logs.size)
    -- The two entries have the same depth.
    (depth : tracer.logs[i].depth = tracer.logs[i + 1].depth)
    -- The first entry is no call and no creation, whose unused gas comes back to the frame.
    (plain : tracer.logs[i].op ∉
      ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"])
    -- The first entry holds no error, since a failed step ends its frame.
    (ok : tracer.logs[i].error = none) :
    -- The gas of the second entry plus the cost of the first is the gas of the first.
    tracer.logs[i + 1].gas + tracer.logs[i].gasCost = tracer.logs[i].gas := by
  unfold traceRun at h
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt early
  rw [processTransactionWith, withForkMeter, ite_eq_right pre] at h
  obtain ⟨_, -, linked⟩ := runTransactionWith_linked config h
  obtain ⟨v, w, -, -, -, logged, -, gas⟩ := linked i _ _ (Array.getElem?_eq_getElem (by omega))
    (Array.getElem?_eq_getElem hi) depth ok plain
  obtain ⟨cost, le, -⟩ := logged.plain plain
  have left := logged.2.2.1
  simp only [GasMeter.gasLeft, GasMeter.gasHeld] at cost le left gas
  omega

section Spill

variable {fork : Fork}

/-- The only opcode named SSTORE is SSTORE. -/
private theorem op_eq_sstore {op : Op} (h : opMnemonic fork op = "SSTORE") : op = .sstore := by
  cases op <;> simp only [opMnemonic] at h <;> first
    | rfl
    | contradiction
    | split at h <;> contradiction
    | have bad := congrArg String.toList h
      simp only [String.toList_append] at bad
      have b := congrArg (List.take 2) bad
      exfalso
      first
      | exact (by decide : ['P', 'U'] ≠ ['S', 'S']) b
      | exact (by decide : ['D', 'U'] ≠ ['S', 'S']) b
      | exact (by decide : ['S', 'W'] ≠ ['S', 'S']) b
      | exact (by decide : ['L', 'O'] ≠ ['S', 'S']) b

/-- The charge rules that keep the state gas taken from the gas left. -/
private theorem spillKept_rules : ChargeRules
    (fun a b : Evm fork StateGasMeter => b.gas.spill = a.gas.spill) where
  trans h g := g.trans h
  static _ h _ _ := congrArg StateGasMeter.spill h
  charge h := by obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h; rfl
  chargeMemory h := by
    obtain ⟨gas, hc, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hc
    rfl
  tstore _ _ _ _ := rfl
  log _ _ := rfl

/-- An instruction other than SSTORE that leaves its frame running keeps the spill. -/
private theorem spill_of_ne_sstore {v w : Evm fork StateGasMeter} {op f}
    (hf : instruction fork op = some f) (h : f v = .ok w)
    (go : w.running = true) (notStore : op ≠ .sstore) : w.gas.spill = v.gas.spill := by
  have R := spillKept_rules (fork := fork)
  apply instruction_cases hf <;> intro g
  · exact R.stackOnlyStep_keeps g h
  · exact R.controlFlowStep_keeps g h
  · exact R.memoryDataStep_keeps g h
  · rcases R.returnOpStep_keeps g h with ok | ⟨_, ok, _, rfl⟩ <;> exact ok
  · exact R.environmentStep_keeps g h
  · exact R.accountStep_keeps g h
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at g
    · subst f; exact R.sloadStep_keeps h
    · exact absurd rfl notStore
  · exact R.transientStorageStep_keeps g h
  · exact R.logOpStep_keeps g h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at g
    subst f
    have hstop : w.running = false := by
      rcases selfdestructStep_eq_ok h with ⟨_, _, _, -, -, -, -, ⟨_, hr⟩ | ⟨_, rfl⟩⟩
      · exact running_finishSelfdestruct hr
      · rfl
    rw [hstop] at go
    cases go

/-- A refill, a charge and a state charge move the spill by the state charge and the refill. -/
private theorem spill_refill_chargeState {a b : StateGasMeter} {fill back cost : Nat}
    -- A single write cannot both create and clear a slot.
    (exclusive : fill = 0 ∨ back = 0)
    -- The meter refills first, pays the execution cost and then pays for state.
    (h : StateGasMeter.chargeState
      { a.refill back with gasLeft := (a.refill back).gasLeft - cost } fill = .ok b) :
    (b.spill : Int) - a.spill = ((fill - a.reservoir : Nat) : Int) - min back a.spill := by
  unfold StateGasMeter.chargeState at h
  split at h
  · cases h; simp only [StateGasMeter.refill] at *; omega
  · split at h
    · cases h; simp only [StateGasMeter.refill] at *; omega
    · cases h

/-- The meter of SSTORE moves the spill by its state charge and its refill. -/
private theorem spill_sstore_meter {v w : Evm fork StateGasMeter}
    {o c n : U256} {cost : Nat} {paid : Evm fork StateGasMeter}
    -- The execution charge follows the refill.
    (hc : chargeGas (refillStateGas v (sstoreStateRefill fork o c n)) cost = .ok paid)
    -- The state charge succeeds.
    (hs : chargeStateGas paid (sstoreStateGas fork o c n) = .ok w) :
    -- The charge past the reservoir adds to the spill, and the refill repays it first.
    (w.gas.spill : Int) - v.gas.spill = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) :
      Int) - min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
  obtain ⟨meter, h, heq⟩ := Base.bind_ok_iff.mp hs
  cases heq
  refine spill_refill_chargeState (a := v.gas) (b := meter) (cost := cost) ?_ h
  rw [sstoreStateGas_eq, sstoreStateRefill_eq]; split <;> split <;> grind

/-- An SSTORE that completes moves the spill by its state charge and its refill. -/
private theorem spill_sstoreStep {v w : Evm fork StateGasMeter}
    -- The write leaves a running frame.
    (h : sstoreStep v = .ok w) (go : w.running = true) :
    -- The key and new value come from the stack before the write.
    ∃ k n rest, v.stack.val = k :: n :: rest ∧
      -- Read the original and current values before the step.
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      -- The charge past the reservoir adds to the spill, and the refill repays it first.
      (w.gas.spill : Int) - v.gas.spill = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) :
        Int) - min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have g2 := (gas_popWord h2).trans (gas_popWord h1)
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · have eq := spill_sstore_meter h4 h5
    simp only [recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message] at eq
    exact ⟨k, n, _, by rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1], eq⟩
  · cases go

/-- A logged step that is no call or creation moves the gas by its cost and the spill. -/
private theorem residual_eq_spill {v w : Evm fork StateGasMeter} {x y : StructLog}
    -- The first entry logs a step other than a call or creation.
    (logged : LoggedStep x v w) (plain : x.op ∉ messageOps)
    -- The second entry reports the gas of the running successor.
    (go : w.running = true) (gas : y.gas = w.gas.gasLeft) :
    -- The residual is the change of the spill.
    let d := (x.gas : Int) - y.gas - x.gasCost
    d = (w.gas.spill : Int) - v.gas.spill ∧
    -- Only a storage write can leave a residual.
    (x.op ≠ "SSTORE" → d = 0) ∧
    -- A write gives the residual of its state charge and its refill.
    (x.op = "SSTORE" → ∃ k n rest, v.stack.val = k :: n :: rest ∧
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
        min (sstoreStateRefill fork o c n) v.gas.spill) := by
  obtain ⟨cost, le, op, f, hop, hf, hr⟩ := logged.plain plain
  have hx : x.gas = v.gas.gasLeft := logged.2.2.1
  have name := logged.2.2.2.2.2
  have hd : (x.gas : Int) - y.gas - x.gasCost = (w.gas.spill : Int) - v.gas.spill := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at cost le
    omega
  dsimp only
  rw [hd, name, hop, mnemonicOf]
  by_cases store : op = .sstore
  · subst op
    obtain rfl : f = sstoreStep := Option.some.inj hf.symm
    exact ⟨rfl, fun bad => absurd rfl bad, fun _ => spill_sstoreStep hr go⟩
  · rw [spill_of_ne_sstore hf hr go store, Int.sub_self]
    exact ⟨rfl, fun _ => rfl, fun eq => absurd (op_eq_sstore eq) store⟩

end Spill

/-- From Glamsterdam, between two entries at one depth, the gas also moves with the spill. -/
theorem traceRun_gas_spill
    -- Take the fork and the configuration of the trace.
    {fork : Fork} (config : TraceConfig)
    -- The fork is Glamsterdam or later.
    (late : fork ≥ .glamsterdam)
    -- Take the block environment, the block state and the inclusion data.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    -- Take the transaction, the precompiles and the lifted rules.
    {tx : Transaction} {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The traced run of the transaction gives the output and the logger `tracer`.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer)) :
    -- Record every event of the same run, including message ends, with no bound on the log.
    let Event := RunEvent fork StateGasMeter
    ∃ events : List Event,
      (runTransactionWith StateGasMeter (M := StateT (List Event) (Except EvmError))
        (fun e => modify (fun es : List Event => es ++ [e])) env block included tx precompiles
        lifted).run [] = .ok (output, events) ∧
      -- The logger skips frames with no code and the ends of messages.
      let steps := events.filter (fun e => countSteps e 0 == 1)
      -- Take two consecutive entries.
      ∀ (i : Nat) (x y : StructLog), tracer.logs[i]? = some x → tracer.logs[i + 1]? = some y →
        -- The two entries have the same depth.
        x.depth = y.depth →
        -- The first entry holds no error, as a failed step ends its frame.
        x.error = none →
        -- The first entry is no call and no creation, whose unused gas comes back to the frame.
        x.op ∉ ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"] →
        -- The steps at the two indices are the step of `v` to `w`, and a step of `w`.
        ∃ (v w : Evm fork StateGasMeter) (z : Except EvmError (StepResult fork StateGasMeter)),
          steps[i]? = some (.step v (.ok (.next w))) ∧ steps[i + 1]? = some (.step w z) ∧
          -- The frame `w` is the running successor of `v`.
          step fork v = .ok (.next w) ∧ w.running = true ∧
          -- The first entry names the opcode of `v` and logs the cost of its step.
          x.op = mnemonicOf fork (stepByte v) (stepOp v) ∧ x.gasCost = stepCost v (.ok (.next w)) ∧
          -- The entries log the execution gas left of the two frames.
          x.gas = v.gas.gasLeft ∧ y.gas = w.gas.gasLeft ∧
          -- The residual is the change of the state gas taken from the gas left.
          let d := (x.gas : Int) - y.gas - x.gasCost
          d = (w.gas.spill : Int) - v.gas.spill ∧
          -- Only a storage write can leave a residual.
          (x.op ≠ "SSTORE" → d = 0) ∧
          -- A write adds its state gas past the reservoir, minus the refill that repays the spill.
          (x.op = "SSTORE" → ∃ (k n : U256) (rest : List U256), v.stack.val = k :: n :: rest ∧
            let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
            let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
            d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
              min (sstoreStateRefill fork o c n) v.gas.spill) := by
  unfold traceRun at h
  rw [processTransactionWith, withForkMeter, ite_eq_left late] at h
  obtain ⟨events, run, linked⟩ := runTransactionWith_linked config h
  refine ⟨events, run, fun i x y hx hy hd he hp => ?_⟩
  obtain ⟨v, w, z, hv, hw, logged, go, gas⟩ := linked i x y hx hy hd he hp
  exact ⟨v, w, z, hv, hw, logged.2.1, go, logged.2.2.2.2.2, logged.2.2.2.1, logged.2.2.1, gas,
    residual_eq_spill logged hp go gas⟩

end EthLib.Execution.Rpc
