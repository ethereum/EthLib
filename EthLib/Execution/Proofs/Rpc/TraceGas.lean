module

public import EthLib.Execution.Proofs.Evm.Call.ChildGas
public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Rpc.Trace
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Gas.StateGas
import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Evm.Machine.Frame
import EthLib.Execution.Proofs.Evm.OpTables.Covers
import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: the gas of the entries of the opcode trace

Before Glamsterdam, take two consecutive entries at one depth.

The gas falls by the cost of the first, unless it is a call or a creation, or fails.

From Glamsterdam, the cost counts no state gas, though state gas can spill into the gas left.

A refill can also give it back to the gas left.

With the meter of Glamsterdam, SSTORE and SELFDESTRUCT that complete cost their price alone.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

section Child

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step that sends a message runs a call or a creation, and sends it one level deeper. -/
private theorem step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.depth = caller.message.depth + 1 ∧ evm.code.size ≠ 0 ∧
      ∀ byte, mnemonicOf fork byte (stepOp evm) ∈
        ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"] := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · rename_i hpc
    dsimp only at h
    split at h
    · cases h
    · rename_i op hop
      split at h
      · cases h
      split at h
      · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc
      · split at h
        · rename_i run hrun
          have hstep : stepOp evm = some op := by simp [stepOp, hpc, hop]
          rw [hstep]
          refine ⟨?_, by omega, ?_⟩
          · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact callStep_child_depth h
            · exact createStep_child_depth h
          · intro byte
            cases op <;> simp [messageInstruction, callInstruction, callInstructionFor,
              createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, mnemonicOf,
              opMnemonic] at hrun ⊢
        · cases h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h; cases hc

end Child

/-- The mnemonics of the steps that can start a message. -/
private abbrev messageOps : List String :=
  ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"]

/-- An entry that is no call or creation, and does not fail. -/
private def Plain (entry : StructLog) : Prop := entry.op ∉ messageOps ∧ entry.error = none

section Cost

variable {fork : Fork}

/-- A completed step outside the call and creation families costs the gas it removes. -/
private theorem stepCost_plain {evm after : Evm fork Nat} {byte : UInt8}
    (op : mnemonicOf fork byte (stepOp evm) ∉ messageOps)
    (err : stepError (.ok (.next after) : Except EvmError (StepResult fork Nat)) = none) :
    stepCost evm (.ok (.next after)) = evm.gas - after.gas := by
  simp only [stepCost, err, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all [mnemonicOf, opMnemonic, GasMeter.gasHeld]

end Cost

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

/-- With the meter of Glamsterdam, a refill for a slot and then a charge of its price.

The refill keeps the gas held, whichever frame it goes to, so only the price lowers it. -/
private theorem gasHeld_chargeGas_refillSlotStateGas {evm after : Evm fork StateGasMeter}
    {address : Address} {key : Bytes32} {amount cost : Nat}
    (h : chargeGas (refillSlotStateGas evm address key amount) cost = .ok after) :
    GasMeter.gasHeld after.gas + cost = GasMeter.gasHeld evm.gas := by
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
  obtain ⟨fits, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
  have kept : StateGasMeter.gasHeld (refillSlotStateGas evm address key amount).gas =
      StateGasMeter.gasHeld evm.gas := by
    unfold refillSlotStateGas
    split
    · exact StateGasMeter.budget_refill evm.gas amount
    · dsimp only
      split
      · rfl
      · split
        · exact StateGasMeter.budget_refill evm.gas amount
        · rfl
  simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at kept fits ⊢
  omega

/-- With the meter of Glamsterdam, a charge of state gas for a slot keeps the gas held. -/
private theorem gasHeld_chargeSlotStateGas {evm after : Evm fork StateGasMeter}
    {address : Address} {key : Bytes32} {amount : Nat}
    (h : chargeSlotStateGas evm address key amount = .ok after) :
    GasMeter.gasHeld after.gas = GasMeter.gasHeld evm.gas := by
  obtain ⟨mid, _, hmid, rfl⟩ := chargeSlotStateGas_eq_ok h
  obtain ⟨gas, hg, hm⟩ := Base.bind_ok_iff.mp hmid
  cases hm
  exact StateGasMeter.budget_chargeState hg

/-- With the meter of Glamsterdam, an SSTORE that completes lowers the gas held by its price. -/
theorem gasHeld_sstoreStep
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256}
    {rest : List U256}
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
  have hc : (accessStorageKey e2 evm.message.currentTarget (U256.toBeBytes key)).1 =
      (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 :=
    accessStorageKey_fst_of_substate c2.substate _ _
  have charged := gasHeld_chargeGas_refillSlotStateGas h4
  have stated := gasHeld_chargeSlotStateGas h5
  simp only [recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message, hc] at charged
  simp only [advance]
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
      (if (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 then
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
    (warm : (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 = false) :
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
    {evm after : Evm fork StateGasMeter} {word : U256}
    {rest : List U256}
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
  -- With a frame environment before Hegotá, the revert sets an error.
  by_cases hframe : fork < .hegota ∧ evm.message.txEnv.frame.isSome = true
  · simp only [hframe, and_self, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [revertWithoutOutput] at ok
  simp only [hframe, ↓reduceIte] at h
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

/-- Between two consecutive entries at one depth, the first plain, the gas falls by its cost. -/
private def Chained (logs : Array StructLog) : Prop :=
  ∀ i (hi : i + 1 < logs.size), logs[i].depth = logs[i + 1].depth → Plain logs[i] →
    logs[i + 1].gas + logs[i].gasCost = logs[i].gas

/-- The logger holds as many entries as the bound allows. -/
private def Full (config : TraceConfig) (tracer : Tracer) : Prop :=
  config.limit ≠ 0 ∧ config.limit ≤ tracer.logs.size

/-- The logger before a frame whose message has depth `m` steps with the gas `g`.

A plain last entry is no shallower than the frame.

At the depth of the frame, it falls to `g` by its cost, and the frame has code. -/
private def Before (config : TraceConfig) (tracer : Tracer) (m g : Nat) (code : Prop) : Prop :=
  Chained tracer.logs ∧ (Full config tracer ∨ ∀ entry, tracer.logs.back? = some entry →
    Plain entry → m + 1 ≤ entry.depth ∧
      (entry.depth = m + 1 → entry.gas = g + entry.gasCost ∧ code))

/-- The logger after a frame whose message has depth `m` ends.

A plain last entry is no shallower. -/
private def After (config : TraceConfig) (tracer : Tracer) (m : Nat) : Prop :=
  Chained tracer.logs ∧ (Full config tracer ∨ ∀ entry, tracer.logs.back? = some entry →
    Plain entry → m + 1 ≤ entry.depth)

/-- The logger before a message starts: its last entry is not plain. -/
private def Fresh (config : TraceConfig) (tracer : Tracer) : Prop :=
  Chained tracer.logs ∧ (Full config tracer ∨ ∀ entry, tracer.logs.back? = some entry →
    ¬Plain entry)

/-- One more entry keeps the chain when the last entry, if plain at its depth, falls to its gas. -/
private theorem chained_push {logs : Array StructLog} {entry : StructLog} (h : Chained logs)
    (last : ∀ prev, logs.back? = some prev → prev.depth = entry.depth → Plain prev →
      entry.gas + prev.gasCost = prev.gas) :
    Chained (logs.push entry) := by
  intro i hi hd hp
  simp only [Array.size_push] at hi
  by_cases lt : i + 1 < logs.size
  · simp only [Array.getElem_push_lt lt, Array.getElem_push_lt (Nat.lt_of_succ_lt lt)] at hd hp ⊢
    exact h i lt hd hp
  · have eq : i + 1 = logs.size := by omega
    have il : i < logs.size := by omega
    have hb : logs.back? = some logs[i] := by
      simp [Array.back?, show logs.size - 1 = i by omega, il]
    simp only [Array.getElem_push_lt il] at hd hp ⊢
    simp only [eq, Array.getElem_push_eq] at hd ⊢
    exact last _ hb hd hp

section Record

variable {fork : Fork} (config : TraceConfig)

/-- The logger either keeps its state, for a frame with no code or once full, or adds one entry. -/
private theorem record_cases
    -- Take the frame, the result of its step and the logger.
    (evm : Evm fork Nat) (result : Except EvmError (StepResult fork Nat))
    (tracer : Tracer) :
    -- In the first case, the logger stays as it is.
    (Tracer.record config evm result tracer = tracer ∧
      -- The frame has no code, or the logger is full.
      (evm.code.size = 0 ∨ Full config tracer)) ∨
    -- In the second case, the frame has code.
    (evm.code.size ≠ 0 ∧
      -- The logger is not full.
      ¬Full config tracer ∧
      -- The logger adds one entry at the end of its entries.
      ∃ entry : StructLog,
      (Tracer.record config evm result tracer).logs = tracer.logs.push entry ∧
      -- The entry holds the gas of the frame.
      entry.gas = evm.gas ∧
      -- The entry holds the cost of the step.
      entry.gasCost = stepCost evm result ∧
      -- The entry holds the depth of the message plus 1.
      entry.depth = evm.message.depth + 1 ∧
      -- The entry holds the error of the step.
      entry.error = stepError result ∧
      -- The entry holds the mnemonic of the step.
      entry.op = mnemonicOf fork (stepByte evm) (stepOp evm)) := by
  unfold Tracer.record
  split
  · exact .inl ⟨rfl, by assumption⟩
  · rename_i hc
    refine .inr ⟨fun h => hc (.inl h), fun h => hc (.inr h), _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A plain last entry at the depth of the frame falls to the gas of a new entry from it. -/
private theorem before_push {tracer : Tracer} {m g : Nat} {code : Prop} {entry : StructLog}
    (pre : Before config tracer m g code) (full : ¬Full config tracer)
    (depth : entry.depth = m + 1) (gas : entry.gas = g) : Chained (tracer.logs.push entry) := by
  refine chained_push pre.1 fun prev hb hd hp => ?_
  rcases pre.2 with f | p
  · exact absurd f full
  · have := (p prev hb hp).2 (hd.trans depth)
    omega

/-- A step to the next frame leaves the logger ready for the step of that frame. -/
private theorem before_next {evm after : Evm fork Nat} {tracer : Tracer}
    (pre : Before config tracer evm.message.depth evm.gas (evm.code.size ≠ 0))
    (message : after.message = evm.message) (code : after.code = evm.code)
    (gas : after.gas ≤ evm.gas) :
    Before config (Tracer.record config evm (.ok (.next after)) tracer) after.message.depth
      after.gas (after.code.size ≠ 0) := by
  rw [message, code]
  rcases record_cases config evm (.ok (.next after)) tracer with
    ⟨same, empty | full⟩ | ⟨nonempty, full, entry, logs, egas, cost, depth, err, eop⟩
  · rw [same]
    refine ⟨pre.1, pre.2.imp id fun p prev hb hp => ?_⟩
    obtain ⟨le, eq⟩ := p prev hb hp
    exact ⟨le, fun hd => absurd empty (eq hd).2⟩
  · rw [same]
    exact ⟨pre.1, .inl full⟩
  · refine ⟨logs ▸ before_push config pre full depth egas, .inr fun prev hb hp => ?_⟩
    rw [logs, Array.back?_push] at hb
    cases hb
    refine ⟨Nat.le_of_eq depth.symm, fun _ => ⟨?_, nonempty⟩⟩
    rw [cost, stepCost_plain (eop ▸ hp.1) (err ▸ hp.2)]
    omega

/-- A step that fails leaves the logger as after the end of the frame. -/
private theorem after_error {evm : Evm fork Nat} {tracer : Tracer} {e : EvmError} {g : Nat}
    {code : Prop} (pre : Before config tracer evm.message.depth g code) (hg : evm.gas = g) :
    After config (Tracer.record config evm (.error e) tracer) evm.message.depth := by
  rcases record_cases config evm (.error e) tracer with
    ⟨same, -⟩ | ⟨-, full, entry, logs, egas, -, depth, err, -⟩
  · rw [same]
    exact ⟨pre.1, pre.2.imp id fun p prev hb hp => (p prev hb hp).1⟩
  · refine ⟨logs ▸ before_push config pre full depth (egas.trans hg), .inr fun prev hb hp => ?_⟩
    rw [logs, Array.back?_push] at hb
    cases hb
    simp [Plain, err, stepError] at hp

/-- A step that sends a message leaves the logger fresh for that message. -/
private theorem fresh_child {evm caller : Evm fork Nat} {message : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)} {tracer : Tracer} {g : Nat}
    {code : Prop} (h : step fork evm = .ok (.child caller message resume))
    (pre : Before config tracer evm.message.depth g code) (hg : evm.gas = g) :
    Fresh config (Tracer.record config evm (.ok (.child caller message resume)) tracer) := by
  obtain ⟨-, nonempty, op⟩ := step_child h
  rcases record_cases config evm (.ok (.child caller message resume)) tracer with
    ⟨same, empty | full⟩ | ⟨-, full, entry, logs, egas, -, depth, -, eop⟩
  · exact absurd empty nonempty
  · rw [same]
    exact ⟨pre.1, .inl full⟩
  · refine ⟨logs ▸ before_push config pre full depth (egas.trans hg), .inr fun prev hb hp => ?_⟩
    rw [logs, Array.back?_push] at hb
    cases hb
    exact hp.1 (eop ▸ op _)

omit config in
/-- A fresh logger is ready for the first step of any frame. -/
private theorem Fresh.before {config : TraceConfig} {tracer : Tracer} (h : Fresh config tracer)
    (m g : Nat) (code : Prop) : Before config tracer m g code :=
  ⟨h.1, h.2.imp id fun p prev hb hp => absurd hp (p prev hb)⟩

omit config in
/-- A fresh logger is as after the end of any frame. -/
private theorem Fresh.after {config : TraceConfig} {tracer : Tracer} (h : Fresh config tracer)
    (m : Nat) : After config tracer m :=
  ⟨h.1, h.2.imp id fun p prev hb hp => absurd hp (p prev hb)⟩

omit config in
/-- A logger ready for a frame that stops is as after the end of that frame. -/
private theorem Before.after {config : TraceConfig} {tracer : Tracer} {m g : Nat} {code : Prop}
    (h : Before config tracer m g code) : After config tracer m :=
  ⟨h.1, h.2.imp id fun p prev hb hp => (p prev hb hp).1⟩

omit config in
/-- After the end of a child, the logger is ready for the next step of its caller. -/
private theorem After.before {config : TraceConfig} {tracer : Tracer} {m : Nat}
    (h : After config tracer (m + 1)) (g : Nat) (code : Prop) : Before config tracer m g code :=
  ⟨h.1, h.2.imp id fun p prev hb hp =>
    ⟨by have := p prev hb hp; omega, fun hd => by have := p prev hb hp; omega⟩⟩

omit config in
/-- After the end of a child, the logger is as after the end of its caller. -/
private theorem After.up {config : TraceConfig} {tracer : Tracer} {m : Nat}
    (h : After config tracer (m + 1)) : After config tracer m :=
  ⟨h.1, h.2.imp id fun p prev hb hp => by have := p prev hb hp; omega⟩

end Record

section Run

variable {fork : Fork} (config : TraceConfig)

/-- A logged run of a frame leaves the logger as after the end of that frame. -/
private theorem runFrameWith_after
    -- Each step of a running frame lowers its measure.
    {decreases : ∀
    -- Take the frame.
    {evm : Evm fork Nat} {result : StepResult fork Nat}, evm.running = true →
      step fork evm = .ok result → result.Decreases evm}
    -- Take the bound on the gas of the messages, and a logged runner of the messages under it.
    {bound : Nat} {runChild : MessageRunnerIn (StateT Tracer (Except EvmError)) fork Nat bound}
    -- Each logged run of a message by the runner leaves a fresh logger as after the message ends.
    (children : ∀ caller message lt tracer r tracer',
      runChild caller message lt tracer = .ok (r, tracer') → Fresh config tracer →
        After config tracer' message.depth)
    (evm : Evm fork Nat)
    -- The frame holds at most the gas `bound`.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- Take the logger before the run.
    (tracer : Tracer)
    -- Take the frame that ends the run, and the logger after it.
    {r : { after : Evm fork Nat // GasMeter.gasHeld after.gas ≤ bound }} {tracer' : Tracer}
    -- The logged run of the frame gives `r` and the logger `tracer'`.
    (h : runFrameWith (fun event => modify (Tracer.observe config event)) (step fork)
      decreases bound runChild evm within tracer = .ok (r, tracer'))
    -- The logger is ready for the step of the frame, with its gas and whether it has code.
    (pre : Before config tracer evm.message.depth evm.gas (evm.code.size ≠ 0)) :
    -- The logger after the run is as after the end of the frame.
    After config tracer' evm.message.depth := by
  induction hm : measure evm using Nat.strongRecOn generalizing evm tracer with
  | _ n ih =>
  subst hm
  generalize hrun : runFrameWith (fun event => modify (Tracer.observe config event))
    (step fork) decreases bound runChild evm within = run at h
  rw [runFrameWith] at hrun
  by_cases running : evm.running
  · simp only [running, dite_true] at hrun
    split at hrun <;> rename_i hs <;> subst hrun
    · rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at h
      obtain ⟨-, rfl⟩ := h
      exact after_error config pre rfl
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at h
      have keep := StepRules.step_keepsMessageCode (Meter := Nat) hs
      have lower := decreases running hs
      have := ih _ lower _ _ _ h
        (before_next config pre keep.1 keep.2 (gasHeld_le_of_measure_lt lower)) rfl
      rwa [keep.1] at this
    · rename_i caller message resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at h
      generalize Nat.lt_of_lt_of_le (decreases running hs).1 within = lt at h
      have fresh := fresh_child config hs pre rfl
      cases hr : runChild caller message lt
          (Tracer.observe config (.step evm (.ok (.child caller message resume))) tracer) with
      | error e =>
        rw [hr] at h
        cases h
      | ok a =>
        obtain ⟨⟨child, used⟩, mid⟩ := a
        have post := children _ _ _ _ _ _ hr fresh
        rw [hr] at h
        -- The end of the message adds no entry.
        dsimp only [Tracer.observe, id] at h
        have keep := (StepRules.step_keepsMessageCode (Meter := Nat) hs).1.1
        rw [(step_child hs).1, keep] at post
        cases hres : resume child with
        | error e =>
          rw [runFrameWith_match_error hres] at h
          by_cases aborts : e.aborts <;>
            simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
              StateT.lift, Except.pure] at h
          · cases h
          · rw [← h.2]
            exact post.up
        | ok after =>
          rw [runFrameWith_match_ok hres] at h
          have same := sameContext_of_step_eq_child hs hres
          have message : after.message = evm.message :=
            same.message.trans ((message_incorporateChild _ _).trans keep)
          have := ih _ ((decreases running hs).2 child after used hres) _ _ _ h
            (message ▸ post.before _ _) rfl
          rwa [message] at this
  · simp only [running] at hrun
    subst hrun
    cases h
    exact pre.after

/-- A lifted result leaves the state as it is. -/
private theorem liftExcept_ok {α : Type} {x : Except EvmError α} {a : α} {s s' : Tracer}
    (h : (liftExcept x : StateT Tracer (Except EvmError) α) s = .ok (a, s')) : s' = s := by
  cases x <;> simp_all [liftExcept, throw, throwThe, MonadExceptOf.throw, StateT.lift,
    pure, StateT.pure, bind, Except.bind, Except.pure]

/-- A pure result leaves the state as it is. -/
private theorem pure_ok {α : Type} {a b : α} {s s' : Tracer}
    (h : (pure b : StateT Tracer (Except EvmError) α) s = .ok (a, s')) : s' = s := by
  simp_all [pure, StateT.pure, Except.pure]

/-- The match on a precompile run leaves the state as it is when it succeeds.

Its two branches that give a frame are pure, and its third throws. -/
private theorem precompile_state {β : Type} {x : Except EvmError (Option (Evm fork Nat))}
    {h_1 : (after : Evm fork Nat) → x = .ok (some after) → StateT Tracer (Except EvmError) β}
    {h_2 : x = .ok none → StateT Tracer (Except EvmError) β}
    {h_3 : (e : EvmError) → x = .error e → StateT Tracer (Except EvmError) β}
    (p1 : ∀ after e, ∃ v, h_1 after e = pure v) (p2 : ∀ e, ∃ v, h_2 e = pure v)
    (p3 : ∀ e he, h_3 e he = throw e)
    {s s' : Tracer} {b : β}
    (h : processMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β) x h_1 h_2
      h_3 s = .ok (b, s')) : s' = s := by
  rcases x with e | (_ | a)
  · rw [show processMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β)
      (.error e) h_1 h_2 h_3 = h_3 e rfl from rfl, p3] at h
    simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h
  · obtain ⟨v, hv⟩ := p2 rfl
    rw [show processMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β)
      (.ok none) h_1 h_2 h_3 = h_2 rfl from rfl, hv] at h
    exact pure_ok h
  · obtain ⟨v, hv⟩ := p1 a rfl
    rw [show processMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β)
      (.ok (some a)) h_1 h_2 h_3 = h_1 a rfl from rfl, hv] at h
    exact pure_ok h

/-- The match on a deposit of code leaves the state as it is when it succeeds. -/
private theorem deposit_state {β : Type} {x : Except EvmError (Evm fork Nat)}
    {h_1 : (e : EvmError) → x = .error e → StateT Tracer (Except EvmError) β}
    {h_2 : (after : Evm fork Nat) → x = .ok after → StateT Tracer (Except EvmError) β}
    (p1 : ∀ e he, h_1 e he = throw e) (p2 : ∀ after he, ∃ v, h_2 after he = pure v)
    {s s' : Tracer} {b : β}
    (h : processCreateMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β) x
      h_1 h_2 s = .ok (b, s')) : s' = s := by
  cases x with
  | error e =>
    rw [show processCreateMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β)
      (.error e) h_1 h_2 = h_1 e rfl from rfl, p1] at h
    simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h
  | ok a =>
    obtain ⟨v, hv⟩ := p2 a rfl
    rw [show processCreateMessageWith.match_1 fork (fun _ => StateT Tracer (Except EvmError) β)
      (.ok a) h_1 h_2 = h_2 a rfl from rfl, hv] at h
    exact pure_ok h

/-- A logged run of a message or a creation leaves a fresh logger as after its end. -/
private theorem process_after
    -- Take the gas of the message, the measure of the induction.
    (n : Nat) :
    -- The message has the gas `n`.
    ∀ message : Message fork, message.gas = n →
      -- A logged run of the message leaves a fresh logger as after the end of the message.
      (∀ state substate (meter : Nat) held tracer r tracer',
        processMessageWith (M := StateT Tracer (Except EvmError)) fork
          (fun event => modify (Tracer.observe config event)) message state substate
          meter held tracer = .ok (r, tracer') →
        Fresh config tracer → After config tracer' message.depth) ∧
      -- A logged run of the creation leaves a fresh logger as after the end of the creation.
      (∀ state substate (meter : Nat) held tracer r tracer',
        processCreateMessageWith (M := StateT Tracer (Except EvmError)) fork
          (fun event => modify (Tracer.observe config event)) message state substate
          meter held tracer = .ok (r, tracer') →
        Fresh config tracer → After config tracer' message.depth) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Nat) held tracer r tracer',
      processMessageWith (M := StateT Tracer (Except EvmError)) fork
        (fun event => modify (Tracer.observe config event)) message state substate
        meter held tracer = .ok (r, tracer') →
      Fresh config tracer → After config tracer' message.depth := by
    intro state substate meter held tracer r tracer' h fresh
    rw [processMessageWith] at h
    obtain ⟨⟨_, after⟩, h, same⟩ := Base.stateT_map_eq_ok h
    dsimp only at h same
    subst same
    by_cases ht : message.shouldTransferValue = true ∧ message.value ≠ 0
    all_goals
      first | simp only [ite_eq_left ht] at h | simp only [ite_eq_right ht] at h
      obtain ⟨⟨_, mid⟩, h1, hj⟩ := Base.stateT_bind_eq_ok h
      first | obtain rfl := liftExcept_ok h1 | obtain rfl := pure_ok h1
      cases hv : message.codeAddress.filter (isProtocolVerifier fork) with
      | some address =>
        simp only [hv] at hj
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true] at hj
          obtain rfl := pure_ok hj
          exact fresh.after _
        · simp only [hd] at hj
          obtain rfl := pure_ok hj
          exact fresh.after _
      | none =>
      simp only [hv] at hj
      cases hp : precompileAddress fork message with
      | some address =>
        simp only [hp] at hj
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true] at hj
          obtain rfl := pure_ok hj
          exact fresh.after _
        · simp only [hd] at hj
          obtain rfl := precompile_state (fun _ _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
            (fun _ _ => rfl) hj
          exact fresh.after _
      | none =>
        simp only [hp] at hj
        refine runFrameWith_after config (fun caller child lt t r t' hr hf => ?_) _ _ _ hj
          (fresh.before _ _ _)
        have lt' : child.gas < n := gas ▸ lt
        cases hc : child.target <;> simp only [hc] at hr
        · exact (ih _ lt' child rfl).2 _ _ _ _ _ _ _ hr hf
        · exact (ih _ lt' child rfl).1 _ _ _ _ _ _ _ hr hf
  refine ⟨call, fun state substate meter held tracer r tracer' h fresh => ?_⟩
  rw [processCreateMessageWith] at h
  obtain ⟨⟨_, mid⟩, h1, hrest⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := liftExcept_ok h1
  obtain ⟨⟨⟨evm, used⟩, mid'⟩, h2, hdep⟩ := Base.stateT_bind_eq_ok hrest
  have post := call _ _ _ _ _ _ _ h2 fresh
  dsimp only at hdep
  obtain rfl := deposit_state (fun _ _ => rfl) (fun _ _ => ⟨_, rfl⟩) hdep
  exact post

/-- A logged message of a transaction keeps the chain of a fresh logger. -/
private theorem processMessageCallWith_chained
    -- Take the chain id, the message, the state, the substate and the authorizations.
    (chainId : Nat) (message : Message fork)
    (state : State.TransactionState) (substate : Substate) (auths : List Authorization)
    -- Take the accounts whose first write is paid, the loggers before and after, and the output.
    (paid : Std.ExtTreeSet Address) {tracer tracer' : Tracer} {output : CallOutput}
    -- The logged message gives the output and the logger `tracer'`.
    (h : processMessageCallWith (Meter := Nat) (M := StateT Tracer (Except EvmError))
      (fun event => modify (Tracer.observe config event)) chainId message state
      substate auths paid (fun refund => modify (Tracer.authorize refund)) tracer =
        .ok (output, tracer'))
    -- The logger before the message is fresh.
    (fresh : Fresh config tracer) :
    -- In the final logs, a plain entry and the next, at one depth, differ in gas by its cost.
    Chained tracer'.logs := by
  rw [processMessageCallWith] at h
  revert h
  rcases prepareFirstFrame (Meter := Nat) chainId message state substate auths paid with
    ⟨e, read⟩ | first <;> intro h
  · by_cases aborts : e.aborts
    · simp [aborts, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h
    · simp only [aborts] at h
      obtain rfl := pure_ok h
      exact fresh.1
  · -- The refund of the authorizations leaves the entries as they were.
    obtain ⟨⟨_, tracer⟩, ha, h⟩ := Base.stateT_bind_eq_ok h
    cases ha
    replace fresh : Fresh config (Tracer.authorize first.refund _) := fresh
    revert h
    cases message.target <;> intro h <;> dsimp only at h
    all_goals
      obtain ⟨⟨⟨evm, used⟩, mid⟩, h1, h2⟩ := Base.stateT_bind_eq_ok h
      obtain rfl := pure_ok h2
      first
        | exact ((process_after config _ _ rfl).1 _ _ _ _ _ _ _ h1 fresh).1
        | exact ((process_after config _ _ rfl).2 _ _ _ _ _ _ _ h1 fresh).1

end Run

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
  have fresh : Fresh config {} := ⟨fun i hi => by simp at hi, .inr fun _ hb => by simp at hb⟩
  unfold traceRun at h
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt early
  rw [processTransactionWith, withForkMeter, ite_eq_right pre, runTransactionWith] at h
  obtain ⟨⟨_, t1⟩, h1, h⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := liftExcept_ok h1
  obtain ⟨⟨_, t2⟩, h2, h⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := liftExcept_ok h2
  obtain ⟨⟨_, t3⟩, h3, h⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := liftExcept_ok h3
  obtain ⟨⟨_, t4⟩, h4, h⟩ := Base.stateT_bind_eq_ok h
  have chained := processMessageCallWith_chained config _ _ _ _ _ _ h4 fresh
  dsimp only at h
  obtain ⟨⟨⟨_, _⟩, t5⟩, h5, h6⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := liftExcept_ok h5
  dsimp only at h6
  obtain ⟨⟨_, t7⟩, h7, h8⟩ := Base.stateT_bind_eq_ok h6
  obtain rfl := liftExcept_ok h7
  obtain rfl := pure_ok h8
  exact chained i hi depth ⟨plain, ok⟩

end EthLib.Execution.Rpc
