module

public import EthLib.Execution.Proofs.Rpc.TraceGas
import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
import EthLib.Execution.Proofs.Evm.OpTables.Covers
import EthLib.Execution.Proofs.Transactions.FirstFrame
import EthLib.Execution.Proofs.Transactions.Observe
import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: state gas spill between consecutive opcode trace entries

From Glamsterdam, the spill change accounts for the gas residual between consecutive trace entries.

Source: EIP-8037 and `Execution.Rpc.Trace`.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib EthLib.Execution EthLib.Execution.Rpc
open EthLib.Base EthLib.Execution.Blocks EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.State (BlockState)

variable {fork : Fork}

private abbrev calls : List String :=
  ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"]

private theorem message_name {op : Op} {f : Evm fork StateGasMeter → _}
    (h : messageInstruction fork op = some f) : opMnemonic fork op ∈ calls := by
  cases op <;> simp [messageInstruction, callInstruction, callInstructionFor,
    createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, opMnemonic, calls] at h ⊢

private theorem store_name {op : Op} (h : opMnemonic fork op = "SSTORE") : op = .sstore := by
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

private theorem dispatch {v : Evm fork StateGasMeter} {r : StepResult fork StateGasMeter}
    (hs : step fork v = .ok r) :
    (v.code.size ≠ 0 ∧ mnemonicOf fork (stepByte v) (stepOp v) ∈ calls) ∨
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
    cases hf : instruction (Meter := StateGasMeter) fork op <;> simp only [hf] at hs
    · cases hm : messageInstruction (Meter := StateGasMeter) fork op <;> simp only [hm] at hs
      · cases hs
      exact .inl ⟨by omega, by simp [stepOp, hpc, hop, mnemonicOf, message_name hm]⟩
    · rename_i f
      obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
      exact .inr ⟨op, f, w, by simp [stepOp, hpc, hop], hf, hr, h.symm⟩
  · rename_i hpc
    obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
    exact .inr ⟨.stop, stopStep, w, by simp [stepOp, hpc], rfl, hr, h.symm⟩

private theorem spill_rules : ChargeRules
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

private theorem no_spill {v w : Evm fork StateGasMeter} {op f}
    (hf : instruction fork op = some f) (h : f v = .ok w)
    (go : w.running = true) (notStore : op ≠ .sstore) : w.gas.spill = v.gas.spill := by
  have R := spill_rules (fork := fork)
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


-- A fill excludes a refill, so the charge sees the initial reservoir.
private theorem spill_math {a b : StateGasMeter} {fill back cost : Nat}
    -- Both the charge and the refill fit within the price of one slot.
    (fits : fill ≤ GasCosts.STORAGE_SET_STATE_GAS) (pays : back ≤ GasCosts.STORAGE_SET_STATE_GAS)
    -- A single write cannot both create and clear a slot.
    (exclusive : fill = 0 ∨ back = 0)
    -- The meter refills first, pays the execution cost and then pays for state.
    (h : StateGasMeter.chargeState
      { a.refill back with gasLeft := (a.refill back).gasLeft - cost } fill = .ok b) :
    -- The change in spill is bounded and uses the pools from before the write.
    let d := (b.spill : Int) - a.spill
    d.natAbs ≤ GasCosts.STORAGE_SET_STATE_GAS ∧
      d = ((fill - a.reservoir : Nat) : Int) - min back a.spill := by
  unfold StateGasMeter.chargeState at h
  split at h
  · cases h; simp only [StateGasMeter.refill] at *; omega
  · split at h
    · cases h; simp only [StateGasMeter.refill] at *; omega
    · cases h

private theorem spill_slot {v w : Evm fork StateGasMeter}
    {o c n : U256} {cost : Nat} {paid : Evm fork StateGasMeter}
    -- The execution charge follows the refill.
    (hc : chargeGas (refillStateGas v (sstoreStateRefill fork o c n)) cost = .ok paid)
    -- The state charge succeeds.
    (hs : chargeStateGas paid (sstoreStateGas fork o c n) = .ok w) :
    -- Only the portions outside the reservoir change the spill.
    let d := (w.gas.spill : Int) - v.gas.spill
    d.natAbs ≤ GasCosts.STORAGE_SET_STATE_GAS ∧
      d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
        min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
  obtain ⟨meter, h, heq⟩ := Base.bind_ok_iff.mp hs
  cases heq
  refine spill_math (a := v.gas) (b := meter) (cost := cost) ?_ ?_ ?_ h
  · rw [sstoreStateGas_eq]; split <;> omega
  · rw [sstoreStateRefill_eq]; split <;> omega
  · rw [sstoreStateGas_eq, sstoreStateRefill_eq]; split <;> split <;> grind

private theorem spill_store {v w : Evm fork StateGasMeter}
    -- The write leaves a running frame.
    (h : sstoreStep v = .ok w) (go : w.running = true) :
    -- The change in spill fits within the state price of one new slot.
    let d := (w.gas.spill : Int) - v.gas.spill
    d.natAbs ≤ GasCosts.STORAGE_SET_STATE_GAS ∧
    -- The key and new value come from the stack before the write.
    ∃ k n rest, v.stack.val = k :: n :: rest ∧
      -- Read the original and current values before the step.
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      -- Subtract the part of the refill that returns to execution gas.
      d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
        min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have g2 := (gas_popWord h2).trans (gas_popWord h1)
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · have eq := spill_slot h4 h5
    simp only [recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message] at eq
    exact ⟨eq.1, k, n, _, by rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1], eq.2⟩
  · cases go

private def Source (x : StructLog) (v w : Evm fork StateGasMeter) : Prop :=
  v.running = true ∧ step fork v = .ok (.next w) ∧
  x.gas = v.gas.gasLeft ∧ x.gasCost = stepCost v (.ok (.next w)) ∧
  stepError (.ok (.next w) : Except EvmError (StepResult fork StateGasMeter)) = none ∧
  x.op = mnemonicOf fork (stepByte v) (stepOp v)

private theorem correct {v w : Evm fork StateGasMeter} {x y : StructLog}
    -- The first entry records a step other than a call or creation.
    (source : Source x v w) (plain : x.op ∉ calls)
    -- The second entry reports the gas of the running successor.
    (go : w.running = true) (gas : y.gas = w.gas.gasLeft) :
    -- The difference left after the logged cost measures the change in spill.
    let d := (x.gas : Int) - y.gas - x.gasCost
    d = (w.gas.spill : Int) - v.gas.spill ∧ d.natAbs ≤ GasCosts.STORAGE_SET_STATE_GAS ∧
    -- Only a storage write can leave a difference.
    (x.op ≠ "SSTORE" → d = 0) ∧
    -- For a write, recover the inputs that determine the state charge and refill.
    (x.op = "SSTORE" → ∃ k n rest, v.stack.val = k :: n :: rest ∧
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
        min (sstoreStateRefill fork o c n) v.gas.spill) := by
  obtain ⟨run, hs, hx, cost, err, name⟩ := source
  rw [name] at plain ⊢
  rcases dispatch hs with ⟨-, bad⟩ | ⟨op, f, w', hop, hf, hr, he⟩
  · contradiction
  cases he
  have outside : op ∉ [.call, .callcode, .delegatecall, .staticcall, .create, .create2] := by
    rw [hop] at plain
    intro mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mnemonicOf, opMnemonic, calls] at plain
  rw [stepCost_next hop outside err] at cost
  have le := gasHeld_le_of_measure_lt (a := v) (b := w) (step_decreases fork run hs)
  have hd : (x.gas : Int) - y.gas - x.gasCost = (w.gas.spill : Int) - v.gas.spill := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at cost le
    omega
  dsimp only
  rw [hd, hop, mnemonicOf]
  by_cases store : op = .sstore
  · subst op
    have eq : f = sstoreStep := Option.some.inj hf.symm
    subst f
    obtain ⟨bound, formula⟩ := spill_store hr go
    exact ⟨rfl, bound, fun bad => absurd rfl bad, fun _ => formula⟩
  · rw [no_spill hf hr go store, Int.sub_self]
    exact ⟨rfl, by simp, fun _ => rfl, fun eq => absurd (store_name eq) store⟩

private abbrev PairState (fork : Fork) := Tracer × List (RunEvent fork StateGasMeter)

private def recordBoth (cfg : TraceConfig) (e : RunEvent fork StateGasMeter) (s : PairState fork) :
    PairState fork := (Tracer.observe cfg e s.1, s.2 ++ [e])

private def seen (s : PairState fork) := s.2.filter (fun e => countSteps e 0 == 1)

private def Edges (logs : Array StructLog) (l : List (RunEvent fork StateGasMeter)) : Prop :=
  ∀ i x y, logs[i]? = some x → logs[i+1]? = some y → x.depth = y.depth →
    x.error = none → x.op ∉ calls → ∃ v w z,
      l[i]? = some (.step v (.ok (.next w))) ∧ l[i+1]? = some (.step w z) ∧
      Source x v w ∧ w.running = true ∧ y.gas = w.gas.gasLeft

private theorem extend_edges {logs : Array StructLog} {l : List (RunEvent fork StateGasMeter)}
    (h : Edges logs l) (tail : List (RunEvent fork StateGasMeter)) : Edges logs (l ++ tail) := by
  intro i x y hx hy hd he hp
  obtain ⟨v, w, z, hv, hw, hr⟩ := h i x y hx hy hd he hp
  exact ⟨v, w, z, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose).trans hv,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).choose).trans hw, hr⟩

/-- Until the log fills, its length counts the visible steps.

If its last entry has no error and is no call or creation, that entry must satisfy `p`.

Once the log fills, only the pairs already in the log matter. -/
private def Ready (cfg : TraceConfig) (s : PairState fork) (p : Nat → StructLog → Prop) : Prop :=
  Edges s.1.logs (seen s) ∧ ((cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size) ∨
    s.1.logs.size = (seen s).length ∧ ∀ i x, i + 1 = s.1.logs.size → s.1.logs[i]? = some x →
      x.error = none → x.op ∉ calls → p i x)

/-- A deeper entry can precede a resumed caller.

At equal depth the last plain step must have produced this very frame. -/
private def Pending (s : PairState fork) (v : Evm fork StateGasMeter) (i : Nat)
    (x : StructLog) : Prop :=
  v.message.depth + 1 < x.depth ∨ (x.depth = v.message.depth + 1 ∧ v.code.size ≠ 0 ∧
    ∃ u, (seen s)[i]? = some (.step u (.ok (.next v))) ∧ Source x u v)

private theorem weaken {cfg : TraceConfig} {s : PairState fork} {p q : Nat → StructLog → Prop}
    (h : Ready cfg s p) (imp : ∀ i x, p i x → q i x) : Ready cfg s q :=
  ⟨h.1, h.2.imp id fun g => ⟨g.1, fun i x a b c d => imp i x (g.2 i x a b c d)⟩⟩

private theorem record_fields (cfg : TraceConfig) (s : PairState fork) (v : Evm fork StateGasMeter)
    (r : Except EvmError (StepResult fork StateGasMeter))
    (nonempty : v.code.size ≠ 0) (space : ¬(cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size)) :
    ∃ x, (recordBoth cfg (.step v r) s).1.logs = s.1.logs.push x ∧
      x.gas = v.gas.gasLeft ∧ x.gasCost = stepCost v r ∧ x.depth = v.message.depth + 1 ∧
      x.error = stepError r ∧ x.op = mnemonicOf fork (stepByte v) (stepOp v) := by
  simp only [recordBoth, Tracer.observe, Tracer.record, nonempty, false_or, space, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emit {cfg : TraceConfig} {s : PairState fork} {v : Evm fork StateGasMeter}
    {r : Except EvmError (StepResult fork StateGasMeter)} {p : Nat → StructLog → Prop}
    -- The next step starts in a running frame that fits the last entry.
    (h : Ready cfg s (Pending s v)) (run : v.running = true)
    -- Empty code gives no entry and cannot follow a step of this frame.
    (skip : v.code.size = 0 → ∀ i x, v.message.depth + 1 < x.depth → p i x)
    -- A new last entry must satisfy the next condition on the log.
    (last : ∀ i x, x.gas = v.gas.gasLeft → x.gasCost = stepCost v r →
      x.depth = v.message.depth + 1 → stepError r = none →
      x.op = mnemonicOf fork (stepByte v) (stepOp v) → x.op ∉ calls → v.code.size ≠ 0 →
      (seen (recordBoth cfg (.step v r) s))[i]? = some (.step v r) → p i x) :
    -- Every pair remains linked, including the pair that ends in the new entry.
    Ready cfg (recordBoth cfg (.step v r) s) p := by
  by_cases empty : v.code.size = 0
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, empty]
    have same : seen (recordBoth cfg (.step v r) s) = seen s := by
      simp [recordBoth, seen, countSteps]; simpa using empty
    unfold Ready
    rw [logs, same]
    exact weaken h fun i x a => skip empty i x (a.resolve_right fun b => b.2.1 empty)
  have next : seen (recordBoth cfg (.step v r) s) = seen s ++ [.step v r] := by
    simp [recordBoth, seen, countSteps]; simpa using empty
  by_cases full : cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, full]
    unfold Ready
    rw [logs, next]
    exact ⟨extend_edges h.1 _, .inl full⟩
  obtain ⟨length, prev⟩ := h.2.resolve_left full
  obtain ⟨e, logs, gas, cost, depth, err, name⟩ := record_fields cfg s v r empty full
  have atEnd : (seen (recordBoth cfg (.step v r) s))[s.1.logs.size]? = some (.step v r) := by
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
      rcases prev i x eq hx he hp with bad | ⟨-, -, u, hu, source⟩
      · omega
      rw [next] at atEnd
      exact ⟨u, v, r, (List.getElem?_append_left (by omega)).trans hu, eq.symm ▸ atEnd,
        source, run, gas⟩
    · exact extend_edges h.1 _ i x y hx hy hd he hp
  · intro i x hi hx he hp
    rw [Array.size_push, Nat.succ.injEq] at hi
    subst i
    rw [Array.getElem?_push, ite_eq_left rfl] at hx
    cases hx
    exact last _ _ gas cost depth (err.symm.trans he) name hp empty atEnd

private theorem next_ready {cfg : TraceConfig} {s : PairState fork} {v w : Evm fork StateGasMeter}
    (h : Ready cfg s (Pending s v)) (run : v.running = true)
    (hs : step fork v = .ok (.next w)) :
    let t := recordBoth cfg (.step v (.ok (.next w))) s
    Ready cfg t (Pending t w) := by
  have keep := stepRules_messageCode.step hs
  apply emit h run
  · intro _ i x lt
    exact .inl (by rw [keep.1]; exact lt)
  · intro i x gas cost depth err name _ code event
    exact .inr ⟨by rw [keep.1]; exact depth, by rw [keep.2]; exact code,
      v, event, run, hs, gas, cost, err, name⟩

private theorem child_ready {cfg : TraceConfig} {s : PairState fork}
    {v caller : Evm fork StateGasMeter} {message resume}
    (h : Ready cfg s (Pending s v)) (run : v.running = true)
    (hs : step fork v = .ok (.child caller message resume)) :
    Ready cfg (recordBoth cfg (.step v (.ok (.child caller message resume))) s)
      (fun _ _ => False) := by
  rcases dispatch hs with ⟨code, op⟩ | ⟨_, _, _, -, -, -, bad⟩
  · refine emit h run (fun empty => absurd empty code) ?_
    intro i x _ _ _ _ name outside _ _
    exact outside (name.symm ▸ op)
  · cases bad

private theorem ready_end {cfg : TraceConfig} {s : PairState fork} {p : Nat → StructLog → Prop}
    (h : Ready cfg s p) (child : Evm fork StateGasMeter) :
    Ready cfg (recordBoth cfg (.ended child) s) p := by
  simpa [Ready, recordBoth, Tracer.observe, seen, countSteps] using h

-- Keep the dependent case split local to the proof.
private theorem frame_cases {α : Type} {x : Except EvmError (StepResult fork StateGasMeter)}
    -- Keep the step result as an argument of the branch selector.
    {pick : ∀ r : Except EvmError (StepResult fork StateGasMeter),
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

-- A child returns at a strictly greater displayed depth than its caller.
private theorem frame (cfg : TraceConfig) {bound : Nat}
    {runChild : MessageRunnerIn (StateT (PairState fork) (Except EvmError))
      fork StateGasMeter bound}
    -- Until the log fills, a child leaves no eligible last entry at its caller's depth.
    (children : ∀ caller (message : Message fork) lt s r,
      Ready cfg s (fun _ _ => False) →
      runChild caller message lt s = .ok r → Ready cfg r.2 (fun _ x => message.depth < x.depth))
    -- The frame holds at most the gas bound.
    (v : Evm fork StateGasMeter) (within : GasMeter.gasHeld v.gas ≤ bound)
    -- The log is ready for this step.
    {s : PairState fork} (pre : Ready cfg s (Pending s v))
    {r : { w : Evm fork StateGasMeter // GasMeter.gasHeld w.gas ≤ bound } × PairState fork}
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
      refine emit pre running (fun _ _ _ lt => by omega) ?_
      intro i x _ _ _ err; cases err
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      have same : w.message = v.message := (stepRules_messageCode.step hs).1
      have post := ih _ (step_decreases fork running hs) w _
        (next_ready pre running hs) run rfl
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
      have back := children _ _ _ _ _ (child_ready pre running hs) hr
      rw [depth_of_step_eq_child hs] at back
      have done' := ready_end back child
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact weaken done' fun i x lt => by omega
      | ok w =>
        rw [runFrameWith_match_ok hres] at run
        have same : w.message = v.message := by
          rcases stepRules_messageCode.toFrameStepRules.step (C := fun _ _ _ => True)
            (fun _ => ⟨message_incorporateChild _ _, code_incorporateChild _ _⟩) hs with
            ⟨_, _, hne, _⟩ | ⟨-, hkeep⟩
          · cases hne
          · exact (hkeep.2 _ _ hres trivial).1
        have post := ih _ ((step_decreases fork running hs).2 child _ used hres) w _
          (weaken done' fun i x lt => .inl (by rw [same]; exact lt))
          run rfl
        rwa [same] at post
  · simp only [running] at hm
    subst hm
    cases run
    refine weaken pre fun i x hx => ?_
    rcases hx with lt | ⟨eq, -⟩ <;> omega

private theorem lift_ok {α β σ : Type} {x : Except EvmError α}
    {g : α → StateT σ (Except EvmError) β} {s : σ} {r : β × σ}
    (h : (liftExcept x >>= g) s = .ok r) : ∃ a, x = .ok a ∧ g a s = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem process (cfg : TraceConfig) (n : Nat) :
    -- The message has the induction gas.
    ∀ m : Message fork, m.gas = n →
      -- Unless the log fills, its last eligible entry is at this depth or deeper.
      (∀ st sub (gas : StateGasMeter) held s r, Ready cfg s (fun _ _ => False) →
        processMessageWith (M := StateT (PairState fork) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ x => m.depth < x.depth)) ∧
      -- The same holds for creation, including code deposit.
      (∀ st sub (gas : StateGasMeter) held s r, Ready cfg s (fun _ _ => False) →
        processCreateMessageWith (M := StateT (PairState fork) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ x => m.depth < x.depth)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m size
  have call : ∀ st sub (gas : StateGasMeter) held s r, Ready cfg s (fun _ _ => False) →
      processMessageWith (M := StateT (PairState fork) (Except EvmError)) fork
        (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
      Ready cfg r.2 (fun _ x => m.depth < x.depth) := by
    intro st sub gas held s r fresh h
    have done' : Ready cfg s (fun _ x => m.depth < x.depth) := weaken fresh fun _ _ a => a.elim
    rw [processMessageWith] at h
    obtain ⟨r', run, hr⟩ := Base.stateT_map_eq_ok h
    rw [hr]
    dsimp only at run
    split at run
    case' isTrue => obtain ⟨_, -, run⟩ := lift_ok run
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
        refine frame cfg (bound := m.gas) ?_ _ held (weaken fresh fun _ _ a => a.elim) run
        intro caller child lt t b start running
        have rec' := ih _ (size ▸ lt : child.gas < n) child rfl
        cases ht : child.target <;> simp only [ht] at running
        · exact rec'.2 _ _ _ _ _ _ start running
        · exact rec'.1 _ _ _ _ _ _ start running
  refine ⟨call, ?_⟩
  intro st sub gas held s r fresh h
  rw [processCreateMessageWith] at h
  obtain ⟨_, -, h⟩ := lift_ok h
  obtain ⟨⟨⟨evm, used⟩, mid⟩, body, dep⟩ := Base.stateT_bind_eq_ok h
  dsimp only at dep
  cases hd : depositCode fork st evm with
  | error e => rw [processCreateMessageWith_match_error hd] at dep; cases dep
  | ok w =>
    rw [processCreateMessageWith_match_ok hd] at dep
    cases dep
    exact call _ _ _ _ _ (⟨evm, used⟩, mid) fresh body

private def auth (n : Nat) (s : PairState fork) : PairState fork := (Tracer.authorize n s.1, s.2)

private theorem first_edges {cfg : TraceConfig} {m : Message fork} {id st sub a paid}
    {r : CallOutput × PairState fork}
    (run : processMessageCallWith (Meter := StateGasMeter)
      (M := StateT (PairState fork) (Except EvmError)) (fun e => modify (recordBoth cfg e))
      id m st sub a paid (fun n => modify (auth n)) ({}, []) = .ok r) :
    Edges r.2.1.logs (seen r.2) := by
  have fresh : Ready cfg (({}, []) : PairState fork) (fun _ _ => False) :=
    ⟨by intro i x y h; simp at h, .inr ⟨rfl, by intro i x h; simp at h⟩⟩
  rw [processMessageCallWith] at run
  rcases hp : prepareFirstFrame (Meter := StateGasMeter) id m st sub a paid with ⟨e, read⟩ | first
  · rw [hp] at run
    by_cases aborts : e.aborts <;>
      simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        bind, Except.bind, Except.pure] at run
    subst run
    exact fresh.1
  · rw [hp] at run
    have both := process cfg first.message.gas first.message rfl
    have initial : Ready cfg (auth first.refund (({}, []) : PairState fork))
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

private theorem transaction_edges {cfg : TraceConfig} {env : BlockEnvironment fork}
    {block : BlockState} {inc : Included} {tx : Transaction} {pc : Address → Option Address}
    {lifted : LiftedRules} {r : TransactionOutput × PairState fork}
    (h : runTransactionWith StateGasMeter (M := StateT (PairState fork) (Except EvmError))
      (fun e => modify (recordBoth cfg e)) env block inc tx pc lifted
      (fun n => modify (auth n)) ({}, []) = .ok r) : Edges r.2.1.logs (seen r.2) := by
  rw [runTransactionWith] at h
  obtain ⟨target, -, h⟩ := lift_ok h
  obtain ⟨st, -, h⟩ := lift_ok h
  obtain ⟨m, hm, h⟩ := lift_ok h
  obtain ⟨⟨_, mid⟩, body, h⟩ := Base.stateT_bind_eq_ok h
  have edges := first_edges body
  obtain ⟨_, -, h⟩ := lift_ok h
  obtain ⟨_, -, h⟩ := lift_ok h
  cases h
  exact edges

/-- From Glamsterdam, the spill explains the gas difference at adjacent steps of one frame. -/
theorem traceRun_gas_spill {fork : Fork} (late : fork ≥ .glamsterdam) (cfg : TraceConfig)
    {env : BlockEnvironment fork} {block : BlockState} {inc : Included} {tx : Transaction}
    {pc : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput} {t : Tracer}
    -- The opcode logger returns an output and its trace.
    (h : traceRun cfg env block inc tx pc lifted = .ok (out, t)) :
    -- Record every event of the same run, including message ends, without imposing the log limit.
    let Event := RunEvent fork StateGasMeter
    let Observer := StateT (List Event) (Except EvmError)
    ∃ events : List Event,
      (runTransactionWith StateGasMeter (M := Observer)
        (fun e => modify (fun es : List Event => es ++ [e])) env block inc tx pc lifted).run [] =
        .ok (out, events) ∧
      -- The logger skips empty code and message ends.
      let l := events.filter (fun e => countSteps e 0 == 1)
      let entry := fun i : Nat => l[i]?
      -- Take any two consecutive entries at the same depth.
      ∀ (i : Nat) (x y : StructLog), t.logs[i]? = some x → t.logs[i+1]? = some y →
        x.depth = y.depth → x.error = none →
        -- The first step has no error and does not call or create a contract.
        x.op ∉ ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"] →
        -- The frames at the two indices are the input and the running output of one step.
        ∃ (v w : Evm fork StateGasMeter) (z : Except EvmError (StepResult fork StateGasMeter)),
          entry i = some (.step v (.ok (.next w))) ∧ entry (i+1) = some (.step w z) ∧
          -- The second step starts in the running successor of the first.
          step fork v = .ok (.next w) ∧ w.running = true ∧
          -- The displayed gas is the execution gas in the two frames.
          x.gas = v.gas.gasLeft ∧ y.gas = w.gas.gasLeft ∧
          -- The signed residual can be negative when a slot returns gas to the frame.
          let d := (x.gas : Int) - y.gas - x.gasCost
          d = (w.gas.spill : Int) - v.gas.spill ∧ d.natAbs ≤ GasCosts.STORAGE_SET_STATE_GAS ∧
          -- Only a storage write can leave a nonzero difference.
          (x.op ≠ "SSTORE" → d = 0) ∧
          -- A charge draws on the reservoir first and a refill repays at most the spill.
          (x.op = "SSTORE" → ∃ (k n : U256) (rest : List U256), v.stack.val = k :: n :: rest ∧
            let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
            let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
            d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
              min (sstoreStateRefill fork o c n) v.gas.spill) := by
  unfold traceRun at h
  rw [processTransactionWith, withForkMeter, ite_eq_left late] at h
  -- The authorization refund belongs to the tracer only.
  have first := runTransactionWith_map (Meter := StateGasMeter) Prod.fst (recordBoth cfg)
    (Tracer.observe cfg) (fun _ _ => rfl) auth Tracer.authorize (fun _ _ => rfl)
    env block inc tx pc lifted ({}, [])
  have second := runTransactionWith_map (Meter := StateGasMeter) Prod.snd (recordBoth cfg)
    (fun e es => es ++ [e]) (fun _ _ => rfl) auth (fun _ es => es) (fun _ _ => rfl)
    env block inc tx pc lifted ({}, [])
  have found := first.trans h
  obtain ⟨⟨output, tracer, events⟩, run, heq⟩ := Base.map_ok_iff.mp found
  cases heq
  intro Event Observer
  refine ⟨events, ?_, ?_⟩
  · rw [run] at second
    exact second.symm
  · intro l entry i x y hx hy hd he hp
    obtain ⟨v, w, z, hv, hw, src, go, gas⟩ := transaction_edges run i x y hx hy hd he hp
    exact ⟨v, w, z, hv, hw, src.2.1, go, src.2.2.1, gas, correct src hp go gas⟩

end EthLib.Execution.Rpc
