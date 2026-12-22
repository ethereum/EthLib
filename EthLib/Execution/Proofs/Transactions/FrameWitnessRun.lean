module

public import EthLib.Execution.Proofs.Transactions.FrameWitness
public import EthLib.Execution.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameProcess
public import EthLib.Execution.Proofs.Transactions.FirstFrame
import EthLib.Execution.Evm.Instructions.FrameData
import EthLib.Execution.Evm.Machine.FrameGas
import EthLib.Execution.Proofs.Evm.Call.MessageCall
import EthLib.Execution.Proofs.Evm.FrameApproval
import EthLib.Execution.Proofs.Evm.Instructions.MemoryData
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.Logic.Reach
import EthLib.Execution.Proofs.Evm.Logic.Symbolic
import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: proof-frame witness invariance of frame transactions

Replacing proof-frame data while keeping length and claim leaves frame transactions unchanged.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
  EthLib.Execution.FrameTransactions

/-- A running frame of the run from `e0`: only pc, stack, gas and memory move.

Memory is explicit, because the code builds the claim slice in it. -/
private def St (e0 : Evm .hegota FrameGasMeter) (pc : Nat) (s : List U256) (g : Nat)
    (mem : ByteArray) (e : Evm .hegota FrameGasMeter) : Prop :=
  e.pc = pc ∧ e.stack.val = s ∧ e.gas = { e0.gas with gasLeft := g } ∧ e.running = true ∧
    e.error = none ∧ e.code = e0.code ∧ e.validJumpDestinations = e0.validJumpDestinations ∧
    e.message = e0.message ∧ e.output = e0.output ∧ e.returnData = e0.returnData ∧
    e.state = e0.state ∧ e.substate = e0.substate ∧ e.memory = mem

private theorem St.step {e0 e e' : Evm .hegota FrameGasMeter} {pc : Nat} {s : List U256}
    {g : Nat} {mem : ByteArray} {byte : UInt8} {op : Op}
    {run : Evm .hegota FrameGasMeter → Except EvmError (Evm .hegota FrameGasMeter)}
    (hst : St e0 pc s g mem e) (hlt : pc < e0.code.size) (hb : e0.code[pc] = byte)
    (hdec : Op.ofByte .hegota byte = some op) (hpure : e0.message.txEnv.pure = false)
    (hi : instruction .hegota op = some run) (ok : run e = .ok e') :
    Step .hegota e e' := by
  obtain ⟨hpc, -, -, hrun, -, hcode, -, hmsg, -⟩ := hst
  refine Step.of_code hrun hcode hpc hlt hb hdec hi (fun h => ?_) ok
  rw [hmsg, hpure] at h
  cases h

/-- A step whose instruction fails is the failing step of the loop. -/
private theorem stepError {e0 e : Evm .hegota FrameGasMeter} {pc : Nat} {s : List U256}
    {g : Nat} {mem : ByteArray} {byte : UInt8} {op : Op} {err : EvmError}
    {runOp : Evm .hegota FrameGasMeter → Except EvmError (Evm .hegota FrameGasMeter)}
    (hst : St e0 pc s g mem e) (hlt : pc < e0.code.size) (hb : e0.code[pc] = byte)
    (hdec : Op.ofByte .hegota byte = some op) (hpure : e0.message.txEnv.pure = false)
    (hi : instruction .hegota op = some runOp) (bad : runOp e = .error err) :
    step .hegota e = .error err := by
  have hpc : e.pc = pc := hst.1
  have hcode : e.code = e0.code := hst.2.2.2.2.2.1
  have hmsg : e.message = e0.message := hst.2.2.2.2.2.2.2.1
  obtain ⟨pc', stk, mem', code, vjd, gas, running, msg, out, rd, state, sub, err'⟩ := e
  simp only at hpc hcode hmsg bad ⊢
  subst hpc hcode hmsg
  unfold step stepWith
  rw [dite_eq_left hlt, hb]
  dsimp only
  rw [hdec]
  dsimp only
  rw [hpure]
  rw [hi]
  dsimp only
  rw [bad]
  rfl

private theorem St.cast {e0 e : Evm .hegota FrameGasMeter} {pc pc' g g' : Nat}
    {s s' : List U256} {mem mem' : ByteArray} (h : St e0 pc s g mem e) (hp : pc = pc')
    (hs : s = s') (hg : g = g') (hm : mem = mem') :
    St e0 pc' s' g' mem' e := by
  subst hp hs hg hm
  exact h

private theorem cost_push : GasCosts.OPCODE_PUSH = 3 := rfl
private theorem cost_push0 : GasCosts.OPCODE_PUSH0 = 2 := rfl
private theorem cost_hasclaim : GasCosts.OPCODE_HASCLAIM = 3 := rfl
private theorem cost_hasclaim_word : GasCosts.OPCODE_HASCLAIM_PER_WORD = 3 := rfl
private theorem cost_calldataload : GasCosts.OPCODE_CALLDATALOAD = 3 := rfl
private theorem cost_mstore : GasCosts.OPCODE_MSTORE_BASE = 3 := rfl

private theorem available_some {α : Type} (a : α) : available (some a) = .ok a := rfl

/-- A charge that the gas left covers gives the frame with the gas drawn.

Stated here so that no tactic has to enter the charge of the meter. -/
private theorem charge_ok (e : Evm .hegota FrameGasMeter) (c : Nat) (h : ¬ e.gas.gasLeft < c) :
    -- Resulting execution property.
    chargeGas e c = .ok { e with gas := { e.gas with gasLeft := e.gas.gasLeft - c } } := by
  delta chargeGas
  rw [show (GasMeter.charge e.gas c : Except EvmError FrameGasMeter) =
    .ok { e.gas with gasLeft := e.gas.gasLeft - c } from ite_eq_right h]
  rfl

/-- A map over a successful `Except` is the map of its value.

Stated here so that no tactic has to open the match of `Except.map`. -/
private theorem map_ok {α β : Type} (f : α → β) (a : α) :
    -- Resulting execution property.
    (f <$> (Except.ok a : Except EvmError α)) = Except.ok (f a) := rfl

/-- `Except.map` over a successful `Except` is the map of its value. -/
private theorem except_map_ok {α β : Type} (f : α → β) (a : α) :
    Except.map f (Except.ok a : Except EvmError α) = Except.ok (f a) := rfl

private theorem run_push {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {s : List U256}
    {mem : ByteArray} {n : Fin 33} {w : U256} (hst : St e0 pc s g mem e) (hn : n ≠ 0)
    (hpd : pushData e0.code pc n = w) (hg : 3 ≤ g) (hlen : s.length < STACK_LIMIT) :
    ∃ e', pushN n e = .ok e' ∧ St e0 (pc + (1 + n.val)) (w :: s) (g - 3) mem e' := by
  have hne : s.length ≠ STACK_LIMIT := by omega
  obtain ⟨pc', ⟨st, hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state, sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hng : ¬ g < 3 := by omega
  simp [pushN, chargeGas, GasMeter.charge, cost_push, pushWord, Stack.push, advance, St, bind,
    Except.bind, hn, hng, hne, hpd, pure, Except.pure]

private theorem run_push0 {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {s : List U256}
    {mem : ByteArray} (hst : St e0 pc s g mem e) (hpd : pushData e0.code pc 0 = 0) (hg : 2 ≤ g)
    (hlen : s.length < STACK_LIMIT) :
    ∃ e', pushN 0 e = .ok e' ∧ St e0 (pc + 1) (0 :: s) (g - 2) mem e' := by
  have hne : s.length ≠ STACK_LIMIT := by omega
  obtain ⟨pc', ⟨st, hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state, sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hng : ¬ g < 2 := by omega
  simp [pushN, chargeGas, GasMeter.charge, cost_push0, pushWord, Stack.push, advance, St, bind,
    Except.bind, hng, hne, hpd, pure, Except.pure]

private theorem run_calldataload {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {off w : U256}
    {r : List U256} {mem : ByteArray} (hst : St e0 pc (off :: r) g mem e) (hg : 3 ≤ g)
    (hw : loadWord e0.message.calldata off.toNat 32 = w) :
    ∃ e', calldataloadStep e = .ok e' ∧ St e0 (pc + 1) (w :: r) (g - 3) mem e' := by
  obtain ⟨pc', ⟨st, hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state, sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hne : r.length ≠ STACK_LIMIT := by simp only [List.length_cons] at hstk; omega
  delta calldataloadStep
  simp [popWord, Stack.pop, chargeGas, GasMeter.charge, cost_calldataload, hw, pushWord,
    Stack.push, advance, St, bind, Except.bind, show ¬ g < 3 by omega, hne, pure, Except.pure]

/-- A word write at a 32-byte aligned offset writes its bytes and keeps the rest of memory. -/
private theorem extend_word_end {mem : ByteArray} {start : U256} (hal : start.toNat = mem.size)
    (hmod : mem.size % 32 = 0) :
    extendMemory mem.size [(start, (32 : U256))] =
      { cost := memoryGasCost (mem.size + 32) - memoryGasCost mem.size, expandBy := 32 } := by
  have hc : ceil32 mem.size = mem.size := by
    unfold ceil32
    rw [ite_eq_left (show mem.size % WORD_BYTES = 0 from hmod)]
  have hc' : ceil32 (start.toNat + 32) = mem.size + 32 := by
    unfold ceil32
    rw [ite_eq_left (show (start.toNat + 32) % WORD_BYTES = 0 from by
      rw [hal]; exact (Nat.add_mod_right mem.size 32).trans hmod), hal]
  unfold extendMemory
  simp only [show (32 : U256).toNat = 32 from rfl, show ¬ (32 : U256) = 0 from by decide,
    reduceIte, hc, hc']
  rw [ite_eq_right (by omega)]
  simp only [extendMemory, Nat.add_zero, Nat.add_sub_cancel_left]

/-- MSTORE at the end of an aligned memory appends the 32 bytes of the word.

It pays the base price and the price of the one word that memory grows by. -/
private theorem run_mstore {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {start value : U256}
    {r : List U256} {mem : ByteArray} (hst : St e0 pc (start :: value :: r) g mem e)
    (hal : start.toNat = mem.size) (hmod : mem.size % 32 = 0)
    (hg : 3 + (memoryGasCost (mem.size + 32) - memoryGasCost mem.size) ≤ g) :
    ∃ e', mstoreStep e = .ok e' ∧
      St e0 (pc + 1) r (g - (3 + (memoryGasCost (mem.size + 32) - memoryGasCost mem.size)))
        (mem ++ wordBytes value) e' := by
  obtain ⟨hpc, hs, hgas, hrun, herr, hcode, hvjd, hmsg, hout, hrd, hstate, hsub, hmem⟩ := hst
  have hwrite : memoryWrite (memoryExtend mem 32) mem.size (wordBytes value) =
      mem ++ wordBytes value := by
    have h := memoryWrite_extend_end (memory := mem) (value := wordBytes value)
    rwa [size_wordBytes value] at h
  have hcharge : GasMeter.charge e.gas
      (GasCosts.OPCODE_MSTORE_BASE + (extendMemory e.memory.size [(start, (32 : U256))]).cost) =
      .ok { e0.gas with
        gasLeft := g - (3 + (memoryGasCost (mem.size + 32) - memoryGasCost mem.size)) } := by
    rw [hmem, extend_word_end hal hmod, hgas, cost_mstore]
    exact ite_eq_right (Nat.not_lt.mpr hg)
  rw [mstoreStep_cons hs]
  dsimp only
  rw [hcharge, except_map_ok]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  exact ⟨by rw [hpc], rfl, rfl, hrun, herr, hcode, hvjd, hmsg, hout, hrd, hstate, hsub,
    by rw [hmem, extend_word_end hal hmod, hal]; exact hwrite⟩

/-- `HASCLAIM` reads the claim slice from memory, charges its gas, and pushes 1 or 0. -/
private theorem run_hasclaim {e0 e : Evm .hegota FrameGasMeter} {pc g cost expandBy : Nat}
    {verifier offset length : U256} {rest : List U256} {mem : ByteArray} {view : FrameView}
    -- Current frame state invariant.
    (hst : St e0 pc (verifier :: offset :: length :: rest) g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hreads : hasClaimReads length = true)
    -- Memory extension result.
    (hext : extendMemory mem.size [(offset, length)] = { cost := cost, expandBy := expandBy })
    -- Precondition `hg`.
    (hg : hasClaimCost length + cost ≤ g) :
    -- Resulting execution property.
    ∃ e', hasclaimStep e = .ok e' ∧
      St e0 (pc + 1)
        ((if view.env.hasClaim verifier
            (memoryReadBytes (memoryExtend mem expandBy) offset.toNat length.toNat) then 1 else 0)
          :: rest)
        (g - (hasClaimCost length + cost)) (memoryExtend mem expandBy) e' := by
  have hng : ¬ g < hasClaimCost length + cost := by omega
  obtain ⟨pc', ⟨st, hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state, sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hlen : rest.length ≠ STACK_LIMIT := by
    simp only [List.length_cons] at hstk; omega
  delta hasclaimStep
  simp only [popWord, Stack.pop, bind, Except.bind, pure, Except.pure, hreads, ↓reduceIte]
  delta chargeGasAndMemory
  simp only [hext]
  simp [chargeGas, GasMeter.charge, hng, hv, available_some, pushWord, Stack.push, advance, St,
    hlen]

/-- `APPROVE` with a valid scope at the frame target returns the `attemptApproval` outcome. -/
private theorem run_approve_ok {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {scope : U256}
    {view : FrameView} {frame : Frame} {mem : ByteArray}
    -- Current frame state invariant.
    (hst : St e0 pc [0, 0, scope] g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hf : view.frame? = some frame)
    -- Frame mode condition.
    (hmode : frame.mode = .verify) (hs : scope.toNat < 4)
    -- Message target matches the resolved frame target.
    (ht : e0.message.currentTarget = view.env.tx.resolveTarget frame)
    {state : EthLib.Execution.State.TransactionState} {pool : Nat} {st : FrameTxState}
    -- Approval outcome from the frame state.
    (ha : attemptApproval .hegota e0.state view e0.gas.pool e0.substate.frame
      scope.toNat =
      .approved state pool st) (hpool : pool ≤ e0.gas.pool) :
    -- Resulting execution property.
    ∃ e', approveStep e = .ok e' ∧ e'.running = false ∧ e'.error = none ∧
      e'.state = state ∧ e'.substate = { e0.substate with frame := st } ∧
      e'.gas.gasLeft = g ∧ e'.gas.pool = pool ∧ e'.gas.baseline = e0.gas.baseline := by
  obtain ⟨pc', ⟨st', hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state', sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  delta approveStep
  simp [popWord, Stack.pop, chargeGasAndMemory, extendMemory, chargeGas, GasMeter.charge,
    chargeStateGas, GasMeter.chargeState, FrameGasMeter.chargeState, memoryExtend, hv, hf,
    available_some, hmode, ht, ha, Nat.not_le.mpr hs, GasMeter.reservoir, bind,
    Except.bind, pure, Except.pure,
    show ¬ e0.gas.pool < e0.gas.pool - pool by omega]
  omega

/-- APPROVE that `attemptApproval` refuses reverts, keeping state and substate. -/
private theorem run_approve_refused {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {scope : U256}
    {view : FrameView} {frame : Frame} {mem : ByteArray}
    -- Current frame state invariant.
    (hst : St e0 pc [0, 0, scope] g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hf : view.frame? = some frame)
    -- Frame mode condition.
    (hmode : frame.mode = .verify) (hs : scope.toNat < 4)
    -- Message target matches the resolved frame target.
    (ht : e0.message.currentTarget = view.env.tx.resolveTarget frame)
    -- Approval outcome from the frame state.
    (ha : attemptApproval .hegota e0.state view e0.gas.pool e0.substate.frame
      scope.toNat =
      .refused) :
    -- Resulting execution property.
    ∃ e', approveStep e = .ok e' ∧ e'.running = false ∧ e'.error = some .revert ∧
      e'.state = e0.state ∧ e'.substate = e0.substate ∧ e'.gas.gasLeft = g ∧
      e'.gas.pool = e0.gas.pool ∧ e'.gas.baseline = e0.gas.baseline := by
  obtain ⟨pc', ⟨st', hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state', sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  delta approveStep
  simp [popWord, Stack.pop, chargeGasAndMemory, extendMemory, chargeGas, GasMeter.charge,
    memoryExtend, hv, hf, available_some, hmode, ht, ha, Nat.not_le.mpr hs, GasMeter.reservoir,
    bind,
    Except.bind, pure, Except.pure]

/-- APPROVE that `attemptApproval` halts runs out of gas. -/
private theorem run_approve_halted {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {scope : U256}
    {view : FrameView} {frame : Frame} {mem : ByteArray}
    -- Current frame state invariant.
    (hst : St e0 pc [0, 0, scope] g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hf : view.frame? = some frame)
    -- Frame mode condition.
    (hmode : frame.mode = .verify) (hs : scope.toNat < 4)
    -- Message target matches the resolved frame target.
    (ht : e0.message.currentTarget = view.env.tx.resolveTarget frame)
    -- Approval outcome from the frame state.
    (ha : attemptApproval .hegota e0.state view e0.gas.pool e0.substate.frame
      scope.toNat =
      .halted) :
    -- Resulting execution property.
    approveStep e = .error .outOfGas := by
  obtain ⟨pc', ⟨st', hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state', sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  delta approveStep
  simp [popWord, Stack.pop, chargeGasAndMemory, extendMemory, chargeGas, GasMeter.charge,
    memoryExtend, hv, hf, available_some, hmode, ht, ha, Nat.not_le.mpr hs, GasMeter.reservoir,
    bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- APPROVE that `attemptApproval` aborts throws its state error. -/
private theorem run_approve_aborted {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat} {scope : U256}
    {view : FrameView} {frame : Frame} {mem : ByteArray}
    {serr : EthLib.Execution.State.StateError}
    -- Current frame state invariant.
    (hst : St e0 pc [0, 0, scope] g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hf : view.frame? = some frame)
    -- Frame mode condition.
    (hmode : frame.mode = .verify) (hs : scope.toNat < 4)
    -- Message target matches the resolved frame target.
    (ht : e0.message.currentTarget = view.env.tx.resolveTarget frame)
    -- Approval outcome from the frame state.
    (ha : attemptApproval .hegota e0.state view e0.gas.pool e0.substate.frame
      scope.toNat =
      .aborted serr) :
    -- Resulting execution property.
    approveStep e = .error (.state serr) := by
  obtain ⟨pc', ⟨st', hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state', sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  delta approveStep
  simp [popWord, Stack.pop, chargeGasAndMemory, extendMemory, chargeGas, GasMeter.charge,
    memoryExtend, hv, hf, available_some, hmode, ht, ha, Nat.not_le.mpr hs, GasMeter.reservoir,
    bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- APPROVE with scope 0 reverts, because no scope bit is set, and keeps state and substate. -/
private theorem run_approve_zero {e0 e : Evm .hegota FrameGasMeter} {pc g : Nat}
    {view : FrameView} {frame : Frame} {mem : ByteArray}
    -- Current frame state invariant.
    (hst : St e0 pc [0, 0, 0] g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hf : view.frame? = some frame)
    -- Frame mode condition.
    (hmode : frame.mode = .verify) :
    -- Resulting execution property.
    ∃ e', approveStep e = .ok e' ∧ e'.running = false ∧ e'.error = some .revert ∧
      e'.state = e0.state ∧ e'.substate = e0.substate ∧ e'.gas.gasLeft = g ∧
      e'.gas.pool = e0.gas.pool ∧ e'.gas.baseline = e0.gas.baseline := by
  obtain ⟨pc', ⟨st', hstk⟩, mem', code, vjd, gas, run, msg, out, rd, state', sub, err⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hst
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  delta approveStep
  simp [popWord, Stack.pop, chargeGasAndMemory, extendMemory, chargeGas, GasMeter.charge,
    memoryExtend, hv, hf, available_some, hmode, attemptApproval, Id.run, bind, Except.bind, pure,
    Except.pure]

section Steps
variable {e0 : Evm .hegota FrameGasMeter} (hpure : e0.message.txEnv.pure = false)
include hpure

private theorem step_push {e : Evm .hegota FrameGasMeter} {pc g : Nat} {s : List U256}
    {mem : ByteArray} {n : Fin 33} {w : U256} {byte : UInt8}
    (hlt : pc < e0.code.size) (hb : e0.code[pc] = byte)
    (hdec : Op.ofByte .hegota byte = some (.push n))
    (hpd : pushData e0.code pc n = w) (hst : St e0 pc s g mem e) (hn : n ≠ 0) (hg : 3 ≤ g)
    (hlen : s.length < STACK_LIMIT) :
    ∃ e', Step .hegota e e' ∧ St e0 (pc + (1 + n.val)) (w :: s) (g - 3) mem e' := by
  obtain ⟨e', ok, st⟩ := run_push hst hn hpd hg hlen
  exact ⟨e', St.step hst hlt hb hdec hpure (instruction_push (Meter := FrameGasMeter) n) ok, st⟩

private theorem step_push0 {e : Evm .hegota FrameGasMeter} {pc g : Nat} {s : List U256}
    {mem : ByteArray} (hlt : pc < e0.code.size) (hb : e0.code[pc] = 0x5f)
    (hpd : pushData e0.code pc 0 = 0) (hst : St e0 pc s g mem e) (hg : 2 ≤ g)
    (hlen : s.length < STACK_LIMIT) :
    ∃ e', Step .hegota e e' ∧ St e0 (pc + 1) (0 :: s) (g - 2) mem e' := by
  obtain ⟨e', ok, st⟩ := run_push0 hst hpd hg hlen
  exact ⟨e', St.step hst hlt hb (by decide : Op.ofByte .hegota 0x5f = some (.push 0)) hpure
    (instruction_push (Meter := FrameGasMeter) (0 : Fin 33)) ok, st⟩

private theorem step_calldataload {e : Evm .hegota FrameGasMeter} {pc g : Nat} {off w : U256}
    {r : List U256} {mem : ByteArray} (hlt : pc < e0.code.size) (hb : e0.code[pc] = 0x35)
    (hst : St e0 pc (off :: r) g mem e) (hg : 3 ≤ g)
    (hw : loadWord e0.message.calldata off.toNat 32 = w) :
    ∃ e', Step .hegota e e' ∧ St e0 (pc + 1) (w :: r) (g - 3) mem e' := by
  obtain ⟨e', ok, st⟩ := run_calldataload hst hg hw
  exact ⟨e', St.step hst hlt hb (by decide : Op.ofByte .hegota 0x35 = some .calldataload) hpure
    rfl ok, st⟩

private theorem step_mstore {e : Evm .hegota FrameGasMeter} {pc g : Nat} {start value : U256}
    {r : List U256} {mem : ByteArray}
    -- Program counter is in bounds at an `MSTORE` opcode.
    (hlt : pc < e0.code.size) (hb : e0.code[pc] = 0x52)
    -- Current frame state invariant.
    (hst : St e0 pc (start :: value :: r) g mem e) (hal : start.toNat = mem.size)
    -- Precondition `hmod`.
    (hmod : mem.size % 32 = 0)
    -- Precondition `hg`.
    (hg : 3 + (memoryGasCost (mem.size + 32) - memoryGasCost mem.size) ≤ g) :
    -- Resulting execution property.
    ∃ e', Step .hegota e e' ∧
      St e0 (pc + 1) r (g - (3 + (memoryGasCost (mem.size + 32) - memoryGasCost mem.size)))
        (mem ++ wordBytes value) e' := by
  obtain ⟨e', ok, st⟩ := run_mstore hst hal hmod hg
  exact ⟨e', St.step hst hlt hb (by decide : Op.ofByte .hegota 0x52 = some .mstore) hpure
    instruction_mstore ok, st⟩

private theorem step_hasclaim {e : Evm .hegota FrameGasMeter} {pc g cost expandBy : Nat}
    {verifier offset length : U256} {rest : List U256} {mem : ByteArray} {view : FrameView}
    -- Precondition `hlt`.
    (hlt : pc < e0.code.size) (hb : e0.code[pc] = 0xb4)
    -- Current frame state invariant.
    (hst : St e0 pc (verifier :: offset :: length :: rest) g mem e)
    -- Frame view on the message.
    (hv : e0.message.txEnv.frame = some view) (hreads : hasClaimReads length = true)
    -- Memory extension result.
    (hext : extendMemory mem.size [(offset, length)] = { cost := cost, expandBy := expandBy })
    -- Precondition `hg`.
    (hg : hasClaimCost length + cost ≤ g) :
    -- Resulting execution property.
    ∃ e', Step .hegota e e' ∧
      St e0 (pc + 1)
        ((if view.env.hasClaim verifier
            (memoryReadBytes (memoryExtend mem expandBy) offset.toNat length.toNat) then 1 else 0)
          :: rest)
        (g - (hasClaimCost length + cost)) (memoryExtend mem expandBy) e' := by
  obtain ⟨e', ok, st⟩ := run_hasclaim hst hv hreads hext hg
  exact ⟨e', St.step hst hlt hb (by decide : Op.ofByte .hegota 0xb4 = some .hasclaim) hpure rfl
    ok, st⟩

end Steps

/-- A slice of 66 bytes is one that `HASCLAIM` reads. -/
private theorem reads_66 : hasClaimReads 66 = true := rfl

/-- A slice of 66 bytes costs 3 for the instruction and 3 for each of its three words. -/
private theorem cost_66 : hasClaimCost 66 = 12 := rfl

/-- The growth of memory over the claim slice: from 64 bytes to 96, one word, for 3 gas. -/
private theorem extend_slice {mem : ByteArray} (hsize : mem.size = 64) :
    -- Resulting execution property.
    extendMemory mem.size [((30 : U256), (66 : U256))] = { cost := 3, expandBy := 32 } := by
  rw [hsize]
  rfl

/-- Each of the two writes costs 3 gas: the memory price grows by 3 for a word of memory. -/
private theorem mstore_cost_0 : memoryGasCost (0 + 32) - memoryGasCost 0 = 3 := rfl

private theorem mstore_cost_32 : memoryGasCost (32 + 32) - memoryGasCost 32 = 3 := rfl

/-- The 13-step prefix builds the 66-byte claim slice in memory and checks it with `HASCLAIM`. -/
private theorem mem_run (e : Evm .hegota FrameGasMeter) (key : U256)
    -- Contract bytecode.
    (hcode : e.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Initial program counter.
    (hpc : e.pc = 0) (hstack : e.stack.val = [])
    -- Frame is running.
    (hrunning : e.running = true) (herror : e.error = none) (hmem : e.memory = .empty)
    -- Transaction environment is not pure.
    (hpure : e.message.txEnv.pure = false)
    -- Calldata key word.
    (hkey : loadWord e.message.calldata 0 32 = key) (hgas : 64 ≤ e.gas.gasLeft) :
    -- Resulting execution property.
    ∃ e7, Reaches (Step .hegota) e e7 ∧
      St e 10 [] (e.gas.gasLeft - 25)
        (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) e7 := by
  have hs0 : (ByteArray.empty).size = 0 := rfl
  have hs1 : (ByteArray.empty ++ wordBytes (0x2020 : U256)).size = 32 := by
    rw [ByteArray.size_append, size_wordBytes, hs0]
  have st0 : St e 0 [] e.gas.gasLeft ByteArray.empty e :=
    ⟨hpc, hstack, rfl, hrunning, herror, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmem⟩
  obtain ⟨e1, s1, st1⟩ := step_push hpure (e0 := e) (pc := 0) (g := e.gas.gasLeft)
    (n := 2) (w := 0x2020) (byte := 0x61) (mem := ByteArray.empty)
    (by simp [hcode]) (by simp [hcode]) (by decide)
    (by rw [hcode]; rfl) st0 (by decide) (by omega) (by simp [STACK_LIMIT])
  obtain ⟨e2, s2, st2⟩ := step_push0 hpure (e0 := e) (pc := 3) (g := e.gas.gasLeft - 3)
    (by simp [hcode]) (by simp [hcode])
    (by rw [hcode]; rfl) (st1.cast rfl rfl rfl rfl) (by omega) (by simp [STACK_LIMIT])
  obtain ⟨e3, s3, st3⟩ := step_mstore hpure (e0 := e) (pc := 4) (g := e.gas.gasLeft - 5)
    (start := 0) (value := 0x2020) (mem := ByteArray.empty)
    (by simp [hcode]) (by simp [hcode])
    (st2.cast rfl rfl (by omega) rfl) rfl (by rw [hs0]) (by rw [hs0, mstore_cost_0]; omega)
  obtain ⟨e4, s4, st4⟩ := step_push0 hpure (e0 := e) (pc := 5) (g := e.gas.gasLeft - 11)
    (by simp [hcode]) (by simp [hcode])
    (by rw [hcode]; rfl)
    (st3.cast rfl rfl (by rw [hs0, mstore_cost_0]; omega) rfl) (by omega) (by simp [STACK_LIMIT])
  obtain ⟨e5, s5, st5⟩ := step_calldataload hpure (e0 := e) (pc := 6)
    (g := e.gas.gasLeft - 13) (off := 0) (w := key)
    (by simp [hcode]) (by simp [hcode])
    (st4.cast rfl rfl (by omega) rfl) (by omega) hkey
  obtain ⟨e6, s6, st6⟩ := step_push hpure (e0 := e) (pc := 7) (g := e.gas.gasLeft - 16)
    (n := 1) (w := 32) (byte := 0x60)
    (by simp [hcode]) (by simp [hcode]) (by decide)
    (by rw [hcode]; rfl) (st5.cast rfl rfl (by omega) rfl) (by decide) (by omega)
    (by simp [STACK_LIMIT])
  obtain ⟨e7, s7, st7⟩ := step_mstore hpure (e0 := e) (pc := 9) (g := e.gas.gasLeft - 19)
    (start := 32) (value := key) (mem := ByteArray.empty ++ wordBytes 0x2020)
    (by simp [hcode]) (by simp [hcode])
    (st6.cast rfl rfl (by omega) rfl) (by rw [hs1]; rfl) (by rw [hs1])
    (by rw [hs1, mstore_cost_32]; omega)
  refine ⟨e7, ?_, st7.cast rfl rfl ?_ rfl⟩
  · exact (Reaches.single s1).trans ((Reaches.single s2).trans ((Reaches.single s3).trans
      ((Reaches.single s4).trans ((Reaches.single s5).trans ((Reaches.single s6).trans
        (Reaches.single s7))))))
  · rw [hs1, mstore_cost_32]
    omega

/-- The 13-step prefix leaves the claim check result on the stack above two zeros. -/
private theorem prefix_run (e : Evm .hegota FrameGasMeter) (view : FrameView) (key : U256)
    -- Contract bytecode.
    (hcode : e.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Initial program counter.
    (hpc : e.pc = 0) (hstack : e.stack.val = [])
    -- Frame is running.
    (hrunning : e.running = true) (herror : e.error = none) (hmem : e.memory = .empty)
    -- Frame view on the message.
    (hview : e.message.txEnv.frame = some view) (hpure : e.message.txEnv.pure = false)
    -- Calldata key word.
    (hkey : loadWord e.message.calldata 0 32 = key) (hgas : 64 ≤ e.gas.gasLeft) :
    -- Resulting execution property.
    ∃ e13, Reaches (Step .hegota) e e13 ∧
      St e 20
        [0, 0, if view.env.hasClaim 0x81a3
            (memoryReadBytes
              (memoryExtend (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) 32) 30 66)
          then 1 else 0]
        (e.gas.gasLeft - 53)
        (memoryExtend (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) 32) e13 := by
  have hs1 : (ByteArray.empty ++ wordBytes (0x2020 : U256)).size = 32 := by
    rw [ByteArray.size_append, size_wordBytes]
    rfl
  have hs2 : (ByteArray.empty ++ wordBytes (0x2020 : U256) ++ wordBytes key).size = 64 := by
    rw [ByteArray.size_append, size_wordBytes, hs1]
  obtain ⟨e7, r7, st7⟩ := mem_run e key hcode hpc hstack hrunning herror hmem hpure hkey hgas
  obtain ⟨e8, s8, st8⟩ := step_push hpure (e0 := e) (pc := 10) (g := e.gas.gasLeft - 25)
    (n := 1) (w := 66) (byte := 0x60)
    (by simp [hcode]) (by simp [hcode]) (by decide)
    (by rw [hcode]; rfl) st7 (by decide) (by omega) (by simp [STACK_LIMIT])
  obtain ⟨e9, s9, st9⟩ := step_push hpure (e0 := e) (pc := 12) (g := e.gas.gasLeft - 28)
    (n := 1) (w := 30) (byte := 0x60)
    (by simp [hcode]) (by simp [hcode]) (by decide)
    (by rw [hcode]; rfl) (st8.cast rfl rfl (by omega) rfl) (by decide) (by omega)
    (by simp [STACK_LIMIT])
  obtain ⟨e10, s10, st10⟩ := step_push hpure (e0 := e) (pc := 14) (g := e.gas.gasLeft - 31)
    (n := 2) (w := 0x81a3) (byte := 0x61)
    (by simp [hcode]) (by simp [hcode]) (by decide)
    (by rw [hcode]; rfl) (st9.cast rfl rfl (by omega) rfl) (by decide) (by omega)
    (by simp [STACK_LIMIT])
  obtain ⟨e11, s11, st11⟩ := step_hasclaim hpure (e0 := e) (pc := 17)
    (g := e.gas.gasLeft - 34) (verifier := 0x81a3) (offset := 30) (length := 66) (view := view)
    (by simp [hcode]) (by simp [hcode])
    (st10.cast rfl rfl (by omega) rfl) hview reads_66 (extend_slice hs2)
    (by rw [cost_66]; omega)
  obtain ⟨e12, s12, st12⟩ := step_push0 hpure (e0 := e) (pc := 18)
    (g := e.gas.gasLeft - 49)
    (by simp [hcode]) (by simp [hcode])
    (by rw [hcode]; rfl) (st11.cast rfl rfl (by rw [cost_66]; omega) rfl) (by omega)
    (by simp [STACK_LIMIT])
  obtain ⟨e13, s13, st13⟩ := step_push0 hpure (e0 := e) (pc := 19)
    (g := e.gas.gasLeft - 51)
    (by simp [hcode]) (by simp [hcode])
    (by rw [hcode]; rfl) (st12.cast rfl rfl (by omega) rfl) (by omega) (by simp [STACK_LIMIT])
  exact ⟨e13, r7.trans ((Reaches.single s8).trans ((Reaches.single s9).trans
      ((Reaches.single s10).trans ((Reaches.single s11).trans ((Reaches.single s12).trans
        (Reaches.single s13)))))),
    st13.cast rfl rfl (by omega) rfl⟩

/-- Running the 21-byte verify contract reverts on a missing claim and approves on a valid one. -/
private theorem verify66_account (e : Evm .hegota FrameGasMeter) (view : FrameView) (frame : Frame)
    -- Precondition `key`.
    (key : U256) {bound : Nat} (runChild : MessageRunner .hegota FrameGasMeter bound)
    -- Precondition `within`.
    (within : GasMeter.gasHeld e.gas ≤ bound)
    -- Contract bytecode.
    (hcode : e.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Initial program counter.
    (hpc : e.pc = 0) (hstack : e.stack.val = []) (hrunning : e.running = true)
    -- No prior execution error.
    (herror : e.error = none) (hmem : e.memory = .empty)
    -- Frame view on the message.
    (hview : e.message.txEnv.frame = some view) (hpure : e.message.txEnv.pure = false)
    -- Current frame in the view.
    (hframe : view.frame? = some frame) (hmode : frame.mode = .verify)
    -- Calldata key word.
    (hkey : loadWord e.message.calldata 0 32 = key) (hgas : 64 ≤ e.gas.gasLeft) :
    -- Resulting execution property.
    let ok := view.env.hasClaim 0x81a3
      (memoryReadBytes
        (memoryExtend (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) 32) 30 66)
    (ok = false → ∃ after,
      runFrame (step .hegota) (step_decreases .hegota) bound runChild e within = .ok after ∧
      after.running = false ∧ after.error = some .revert ∧ after.state = e.state ∧
      after.substate = e.substate ∧ after.gas.gasLeft = e.gas.gasLeft - 53 ∧
      after.gas.pool = e.gas.pool ∧ after.gas.baseline = e.gas.baseline) ∧
    (ok = true → e.message.currentTarget = view.env.tx.resolveTarget frame →
      ∀ (state : EthLib.Execution.State.TransactionState) (pool : Nat) (st : FrameTxState),
      attemptApproval .hegota e.state view e.gas.pool e.substate.frame 1 =
        .approved state pool st → pool ≤ e.gas.pool →
      ∃ after,
        runFrame (step .hegota) (step_decreases .hegota) bound runChild e within = .ok after ∧
        after.running = false ∧ after.error = none ∧ after.state = state ∧
        after.substate = { e.substate with frame := st } ∧
        after.gas.gasLeft = e.gas.gasLeft - 53 ∧ after.gas.pool = pool ∧
        after.gas.baseline = e.gas.baseline) ∧
    (∀ after, runFrame (step .hegota) (step_decreases .hegota) bound runChild e within =
        .ok after → after.error = none → ok = true) := by
  intro ok
  have hrun : ∃ e13, Reaches (Step .hegota) e e13 ∧
      St e 20 [0, 0, if ok then 1 else 0] (e.gas.gasLeft - 53)
        (memoryExtend (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) 32) e13 :=
    prefix_run e view key hcode hpc hstack hrunning herror hmem hview hpure hkey hgas
  have below : ok = false → ∃ after,
      runFrame (step .hegota) (step_decreases .hegota) bound runChild e within = .ok after ∧
      after.running = false ∧ after.error = some .revert ∧ after.state = e.state ∧
      after.substate = e.substate ∧ after.gas.gasLeft = e.gas.gasLeft - 53 ∧
      after.gas.pool = e.gas.pool ∧ after.gas.baseline = e.gas.baseline := by
    intro hok
    obtain ⟨e13, reach, st13⟩ := hrun
    have st13' := st13.cast rfl (by rw [hok]) rfl rfl
    obtain ⟨after, okstep, hstop, herr, hstate, hsub, hgas', hpool', hbase'⟩ :=
      run_approve_zero st13' hview hframe hmode
    have s14 : Step .hegota e13 after :=
      St.step st13' (by simp [hcode]) (by simp [hcode])
        (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure rfl okstep
    exact ⟨after, runFrame_of_reaches (reach.trans (Reaches.single s14)) hstop within,
      hstop, herr, hstate, hsub, hgas', hpool', hbase'⟩
  refine ⟨below, ?_, ?_⟩
  · intro hok ht state pool st ha hpool
    obtain ⟨e13, reach, st13⟩ := hrun
    have st13' := st13.cast rfl (by rw [hok]) rfl rfl
    obtain ⟨after, okstep, hstop, herr, hstate, hsub, hgas', hpool', hbase'⟩ :=
      run_approve_ok st13' hview hframe hmode (by decide) ht (by simpa using ha) hpool
    have s14 : Step .hegota e13 after :=
      St.step st13' (by simp [hcode]) (by simp [hcode])
        (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure rfl okstep
    exact ⟨after, runFrame_of_reaches (reach.trans (Reaches.single s14)) hstop within,
      hstop, herr, hstate, hsub, hgas', hpool', hbase'⟩
  · intro after hrunf herr
    cases hok : ok with
    | true => rfl
    | false =>
      obtain ⟨after', hrun', -, herr', -⟩ := below hok
      rw [hrunf] at hrun'
      cases hrun'
      rw [herr] at herr'
      cases herr'


open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
  EthLib.Execution.Transactions EthLib.Execution.FrameTransactions

/-- The transaction environment with new proof bytes in every proof frame. -/
private def envWith (data : Frame → ByteArray) (env : FrameTxEnv) : FrameTxEnv :=
  { env with tx := { env.tx with frames := env.tx.frames.map (replaceProofData data) } }

private theorem resolveTarget_replace (data : Frame → ByteArray) (env : FrameTxEnv) (f : Frame) :
    (envWith data env).tx.resolveTarget (replaceProofData data f) = env.tx.resolveTarget f := by
  unfold envWith replaceProofData FrameTransaction.resolveTarget
  split <;> rfl

/-- New proof bytes change only the data of a proof frame. -/
private theorem fields_replace (data : Frame → ByteArray) (f : Frame) :
    (replaceProofData data f).mode = f.mode ∧ (replaceProofData data f).target = f.target ∧
      (replaceProofData data f).limits = f.limits ∧ (replaceProofData data f).value = f.value ∧
      (replaceProofData data f).flags = f.flags := by
  unfold replaceProofData
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At a protocol verifier, new proof bytes leave the verdict of a proof frame unchanged. -/
private theorem proveClaim_replace_protocol
    {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv} {gp : Nat}
    {precompiles : Address → Option Address} {index : Nat} {f : Frame} {run : FrameRun}
    {data : Frame → ByteArray}
    -- Target is a protocol verifier.
    (hpv : isProtocolVerifier .hegota (env.tx.resolveTarget f) = true)
    -- Protocol verifier verdict is unchanged by replacement.
    (hverdict : proveProtocolInput blockEnv.verifiers (env.tx.resolveTarget f)
        (verifierInput (envWith data env) (replaceProofData data f))
        (f.limits.execution.toNat - accountAccessCost .hegota false) =
      proveProtocolInput blockEnv.verifiers (env.tx.resolveTarget f) (verifierInput env f)
        (f.limits.execution.toNat - accountAccessCost .hegota false)) :
    -- Resulting execution property.
    proveClaim .hegota blockEnv (envWith data env) gp precompiles index
        (replaceProofData data f) run =
      proveClaim .hegota blockEnv env gp precompiles index f run := by
  obtain ⟨hmode, htarget, hlimits, hvalue, hflags⟩ := fields_replace data f
  have hpv' : isProtocolVerifier .hegota
      ((envWith data env).tx.resolveTarget (replaceProofData data f)) = true := by
    rw [resolveTarget_replace]
    exact hpv
  rw [proveClaim_of_isProtocolVerifier hpv', proveClaim_of_isProtocolVerifier hpv,
    resolveTarget_replace, hlimits, hverdict]

/-- A proof frame at a protocol verifier runs the same from new proof bytes. -/
private theorem executeFrame_replace_proof
    {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv} {gp : Nat}
    {precompiles : Address → Option Address} {index : Nat} {f : Frame} {run : FrameRun}
    {data : Frame → ByteArray}
    -- Frame is a proof frame.
    (hmode : f.mode = .proof)
    -- Precondition `hsame`.
    (hsame : proveClaim .hegota blockEnv (envWith data env) gp precompiles index
        (replaceProofData data f) run =
      proveClaim .hegota blockEnv env gp precompiles index f run) :
    -- Resulting execution property.
    executeFrame .hegota blockEnv (envWith data env) gp precompiles index
        (replaceProofData data f) run =
      executeFrame .hegota blockEnv env gp precompiles index f run := by
  obtain ⟨hmode', -, hlimits, -, -⟩ := fields_replace data f
  unfold executeFrame
  dsimp only
  rw [hmode', hmode, hlimits, hsame,
    ite_eq_left (show FrameMode.proof = FrameMode.proof from rfl),
    ite_eq_left (show FrameMode.proof = FrameMode.proof from rfl)]


/-- The frame view with new proof bytes in its transaction. -/
private def viewWith (data : Frame → ByteArray) (v : FrameView) : FrameView :=
  { v with env := envWith data v.env }

/-- The frame that runs is unchanged by new proof bytes when it is no proof frame. -/
private theorem frame?_viewWith (data : Frame → ByteArray) (v : FrameView) {f : Frame}
    (hf : v.frame? = some f) (hmode : f.mode ≠ .proof) :
    (viewWith data v).frame? = some f := by
  simp only [FrameView.frame?, viewWith, envWith, List.getElem?_map] at hf ⊢
  rw [hf]
  simp [replaceProofData, hmode]

/-- APPROVE draws the same outcome when the frame that runs is no proof frame. -/
private theorem attemptApproval_viewWith (state : State.TransactionState) (data : Frame → ByteArray)
    (v : FrameView) (pool : Nat) (st : FrameTxState) (scope : Nat) {f : Frame}
    (hf : v.frame? = some f) (hmode : f.mode ≠ .proof) :
    attemptApproval .hegota state (viewWith data v) pool st scope =
      attemptApproval .hegota state v pool st scope := by
  unfold attemptApproval
  rw [frame?_viewWith data v hf hmode, hf]
  rfl

/-- `HASCLAIM` answers alike, and the signature hash is the same. -/
private theorem signatureHash_viewWith (data : Frame → ByteArray) (v : FrameView) :
    -- Resulting execution property.
    (viewWith data v).env.signatureHash = v.env.signatureHash := rfl


/-- The run of a creation with a new transaction environment. -/
private def createRunWith {chainId : Nat} {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} (t : TransactionEnvironment .hegota)
    (run : FirstFrameCreateRun (Meter := FrameGasMeter) chainId m state substate [] paid) :
    FirstFrameCreateRun (Meter := FrameGasMeter) chainId { m with txEnv := t } state substate []
      paid :=
  ⟨run.targetOk, run.deployable, run.meter, run.meterOk⟩

/-- The run of a call with a new transaction environment. -/
private def callRunWith {chainId : Nat} {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {target : Address} (t : TransactionEnvironment .hegota)
    (hframe : t.frame.isSome = m.txEnv.frame.isSome)
    (run : FirstFrameCallRun (Meter := FrameGasMeter) chainId m state substate [] paid target) :
    FirstFrameCallRun (Meter := FrameGasMeter) chainId { m with txEnv := t } state substate []
      paid target :=
  ⟨run.targetOk, run.done, run.doneOk, run.read, run.readOk, run.meter, run.meterOk, run.code,
    run.codeOk, run.delegate, hframe ▸ run.delegateOk, run.charged, run.chargedOk,
    run.delegateCode, run.delegateCodeOk⟩

/-- A first frame that is prepared keeps its preparation under a new transaction environment. -/
private theorem prepareFirstFrame_ok_txEnv {chainId : Nat} {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame .hegota FrameGasMeter}
    -- Replacement transaction environment.
    (t : TransactionEnvironment .hegota) (hframe : t.frame.isSome = m.txEnv.frame.isSome)
    -- Input hypothesis.
    (h : prepareFirstFrame (Meter := FrameGasMeter) chainId m state substate [] paid = .ok first) :
    -- Resulting execution property.
    prepareFirstFrame (Meter := FrameGasMeter) chainId { m with txEnv := t } state substate []
        paid =
      .ok ⟨{ first.message with txEnv := t }, first.state, first.substate, first.refund,
        first.meter, first.held⟩ := by
  cases htarget : m.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rw [← htarget, prepareFirstFrame_create_eq_result (createRunWith t run)]
    rfl
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    obtain ⟨targetOk, done, doneOk, read, readOk, meter, meterOk, code, codeOk, delegate,
      delegateOk, charged, chargedOk, delegateCode, delegateCodeOk⟩ := run
    cases delegate with
    | none =>
      rw [← htarget, prepareFirstFrame_call_eq_result (callRunWith t hframe
        ⟨targetOk, done, doneOk, read,
        readOk, meter, meterOk, code, codeOk, _, delegateOk, charged, chargedOk, delegateCode,
        delegateCodeOk⟩)]
      simp only [FirstFrameCallRun.result, callRunWith, hframe]
      rfl
    | some a =>
      rw [← htarget, prepareFirstFrame_call_eq_result (callRunWith t hframe
        ⟨targetOk, done, doneOk, read,
        readOk, meter, meterOk, code, codeOk, _, delegateOk, charged, chargedOk, delegateCode,
        delegateCodeOk⟩)]
      rfl

/-- The call of a frame differs only in the frame view that it carries. -/
private theorem frameCall_replace {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv}
    {gp : Nat} {precompiles : Address → Option Address} {index : Nat} {f : Frame}
    {run : FrameRun} (data : Frame → ByteArray)
    -- Frame is not a proof frame.
    (hmode : f.mode ≠ .proof) :
    -- Resulting execution property.
    frameCall .hegota blockEnv (envWith data env) gp precompiles index
            (replaceProofData data f) run =
      ({ (frameCall .hegota blockEnv env gp precompiles index f run).1 with
          txEnv := { (frameCall .hegota blockEnv env gp precompiles index f run).1.txEnv with
            frame := some ⟨envWith data env, index, run.receipts⟩ } },
        (frameCall .hegota blockEnv env gp precompiles index f run).2) := by
  have hreplace : replaceProofData data f = f := by
    unfold replaceProofData
    simp [hmode]
  rw [hreplace]
  unfold frameCall envWith FrameTransaction.resolveTarget frameOrigin
  rfl


/-- What the frame of a run leaves behind for the frame transaction. -/
private def Fields (x : Evm .hegota FrameGasMeter) :
    Option EvmError × EthLib.Execution.State.TransactionState × Substate × FrameGasMeter :=
  (x.error, x.state, x.substate, x.gas)

/-- Two meters that hold the same three numbers are the same meter. -/
private theorem gas_ext {g1 g2 : FrameGasMeter} (h1 : g1.gasLeft = g2.gasLeft)
    (h2 : g1.pool = g2.pool) (h3 : g1.baseline = g2.baseline) : g1 = g2 := by
  obtain ⟨a, b, c⟩ := g1
  obtain ⟨x, y, z⟩ := g2
  simp_all

/-- The frame of a run with the new proof bytes in its view. -/
private def evmWith (data : Frame → ByteArray) (view : FrameView)
    (e : Evm .hegota FrameGasMeter) : Evm .hegota FrameGasMeter :=
  { e with message := { e.message with
      txEnv := { e.message.txEnv with frame := some (viewWith data view) } } }

/-- New proof bytes keep the resolved target of a frame. -/
private theorem resolveTarget_envWith (data : Frame → ByteArray) (env : FrameTxEnv) (f : Frame) :
    (envWith data env).tx.resolveTarget f = env.tx.resolveTarget f := rfl

/-- A frame that is no proof frame still runs outside the pure context. -/
private theorem pure_evmWith {e : Evm .hegota FrameGasMeter} {data : Frame → ByteArray}
    {view : FrameView} {f : Frame} (hf : view.frame? = some f) (hmode : f.mode ≠ .proof) :
    (evmWith data view e).message.txEnv.pure = false := by
  simp only [evmWith, TransactionEnvironment.pure, frame?_viewWith data view hf hmode,
    Option.any_some, Bool.and_eq_false_imp]
  simp [hmode]

/-- A continuation that reads only the four fields keeps an equality of them. -/
private theorem fields_match {a b : Except EvmError (Evm .hegota FrameGasMeter)}
    (snap : EthLib.Execution.State.TransactionState) (h : a.map Fields = b.map Fields) :
    (a.map fun x => Fields (rollbackOnError snap x)) =
      (b.map fun x => Fields (rollbackOnError snap x)) := by
  cases a <;> cases b <;> dsimp only [Except.map] at h ⊢ <;>
    simp only [Fields, Except.ok.injEq, Except.error.injEq,
      reduceCtorEq, Prod.mk.injEq] at h ⊢
  · exact h
  · obtain ⟨he, hs, hu, hg⟩ := h
    simp only [rollbackOnError, he, hs, hu, hg]
    split
    · simp
    · exact ⟨he, hs, hu, hg⟩

/-- The fields of an EVM frame are unchanged after rolling back to the same state. -/
private theorem fields_of_wrap {g : Nat} (snap : EthLib.Execution.State.TransactionState)
    -- Precondition `X`.
    (X : Except EvmError (Evm .hegota FrameGasMeter))
    -- Precondition `P`.
    (P : ∀ a, X = .ok a → GasMeter.gasHeld a.gas ≤ g)
    -- Precondition `Q`.
    (Q : ∀ x : { y : Evm .hegota FrameGasMeter // GasMeter.gasHeld y.gas ≤ g },
      GasMeter.gasHeld (rollbackOnError snap x.val).gas ≤ g) :
    -- Resulting execution property.
    (Except.map (fun x : { y : Evm .hegota FrameGasMeter // GasMeter.gasHeld y.gas ≤ g } =>
        Fields x.val)
      (Except.map (fun x => (⟨rollbackOnError snap x.val, Q x⟩ :
          { y : Evm .hegota FrameGasMeter // GasMeter.gasHeld y.gas ≤ g }))
        (match h : X with
          | .error e => .error e
          | .ok a => .ok ⟨a, P a h⟩))) =
      X.map (fun a => Fields (rollbackOnError snap a)) := by
  cases X <;> rfl

/-- A rollback on error reads only the four fields. -/
private theorem fields_rollback {x y : Evm .hegota FrameGasMeter}
    (snap : EthLib.Execution.State.TransactionState) (h : Fields x = Fields y) :
    Fields (rollbackOnError snap x) = Fields (rollbackOnError snap y) := by
  simp only [Fields, Prod.mk.injEq] at h
  obtain ⟨he, hs, hu, hg⟩ := h
  simp only [Fields, rollbackOnError, he, hs, hu, hg]
  split <;> simp_all

/-- The same, for the frames that the loop hands back with their gas bound. -/
private theorem fields_match' {g : Nat}
    {a b : Except EvmError { x : Evm .hegota FrameGasMeter // GasMeter.gasHeld x.gas ≤ g }}
    (snap : EthLib.Execution.State.TransactionState)
    (h : (a.map fun x => Fields x.val) = (b.map fun x => Fields x.val)) :
    (a.map fun x => Fields (rollbackOnError snap x.val)) =
      (b.map fun x => Fields (rollbackOnError snap x.val)) := by
  cases a <;> cases b <;> dsimp only [Except.map] at h ⊢ <;>
    simp only [Fields, Except.ok.injEq, Except.error.injEq,
      reduceCtorEq, Prod.mk.injEq] at h ⊢
  · exact h
  · obtain ⟨he, hs, hu, hg⟩ := h
    simp only [rollbackOnError, he, hs, hu, hg]
    split
    · simp
    · exact ⟨he, hs, hu, hg⟩


/-- From an equality of the four fields, the two results agree branch by branch. -/
private theorem disj_of_map {α β : Type} {a b : Except EvmError α} {F : α → β}
    (h : a.map F = b.map F) :
    (∃ x y, a = .ok x ∧ b = .ok y ∧ F x = F y) ∨ (∃ e, a = .error e ∧ b = .error e) := by
  cases a <;> cases b <;> dsimp only [Except.map] at h <;>
    simp only [Except.ok.injEq, Except.error.injEq, reduceCtorEq] at h <;> simp_all

/-- Preparing the first frame keeps the environment, the recipient and the calldata. -/
private theorem prepareFirstFrame_keeps {chainId : Nat} {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame .hegota FrameGasMeter}
    (h : prepareFirstFrame (Meter := FrameGasMeter) chainId m state substate [] paid = .ok first) :
    first.message.txEnv = m.txEnv ∧ first.message.currentTarget = m.currentTarget ∧
      first.message.calldata = m.calldata ∧ first.message.blockEnv = m.blockEnv := by
  cases htarget : m.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    obtain ⟨targetOk, done, doneOk, read, readOk, meter, meterOk, code, codeOk, delegate,
      delegateOk, charged, chargedOk, delegateCode, delegateCodeOk⟩ := run
    cases delegate with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some a => exact ⟨rfl, rfl, rfl, rfl⟩

/-- The message with the new proof bytes in the view that it carries. -/
private def msgWith (data : Frame → ByteArray) (view : FrameView) (m : Message .hegota) :
    Message .hegota :=
  { m with txEnv := { m.txEnv with frame := some (viewWith data view) } }



/-- The message of the contract leaves the same fields on the two frame views. -/
private theorem processMessage_congr_of {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {meter : FrameGasMeter}
    -- Initial gas held is within the message gas limit.
    {held : GasMeter.gasHeld meter ≤ m.gas}
    {data : Frame → ByteArray} {view : FrameView}
    -- Initial gas held is within the replaced message gas limit.
    {held' : GasMeter.gasHeld meter ≤
      { m with txEnv := { m.txEnv with frame := some (viewWith data view) } }.gas}
    -- Inner frame runs agree on observable fields.
    (hcongr : ∀ (bd bd' : Nat) (rc : MessageRunner .hegota FrameGasMeter bd)
      (rc' : MessageRunner .hegota FrameGasMeter bd') (s2 : EthLib.Execution.State.TransactionState)
      -- Precondition `sub2`.
      (sub2 : Substate) (w : GasMeter.gasHeld meter ≤ bd) (w' : GasMeter.gasHeld meter ≤ bd'),
      -- Hypothesis.
      (∃ a a', runFrame (step .hegota) (step_decreases .hegota) bd rc
                (startFrame m s2 sub2 meter) w = .ok a ∧
          runFrame (step .hegota) (step_decreases .hegota) bd' rc'
                (evmWith data view (startFrame m s2 sub2 meter)) w' = .ok a' ∧
            Fields a = Fields a') ∨
        (∃ err, runFrame (step .hegota) (step_decreases .hegota) bd rc
                    (startFrame m s2 sub2 meter) w = .error err ∧
          runFrame (step .hegota) (step_decreases .hegota) bd' rc'
                (evmWith data view (startFrame m s2 sub2 meter)) w' = .error err))
    -- Target is not a protocol verifier.
    (hpv : m.codeAddress.filter (isProtocolVerifier .hegota) = none)
    -- Target is not a precompile.
    (hpre : precompileAddress .hegota m = none) :
    -- Resulting execution property.
    (processMessage .hegota { m with txEnv :=
      { m.txEnv with frame := some (viewWith data view) } } state substate meter held').map
        (fun x => Fields x.val) =
      (processMessage .hegota m state substate meter held).map (fun x => Fields x.val) := by
  rw [processMessage_unfold, processMessage_unfold]
  dsimp only [evmWith, startFrame, startState, bind, Except.bind, pure,
    Except.pure] at hcongr ⊢
  have hpre' : precompileAddress .hegota
      { m with txEnv := { m.txEnv with frame := some (viewWith data view) } } = none := hpre
  rw [hpv]
  repeat rw [hpre]
  repeat rw [hpre']
  rw [ite_eq_right (show ¬(Fork.hegota < Fork.paris) by decide)]
  dsimp only
  by_cases htr : m.shouldTransferValue = true ∧ m.value ≠ 0
  · rw [ne_eq] at htr
    repeat rw [ite_eq_left (show m.shouldTransferValue = true ∧ ¬(m.value = 0) from htr)]
    cases hmv : Except.mapError EvmError.state (EthLib.Execution.State.TransactionState.moveEther
        .hegota state m.caller m.currentTarget m.value) with
    | error e => rfl
    | ok v =>
      dsimp only
      rcases hcongr m.gas m.gas _ _ _ _ held held with ⟨a, a', h1, h2, hf⟩ | ⟨err, h1, h2⟩
      · split
        · rename_i e he; rw [h2] at he; cases he
        · rename_i a2 ha2; rw [h2] at ha2; cases ha2
          split
          · rename_i e he; rw [h1] at he; cases he
          · rename_i a1 ha1; rw [h1] at ha1; cases ha1
            exact congrArg Except.ok (fields_rollback state hf).symm
      · split
        · rename_i e2 he2; rw [h2] at he2; cases he2
          split
          · rename_i e1 he1; rw [h1] at he1; cases he1; rfl
          · rename_i a1 ha1; rw [h1] at ha1; cases ha1
        · rename_i a2 ha2; rw [h2] at ha2; cases ha2
  · rw [ne_eq] at htr
    repeat rw [ite_eq_right (show ¬(m.shouldTransferValue = true ∧ ¬(m.value = 0)) from htr)]
    rcases hcongr m.gas m.gas _ _ _ _ held held with ⟨a, a', h1, h2, hf⟩ | ⟨err, h1, h2⟩
    · split
      · rename_i e he; rw [h2] at he; cases he
      · rename_i a2 ha2; rw [h2] at ha2; cases ha2
        split
        · rename_i e he; rw [h1] at he; cases he
        · rename_i a1 ha1; rw [h1] at ha1; cases ha1
          exact congrArg Except.ok (fields_rollback state hf).symm
    · split
      · rename_i e2 he2; rw [h2] at he2; cases he2
        split
        · rename_i e1 he1; rw [h1] at he1; cases he1; rfl
        · rename_i a1 ha1; rw [h1] at ha1; cases ha1
      · rename_i a2 ha2; rw [h2] at ha2; cases ha2


/-- A running frame past the end of its code stops at once, with its last frame known. -/
private theorem runFrame_empty {bound : Nat} {runChild : MessageRunner .hegota FrameGasMeter bound}
    {evm : Evm .hegota FrameGasMeter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (hsize : evm.code.size ≤ evm.pc) (running : evm.running = true) :
    runFrame (step .hegota) (step_decreases .hegota) bound runChild evm within =
      .ok (advance { evm with running := false }) := by
  have hs : step .hegota evm = .ok (.next (advance { evm with running := false })) := by
    unfold step stepWith
    dsimp (config := { zeta := false }) only [id]
    rw [dite_eq_right (Nat.not_lt.mpr hsize)]
    rfl
  rw [runFrame_of_step_eq_next running hs, runFrame_of_running_eq_false rfl]

/-- New proof bytes leave a message with no code with the same error, state, substate and gas. -/
private theorem processMessage_congr_empty {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {meter : FrameGasMeter}
    -- Initial gas held is within the message gas limit.
    {held : GasMeter.gasHeld meter ≤ m.gas}
    {data : Frame → ByteArray} {view : FrameView}
    -- Initial gas held is within the replaced message gas limit.
    {held' : GasMeter.gasHeld meter ≤
      { m with txEnv := { m.txEnv with frame := some (viewWith data view) } }.gas}
    -- Contract bytecode.
    (hcode : m.code = .empty)
    -- Target is not a protocol verifier.
    (hpv : m.codeAddress.filter (isProtocolVerifier .hegota) = none)
    -- Target is not a precompile.
    (hpre : precompileAddress .hegota m = none) :
    -- Resulting execution property.
    (processMessage .hegota { m with txEnv :=
      { m.txEnv with frame := some (viewWith data view) } } state substate meter held').map
        (fun x => Fields x.val) =
      (processMessage .hegota m state substate meter held).map (fun x => Fields x.val) :=
  processMessage_congr_of
    (fun _bd _bd' _rc _rc' s2 sub2 w w' => Or.inl ⟨_, _,
      runFrame_empty (within := w) (by simp [startFrame, hcode]) rfl,
      runFrame_empty (within := w') (by simp [startFrame, evmWith, hcode]) rfl, rfl⟩) hpv hpre

/-- New proof bytes keep the call of a frame but for the view that it carries. -/
private theorem frameCall_envWith {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv}
    {gp : Nat} {precompiles : Address → Option Address} {index : Nat} {f : Frame}
    {run : FrameRun} (data : Frame → ByteArray) :
    -- Resulting execution property.
    frameCall .hegota blockEnv (envWith data env) gp precompiles index f run =
        ({ (frameCall .hegota blockEnv env gp precompiles index f run).1 with
          txEnv := { (frameCall .hegota blockEnv env gp precompiles index f run).1.txEnv with
            frame := some (viewWith data ⟨env, index, run.receipts⟩) } },
        (frameCall .hegota blockEnv env gp precompiles index f run).2) := by
  unfold frameCall envWith viewWith FrameTransaction.resolveTarget frameOrigin
  rfl

/-- The default code of a `SENDER` frame never runs for another mode. -/
private theorem runsSetDelegate_envWith (data : Frame → ByteArray) (env : FrameTxEnv) (f : Frame)
    -- Precondition `account`.
    (account : EthLib.Execution.State.Account) (precompiles : Address → Option Address) :
    -- Resulting execution property.
    runsSetDelegate .hegota (envWith data env) f account precompiles =
      runsSetDelegate .hegota env f account precompiles := rfl

/-- The default code of a `SENDER` frame never runs for a `VERIFY` frame. -/
private theorem runsSetDelegate_verify {env : FrameTxEnv} {f : Frame}
    {account : EthLib.Execution.State.Account} {precompiles : Address → Option Address}
    (hmode : f.mode = .verify) :
    runsSetDelegate .hegota env f account precompiles = false := by
  simp [runsSetDelegate, hmode]

/-- The default code of a `SENDER` frame never runs without a selector in the frame data. -/
private theorem runsSetDelegate_short {env : FrameTxEnv} {f : Frame}
    {account : EthLib.Execution.State.Account} {precompiles : Address → Option Address}
    (hd : f.data.size < 1) :
    runsSetDelegate .hegota env f account precompiles = false := by
  simp [runsSetDelegate, Nat.not_le.mpr hd]

/-- Keyed set-delegate never runs for a `VERIFY` frame. -/
private theorem runsKeyedSetDelegate_verify {state : EthLib.Execution.State.TransactionState}
    {env : FrameTxEnv} {f : Frame} {target : Address}
    {precompiles : Address → Option Address} (hmode : f.mode = .verify) :
    runsKeyedSetDelegate .hegota state env f target precompiles = false := by
  simp [runsKeyedSetDelegate, hmode]

/-- Keyed set-delegate never runs without a selector in the frame data. -/
private theorem runsKeyedSetDelegate_short {state : EthLib.Execution.State.TransactionState}
    {env : FrameTxEnv} {f : Frame} {target : Address}
    {precompiles : Address → Option Address} (hd : f.data.size < 1) :
    runsKeyedSetDelegate .hegota state env f target precompiles = false := by
  simp [runsKeyedSetDelegate, Nat.not_le.mpr hd]

/-- New proof bytes leave the frame loop unchanged when they leave each frame's run unchanged. -/
private theorem runFrames_congr {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv}
    {gp : Nat} {precompiles : Address → Option Address} {data : Frame → ByteArray} :
    -- Resulting execution property.
    ∀ (fs : List Frame) (index : Nat),
        (∀ (i : Nat) (f : Frame), fs[i]? = some f → ∀ (run : FrameRun),
          executeFrame .hegota blockEnv (envWith data env) gp precompiles (index + i)
              (replaceProofData data f) run =
            executeFrame .hegota blockEnv env gp precompiles (index + i) f run) →
      ∀ (loop : FrameLoop),
        runFrames .hegota blockEnv (envWith data env) gp precompiles
            (fs.map (replaceProofData data)) index loop =
          runFrames .hegota blockEnv env gp precompiles fs index loop
  | [], _, _, _ => rfl
  | f :: rest, index, H, loop => by
    have ih := runFrames_congr rest (index + 1)
      (fun i g hg run => by
        have h := H (i + 1) g (by simpa using hg) run
        rwa [show index + (i + 1) = index + 1 + i by omega] at h)
    obtain ⟨hmode, -, -, -, hflags⟩ := fields_replace data f
    have hhead : ∀ run : FrameRun,
        executeFrame .hegota blockEnv (envWith data env) gp precompiles index
            (replaceProofData data f) run =
          executeFrame .hegota blockEnv env gp precompiles index f run := by
      intro run
      have h := H 0 f rfl run
      rwa [Nat.add_zero] at h
    have ihf : runFrames .hegota blockEnv (envWith data env) gp precompiles
        (rest.map (replaceProofData data)) (index + 1) =
          runFrames .hegota blockEnv env gp precompiles rest (index + 1) := funext ih
    have hheadf : executeFrame .hegota blockEnv (envWith data env) gp precompiles index
          (replaceProofData data f) =
        executeFrame .hegota blockEnv env gp precompiles index f := funext hhead
    rw [List.map_cons]
    rw [runFrames]
    dsimp only
    rw [hmode, hflags, hheadf, ihf]
    rfl

/-- The gas that the frames leave unused does not change with new proof bytes. -/
private theorem unused_congr (data : Frame → ByteArray) :
    -- Resulting execution property.
    ∀ (fs : List Frame) (rs : List FrameReceipt),
        ((fs.map (replaceProofData data)).zip rs).map (fun (f, r) =>
          (f.limits.execution.toNat - r.gasUsed.execution) +
            (f.limits.state.toNat - r.gasUsed.state)) =
        (fs.zip rs).map (fun (f, r) =>
          (f.limits.execution.toNat - r.gasUsed.execution) +
            (f.limits.state.toNat - r.gasUsed.state))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: fs, r :: rs => by
    obtain ⟨-, -, hlimits, -, -⟩ := fields_replace data f
    simp only [List.map_cons, List.zip_cons_cons, hlimits, unused_congr data fs rs]

/-- New proof bytes leave the fees of a frame transaction unchanged. -/
private theorem disbursement_envWith (data : Frame → ByteArray) (env : FrameTxEnv)
    (c g b bb : Nat) :
    frameDisbursement (envWith data env).tx c g b bb = frameDisbursement env.tx c g b bb := rfl

/-- New proof bytes that leave each frame's run unchanged leave the whole transaction unchanged. -/
private theorem processFrameTransaction_congr {blockEnv : BlockEnvironment .hegota}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : EthLib.Execution.State.TransactionState}
    {precompiles : Address → Option Address} {data : Frame → ByteArray}
    -- Each frame executes identically under the replacement.
    (H : ∀ (i : Nat) (f : Frame), env.tx.frames[i]? = some f → ∀ (run : FrameRun),
      executeFrame .hegota blockEnv (envWith data env) fees.gasPrice precompiles i
          (replaceProofData data f) run =
        executeFrame .hegota blockEnv env fees.gasPrice precompiles i f run) :
    -- The full frame transaction outcome is unchanged.
    processFrameTransaction .hegota blockEnv validation (envWith data env) fees baseFee blobBaseFee
        state precompiles =
      processFrameTransaction .hegota blockEnv validation env fees baseFee blobBaseFee state
        precompiles := by
  have hrf : runFrames .hegota blockEnv (envWith data env) fees.gasPrice precompiles
        (env.tx.frames.map (replaceProofData data)) 0 =
      runFrames .hegota blockEnv env fees.gasPrice precompiles env.tx.frames 0 :=
    funext (runFrames_congr env.tx.frames 0 (fun i f hf run => by simpa using H i f hf run))
  unfold processFrameTransaction
  dsimp only
  rw [show (envWith data env).tx.frames = env.tx.frames.map (replaceProofData data) from rfl,
    show (FrameLoop.start (envWith data env).tx state) = FrameLoop.start env.tx state from rfl,
    hrf]
  cases hr : runFrames .hegota blockEnv env fees.gasPrice precompiles env.tx.frames 0
      (FrameLoop.start env.tx state) with
  | error e => rfl
  | ok run =>
    dsimp only [bind, Except.bind]
    rw [unused_congr data env.tx.frames run.receipts,
      show (envWith data env).standardGasLimit = env.standardGasLimit from rfl,
      show (envWith data env).maxCost = env.maxCost from rfl, disbursement_envWith]

/-- A frame that is no proof frame keeps its data. -/
private theorem replace_of_ne {data : Frame → ByteArray} {f : Frame} (h : f.mode ≠ .proof) :
    replaceProofData data f = f := by
  unfold replaceProofData
  simp [h]

/-- New proof bytes of the same length and claim keep every `HASCLAIM` answer on a slice. -/
private theorem hasClaim_viewWith {data : Frame → ByteArray} {v : FrameView}
    (hshape : ProofDataKeepsClaim data v.env.tx.frames) (verifier : U256) (slice : ByteArray) :
    (viewWith data v).env.hasClaim verifier slice = v.env.hasClaim verifier slice := by
  have key : (envWith data v.env).provesClaim verifier
        ((envWith data v.env).resolvedClaim slice) =
      v.env.provesClaim verifier (v.env.resolvedClaim slice) :=
    provesClaim_replaceProofData v.env hshape verifier _
  unfold FrameTxEnv.hasClaim
  unfold viewWith
  rw [show ({ v with env := envWith data v.env } : FrameView).env = envWith data v.env from rfl]
  rw [key]


/-- Running the 21-byte verify contract gives the same outcome under replaced proof bytes. -/
private theorem run_congr {e : Evm .hegota FrameGasMeter} {view : FrameView} {frame : Frame}
    {key : U256} {data : Frame → ByteArray}
    {bound : Nat} {runChild : MessageRunner .hegota FrameGasMeter bound}
    -- Gas held is within the frame bound.
    {within : GasMeter.gasHeld e.gas ≤ bound}
    {bound' : Nat} {runChild' : MessageRunner .hegota FrameGasMeter bound'}
    -- Gas held is within the replaced frame bound.
    {within' : GasMeter.gasHeld (evmWith data view e).gas ≤ bound'}
    -- Proof replacement keeps each proof frame's length and claim.
    (hshape : ProofDataKeepsClaim data view.env.tx.frames)
    -- Contract bytecode.
    (hcode : e.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Initial program counter.
    (hpc : e.pc = 0) (hstack : e.stack.val = []) (hrunning : e.running = true)
    -- No prior execution error.
    (herror : e.error = none) (hmem : e.memory = .empty)
    -- Frame view on the message.
    (hview : e.message.txEnv.frame = some view) (hpure : e.message.txEnv.pure = false)
    -- Current frame in the view.
    (hframe : view.frame? = some frame) (hmode : frame.mode = .verify)
    -- Message target matches the resolved frame target.
    (ht : e.message.currentTarget = view.env.tx.resolveTarget frame)
    -- Calldata key word.
    (hkey : loadWord e.message.calldata 0 32 = key) (hgas : 64 ≤ e.gas.gasLeft) :
    -- Resulting execution property.
    (∃ a a', runFrame (step .hegota) (step_decreases .hegota) bound runChild e within = .ok a ∧
        runFrame (step .hegota) (step_decreases .hegota) bound' runChild' (evmWith data view e)
          within' = .ok a' ∧ Fields a = Fields a') ∨
      (∃ err, runFrame (step .hegota) (step_decreases .hegota) bound runChild e within =
          .error err ∧
        runFrame (step .hegota) (step_decreases .hegota) bound' runChild' (evmWith data view e)
          within' = .error err) := by
  have hnp : frame.mode ≠ .proof := by rw [hmode]; decide
  have hframe' : (viewWith data view).frame? = some frame := frame?_viewWith data view hframe hnp
  have hpure' : (evmWith data view e).message.txEnv.pure = false := pure_evmWith hframe hnp
  have hclaim : ∀ v s, (viewWith data view).env.hasClaim v s = view.env.hasClaim v s :=
    fun v s => hasClaim_viewWith hshape v s
  have ht' : (evmWith data view e).message.currentTarget =
      (viewWith data view).env.tx.resolveTarget frame := ht
  have base := verify66_account e view frame key runChild within hcode hpc hstack
    hrunning herror hmem hview hpure hframe hmode hkey hgas
  have base' := verify66_account (evmWith data view e) (viewWith data view) frame key
    runChild' within' hcode hpc hstack hrunning herror hmem rfl hpure' hframe' hmode hkey hgas
  simp only [hclaim] at base'
  cases hok : view.env.hasClaim 0x81a3 (memoryReadBytes
        (memoryExtend (ByteArray.empty ++ wordBytes 0x2020 ++ wordBytes key) 32) 30 66) with
  | false =>
    obtain ⟨a1, h1, -, h1e, h1s, h1u, h1g, h1p, h1b⟩ := base.1 hok
    obtain ⟨a2, h2, -, h2e, h2s, h2u, h2g, h2p, h2b⟩ := base'.1 hok
    refine Or.inl ⟨a1, a2, h1, h2, ?_⟩
    simp only [Fields, h1e, h2e, h1s, h2s, h1u, h2u]
    exact congrArg (fun g => (some EvmError.revert, e.state, e.substate, g))
      (gas_ext (h1g.trans h2g.symm) (h1p.trans h2p.symm) (h1b.trans h2b.symm))
  | true =>
    have happ0 : ∀ o, attemptApproval .hegota (evmWith data view e).state (viewWith data view)
        (evmWith data view e).gas.pool (evmWith data view e).substate.frame 1 = o ↔
        attemptApproval .hegota e.state view e.gas.pool e.substate.frame 1 = o := by
      intro o
      rw [show (evmWith data view e).state = e.state from rfl,
        show (evmWith data view e).gas = e.gas from rfl,
        show (evmWith data view e).substate = e.substate from rfl,
        attemptApproval_viewWith e.state data view e.gas.pool e.substate.frame 1 hframe hnp]
    obtain ⟨e13, reach, st13⟩ := prefix_run e view key hcode hpc hstack hrunning
      herror hmem hview hpure hkey hgas
    obtain ⟨e13', reach', st13'⟩ := prefix_run (evmWith data view e)
      (viewWith data view) key hcode hpc hstack hrunning herror hmem rfl hpure' hkey hgas
    have sta := st13.cast rfl (by rw [hok]) rfl rfl
    have sta' := st13'.cast rfl (by rw [hclaim, hok]) rfl rfl
    cases happ : attemptApproval .hegota e.state view e.gas.pool e.substate.frame 1 with
    | approved state pool st =>
      have hpool : pool ≤ e.gas.pool := by
        obtain ⟨-, -, -, -, -, hfits, htaken⟩ :=
          attemptApproval_approved_payment happ hframe (by decide)
        omega
      obtain ⟨a1, h1, -, h1e, h1s, h1u, h1g, h1p, h1b⟩ :=
        base.2.1 hok ht state pool st happ hpool
      obtain ⟨a2, h2, -, h2e, h2s, h2u, h2g, h2p, h2b⟩ :=
        base'.2.1 hok ht' state pool st ((happ0 _).mpr happ) hpool
      refine Or.inl ⟨a1, a2, h1, h2, ?_⟩
      simp only [Fields, h1e, h2e, h1s, h2s, h1u, h2u]
      exact congrArg (fun g => ((none : Option EvmError), state,
          { e.substate with frame := st }, g))
        (gas_ext (h1g.trans h2g.symm) (h1p.trans h2p.symm) (h1b.trans h2b.symm))
    | refused =>
      obtain ⟨a1, okstep1, hstop1, h1e, h1s, h1u, h1g, h1p, h1b⟩ :=
        run_approve_refused sta hview hframe hmode (by decide) ht happ
      obtain ⟨a2, okstep2, hstop2, h2e, h2s, h2u, h2g, h2p, h2b⟩ :=
        run_approve_refused sta' rfl hframe' hmode (by decide) ht' ((happ0 _).mpr happ)
      have s14 : Step .hegota e13 a1 := St.step sta (by simp [hcode]) (by simp [hcode])
        (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure rfl okstep1
      have s14' : Step .hegota e13' a2 := St.step sta' (by simp [evmWith, hcode])
        (by simp [evmWith, hcode]) (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure'
        rfl okstep2
      refine Or.inl ⟨a1, a2,
        runFrame_of_reaches (reach.trans (Reaches.single s14)) hstop1 within,
        runFrame_of_reaches (reach'.trans (Reaches.single s14')) hstop2 within', ?_⟩
      simp only [Fields, h1e, h2e, h1s, h2s, h1u, h2u]
      exact congrArg (fun g => (some EvmError.revert, e.state, e.substate, g))
        (gas_ext (h1g.trans h2g.symm) (h1p.trans h2p.symm) (h1b.trans h2b.symm))
    | halted =>
      have hstep : step .hegota e13 = .error .outOfGas :=
        stepError sta (by simp [hcode]) (by simp [hcode])
          (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure rfl
          (run_approve_halted sta hview hframe hmode (by decide) ht happ)
      have hstep' : step .hegota e13' = .error .outOfGas :=
        stepError sta' (by simp [evmWith, hcode]) (by simp [evmWith, hcode])
          (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure' rfl
          (run_approve_halted sta' rfl hframe' hmode (by decide) ht' ((happ0 _).mpr happ))
      refine Or.inl ⟨_, _,
        runFrame_of_reaches (reach.trans (Reaches.single
          (Step.halt sta.2.2.2.1 hstep (by decide)))) rfl within,
        runFrame_of_reaches (reach'.trans (Reaches.single
          (Step.halt sta'.2.2.2.1 hstep' (by decide)))) rfl within', ?_⟩
      simp only [Fields, exceptionalHalt, sta.2.2.2.2.2.2.2.2.2.2.1,
        sta'.2.2.2.2.2.2.2.2.2.2.1, sta.2.2.2.2.2.2.2.2.2.2.2.1,
        sta'.2.2.2.2.2.2.2.2.2.2.2.1, sta.2.2.1, sta'.2.2.1]
      rfl
    | aborted serr =>
      have hstep : step .hegota e13 = .error (.state serr) :=
        stepError sta (by simp [hcode]) (by simp [hcode])
          (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure rfl
          (run_approve_aborted sta hview hframe hmode (by decide) ht happ)
      have hstep' : step .hegota e13' = .error (.state serr) :=
        stepError sta' (by simp [evmWith, hcode]) (by simp [evmWith, hcode])
          (by decide : Op.ofByte .hegota 0xaa = some .approve) hpure' rfl
          (run_approve_aborted sta' rfl hframe' hmode (by decide) ht' ((happ0 _).mpr happ))
      refine Or.inr ⟨.state serr, ?_, ?_⟩
      · rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach within]
        exact runFrame_of_step_eq_abort sta.2.2.2.1 hstep rfl
      · rw [runFrame_eq_of_reaches Step.gasHeld_le Step.runFrame_eq reach' within']
        exact runFrame_of_step_eq_abort sta'.2.2.2.1 hstep' rfl


/-- Running the verify contract message gives the same fields under replaced proof bytes. -/
private theorem processMessage_congr {m : Message .hegota}
    {state : EthLib.Execution.State.TransactionState} {substate : Substate}
    {meter : FrameGasMeter}
    -- Initial gas held is within the message gas limit.
    {held : GasMeter.gasHeld meter ≤ m.gas}
    {data : Frame → ByteArray} {view : FrameView} {frame : Frame} {key : U256}
    -- Initial gas held is within the replaced message gas limit.
    {held' : GasMeter.gasHeld meter ≤
      { m with txEnv := { m.txEnv with frame := some (viewWith data view) } }.gas}
    -- Proof replacement keeps each proof frame's length and claim.
    (hshape : ProofDataKeepsClaim data view.env.tx.frames)
    -- Contract bytecode.
    (hcode : m.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Frame view on the message.
    (hview : m.txEnv.frame = some view) (hpure : m.txEnv.pure = false)
    -- Current frame in the view.
    (hframe : view.frame? = some frame) (hmode : frame.mode = .verify)
    -- Message target matches the resolved frame target.
    (ht : m.currentTarget = view.env.tx.resolveTarget frame)
    -- Calldata key word.
    (hkey : loadWord m.calldata 0 32 = key) (hgas : 64 ≤ meter.gasLeft)
    -- Target is not a protocol verifier.
    (hpv : m.codeAddress.filter (isProtocolVerifier .hegota) = none)
    -- Target is not a precompile.
    (hpre : precompileAddress .hegota m = none) :
    -- Resulting execution property.
    (processMessage .hegota
          { m with txEnv := { m.txEnv with frame := some (viewWith data view) } } state substate
          meter held').map (fun x => Fields x.val) =
      (processMessage .hegota m state substate meter held).map (fun x => Fields x.val) :=
  processMessage_congr_of
    (fun _bd _bd' rc rc' s2 sub2 w w' => run_congr (e := startFrame m s2 sub2 meter) (view := view)
      (data := data) (frame := frame) (key := key)
      (within := w) (within' := w') (runChild := rc) (runChild' := rc') hshape hcode
      rfl rfl rfl rfl rfl hview hpure hframe hmode ht hkey hgas) hpv hpre


private theorem executeFrame_verify {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv}
    {gp : Nat} {precompiles : Address → Option Address} {index : Nat} {f : Frame}
    {run : FrameRun} {data : Frame → ByteArray} {key : U256}
    -- Proof replacement keeps each proof frame's length and claim.
    (hshape : ProofDataKeepsClaim data env.tx.frames)
    -- Frame mode condition.
    (hmode : f.mode = .verify) (hindex : env.tx.frames[index]? = some f)
    -- Verify target runs contract code rather than default code.
    (hcodehash : ¬(((run.state.recordAccountRead (env.tx.resolveTarget f)).getAccount
        (env.tx.resolveTarget f)).codeHash = EthLib.Execution.State.EMPTY_CODE_HASH ∨
        isKeyedAccount .hegota (run.state.recordAccountRead (env.tx.resolveTarget f))
            (env.tx.resolveTarget f)))
    -- First-frame preparation hypotheses.
    (hfirst : ∃ first : FirstFrame .hegota FrameGasMeter,
      prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
            (frameCall .hegota blockEnv env gp precompiles index f
            { run with
              state := (if f.value ≠ 0 then
                            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                                (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).1
            (if f.value ≠ 0 then
                (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
          else run.state.recordAccountRead (env.tx.resolveTarget f))
            (frameCall .hegota blockEnv env gp precompiles index f
            { run with
              state := (if f.value ≠ 0 then
                            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                                (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).2 []
            ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first ∧
      first.message.code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
        0x5f, 0x35, 0x60, 0x20, 0x52,
        0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
        0x5f, 0x5f, 0xaa]⟩ ∧ 64 ≤ GasMeter.gasLeft first.meter ∧
        first.message.codeAddress.filter (isProtocolVerifier .hegota) = none ∧
        precompileAddress .hegota first.message = none ∧
        loadWord first.message.calldata 0 32 = key) :
    -- Resulting execution property.
    executeFrame .hegota blockEnv (envWith data env) gp precompiles index f run =
      executeFrame .hegota blockEnv env gp precompiles index f run := by
  have hnp : f.mode ≠ .proof := by rw [hmode]; decide
  unfold executeFrame
  dsimp only
  rw [resolveTarget_envWith, show (envWith data env).tx.sender = env.tx.sender from rfl,
    show frameOrigin (envWith data env) f = frameOrigin env f from rfl, frameCall_envWith,
    runsSetDelegate_envWith, runsKeyedSetDelegate_verify hmode,
    runsKeyedSetDelegate_verify hmode, hmode,
    ite_eq_right (show ¬(FrameMode.verify = FrameMode.proof) by decide),
    ite_eq_right (show ¬(FrameMode.verify = FrameMode.proof) by decide),
    ite_eq_right (c := FrameMode.verify = FrameMode.verify ∧
        frameHasPrecompile .hegota precompiles (env.tx.resolveTarget f) = false ∧
        (!isProtocolVerifier .hegota (env.tx.resolveTarget f)) = true ∧
        (((run.state.recordAccountRead (env.tx.resolveTarget f)).getAccount
            (env.tx.resolveTarget f)).codeHash = EthLib.Execution.State.EMPTY_CODE_HASH ∨
          isKeyedAccount .hegota (run.state.recordAccountRead (env.tx.resolveTarget f))
            (env.tx.resolveTarget f)))
      (fun h => hcodehash h.2.2.2),
    ite_eq_right (c := FrameMode.verify = FrameMode.verify ∧
        frameHasPrecompile .hegota precompiles (env.tx.resolveTarget f) = false ∧
        (!isProtocolVerifier .hegota (env.tx.resolveTarget f)) = true ∧
        (((run.state.recordAccountRead (env.tx.resolveTarget f)).getAccount
            (env.tx.resolveTarget f)).codeHash = EthLib.Execution.State.EMPTY_CODE_HASH ∨
          isKeyedAccount .hegota (run.state.recordAccountRead (env.tx.resolveTarget f))
            (env.tx.resolveTarget f)))
      (fun h => hcodehash h.2.2.2)]
  split
  · rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hpf : prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
      (frameCall .hegota blockEnv env gp precompiles index f
        { run with
              state := (if f.value ≠ 0 then
                  (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).1
      (if f.value ≠ 0 then
            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
              (frameOrigin env f)
          else run.state.recordAccountRead (env.tx.resolveTarget f))
      (frameCall .hegota blockEnv env gp precompiles index f
        { run with
              state := (if f.value ≠ 0 then
                  (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).2 []
      ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) with
  | error ep =>
    obtain ⟨first0, hpf0, -⟩ := hfirst
    exact absurd (hpf0.symm.trans hpf) (by simp)
  | ok first =>
    obtain ⟨first0, hpf0, hc, hg, hpvm, hprem, hd0⟩ := hfirst
    have hfe : first0 = first := Except.ok.inj (hpf0.symm.trans hpf)
    rw [hfe] at hc hg hpvm hprem hd0
    rw [prepareFirstFrame_ok_txEnv _ (by simp [frameCall]) hpf]
    obtain ⟨hte, hct, hdt, hbe⟩ := prepareFirstFrame_keeps hpf
    have hview : first.message.txEnv.frame = some (⟨env, index, run.receipts⟩ : FrameView) := by
      rw [hte]; rfl
    have hpure : first.message.txEnv.pure = false := by
      simp only [TransactionEnvironment.pure, hview, Option.any_some, FrameView.frame?, hindex,
        hmode]
      simp
    have ht : first.message.currentTarget =
        (⟨env, index, run.receipts⟩ : FrameView).env.tx.resolveTarget f := by
      rw [hct]; rfl
    dsimp only [Except.map]
    rw [← hte]
    rcases disj_of_map (processMessage_congr (data := data)
        (view := ⟨env, index, run.receipts⟩) (frame := f) (key := key)
        hshape hc hview hpure hindex hmode ht hd0 hg hpvm hprem) with
      ⟨xL, xR, h1, h2, hf⟩ | ⟨e, h1, h2⟩
    · rw [h1, h2]
      simp only [Fields, Prod.mk.injEq] at hf
      obtain ⟨he, hs, hu, hgg⟩ := hf
      dsimp only [bind, Except.bind]
      rw [he, hs, hu, hgg, runsSetDelegate_verify hmode,
        ite_eq_right (show ¬(false = true) by decide),
        ite_eq_right (show ¬(false = true) by decide)]
    · rw [h1, h2]
      dsimp only [bind, Except.bind]


private theorem executeFrame_sender {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv}
    {gp : Nat} {precompiles : Address → Option Address} {index : Nat} {f : Frame}
    {run : FrameRun} {data : Frame → ByteArray}
    -- Frame mode condition.
    (hmode : f.mode = .sender) (hdsize : f.data.size < 1)
    -- First-frame preparation hypotheses.
    (hfirst : ∃ first : FirstFrame .hegota FrameGasMeter,
      prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
            (frameCall .hegota blockEnv env gp precompiles index f
            { run with
              state := (if f.value ≠ 0 then
                            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                                (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).1
            (if f.value ≠ 0 then
                (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
          else run.state.recordAccountRead (env.tx.resolveTarget f))
            (frameCall .hegota blockEnv env gp precompiles index f
            { run with
              state := (if f.value ≠ 0 then
                            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                                (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).2 []
            ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) = .ok first ∧
      first.message.code = .empty ∧
        first.message.codeAddress.filter (isProtocolVerifier .hegota) = none ∧
        precompileAddress .hegota first.message = none) :
    -- Resulting execution property.
    executeFrame .hegota blockEnv (envWith data env) gp precompiles index f run =
      executeFrame .hegota blockEnv env gp precompiles index f run := by
  unfold executeFrame
  dsimp only
  rw [resolveTarget_envWith, show (envWith data env).tx.sender = env.tx.sender from rfl,
    show frameOrigin (envWith data env) f = frameOrigin env f from rfl, frameCall_envWith,
    runsSetDelegate_envWith, runsKeyedSetDelegate_short hdsize,
    runsKeyedSetDelegate_short hdsize, hmode,
    ite_eq_right (show ¬(FrameMode.sender = FrameMode.proof) by decide),
    ite_eq_right (show ¬(FrameMode.sender = FrameMode.proof) by decide),
    ite_eq_right (c := FrameMode.sender = FrameMode.verify ∧
        frameHasPrecompile .hegota precompiles (env.tx.resolveTarget f) = false ∧
        (!isProtocolVerifier .hegota (env.tx.resolveTarget f)) = true ∧
        (((run.state.recordAccountRead (env.tx.resolveTarget f)).getAccount
            (env.tx.resolveTarget f)).codeHash = EthLib.Execution.State.EMPTY_CODE_HASH ∨
          isKeyedAccount .hegota (run.state.recordAccountRead (env.tx.resolveTarget f))
            (env.tx.resolveTarget f)))
      (fun h => absurd h.1 (by decide)),
    ite_eq_right (c := FrameMode.sender = FrameMode.verify ∧
        frameHasPrecompile .hegota precompiles (env.tx.resolveTarget f) = false ∧
        (!isProtocolVerifier .hegota (env.tx.resolveTarget f)) = true ∧
        (((run.state.recordAccountRead (env.tx.resolveTarget f)).getAccount
            (env.tx.resolveTarget f)).codeHash = EthLib.Execution.State.EMPTY_CODE_HASH ∨
          isKeyedAccount .hegota (run.state.recordAccountRead (env.tx.resolveTarget f))
            (env.tx.resolveTarget f)))
      (fun h => absurd h.1 (by decide))]
  split
  · rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hpf : prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
      (frameCall .hegota blockEnv env gp precompiles index f
        { run with
              state := (if f.value ≠ 0 then
                  (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).1
      (if f.value ≠ 0 then
            (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
              (frameOrigin env f)
          else run.state.recordAccountRead (env.tx.resolveTarget f))
      (frameCall .hegota blockEnv env gp precompiles index f
        { run with
              state := (if f.value ≠ 0 then
                  (run.state.recordAccountRead (env.tx.resolveTarget f)).recordAccountRead
                    (frameOrigin env f)
                else run.state.recordAccountRead (env.tx.resolveTarget f)) }).2 []
      ((∅ : Std.ExtTreeSet Address).insert env.tx.sender) with
  | error ep =>
    obtain ⟨first0, hpf0, -⟩ := hfirst
    exact absurd (hpf0.symm.trans hpf) (by simp)
  | ok first =>
    obtain ⟨first0, hpf0, hc, hpvm, hprem⟩ := hfirst
    have hfe : first0 = first := Except.ok.inj (hpf0.symm.trans hpf)
    rw [hfe] at hc hpvm hprem
    rw [prepareFirstFrame_ok_txEnv _ (by simp [frameCall]) hpf]
    obtain ⟨hte, hct, hdt, hbe⟩ := prepareFirstFrame_keeps hpf
    dsimp only [Except.map]
    rw [← hte]
    rcases disj_of_map (processMessage_congr_empty (data := data)
        (view := ⟨env, index, run.receipts⟩) hc hpvm hprem) with
      ⟨xL, xR, h1, h2, hf⟩ | ⟨e, h1, h2⟩
    · rw [h1, h2]
      simp only [Fields, Prod.mk.injEq] at hf
      obtain ⟨he, hs, hu, hgg⟩ := hf
      dsimp only [bind, Except.bind]
      rw [he, hs, hu, hgg, runsSetDelegate_short hdsize,
        ite_eq_right (show ¬(false = true) by decide),
        ite_eq_right (show ¬(false = true) by decide)]
    · rw [h1, h2]
      dsimp only [bind, Except.bind]

/-- Replacing proof bytes that keep length and claim leaves frame execution unchanged. -/
theorem processFrameTransaction_replaceProofData {blockEnv : BlockEnvironment .hegota}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : EthLib.Execution.State.TransactionState}
    {precompiles : Address → Option Address} {data : Frame → ByteArray} {p v sf : Frame}
    {key : U256} {tp tv tsf : Address} {paid : Std.ExtTreeSet Address} {code : ByteArray}
    -- Transaction frames list.
    (hframes : env.tx.frames = [p, v, sf])
    -- Proof replacement keeps each proof frame's length and claim.
    (hshape : ProofDataKeepsClaim data env.tx.frames)
    -- Resolved proof frame target.
    (htp : tp = env.tx.resolveTarget p) (htv : tv = env.tx.resolveTarget v)
    -- Resolved sender frame target.
    (htsf : tsf = env.tx.resolveTarget sf)
    -- Initial paid-address set.
    (hpaid : paid = (∅ : Std.ExtTreeSet Address).insert env.tx.sender)
    -- Contract bytecode.
    (hcode : code = ⟨#[0x61, 0x20, 0x20, 0x5f, 0x52,
      0x5f, 0x35, 0x60, 0x20, 0x52,
      0x60, 0x42, 0x60, 0x1e, 0x61, 0x81, 0xa3, 0xb4,
      0x5f, 0x5f, 0xaa]⟩)
    -- Proof frame mode.
    (hpmode : p.mode = .proof) (hvmode : v.mode = .verify) (hsmode : sf.mode = .sender)
    -- Sender frame carries no set-delegate selector.
    (hsdata : sf.data.size < 1)
    -- Proof target is a protocol verifier.
    (hppv : isProtocolVerifier .hegota tp = true)
    -- Protocol verifier verdict is unchanged by replacement.
    (hverdict : proveProtocolInput blockEnv.verifiers tp
        (verifierInput
          { env with tx := { env.tx with frames := env.tx.frames.map (replaceProofData data) } }
            (replaceProofData data p))
        (p.limits.execution.toNat - accountAccessCost .hegota false) =
      proveProtocolInput blockEnv.verifiers tp (verifierInput env p)
        (p.limits.execution.toNat - accountAccessCost .hegota false))
    -- Verify target runs contract code rather than default code.
    (hvcode : ∀ run : FrameRun, ¬(((run.state.recordAccountRead tv).getAccount tv).codeHash =
      EthLib.Execution.State.EMPTY_CODE_HASH ∨
      isKeyedAccount .hegota (run.state.recordAccountRead tv) tv))
    -- First-frame preparation hypotheses.
    (hfirst : ∀ (f : Frame) (i : Nat) (t : Address) (run : FrameRun)
        -- Precondition `st`.
        (st : EthLib.Execution.State.TransactionState) (call : Message .hegota × Substate),
      -- Hypothesis.
      (f = v ∧ i = 1 ∧ t = tv) ∨ (f = sf ∧ i = 2 ∧ t = tsf) →
      st = (if f.value ≠ 0 then
            (run.state.recordAccountRead t).recordAccountRead (frameOrigin env f)
        else run.state.recordAccountRead t) →
      call = frameCall .hegota blockEnv env fees.gasPrice precompiles i f
        { run with state := st } →
      ∃ first : FirstFrame .hegota FrameGasMeter,
        prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat call.1 st call.2 []
            paid = .ok first ∧
          first.message.codeAddress.filter (isProtocolVerifier .hegota) = none ∧
          precompileAddress .hegota first.message = none ∧
            (f = v → first.message.code = code ∧ 64 ≤ GasMeter.gasLeft first.meter ∧
            loadWord first.message.calldata 0 32 = key) ∧
            (f = sf → first.message.code = .empty)) :
    -- Resulting execution property.
    processFrameTransaction .hegota blockEnv validation
        { env with tx := { env.tx with frames := env.tx.frames.map (replaceProofData data) } }
        fees baseFee blobBaseFee state precompiles =
      processFrameTransaction .hegota blockEnv validation env fees baseFee blobBaseFee state
        precompiles := by
  subst htp
  subst htv
  subst htsf
  subst hpaid
  subst hcode
  refine processFrameTransaction_congr (data := data) (fun i f hf run => ?_)
  rw [hframes] at hf
  match i, hf with
  | 0, hf =>
    have hfp : f = p := by simpa using hf.symm
    rw [hfp]
    exact executeFrame_replace_proof hpmode (proveClaim_replace_protocol hppv hverdict)
  | 1, hf =>
    have hfv : f = v := by simpa using hf.symm
    rw [hfv, replace_of_ne (by rw [hvmode]; decide)]
    refine executeFrame_verify (key := key) hshape hvmode (by rw [hframes]; rfl) (hvcode run) ?_
    obtain ⟨first, hpf, hfilt, hpre, hv, -⟩ :=
      hfirst v 1 (env.tx.resolveTarget v) run _ _ (.inl ⟨rfl, rfl, rfl⟩) rfl rfl
    obtain ⟨hc, hg, hd0⟩ := hv rfl
    exact ⟨first, hpf, hc, hg, hfilt, hpre, hd0⟩
  | 2, hf =>
    have hfs : f = sf := by simpa using hf.symm
    rw [hfs, replace_of_ne (by rw [hsmode]; decide)]
    refine executeFrame_sender hsmode hsdata ?_
    obtain ⟨first, hpf, hfilt, hpre, -, hs⟩ :=
      hfirst sf 2 (env.tx.resolveTarget sf) run _ _ (.inr ⟨rfl, rfl, rfl⟩) rfl rfl
    exact ⟨first, hpf, hs rfl, hfilt, hpre⟩


end EthLib.Execution.Transactions

