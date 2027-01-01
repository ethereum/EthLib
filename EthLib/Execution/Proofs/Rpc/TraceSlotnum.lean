module

public import EthLib.Execution.Proofs.Rpc.TraceGas
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Gas.StateGas
import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData
import EthLib.Execution.Proofs.Evm.Logic.Environment

/-!
# Proofs: SLOTNUM in a block trace

[EIP-7843] gives the word and the price, and the [opcode logger] records each stack bottom first.

[EIP-7843]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7843.md#specification
[opcode logger]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml#L112-L220
-/

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

/-- A completed SLOTNUM costs 2.

The very next entry has the same depth and the previous stack with the slot on top. -/
@[expose] public def SlotnumPushesSlot (slot : U256) (logs : Array StructLog) : Prop :=
  ∀ i entry, logs[i]? = some entry → entry.op = "SLOTNUM" → entry.error = none →
    entry.gasCost = 2 ∧ ∃ stack next,
      entry.stack = some stack ∧ logs[i + 1]? = some next ∧
      next.depth = entry.depth ∧ next.stack = some (stack ++ [slot])

private abbrev GlamsterdamFrame := Evm .glamsterdam StateGasMeter

private def slotWord (env : BlockEnvironment .glamsterdam) : U256 :=
  BitVec.ofNat 256 (env.slotNumber (by decide)).toNat

-- Only SLOTNUM has this name: a PUSH, DUP, SWAP or LOG differs in its first two letters.
private theorem op_of_slotnum {byte : UInt8} {op : Option Op}
    (h : mnemonicOf .glamsterdam byte op = "SLOTNUM") : op = some .slotnum := by
  have initial := congrArg (fun s => s.toList.take 2) h
  cases op with
  | none =>
    by_cases bad : byte = 0xfe <;> simp [mnemonicOf, bad, toString] at initial
  | some op =>
    have hf : ¬Fork.glamsterdam < .paris := by decide
    cases op <;> simp [mnemonicOf, opMnemonic, hf] at h ⊢
    all_goals simp [mnemonicOf, opMnemonic, toString] at initial

-- The opcode cannot send a message or end its frame, even at the last byte of its code.
private theorem slotnum_next
    -- The interpreter steps a running frame.
    {evm : GlamsterdamFrame} {result} (running : evm.running = true)
    -- This is the actual result of the step.
    (stepped : step .glamsterdam evm = result)
    -- The opcode at the program counter is SLOTNUM and the step has no error.
    (op : stepOp evm = some .slotnum) (ok : stepError result = none) :
    -- The step costs two units of execution gas.
    stepCost evm result = 2 ∧
      -- The same frame keeps running with code, at the same depth.
      ∃ after : GlamsterdamFrame, result = .ok (.next after) ∧ after.running = true ∧
        after.code.size ≠ 0 ∧ after.message.depth = evm.message.depth ∧
        -- The slot is on top of the old stack.
        after.stack.val = slotWord evm.message.blockEnv :: evm.stack.val := by
  unfold stepOp at op
  split at op
  case isFalse => contradiction
  rename_i pc
  have decoded : stepOp evm = some .slotnum := by simp [stepOp, pc, op]
  simp only [step, stepWith, pc, ↓reduceDIte, op, id,
    Logic.instruction_slotnum (fork := .glamsterdam) (by decide)] at stepped
  -- A full stack or a failed charge would have recorded an error.
  rcases Nat.lt_or_eq_of_le evm.stack.property with room | full
  · obtain ⟨run, table, effect⟩ := environmentStep_slotnum (by decide) (evm := evm) room
    simp only [environmentStep, show Fork.glamsterdam ≤ .glamsterdam from by decide,
      ↓reduceDIte, Option.some.injEq] at table
    subst run
    rw [effect] at stepped
    cases charge : GasMeter.charge evm.gas GasCosts.BASE with
    | error e =>
      rw [charge] at stepped
      subst result
      cases ok
    | ok gas =>
      simp only [charge, Functor.map, Except.map] at stepped
      subst result
      change StateGasMeter.charge evm.gas 2 = .ok gas at charge
      obtain ⟨enough, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp charge
      refine ⟨?_, _, rfl, running, Nat.ne_of_gt (Nat.zero_lt_of_lt pc),
        rfl, rfl⟩
      rw [stepCost_next decoded (by decide) ok]
      simp only [GasMeter.gasHeld, StateGasMeter.gasHeld]
      omega
  · rw [readFrame_of_length_eq full] at stepped
    cases charge : GasMeter.charge evm.gas GasCosts.OPCODE_SLOTNUM <;>
      rw [charge] at stepped <;> subst result <;> cases ok

-- Only the last entry can still need a successor.
private def Tracks (slot : U256) (logs : Array StructLog)
    (pending : Nat → List U256 → Prop) : Prop :=
  ∀ i entry, logs[i]? = some entry → entry.op = "SLOTNUM" → entry.error = none →
    entry.gasCost = 2 ∧ ∃ stack, entry.stack = some stack ∧
      ((∃ next, logs[i + 1]? = some next ∧ next.depth = entry.depth ∧
        next.stack = some (stack ++ [slot])) ∨
        (i + 1 = logs.size ∧ pending entry.depth (stack ++ [slot])))

-- A running frame with code must record its stack on the very next step.
private def Pending (evm : GlamsterdamFrame) (depth : Nat) (stack : List U256) : Prop :=
  evm.running = true ∧ evm.code.size ≠ 0 ∧ evm.message.depth + 1 = depth ∧
    evm.stack.val.reverse = stack

private abbrev Done (slot : U256) (tracer : Tracer) : Prop :=
  Tracks slot tracer.logs (fun _ _ => False)

variable {slot : U256} {tracer : Tracer} {evm : GlamsterdamFrame}

private theorem Tracks.change {logs : Array StructLog} {p q : Nat → List U256 → Prop}
    (h : Tracks slot logs p) (imp : ∀ d xs, p d xs → q d xs) : Tracks slot logs q := by
  intro i e atI op ok
  obtain ⟨cost, xs, stack, next⟩ := h i e atI op ok
  exact ⟨cost, xs, stack, next.imp_right fun last => ⟨last.1, imp _ _ last.2⟩⟩

-- The new entry supplies any missing successor and can itself require one.
private theorem Tracks.push
    -- The entries so far agree with the current frame.
    (before : Tracks slot tracer.logs (Pending evm))
    -- The new entry records the depth of the frame.
    {e : StructLog} (depth : e.depth = evm.message.depth + 1)
    -- It records the same stack in reverse order.
    (stack : e.stack = some evm.stack.val.reverse)
    -- This condition must hold at the next observation.
    {p : Nat → List U256 → Prop}
    -- A completed SLOTNUM costs 2 and leaves the expected stack for the next step.
    (last : e.op = "SLOTNUM" → e.error = none →
      e.gasCost = 2 ∧ p e.depth (evm.stack.val.reverse ++ [slot])) :
    -- The longer log agrees with the new pending observation.
    Tracks slot (tracer.logs.push e) p := by
  intro i entry atI op ok
  rw [Array.getElem?_push] at atI
  split at atI
  · rename_i eq
    cases atI
    obtain ⟨cost, next⟩ := last op ok
    exact ⟨cost, _, stack, .inr ⟨by simp [eq], next⟩⟩
  obtain ⟨cost, xs, prev, next⟩ := before i entry atI op ok
  refine ⟨cost, xs, prev, .inl ?_⟩
  rw [Array.getElem?_push]
  rcases next with ⟨next, found, same, top⟩ | ⟨index, -, -, same, top⟩
  · obtain ⟨lt, -⟩ := Array.getElem?_eq_some_iff.mp found
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    exact ⟨next, found, same, top⟩
  · rw [ite_eq_left index]
    exact ⟨e, rfl, depth.trans same, stack.trans (congrArg some top)⟩

private def Following : Except EvmError (StepResult .glamsterdam StateGasMeter) →
    Nat → List U256 → Prop
  | .ok (.next after) => Pending after
  | _ => fun _ _ => False

variable {config : TraceConfig}
  (unlimited : config.limit = 0) (stacks : config.disableStack = false)
include unlimited stacks

private theorem record_tracks
    -- The step takes place in a running frame of this block.
    {result} (running : evm.running = true) (block : slotWord evm.message.blockEnv = slot)
    -- The interpreter gives the result that the logger sees.
    (stepped : step .glamsterdam evm = result)
    -- The current stack supplies any pending observation.
    (before : Tracks slot tracer.logs (Pending evm)) :
    -- Only an ordinary step to another frame state can leave an observation pending.
    Tracks slot (Tracer.record config evm result tracer).logs (Following result) := by
  unfold Tracer.record
  split
  · rename_i stopped
    have empty : evm.code.size = 0 := stopped.resolve_right fun h => h.1 unlimited
    exact before.change fun _ _ wait => False.elim (wait.2.1 empty)
  · refine before.push rfl (by simp only [stacks, Bool.false_eq_true, ↓reduceIte]) ?_
    intro op ok
    obtain ⟨cost, after, rfl, runs, code, depth, stack⟩ :=
      slotnum_next running stepped (op_of_slotnum op) ok
    refine ⟨cost, runs, code, congrArg (· + 1) depth, ?_⟩
    rw [stack, block, List.reverse_cons]

-- Induct on the same frame measure as the interpreter.
private theorem runFrameWith_done
    -- The child runner handles messages with less gas.
    {bound : Nat}
    {runChild : MessageRunnerIn (StateT Tracer (Except EvmError)) .glamsterdam StateGasMeter bound}
    -- Each child of this block supplies every successor before it returns.
    (children : ∀ caller message lt t r t',
      slotWord message.blockEnv = slot →
      runChild caller message lt t = .ok (r, t') → Done slot t → Done slot t')
    -- The frame and its gas bound.
    (evm : GlamsterdamFrame) (within : GasMeter.gasHeld evm.gas ≤ bound) (tracer : Tracer)
    -- The final frame and logger.
    {r : { after : GlamsterdamFrame // GasMeter.gasHeld after.gas ≤ bound }} {tracer' : Tracer}
    -- The observed run of the interpreter returns both.
    (h : runFrameWith (fun event => modify (Tracer.observe config event)) (step .glamsterdam)
      (step_decreases _) bound runChild evm within tracer = .ok (r, tracer'))
    -- The frame has the block slot.
    (block : slotWord evm.message.blockEnv = slot)
    -- The frame supplies any pending stack.
    (pre : Tracks slot tracer.logs (Pending evm)) :
    -- No completed SLOTNUM can be the last entry when the frame ends.
    Done slot tracer' := by
  induction hm : measure evm using Nat.strongRecOn generalizing evm tracer with
  | _ n ih =>
  subst hm
  generalize hrun : runFrameWith (fun event => modify (Tracer.observe config event))
    (step .glamsterdam) (step_decreases _) bound runChild evm within = run at h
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
      exact record_tracks unlimited stacks running block hs pre
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at h
      exact ih _ (step_decreases _ running hs) _ _ _ h
        (by rw [(stepRules_messageCode.step hs).1]; exact block)
        (record_tracks unlimited stacks running block hs pre) rfl
    · rename_i caller message resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at h
      generalize Nat.lt_of_lt_of_le (step_decreases _ running hs).1 within = lt at h
      -- A call or creation cannot itself be SLOTNUM.
      have fresh := record_tracks unlimited stacks running block hs pre
      have childSlot := (congrArg slotWord (env_of_step_eq_child hs).1).trans block
      cases hr : runChild caller message lt
          (Tracer.observe config (.step evm (.ok (.child caller message resume))) tracer) with
      | error e =>
        rw [hr] at h
        cases h
      | ok a =>
        obtain ⟨⟨child, used⟩, mid⟩ := a
        have post := children _ _ _ _ _ _ childSlot hr fresh
        rw [hr] at h
        -- The end of the message adds no entry.
        dsimp only [Tracer.observe, id] at h
        cases hres : resume child with
        | error e =>
          rw [runFrameWith_match_error hres] at h
          by_cases aborts : e.aborts <;>
            simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
              StateT.lift, Except.pure] at h
          · cases h
          · rw [← h.2]
            exact post
        | ok after =>
          rw [runFrameWith_match_ok hres] at h
          -- The caller resumes with its own message, even after a failed child.
          refine ih _ ((step_decreases _ running hs).2 child after used hres) _ _ _ h ?_
            (post.change fun _ _ nope => nope.elim) rfl
          rw [(sameContext_of_step_eq_child hs hres).message, message_incorporateChild,
            (stepRules_messageCode.step hs).1.1]
          exact block
  · simp only [running] at hrun
    subst hrun
    cases h
    exact pre.change fun _ _ wait => running wait.1

-- The message gas decreases across both calls and creations.
private theorem process_done
    -- The gas of the message bounds the gas of its children.
    (n : Nat) :
    -- Take any message with this much gas and the block slot.
    ∀ message : Message .glamsterdam, message.gas = n → slotWord message.blockEnv = slot →
      -- A call leaves no pending entry.
      (∀ state substate (meter : StateGasMeter) held tracer r tracer',
        processMessageWith (M := StateT Tracer (Except EvmError)) .glamsterdam
          (fun event => modify (Tracer.observe config event)) message state substate
          meter held tracer = .ok (r, tracer') →
        Done slot tracer → Done slot tracer') ∧
      -- A creation leaves none either.
      (∀ state substate (meter : StateGasMeter) held tracer r tracer',
        processCreateMessageWith (M := StateT Tracer (Except EvmError)) .glamsterdam
          (fun event => modify (Tracer.observe config event)) message state substate
          meter held tracer = .ok (r, tracer') →
        Done slot tracer → Done slot tracer') := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas block
  have call : ∀ state substate (meter : StateGasMeter) held tracer r tracer',
      processMessageWith (M := StateT Tracer (Except EvmError)) .glamsterdam
        (fun event => modify (Tracer.observe config event)) message state substate
        meter held tracer = .ok (r, tracer') →
      Done slot tracer → Done slot tracer' := by
    intro state substate meter held tracer r tracer' h fresh
    rw [processMessageWith] at h
    obtain ⟨⟨_, after⟩, h, same⟩ := Base.stateT_map_eq_ok h
    dsimp only at h same
    subst same
    by_cases ht : message.shouldTransferValue = true ∧ message.value ≠ 0
    all_goals
      first | simp only [ite_eq_left ht] at h | simp only [ite_eq_right ht] at h
      obtain ⟨⟨_, mid⟩, h1, hj⟩ := Base.stateT_bind_eq_ok h
      first | obtain rfl := stateT_liftExcept_state h1 | obtain rfl := stateT_pure_state h1
      cases hp : precompileAddress .glamsterdam message with
      | some address =>
        simp only [hp] at hj
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true] at hj
          obtain rfl := stateT_pure_state hj
          exact fresh
        · simp only [hd] at hj
          obtain rfl := processMessageWith_match_state (fun _ _ => ⟨_, rfl⟩)
            (fun _ => ⟨_, rfl⟩) hj
          exact fresh
      | none =>
        simp only [hp] at hj
        refine runFrameWith_done unlimited stacks
          (fun caller child lt t r t' hc hr hf => ?_) _ _ _ hj block
          (fresh.change fun _ _ nope => nope.elim)
        have lt' : child.gas < n := gas ▸ lt
        cases target : child.target <;> simp only [target] at hr
        · exact (ih _ lt' child rfl hc).2 _ _ _ _ _ _ _ hr hf
        · exact (ih _ lt' child rfl hc).1 _ _ _ _ _ _ _ hr hf
  refine ⟨call, fun state substate meter held tracer r tracer' h fresh => ?_⟩
  rw [processCreateMessageWith] at h
  obtain ⟨⟨_, mid⟩, h1, hrest⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := stateT_liftExcept_state h1
  obtain ⟨⟨⟨evm, used⟩, mid'⟩, h2, hdep⟩ := Base.stateT_bind_eq_ok hrest
  have post := call _ _ _ _ _ _ _ h2 fresh
  dsimp only at hdep
  obtain ⟨_, _, hdep⟩ := processCreateMessageWith_match_eq_ok (fun _ _ => rfl) hdep
  obtain rfl := stateT_pure_state hdep
  exact post

private theorem traceRun_done
    -- The transaction and its inputs in the block.
    {env : BlockEnvironment .glamsterdam} {state : State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- The observed transaction succeeds with this logger.
    (run : traceRun config env state included tx = .ok (out, tracer)) :
    -- All completed reads of the slot have a successor.
    Done (slotWord env) tracer := by
  simp only [traceRun, StateT.run, processTransactionWith, withForkMeter,
    show Fork.glamsterdam ≥ .glamsterdam from by decide, ↓reduceIte, runTransactionWith] at run
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨message, made, run⟩ := liftExcept_bind_eq_ok run
  have block : message.blockEnv = env := by
    cases transactionMessage_eq.symm.trans made
    rfl
  obtain ⟨⟨_, mid⟩, call, run⟩ := stateT_bind_eq_ok run
  -- Settlement and deletions record no steps.
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
  cases run
  have start : Done (slotWord env) {} := by
    intro i entry atI
    simp at atI
  refine processMessageCallWith_inv_of_firstFrameRuns (Done (slotWord env))
    (Tracer.observe config) Tracer.authorize (fun _ _ h => h) ?_ start call
  intro first prepared s r before ran
  -- Preparation can replace the code of the first frame but keeps the block.
  obtain ⟨⟨_, _, _, fields⟩, -⟩ := prepareFirstFrame_fields prepared
  have same : first.message.blockEnv = env := by rw [fields]; exact block
  have keeps := process_done unlimited stacks _ first.message rfl (congrArg slotWord same)
  rcases r with ⟨last, t⟩
  rcases ran with h | h
  · exact keeps.1 _ _ _ _ _ _ _ h before
  · exact keeps.2 _ _ _ _ _ _ _ h before

/-- In a block trace with no step limit that records stacks, SLOTNUM pushes the header slot. -/
public theorem traceBlock_slotnum
    -- The block and its transaction traces.
    {chain : BlockChain} {block : Block .glamsterdam Transaction} {traces : List TransactionTrace}
    -- The trace of this block succeeds.
    (traced : traceBlock config chain block = .ok traces)
    -- Take any transaction of the block.
    (i : Nat) (hi : i < traces.length) :
    -- At every depth the next stack shows the slot of the header.
    SlotnumPushesSlot (BitVec.ofNat 256 (block.header.slotNumber (by decide)).toNat)
      traces[i].structLogs := by
  have found := (traceBlock_eq_ok config traced).2 i hi
  unfold traceTransactionAt traceTransactionAtWith at found
  split at found
  · cases found
  obtain ⟨⟨env, body⟩, start, found⟩ := bind_ok_iff.mp found
  obtain ⟨before, -, found⟩ := bind_ok_iff.mp found
  obtain ⟨trace, ran, eq⟩ := map_ok_iff.mp found
  cases eq
  -- The environment comes from this header, before any transaction runs.
  unfold bodyStart at start
  obtain ⟨hashes, -, start⟩ := bind_ok_iff.mp start
  obtain ⟨_, -, start⟩ := bind_ok_iff.mp start
  obtain ⟨_, -, start⟩ := bind_ok_iff.mp start
  cases start
  unfold traceTransaction at ran
  obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨⟨_, t⟩, h, ran⟩ := bind_ok_iff.mp ran
  rw [← Except.ok.inj ran]
  have final := traceRun_done unlimited stacks (mapError_ok_iff.mp h)
  intro j entry atJ op ok
  obtain ⟨cost, xs, stack, next⟩ := final j entry atJ op ok
  obtain ⟨next, seen, depth, top⟩ := next.resolve_right fun wait => wait.2
  exact ⟨cost, xs, next, stack, seen, depth, top⟩

end EthLib.Execution.Rpc
