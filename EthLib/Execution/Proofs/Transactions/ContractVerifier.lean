module

public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Base.Proofs.ExceptRel
import EthLib.Execution.Proofs.Evm.Call.Delegation
import EthLib.Execution.Proofs.Evm.Call.Run
import EthLib.Execution.Proofs.Transactions.Process

/-!
# Acceptance by a contract verifier

From Hegotá, two [pure calls][pure] with the same code, input and gas agree on acceptance.

Both run at one fork with the standard precompiles and the same frame execution gas limit.

The state must supply code without delegation at each permitted precompile.

An accepted contract proof reads only its verifier and permitted precompiles.

The [block access list][bal] records these accounts.

[pure]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#pure-context
[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
-/

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.FrameTransactions

variable {fork : Fork}

/-- The call instruction can load the code of each permitted precompile without a delegation. -/
@[expose] public def PrecompileCodeAvailable (fork : Fork) (s : TransactionState) : Prop :=
  ∀ a, pureCallee fork a = true →
    ∃ code, s.getAccountCode a = .ok code ∧ isDelegation fork code = false

namespace ContractVerifier

private abbrev Machine (fork : Fork) := Evm fork FrameGasMeter

-- Each side maintains its own warm set and its own record of reads.
private structure Ready (entry : TransactionState) (m : Message fork) (s : TransactionState)
    (warmSet : Std.ExtTreeSet Address) : Prop where
  pure : m.txEnv.pure = true
  static : m.isStatic = true
  zero : m.value = 0
  depth : m.depth = 0
  standard : m.txEnv.precompiles = some
  available : PrecompileCodeAvailable fork s
  warm : ∀ a, pureCallee fork a = true → a ∈ warmSet
  -- The call checks the balance of the verifier, already read at entry.
  target : m.currentTarget ∈ s.accountReads
  storage : s.storageReads = entry.storageReads
  accounts : ∀ a, pureCallee fork a = false → (a ∈ s.accountReads ↔ a ∈ entry.accountReads)

-- Only the local machine and calldata must agree.
private structure LocalAgree (u v : TransactionState) (a b : Machine fork) : Prop where
  left : Ready u a.message a.state a.substate.accessedAddresses
  right : Ready v b.message b.state b.substate.accessedAddresses
  input : a.message.calldata = b.message.calldata
  eq : b = { a with message := b.message, state := b.state, substate := b.substate }

variable {u v : TransactionState} {a b : Machine fork}

private theorem popTopics_agree (h : LocalAgree u v a b) (n : Nat) :
    ExceptRel (fun x y => LocalAgree u v x.2 y.2) (popTopics a n) (popTopics b n) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    rw [h.eq]
    simp only [popTopics, popWord, bind_assoc, pure_bind]
    refine ExceptRel.bind_same (fun p _ => ?_)
    apply ExceptRel.bind (ih (a := { a with stack := p.2 })
      (b := { a with
        stack := p.2, message := b.message, state := b.state,
        substate := b.substate }) ⟨h.left, h.right, h.input, rfl⟩)
    exact fun same _ _ => same

-- Expand the local operations until both sides pop the same stack or pay the same charge.
local macro "local_steps" h:ident : tactic =>
  `(tactic| (
    rw [($h).eq]
    simp only [popWord, pushWord, chargeGasAndMemory, chargeGas, bind_assoc, pure_bind,
      ($h).input, ($h).left.zero, ($h).right.zero, ($h).left.static, ($h).right.static, ite_true]
    repeat' first
      | exact Eq.refl _
      | exact ExceptRel.ok_ok.mpr ⟨($h).left, ($h).right, ($h).input, rfl⟩
      | refine ExceptRel.bind_same (fun _ _ => ?_)
      | split))

private theorem instruction_agree {op : Op} {run : Machine fork → Except EvmError (Machine fork)}
    (hf : .hegota ≤ fork) (h : LocalAgree u v a b) (admitOp : op.pureAdmitted = true)
    (hr : instruction fork op = some run) :
    ExceptRel (LocalAgree u v) (run a) (run b) := by
  have hg : fork ≥ .glamsterdam := Nat.le_trans (by decide) hf
  apply instruction_cases hr <;> intro group
  · cases op <;> simp only [stackOnlyStep, hg, ite_true, reduceCtorEq] at group <;> cases group
    all_goals
      simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
        swapN, dupnStep, swapnStep, exchangeStep]
      local_steps h
  · cases op <;> simp only [controlFlowStep, reduceCtorEq] at group <;> cases group
    all_goals
      first
      | exact ExceptRel.ok_ok.mpr ⟨h.left, h.right, h.input, by rw [h.eq]; rfl⟩
      | simp only [jumpStep, jumpiStep, readFrame, jumpdestStep]
        local_steps h
  · cases op <;> simp only [memoryDataStep, reduceCtorEq] at group <;> cases group
    all_goals
      simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
        returndatacopyStep, readFrame]
      local_steps h
  · cases op <;> simp only [returnOpStep, reduceCtorEq] at group
    all_goals (try split at group) <;> cases group
    all_goals
      simp only [returnStep, revertStep, haltWithOutput]
      local_steps h
  -- Only CALLVALUE survives among the environment reads.
  · cases op <;> simp only [Op.pureAdmitted, environmentStep, reduceCtorEq] at admitOp group
    all_goals cases group
    unfold readFrame
    local_steps h
  · cases op <;> simp only [Op.pureAdmitted, accountStep, reduceCtorEq] at admitOp group
  · cases op <;> simp only [Op.pureAdmitted, storageStep, reduceCtorEq] at admitOp group
    cases group
    simp only [sstoreStep, hg, h.left.static, h.right.static, and_self, ite_true]
    exact Eq.refl _
  · cases op <;> simp only [Op.pureAdmitted, transientStorageStep, reduceCtorEq] at admitOp group
    split at group <;> cases group
    unfold tstoreStep
    local_steps h
  · cases op <;> simp only [logOpStep, reduceCtorEq] at group
    cases group
    rename_i n
    rw [h.eq]
    simp only [logStep, popWord, chargeGasAndMemory, chargeGas, bind_assoc, pure_bind]
    refine ExceptRel.bind_same (fun p _ => ExceptRel.bind_same (fun q _ => ?_))
    apply ExceptRel.bind (popTopics_agree (a := { a with stack := q.2 })
      (b := { a with
        stack := q.2, message := b.message, state := b.state, substate := b.substate })
      ⟨h.left, h.right, h.input, rfl⟩ n)
    intro x y same _ _
    simp only [same.left.static, same.right.static, ite_true]
    rw [same.eq]
    exact ExceptRel.bind_same (fun _ _ => Eq.refl _)
  · cases op <;> simp only [selfdestructOpStep, reduceCtorEq] at group
    cases group
    simp only [selfdestructStep, hg, h.left.static, h.right.static, and_self, ite_true]
    exact Eq.refl _
  · cases op <;>
      simp only [Op.pureAdmitted, frameStep, hf, ite_true, reduceCtorEq] at admitOp group
  · cases op <;> simp only [Op.pureAdmitted, setselfdelegateOpStep, reduceCtorEq] at admitOp group

/-! ## Calls to precompiles -/

-- Only the gas, output and error return to the verifier's local machine.
private structure Returned (a b x y : Machine fork) : Prop where
  gas : x.gas = y.gas
  output : x.output = y.output
  error : x.error = y.error
  leftState : x.state = a.state
  rightState : y.state = b.state
  leftSub : x.substate = a.substate.child
  rightSub : y.substate = b.substate.child

private def childRun (a : Machine fork) (m : Message fork) :=
  match m.target with
  | some _ => processMessage (Meter := FrameGasMeter) fork m a.state a.substate.child
  | none => processCreateMessage (Meter := FrameGasMeter) fork m a.state a.substate.child

private theorem childRun_precompile {m n : Message fork} {addr : Address}
    -- The fork permits a pure call to this address.
    (hf : .hegota ≤ fork) (hp : pureCallee fork addr = true)
    -- Both calls target that address.
    (ht : m.target = some addr) (ht' : n.target = some addr)
    -- Both execute at the target itself.
    (hc : m.codeAddress = some addr) (hc' : n.codeAddress = some addr)
    -- A static call sends zero value.
    (hv : m.value = 0) (hv' : n.value = 0)
    -- The transaction leaves the precompile at its own address.
    (hm : m.txEnv.precompiles = some) (hm' : n.txEnv.precompiles = some)
    -- Neither call disables precompiles.
    (hd : m.disablePrecompiles = false) (hd' : n.disablePrecompiles = false)
    -- The precompile receives the same bytes and gas.
    (hi : m.calldata = n.calldata) (hg : m.gas = n.gas) (hr : m.reservoir = n.reservoir)
    -- The callers may have unrelated states.
    (a b : Machine fork) :
    -- Both calls end and return the same gas, output and error.
    ∃ x y, childRun a m = .ok x ∧ childRun b n = .ok y ∧ Returned a b x.val y.val := by
  have paris : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hf)
  -- ECRECOVER is the only branch that can read the signer's code.
  simp only [pureCallee, Bool.and_eq_true] at hp
  have active := hp.1
  have ne : addr.toU256.toNat ≠ 1 := by
    intro he
    simp [he, hf] at hp
  have left := precompileAddress_of_precompiles hc (congrFun hm addr) active
  have right := precompileAddress_of_precompiles hc' (congrFun hm' addr) active
  simp only [childRun, ht, ht', processMessage_unfold, startState, paris, ite_false, hv, hv',
    ne_eq, not_true_eq_false, and_false, pure_bind, hc, hc', Option.filter, hd, hd',
    Bool.false_eq_true, left, right]
  cases protocol : isProtocolVerifier fork addr
  · simp only [Bool.false_eq_true, ite_false]
    split <;> rename_i ha <;> split <;> rename_i hb
    all_goals
      simp only [startFrame, hv, hv', not_true_eq_false, and_false, ite_false,
        runPrecompile, ne, hi, hg, hr] at ha hb
      -- The same table entry and charge decide both calls.
      split at ha <;> rename_i table <;> simp only [table] at hb
      all_goals try (split at ha <;> rename_i charge <;> simp only [charge] at hb)
      all_goals cases ha <;> cases hb
      all_goals
        try simp only [hg, hr]
        exact ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [ite_true, startFrame, hg, hr]
    exact ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem incorporateChild_agree (h : LocalAgree u v a b) {x y : Machine fork}
    (r : Returned a b x y) :
    LocalAgree u v (incorporateChild fork a x) (incorporateChild fork b y) := by
  rw [incorporateChild_eq, incorporateChild_eq]
  simp only [r.error, r.gas, r.leftSub, r.rightSub, r.leftState, r.rightState]
  split <;> exact ⟨h.left, h.right, h.input, by rw [h.eq]⟩

private theorem resumeCall_agree (h : LocalAgree u v a b) {x y : Machine fork}
    (r : Returned a b x y) (i j : U256) :
    ExceptRel (LocalAgree u v) (resumeCall fork a 0 i j x) (resumeCall fork b 0 i j y) := by
  have hi := incorporateChild_agree h r
  simp only [resumeCall, r.error, r.output, pushWord, bind_assoc, pure_bind]
  rw [hi.eq]
  split <;>
    exact ExceptRel.bind_same
      (fun _ _ => ExceptRel.ok_ok.mpr ⟨hi.left, hi.right, hi.input, rfl⟩)

-- Compare the two continuations on the actual results of their precompile calls.
private inductive Paired (u v : TransactionState) :
    StepResult fork FrameGasMeter → StepResult fork FrameGasMeter → Prop
  | next {a b : Machine fork} (h : LocalAgree u v a b) : Paired u v (.next a) (.next b)
  | call {a b : Machine fork} {m n : Message fork}
      {f g : Machine fork → Except EvmError (Machine fork)}
      (results :
        ∃ x y, childRun a m = .ok x ∧ childRun b n = .ok y ∧ Returned a b x.val y.val)
      (same : ∀ x y, Returned a b x y → ExceptRel (LocalAgree u v) (f x) (g y)) :
      Paired u v (.child a m f) (.child b n g)

private theorem Ready.record {m : Message fork} {s : TransactionState} {warm}
    (r : Ready u m s warm) {addr : Address}
    (allowed : addr ∈ s.accountReads ∨ pureCallee fork addr = true) :
    Ready u m (s.recordAccountRead addr) warm := by
  refine { r with
    available := fun a ha => r.available a ha
    target := (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr r.target)
    accounts := ?_ }
  intro a ha
  rw [TransactionState.mem_accountReads_recordAccountRead, ← r.accounts a ha]
  apply or_iff_right_of_imp
  rintro rfl
  exact allowed.resolve_right (by simp [ha])

private theorem finishCall_agree
    -- The two Hegotá callers agree on the local machine and the call operands.
    (hf : .hegota ≤ fork) (h : LocalAgree u v a b) (c : CallOperands)
    -- The target is permitted and the value is zero.
    (hp : pureCallee fork c.address = true) (hz : c.value = 0)
    -- The accounts may have different code, and both calls have paid the same costs.
    (code code' : ByteArray) (gas growth : Nat) :
    -- The two steps send messages with matching results.
    ExceptRel (Paired u v)
      (finishCall .staticcall c
        { codeAddress := c.address, code, delegated := false, accessCost := 0 } gas 0 growth a)
      (finishCall .staticcall c
        { codeAddress := c.address, code := code', delegated := false, accessCost := 0 }
        gas 0 growth b) := by
  have callers : LocalAgree u v (callerFrame a growth) (callerFrame b growth) :=
    ⟨h.left.record (.inl h.left.target), h.right.record (.inl h.right.target),
      h.input, by rw [h.eq]; rfl⟩
  -- No balance can fall below the value of a STATICCALL.
  have le (v : U256) : ¬ v < 0 := BitVec.not_lt_zero
  have depth : ¬ 0 + 1 > STACK_DEPTH_LIMIT := by decide
  simp only [finishCall, finishCallUsing, reduceCtorEq, false_and, ite_false, hz, le,
    genericCall, callerFrame, recordAccountRead, h.left.depth, h.right.depth, depth]
  apply ExceptRel.ok_ok.mpr
  refine Paired.call ?_ (fun _ _ r => resumeCall_agree callers r _ _)
  apply childRun_precompile hf hp
  all_goals first | rfl | exact hz | exact h.left.standard | exact h.right.standard | rw [h.eq]; rfl

private theorem accessAddress_of_mem {addr : Address} (h : addr ∈ a.substate.accessedAddresses) :
    accessAddress a addr = (.warm, a) := by
  have inserted : a.substate.accessedAddresses.insert addr = a.substate.accessedAddresses := by
    apply Std.ExtTreeSet.ext_mem
    intro k
    rw [Std.ExtTreeSet.mem_insert]
    exact or_iff_right_of_imp (fun e => (Std.compare_eq_iff_eq.mp e) ▸ h)
  unfold accessAddress
  split
  · simp only [inserted, AccessKind.of, h, ite_true]
  · rfl

private theorem accessDelegation_direct {addr : Address} {code : ByteArray}
    (hc : a.state.getAccountCode addr = .ok code) (hd : isDelegation fork code = false)
    (known : Nat) :
    accessDelegation (recordAccountRead a addr) addr known =
      .ok ({ codeAddress := addr, code, delegated := false, accessCost := 0 },
        recordAccountRead a addr) := by
  have load : (recordAccountRead a addr).state.getAccountCode addr = .ok code := hc
  simp only [accessDelegation, bindDelegation, load, Except.mapError, Base.ok_bind,
    (delegatedAddress_eq_none_iff fork code).mpr hd, ite_self]
  rfl

private theorem keepReads_agree (h : LocalAgree u v a b)
    {x y : Except EvmError (StepResult fork FrameGasMeter)}
    (r : ExceptRel (Paired u v) x y) :
    ExceptRel (Paired u v) (keepReads a .next x) (keepReads b .next y) := by
  cases x <;> cases y <;> simp only [ExceptRel] at r
  · cases r
    simp only [keepReads]
    split
    · exact Eq.refl _
    · exact Paired.next ⟨h.left, h.right, h.input, by rw [h.eq]; rfl⟩
  · exact r

private theorem popCallOperands_agree (h : LocalAgree u v a b) :
    ExceptRel (fun x y => x.1 = y.1 ∧ x.1.value = 0 ∧ LocalAgree u v x.2 y.2)
      (popCallOperands .staticcall a) (popCallOperands .staticcall b) := by
  rw [h.eq]
  simp only [popCallOperands, popCallValue, CallKind.sendsValue, Bool.false_eq_true,
    ite_false, popWord, bind_assoc, pure_bind, Base.ok_bind]
  repeat' first
    | exact ExceptRel.ok_ok.mpr ⟨rfl, rfl, h.left, h.right, h.input, rfl⟩
    | refine ExceptRel.bind_same (fun _ _ => ?_)

private theorem staticcall_agree (hf : .hegota ≤ fork) (h : LocalAgree u v a b) :
    ExceptRel (Paired u v) (callStep .staticcall a) (callStep .staticcall b) := by
  rw [callStep_eq, callStep_eq]
  apply ExceptRel.bind (popCallOperands_agree h)
  rintro ⟨c, x⟩ ⟨_, y⟩ ⟨rfl, hz, same⟩ _ _
  dsimp only at same hz
  simp only [reduceCtorEq, false_and, and_false, ite_false, same.left.pure, same.right.pure,
    true_and]
  cases hp : pureCallee fork c.address with
  | false => exact Eq.refl _
  | true =>
    -- A permitted precompile is warm even on the first call.
    rw [accessAddress_of_mem (a := x) (same.left.warm _ hp),
      accessAddress_of_mem (a := y) (same.right.warm _ hp)]
    have mem : y.memory = x.memory := by rw [same.eq]
    have gas : y.gas = x.gas := by rw [same.eq]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, checkGas, mem, gas]
    refine ExceptRel.bind_same (fun _ _ => ?_)
    have read : LocalAgree u v (recordAccountRead x c.address) (recordAccountRead y c.address) :=
      ⟨same.left.record (.inr hp), same.right.record (.inr hp),
        same.input, by rw [same.eq]; rfl⟩
    -- Loading either account gives a direct call, even if its stored bytes differ.
    obtain ⟨ca, ha, da⟩ := same.left.available _ hp
    obtain ⟨cb, hb, db⟩ := same.right.available _ hp
    apply keepReads_agree read
    rw [accessDelegation_direct (a := x) ha da, accessDelegation_direct (a := y) hb db]
    simp only [Base.ok_bind]
    apply keepReads_agree read
    simp only [payCall_eq, callExtraGas, callNewAccountExecutionGas, callNewAccountStateGas,
      reduceCtorEq, false_and, and_false, ite_false, chargeGas, recordAccountRead,
      bind_assoc, pure_bind, gas]
    refine ExceptRel.bind_same (fun _ _ => ?_)
    apply finishCall_agree hf _ c hp hz
    exact ⟨same.left.record (.inr hp), same.right.record (.inr hp), same.input, by rw [same.eq]⟩

/-! ## Execution of the verifier -/

private theorem messageInstruction_agree (hf : .hegota ≤ fork) (h : LocalAgree u v a b) {op : Op}
    {run : Machine fork → Except EvmError (StepResult fork FrameGasMeter)}
    (allowed : op.pureAdmitted = true) (hr : messageInstruction fork op = some run) :
    ExceptRel (Paired u v) (run a) (run b) := by
  have hg : fork ≥ .glamsterdam := Nat.le_trans (by decide) hf
  have hc : .constantinople ≤ fork := Nat.le_trans (by decide) hf
  have hb : .byzantium ≤ fork := Nat.le_trans (by decide) hf
  cases op <;> simp only [Op.pureAdmitted, messageInstruction, callInstruction,
    callInstructionFor, createInstruction, hc, hb, ite_true, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse, reduceCtorEq] at hr allowed
  all_goals cases hr
  all_goals first
    | exact staticcall_agree hf h
    | simp only [createStep, createStepUsing, hg, h.left.static, h.right.static, and_self,
        ite_true]
      exact Eq.refl _

private theorem step_agree (hf : .hegota ≤ fork) (h : LocalAgree u v a b) :
    ExceptRel (Paired u v) (step fork a) (step fork b) := by
  have pc : b.pc = a.pc := by rw [h.eq]
  have code : b.code = a.code := by rw [h.eq]
  simp only [step, stepWith, id, h.left.pure, h.right.pure, pc, code]
  split
  · rename_i hpc
    cases hd : Op.ofByte fork a.code[a.pc] with
    | none => exact Eq.refl _
    | some op =>
      dsimp only
      split
      · exact Eq.refl _
      rename_i admitted
      have hp : op.pureAdmitted = true := by simpa using admitted
      cases hr : instruction (Meter := FrameGasMeter) fork op with
      | some run =>
        exact (instruction_agree hf h hp hr).map (f := StepResult.next) (g := StepResult.next)
          (fun same => Paired.next same)
      | none =>
        cases hm : messageInstruction (Meter := FrameGasMeter) fork op with
        | some run => exact messageInstruction_agree hf h hp hm
        | none => exact Eq.refl _
  · exact Paired.next (a := advance { a with running := false })
      (b := advance { b with running := false }) ⟨h.left, h.right, h.input, by rw [h.eq]; rfl⟩

private theorem runFrame_agree (hf : .hegota ≤ fork) (h : LocalAgree u v a b) {bound bound' : Nat}
    (ha : GasMeter.gasHeld a.gas ≤ bound) (hb : GasMeter.gasHeld b.gas ≤ bound') :
    ExceptRel (LocalAgree u v)
      (runFrame (step fork) (step_decreases fork) bound (processRunner fork bound) a ha)
      (runFrame (step fork) (step_decreases fork) bound' (processRunner fork bound') b hb) := by
  induction hm : measure a using Nat.strongRecOn generalizing a b with
  | _ k ih =>
  subst hm
  have running : b.running = a.running := by rw [h.eq]
  cases ra : a.running with
  | false =>
    rw [runFrame_of_running_eq_false ra, runFrame_of_running_eq_false (running.trans ra)]
    exact h
  | true =>
    have rb := running.trans ra
    have halt (err : EvmError) : LocalAgree u v (exceptionalHalt a err) (exceptionalHalt b err) :=
      ⟨h.left, h.right, h.input, by rw [h.eq]; rfl⟩
    have pair := step_agree hf h
    cases sa : step fork a <;> cases sb : step fork b <;>
      simp only [sa, sb, ExceptRel] at pair
    · rename_i err _
      subst pair
      cases abort : err.aborts
      · rw [runFrame_of_step_eq_error ra sa abort, runFrame_of_step_eq_error rb sb abort]
        exact halt err
      · rw [runFrame_of_step_eq_abort ra sa abort, runFrame_of_step_eq_abort rb sb abort]
        exact Eq.refl _
    cases pair with
    | next same =>
      rw [runFrame_of_step_eq_next ra sa, runFrame_of_step_eq_next rb sb]
      exact ih _ (step_decreases fork ra sa) same _ _ rfl
    | @call ca cb m n f g results same =>
      -- The continuations resume on the results of the calls, with the same local state.
      obtain ⟨x, y, hx, hy, r⟩ := results
      have lower := step_decreases fork ra sa
      have la := Nat.lt_of_lt_of_le lower.1 ha
      have lb := Nat.lt_of_lt_of_le (step_decreases fork rb sb).1 hb
      change processRunner fork bound ca m la = .ok x at hx
      change processRunner fork bound' cb n lb = .ok y at hy
      have pair := same _ _ r
      cases u : f x.val <;> cases v : g y.val <;>
        simp only [u, v, ExceptRel] at pair
      · rename_i err _
        subst pair
        cases abort : err.aborts
        · rw [runFrame_of_step_eq_child_error ra sa la hx u abort,
            runFrame_of_step_eq_child_error rb sb lb hy v abort]
          exact halt err
        · rw [runFrame_of_step_eq_child_abort ra sa la hx u abort,
            runFrame_of_step_eq_child_abort rb sb lb hy v abort]
          exact Eq.refl _
      rw [runFrame_of_step_eq_child ra sa la hx u, runFrame_of_step_eq_child rb sb lb hy v]
      exact ih _ (lower.2 x.val _ x.property u) pair _ _ rfl

/-! ## The proof frame -/

end ContractVerifier

/-- A proof frame at its transaction index with a direct contract verifier and available code. -/
public structure ContractProof (fork : Fork) (env : FrameTxEnv) (index : Nat) (frame : Frame)
    (start : FrameRun) (code : ByteArray) : Prop where
  /-- The frame at the index determines whether the context is pure. -/
  atIndex : env.tx.frames[index]? = some frame
  /-- The frame is a proof frame. -/
  proof : frame.mode = .proof
  /-- The target is outside the protocol verifier set. -/
  contract : isProtocolVerifier fork (env.tx.resolveTarget frame) = false
  /-- The target is not an active precompile. -/
  ordinary : env.tx.resolveTarget frame ∉ precompileAddresses fork
  /-- Its code hash is not the hash of empty code. -/
  nonempty :
    (start.state.getAccount (env.tx.resolveTarget frame)).codeHash ≠ State.EMPTY_CODE_HASH
  /-- The state supplies the verifier bytes at that hash. -/
  load : start.state.getAccountCode (env.tx.resolveTarget frame) = .ok code
  /-- The bytes encode neither kind of delegation indicator. -/
  direct : isDelegation fork code = false

namespace ContractVerifier

variable {env : FrameTxEnv} {i : Nat} {frame : Frame} {s : FrameRun} {code : ByteArray}

private theorem pure_of_contractProof (hf : .hegota ≤ fork)
    (h : ContractProof fork env i frame s code) (block : BlockEnvironment fork) (price : Nat) :
    (proofMessage fork block env price some i frame s code).txEnv.pure = true := by
  apply (proofMessage_pure_iff hf).mpr
  simp [h.atIndex, h.proof]

private theorem target_cold (hf : .hegota ≤ fork) (h : ContractProof fork env i frame s code) :
    AccessKind.of (env.tx.resolveTarget frame) (proofFrameWarm fork) = .cold := by
  have np : env.tx.resolveTarget frame ∉ protocolVerifierAddresses := by
    intro mem
    exact Bool.noConfusion
      (h.contract.symm.trans (isProtocolVerifier_eq_true_iff.mpr ⟨hf, mem⟩))
  simp [AccessKind.of, proofFrameWarm, Std.ExtTreeSet.mem_insertMany_list, h.ordinary, np]

private def initialMachine (block : BlockEnvironment fork) (env : FrameTxEnv) (price i : Nat)
    (frame : Frame) (start : FrameRun) (code : ByteArray) : Machine fork :=
  let m := proofMessage fork block env price some i frame start code
  startFrame m (start.state.recordAccountRead (env.tx.resolveTarget frame))
    (proofSubstate fork env frame start) (GasMeter.start m.gas 0)

private theorem ready_initialMachine (hf : .hegota ≤ fork)
    (h : ContractProof fork env i frame s code)
    (available : PrecompileCodeAvailable fork s.state)
    (block : BlockEnvironment fork) (price : Nat) :
    let e := initialMachine block env price i frame s code
    Ready e.state e.message e.state e.substate.accessedAddresses := by
  refine
    ⟨pure_of_contractProof hf h block price, rfl, rfl, rfl, rfl, fun a ha => available a ha,
      ?_, ?_, rfl, fun _ _ => Iff.rfl⟩
  · intro a ha
    simp only [pureCallee, Bool.and_eq_true] at ha
    have active := mem_precompileAddresses_iff.mpr ha.1
    simp [initialMachine, startFrame, proofSubstate, proofFrameWarm, Std.ExtTreeSet.mem_insert,
      Std.ExtTreeSet.mem_insertMany_list, active]
  · exact (TransactionState.mem_accountReads_recordAccountRead s.state
      (env.tx.resolveTarget frame) _).mpr (.inl rfl)

private theorem gasHeld_le (block : BlockEnvironment fork) (price : Nat)
    (env : FrameTxEnv) (i : Nat) (frame : Frame) (s : FrameRun) (code : ByteArray) :
    GasMeter.gasHeld (initialMachine block env price i frame s code).gas ≤
      (proofMessage fork block env price some i frame s code).gas :=
  Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)

-- A call keeps the reads of the verifier even when the message rolls back.
private theorem contract_run
    -- The block and gas price of this call.
    (block : BlockEnvironment fork) (price : Nat)
    -- The frame calls a contract verifier from Hegotá.
    (hf : .hegota ≤ fork) (h : ContractProof fork env i frame s code) :
    -- The entry charge is cold even when the transaction has already read the target.
    let budget := frame.limits.execution.toNat
    let cost := accountAccessCost fork .cold
    let gas := (proofMessage fork block env price some i frame s code).gas
    -- After the entry charge, acceptance depends only on whether the call ends in error.
    proveClaim fork block env price some i frame s =
      if budget < cost then .ok (false, s.state) else
        (runFrame (step fork) (step_decreases fork) gas (processRunner fork gas)
          (initialMachine block env price i frame s code)
          (gasHeld_le block price env i frame s code)).map
          (fun e => (e.error.isNone, s.state.withReadsOf e.state)) := by
  have nonempty : ((s.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
      (env.tx.resolveTarget frame)).codeHash ≠ State.EMPTY_CODE_HASH := h.nonempty
  have load : (s.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
      ((s.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash = .ok code := h.load
  have paris : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hf)
  simp only [proveClaim, target_cold hf h, h.contract, h.ordinary, nonempty, load, h.direct,
    Bool.false_eq_true, ite_false, Except.mapError, Base.ok_bind]
  split
  · rfl
  simp only [processMessage_unfold, startState, paris, ite_false, proofMessage,
    Bool.false_eq_true, false_and, pure_bind, Option.filter, h.contract, precompileAddress,
    Option.bind_some, isPrecompile_eq_false_of_not_mem_precompileAddresses h.ordinary]
  split <;> rename_i result
  all_goals
    simp only [Bool.false_eq_true, false_and, ite_false] at result
    refine Eq.trans ?_ (congrArg (fun x : Except EvmError (Machine fork) =>
      x.map (fun e => (e.error.isNone, s.state.withReadsOf e.state))) result.symm)
    first
    | rfl
    | simp only [Except.map, bind, Except.bind, pure, Except.pure, rollbackOnError]
      split <;> rfl

private theorem map_isNone_eq {u v : TransactionState} {x y : Except EvmError (Machine fork)}
    (r : ExceptRel (LocalAgree u v) x y) (s t : TransactionState) :
    (x.map (fun e => (e.error.isNone, s.withReadsOf e.state))).map Prod.fst =
      (y.map (fun e => (e.error.isNone, t.withReadsOf e.state))).map Prod.fst := by
  cases x <;> cases y <;> simp only [ExceptRel] at r
  · cases r
    rfl
  rw [r.eq]
  rfl

end ContractVerifier

open ContractVerifier

/-- Contract proof frames agree on acceptance for the same code, calldata and execution gas. -/
public theorem proveClaim_eq_of_contractProof
    -- The block and gas price may differ.
    {block block' : BlockEnvironment fork} {price price' : Nat}
    -- The fork is the same and enforces the pure context.
    (hf : .hegota ≤ fork)
    -- Each frame can have its own transaction, position and starting state.
    {env env' : FrameTxEnv} {i j : Nat} {f g : Frame} {s t : FrameRun} {code : ByteArray}
    -- The first frame runs a direct contract verifier with available code.
    (left : ContractProof fork env i f s code)
    -- The second frame runs the same code, possibly at a different address.
    (right : ContractProof fork env' j g t code)
    -- The first state supplies code for each permitted precompile without delegation.
    (pre : PrecompileCodeAvailable fork s.state)
    -- The second state meets the same condition independently.
    (pre' : PrecompileCodeAvailable fork t.state)
    -- The resolved claim and proof give the same calldata.
    (input : verifierInput env f = verifierInput env' g)
    -- Both frames have the same execution limit.
    (gas : f.limits.execution = g.limits.execution) :
    -- Compare the decision or abort, leaving each run its own state and reads.
    (proveClaim fork block env price some i f s).map Prod.fst =
      (proveClaim fork block' env' price' some j g t).map Prod.fst := by
  let a := initialMachine block env price i f s code
  let b := initialMachine block' env' price' j g t code
  have same : LocalAgree a.state b.state a b :=
    ⟨ready_initialMachine hf left pre _ _, ready_initialMachine hf right pre' _ _, input, by
      simp only [a, b, initialMachine, startFrame, proofMessage, target_cold hf left,
        target_cold hf right, gas]⟩
  have pair := runFrame_agree hf same (gasHeld_le block price env i f s code)
    (gasHeld_le block' price' env' j g t code)
  rw [contract_run block price hf left, contract_run block' price' hf right]
  split
  · rw [ite_eq_left (by rwa [← gas])]
    rfl
  rw [ite_eq_right (by rwa [← gas])]
  exact map_isNone_eq pair _ _

/-- An accepted proof reads only its contract verifier, if any, and permitted precompiles. -/
public theorem proveClaim_reads_of_success
    -- The block, transaction, frame and states before and after the check.
    {block : BlockEnvironment fork} {env : FrameTxEnv} {price i : Nat} {f : Frame}
    {run : FrameRun} {t : TransactionState}
    -- The fork enforces the pure context.
    (hf : .hegota ≤ fork)
    -- The transaction calls this frame at this index.
    (atIndex : env.tx.frames[i]? = some f)
    -- This is a proof frame.
    (proof : f.mode = .proof)
    -- The state supplies the code of each permitted precompile without delegation.
    (available : PrecompileCodeAvailable fork run.state)
    -- Verification succeeds with the standard precompiles.
    (ok : proveClaim fork block env price some i f run = .ok (true, t)) :
    -- No storage key enters the reads.
    t.storageReads = run.state.storageReads ∧
      -- Outside the permitted precompiles, the only read is the contract verifier.
      ∀ a, pureCallee fork a = false →
        (a ∈ t.accountReads ↔ a ∈ run.state.accountReads ∨
          (isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
            a = env.tx.resolveTarget f)) := by
  cases protocol : isProtocolVerifier fork (env.tx.resolveTarget f) with
  | true =>
    -- Native verification reads no account, even at the verifier address.
    rw [proveClaim_of_isProtocolVerifier protocol] at ok
    have eq := congrArg Prod.snd (Except.ok.inj ok)
    change run.state = t at eq
    simp [← eq]
  | false =>
    -- A successful call has paid for a direct verifier with available code.
    have contract : ∃ code, ContractProof fork env i f run code := by
      unfold proveClaim at ok
      simp only [protocol, Bool.false_eq_true, ite_false] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      rename_i ordinary
      split at ok
      · cases ok
      rename_i nonempty
      obtain ⟨code, load, ok⟩ := bind_ok_iff.mp ok
      split at ok
      · cases ok
      rename_i direct
      exact ⟨code, atIndex, proof, protocol, ordinary, nonempty,
        mapError_ok_iff.mp load, by simpa using direct⟩
    obtain ⟨code, h⟩ := contract
    rw [contract_run block price hf h] at ok
    split at ok
    · cases ok
    obtain ⟨e, ended, result⟩ := map_ok_iff.mp ok
    -- Compare the run with itself to recover the invariant of its final state.
    let a := initialMachine block env price i f run code
    have ready := ready_initialMachine hf h available block price
    have same : LocalAgree a.state a.state a a := ⟨ready, ready, rfl, rfl⟩
    have bound := gasHeld_le block price env i f run code
    have paired := runFrame_agree hf same bound bound
    rw [ended] at paired
    have final := (ExceptRel.ok_ok.mp paired).left
    have eq := congrArg Prod.snd result
    change run.state.withReadsOf e.state = t at eq
    rw [← eq]
    refine ⟨final.storage, fun address ha => ?_⟩
    change address ∈ e.state.accountReads ↔ _
    rw [final.accounts address ha]
    simp [a, initialMachine, startFrame, TransactionState.mem_accountReads_recordAccountRead,
      or_comm]

/-- A contract verifier that starts with a forbidden instruction rejects the claim. -/
public theorem proveClaim_false_of_impure_first
    -- The block, frame, starting state and verifier code.
    {block : BlockEnvironment fork} {price i : Nat} {env : FrameTxEnv} {f : Frame}
    {s : FrameRun} {code : ByteArray} {op : Op}
    -- The fork enforces the pure context.
    (hf : .hegota ≤ fork)
    -- The frame at this index calls a contract verifier.
    (h : ContractProof fork env i f s code)
    -- The code has a first byte.
    (size : 0 < code.size)
    -- That byte decodes at this fork.
    (decode : Op.ofByte fork code[0] = some op)
    -- The pure context forbids that opcode.
    (forbidden : op.pureAdmitted = false) :
    -- The frame rejects even if it cannot pay the entry charge.
    (proveClaim fork block env price some i f s).map Prod.fst = .ok false := by
  rw [contract_run block price hf h]
  split
  · rfl
  let e := initialMachine block env price i f s code
  have pureCall : e.message.txEnv.pure = true := pure_of_contractProof hf h block price
  -- The exceptional halt ends this frame without aborting the execution.
  have pc : e.pc < e.code.size := size
  have failed := step_eq_impure (evm := e) pc (op := op) decode pureCall forbidden
  rw [runFrame_of_step_eq_error (evm := e) rfl failed (impureInstruction_aborts _)]
  rfl

end EthLib.Execution.Transactions
