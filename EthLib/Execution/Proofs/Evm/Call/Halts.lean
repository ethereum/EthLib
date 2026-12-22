module

public import EthLib.Execution.Proofs.Evm.Call.Run
import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: the error, the meter and the output of a frame that ends a call or a creation

A frame records the error that stopped it, or none when it succeeded.

An error that aborts the whole execution never stops one frame: the run fails with it instead.

So the error of every frame that a call or a creation returns does not abort.

When such a frame records a revert, its meter is rolled back.

When it records any other error, its meter is that of a halt, and a call has no output.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The error of a frame after a step -/

/-- The second frame keeps the error of the first, or stops with an error that does not abort.

A new error is a revert from Byzantium or with no output.

Otherwise the frame has the meter of a halt and no output. -/
private def ErrKept (a b : Evm fork Meter) : Prop :=
  b.error = a.error ∨ (b.running = false ∧ ∃ e, b.error = some e ∧ e.aborts = false ∧
    ((e = .revert ∧ (.byzantium ≤ fork ∨ b.output = .empty)) ∨
      ((∃ m, b.gas = GasMeter.exhaust m) ∧ b.output = .empty)))

/-- What a step gives keeps the error of the frame, and so does the frame that resumes. -/
private def ResultKept (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => ErrKept evm after
  | .child caller _ resume =>
    ErrKept evm caller ∧ ∀ child after, resume child = .ok after → ErrKept evm after

/-- The frame records no error, or it stops with an error that does not abort.

That error is a revert from Byzantium or with no output.

Otherwise the frame has the meter of a halt and no output. -/
private def FrameSettled (evm : Evm fork Meter) : Prop :=
  evm.error = none ∨ (evm.running = false ∧ ∃ e, evm.error = some e ∧ e.aborts = false ∧
    ((e = .revert ∧ (.byzantium ≤ fork ∨ evm.output = .empty)) ∨
      ((∃ m, evm.gas = GasMeter.exhaust m) ∧ evm.output = .empty)))

/-- The frame records no error, or an error that does not abort.

A revert then has a rolled-back meter, and comes from Byzantium or leaves no output.

Any other error has the meter of a halt, and no output when `empty` holds. -/
private def Ended (empty : Prop) (evm : Evm fork Meter) : Prop :=
  evm.error = none ∨ ∃ e, evm.error = some e ∧ e.aborts = false ∧
    ((e = .revert ∧ (∃ m, evm.gas = GasMeter.rollback m) ∧
        (.byzantium ≤ fork ∨ evm.output = .empty)) ∨
      (e ≠ .revert ∧ (∃ m, evm.gas = GasMeter.exhaust m) ∧ (empty → evm.output = .empty)))

/-- The relation holds from any frame with the same error. -/
private theorem ErrKept.of_error_eq {a a' b : Evm fork Meter} (he : a'.error = a.error)
    (h : ErrKept a' b) : ErrKept a b := by
  unfold ErrKept at *
  rw [← he]
  exact h

/-- A result that keeps the error of one frame keeps that of any frame with the same error. -/
private theorem ResultKept.of_error_eq {a a' : Evm fork Meter} {r : StepResult fork Meter}
    (he : a'.error = a.error) (h : ResultKept a' r) : ResultKept a r := by
  cases r with
  | next after => exact ErrKept.of_error_eq he h
  | child caller message resume =>
    exact ⟨ErrKept.of_error_eq he h.1, fun c x hr => ErrKept.of_error_eq he (h.2 c x hr)⟩

/-- A frame related to one with no error is settled. -/
private theorem ErrKept.settled {a b : Evm fork Meter} (h : ErrKept a b) (ha : a.error = none) :
    FrameSettled b :=
  h.imp_left (·.trans ha)

/-- A settled frame that still runs records no error. -/
private theorem FrameSettled.error_eq_none {evm : Evm fork Meter} (h : FrameSettled evm)
    (running : evm.running = true) : evm.error = none := by
  rcases h with h | ⟨stopped, -⟩
  · exact h
  · rw [running] at stopped
    cases stopped

/-- A frame that halts with an error that does not abort is settled. -/
private theorem settled_exceptionalHalt {evm : Evm fork Meter} {e : EvmError}
    (keep : e.aborts = false) : FrameSettled (exceptionalHalt evm e) :=
  .inr ⟨rfl, e, rfl, keep, .inr ⟨⟨_, rfl⟩, rfl⟩⟩

omit [GasMeter Meter] in
/-- The pops of the topics of a log keep the error. -/
private theorem error_popTopics {evm : Evm fork Meter} {n : Nat}
    {r : List Base.Hash32 × Evm fork Meter} (h : popTopics evm n = .ok r) :
    r.2.error = evm.error := by
  induction n generalizing evm r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [popTopics, popWord, bind_assoc, pure_bind] at h
    obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have := ih h1
    exact this

set_option hygiene false in
/-- Unfold an instruction into its parts, split it, and relate each frame it gives. -/
local macro "errkept_tac" : tactic => `(tactic| (
  simp only [binaryOp, unaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN, swapN,
    dupnStep, swapnStep, exchangeStep, popWord, pushWord, chargeGas, chargeStateGas,
    refillStateGas, chargeGasAndMemory, readNumber, readFrame, advance, recordAccountRead,
    recordStorageRead,
    stopStep, jumpStep, jumpiStep, jumpdestStep, mloadStep, mstoreStep, mstore8Step, mcopyStep,
    calldataloadStep, copyToMemory, returndatacopyStep, haltWithOutput, returnStep, revertStep,
    blockhashStep, blobhashStep, balanceStep, extcodesizeStep, extcodecopyStep, extcodehashStep,
    accessAddress, accessStorageKey, TransactionState.getAccountCode, sloadStep, tloadStep,
    tstoreStep, vouchStep,
    logStep, selfdestructStep, finishSelfdestruct, checkGas, txparamStep, framedataloadStep,
    frameCopy, frameparamStep, hasclaimStep,
    approveStep, available, setselfdelegateStep,
    bind_assoc, pure_bind] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, -, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact .inr ⟨rfl, _, rfl, ‹_›, .inr ⟨⟨_, rfl⟩, rfl⟩⟩)
    | (cases h; exact .inr ⟨rfl, _, rfl, rfl, .inl ⟨rfl, .inl ‹_›⟩⟩)
    | (cases h; exact .inr ⟨rfl, _, rfl, rfl, .inl ⟨rfl, .inr rfl⟩⟩)))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hf) <;>
    (try subst hf)
  all_goals try cases hf))

/-- Each instruction of the stack, and KECCAK256, keeps the error. -/
private theorem errKept_stackOnly {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : stackOnlyStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac stackOnlyStep
  all_goals errkept_tac

/-- Each instruction that moves or reads the program counter keeps the error. -/
private theorem errKept_controlFlow {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : controlFlowStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac controlFlowStep
  all_goals errkept_tac

/-- Each instruction of memory and of the call data keeps the error. -/
private theorem errKept_memoryData {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : memoryDataStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac memoryDataStep
  all_goals errkept_tac

/-- RETURN keeps the error, and REVERT records its own, which does not abort. -/
private theorem errKept_returnOp {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : returnOpStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac returnOpStep
  all_goals errkept_tac

/-- Each instruction that reads the environment keeps the error. -/
private theorem errKept_environment {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : environmentStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac environmentStep
  all_goals errkept_tac

/-- Each instruction that reads an account keeps the error, or halts without abort. -/
private theorem errKept_account {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : accountStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac accountStep
  all_goals errkept_tac

omit [GasMeter Meter] in
/-- A pop keeps the error. -/
private theorem error_popWord {evm : Evm fork Meter} {r : Base.U256 × Evm fork Meter}
    (h : popWord evm = .ok r) : r.2.error = evm.error := by
  simp only [popWord] at h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- SLOAD and SSTORE keep the error, or halt without abort. -/
private theorem errKept_storage {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : storageStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac storageStep
  case sload => errkept_tac
  case sstore =>
    -- SSTORE starts from its successful walk instead of unfolding the instruction.
    obtain ⟨-, _, _, _, _, h1, h2, -, h⟩ := sstoreStep_eq_ok h
    rcases h with ⟨_, _, _, h4, h5, -, -, rfl⟩ | ⟨e, keep, rfl⟩
    · left
      have pops := (error_popWord h2).trans (error_popWord h1)
      obtain ⟨_, -, h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      -- From Hegotá, the charge of state gas also records the slot that paid it.
      obtain ⟨_, _, h6, rfl⟩ := chargeSlotStateGas_eq_ok h5
      obtain ⟨_, -, h6⟩ := Base.bind_ok_iff.mp h6
      cases h6
      show (refillSlotStateGas _ _ _ _).error = evm.error
      rw [error_refillSlotStateGas]
      unfold recordStorageRead accessStorageKey
      split <;> exact pops
    · exact .inr ⟨rfl, e, rfl, keep, .inr ⟨⟨_, rfl⟩, rfl⟩⟩

/-- TLOAD, TSTORE and VOUCH keep the error. -/
private theorem errKept_transient {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : transientStorageStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac transientStorageStep
  all_goals errkept_tac

/-- Each LOG instruction keeps the error. -/
private theorem errKept_log {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : logOpStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac logOpStep
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, advance, bind_assoc, pure_bind] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, hp, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    have := error_popTopics hp
    exact .inl this

/-- SELFDESTRUCT keeps the error, or halts without abort. -/
private theorem errKept_selfdestruct {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : selfdestructOpStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : ErrKept evm after := by
  pick_tac selfdestructOpStep
  all_goals errkept_tac

/-- Each instruction of a frame transaction keeps the error, or reverts. -/
private theorem errKept_frame {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : frameStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : ErrKept evm after := by
  unfold frameStep at hf
  by_cases hegota : .hegota ≤ fork
  · simp only [hegota, ↓reduceIte] at hf
    -- A frame transaction exists only from Hegotá, after Byzantium, so it may revert.
    have byzantium : .byzantium ≤ fork := Nat.le_trans (by decide) hegota
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> (try subst hf)
    all_goals errkept_tac
  · simp only [hegota, ↓reduceIte, reduceCtorEq] at hf

/-- SETSELFDELEGATE keeps the error. -/
private theorem errKept_setselfdelegate {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : setselfdelegateOpStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : ErrKept evm after := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  obtain ⟨-, word, e1, e2, code, e3, h1, h2, -, -, -, h3, rfl⟩ := setselfdelegateStep_eq_ok h
  -- The pop, the charges and the end of the frame keep the error.
  left
  obtain ⟨_, -, h3⟩ := Base.bind_ok_iff.mp h3
  cases h3
  obtain ⟨_, -, h2⟩ := Base.bind_ok_iff.mp h2
  cases h2
  exact error_popWord h1

/-- Each instruction that gives the next frame keeps the error, or halts without abort. -/
private theorem errKept_instruction {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) {evm after : Evm fork Meter}
    (h : run evm = .ok after) : ErrKept evm after := by
  apply instruction_cases hrun <;> intro hf
  · exact errKept_stackOnly hf h
  · exact errKept_controlFlow hf h
  · exact errKept_memoryData hf h
  · exact errKept_returnOp hf h
  · exact errKept_environment hf h
  · exact errKept_account hf h
  · exact errKept_storage hf h
  · exact errKept_transient hf h
  · exact errKept_log hf h
  · exact errKept_selfdestruct hf h
  · exact errKept_frame hf h
  · exact errKept_setselfdelegate hf h

/-! ## Calls and creations -/

set_option hygiene false in
/-- Unfold the end of a call or a creation, split it, and relate each result and resume. -/
local macro "errkept_msg_tac" : tactic => `(tactic| (
  simp only [pushWord, chargeGas, chargeStateGas, refillStateGas, advance, recordAccountRead,
    accessAddress, genericCall, skipCall, bind_assoc, pure_bind, map_bind, map_pure] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h)
    | (obtain ⟨_, _, h⟩ := Base.map_ok_iff.mp h)
    | (rcases keepReads_eq_ok_halt h with h | ⟨_, -, _, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl rfl)
    | (exact .inr ⟨rfl, _, rfl, ‹_›, .inr ⟨⟨_, rfl⟩, rfl⟩⟩)
    | (cases h; refine ⟨.inl rfl, fun child after h => ?_⟩
       simp only [resumeCall, resumeCreate, incorporateChild, pushWord, refillStateGas, advance,
         bind_assoc, pure_bind] at h
       repeat' (first | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h) | split at h)
       all_goals first | (cases h; done) | (cases h; exact .inl rfl))))

/-- The access to a delegate keeps the error. -/
private theorem error_accessDelegation {evm : Evm fork Meter} {address : Base.Address}
    {known : Nat} {r : Callee × Evm fork Meter} (h : accessDelegation evm address known = .ok r) :
    r.2.error = evm.error := by
  obtain ⟨_, _⟩ := r
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · unfold recordAccountRead accessAddress
    split <;> rfl

/-- The payment of a call keeps the error. -/
private theorem error_payCall {kind : CallKind} {call : CallOperands} {m x n : Nat}
    {evm : Evm fork Meter} {r : Nat × Evm fork Meter}
    (h : payCall kind call m x n evm = .ok r) : r.2.error = evm.error := by
  simp only [payCall_eq, chargeGas, chargeStateGas, bind_assoc, pure_bind] at h
  repeat' (first | (obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h) | split at h)
  all_goals first | (cases h; done) | (cases h; rfl)

/-- The end of a call instruction keeps the error, and so does the caller that resumes. -/
private theorem resultKept_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {s n e : Nat} {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : finishCall kind call callee s n e evm = .ok result) : ResultKept evm result := by
  simp only [finishCall, finishCallUsing] at h
  errkept_msg_tac

/-- A call instruction keeps the error, or halts without abort. -/
private theorem resultKept_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    ResultKept evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  -- The pops change only the stack, so they keep the error.
  have err1 : e1.error = evm.error := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := Base.bind_ok_iff.mp h
    cases h
  split at h
  · obtain ⟨_, h, -⟩ := Base.bind_ok_iff.mp h
    cases h
  have err2 : (accessAddress e1 call.address).2.error = e1.error := by
    unfold accessAddress
    split <;> rfl
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, he, rfl⟩
  · obtain ⟨p3, h3, h⟩ := Base.bind_ok_iff.mp h
    have err3 := error_accessDelegation h3
    rcases keepReads_eq_ok_halt h with h | ⟨e, -, he, rfl⟩
    · obtain ⟨p4, h4, h⟩ := Base.bind_ok_iff.mp h
      have err4 := error_payCall h4
      exact (resultKept_finishCall h).of_error_eq (err4.trans (err3.trans (err2.trans err1)))
    · exact .inr ⟨rfl, e, rfl, he, .inr ⟨⟨_, rfl⟩, rfl⟩⟩
  · exact .inr ⟨rfl, e, rfl, he, .inr ⟨⟨_, rfl⟩, rfl⟩⟩

/-- The launch of a creation keeps the error, and so does the creator that resumes. -/
private theorem resultKept_launchCreate {evm : Evm fork Meter} {value : Base.U256}
    {initCode : ByteArray} {scheme : CreateScheme} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode scheme = .ok result) : ResultKept evm result := by
  simp only [launchCreate, launchCreateUsing] at h
  errkept_msg_tac

omit [GasMeter Meter] in
/-- The pop of the salt keeps the error. -/
private theorem error_popScheme {kind : CreateKind} {evm : Evm fork Meter}
    {r : CreateScheme × Evm fork Meter} (h : kind.popScheme evm = .ok r) :
    r.2.error = evm.error := by
  unfold CreateKind.popScheme at h
  split at h
  · cases h
    rfl
  · obtain ⟨p, hp, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact error_popWord hp

/-- A charge of gas and memory keeps the error. -/
private theorem error_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (Base.U256 × Base.U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    after.error = evm.error := by
  simp only [chargeGasAndMemory, chargeGas, bind_assoc, pure_bind] at h
  obtain ⟨_, _, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- CREATE and CREATE2 keep the error, or halt without abort. -/
private theorem resultKept_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    ResultKept evm result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have err := (error_chargeGasAndMemory h5).trans ((error_popScheme h4).trans
    ((error_popWord h3).trans ((error_popWord h2).trans (error_popWord h1))))
  exact (resultKept_launchCreate (genericCreateUsing_eq_ok h).2.2).of_error_eq err

/-- Each instruction that may send a message keeps the error, or halts without abort. -/
private theorem resultKept_messageInstruction {op : Op}
    {f : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hf : messageInstruction fork op = some f) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : f evm = .ok result) : ResultKept evm result := by
  rcases messageInstruction_eq_some hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact resultKept_callStep h
  · exact resultKept_createStep h

/-- Each step keeps the error, or halts without abort, and so does the frame that resumes. -/
private theorem resultKept_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : ResultKept evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨_, _, _, -, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hrun, h⟩⟩
  · exact .inl rfl
  · exact errKept_instruction hrun hr
  · exact resultKept_messageInstruction hrun h

/-! ## Runs and messages -/

/-- A run from a settled frame ends settled, whatever runs its messages. -/
private theorem settled_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} (start : FrameSettled evm)
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    FrameSettled after := by
  revert start h
  refine runFrame_induct
    (motive := fun evm _ r => FrameSettled evm → r = .ok after → FrameSettled after)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i start h)
  case case1 => cases h
  -- A step that fails with an error that does not abort halts its frame with that error.
  case case2 =>
    cases h
    rename_i hab
    exact settled_exceptionalHalt (Bool.eq_false_iff.mpr hab)
  -- A frame that still runs records no error, so the frame after its step is settled.
  case case3 =>
    rename_i running _ result _ ih
    exact ih ((resultKept_step result : ErrKept _ _).settled (start.error_eq_none running)) h
  case case4 => cases h
  case case5 => cases h
  case case6 =>
    cases h
    rename_i hab
    exact settled_exceptionalHalt (Bool.eq_false_iff.mpr hab)
  -- A frame that still runs records no error, so the caller that resumes is settled.
  case case7 =>
    rename_i running _ _ _ hchild _ _ _ _ _ resumed _ ih
    exact ih (((resultKept_step hchild).2 _ _ resumed).settled (start.error_eq_none running)) h
  case case8 => cases h; exact start

/-- A precompile fails only for its own failure or for lack of gas, and then halts. -/
private theorem settled_runPrecompile [LawfulGasMeter Meter] {address : Nat}
    {evm after : Evm fork Meter} (h : runPrecompile fork address evm = .ok (some after))
    (start : evm.error = none) : FrameSettled after := by
  -- A failed precompile halts its frame with its own error.
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
    exact settled_exceptionalHalt rfl
  · split at h
    · rename_i hc
      cases h
      -- A lawful meter that cannot charge halts the frame for lack of gas.
      rw [LawfulGasMeter.charge_error hc]
      exact settled_exceptionalHalt rfl
    · -- The check of the code of the account that signed halts only for lack of gas.
      have checked : ∀ {signer : Base.Address} {base : Evm fork Meter} {after : Evm fork Meter},
          checkSignerCode signer base = .ok after → base.error = evm.error →
            FrameSettled after := by
        intro signer base after hk hb
        rcases checkSignerCode_eq_ok hk with ⟨e, hc, rfl⟩ | ⟨_, _, _, _, rfl⟩
        · rw [LawfulGasMeter.charge_error hc]
          exact settled_exceptionalHalt rfl
        · exact .inl (hb.trans start)
      split at h
      · split at h
        · simp only [Functor.map, Except.map] at h
          split at h
          · cases h
          · rename_i v hk
            cases h
            exact checked hk rfl
        · cases h
          exact .inl start
      · cases h
        exact .inl start

/-- Rolling back a settled frame rolls back the meter of a revert, and keeps that of a halt.

It keeps the output, so a halt still has none. -/
private theorem ended_rollbackOnError {snapshot : TransactionState} {evm : Evm fork Meter}
    (h : FrameSettled evm) : Ended True (rollbackOnError snapshot evm) := by
  unfold rollbackOnError
  split
  · rename_i failed
    rcases h with h | ⟨-, e, he, keep, halted⟩
    · rw [h] at failed
      cases failed
    · refine .inr ⟨e, he, keep, ?_⟩
      dsimp only
      split
      -- A revert rolls back its meter.
      · rename_i reverted
        rw [he] at reverted
        refine .inl ⟨Option.some.inj reverted, ⟨_, rfl⟩, ?_⟩
        -- The revert comes from Byzantium, or has no output.
        rcases halted with ⟨-, byz | empty⟩ | ⟨-, empty⟩
        · exact .inl byz
        · exact .inr empty
        · exact .inr empty
      -- Any other error keeps the meter of its halt, and its empty output.
      · rename_i other
        rcases halted with ⟨rfl, -⟩ | ⟨⟨m, hm⟩, empty⟩
        · exact absurd he other
        · exact .inr ⟨fun hr => other (hr ▸ he), ⟨m, hm⟩, fun _ => empty⟩
  · rename_i succeeded
    rcases h with h | ⟨-, e, he, -⟩
    · exact .inl h
    · rw [he] at succeeded
      exact absurd rfl succeeded

/-- A lawful meter fails the deposit of code only for lack of gas. -/
private theorem chargeCodeDeposit_error [LawfulGasMeter Meter] {meter : Meter} {size : Nat}
    {e : EvmError} (h : chargeCodeDeposit fork meter size = .error e) : e = .outOfGas := by
  unfold chargeCodeDeposit at h
  split at h
  · cases h1 : GasMeter.charge meter (GasCosts.OPCODE_KECCAK256_PER_WORD * wordCount size) with
    | error e' =>
      rw [h1] at h
      cases h
      exact LawfulGasMeter.charge_error h1
    | ok m =>
      rw [h1] at h
      exact LawfulGasMeter.chargeState_error h
  · exact LawfulGasMeter.charge_error h

/-- An ended frame stays ended when its halt needs a stronger condition to have no output. -/
private theorem Ended.weaken {empty empty' : Prop} {evm : Evm fork Meter} (h : Ended empty evm)
    (weaker : empty' → empty) : Ended empty' evm := by
  rcases h with h | ⟨e, he, keep, reverted | ⟨other, gas, output⟩⟩
  · exact .inl h
  · exact .inr ⟨e, he, keep, .inl reverted⟩
  · exact .inr ⟨e, he, keep, .inr ⟨other, gas, output ∘ weaker⟩⟩

/-- The deposit of code keeps an ended frame ended, with no output at a halt from Byzantium. -/
private theorem ended_depositCode [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (start : Ended True evm)
    (h : depositCode fork snapshot evm = .ok after) : Ended (.byzantium ≤ fork) after := by
  -- A creation whose deposit fails halts for lack of gas, or for code that starts with 0xEF.
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact start.weaken fun _ => trivial
  rename_i succeeded
  -- The init code succeeded, so its frame records no error.
  have none : evm.error = none := Option.not_isSome_iff_eq_none.mp succeeded
  split at h
  · -- A deposit of an indicator fails for returned data or for lack of gas.
    cases h
    rcases depositIndicator_eq _ evm _ with ⟨e, he, hd⟩ | ⟨-, _, -, hd⟩
    all_goals rw [hd]
    · rcases he with ⟨-, rfl⟩ | ⟨-, hc⟩
      · exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun _ => rfl⟩⟩
      · rw [chargeCodeDeposit_error hc]
        exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun _ => rfl⟩⟩
    · exact .inl none
  split at h
  · cases h
    exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun byz => ite_eq_left byz⟩⟩
  split at h
  · cases h
    exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun byz => ite_eq_left byz⟩⟩
  split at h
  · rename_i hc
    cases h
    split
    · obtain rfl := chargeCodeDeposit_error hc
      exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun byz => ite_eq_left byz⟩⟩
    · exact .inl none
  split at h
  · cases h
    exact .inr ⟨_, rfl, rfl, .inr ⟨nofun, ⟨_, rfl⟩, fun byz => ite_eq_left byz⟩⟩
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact .inl none

/-- A call or creation that returns a frame ends it with no error, a rolled-back revert or a halt.

Its error then does not abort.

A halt leaves no output, for a creation only from Byzantium. -/
private theorem processMessage_ended [LawfulGasMeter Meter]
    -- The gas that the messages below carry.
    (n : Nat) :
    -- Take a call message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs and ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The end frame records no error, a rolled-back revert, or a halt with no output.
        Ended True ended.val) ∧
    -- Take a creation message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation runs and ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- No error, a rolled-back revert, or a halt, which has no output from Byzantium.
        Ended (.byzantium ≤ fork) ended.val) :=
  processMessage_frame_byKind (F := fun a b => a.error = none → FrameSettled b)
    (Mcall := fun _ _ _ _ ended => Ended True ended)
    (Mcreate := fun _ _ _ _ ended => Ended (.byzantium ≤ fork) ended)
    (fun _ _ _ h start => settled_runFrame (.inl start) h)
    (fun _ _ _ _ start => .inl start)
    (fun _ _ _ h start => settled_runPrecompile h start)
    (fun _ _ _ start => .inl start)
    (fun _ _ _ _ => settled_exceptionalHalt rfl)
    (fun _ hF => ended_rollbackOnError (hF rfl))
    (fun _ hm hd => ended_depositCode hm hd) n

/-- An ended frame that records an error has one that does not abort. -/
private theorem Ended.aborts {empty : Prop} {evm : Evm fork Meter} (h : Ended empty evm)
    {e : EvmError} (he : evm.error = some e) : e.aborts = false := by
  rcases h with h | ⟨e', h, keep, -⟩
  · rw [h] at he
    cases he
  · rw [h] at he
    cases he
    exact keep

/-- An ended frame that records a revert has a meter that a revert rolled back. -/
private theorem Ended.rollback {empty : Prop} {evm : Evm fork Meter} (h : Ended empty evm)
    (reverted : evm.error = some .revert) : ∃ before, evm.gas = GasMeter.rollback before := by
  rcases h with h | ⟨e, he, -, ⟨-, gas, -⟩ | ⟨other, -⟩⟩
  · rw [h] at reverted
    cases reverted
  · exact gas
  · rw [he] at reverted
    exact absurd (Option.some.inj reverted) other

/-- An ended frame that records an error other than a revert has the meter of a halt. -/
private theorem Ended.exhaust {empty : Prop} {evm : Evm fork Meter} (h : Ended empty evm)
    {e : EvmError} (halted : evm.error = some e) (notRevert : e ≠ .revert) :
    ∃ before, evm.gas = GasMeter.exhaust before := by
  rcases h with h | ⟨e', he, -, ⟨rfl, -⟩ | ⟨-, gas, -⟩⟩
  · rw [h] at halted
    cases halted
  · rw [he] at halted
    exact absurd (Option.some.inj halted).symm notRevert
  · exact gas

/-- An ended frame that records an error other than a revert has no output, when `empty` holds. -/
private theorem Ended.output {empty : Prop} {evm : Evm fork Meter} (h : Ended empty evm)
    {e : EvmError} (halted : evm.error = some e) (notRevert : e ≠ .revert) (holds : empty) :
    evm.output = .empty := by
  rcases h with h | ⟨e', he, -, ⟨rfl, -⟩ | ⟨-, -, output⟩⟩
  · rw [h] at halted
    cases halted
  · rw [he] at halted
    exact absurd (Option.some.inj halted).symm notRevert
  · exact output holds

/-- The error that the frame of a call records, when the call returns, does not abort. -/
theorem error_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) {e : EvmError}
    (he : ended.val.error = some e) : e.aborts = false :=
  ((processMessage_ended message.gas).1 message state substate meter held rfl ended h).aborts he

/-- The error that the frame of a creation records, when it returns, does not abort. -/
theorem error_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    {e : EvmError} (he : ended.val.error = some e) : e.aborts = false :=
  ((processMessage_ended message.gas).2 message state substate meter held rfl ended h).aborts he

/-- A call that reverts ends with a meter that a revert rolled back.

A meter without state gas has a rollback that changes nothing, so there this says nothing. -/
theorem gas_processMessage_of_revert [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (reverted : ended.val.error = some .revert) :
    ∃ before, ended.val.gas = GasMeter.rollback before :=
  ((processMessage_ended message.gas).1 message state substate meter held rfl ended h).rollback
    reverted

/-- A call that fails other than by a revert ends with the meter of an exceptional halt. -/
theorem gas_processMessage_of_halt [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) {e : EvmError}
    (halted : ended.val.error = some e) (notRevert : e ≠ .revert) :
    ∃ before, ended.val.gas = GasMeter.exhaust before :=
  ((processMessage_ended message.gas).1 message state substate meter held rfl ended h).exhaust
    halted notRevert

/-- A creation that reverts ends with a meter that a revert rolled back.

A meter without state gas has a rollback that changes nothing, so there this says nothing. -/
theorem gas_processCreateMessage_of_revert [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (reverted : ended.val.error = some .revert) :
    ∃ before, ended.val.gas = GasMeter.rollback before :=
  ((processMessage_ended message.gas).2 message state substate meter held rfl ended h).rollback
    reverted

/-- A creation that fails other than by a revert ends with the meter of an exceptional halt. -/
theorem gas_processCreateMessage_of_halt [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) {e : EvmError}
    (halted : ended.val.error = some e) (notRevert : e ≠ .revert) :
    ∃ before, ended.val.gas = GasMeter.exhaust before :=
  ((processMessage_ended message.gas).2 message state substate meter held rfl ended h).exhaust
    halted notRevert

/-- A call that fails other than by a revert ends with no output. -/
theorem output_processMessage_of_halt [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) {e : EvmError}
    (halted : ended.val.error = some e) (notRevert : e ≠ .revert) :
    ended.val.output = .empty :=
  ((processMessage_ended message.gas).1 message state substate meter held rfl ended h).output
    halted notRevert trivial

/-- Before Byzantium, which adds REVERT (EIP-140), a call that fails ends with no output. -/
theorem output_processMessage_of_error_of_lt_byzantium [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error ≠ none) (hfork : fork < .byzantium) :
    ended.val.output = .empty := by
  have ended' := (processMessage_ended message.gas).1 message state substate meter held rfl ended h
  rcases ended' with h | ⟨e, he, -, ⟨-, -, byz | empty⟩ | ⟨-, -, output⟩⟩
  · exact absurd h failed
  -- A revert needs Byzantium, which comes after the fork.
  · exact absurd byz (Nat.not_le.mpr hfork)
  -- A revert from a halt has no output.
  · exact empty
  -- Any other error is a halt with no output.
  · exact output trivial

/-- From Byzantium, a creation that fails other than by a revert ends with no output.

From Homestead until Byzantium, a creation whose code deposit fails keeps its init code's output. -/
theorem output_processCreateMessage_of_halt [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    {e : EvmError} (halted : ended.val.error = some e) (notRevert : e ≠ .revert)
    (hfork : .byzantium ≤ fork) :
    ended.val.output = .empty :=
  ((processMessage_ended message.gas).2 message state substate meter held rfl ended h).output
    halted notRevert hfork

end EthLib.Execution.Evm
