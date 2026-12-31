module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.StorageAt
import EthLib.Execution.Proofs.Blocks.Receipt
import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.Evm.Call.BurnRun
import EthLib.Execution.Proofs.Evm.Call.Create
import EthLib.Execution.Proofs.Evm.Call.LogsPaid
import EthLib.Execution.Proofs.Evm.Call.TransferLog
import EthLib.Execution.Proofs.Transactions.LogsPaid
import EthLib.Execution.Proofs.Evm.Call.Fresh
import EthLib.Execution.Proofs.Evm.Call.Unmarked
import EthLib.Execution.Proofs.State.Agreement
import EthLib.Execution.Proofs.Transactions.Authorization
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: receipt log authenticity for contracts

From Dencun on, every receipt log naming a contract was written by a LOG at that contract.
-/

@[expose] public section

namespace EthLib.Execution.Blocks


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter]


/-! ## Which steps write a log -/

/-- The next step of the frame is a LOG instruction that adds `log`, with the address of the... -/
private def Writes (frame : Evm fork Meter) (log : EthLib.Execution.Blocks.Log) : Prop :=
  frame.message.currentTarget = log.address ∧
    (∃ (within : frame.pc < frame.code.size) (n : _),
      Op.ofByte fork frame.code[frame.pc] = some (.log n)) ∧
    ∃ after, step fork frame = .ok (.next after) ∧
      after.substate.logs = frame.substate.logs.push log

/-- A step keeps the logs, or adds a transfer log of the protocol, or is a LOG instruction. -/
private def Logged (evm : Evm fork Meter) (logs : Array EthLib.Execution.Blocks.Log) : Prop :=
  logs = evm.substate.logs ∨
    (∃ log : EthLib.Execution.Blocks.Log, log.address = SYSTEM_ADDRESS ∧
      logs = evm.substate.logs.push log) ∨
    ∃ log, Writes evm log ∧ logs = evm.substate.logs.push log

/-- What a result of a step does to the logs: a frame that sends a message keeps them. -/
private def Kept (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => Logged evm after.substate.logs
  | .child caller _ _ => caller.substate.logs = evm.substate.logs

/-- What a message instruction does to the logs: nothing. -/
private def Same (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next after => after.substate.logs = evm.substate.logs
  | .child caller _ _ => caller.substate.logs = evm.substate.logs

private theorem Same.kept {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : Same evm result) :
    Kept evm result := by
  cases result with
  | next _ => exact .inl h
  | child _ _ _ => exact h

private theorem logs_skipCall {evm after : Evm fork Meter} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) : after.substate.logs = evm.substate.logs := by
  unfold skipCall at h
  obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
  cases h
  exact (pushWord_sameContext h1).logs

private theorem same_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm e : Evm fork Meter}
    {result : StepResult fork Meter} (logs : e.substate.logs = evm.substate.logs)
    (h : finishCall kind call callee subCall newAccount expandBy e = .ok result) :
    Same evm result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact (logs_skipCall hs).trans ((sameContext_refillStateGas _ _).logs.trans logs)
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
      exact (logs_skipCall hs).trans ((sameContext_refillStateGas _ _).logs.trans logs)
    · cases h
      exact logs

private theorem logs_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.substate.logs = evm.substate.logs := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · exact (chargeGas_sameContext h3).logs.trans ((chargeStateGas_sameContext h2).logs.trans
      (chargeGas_sameContext h1).logs)
  · exact (chargeGas_sameContext h1).logs

private theorem same_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) : Same evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have l1 : e1.substate.logs = evm.substate.logs := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have l2 := logs_accessAddress e1 call.address
  rcases hacc : accessAddress e1 call.address with ⟨access, e2⟩
  rw [hacc] at l2
  dsimp only at l2
  simp only [hacc] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
    have l4 := logs_accessDelegation h4
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
      exact same_finishCall ((logs_payCall h5).trans (l4.trans (l2.trans l1))) h
    · exact l4.trans (l2.trans l1)
  · exact l2.trans l1

private theorem same_launchCreate {evm e : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {scheme : CreateScheme} {result : StepResult fork Meter}
    (logs : e.substate.logs = evm.substate.logs)
    (h : launchCreate e value initCode scheme = .ok result) : Same evm result := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact (logs_skipCall hs).trans logs
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  have l0 := (logs_accessAddress (recordAccountRead { e with returnData := .empty }
    e.message.currentTarget) address).trans logs
  rcases keepReads_eq_ok h with hr | ⟨err, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
    have l2 : e2.substate.logs = evm.substate.logs :=
      (chargeGas_sameContext h2).logs.trans ((chargeStateGas_sameContext h1).logs.trans l0)
    split at hr
    · cases hr
      exact l2
    · obtain ⟨e3, h3, hr⟩ := bind_ok_iff.mp hr
      cases hr
      exact (pushWord_sameContext h3).logs.trans
        ((sameContext_refillStateGas { e2 with state } _).logs.trans l2)
  · exact l0

private theorem same_createStep {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    Same evm result := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  exact same_launchCreate run.sameContext.logs launched

private theorem logged_selfdestruct {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : Logged evm after.substate.logs := by
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  have ha := logs_accessAddress e1 (toAddressMasked w)
  rcases hacc : accessAddress e1 (toAddressMasked w) with ⟨access, e2⟩
  rw [hacc] at ha
  simp only [hacc] at h
  have l2 := ha.trans (popWord_sameContext h1).logs
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
    have l4 : e4.substate.logs = evm.substate.logs :=
      (chargeStateGas_sameContext h4).logs.trans ((chargeGas_sameContext h3).logs.trans l2)
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    dsimp only
    rw [pushTransferLog_default, l4]
    by_cases hc : fork ≥ .glamsterdam ∧
        (e4.state.getAccount e4.message.currentTarget).balance ≠ 0 ∧
          e4.message.currentTarget ≠ toAddressMasked w
    · rw [ite_eq_left hc]
      exact .inr (.inl ⟨_, transferLog_address _ _ _, rfl⟩)
    · rw [ite_eq_right hc]
      exact .inl rfl
  · exact .inl l2

omit [GasMeter Meter] in
private theorem popTopics_context {evm after : Evm fork Meter} {n : Nat} {topics : List Bytes32}
    (h : popTopics evm n = .ok (topics, after)) : SameContext evm after := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    exact .refl _
  | succ n ih =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
    cases h
    exact (popWord_sameContext h1).trans (ih h2)

/-- A LOG instruction adds one log, with the address of the account of the frame. -/
private theorem logs_logStep {n : Nat} {evm after : Evm fork Meter}
    (h : logStep n evm = .ok after) :
    ∃ log : EthLib.Execution.Blocks.Log, log.address = evm.message.currentTarget ∧
      after.substate.logs = evm.substate.logs.push log := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
  have same := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popTopics_context h3)).trans (chargeGasAndMemory_sameContext h4)
  split at h
  · cases h
  · cases h
    refine ⟨_, ?_, by simp only [advance, same.substate]; rfl⟩
    exact congrArg (·.currentTarget) same.message

/-- A step runs an instruction, or may send a message, or stops at the end of the code. -/
private theorem step_shape {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    (∃ (within : evm.pc < evm.code.size) (op : Op), Op.ofByte fork evm.code[evm.pc] = some op ∧
      ((∃ run after, instruction (Meter := Meter) fork op = some run ∧ run evm = .ok after ∧
          result = .next after) ∨
        ∃ run, messageInstruction (Meter := Meter) fork op = some run ∧ run evm = .ok result)) ∨
      result = .next (advance { evm with running := false }) := by
  unfold EthLib.Execution.Evm.step EthLib.Execution.Evm.stepWith at h
  by_cases within : evm.pc < evm.code.size
  · rw [dite_eq_left within] at h
    refine .inl ⟨within, ?_⟩
    cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none => simp [decoded, throw, throwThe, MonadExceptOf.throw] at h
    | some op =>
      refine ⟨op, rfl, ?_⟩
      simp only [decoded, id] at h
      cases hi : instruction (Meter := Meter) fork op with
      | some run =>
        simp only [hi] at h
        obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
        exact .inl ⟨run, after, rfl, hr, rfl⟩
      | none =>
        simp only [hi] at h
        cases hm : messageInstruction (Meter := Meter) fork op with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
        | some run =>
          simp only [hm] at h
          exact .inr ⟨run, rfl, h⟩
  · rw [dite_eq_right within] at h
    obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
    cases hr
    exact .inr rfl

private theorem step_kept {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : Kept evm result := by
  rcases step_shape h with ⟨within, op, decoded, ⟨run, after, hrun, hr, rfl⟩ | ⟨run, hrun, hr⟩⟩ |
      rfl
  · show Logged evm after.substate.logs
    apply instruction_cases hrun <;> intro hf
    · exact .inl (stackOnlyStep_sameContext hf hr).logs
    · exact .inl (controlFlowStep_sameContext hf hr).logs
    · exact .inl (memoryDataStep_sameContext hf hr).logs
    · exact .inl (logs_returnOpStep hf hr)
    · exact .inl (environmentStep_sameContext hf hr).logs
    · exact .inl (logs_accountStep hf hr)
    · exact .inl (logs_storageStep hf hr)
    · exact .inl (logs_transientStorageStep hf hr)
    · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
      subst hf
      obtain ⟨log, at_, pushed⟩ := logs_logStep hr
      exact .inr (.inr ⟨log, ⟨at_.symm, ⟨within, _, decoded⟩, after, h, pushed⟩, pushed⟩)
    · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
      subst hf
      exact logged_selfdestruct hr
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (same_callStep hr).kept
    · exact (same_createStep hr).kept
  · exact .inl rfl

private theorem logs_runPrecompile {address : Nat} {evm after : Evm fork Meter}
    (h : runPrecompile fork address evm = some after) :
    after.substate.logs = evm.substate.logs :=
  (staticStep_runPrecompile h).logs

private theorem logs_depositCode {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    after.substate.logs = evm.substate.logs := by
  rw [(depositCode_cases h).1]

/-! ## Each log of a run has its writer -/

/-- The logs that a run starts with. -/
private def startLogs : BurnStart fork Meter → Array EthLib.Execution.Blocks.Log
  | .frame evm | .body evm => evm.substate.logs
  | .call _ _ substate _ | .create _ _ substate _ => substate.logs

/-- A log is old, or a transfer log of the protocol, or a frame that the run reaches writes it. -/
private def Origin (start : BurnStart fork Meter) (log : EthLib.Execution.Blocks.Log) : Prop :=
  log ∈ startLogs start ∨ log.address = SYSTEM_ADDRESS ∨
    ∃ reached, RunReaches fork Meter start reached ∧ Writes reached log

private theorem startLogs_child (caller : Evm fork Meter) (message : Message fork) :
    startLogs (BurnStart.child caller message) = #[] := by
  unfold BurnStart.child
  cases message.target <;> rfl

private theorem mem_incorporate {caller child : Evm fork Meter} {log : EthLib.Execution.Blocks.Log}
    (h : log ∈ (incorporateChild fork caller child).substate.logs) :
    log ∈ caller.substate.logs ∨ log ∈ child.substate.logs := by
  unfold incorporateChild at h
  dsimp only at h
  split at h
  · exact Array.mem_append.mp h
  · exact .inl h

private theorem run_origin {start : BurnStart fork Meter} {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns) {log : EthLib.Execution.Blocks.Log}
    (mem : log ∈ ended.substate.logs) : Origin start log := by
  induction h with
  | stopped | skipPrecompile => exact .inl mem
  | halt | failedResume => exact .inl mem
  | precompile _ _ hrun =>
    rw [logs_runPrecompile hrun] at mem
    exact .inl mem
  | @next evm after ended rest running hstep _ ih =>
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ after.substate.logs := old
      rcases (step_kept hstep : Logged evm after.substate.logs) with
        same | ⟨new, sys, push⟩ | ⟨new, writes, push⟩
      · exact .inl (by rw [same] at old; exact old)
      · rw [push] at old
        rcases Array.mem_push.mp old with old | rfl
        · exact .inl old
        · exact .inr (.inl sys)
      · rw [push] at old
        rcases Array.mem_push.mp old with old | rfl
        · exact .inl old
        · exact .inr (.inr ⟨evm, .here evm, writes⟩)
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .next running hstep reach, writes⟩)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    rcases ihTail mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ after.substate.logs := old
      rw [(sameContext_of_step_eq_child hstep resumed).substate] at old
      rcases mem_incorporate old with old | new
      · have same : caller.substate.logs = evm.substate.logs := step_kept hstep
        exact .inl (by rw [same] at old; exact old)
      · rcases ihRun new with old | sys | ⟨reached, reach, writes⟩
        · rw [startLogs_child] at old
          simp at old
        · exact .inr (.inl sys)
        · exact .inr (.inr ⟨reached, .childRun running hstep reach, writes⟩)
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .childTail running hstep run resumed reach, writes⟩)
  | bodyFrame selected _ ih =>
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .body selected reach, writes⟩)
  | @call message state entry substate entrySubstate meter ended burns entered _ parent ih =>
    have mem : log ∈ ended.substate.logs := by
      unfold rollbackOnError at mem
      split at mem <;> exact mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · have old : log ∈ entrySubstate.logs := old
      rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact .inl old
      · dsimp only at old
        rw [pushTransferLog_default] at old
        split at old
        · rcases Array.mem_push.mp old with old | rfl
          · exact .inl old
          · exact .inr (.inl (transferLog_address _ _ _))
        · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .call entered reach, writes⟩)
  | createRollback preparation _ deposit _ _ ih =>
    rw [logs_depositCode deposit] at mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .create preparation reach, writes⟩)
  | createKeep preparation _ deposit _ ih =>
    rw [logs_depositCode deposit] at mem
    rcases ih mem with old | sys | ⟨reached, reach, writes⟩
    · exact .inl old
    · exact .inr (.inl sys)
    · exact .inr (.inr ⟨reached, .create preparation reach, writes⟩)


/-! ## A contract keeps its code during a run -/

section Code

open EthLib.Execution.State.TransactionState

variable {address : Address}

/-- An account with code keeps that code. -/
private def Coded (address : Address) (a b : TransactionState) : Prop :=
  (a.getAccount address).codeHash ≠ EMPTY_CODE_HASH →
    (b.getAccount address).codeHash = (a.getAccount address).codeHash

private theorem Coded.trans {a b c : TransactionState} (one : Coded address a b)
    (two : Coded address b c) : Coded address a c := fun coded => by
  have h := one coded
  exact (two (h.symm ▸ coded)).trans h

private theorem Coded.of_eq {a b : TransactionState}
    (h : b.getAccount address = a.getAccount address) :
    Coded address a b := fun _ => by rw [h]

private theorem Coded.of_same {l : List Address} {a b : TransactionState} (h : SameOutside l a b)
    (out : address ∉ l) : Coded address a b := .of_eq (h.getAccount_eq out)

private theorem coded_modifyState {tx tx' : TransactionState} {other : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork other f = .ok tx')
    (hf : ∀ a b, f a = .ok b → b.codeHash = a.codeHash) : Coded address tx tx' := fun _ => by
  obtain ⟨account, ok, self, rest⟩ := TransactionState.modifyState_eq_ok h
  by_cases same : address = other
  · subst same
    rw [self]
    exact hf _ _ ok
  · rw [rest address same]

private theorem coded_credit {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.modifyState fork other (Account.credit other amount) = .ok tx') :
    Coded address tx tx' :=
  coded_modifyState h fun _ _ hc => by rw [Account.credit_frame hc]

private theorem coded_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : Coded address tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, one, two⟩ := bind_ok_iff.mp h
  exact (coded_modifyState one fun _ _ hd => by rw [Account.debit_frame hd]).trans
    (coded_credit two)

private theorem coded_setBalance {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.setAccountBalance fork other amount = .ok tx') : Coded address tx tx' :=
  coded_modifyState h fun _ _ hs => by cases hs; rfl

private theorem coded_incrementNonce {tx tx' : TransactionState} {other : Address}
    (h : tx.incrementNonce fork other = .ok tx') : Coded address tx tx' :=
  coded_modifyState h fun _ _ hs => by cases hs; rfl

private theorem coded_selfdestruct {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    Coded address tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, one, ⟨-, two⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, one, two⟩
  · exact (coded_moveEther one).trans (coded_setBalance two)
  · exact coded_moveEther one
  · exact (coded_credit one).trans (coded_setBalance two)

/-- No step of a frame changes the code of an account that holds code. -/
private theorem stepRules_coded (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => Coded address a.state b.state) where
  trans := Coded.trans
  static h := .of_same h.state List.not_mem_nil
  sstore evm _ _ state h := by
    have same : state.getAccount address = evm.state.getAccount address := by
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_setStorage h]
    exact .of_eq same
  tstore _ _ _ _ := .of_eq rfl
  log _ hs _ _ _ := .of_eq (by rw [hs])
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact coded_selfdestruct run.stateOk
  incrementNonce _ _ _ h := coded_incrementNonce h
  incorporate h := by rw [state_incorporateChild]; exact h

private theorem coded_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    Coded address state entry := by
  have start : Coded address state (startState fork message state) := .of_eq (by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    by_cases ht : address = message.currentTarget
    · rw [ht, TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount ht])
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (coded_moveEther moved)

private def Held (H : Hash32) (C : ByteArray) (s : TransactionState) : Prop :=
  s.getCode H = .ok C

private theorem held_of_getCode {H : Hash32} {C : ByteArray} {s t : TransactionState}
    (h : t.getCode = s.getCode) (hs : Held H C s) : Held H C t := by
  unfold Held; rw [h]; exact hs

private theorem held_selfdestructTransfer {H : Hash32} {C : ByteArray}
    {originator beneficiary : Address}
    {tx tx' : TransactionState} (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (hs : Held H C tx) : Held H C tx' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    have hm := held_of_getCode (getCode_moveEther h1) hs
    split at h
    · exact held_of_getCode (getCode_modifyState h) hm
    · cases h; exact hm
  · obtain ⟨mid, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    exact held_of_getCode (getCode_modifyState h) (held_of_getCode (getCode_modifyState h1) hs)

omit [GasMeter Meter] in
private theorem held_of_staticStep {H : Hash32} {C : ByteArray} {a b : Evm fork Meter}
    (h : StaticStep a b) (hs : Held H C a.state) : Held H C b.state := by
  unfold Held at hs ⊢
  rw [h.tracker.rest]
  exact hs

/-- No step of a frame writes code, so each keeps the code under `H`. -/
private theorem stepRules_held (H : Hash32) (C : ByteArray) :
    StepRules fork (fun a b : Evm fork Meter => Held H C a.state → Held H C b.state) where
  trans hab hbc h := hbc (hab h)
  static h hs := held_of_staticStep h hs
  sstore _ _ _ _ h hs := by
    unfold Held at hs ⊢
    simp only [advance]
    rw [TransactionState.getCode_setStorage h]; exact hs
  tstore _ _ _ _ hs := by
    unfold Held at hs ⊢
    simpa [advance, TransactionState.setTransientStorage, TransactionState.getCode] using hs
  log _ hst _ _ _ hs := by rw [hst]; exact hs
  selfdestruct _ _ h hs := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact held_selfdestructTransfer hst hs
  incrementNonce _ _ _ h hs := held_of_getCode (getCode_modifyState h) hs
  incorporate h hs := by rw [state_incorporateChild]; exact h hs

private theorem held_prepareCreation {H : Hash32} {C : ByteArray} {tx tx' : TransactionState}
    {address : Address} (h : prepareCreation fork tx address = .ok tx') (hs : Held H C tx) :
    Held H C tx' := by
  unfold prepareCreation at h
  split at h
  · have h' := EthLib.Base.mapError_ok_iff.mp h
    refine held_of_getCode (getCode_modifyState h') ?_
    unfold Held at hs ⊢
    simpa [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      TransactionState.getCode] using hs
  · cases h
    unfold Held at hs ⊢
    simpa [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      TransactionState.getCode] using hs

private theorem held_setCode {H : Hash32} {C : ByteArray} (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {s s' : TransactionState} {a : Address} {c : ByteArray} (h : s.setCode fork a c = .ok s')
    (hs : Held H C s) : Held H C s' := by
  by_cases he : H = EthLib.Cryptography.Hash.Keccak.keccak256 c
  · have hc : c = C := inj _ he.symm
    unfold Held
    rw [he, getCode_setCode_self h (by rw [← he]; exact hH), hc]
  · unfold Held at hs ⊢
    rw [getCode_setCode_of_ne h he]; exact hs

private theorem isValidDelegation_false {C : ByteArray}
    (nodeleg : delegatedAddress C = none) :
    isValidDelegation C = false := by
  have h := nodeleg
  unfold delegatedAddress at h
  split at h
  · cases h
  · rename_i hv
    exact Bool.eq_false_iff.mpr hv


/-- The account has the code hash `H`, and the store holds the code `C` under that hash. -/
private def Home (address : Address) (H : Hash32) (C : ByteArray) (tx : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = H ∧ Held H C tx

variable {H : Hash32} {C : ByteArray}

private theorem Home.keep (hH : H ≠ EMPTY_CODE_HASH) {a b : TransactionState}
    (h : Home address H C a)
    (coded : Coded address a b) (held : Held H C a → Held H C b) : Home address H C b :=
  ⟨(coded (h.1 ▸ hH)).trans h.1, held h.2⟩

/-- A creation of the run does not go to the address. -/
private def Clear (address : Address) : BurnStart fork Meter → Prop
  | .frame _ | .body _ | .call _ _ _ _ => True
  | .create message _ _ _ => message.currentTarget ≠ address

private theorem home_step (hH : H ≠ EMPTY_CODE_HASH)
    (_inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {evm after : Evm fork Meter} (h : step fork evm = .ok (.next after))
    (home : Home address H C evm.state) : Home address H C after.state :=
  home.keep hH
    ((stepRules_coded address).step h)
    ((stepRules_held H C).step h)

private theorem home_caller (hH : H ≠ EMPTY_CODE_HASH)
    (_inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (home : Home address H C evm.state) : Home address H C caller.state :=
  home.keep hH
    ((stepRules_coded address).step h).1
    ((stepRules_held H C).step h).1

/-- No step creates an account at an address that holds code. -/
private theorem clear_child (hH : H ≠ EMPTY_CODE_HASH) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (home : Home address H C evm.state) : Clear address (BurnStart.child caller message) := by
  cases htarget : message.target with
  | some target => simp only [BurnStart.child, htarget, Clear]
  | none =>
    simp only [BurnStart.child, htarget, Clear]
    intro hA
    have deployable := step_eq_child_deployable h htarget
    rw [hA] at deployable
    exact hH (home.1.symm.trans (accountDeployable_eq_true_iff.mp deployable).2)

private theorem home_entered (hH : H ≠ EMPTY_CODE_HASH) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (home : Home address H C state) : Home address H C entry := by
  refine home.keep hH (coded_entered h) fun held => ?_
  have start : Held H C (startState fork message state) := by
    unfold startState
    split
    · unfold Held at held ⊢
      rw [getCode_touchAccount]
      exact held
    · exact held
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact held_of_getCode (getCode_moveEther moved) start

private theorem home_prepareCreation (hH : H ≠ EMPTY_CODE_HASH) {tx tx' : TransactionState}
    {other : Address} (h : prepareCreation fork tx other = .ok tx') (ne : other ≠ address)
    (home : Home address H C tx) : Home address H C tx' := by
  have hcoded : Coded address tx tx' := by
    unfold prepareCreation at h
    dsimp only at h
    have base : Coded address tx ((tx.destroyStorage other).markAccountCreated other) :=
      .of_eq (by simp [TransactionState.getAccount, TransactionState.getAccountOptional,
        TransactionState.markAccountCreated, TransactionState.destroyStorage])
    split at h
    · exact base.trans (.of_same
        (TransactionState.sameOutside_incrementNonce (mapError_ok_iff.mp h))
        (by simpa using Ne.symm ne))
    · cases h; exact base
  exact home.keep hH hcoded (held_prepareCreation h)

private theorem home_restore (hH : H ≠ EMPTY_CODE_HASH) {tx snapshot : TransactionState}
    (h : tx.blockState = snapshot.blockState) (home : Home address H C snapshot) :
    Home address H C (tx.restoreTxState snapshot) :=
  home.keep hH (.of_same (sameOutside_restoreTxState h) List.not_mem_nil) fun held => by
    unfold Held at held ⊢
    rw [getCode_restoreTxState h]
    exact held

omit [GasMeter Meter] in
private theorem home_static (hH : H ≠ EMPTY_CODE_HASH) {a b : Evm fork Meter} (h : StaticStep a b)
    (home : Home address H C a.state) : Home address H C b.state :=
  home.keep hH (.of_same h.state List.not_mem_nil) (held_of_staticStep h)

/-- A run keeps the code of an account that holds code. -/
private theorem home_run (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns) (clear : Clear address start)
    (home : Home address H C start.state) :
    Home address H C ended.state := by
  induction h with
  | stopped | skipPrecompile => exact home
  | halt | failedResume =>
    exact home_static hH (staticStep_exceptionalHalt _ _) home
  | precompile _ _ hrun => exact home_static hH (staticStep_runPrecompile hrun) home
  | next _ hstep _ ih => exact ih trivial (home_step hH inj hstep home)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    have there := ihRun (clear_child hH hstep home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
    have same : after.state = child.state := by
      rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    exact ihTail trivial (by simp only [BurnStart.state]; rw [same]; exact there)
  | bodyFrame _ _ ih => exact ih trivial home
  | @call message state entry substate entrySubstate meter ended burns entered run parent ih =>
    have inside := ih trivial (home_entered hH entered home)
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact home_restore hH parent home
    · exact inside
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact home_restore hH parent home
  | @createKeep message state prepared substate meter evm after burns preparation run _ kept ih =>
    have inside := ih trivial (home_prepareCreation hH preparation clear home)
    have ne : evm.message.currentTarget ≠ address := by rw [run.message_eq]; exact clear
    have out : address ∉ [evm.message.currentTarget] := by simpa using Ne.symm ne
    rcases kept with hk | hk
    · rw [hk]
      exact inside
    · exact inside.keep hH (.of_same (sameOutside_setCode hk) out) (held_setCode hH inj hk)
  
/-! ## A frame at the contract runs the code of the contract -/

/-- No byte of the code is CALLCODE or DELEGATECALL, at any fork. -/
private def NoBorrow (C : ByteArray) : Prop :=
  ∀ (f : Fork) (i : Nat) (hi : i < C.size),
    Op.ofByte f C[i] ≠ some .callcode ∧ Op.ofByte f C[i] ≠ some .delegatecall

private theorem callsCode_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Premise of the step.
    (hk : kind = .call ∨ kind = .staticcall)
    -- Required premise.
    (hcode : ∀ code, evm.state.getCode (evm.state.getAccount call.address).codeHash = .ok code →
      delegateOf evm.message.txEnv call.address code = none → callee.code = code)
    -- Required premise.
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) : CallsCode evm.state message := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
    cases hc
  · unfold genericCall at h
    split at h
    · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
      cases hc
    · cases h
      intro code hc none
      simp only [code_callMessage, currentTarget_callMessage, txEnv_callMessage,
        hk, ↓reduceIte] at hc none ⊢
      exact hcode code hc none

/-- CALL and STATICCALL run the code of the address that they call, their own one too. -/
private theorem callsCode_callStep {kind : CallKind} {evm caller : Evm fork Meter}
    {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hk : kind = .call ∨ kind = .staticcall)
    (h : callStep kind evm = .ok (.child caller message resume)) :
    CallsCode evm.state message := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, hc⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, hc⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
      refine .of_staticStep (s4.trans (staticStep_payCall h5))
        (callsCode_finishCall hk (fun code hc none => ?_) h)
      have p5 := (staticStep_accessDelegation h4).trans (staticStep_payCall h5)
      rw [getAccount_of_staticStep p5, p5.tracker.rest] at hc
      rw [p5.message] at none
      exact accessDelegation_code h4 hc none
    · cases hc
  · cases hc

/-- A creation sends a message without a target. -/
private theorem target_createStep {kind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep kind evm = .ok (.child caller message resume)) : message.target = none := by
  obtain ⟨_, h⟩ := createStepUsing_run h
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
    cases hc
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨err, hc⟩
  · obtain ⟨e1, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
    split at hr
    · cases hr
      rfl
    · obtain ⟨e3, -, hr⟩ := bind_ok_iff.mp hr
      cases hr
  · cases hc

/-- A message instruction other than CALLCODE and DELEGATECALL calls the code of its address. -/
private theorem callsCode_message {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Premise of the step.
    (hrun : messageInstruction fork op = some run)
    -- Required premise.
    (one : some op ≠ some .callcode) (two : some op ≠ some .delegatecall)
    -- Required premise.
    (h : run evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    -- Resulting guarantee.
    CallsCode evm.state message := by
  cases op with
  | call =>
    obtain rfl : callStep .call = run := Option.some.inj hrun
    exact callsCode_callStep (.inl rfl) h
  | staticcall =>
    by_cases late : .byzantium ≤ fork
    · have hrun : ((if .byzantium ≤ fork then some (callStep .staticcall) else none) <|>
          (none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter)))) =
            some run := hrun
      rw [ite_eq_left late] at hrun
      obtain rfl : callStep .staticcall = run := Option.some.inj hrun
      exact callsCode_callStep (.inr rfl) h
    · have hrun : ((if .byzantium ≤ fork then some (callStep .staticcall) else none) <|>
          (none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter)))) =
            some run := hrun
      rw [ite_eq_right late] at hrun
      cases hrun
  | callcode => exact absurd rfl one
  | delegatecall => exact absurd rfl two
  | create =>
    obtain rfl : createStep .create = run := Option.some.inj hrun
    exact absurd (target_createStep h) call
  | create2 =>
    have hrun : ((none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter))) <|>
        (if .constantinople ≤ fork then some (createStep .create2) else none)) = some run := hrun
    by_cases late : .constantinople ≤ fork
    · rw [ite_eq_left late] at hrun
      obtain rfl : createStep .create2 = run := Option.some.inj hrun
      exact absurd (target_createStep h) call
    · rw [ite_eq_right late] at hrun
      cases hrun
  | _ => cases hrun

/-- A frame whose code borrows no code calls only the code of the address that it calls. -/
private theorem callsCode_step {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (own : NoBorrow evm.code)
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    CallsCode evm.state message := by
  rcases step_shape h with ⟨within, op, decoded, ⟨_, _, -, -, hc⟩ | ⟨run, hrun, hr⟩⟩ | hc
  · cases hc
  · have no := own fork evm.pc within
    rw [decoded] at no
    exact callsCode_message hrun no.1 no.2 hr call
  · cases hc

/-- What a start asks: a frame at the address runs `C`, and no creation goes there. -/
private def Runs (address : Address) (C : ByteArray) : BurnStart fork Meter → Prop
  | .frame evm | .body evm => evm.message.currentTarget = address → evm.code = C
  | .call message _ _ _ => message.currentTarget = address → message.code = C
  | .create message _ _ _ => message.currentTarget ≠ address

private theorem runs_child (hH : H ≠ EMPTY_CODE_HASH) (own : NoBorrow C)
    (real : delegatedAddress C = none)
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (runs : evm.message.currentTarget = address → evm.code = C)
    (home : Home address H C evm.state) : Runs address C (BurnStart.child caller message) := by
  have clear := clear_child hH h home
  cases htarget : message.target with
  | none =>
    simp only [BurnStart.child, htarget, Clear, Runs] at clear ⊢
    exact clear
  | some target =>
    simp only [BurnStart.child, htarget, Runs]
    intro hA
    have call : message.target ≠ none := by rw [htarget]; exact Option.some_ne_none _
    have calls : CallsCode evm.state message := by
      by_cases at_ : evm.message.currentTarget = address
      · exact callsCode_step (by rw [runs at_]; exact own) h call
      · exact step_eq_child_callsCode h call (by rw [hA]; exact Ne.symm at_)
    refine calls C (by rw [hA, home.1]; exact home.2) ?_
    simp [delegateOf, real]

/-- Each frame that a run reaches at the address runs the code of the contract there. -/
private theorem reached_code (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    (own : NoBorrow C) (real : delegatedAddress C = none)
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (h : RunReaches fork Meter start reached) (runs : Runs address C start)
    (home : Home address H C start.state) :
    reached.message.currentTarget = address → reached.code = C := by
  induction h with
  | here _ => exact runs
  | next _ hstep _ ih =>
    have same := stepRules_messageCode.step hstep
    exact ih (fun at_ => by rw [same.2]; exact runs (by rw [← same.1]; exact at_))
      (home_step hH inj hstep home)
  | childRun _ hstep _ ih =>
    exact ih (runs_child hH own real hstep runs home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
  | @childTail evm caller child after reached message resume middle _ hstep run resumed _ ih =>
    have there := home_run hH inj run (clear_child hH hstep home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
    have same := sameContext_of_step_eq_child hstep resumed
    have kept := stepRules_messageCode.step hstep
    refine ih (fun at_ => ?_) ?_
    · rw [same.code, code_incorporateChild, kept.1.2]
      exact runs (by rw [← kept.1.1, ← message_incorporateChild caller child, ← same.message]
                     exact at_)
    · simp only [BurnStart.state]
      rw [same.state, state_incorporateChild]
      exact there
  | body _ _ ih => exact ih runs home
  | call entered _ ih => exact ih runs (home_entered hH entered home)
  | create preparation _ ih =>
    exact ih (fun at_ => absurd at_ runs) (home_prepareCreation hH preparation runs home)

/-! ## One message, one transaction -/

/-- What the proof needs to know of a code and its hash. -/
private def Known (H : Hash32) (C : ByteArray) : Prop :=
  H ≠ EMPTY_CODE_HASH ∧
    (∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C) ∧
    C.size ≠ 0 ∧ delegatedAddress C = none ∧ NoBorrow C

/-- An authorization keeps the code of a contract, whoever signs it. -/
private theorem home_authorization (known : Known H C) {chainId : Nat}
    {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done')
    (home : Home address H C done.state) : Home address H C done'.state := by
  obtain ⟨hH, inj, size, real, -⟩ := known
  rcases applyAuthorization_cases h with rfl | ⟨other, -, -, ⟨-, rfl⟩ |
    ⟨accepts, paid, st, refund, pay, delegated, rfl⟩⟩
  · exact home
  · refine home.keep hH (.of_eq (getAccount_recordAccountRead _ _ _)) fun held => ?_
    unfold Held at held ⊢
    simpa using held
  · by_cases same : other = address
    · subst same
      have refuse := authorityAccepts_of_code (auth := auth) (by rw [home.1]; exact home.2) size
        (isValidDelegation_false real)
      rw [refuse] at accepts
      cases accepts
    · obtain ⟨paidState, -, -⟩ := state_payAuthorization pay
      obtain ⟨out, -⟩ := sameOutside_delegate delegated
      refine home.keep hH (.of_eq ?_) fun held => ?_
      · dsimp only
        rw [out.getAccount_eq (by simpa using Ne.symm same), paidState,
          getAccount_recordAccountRead]
      · obtain ⟨coded, hc, hd⟩ := bind_ok_iff.mp delegated
        obtain ⟨bumped, hn, hd⟩ := bind_ok_iff.mp hd
        cases hd
        refine held_of_getCode (getCode_modifyState hn) (held_setCode hH inj hc ?_)
        rw [paidState]
        unfold Held at held ⊢
        simpa using held

private theorem home_authorizations (known : Known H C) {chainId : Nat} :
    ∀ (auths : List Authorization) {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      Home address H C start.state → Home address H C done.state
  | [], _, _, h, home => by
    cases h
    exact home
  | auth :: rest, _, _, h, home => by
    obtain ⟨next, one, h⟩ := bind_ok_iff.mp h
    exact home_authorizations known rest h (home_authorization known one home)

/-- The first frame keeps the code of the contract, and runs it when it calls the contract. -/
private theorem home_firstFrame (known : Known H C) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first)
    (home : Home address H C state) :
    Home address H C first.state ∧ (message.target = some address → first.message.code = C) := by
  have hH := known.1
  have read : ∀ {s : TransactionState} (a : Address), Home address H C s →
      Home address H C (s.recordAccountRead a) := fun a hs =>
    hs.keep hH (.of_eq (getAccount_recordAccountRead _ _ _)) fun held => by
      unfold Held at held ⊢
      simpa using held
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨read _ home, fun hc => by cases hc⟩
  | some target =>
    obtain ⟨done, hdone, seen, meter, code, hseen, -, hc, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htarget h
    have home1 : Home address H C done.state := home_authorizations known auths hdone home
    have home2 : Home address H C seen := by
      rw [hseen]
      split
      · exact read _ home1
      · exact home1
    have home3 := read target home2
    have runs : target = address → code = C := fun at_ => by
      subst at_
      rw [home3.1, home3.2] at hc
      exact (Except.ok.inj hc).symm
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, meter', code', hd, -, -, rfl⟩
    · exact ⟨home3, fun at_ => runs (Option.some.inj at_)⟩
    · refine ⟨read _ home3, fun at_ => ?_⟩
      rw [runs (Option.some.inj at_)] at hd
      simp [delegateOf, known.2.2.2.1] at hd

/-- A log of a message is one of the protocol, or a frame that the message reaches writes it. -/
private def Told (Q : ByteArray → Prop) (chainId : Nat) (message : Message fork)
    (state : TransactionState)
    (substate : Substate) (auths : List Authorization) (paid : Std.ExtTreeSet Address)
    (log : EthLib.Execution.Blocks.Log) : Prop :=
  log.address = SYSTEM_ADDRESS ∨
    ¬CallAll (Meter := Meter) (fun frame => ¬(Writes frame log ∧ ∀ C, Q C → frame.code = C))
      chainId message state substate auths paid

variable [LawfulGasMeter Meter]

private theorem messageCall_home (cancun : .dencun ≤ fork) 
    -- Premise of the step.
    (known : Known H C) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Required premise.
    (fresh : address ∉ state.createdAccounts)
    -- Required premise.
    (unmarked : ∀ marked, marked ∉ substate.accountsToDelete)
    -- Required premise.
    (_target : ∀ t, message.target = some t → message.currentTarget = t)
    (home : Home address H C state) :
    -- Resulting guarantee.
    Home address H C output.state ∧ address ∉ output.accountsToDelete := by
  have hH := known.1
  have marks := accountsToDelete_processMessageCall cancun h unmarked
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨home, by simp [CallOutput.ofHalt]⟩
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨-, -, -, hcur⟩ := substate_prepareFirstFrame hfirst
  have home1 := (home_firstFrame known hfirst home).1
  have coded1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := home1.1 ▸ hH
  have fresh1 : address ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hfirst]
    exact fresh
  rcases hsome : message.target with _ | t
  · have hnone := hsome
    rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have ne : first.message.currentTarget ≠ address := by
      rw [hcur]
      intro heq
      obtain ⟨run, -⟩ := prepareFirstFrame_create_steps hnone hfirst
      have empty : (state.getAccount message.currentTarget).codeHash = EMPTY_CODE_HASH := by
        simpa using (accountDeployable_eq_true_iff.mp run.deployable).2
      rw [heq] at empty
      exact hH (home.1.symm.trans empty)
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame]
      exact home_run hH known.2.1 burns ne home1
    · have created := marks address mem
      rw [state_ofFrame] at created
      have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
          EthLib.Execution.State.MAX_NONCE := by
        rw [prepareFirstFrame_create_nonce hnone hfirst]
        decide
      rcases (createsFresh_processCreateMessage guard hrun).fresh address created fresh1 with
        h0 | h0
      · exact coded1 h0.2
      · exact ne h0.symm
  · rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame]
      exact home_run hH known.2.1 burns trivial home1
    · have created := marks address mem
      rw [state_ofFrame] at created
      rcases (createsFresh_processMessage hrun).fresh address created fresh1 with h0 | h0
      · exact coded1 h0.2
      · exact h0

omit [LawfulGasMeter Meter] in
private theorem logs_firstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.substate.logs = substate.logs := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rfl
  | some _ =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    exact run.result_of (P := fun f => f.substate.logs = substate.logs) (fun _ => rfl)
      fun _ _ _ => rfl

omit [LawfulGasMeter Meter] in
private theorem mem_ofFrame {evm : Evm fork Meter} {refund : Nat} {touched : Std.ExtTreeSet Address}
    {log : EthLib.Execution.Blocks.Log} (h : log ∈ (CallOutput.ofFrame evm refund touched).logs) :
    log ∈ evm.substate.logs := by
  unfold CallOutput.ofFrame at h
  dsimp only at h
  split at h
  · simp at h
  · exact h

/-- Each log of a message has its writer, which runs the code of the contract it speaks for. -/
private theorem messageCall_told {Q : ByteArray → Prop} {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- Premise of the step.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Required premise.
    (target : ∀ t, message.target = some t → message.currentTarget = t)
    -- Required premise.
    (none_ : substate.logs = #[]) {log : EthLib.Execution.Blocks.Log} (mem : log ∈ output.logs)
    -- Required premise.
    (home : ∀ C, Q C → ∃ H, Known H C ∧ Home log.address H C state) :
    -- Resulting guarantee.
    Told (Meter := Meter) Q chainId message state substate auths paid log := by
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at mem
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨-, -, htarget, hcur⟩ := substate_prepareFirstFrame hfirst
  have fromRun : ∀ {ended : Evm fork Meter} {burns : BurnLog},
      RunBurns fork Meter first.start ended burns → log ∈ ended.substate.logs →
      Told (Meter := Meter) Q chainId message state substate auths paid log := by
    intro ended burns run mem
    rcases run_origin run mem with old | sys | ⟨reached, reach, writes⟩
    · have empty : startLogs first.start = #[] := by
        have e : startLogs first.start = first.substate.logs := by
          unfold FirstFrame.start
          cases first.message.target <;> rfl
        rw [e, logs_firstFrame hfirst, none_]
      rw [empty] at old
      simp at old
    · exact .inl sys
    · refine .inr fun all => all first hfirst reached reach ⟨writes, fun C hC => ?_⟩
      obtain ⟨H, known, there⟩ := home C hC
      obtain ⟨home1, code1⟩ := home_firstFrame known hfirst there
      refine reached_code known.1 known.2.1 known.2.2.2.2 known.2.2.2.1 reach ?_ ?_ writes.1
      · unfold FirstFrame.start
        rcases hsome : message.target with _ | t
        · rw [htarget, hsome]
          show first.message.currentTarget ≠ log.address
          rw [hcur]
          intro heq
          obtain ⟨made, -⟩ := prepareFirstFrame_create_steps hsome hfirst
          have empty : (state.getAccount message.currentTarget).codeHash = EMPTY_CODE_HASH := by
            simpa using (accountDeployable_eq_true_iff.mp made.deployable).2
          rw [heq] at empty
          exact known.1 (there.1.symm.trans empty)
        · rw [htarget, hsome]
          intro at_
          exact code1 (by rw [hsome, ← target t hsome, ← hcur, at_])
      · unfold FirstFrame.start
        cases first.message.target <;> exact home1
  unfold FirstFrame.start at fromRun
  rw [htarget] at fromRun
  rcases hsome : message.target with _ | t
  · rw [hsome] at h fromRun
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    exact fromRun burns (mem_ofFrame mem)
  · rw [hsome] at h fromRun
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    exact fromRun burns (mem_ofFrame mem)

/-- The removal of the empty touched accounts keeps an account with code. -/
private theorem coded_destroyTouched (tx : TransactionState) (touched : List Address) :
    Coded address tx (tx.destroyTouchedEmptyAccounts fork touched) := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact .of_eq rfl
  · induction touched generalizing tx with
    | nil => exact .of_eq rfl
    | cons other rest ih =>
      rw [List.foldl_cons]
      refine Coded.trans ?_ (ih _)
      split
      · rename_i hempty
        by_cases same : address = other
        · subst same
          intro coded
          refine absurd ?_ coded
          unfold TransactionState.getAccount
          rw [(accountExistsAndIsEmpty_iff_eq_some tx address).mp hempty]
          rfl
        · exact .of_eq (by simp [TransactionState.getAccount_destroyAccount, same])
      · exact .of_eq rfl

private theorem held_creditEther {other : Address} {amount : Nat} {s t : TransactionState}
    (h : creditEther fork s other amount = .ok t) (hs : Held H C s) : Held H C t := by
  unfold creditEther at h
  split at h
  · exact held_of_getCode (getCode_modifyState h) hs
  · cases h

private theorem held_settleGas {sender : Address} {env : BlockEnvironment fork}
    {tx : Transaction} {gasLeft refund used : Nat} {state state' : TransactionState}
    (hfork : .paris ≤ fork) (h : settleGas env state sender tx gasLeft refund = .ok (state', used))
    (hs : Held H C state) : Held H C state' := by
  unfold settleGas at h
  obtain ⟨refunded, hrefund, h⟩ := bind_ok_iff.mp h
  obtain ⟨paid, hpay, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 := held_creditEther hrefund hs
  unfold payBeneficiary at hpay
  split at hpay
  · rename_i hc
    exact absurd hfork (Nat.not_le_of_lt hc.2.1)
  · exact held_creditEther hpay h1

private theorem home_buyGas (hH : H ≠ EMPTY_CODE_HASH) {env : BlockEnvironment fork}
    {state bought : TransactionState} {sender : Address} {tx : Transaction}
    (h : buyGas env state sender tx = .ok bought) (home : Home address H C state) :
    Home address H C bought := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := EthLib.Base.bind_ok_iff.mp h
  have hc1 : Coded address state mid := coded_incrementNonce h1
  have hc2 : Coded address mid bought :=
    coded_modifyState h2 fun a b ok => by
      split at ok
      · cases ok; rfl
      · cases ok
  exact home.keep hH (hc1.trans hc2)
    (fun hs =>
      held_of_getCode (getCode_modifyState h2) (held_of_getCode (getCode_modifyState h1) hs))

private theorem home_runTransaction (cancun : .dencun ≤ fork) 
    (known : Known H C) {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    (home : Home address H C (.ofBlock block)) : Home address H C out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  have created : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState hfee, createdAccounts_modifyState hmid]
    rfl
  obtain ⟨home2, unmarked⟩ := messageCall_home cancun known houtput
    (by simp [created]) (by simp)
    (fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm)
    (home_buyGas known.1 hbought home)
  have home3 : Home address H C settled :=
    home2.keep known.1 (fun _ => (settleGas_accounts hsettle address).2.2.1)
      (held_settleGas (Nat.le_trans (by decide) cancun) hsettle)
  obtain ⟨deleted, same, final⟩ := deleteAccounts_eq_ok hdelete
  refine home3.keep known.1 ?_
    (held_of_getCode (funext fun c => getCode_deleteAccounts hdelete (codeHash := c)))
  rw [final]
  exact Coded.trans (.of_eq (same.getAccount_eq (by simpa using unmarked)))
    (coded_destroyTouched deleted _)

/-- A log of a transaction is one of the protocol, or a frame of its run writes it. -/
private theorem runTransaction_told {Q : ByteArray → Prop} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- Premise of the step.
    (h : runTransaction Meter env block included tx = .ok out)
    -- Required premise.
    {log : EthLib.Execution.Blocks.Log} (mem : log ∈ out.logs)
    -- Required premise.
    (home : ∀ C, Q C → ∃ H, Known H C ∧ Home log.address H C (.ofBlock block)) :
    -- Resulting guarantee.
    log.address = SYSTEM_ADDRESS ∨
      -- Resulting guarantee.
      ¬TransactionAll Meter (fun frame => ¬(Writes frame log ∧ ∀ C, Q C → frame.code = C))
        env block included tx out := by
  obtain ⟨target, bought, message, output, settled, run, logs⟩ :
      ∃ target bought message output settled,
        TransactionRun Meter env block included tx out target bought message output settled ∧
          out.logs = output.logs := by
    obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
    refine ⟨target, bought, message, output, settled, run, ?_⟩
    rw [runTransaction_unfold] at h
    obtain ⟨target', h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨bought', h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨message', h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨output', h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨settled', used⟩, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, -, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨r1, r2, r3, r4, -⟩ := run
    cases h1.symm.trans r1
    cases (mapError_ok_iff.mp h2).symm.trans r2
    cases h3.symm.trans r3
    cases h4.symm.trans r4
    rfl
  have run' := run
  obtain ⟨htarget, hbought, hmessage, houtput, -⟩ := run'
  rw [logs] at mem
  rcases messageCall_told (Q := Q) houtput
    (fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm) rfl mem
    (fun C hC => by
      obtain ⟨H, known, there⟩ := home C hC
      exact ⟨H, known, home_buyGas known.1 hbought there⟩) with sys | told
  · exact .inl sys
  · exact .inr fun all => told (all run)

private theorem home_transaction (cancun : .dencun ≤ fork) 
    (known : Known H C) {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out)
    (home : Home address H C (.ofBlock block)) : Home address H C out.state := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact home_runTransaction cancun known h home
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact home_runTransaction cancun known h home

/-- A frame of the run of the transaction, with the meter of the fork, writes the log. -/
private def TxWrites (Q : ByteArray → Prop) (log : EthLib.Execution.Blocks.Log)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam ∧
    ¬TransactionAll Nat (fun frame => ¬(Writes frame log ∧ ∀ C, Q C → frame.code = C))
      env block included tx out) ∨
  (.glamsterdam ≤ fork ∧
    ¬TransactionAll StateGasMeter (fun frame => ¬(Writes frame log ∧ ∀ C, Q C → frame.code = C))
      env block included tx out)

private theorem transaction_told {Q : ByteArray → Prop} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out)
    {log : EthLib.Execution.Blocks.Log} (mem : log ∈ out.logs)
    (user : log.address ≠ SYSTEM_ADDRESS)
    (home : ∀ C, Q C → ∃ H, Known H C ∧ Home log.address H C (.ofBlock block)) :
    TxWrites Q log env block included tx out := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact .inr ⟨late, (runTransaction_told h mem home).resolve_left user⟩
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact .inl ⟨Nat.lt_of_not_le late, (runTransaction_told h mem home).resolve_left user⟩

/-! ## The body of a block and the chain -/

open EthLib.Execution.Blocks

private theorem home_systemCall (cancun : .dencun ≤ fork) 
    (known : Known H C) {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out)
    (home : Home address H C (.ofBlock block)) : Home address H C out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (messageCall_home cancun known hcall (by simp [TransactionState.ofBlock])
      (by simp [systemSubstate, Substate.empty]) (fun t ht => Option.some.inj ht) home).1

private theorem home_join {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (home : Home address H C tx) :
    Home address H C (.ofBlock body'.blockState) := by
  refine ⟨by rw [BodyState.getAccount_joinCall h address]; exact home.1, ?_⟩
  unfold BodyState.joinCall at h
  obtain ⟨builder, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact (getCode_incorporateTxIntoBlock tx H).trans home.2

/-- What a block knows of the codes of the contract, before one of its steps. -/
private def Knows (address : Address) (Q : ByteArray → Prop) (block : BlockState) : Prop :=
  ∀ C, Q C → ∃ H, Known H C ∧ Home address H C (.ofBlock block)

/-- The transaction at position `i` of the block, run where the block runs it, wrote the log. -/
private def Story (Q : ByteArray → Prop) (env : BlockEnvironment fork) (body : BodyState)
    (transactions : List Transaction) (i : Nat) (log : Log) : Prop :=
  ∃ tx before included out, transactions[i]? = some tx ∧
    FoldVisits (fun before item => applyTransaction env item.2 before item.1)
      { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
                transactionResults := [] } transactions.zipIdx before (tx, i) ∧
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
    processTransaction env before.block included tx = .ok out ∧
    log ∈ out.logs.toList ∧ TxWrites Q log env before.block included tx out

private theorem transactions_told (cancun : .dencun ≤ fork) 
    {Q : ByteArray → Prop} {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {txs : BodyOutput fork}
    -- Premise of the step.
    (h : applyTransactions env body transactions = .ok txs)
    -- Required premise.
    (user : address ≠ SYSTEM_ADDRESS) (knows : Knows address Q body.blockState) :
    -- Resulting guarantee.
    Knows address Q txs.body.blockState ∧
      -- Resulting guarantee.
      ∀ i receipt log, txs.receipts[i]? = some receipt → log ∈ receipt.2.logs →
        log.address = address → Story Q env body transactions i log := by
  rw [applyTransactions_unfold] at h
  refine foldlM_ok_invariant_of_visits (fun b : BodyOutput fork =>
    Knows address Q b.body.blockState ∧
      ∀ i receipt log, b.receipts[i]? = some receipt → log ∈ receipt.2.logs →
        log.address = address → Story Q env body transactions i log)
    (fun b item after visits hb hstep => ?_) ⟨knows, by simp⟩ h
  obtain ⟨tx, index⟩ := item
  obtain ⟨here, told⟩ := hb
  have place : b.receipts.length = index ∧ transactions[index]? = some tx := by
    obtain ⟨pre, post, split, ran⟩ := visits
    have count := foldlM_ok_weighted (fun (b : BodyOutput fork) c => b.receipts.length = c)
      (fun _ => 1) (fun _ _ _ _ hBefore hStep => by
        obtain ⟨run, rfl⟩ := applyTransaction_steps hStep
        simp [List.length_append, hBefore]) rfl ran
    have length : b.receipts.length = pre.length := by
      simpa [List.map_const', List.sum_replicate_nat] using count
    have at_ : transactions.zipIdx[pre.length]? = some (tx, index) := by
      rw [split]
      simp
    rw [List.getElem?_zipIdx] at at_
    obtain ⟨found, hfound, eq⟩ := Option.map_eq_some_iff.mp at_
    cases eq
    exact ⟨by omega, by simpa using hfound⟩
  obtain ⟨run, rfl⟩ := applyTransaction_steps hstep
  refine ⟨fun C hC => ?_, fun i receipt log at_ mem who => ?_⟩
  · obtain ⟨H, known, there⟩ := here C hC
    exact ⟨H, known, home_join run.bodyOk
      (home_transaction cancun known run.outOk there)⟩
  · by_cases old : i < b.receipts.length
    · refine told i receipt log ?_ mem who
      have at_ : (b.receipts ++ [_])[i]? = some receipt := at_
      rwa [List.getElem?_append_left old] at at_
    · have at_ : (b.receipts ++ [_])[i]? = some receipt := at_
      rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at at_
      have zero : i - b.receipts.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - b.receipts.length) with z | p
        · exact z
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; exact p)] at at_
          cases at_
      rw [zero] at at_
      have i_eq : i = index := by omega
      subst i_eq
      cases Option.some.inj at_
      have mem : log ∈ run.out.logs.toList := mem
      exact ⟨tx, b, run.included, run.out, place.2, visits, run.includedOk, run.outOk, mem,
        transaction_told run.outOk (Array.mem_toList_iff.mp mem) (by rw [who]; exact user)
          (by rw [who]; exact here)⟩

private theorem body_told (cancun : .dencun ≤ fork) {Q : ByteArray → Prop}
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    -- Premise of the step.
    (h : applyBody config env block start = .ok output)
    -- Required premise.
    (user : address ≠ SYSTEM_ADDRESS) (knows : Knows address Q start) :
    -- Resulting guarantee.
    Knows address Q output.block ∧
      -- Resulting guarantee.
      ∃ body, startSystemCalls env block.header.parentHash (.init start) = .ok body ∧
        -- Resulting guarantee.
        ∀ i receipt log, output.receipts[i]? = some receipt → log ∈ receipt.2.logs →
          log.address = address → Story Q env body block.transactions i log := by
  let P : BlockState → Prop := Knows address Q
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) cancun
  have call : ∀ {b : BlockState} {body body' : BodyState} {target : Address} {data : ByteArray}
      {out : SystemCallOutput}, P b → systemCall env b target data = .ok out →
        body.joinCall out.postState = .ok body' → P body'.blockState :=
    fun hb hout hjoin C hC => by
      obtain ⟨H, known, there⟩ := hb C hC
      exact ⟨H, known, home_join hjoin (home_systemCall cancun known hout there)⟩
  obtain ⟨state', body', txs', hState', hBody', hTxs', receipts⟩ := applyBody_receipts h
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  obtain rfl : state = state' := Except.ok.inj (hState.symm.trans hState')
  obtain rfl : body = body' := Except.ok.inj (hBody.symm.trans hBody')
  obtain rfl : txs = txs' := Except.ok.inj (hTxs.symm.trans hTxs')
  rw [daoTransfer_of_paris_le paris] at hState
  cases hState
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hBody
  have h₁ : P body.blockState := by
    obtain ⟨one, hOne, hJoinOne⟩ := hFirst cancun
    have hmid : P mid.blockState := call knows hOne hJoinOne
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact call hmid hOut hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  obtain ⟨h₂, told⟩ := transactions_told cancun hTxs user h₁
  have h₃ : P withdrawn.blockState := by
    obtain ⟨tx, hTx, hJoin⟩ := hW (Nat.le_trans (by decide) cancun)
    intro C hC
    obtain ⟨H, known, there⟩ := h₂ C hC
    exact ⟨H, known, home_join hJoin (foldlM_ok_invariant (Home address H C)
      (fun _ _ _ hs step => hs.keep known.1 (coded_credit step)
        (held_of_getCode (getCode_modifyState step))) there hTx)⟩
  have h₄ : P requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact call hs (checkedSystemCall_ok hOut).2.1 hJoin
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  obtain ⟨tx, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
  refine ⟨?_, body, hBody, by rw [receipts]; exact told⟩
  rw [hblock]
  rw [payRewards_of_paris_le paris] at htx
  cases htx
  intro C hC
  obtain ⟨H, known, there⟩ := h₄ C hC
  exact ⟨H, known, by
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    exact there.1, (getCode_incorporateTxIntoBlock _ H).trans there.2⟩

private theorem getCode_start {s : State} (hH : H ≠ EMPTY_CODE_HASH) :
    (TransactionState.ofBlock ⟨s, ∅, ∅, ∅, ∅⟩).getCode H = s.getCode H := by
  simp only [TransactionState.getCode, TransactionState.ofBlock]
  split
  · rename_i empty
    exact absurd empty hH
  · rfl

private theorem knows_applyChanges {Q : ByteArray → Prop} {block : BlockState}
    (knows : Knows address Q block) : Knows address Q ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩ := by
  intro C hC
  obtain ⟨H, known, there⟩ := knows C hC
  refine ⟨H, known, by rw [BlockState.getAccount_applyChanges block address]; exact there.1, ?_⟩
  unfold Held
  rw [getCode_start known.1, BlockState.getCode_applyChanges]
  exact there.2

private theorem chain_knows {Q : ByteArray → Prop} {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRunTo chain blocks last)
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1 )
    (user : address ≠ SYSTEM_ADDRESS)
    (knows : Knows address Q ⟨chain.state, ∅, ∅, ∅, ∅⟩) :
    Knows address Q ⟨last.state, ∅, ∅, ∅, ∅⟩ := by
  induction run with
  | nil => exact knows
  | cons checkSeal transition _ ih =>
    refine ih (fun e he => forks e (List.mem_cons_of_mem _ he)) ?_
    have cancun := forks _ List.mem_cons_self
    obtain ⟨-, -, hashes, output, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok transition
    exact knows_applyChanges (body_told cancun hbody user knows).1

end Code

open EthLib.Execution.Blocks

/-- Every receipt log naming a contract was written by a LOG at that contract. -/
theorem ChainRunTo.receipt_log_written_by_contract
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Some blocks take one chain to another.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is at Dencun or later.
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    {fork : Fork} {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The next block is at Dencun or later.
    (cancun : .dencun ≤ fork)
    -- The chain accepts the next block.
    (accepted : stateTransition last block checkSeal = .ok post)
    -- Take any address but the one that the protocol itself uses for its transfer logs.
    {contract : Address} (user : contract ≠ SYSTEM_ADDRESS) :
    -- A code is the contract's own non-empty, non-delegating, non-borrowing code.
    let ownCode : ByteArray → Prop := fun code =>
      (chain.account contract).codeHash ≠ EMPTY_CODE_HASH ∧
      chain.state.getCode (chain.account contract).codeHash = .ok code ∧
      (∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other =
        (chain.account contract).codeHash → other = code) ∧
      code.size ≠ 0 ∧ delegatedAddress code = none ∧
      ∀ (f : Fork) (i : Nat) (hi : i < code.size),
        Op.ofByte f code[i] ≠ some .callcode ∧ Op.ofByte f code[i] ≠ some .delegatecall
    -- A frame writes a log for the contract via a LOG instruction using its own code.
    let writes : ∀ {Meter : Type} [GasMeter Meter], Log → Evm fork Meter → Prop :=
      fun {_} _ log frame =>
        frame.message.currentTarget = contract ∧
        (∃ (within : frame.pc < frame.code.size) (n : _),
          Op.ofByte fork frame.code[frame.pc] = some (.log n)) ∧
        (∃ after, step fork frame = .ok (.next after) ∧
          after.substate.logs = frame.substate.logs.push log) ∧
        ∀ code, ownCode code → frame.code = code
    ∃ hashes output, recentHashes last.recent = .ok hashes ∧
      let env := blockEnvironment last.config hashes block.header
      let first : BlockState :=
        { preState := last.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ }
      -- The block has receipts, and the header commits to exactly them.
      applyBody last.config env block first = .ok output ∧
      receiptsRoot output.receipts = .ok block.header.receiptRoot ∧
      ∃ body, startSystemCalls env block.header.parentHash (.init first) = .ok body ∧
        -- Take any log of the receipt at any position that names the contract.
        ∀ (i : Nat) receipt log, output.receipts[i]? = some receipt → log ∈ receipt.2.logs →
          log.address = contract →
          -- The transaction at that position, run where the block runs it, gave that log,
          ∃ tx earlier included out, block.transactions[i]? = some tx ∧
            FoldVisits (fun before item => applyTransaction env item.2 before item.1)
              { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
                transactionResults := [] } block.transactions.zipIdx earlier (tx, i) ∧
            checkInclusion env.chainId env earlier.gas (.ofBlock earlier.block) tx =
              .ok included ∧
            processTransaction env earlier.block included tx = .ok out ∧
            log ∈ out.logs.toList ∧
            -- and it is not so that no frame of its run writes the log for the contract.
            ((fork < .glamsterdam ∧ ¬TransactionAll Nat (fun frame => ¬writes log frame)
                env earlier.block included tx out) ∨
              (.glamsterdam ≤ fork ∧ ¬TransactionAll StateGasMeter (fun frame => ¬writes log frame)
                env earlier.block included tx out)) := by
  intro ownCode writes
  have knows : Knows contract ownCode ⟨chain.state, ∅, ∅, ∅, ∅⟩ := by
    rintro C ⟨hH, stored, unique, size, real, own⟩
    refine ⟨(chain.account contract).codeHash, ⟨hH, unique, size, real, own⟩, rfl, ?_⟩
    unfold Held
    rw [getCode_start hH]
    exact stored
  have now := chain_knows run forks user knows
  obtain ⟨-, -, hashes, output, roots, known, hbody, hroots, checks, -⟩ :=
    stateTransition_eq_ok accepted
  obtain ⟨-, body, hBody, told⟩ := body_told cancun hbody user now
  refine ⟨hashes, output, known, hbody, ?_, body, hBody, fun i receipt log at_ mem who => ?_⟩
  · rw [outputRoots_receipts hroots, outputChecks_receipts checks]
  · obtain ⟨tx, earlier, included, out, there, visits, hIn, hOut, mem', wrote⟩ :=
      told i receipt log at_ mem who
    refine ⟨tx, earlier, included, out, there, visits, hIn, hOut, mem', ?_⟩
    have turn : ∀ {Meter : Type} [GasMeter Meter] {frame : Evm fork Meter}, ¬writes log frame →
        ¬(Writes frame log ∧ ∀ C, ownCode C → frame.code = C) :=
      fun no yes => no ⟨yes.1.1.trans who, yes.1.2.1, yes.1.2.2, yes.2⟩
    rcases wrote with ⟨early, bad⟩ | ⟨late, bad⟩
    · exact .inl ⟨early, fun all => bad fun run one hf r hr => turn (all run one hf r hr)⟩
    · exact .inr ⟨late, fun all => bad fun run one hf r hr => turn (all run one hf r hr)⟩


end EthLib.Execution.Blocks
