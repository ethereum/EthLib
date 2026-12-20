module

public import EthLib.Base.Proofs.ErrorsMeet
public import EthLib.Execution.Proofs.Evm.Call.NoncesFit
public import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.Call.ContractAddress
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: a call or a creation aborts only with an error of the state

Five kinds of error abort a run: an error of the state, an encoding, an opcode, a fork, a word.

The last is a value of the environment that no word can hold.

No step fails for a fork whose rules are not yet specified.

So a run from a state whose nonces fit aborts only with an error of the state.

The numbers that its environment pushes as words must fit them.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ErrorsMeet Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The numbers that the EVM pushes as words -/

/-- The numbers of a block that an instruction pushes as words are below `2^256`.

They are the number, the gas limit, the difficulty, the base fee and the blob base fee. -/
def BlockEnvironment.WordsFit (env : BlockEnvironment fork) : Prop :=
  env.number < 2 ^ 256 ∧ env.gasLimit < 2 ^ 256 ∧ env.difficulty < 2 ^ 256 ∧
    (∀ h, env.baseFeePerGas h < 2 ^ 256) ∧ ∀ h, env.blobBaseFee h < 2 ^ 256

/-- The numbers of a block and a transaction that an instruction pushes as words fit them.

Those of the transaction are its gas price. -/
def WordsFit (block : BlockEnvironment fork) (tx : TransactionEnvironment fork) : Prop :=
  block.WordsFit ∧ tx.gasPrice < 2 ^ 256

/-! ## Results that abort only with an error of the state -/

/-- The error is no unspecified opcode, no failure of encoding, no unspecified fork, no word.

Nor is it an unknown block hash.

An error of a word is a number of the environment of `2^256` or more. -/
private def Harmless : EvmError → Prop
  | .unspecifiedOpcode _ | .encoding _ | .forkNotYetSpecified _ | .wordOverflow _
  | .unknownBlockHash _ => False
  | _ => True

/-- A harmless error that aborts is an error of the state. -/
private theorem Harmless.state {e : EvmError} (h : Harmless e) (aborts : e.aborts = true) :
    ∃ error, e = .state error := by
  cases e <;> first | exact ⟨_, rfl⟩ | exact h.elim | cases aborts

/-- The result fails only with a harmless error. -/
private abbrev Fine {α : Type} (r : Except EvmError α) : Prop :=
  ErrorsMeet Harmless r

/-- Every failure of the state, as an error of the frame, is fine. -/
private theorem Fine.mapError_state {α : Type} (x : Except State.StateError α) :
    Fine (x.mapError EvmError.state) :=
  ErrorsMeet.mapError fun _ _ => trivial

/-- A result whose errors halt only one frame is fine. -/
private theorem Fine.of_noAbort {α : Type} {r : Except EvmError α}
    (h : Base.ErrorsMeet (·.aborts = false) r) : Fine r := by
  intro e he
  have ha := h e he
  cases e <;> first | trivial | cases ha

/-- The rest of an instruction that keeps its reads is fine when the rest is. -/
private theorem Fine.keepReads {α : Type} {evm : Evm fork Meter} {halted : Evm fork Meter → α}
    {rest : Except EvmError α} (h : Fine rest) : Fine (keepReads evm halted rest) := by
  intro e he
  unfold Evm.keepReads at he
  split at he
  · split at he
    · cases he
      exact h _ rfl
    · cases he
  · cases he

omit [GasMeter Meter] in
/-- A value that a frame transaction may lack is fine: its error halts the frame. -/
private theorem fine_available {α : Type} (o : Option α) : Fine (available o) := by
  intro e he
  cases o <;> simp only [available, reduceCtorEq, Except.error.injEq] at he
  subst he
  trivial

/-- Walk a sequence of fine parts. -/
local macro "fine" : tactic =>
  `(tactic| repeat' (first
    | exact ErrorsMeet.ok _
    | exact ErrorsMeet.pure _
    | exact Fine.of_noAbort (errorsMeet_popWord _)
    | exact Fine.of_noAbort (errorsMeet_pushWord _ _)
    | exact Fine.of_noAbort (errorsMeet_chargeGas _ _)
    | exact Fine.of_noAbort (errorsMeet_chargeStateGas _ _)
    | exact Fine.of_noAbort (errorsMeet_chargeGasAndMemory _ _ _)
    | exact Fine.of_noAbort (errorsMeet_checkGas _ _)
    | exact fine_available _
    | exact Fine.mapError_state _
    | exact ErrorsMeet.throw trivial
    | exact ErrorsMeet.error trivial
    | refine ErrorsMeet.bind ?_ fun _ _ => ?_
    | refine ErrorsMeet.map _ ?_
    | refine Fine.keepReads ?_
    | split))

/-! ## The instructions that send no message -/

/-- Each instruction of the environment is fine when the numbers it pushes fit a word. -/
private theorem fine_environmentStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some run) {evm : Evm fork Meter}
    (hwords : WordsFit evm.message.blockEnv evm.message.txEnv) : Fine (run evm) := by
  obtain ⟨⟨hnumber, hlimit, hdifficulty, hbase, hblob⟩, hprice⟩ := hwords
  cases op <;> simp only [environmentStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  -- Each number that an instruction reads fits a word, so it reads it as a word.
  all_goals first
    | cases hstep
    | (simp only [blockhashStep, blobhashStep, readNumber, readFrame, hnumber, hlimit,
        hdifficulty, hbase, hblob, hprice, ↓reduceIte]; fine)

/-- Each instruction that reads another account is fine. -/
private theorem fine_accountStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some run) (evm : Evm fork Meter) : Fine (run evm) := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | (simp only [balanceStep, extcodehashStep, extcodesizeStep, extcodecopyStep,
        TransactionState.getAccountCode,
        readFrame]; fine)

/-- Each instruction of storage is fine. -/
private theorem fine_storageStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some run) (evm : Evm fork Meter) : Fine (run evm) := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep <;> simp only [sloadStep, sstoreStep] <;> fine

/-- SELFDESTRUCT is fine. -/
private theorem fine_selfdestructOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some run) (evm : Evm fork Meter) : Fine (run evm) := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  simp only [selfdestructStep, finishSelfdestruct]
  fine

/-- SETSELFDELEGATE is fine. -/
private theorem fine_setselfdelegateOpStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setselfdelegateOpStep fork op = some run) (evm : Evm fork Meter) : Fine (run evm) := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  unfold setselfdelegateStep
  split
  · exact ErrorsMeet.throw trivial
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_popWord _)) fun _ _ => ?_
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_chargeGas _ _)) fun _ _ => ?_
  refine ErrorsMeet.bind (Fine.mapError_state _) fun _ _ => ?_
  split
  · exact ErrorsMeet.throw trivial
  split
  · exact ErrorsMeet.throw trivial
  · exact ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_chargeGas _ _)) fun _ _ =>
      ErrorsMeet.pure _

/-- Each instruction of a frame transaction is fine. -/
private theorem fine_frameStep [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) (evm : Evm fork Meter) : Fine (run evm) := by
  unfold frameStep at hstep
  split at hstep
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq] at hstep <;>
      subst hstep <;>
      simp only [approveStep, txparamStep, framedataloadStep, frameCopy, frameparamStep,
        hasclaimStep] <;>
      fine
  · cases hstep

/-- An instruction that gives the next frame is fine when the numbers it pushes fit a word. -/
private theorem fine_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) (evm : Evm fork Meter)
    (hwords : WordsFit evm.message.blockEnv evm.message.txEnv) : Fine (run evm) :=
  errorsMeet_instruction (fun e h => by cases e <;> first | trivial | cases h) hrun
    -- An instruction of the environment aborts on a number that no word holds.
    (fine_environmentStep · hwords)
    (fine_accountStep · evm) (fine_storageStep · evm) (fine_selfdestructOpStep · evm)
    (fine_frameStep · evm) (fine_setselfdelegateOpStep · evm)

/-! ## The calls and the creations -/

/-- A step of a call instruction is fine. -/
private theorem fine_callStep [LawfulGasMeter Meter] {kind : CallKind} (evm : Evm fork Meter) :
    Fine (callStep kind evm) := by
  simp only [callStep_eq, popCallOperands, popCallValue, accessDelegation,
    bindDelegation, TransactionState.getAccountCode, payCall_eq, finishCall, finishCallUsing,
    genericCall, skipCall]
  fine

/-- The launch of a creation from a frame whose nonces fit is fine.

The nonce of the sender is below `2^256`, so its address encodes. -/
private theorem fine_launchCreate [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {value : Base.U256} {initCode : ByteArray} {salt : Option Base.U256}
    (hfit : evm.state.NoncesFit) : Fine (launchCreate evm value initCode salt) := by
  have read := stepRules_noncesFit.static
    (staticStep_recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) hfit
  unfold launchCreate launchCreateUsing
  dsimp only
  split
  · fine
  refine ErrorsMeet.bind ?_ fun _ _ => ?_
  -- Only CREATE encodes, to find the address of its new account from the sender and its nonce.
  · unfold creationAddress
    split
    · exact ErrorsMeet.ok _
    -- That encoding succeeds for every nonce below `2^256`.
    · obtain ⟨address, ha⟩ := createAddress_ok evm.message.currentTarget
        (Nat.lt_of_le_of_lt (read evm.message.currentTarget) (by decide))
      rw [ha]
      exact ErrorsMeet.ok _
  · fine

/-- A step of CREATE or CREATE2 from a frame whose nonces fit is fine. -/
private theorem fine_createStep [LawfulGasMeter Meter] {create2 : Bool} {evm : Evm fork Meter}
    (hfit : evm.state.NoncesFit) : Fine (createStep create2 evm) := by
  unfold createStep createStepUsing
  dsimp only
  split
  · exact ErrorsMeet.bind (ErrorsMeet.throw trivial) fun _ h => by cases h
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e1⟩ h1 => ?_
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e2⟩ h2 => ?_
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_popWord _)) fun ⟨_, e3⟩ h3 => ?_
  refine ErrorsMeet.bind (by unfold popSalt; fine) fun ⟨_, e4⟩ h4 => ?_
  refine ErrorsMeet.bind (Fine.of_noAbort (errorsMeet_chargeGasAndMemory _ _ _))
    fun e5 h5 => ?_
  dsimp only at h2 h3 h4 h5
  have salted : SameContext e3 e4 := by
    unfold popSalt at h4
    split at h4
    · obtain ⟨⟨_, _⟩, hp, h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      exact popWord_sameContext hp
    · cases h4
      exact ⟨rfl, rfl, rfl, rfl⟩
  have fit : e5.state.NoncesFit := by
    have same : e5.state = evm.state := (chargeGasAndMemory_sameContext h5).state.trans
      (salted.state.trans ((popWord_sameContext h3).state.trans
        ((popWord_sameContext h2).state.trans (popWord_sameContext h1).state)))
    exact same ▸ hfit
  unfold genericCreateUsing
  split
  · exact ErrorsMeet.error trivial
  split
  · exact ErrorsMeet.error trivial
  exact fine_launchCreate fit

/-- An instruction that may send a message, from a frame whose nonces fit, is fine. -/
private theorem fine_messageInstruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hrun : messageInstruction fork op = some run) {evm : Evm fork Meter}
    (hfit : evm.state.NoncesFit) : Fine (run evm) := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact fine_callStep evm
  · exact fine_createStep hfit

/-- A step from a frame whose nonces fit is fine when the numbers it pushes fit a word. -/
private theorem fine_step [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (hfit : evm.state.NoncesFit) (hwords : WordsFit evm.message.blockEnv evm.message.txEnv) :
    Fine (step fork evm) :=
  errorsMeet_step (fun _ => trivial) (fun _ => trivial)
    (fine_instruction · evm hwords) (fine_messageInstruction · hfit)

/-- A step from a frame whose nonces fit aborts only with an error of the state.

The numbers that its environment pushes as words must fit them. -/
theorem step_aborts_state [LawfulGasMeter Meter] {evm : Evm fork Meter} {e : EvmError}
    (hfit : evm.state.NoncesFit) (hwords : WordsFit evm.message.blockEnv evm.message.txEnv)
    (h : step fork evm = .error e) (aborts : e.aborts = true) :
    ∃ error, e = .state error :=
  (fine_step hfit hwords e h).state aborts

/-! ## The resume of a caller -/

/-- The resume of a caller after a message it sent is fine. -/
private theorem fine_resume [LawfulGasMeter Meter] {evm caller child : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) : Fine (resume child) := by
  rcases step_eq_child_resume h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp only [resumeCall]
    fine
  · simp only [resumeCreate]
    fine

/-- Every successful step keeps every nonce within the bound, APPROVE included. -/
private theorem step_noncesFit {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b : Evm fork Meter => a.state.NoncesFit → b.state.NoncesFit)
      (fun caller _ child => caller.state.NoncesFit → child.state.NoncesFit) evm :=
  stepRules_noncesFit.step_of_approve (fun _ ha => noncesFit_approveStep ha) h

/-! ## The calls and the creations of a run -/

/-- A failure of the state, as an error of the frame, is an error of the state. -/
theorem mapError_state_eq_error {α : Type} {x : Except State.StateError α}
    {e : EvmError} (h : x.mapError EvmError.state = .error e) : ∃ error, e = .state error := by
  cases hx : x with
  | error e' => rw [hx] at h; cases h; exact ⟨_, rfl⟩
  | ok a => rw [hx] at h; cases h

/-- The state that a message starts its frame from keeps every nonce within the bound. -/
private theorem noncesFit_startState {message : Message fork} {state : TransactionState}
    (hfit : state.NoncesFit) : (startState fork message state).NoncesFit := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · intro other
    by_cases hne : other = message.currentTarget
    · subst hne
      rw [TransactionState.getAccount_touchAccount_self]
      exact hfit _
    · rw [TransactionState.getAccount_touchAccount hne]
      exact hfit _
  · exact hfit

/-- A move of ether keeps every nonce within the bound. -/
private theorem noncesFit_moveEther {tx tx' : TransactionState} {sender recipient : Base.Address}
    {amount : Base.U256} (h : tx.moveEther fork sender recipient amount = .ok tx')
    (hfit : tx.NoncesFit) : tx'.NoncesFit :=
  fun address => (TransactionState.moveEther_nonce_codeHash h address).1 ▸ hfit address

/-- The rules for every failure of a call or creation to be an error of the state. -/
private theorem stateAbortRules [LawfulGasMeter Meter] :
    -- Each failure of a call or creation is an error of the state.
    MessageErrorRules fork Meter (fun e => ∃ error, e = .state error)
      -- The nonces of the state fit, and the environment fits words.
      (fun message state => state.NoncesFit ∧ WordsFit message.blockEnv message.txEnv)
      -- That, and the address of a creation has a nonce below the bound.
      (fun message state => state.NoncesFit ∧ WordsFit message.blockEnv message.txEnv ∧
        (state.getAccount message.currentTarget).nonce < MAX_NONCE)
      -- The nonces of the state of a frame fit, and its environment fits words.
      (fun evm : Evm fork Meter =>
        evm.state.NoncesFit ∧ WordsFit evm.message.blockEnv evm.message.txEnv) where
  prepare {message state _} hk hprep := by
    obtain ⟨hfit, hwords, htarget⟩ := hk
    have marked : ((state.destroyStorage message.currentTarget).markAccountCreated
        message.currentTarget).NoncesFit :=
      NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) hfit
    refine ⟨?_, hwords⟩
    rcases prepareCreation_eq_ok hprep with ⟨-, hinc⟩ | ⟨-, rfl⟩
    · exact noncesFit_incrementNonce marked (Nat.ne_of_lt htarget) hinc
    · exact marked
  transfer _ _ _ _ := ⟨_, rfl⟩
  enter _ hk hentered := by
    obtain ⟨hfit, hwords⟩ := hk
    rcases hentered with ⟨-, rfl, -⟩ | ⟨-, hentry, -⟩
    · exact ⟨noncesFit_startState hfit, hwords⟩
    · exact ⟨noncesFit_moveEther hentry (noncesFit_startState hfit), hwords⟩
  stepAbort inv hs aborts := (fine_step inv.1 inv.2 _ hs).state aborts
  -- A precompile fails only for a missing code.
  precompile _ h := by
    obtain ⟨_, rfl⟩ := runPrecompile_eq_error_missingCode h
    exact ⟨_, rfl⟩
  next inv hs := by
    refine ⟨step_noncesFit hs inv.1, ?_⟩
    rw [(StepRules.step_keepsMessageCode hs).1]
    exact inv.2
  send inv hs := by
    obtain ⟨hblock, htx⟩ := env_of_step_eq_child hs
    split
    · exact ⟨(step_noncesFit hs).1 inv.1, hblock ▸ htx ▸ inv.2⟩
    · rename_i hnone
      exact ⟨(step_noncesFit hs).1 inv.1, hblock ▸ htx ▸ inv.2,
        Nat.lt_of_le_of_lt (step_eq_child_create_nonce_le hs hnone) (by decide)⟩
  resumeAbort inv hs hr aborts := (fine_resume hs _ hr).state aborts
  resumeOk inv hs hc hr := by
    have context := sameContext_of_step_eq_child hs hr
    refine ⟨?_, ?_⟩
    · rw [context.state, state_incorporateChild]
      simp only [processRunner] at hc
      split at hc
      · exact noncesFit_processMessage ((step_noncesFit hs).1 inv.1) hc
      · rename_i hnone
        exact noncesFit_processCreateMessage ((step_noncesFit hs).1 inv.1)
          (Nat.lt_of_le_of_lt (step_eq_child_create_nonce_le hs hnone) (by decide)) hc
    · obtain ⟨kept, -⟩ := (StepRules.step_keepsMessageCode hs).1
      rw [context.message, message_incorporateChild, kept]
      exact inv.2

/-- A call from a state whose nonces fit fails only with an error of the state.

The numbers that its environment pushes as words must fit them. -/
theorem processMessage_eq_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {e : EvmError} (hfit : state.NoncesFit)
    (hwords : WordsFit message.blockEnv message.txEnv)
    (h : processMessage fork message state substate meter held = .error e) :
    ∃ error, e = .state error :=
  (stateAbortRules.errorsMeet message state substate meter held).1 ⟨hfit, hwords⟩ e h

/-- A creation from a state whose nonces fit fails only with an error of the state.

Its address must start with a nonce below `2^64 - 1`.

The numbers that its environment pushes as words must fit them. -/
theorem processCreateMessage_eq_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {e : EvmError} (hfit : state.NoncesFit)
    (hwords : WordsFit message.blockEnv message.txEnv)
    (htarget : (state.getAccount message.currentTarget).nonce < MAX_NONCE)
    (h : processCreateMessage fork message state substate meter held = .error e) :
    ∃ error, e = .state error :=
  (stateAbortRules.errorsMeet message state substate meter held).2 ⟨hfit, hwords, htarget⟩ e h

end EthLib.Execution.Evm
