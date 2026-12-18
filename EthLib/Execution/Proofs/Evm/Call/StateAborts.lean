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

/-! ## A run of a frame -/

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

/-- A run of a frame whose nonces fit fails only with an error of the state. -/
private theorem runFrame_state [LawfulGasMeter Meter] {bound : Nat}
    -- The runner of the messages that the frame sends.
    {runChild : MessageRunner fork Meter bound}
    -- From such a state, each message that the runner runs must fail only with a state error.
    (never : ∀ caller message lt e, caller.state.NoncesFit →
      -- This needs the same of the environment of each message.
      WordsFit message.blockEnv message.txEnv →
      -- For a creation, this is needed only when its address starts with a nonce of at most 1.
      (message.target = none → (caller.state.getAccount message.currentTarget).nonce ≤ 1) →
      runChild caller message lt = .error e → ∃ error, e = .state error)
    -- Each message that the runner completes must keep every nonce within the bound.
    (keeps : ∀ caller message lt ended, runChild caller message lt = .ok ended →
      caller.state.NoncesFit →
      -- For a creation, this is needed only when its address starts with a nonce of at most 1.
      (message.target = none → (caller.state.getAccount message.currentTarget).nonce ≤ 1) →
      ended.val.state.NoncesFit)
    -- The frame, whose gas is within the bound of the runner.
    {evm : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    -- Every nonce of the state of the frame is at most `2^64 - 1`.
    (hfit : evm.state.NoncesFit)
    -- The numbers that the environment of the frame pushes as words are below `2^256`.
    (hwords : WordsFit evm.message.blockEnv evm.message.txEnv)
    -- The error of the run.
    (e : EvmError)
    -- The run of the frame fails with that error.
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .error e) :
    -- The error is an error of the state.
    ∃ error, e = .state error := by
  revert hfit hwords h
  refine runFrame_induct
    (motive := fun evm _ r => evm.state.NoncesFit →
      WordsFit evm.message.blockEnv evm.message.txEnv → r = .error e → ∃ error, e = .state error)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i hfit hwords h)
  case case1 hstep aborts =>
    cases h
    exact (fine_step hfit hwords _ hstep).state aborts
  case case3 hstep _ ih =>
    -- A step to the next frame keeps the message, so it keeps the environment.
    refine ih (step_noncesFit hstep hfit) ?_ h
    rw [(StepRules.step_keepsMessageCode hstep).1]
    exact hwords
  case case4 hstep _ _ ran =>
    cases h
    -- A message and every message that it sends share one environment.
    --
    -- So the message that the step sends has the environment of the frame, and a bound on it.
    obtain ⟨hblock, htx⟩ := env_of_step_eq_child hstep
    exact never _ _ _ _ ((step_noncesFit hstep).1 hfit) (hblock ▸ htx ▸ hwords)
      (step_eq_child_create_nonce_le hstep) ran
  case case5 hstep _ _ _ _ _ resumed aborts =>
    cases h
    exact (fine_resume hstep _ resumed).state aborts
  case case7 hstep _ _ _ ran _ resumed _ ih =>
    -- The frame that resumes has the message of the caller, which is the message of the frame.
    have context := sameContext_of_step_eq_child hstep resumed
    refine ih ?_ ?_ h
    · rw [context.state, state_incorporateChild]
      exact keeps _ _ _ _ ran ((step_noncesFit hstep).1 hfit)
        (step_eq_child_create_nonce_le hstep)
    · obtain ⟨kept, -⟩ := (StepRules.step_keepsMessageCode hstep).1
      rw [context.message, message_incorporateChild, kept]
      exact hwords
  all_goals cases h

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

/-- Every call and creation from a state whose nonces fit fails only with an error of the state.

The proof is by strong induction on the gas of the message, for calls and creations together. -/
private theorem processMessage_state_of_gas [LawfulGasMeter Meter]
    -- The gas of the message.
    (n : Nat) :
    -- A call with gas `n` from a state whose nonces are at most `2^64 - 1` is considered.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n → state.NoncesFit →
      -- The numbers that the environment of the message pushes as words are below `2^256`.
      WordsFit message.blockEnv message.txEnv →
      -- If the call fails, its error is an error of the state.
      ∀ e, processMessage fork message state substate meter held = .error e →
        ∃ error, e = .state error) ∧
    -- A creation with gas `n` from a state whose nonces are at most `2^64 - 1` is considered.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n → state.NoncesFit →
      -- The numbers that the environment of the message pushes as words are below `2^256`.
      WordsFit message.blockEnv message.txEnv →
      -- The address of the creation has a nonce less than `2^64 - 1`.
      (state.getAccount message.currentTarget).nonce < MAX_NONCE →
      -- If the creation fails, its error is an error of the state.
      ∀ e, processCreateMessage fork message state substate meter held = .error e →
        ∃ error, e = .state error) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    -- Each message that the frame sends has less gas, so it fails only so and keeps the bound.
    have never : ∀ (caller : Evm fork Meter) (child : Message fork), child.gas < n →
        caller.state.NoncesFit → WordsFit child.blockEnv child.txEnv →
        (child.target = none → (caller.state.getAccount child.currentTarget).nonce ≤ 1) →
        ∀ e, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) = .error e → ∃ error, e = .state error := by
      intro caller child lt hfit hwords hnonce e h
      split at h
      · exact (ih child.gas lt).1 child _ _ _ _ rfl hfit hwords e h
      · rename_i hnone
        exact (ih child.gas lt).2 child _ _ _ _ rfl hfit hwords
          (Nat.lt_of_le_of_lt (hnonce hnone) (by decide)) e h
    -- EIP-2681 bounds every nonce by `2^64 - 1`, and every call keeps that bound.
    --
    -- So does every creation whose address starts with a nonce below `2^64 - 1`.
    have keeps : ∀ (caller : Evm fork Meter) (child : Message fork) ended, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) = .ok ended → caller.state.NoncesFit →
        (child.target = none → (caller.state.getAccount child.currentTarget).nonce ≤ 1) →
        ended.val.state.NoncesFit := by
      intro caller child ended h hfit hnonce
      split at h
      · exact noncesFit_processMessage hfit h
      · rename_i hnone
        exact noncesFit_processCreateMessage hfit
          (Nat.lt_of_le_of_lt (hnonce hnone) (by decide)) h
    have call : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
        (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
        state.NoncesFit → WordsFit message.blockEnv message.txEnv →
        ∀ e, processMessage fork message state substate meter held = .error e →
        ∃ error, e = .state error := by
      intro message state substate meter held hn hfit hwords e h
      have start : (startState fork message state).NoncesFit := noncesFit_startState hfit
      rw [processMessage_unfold] at h
      simp only [Except.map] at h
      split at h
      · rename_i hdo
        cases h
        -- The frame starts from a state whose nonces fit, so its run fails only so.
        have ran : ∀ {entry : TransactionState}, entry.NoncesFit → ∀ {e} {substate' : Substate}
            (h : runFrame (step fork) (step_decreases fork) message.gas
              (fun caller child _ => match child.target with
                | some _ => processMessage fork child caller.state caller.substate.child
                | none => processCreateMessage fork child caller.state caller.substate.child)
              (startFrame message entry substate' meter) held = .error e),
            ∃ error, e = .state error := fun entered _ _ hrun =>
          runFrame_state (fun caller child lt e hfit hwords hnonce =>
              never caller child (hn ▸ lt) hfit hwords hnonce e)
            (fun caller child _ ended ran => keeps caller child ended ran) entered hwords _ hrun
        split at hdo
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · exact mapError_state_eq_error hm
          have entered := noncesFit_moveEther (Base.mapError_ok_iff.mp hentry) start
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨_, se, -, rfl⟩ := runPrecompile_eq_error_code hrun
               exact ⟨se, rfl⟩)
            | (rename_i hrun; cases hdo; exact ran entered hrun)
        · rcases Base.bind_eq_error hdo with hm | ⟨entry, hentry, hdo⟩
          · cases hm
          cases hentry
          repeat' split at hdo
          all_goals first
            | (cases hdo; done)
            | (rename_i hrun; cases hdo
               obtain ⟨_, se, -, rfl⟩ := runPrecompile_eq_error_code hrun
               exact ⟨se, rfl⟩)
            | (rename_i hrun; cases hdo; exact ran start hrun)
      · cases h
    refine ⟨call, fun message state substate meter held hn hfit hwords htarget e h => ?_⟩
    obtain ⟨prepared, hprep, hm⟩ := processCreateMessage_eq_error_iff.mp h
    have marked : ((state.destroyStorage message.currentTarget).markAccountCreated
        message.currentTarget).NoncesFit :=
      NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) hfit
    have ready : prepared.NoncesFit := by
      rcases prepareCreation_eq_ok hprep with ⟨-, hinc⟩ | ⟨-, rfl⟩
      · exact noncesFit_incrementNonce marked (Nat.ne_of_lt htarget) hinc
      · exact marked
    exact call message prepared substate meter held hn ready hwords e hm

/-- A call from a state whose nonces fit fails only with an error of the state.

The numbers that its environment pushes as words must fit them. -/
theorem processMessage_eq_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {e : EvmError} (hfit : state.NoncesFit)
    (hwords : WordsFit message.blockEnv message.txEnv)
    (h : processMessage fork message state substate meter held = .error e) :
    ∃ error, e = .state error :=
  (processMessage_state_of_gas message.gas).1 message state substate meter held rfl hfit hwords e h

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
  (processMessage_state_of_gas message.gas).2 message state substate meter held rfl hfit hwords
    htarget e h

end EthLib.Execution.Evm
