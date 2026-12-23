module

public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Evm.Call.Observe

/-!
# Proofs: no step reads the reservoir of the message it runs

A run from a given meter does not read the reservoir of its message.

Two runs from the same meter, of messages that differ only there, end alike up to that reservoir.

Source: [EIP-8037][eip8037], whose reservoir of state gas passes from frame to frame in full.

A message here only seeds the meter of its frame.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The frame with `reservoir` as the reservoir of its message. -/
def Evm.withMessageReservoir (reservoir : Nat) (evm : Evm fork Meter) : Evm fork Meter :=
  { evm with message := { evm.message with reservoir } }

/-! ## The parts of a step keep the reservoir of the message -/

section Parts

variable (reservoir : Nat)

omit [GasMeter Meter] in
/-- A pop keeps the reservoir of the message. -/
private theorem popWord_reservoir (evm : Evm fork Meter) :
    popWord (evm.withMessageReservoir reservoir) =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$> popWord evm := by
  simp only [popWord, Evm.withMessageReservoir]
  cases evm.stack.pop <;> rfl

omit [GasMeter Meter] in
/-- A push keeps the reservoir of the message. -/
private theorem pushWord_reservoir (evm : Evm fork Meter) (x : U256) :
    pushWord (evm.withMessageReservoir reservoir) x =
      (·.withMessageReservoir reservoir) <$> pushWord evm x := by
  simp only [pushWord, Evm.withMessageReservoir]
  cases evm.stack.push x <;> rfl

/-- A charge keeps the reservoir of the message. -/
private theorem chargeGas_reservoir (evm : Evm fork Meter) (amount : Nat) :
    chargeGas (evm.withMessageReservoir reservoir) amount =
      (·.withMessageReservoir reservoir) <$> chargeGas evm amount := by
  simp only [chargeGas, Evm.withMessageReservoir]
  cases GasMeter.charge evm.gas amount <;> rfl

/-- A charge of state gas keeps the reservoir of the message. -/
private theorem chargeStateGas_reservoir (evm : Evm fork Meter) (amount : Nat) :
    chargeStateGas (evm.withMessageReservoir reservoir) amount =
      (·.withMessageReservoir reservoir) <$> chargeStateGas evm amount := by
  simp only [chargeStateGas, Evm.withMessageReservoir]
  cases GasMeter.chargeState evm.gas amount <;> rfl

/-- A charge with memory keeps the reservoir of the message. -/
private theorem chargeGasAndMemory_reservoir (evm : Evm fork Meter) (cost : Nat)
    (ranges : List (U256 × U256)) :
    chargeGasAndMemory (evm.withMessageReservoir reservoir) cost ranges =
      (·.withMessageReservoir reservoir) <$> chargeGasAndMemory evm cost ranges := by
  simp only [chargeGasAndMemory, chargeGas_reservoir, bind_map_left, map_bind, map_pure]
  rfl

omit [GasMeter Meter] in
/-- The pops of the topics keep the reservoir of the message. -/
private theorem popTopics_reservoir (evm : Evm fork Meter) (n : Nat) :
    popTopics (evm.withMessageReservoir reservoir) n =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$> popTopics evm n := by
  induction n generalizing evm with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_reservoir, bind_map_left, map_bind, map_pure, ih]

omit [GasMeter Meter] in
/-- An access to an address keeps the reservoir of the message. -/
private theorem accessAddress_reservoir (evm : Evm fork Meter) (address : Address) :
    accessAddress (evm.withMessageReservoir reservoir) address =
      ((accessAddress evm address).1,
        (accessAddress evm address).2.withMessageReservoir reservoir) := by
  unfold accessAddress
  split <;> rfl

omit [GasMeter Meter] in
/-- An access to a slot keeps the reservoir of the message. -/
private theorem accessStorageKey_reservoir (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) :
    accessStorageKey (evm.withMessageReservoir reservoir) address key =
      ((accessStorageKey evm address key).1,
        (accessStorageKey evm address key).2.withMessageReservoir reservoir) := by
  unfold accessStorageKey
  split <;> rfl

omit [GasMeter Meter] in
/-- The record of a read of an account keeps the reservoir of the message. -/
private theorem recordAccountRead_reservoir (evm : Evm fork Meter) (address : Address) :
    recordAccountRead (evm.withMessageReservoir reservoir) address =
      (recordAccountRead evm address).withMessageReservoir reservoir := rfl

omit [GasMeter Meter] in
/-- The record of a read of a slot keeps the reservoir of the message. -/
private theorem recordStorageRead_reservoir (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) :
    recordStorageRead (evm.withMessageReservoir reservoir) address key =
      (recordStorageRead evm address key).withMessageReservoir reservoir := rfl

/-- A refill of state gas keeps the reservoir of the message. -/
private theorem refillStateGas_reservoir (evm : Evm fork Meter) (amount : Nat) :
    refillStateGas (evm.withMessageReservoir reservoir) amount =
      (refillStateGas evm amount).withMessageReservoir reservoir := rfl

/-- A refill of state gas for a slot keeps the reservoir of the message. -/
private theorem refillSlotStateGas_reservoir (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) (amount : Nat) :
    refillSlotStateGas (evm.withMessageReservoir reservoir) address key amount =
      (refillSlotStateGas evm address key amount).withMessageReservoir reservoir := by
  have frame : (evm.withMessageReservoir reservoir).message.txEnv.frame =
      evm.message.txEnv.frame := rfl
  unfold refillSlotStateGas
  simp only [frame]
  cases evm.message.txEnv.frame <;> rfl

/-- A charge of state gas for a slot keeps the reservoir of the message. -/
private theorem chargeSlotStateGas_reservoir (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) (amount : Nat) :
    chargeSlotStateGas (evm.withMessageReservoir reservoir) address key amount =
      (·.withMessageReservoir reservoir) <$> chargeSlotStateGas evm address key amount := by
  unfold chargeSlotStateGas
  simp only [chargeStateGas_reservoir, bind_map_left, map_bind]
  refine bind_congr fun e => ?_
  have frame : (e.withMessageReservoir reservoir).message.txEnv.frame = e.message.txEnv.frame :=
    rfl
  simp only [frame]
  cases e.message.txEnv.frame with
  | none => rfl
  | some => by_cases zero : amount = 0 <;> simp only [zero, ↓reduceIte] <;> rfl

omit [GasMeter Meter] in
/-- A move of the program counter keeps the reservoir of the message. -/
private theorem advance_reservoir (evm : Evm fork Meter) (n : Nat) :
    advance (evm.withMessageReservoir reservoir) n =
      (advance evm n).withMessageReservoir reservoir := rfl

/-- An exceptional halt keeps the reservoir of the message. -/
private theorem exceptionalHalt_reservoir (evm : Evm fork Meter) (e : EvmError) :
    exceptionalHalt (evm.withMessageReservoir reservoir) e =
      (exceptionalHalt evm e).withMessageReservoir reservoir := rfl

omit [GasMeter Meter] in
/-- Each part of the frame but its message stays as it was. -/
private theorem reservoir_proj (evm : Evm fork Meter) :
    -- The program counter stays.
    (evm.withMessageReservoir reservoir).pc = evm.pc ∧
    -- The stack stays.
    (evm.withMessageReservoir reservoir).stack = evm.stack ∧
    -- The memory stays.
    (evm.withMessageReservoir reservoir).memory = evm.memory ∧
    -- The code stays.
    (evm.withMessageReservoir reservoir).code = evm.code ∧
    -- The valid jump destinations stay.
    (evm.withMessageReservoir reservoir).validJumpDestinations = evm.validJumpDestinations ∧
    -- The gas meter stays.
    (evm.withMessageReservoir reservoir).gas = evm.gas ∧
    -- The running flag stays.
    (evm.withMessageReservoir reservoir).running = evm.running ∧
    -- The output stays.
    (evm.withMessageReservoir reservoir).output = evm.output ∧
    -- The return data stays.
    (evm.withMessageReservoir reservoir).returnData = evm.returnData ∧
    -- The transaction state stays.
    (evm.withMessageReservoir reservoir).state = evm.state ∧
    -- The substate stays.
    (evm.withMessageReservoir reservoir).substate = evm.substate ∧
    -- The error stays.
    (evm.withMessageReservoir reservoir).error = evm.error :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- Each part of the message but its reservoir stays as it was. -/
private theorem reservoir_message_proj (evm : Evm fork Meter) :
    -- The block stays.
    (evm.withMessageReservoir reservoir).message.blockEnv = evm.message.blockEnv ∧
    -- The transaction stays.
    (evm.withMessageReservoir reservoir).message.txEnv = evm.message.txEnv ∧
    -- The sender stays.
    (evm.withMessageReservoir reservoir).message.caller = evm.message.caller ∧
    -- The recipient stays.
    (evm.withMessageReservoir reservoir).message.target = evm.message.target ∧
    -- The current account stays.
    (evm.withMessageReservoir reservoir).message.currentTarget = evm.message.currentTarget ∧
    -- The gas stays.
    (evm.withMessageReservoir reservoir).message.gas = evm.message.gas ∧
    -- The value stays.
    (evm.withMessageReservoir reservoir).message.value = evm.message.value ∧
    -- The data stays.
    (evm.withMessageReservoir reservoir).message.calldata = evm.message.calldata ∧
    -- The code address stays.
    (evm.withMessageReservoir reservoir).message.codeAddress = evm.message.codeAddress ∧
    -- The code stays.
    (evm.withMessageReservoir reservoir).message.code = evm.message.code ∧
    -- The depth stays.
    (evm.withMessageReservoir reservoir).message.depth = evm.message.depth ∧
    -- Whether the value moves stays.
    (evm.withMessageReservoir reservoir).message.shouldTransferValue =
      evm.message.shouldTransferValue ∧
    -- Whether the frame is static stays.
    (evm.withMessageReservoir reservoir).message.isStatic = evm.message.isStatic ∧
    -- Whether precompiles are disabled stays.
    (evm.withMessageReservoir reservoir).message.disablePrecompiles =
      evm.message.disablePrecompiles ∧
    -- Whether the message is of CALLCODE stays.
    (evm.withMessageReservoir reservoir).message.isCallCode = evm.message.isCallCode ∧
    -- Whether the message runs in a creation stays.
    (evm.withMessageReservoir reservoir).message.creating = evm.message.creating :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- The code of an account reads the same. -/
private theorem getAccountCode_reservoir (evm : Evm fork Meter) (address : Address) :
    ((evm.withMessageReservoir reservoir).state.getAccountCode address).mapError EvmError.state =
        (evm.state.getAccountCode address).mapError EvmError.state := rfl

/-- The check of the gas left reads the same. -/
private theorem checkGas_reservoir (evm : Evm fork Meter) (amount : Nat) :
    checkGas (evm.withMessageReservoir reservoir) amount = checkGas evm amount := rfl

/-- The rest of an instruction that keeps its reads keeps the reservoir when the rest does.

The result of a halt must carry the reservoir through the map. -/
private theorem keepReads_reservoir {α : Type} (mark : α → α)
    (halted halted' : Evm fork Meter → α)
    (haltedKeeps : ∀ e, halted' (e.withMessageReservoir reservoir) = mark (halted e))
    (evm : Evm fork Meter) (rest rest' : Except EvmError α) (restKeeps : rest' = mark <$> rest) :
    keepReads (evm.withMessageReservoir reservoir) halted' rest' =
      mark <$> keepReads evm halted rest := by
  subst restKeeps
  cases rest with
  | error e =>
    simp only [keepReads, Functor.map, Except.map]
    split
    · rfl
    · rw [exceptionalHalt_reservoir, haltedKeeps]
  | ok a => rfl

omit [GasMeter Meter] in
/-- A frame built with the message of a frame with the reservoir has that reservoir. -/
private theorem reservoir_mk (evm : Evm fork Meter) (pc : Nat) (stack : Stack)
    -- The parts of a frame other than its message.
    (memory code : ByteArray) (valid : Array Bool) (gas : Meter) (running : Bool)
    (output returnData : ByteArray) (state : TransactionState) (substate : Substate)
    (error : Option EvmError) :
    -- Take the frame built from these parts and the message with the reservoir.
    (Evm.mk pc stack memory code valid gas running (evm.withMessageReservoir reservoir).message
        output returnData state substate error) =
      -- It is the frame built from these parts and the plain message, with the reservoir.
      (Evm.mk pc stack memory code valid gas running evm.message output returnData state
        substate error).withMessageReservoir reservoir := rfl

/-- The caller after its callee keeps the reservoir of its message. -/
private theorem incorporateChild_reservoir (caller child : Evm fork Meter) :
    incorporateChild fork (caller.withMessageReservoir reservoir) child =
      (incorporateChild fork caller child).withMessageReservoir reservoir := by
  unfold incorporateChild
  split <;> rfl

end Parts

/-- Unfold a step and move the reservoir of the message through each of its parts.

The optional lemmas move it through further parts. -/
local syntax "reservoir_free" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| reservoir_free $[[$extra?,*]]?) => do
    let extra : Lean.Syntax.TSepArray ``Lean.Parser.Tactic.simpLemma "," :=
      match extra? with
      | some xs => xs
      | none => {}
    `(tactic| (simp only [popWord_reservoir, pushWord_reservoir, chargeGas_reservoir,
                 chargeStateGas_reservoir, chargeGasAndMemory_reservoir, popTopics_reservoir,
                 accessAddress_reservoir, accessStorageKey_reservoir, recordAccountRead_reservoir,
                 recordStorageRead_reservoir, refillStateGas_reservoir, advance_reservoir,
                 refillSlotStateGas_reservoir, chargeSlotStateGas_reservoir,
                 exceptionalHalt_reservoir, getAccountCode_reservoir, checkGas_reservoir,
                 reservoir_proj, reservoir_message_proj, reservoir_mk, incorporateChild_reservoir,
                 bind_map_left, map_bind, map_pure, bind_assoc, pure_bind, Functor.map_map,
                 $extra,*]
               repeat' (first
                 | rfl
                 | refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
                 | refine bind_congr fun _ => ?_
                 | refine keepReads_reservoir _ _ _ _ (by intro _; rfl) _ _ _ ?_
                 | simp only [popWord_reservoir, pushWord_reservoir, chargeGas_reservoir,
                   chargeStateGas_reservoir, chargeGasAndMemory_reservoir, popTopics_reservoir,
                   accessAddress_reservoir, accessStorageKey_reservoir,
                   recordAccountRead_reservoir, recordStorageRead_reservoir,
                   refillStateGas_reservoir, advance_reservoir, exceptionalHalt_reservoir,
                   refillSlotStateGas_reservoir, chargeSlotStateGas_reservoir,
                   getAccountCode_reservoir, checkGas_reservoir, reservoir_proj,
                   reservoir_message_proj, reservoir_mk, incorporateChild_reservoir,
                   bind_map_left, map_bind, map_pure, bind_assoc, pure_bind, Functor.map_map,
                   $extra,*]
                 | (split <;> (try simp_all [map_pure, throw, throwThe, MonadExceptOf.throw])))))

/-- An instruction that keeps the reservoir of the message. -/
private def Keeps (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ reservoir evm, run (evm.withMessageReservoir reservoir) =
    (·.withMessageReservoir reservoir) <$> run evm

/-- Show that each instruction of one dispatcher keeps the reservoir of the message.

It takes the opcode, the hypothesis that the dispatcher gives the instruction, then the dispatcher.

A case where the dispatcher gives no instruction closes at once.

Each other case unfolds the listed definitions and moves the reservoir through each part. -/
local syntax "keep_dispatch " ident ppSpace ident ppSpace ident
  " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| keep_dispatch $op $hstep $dispatch [$defs,*]) =>
    `(tactic| (
      cases $op:ident <;>
        simp only [$dispatch:ident, reduceCtorEq] at $hstep:ident
      all_goals (try split at $hstep:ident) <;> cases $hstep:ident
      all_goals
        intro reservoir evm
        simp only [$defs,*]
        reservoir_free))

omit [GasMeter Meter] in
/-- The end of SELFDESTRUCT keeps the reservoir of the message. -/
private theorem finishSelfdestruct_reservoir (reservoir : Nat) (beneficiary : Address)
    (refund : Nat) (evm : Evm fork Meter) :
    finishSelfdestruct fork beneficiary refund (evm.withMessageReservoir reservoir) =
      (·.withMessageReservoir reservoir) <$> finishSelfdestruct fork beneficiary refund evm := by
  simp only [finishSelfdestruct]
  reservoir_free

/-- SELFDESTRUCT keeps the reservoir of the message. -/
private theorem selfdestructStep_keeps : Keeps (selfdestructStep (Meter := Meter) fork) := by
  intro reservoir evm
  simp only [selfdestructStep]
  reservoir_free
  all_goals simp only [finishSelfdestruct_reservoir]

/-- The instruction of SELFDESTRUCT keeps the reservoir of the message. -/
private theorem selfdestructOpStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some run) : Keeps run := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact selfdestructStep_keeps

/-- Each instruction of a frame transaction keeps the reservoir of the message. -/
private theorem frameStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) : Keeps run := by
  unfold frameStep at hstep
  split at hstep
  · split at hstep <;> simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep <;>
      intro reservoir evm <;>
      simp only [approveStep, txparamStep, framedataloadStep, frameCopy, frameparamStep,
        hasclaimStep] <;>
      reservoir_free
  · cases hstep

/-- SETSELFDELEGATE keeps the reservoir of the message. -/
private theorem setselfdelegateStep_keeps : Keeps (setselfdelegateStep (Meter := Meter) fork) := by
  intro reservoir evm
  unfold setselfdelegateStep
  simp only [reservoir_message_proj]
  split
  · rfl
  simp only [popWord_reservoir, chargeGas_reservoir, bind_map_left, map_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun _ => ?_
  simp only [reservoir_proj, reservoir_message_proj]
  refine bind_congr fun _ => ?_
  split
  · rfl
  split
  · rfl
  simp only [map_bind]
  refine bind_congr fun _ => ?_
  rfl

/-- The instruction of SETSELFDELEGATE keeps the reservoir of the message. -/
private theorem setselfdelegateOpStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setselfdelegateOpStep fork op = some run) : Keeps run := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact setselfdelegateStep_keeps

/-- Each instruction keeps the reservoir of the message. -/
private theorem instruction_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) : Keeps run := by
  apply instruction_cases hrun <;> intro hf
  · keep_dispatch op hf stackOnlyStep
      [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN, swapN, dupnStep,
        swapnStep, exchangeStep]
  · keep_dispatch op hf controlFlowStep [stopStep, jumpStep, jumpiStep, jumpdestStep, readFrame]
  · keep_dispatch op hf memoryDataStep
      [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, returndatacopyStep,
        copyToMemory, readFrame]
  · keep_dispatch op hf returnOpStep [returnStep, revertStep, haltWithOutput]
  · keep_dispatch op hf environmentStep [blockhashStep, blobhashStep, readFrame, readNumber]
  · keep_dispatch op hf accountStep
      [balanceStep, extcodesizeStep, extcodecopyStep, extcodehashStep, readFrame]
  · keep_dispatch op hf storageStep [sloadStep, sstoreStep]
  · keep_dispatch op hf transientStorageStep [tloadStep, tstoreStep, vouchStep]
  · keep_dispatch op hf logOpStep [logStep]
  · exact selfdestructOpStep_keeps hf
  · exact frameStep_keeps hf
  · exact setselfdelegateOpStep_keeps hf

/-! ## Calls and creations keep the reservoir of the message -/

/-- The result of a step with `reservoir` as the reservoir of the message of each frame it gives.

A caller resumes into a frame with that reservoir too.

The message it sends stays as it is. -/
def StepResult.withMessageReservoir (reservoir : Nat) :
    StepResult fork Meter → StepResult fork Meter
  | .next after => .next (after.withMessageReservoir reservoir)
  | .child caller message resume =>
    .child (caller.withMessageReservoir reservoir) message
      (fun child => (·.withMessageReservoir reservoir) <$> resume child)

/-- A step that keeps the reservoir of the message of the frames it gives. -/
private def StepKeeps (run : Evm fork Meter → Except EvmError (StepResult fork Meter)) : Prop :=
  ∀ reservoir evm, run (evm.withMessageReservoir reservoir) =
    StepResult.withMessageReservoir reservoir <$> run evm

/-- A call that runs no message keeps the reservoir of the message. -/
private theorem skipCall_reservoir (reservoir : Nat) (evm : Evm fork Meter)
    (gas returned : Nat) :
    skipCall (evm.withMessageReservoir reservoir) gas returned =
      (·.withMessageReservoir reservoir) <$> skipCall evm gas returned := by
  simp only [skipCall]
  reservoir_free

/-- The caller of a call resumes with the reservoir of its message. -/
private theorem resumeCall_withMessageReservoir (reservoir : Nat) (caller : Evm fork Meter)
    (newAccount : Nat) (outputStart outputSize : U256) :
    resumeCall fork (caller.withMessageReservoir reservoir) newAccount outputStart outputSize =
      fun child => (·.withMessageReservoir reservoir) <$>
        resumeCall fork caller newAccount outputStart outputSize child := by
  funext child
  simp only [resumeCall]
  reservoir_free

/-- The caller of a creation resumes with the reservoir of its message. -/
private theorem resumeCreate_withMessageReservoir (reservoir : Nat) (caller : Evm fork Meter)
    (newAccount : Nat) (address : Address) :
    resumeCreate fork (caller.withMessageReservoir reservoir) newAccount address =
      fun child => (·.withMessageReservoir reservoir) <$>
        resumeCreate fork caller newAccount address child := by
  funext child
  simp only [resumeCreate]
  reservoir_free

omit [GasMeter Meter] in
/-- The pops of the operands of a call keep the reservoir of the message. -/
private theorem popCallOperands_reservoir (reservoir : Nat) (kind : CallKind)
    (evm : Evm fork Meter) :
    popCallOperands kind (evm.withMessageReservoir reservoir) =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$> popCallOperands kind evm := by
  simp only [popCallOperands, popCallValue]
  reservoir_free [Base.ok_bind]

/-- The access to a delegate keeps the reservoir of the message. -/
private theorem accessDelegation_reservoir (reservoir : Nat) (evm : Evm fork Meter)
    (address : Address) (known : Nat) :
    accessDelegation (evm.withMessageReservoir reservoir) address known =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$>
        accessDelegation evm address known := by
  simp only [accessDelegation, bindDelegation]
  reservoir_free

/-- The payment of a call keeps the reservoir of the message. -/
private theorem payCall_reservoir (reservoir : Nat) (kind : CallKind) (call : CallOperands)
    (memoryCost extraGas newAccount : Nat) (evm : Evm fork Meter) :
    payCall kind call memoryCost extraGas newAccount (evm.withMessageReservoir reservoir) =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$>
        payCall kind call memoryCost extraGas newAccount evm := by
  simp only [payCall_eq]
  reservoir_free

/-- The end of a call keeps the reservoir of the message, and sends the same message. -/
private theorem finishCall_reservoir (reservoir : Nat) (kind : CallKind)
    (call : CallOperands) (callee : Callee) (subCall newAccount expandBy : Nat)
    (evm : Evm fork Meter) :
    finishCall kind call callee subCall newAccount expandBy (evm.withMessageReservoir reservoir) =
      StepResult.withMessageReservoir reservoir <$>
        finishCall kind call callee subCall newAccount expandBy evm := by
  simp only [finishCall, finishCallUsing, genericCall, callerFrame, callMessage]
  reservoir_free [skipCall_reservoir, resumeCall_withMessageReservoir, Base.map_ok,
    StepResult.withMessageReservoir]

/-- Each call keeps the reservoir of the message. -/
private theorem callStep_keeps (kind : CallKind) :
    StepKeeps (callStep (fork := fork) (Meter := Meter) kind) := by
  intro reservoir evm
  simp only [callStep_eq]
  reservoir_free [popCallOperands_reservoir, accessDelegation_reservoir, payCall_reservoir,
    finishCall_reservoir]

omit [GasMeter Meter] in
/-- The pop of the salt keeps the reservoir of the message. -/
private theorem popScheme_reservoir (reservoir : Nat) (kind : CreateKind)
    (evm : Evm fork Meter) :
    kind.popScheme (evm.withMessageReservoir reservoir) =
      (fun p => (p.1, p.2.withMessageReservoir reservoir)) <$> kind.popScheme evm := by
  simp only [CreateKind.popScheme]
  reservoir_free

/-- A creation once it has paid keeps the reservoir of the message, and sends the same message. -/
private theorem launchCreate_reservoir (reservoir : Nat) (evm : Evm fork Meter)
    (value : U256) (initCode : ByteArray) (scheme : CreateScheme) :
    launchCreate (evm.withMessageReservoir reservoir) value initCode scheme =
      StepResult.withMessageReservoir reservoir <$> launchCreate evm value initCode scheme := by
  simp only [launchCreate, launchCreateUsing]
  reservoir_free [skipCall_reservoir, resumeCreate_withMessageReservoir, Base.map_ok,
    StepResult.withMessageReservoir]

/-- Each creation keeps the reservoir of the message. -/
private theorem createStep_keeps (kind : CreateKind) :
    StepKeeps (createStep (fork := fork) (Meter := Meter) kind) := by
  intro reservoir evm
  have launchReservoir := launchCreate_reservoir (fork := fork) (Meter := Meter) reservoir
  simp only [launchCreate] at launchReservoir
  simp only [createStep, createStepUsing, genericCreateUsing]
  reservoir_free [popScheme_reservoir, launchReservoir]

/-- Each instruction that may send a message keeps the reservoir of the message. -/
private theorem messageInstruction_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hrun : messageInstruction fork op = some run) : StepKeeps run := by
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact callStep_keeps _
  · exact createStep_keeps _

/-- A step from a frame with `reservoir` in its message is the step from the frame, mapped.

Each frame it gives has that reservoir, and so does each frame a caller resumes into.

Each message it sends is the same, since a sent message takes the reservoir of the meter. -/
theorem step_withMessageReservoir (reservoir : Nat) (evm : Evm fork Meter) :
    step fork (evm.withMessageReservoir reservoir) =
      StepResult.withMessageReservoir reservoir <$> step fork evm := by
  unfold step stepWith
  dsimp (config := { zeta := false }) only [id]
  by_cases h : evm.pc < evm.code.size
  · simp only [reservoir_proj, h, dite_true]
    rcases Op.ofByte fork evm.code[evm.pc] with _ | op
    · rfl
    · dsimp only
      simp only [reservoir_message_proj]
      -- A pure context throws the same error from both frames for an opcode it does not admit.
      split
      · rfl
      rcases hi : instruction fork op with _ | run
      · dsimp only
        rcases hm : messageInstruction fork op with _ | run
        · rfl
        · exact messageInstruction_keeps hm reservoir evm
      · simp only [instruction_keeps hi reservoir evm, Functor.map_map]
        rfl
  · simp only [reservoir_proj, h, dite_false, stopStep]
    reservoir_free

/-! ## Runs keep the reservoir of the message -/

/-- A frame that ends a run, with the reservoir of its message, and the same bound on its gas. -/
private def reservoirEnded (reservoir : Nat) {bound : Nat}
    (after : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound }) :
    { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } :=
  ⟨after.val.withMessageReservoir reservoir, after.property⟩

/-- A run of a frame with the reservoir of its message ends with that reservoir. -/
private theorem runFrameWith_reservoir [LawfulGasMeter Meter] (reservoir : Nat)
    -- The gas bound, and the runner of the messages that the steps send.
    {bound : Nat} (runChild : MessageRunner fork Meter bound)
    -- Each message runs alike from callers that differ only in the reservoir of their message.
    (children : ∀ caller message lt,
      runChild (caller.withMessageReservoir reservoir) message lt = runChild caller message lt)
    -- The start frame, which holds at most the gas bound.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The frame with the reservoir holds at most the gas bound too.
    (withinReservoir : GasMeter.gasHeld (evm.withMessageReservoir reservoir).gas ≤ bound) :
    -- Take the run of the frame with the reservoir.
    runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) bound runChild
        (evm.withMessageReservoir reservoir) withinReservoir =
      -- It ends as the run of the plain frame, with the reservoir put in its message.
      reservoirEnded reservoir <$>
        runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) bound runChild evm
          within := by
  induction h : measure evm using Nat.strongRecOn generalizing evm with
  | _ n ih =>
  subst h
  generalize hl : runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) bound
    runChild (evm.withMessageReservoir reservoir) withinReservoir = l
  generalize hr : runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) bound
    runChild evm within = r
  rw [runFrameWith] at hl hr
  by_cases running : evm.running
  · have running' : (evm.withMessageReservoir reservoir).running = true := running
    simp only [running, running', dite_true] at hl hr
    have hstep := step_withMessageReservoir reservoir evm
    split at hl <;> rename_i hs <;> subst hl <;> split at hr <;> rename_i hs' <;>
      rw [hs, hs'] at hstep <;>
      simp only [Functor.map, Except.map, StepResult.withMessageReservoir, Except.error.injEq,
        Except.ok.injEq, reduceCtorEq, StepResult.next.injEq, StepResult.child.injEq] at hstep
    · subst hstep hr
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      split <;> rfl
    · subst hstep hr
      simp only [bind, Except.bind, pure, Except.pure]
      exact ih _ (step_decreases fork running hs') _ _ _ rfl
    · obtain ⟨rfl, rfl, rfl⟩ := hstep
      subst hr
      rename_i message caller resume
      rw [children]
      simp only [bind, Except.bind, pure, Except.pure]
      rcases hc : runChild caller message
        (Nat.lt_of_lt_of_le (step_decreases fork running hs').1 within) with e | ⟨child, used⟩
      · rfl
      · dsimp only
        obtain ⟨e, hres⟩ | ⟨after, hres⟩ :
            (∃ e, resume child = .error e) ∨ ∃ after, resume child = .ok after := by
          cases resume child <;> simp
        · rw [runFrameWith_match_error hres]
          split <;> rename_i heq <;> rw [hres] at heq <;> cases heq
          by_cases ha : e.aborts = true <;>
            simp [ha, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map,
              reservoirEnded]
          rfl
        · rw [runFrameWith_match_ok hres]
          split <;> rename_i heq <;> rw [hres] at heq <;> cases heq
          exact ih _ ((step_decreases fork running hs').2 child _ used hres) _ _ _ rfl
  · have running' : (evm.withMessageReservoir reservoir).running = false :=
      Bool.eq_false_iff.mpr running
    simp only [running, running'] at hl hr
    subst hl hr
    rfl

omit [GasMeter Meter] in
/-- The frame of a message with `reservoir` is the frame of the message, with that reservoir. -/
private theorem startFrame_reservoir (reservoir : Nat) (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter) :
    startFrame { message with reservoir } state substate meter =
      (startFrame message state substate meter).withMessageReservoir reservoir := rfl

/-- The start state of a message does not read its reservoir. -/
private theorem startState_reservoir (reservoir : Nat) (message : Message fork)
    (state : TransactionState) :
    startState fork { message with reservoir } state = startState fork message state := rfl

/-- The precompile of a message does not depend on its reservoir. -/
private theorem precompileAddress_reservoir (reservoir : Nat) (message : Message fork) :
    precompileAddress fork { message with reservoir } = precompileAddress fork message := rfl

/-- A map of ended frames commutes with the reservoir when each frame does. -/
private theorem map_reservoirEnded (reservoir : Nat) {bound bound' : Nat}
    (r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } →
      { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound' })
    (mapKeeps : ∀ x, r (reservoirEnded reservoir x) = reservoirEnded reservoir (r x))
    (x : Except EvmError { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound }) :
    r <$> (reservoirEnded reservoir <$> x) = reservoirEnded reservoir <$> (r <$> x) := by
  cases x <;> simp [Functor.map, Except.map, mapKeeps]

/-- The rollback of a failed frame keeps the reservoir of the message. -/
private theorem rollbackOnError_reservoir (reservoir : Nat) (snapshot : TransactionState)
    (evm : Evm fork Meter) :
    rollbackOnError snapshot (evm.withMessageReservoir reservoir) =
      (rollbackOnError snapshot evm).withMessageReservoir reservoir := by
  unfold rollbackOnError
  by_cases h : evm.error.isSome = true <;>
    simp only [reservoir_proj, h, ite_true, ite_false, Bool.false_eq_true]
  rfl

/-- The check of the code of the account that signed keeps the reservoir of the message. -/
private theorem checkSignerCode_reservoir (reservoir : Nat) (signer : Address)
    (evm : Evm fork Meter) :
    checkSignerCode signer (evm.withMessageReservoir reservoir) =
      (·.withMessageReservoir reservoir) <$> checkSignerCode signer evm := by
  unfold checkSignerCode
  rw [accessAddress_reservoir]
  dsimp only
  rw [chargeGas_reservoir]
  cases chargeGas (accessAddress evm signer).2 (externalBaseCost fork (accessAddress evm signer).1)
    with
  | error e => rfl
  | ok paid =>
    simp only [Functor.map, Except.map, recordAccountRead_reservoir, getAccountCode_reservoir,
      bind, Except.bind]
    cases ((recordAccountRead paid signer).state.getAccountCode signer).mapError
        EvmError.state with
    | error e => rfl
    | ok code =>
      dsimp only
      split
      · rfl
      · simp only [reservoir_proj, reservoir_message_proj]
        split <;> rfl

/-- A precompile keeps the reservoir of the message. -/
private theorem runPrecompile_reservoir (reservoir : Nat) (address : Nat)
    (evm : Evm fork Meter) :
    runPrecompile fork address (evm.withMessageReservoir reservoir) =
      (·.map (·.withMessageReservoir reservoir)) <$> runPrecompile fork address evm := by
  unfold runPrecompile
  simp only [reservoir_proj, reservoir_message_proj]
  cases Precompiles.run fork address evm.message.calldata (GasMeter.gasLeft evm.gas) with
  | none => rfl
  | some r =>
    cases r with
    | error _ => rfl
    | ok output =>
      dsimp only
      cases GasMeter.charge evm.gas ((Precompiles.price fork address evm.message.calldata).getD 0)
        with
      | error _ => rfl
      | ok gas =>
        dsimp only
        split
        · cases Precompiles.Ecrecover.outputSigner output with
          | none => rfl
          | some signer =>
            dsimp only
            have := checkSignerCode_reservoir reservoir signer
              { evm with gas := gas, output := output, running := false }
            simp only [Evm.withMessageReservoir] at this ⊢
            rw [this]
            cases checkSignerCode signer { evm with gas := gas, output := output, running := false }
              <;> rfl
        · rfl

/-- The deposit of an indicator keeps the reservoir of the message. -/
private theorem depositIndicator_reservoir (reservoir : Nat) (snapshot : TransactionState)
    (evm : Evm fork Meter) (codeHash : Base.Hash32) :
    depositIndicator fork snapshot (evm.withMessageReservoir reservoir) codeHash =
      (depositIndicator fork snapshot evm codeHash).withMessageReservoir reservoir := by
  unfold depositIndicator
  simp only [reservoir_proj, reservoir_message_proj]
  split
  · rfl
  · split <;> rfl

/-- The deposit of the code keeps the reservoir of the message. -/
private theorem depositCode_reservoir (reservoir : Nat) (snapshot : TransactionState)
    (evm : Evm fork Meter) :
    depositCode fork snapshot (evm.withMessageReservoir reservoir) =
      (·.withMessageReservoir reservoir) <$> depositCode fork snapshot evm := by
  have pending : pendingIndicator fork (evm.withMessageReservoir reservoir) =
      pendingIndicator fork evm := rfl
  unfold depositCode
  rw [pending]
  cases pendingIndicator fork evm with
  | none =>
    dsimp only
    reservoir_free [Base.ok_bind]
  | some codeHash =>
    by_cases failed : evm.error.isSome = true
    · simp only [reservoir_proj, failed, ite_true]
      rfl
    · simp only [reservoir_proj, failed, Bool.false_eq_true, ite_false]
      rw [depositIndicator_reservoir]
      rfl

/-- A call does not read the reservoir of its message: it runs from the meter `meter`.

The call of the message with `reservoir` ends as the call of the message, or fails alike.

Its end then differs only in the reservoir of its message, which is `reservoir`. -/
theorem processMessage_message_reservoir [LawfulGasMeter Meter] (reservoir : Nat)
    -- The message, the state and the substate it starts from.
    (message : Message fork) (state : TransactionState) (substate : Substate)
    -- The meter of the run, which holds at most the gas of the message.
    (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas) :
    -- The call of the message with the reservoir `reservoir`, from the meter `meter`.
    processMessage fork { message with reservoir } state substate meter held =
      -- It is the call of the message from that meter, with `reservoir` in the message of its end.
      (fun ended => ⟨ended.val.withMessageReservoir reservoir, ended.property⟩) <$>
        processMessage fork message state substate meter held := by
  show _ = reservoirEnded reservoir <$> _
  rw [processMessage, processMessage, processMessageWith, processMessageWith]
  simp only [startFrame_reservoir, startState_reservoir, precompileAddress_reservoir]
  by_cases ht : message.shouldTransferValue = true ∧ message.value ≠ 0
  · obtain ⟨hs, hv⟩ := ht
    simp only [hs, hv, ne_eq, not_false_eq_true, and_self, ite_true, liftExcept, bind,
      Except.bind, Except.mapError]
    rcases (startState fork message state).moveEther fork message.caller message.currentTarget
      message.value with err | moved
    · rfl
    · simp only [pure, Except.pure]
      refine Eq.trans ?_ (map_reservoirEnded reservoir _ (fun x => Subtype.ext ?_) _)
      · refine congrArg (_ <$> ·) ?_
        rcases hw : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
        case some =>
          dsimp only
          by_cases hd : message.disablePrecompiles = true
          · simp only [hd, ite_true]
            rfl
          · simp only [hd, Bool.false_eq_true, ite_false]
            rfl
        rcases hp : precompileAddress fork message with _ | address
        · exact runFrameWith_reservoir reservoir _ (fun _ _ _ => rfl) _ _ _
        · dsimp only
          by_cases hd : message.disablePrecompiles = true
          · simp only [hd, ite_true]
            rfl
          · simp only [hd, Bool.false_eq_true, ite_false]
            split <;> rename_i h1 <;> split <;> rename_i h2 <;>
              simp only [runPrecompile_reservoir, h2] at h1 <;>
              cases h1 <;> rfl
      · exact rollbackOnError_reservoir reservoir state x.val
  · simp only [ht, ite_false, pure, bind, Except.bind, Except.pure]
    refine Eq.trans ?_ (map_reservoirEnded reservoir _ (fun x => Subtype.ext ?_) _)
    · refine congrArg (_ <$> ·) ?_
      rcases hw : message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
      case some =>
        dsimp only
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true]
          rfl
        · simp only [hd, Bool.false_eq_true, ite_false]
          rfl
      rcases hp : precompileAddress fork message with _ | address
      · exact runFrameWith_reservoir reservoir _ (fun _ _ _ => rfl) _ _ _
      · dsimp only
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true]
          rfl
        · simp only [hd, Bool.false_eq_true, ite_false]
          split <;> rename_i h1 <;> split <;> rename_i h2 <;>
            simp only [runPrecompile_reservoir, h2] at h1 <;>
            cases h1 <;> rfl
    · exact rollbackOnError_reservoir reservoir state x.val

/-- A creation does not read the reservoir of its message: it runs from the meter `meter`.

The creation of the message with `reservoir` ends as the creation of the message, or fails alike.

Its end then differs only in the reservoir of its message, which is `reservoir`. -/
theorem processCreateMessage_message_reservoir [LawfulGasMeter Meter] (reservoir : Nat)
    -- The message, the state and the substate it starts from.
    (message : Message fork) (state : TransactionState) (substate : Substate)
    -- The meter of the run, which holds at most the gas of the message.
    (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas) :
    -- The creation of the message with the reservoir `reservoir`, from the meter `meter`.
    processCreateMessage fork { message with reservoir } state substate meter held =
      -- It is the creation from that meter, with `reservoir` in the message of its end.
      (fun ended => ⟨ended.val.withMessageReservoir reservoir, ended.property⟩) <$>
        processCreateMessage fork message state substate meter held := by
  have call := processMessage_message_reservoir (Meter := Meter) reservoir message
  unfold processMessage at call
  show _ = reservoirEnded reservoir <$> _
  rw [processCreateMessage, processCreateMessage, processCreateMessageWith,
    processCreateMessageWith]
  rcases prepareCreation fork state message.currentTarget with err | prepared
  · rfl
  simp only [pure, Except.pure] at call
  simp only [liftExcept, bind, Except.bind, pure, Except.pure]
  rw [call]
  rcases processMessageWith fork (fun _ => (Except.ok () : Except EvmError Unit)) message
    prepared substate meter held with err | ⟨evm, used⟩
  · rfl
  dsimp only [Functor.map, Except.map]
  obtain ⟨e, hd⟩ | ⟨after, hd⟩ : (∃ e, depositCode fork state evm = .error e) ∨
      ∃ after, depositCode fork state evm = .ok after := by
    cases depositCode fork state evm <;> simp
  · have hd' : depositCode fork state (evm.withMessageReservoir reservoir) = .error e := by
      rw [depositCode_reservoir, hd]
      rfl
    rw [processCreateMessageWith_match_error hd', processCreateMessageWith_match_error hd]
    rfl
  · have hd' : depositCode fork state (evm.withMessageReservoir reservoir) =
        .ok (after.withMessageReservoir reservoir) := by
      rw [depositCode_reservoir, hd]
      rfl
    rw [processCreateMessageWith_match_ok hd', processCreateMessageWith_match_ok hd]
    rfl

end EthLib.Execution.Evm
