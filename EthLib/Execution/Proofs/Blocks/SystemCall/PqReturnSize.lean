module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqStatic
import EthLib.Execution.Proofs.Evm.Instructions.SetSelfDelegate
import EthLib.Execution.Proofs.Evm.Call.Instructions

/-!
# Proofs: the size of the verifier response

The output length of EVM bytecode fits the word that [RETURNDATASIZE][size] pushes.

The [registration contract][eip] can therefore compare the full length with 32.

[size]: https://eips.ethereum.org/EIPS/eip-211#specification
[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The step keeps the output length below the word limit. -/
private def Fits (a b : Evm fork Meter) : Prop :=
  a.output.size < 2 ^ 256 → b.output.size < 2 ^ 256

/-- A memory slice holds at most the number of bytes specified by the size word. -/
private theorem fits_read (mem : ByteArray) (start : Nat) (size : U256) :
    (memoryReadBytes mem start size.toNat).size < 2 ^ 256 := by
  unfold memoryReadBytes
  split
  · decide
  rw [ByteArray.size_extract]
  have := size.isLt
  omega

omit [GasMeter Meter] in
/-- The pops of the topics of a log keep the output. -/
private theorem output_popTopics {evm : Evm fork Meter} {n : Nat}
    {r : List EthLib.Base.Hash32 × Evm fork Meter} (h : popTopics evm n = .ok r) :
    r.2.output = evm.output := by
  induction n generalizing evm r with
  | zero => cases h; rfl
  | succ k ih =>
    simp only [popTopics, popWord, bind_assoc, pure_bind] at h
    obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨_, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
    have htail := ih h1
    exact htail

set_option hygiene false in
/-- Unfold an instruction into its parts, split it, and relate each frame it gives. -/
local macro "fits_step" : tactic => `(tactic| (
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
    approveStep, available, setselfdelegateStep, refillSlotStateGas, chargeSlotStateGas,
    bind_assoc, pure_bind] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h)
    | (rcases keepReads_eq_ok h with h | ⟨_, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact fun hsize => hsize)
    | (cases h; exact fun _ => fits_read _ _ _)
    | (exact fun _ => (show 0 < 2 ^ 256 by decide))))

set_option hygiene false in
/-- Pick the instruction of an opcode from a table, for each opcode. -/
local macro "pick_tac " table:ident : tactic => `(tactic| (
  cases op <;> simp only [$table:ident, reduceCtorEq] at hf
  all_goals (try split at hf) <;> cases hf))

/-- Each instruction of the stack, and KECCAK256, keeps the output. -/
private theorem fits_stackOnly {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : stackOnlyStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac stackOnlyStep
  all_goals fits_step

/-- Each instruction that moves or reads the program counter keeps the output. -/
private theorem fits_controlFlow {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : controlFlowStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac controlFlowStep
  all_goals fits_step

/-- Each instruction of memory and of the call data keeps the output. -/
private theorem fits_memoryData {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : memoryDataStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac memoryDataStep
  all_goals fits_step

/-- RETURN and REVERT each write a slice of memory. -/
private theorem fits_returnOp {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : returnOpStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac returnOpStep
  all_goals fits_step

/-- Each instruction that reads the environment keeps the output. -/
private theorem fits_environment {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : environmentStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : Fits evm after := by
  pick_tac environmentStep
  all_goals fits_step

/-- Each instruction that reads an account keeps the output, or halts without abort. -/
private theorem fits_account [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : accountStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac accountStep
  all_goals fits_step

omit [GasMeter Meter] in
/-- A pop keeps the output. -/
private theorem output_popWord {evm : Evm fork Meter} {r : U256 × Evm fork Meter}
    (h : popWord evm = .ok r) : r.2.output = evm.output := by
  simp only [popWord] at h
  obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h
  cases h
  rfl

/-- SLOAD and SSTORE keep the output, or halt without abort. -/
private theorem fits_storage [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : storageStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac storageStep
  case sload => fits_step
  case sstore =>
    unfold sstoreStep at h
    split at h
    · cases h
    obtain ⟨⟨_, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := EthLib.Base.bind_ok_iff.mp h
    dsimp only at h
    split at h
    · cases h
    have pops := (output_popWord h2).trans (output_popWord h1)
    rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
    · -- The refill, the charges and the write keep the output.
      intro hsize
      obtain ⟨_, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
      obtain ⟨_, h5, h⟩ := EthLib.Base.bind_ok_iff.mp h
      split at h
      · cases h
      obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
      cases h
      obtain ⟨_, _, h6, rfl⟩ := chargeSlotStateGas_eq_ok h5
      obtain ⟨_, -, h6⟩ := EthLib.Base.bind_ok_iff.mp h6
      cases h6
      obtain ⟨_, -, h4⟩ := EthLib.Base.bind_ok_iff.mp h4
      cases h4
      change (refillSlotStateGas _ _ _ _).output.size < _
      unfold refillSlotStateGas recordStorageRead accessStorageKey
      repeat' split
      all_goals exact pops.symm ▸ hsize
    · exact fun _ => (show 0 < 2 ^ 256 by decide)

/-- TLOAD, TSTORE and VOUCH keep the output. -/
private theorem fits_transient {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : transientStorageStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : Fits evm after := by
  pick_tac transientStorageStep
  all_goals fits_step

/-- Each LOG instruction keeps the output. -/
private theorem fits_log {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : logOpStep op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  pick_tac logOpStep
  simp only [logStep, popWord, chargeGasAndMemory, chargeGas, advance, bind_assoc, pure_bind] at h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, hp, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    have := output_popTopics hp
    exact fun hsize => (congrArg ByteArray.size this).symm ▸ hsize

/-- SELFDESTRUCT keeps the output, or halts without abort. -/
private theorem fits_selfdestruct [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : selfdestructOpStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : Fits evm after := by
  pick_tac selfdestructOpStep
  all_goals fits_step

/-- Frame instructions keep the output or return a slice of memory. -/
private theorem fits_frame {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} (hf : frameStep fork op = some f)
    {evm after : Evm fork Meter} (h : f evm = .ok after) : Fits evm after := by
  unfold frameStep at hf
  by_cases hegota : .hegota ≤ fork
  · simp only [hegota, ↓reduceIte] at hf
    -- A successful approval returns a slice of memory.
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> (try subst hf)
    all_goals fits_step
  · simp only [hegota, ↓reduceIte, reduceCtorEq] at hf

/-- SETSELFDELEGATE stops with no output. -/
private theorem fits_setselfdelegate {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hf : setselfdelegateOpStep fork op = some f) {evm after : Evm fork Meter}
    (h : f evm = .ok after) : Fits evm after := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := setselfdelegateStep_eq_ok h
  exact fun _ => (show 0 < 2 ^ 256 by decide)

/-- Each instruction that gives the next frame preserves the output size bound. -/
private theorem fits_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) {evm after : Evm fork Meter}
    (h : run evm = .ok after) : Fits evm after := by
  apply instruction_cases hrun <;> intro hf
  · exact fits_stackOnly hf h
  · exact fits_controlFlow hf h
  · exact fits_memoryData hf h
  · exact fits_returnOp hf h
  · exact fits_environment hf h
  · exact fits_account hf h
  · exact fits_storage hf h
  · exact fits_transient hf h
  · exact fits_log hf h
  · exact fits_selfdestruct hf h
  · exact fits_frame hf h
  · exact fits_setselfdelegate hf h

/-- A call or creation has bounded output in the resumed frame for every child result. -/
private abbrev ResultFits (evm : Evm fork Meter) (result : StepResult fork Meter) : Prop :=
  result.Reaches Fits (fun _ _ _ => True) evm

omit [GasMeter Meter] in
/-- A change that keeps the output also keeps its size bound. -/
private theorem ResultFits.of_eq {a a' : Evm fork Meter} {r : StepResult fork Meter}
    (he : a'.output = a.output) (h : ResultFits a' r) : ResultFits a r := by
  cases r with
  | next after => exact fun hsize => h (by rw [he]; exact hsize)
  | child c m resume => exact fun y z hr _ hsize => h y z hr trivial (by rw [he]; exact hsize)

set_option hygiene false in
/-- Unfold the end of a call or a creation, split it, and relate each result and resume. -/
local macro "fits_message" : tactic => `(tactic| (
  simp only [pushWord, chargeGas, chargeStateGas, refillStateGas, advance, recordAccountRead,
    accessAddress, genericCall, skipCall, bind_assoc, pure_bind, map_bind, map_pure] at h
  repeat' (first
    | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h)
    | (obtain ⟨_, _, h⟩ := EthLib.Base.map_ok_iff.mp h)
    | (rcases keepReads_eq_ok h with h | ⟨_, rfl⟩)
    | split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact fun hsize => hsize)
    | (exact fun _ => (show 0 < 2 ^ 256 by decide))
    | (cases h; intro child after h _
       simp only [resumeCall, resumeCreate, incorporateChild, pushWord, refillStateGas, advance,
         bind_assoc, pure_bind] at h
       repeat' (first | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h) | split at h)
       all_goals first | (cases h; done) | (cases h; exact fun hsize => hsize))))

/-- The access to a delegate keeps the output. -/
private theorem output_accessDelegation {evm : Evm fork Meter} {address : EthLib.Base.Address}
    {known : Nat} {r : Callee × Evm fork Meter} (h : accessDelegation evm address known = .ok r) :
    r.2.output = evm.output := by
  obtain ⟨_, _⟩ := r
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · unfold recordAccountRead accessAddress
    split <;> rfl

/-- The payment of a call keeps the output. -/
private theorem output_payCall {kind : CallKind} {call : CallOperands} {m x n : Nat}
    {evm : Evm fork Meter} {r : Nat × Evm fork Meter}
    (h : payCall kind call m x n evm = .ok r) : r.2.output = evm.output := by
  simp only [payCall_eq, chargeGas, chargeStateGas, bind_assoc, pure_bind] at h
  repeat' (first | (obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h) | split at h)
  all_goals first | (cases h; done) | (cases h; rfl)

/-- The end of a call instruction keeps the output, and so does the caller that resumes. -/
private theorem resultFits_finishCall [LawfulGasMeter Meter] {kind : CallKind}
    {call : CallOperands} {callee : Callee} {s n e : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee s n e evm = .ok result) : ResultFits evm result := by
  simp only [finishCall, finishCallUsing] at h
  fits_message

/-- A call instruction keeps the output, or halts without abort. -/
private theorem resultFits_callStep [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    ResultFits evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
  -- The pops change only the stack, so they keep the output.
  have out1 : e1.output = evm.output := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
  split at h
  · obtain ⟨_, h, -⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
  have out2 : (accessAddress e1 call.address).2.output = e1.output := by
    unfold accessAddress
    split <;> rfl
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
  · obtain ⟨p3, h3, h⟩ := EthLib.Base.bind_ok_iff.mp h
    have out3 := output_accessDelegation h3
    rcases keepReads_eq_ok h with h | ⟨_, rfl⟩
    · obtain ⟨p4, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
      have out4 := output_payCall h4
      exact (resultFits_finishCall h).of_eq (out4.trans (out3.trans (out2.trans out1)))
    · exact fun _ => (show 0 < 2 ^ 256 by decide)
  · exact fun _ => (show 0 < 2 ^ 256 by decide)

/-- The launch of a creation keeps the output, and so does the creator that resumes. -/
private theorem resultFits_launchCreate [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {value : U256} {initCode : ByteArray} {scheme : CreateScheme}
    {result : StepResult fork Meter}
    (h : launchCreate evm value initCode scheme = .ok result) : ResultFits evm result := by
  simp only [launchCreate, launchCreateUsing] at h
  fits_message

omit [GasMeter Meter] in
/-- The pop of the salt keeps the output. -/
private theorem output_popScheme {kind : CreateKind} {evm : Evm fork Meter}
    {r : CreateScheme × Evm fork Meter} (h : kind.popScheme evm = .ok r) :
    r.2.output = evm.output := by
  unfold CreateKind.popScheme at h
  split at h
  · cases h
    rfl
  · obtain ⟨p, hp, h⟩ := EthLib.Base.bind_ok_iff.mp h
    cases h
    exact output_popWord hp

/-- A charge of gas and memory keeps the output. -/
private theorem output_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    after.output = evm.output := by
  simp only [chargeGasAndMemory, chargeGas, bind_assoc, pure_bind] at h
  obtain ⟨_, _, h⟩ := EthLib.Base.bind_ok_iff.mp h
  cases h
  rfl

/-- CREATE and CREATE2 keep the output, or halt without abort. -/
private theorem resultFits_createStep [LawfulGasMeter Meter] {kind : CreateKind}
    {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep kind evm = .ok result) :
    ResultFits evm result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have out := (output_chargeGasAndMemory h5).trans ((output_popScheme h4).trans
    ((output_popWord h3).trans ((output_popWord h2).trans (output_popWord h1))))
  exact (resultFits_launchCreate (genericCreateUsing_eq_ok h).2.2).of_eq out

/-- Each instruction that may send a message keeps the output, or halts without abort. -/
private theorem resultFits_messageInstruction [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hf : messageInstruction fork op = some f) {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : f evm = .ok result) : ResultFits evm result := by
  rcases messageInstruction_eq_some hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact resultFits_callStep h
  · exact resultFits_createStep h

/-- The size bound holds after every step, including when the parent frame resumes. -/
private theorem resultFits_step [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : ResultFits evm result := by
  rcases step_eq_ok_iff.mp h with ⟨-, rfl⟩ | ⟨_, _, _, -, ⟨_, _, hrun, hr, rfl⟩ | ⟨_, -, hrun, h⟩⟩
  · exact fun hsize => hsize
  · exact fits_instruction hrun hr
  · exact resultFits_messageInstruction hrun h

/-- A frame whose initial output length fits one word preserves that bound. -/
private theorem fits_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    Fits evm after :=
  rel_runFrame_of_reaches (R := Fits) (Inv := fun _ => True) (C := fun _ _ _ => True)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) (fun _ _ => trivial)
    (fun _ _ _ _ => (show 0 < 2 ^ 256 by decide)) (fun _ _ hs => resultFits_step hs)
    (fun _ _ _ _ _ => trivial) trivial h

/-- Without a precompile override the verifier returns a length that fits RETURNDATASIZE. -/
theorem verifier_output_size {caller child : Evm .hegota Nat} {msg : Message .hegota}
    (h : VerifierRun caller msg child) (haddr : msg.codeAddress = some LEANXMSS_VERIFIER_ADDRESS)
    (hroute : msg.txEnv.precompiles = some) : child.output.size < 2 ^ 256 := by
  have hp : precompileAddress .hegota msg = none := by
    rw [precompileAddress, haddr, hroute]
    decide +kernel
  have plain : msg.codeAddress.filter (isProtocolVerifier .hegota) = none := by
    rw [haddr]
    decide +kernel
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  rw [processMessage_unfold] at hr
  obtain ⟨last, run, rfl⟩ := EthLib.Base.map_ok_iff.mp hr
  -- The rollback changes no output bytes.
  change (rollbackOnError caller.state last.val).output.size < _
  suffices last.val.output.size < 2 ^ 256 by unfold rollbackOnError; split <;> exact this
  dsimp only at run
  split at run
  all_goals
    obtain ⟨_, -, run⟩ := EthLib.Base.bind_ok_iff.mp run
    simp only [plain, hp] at run
    split at run
    · cases run
    · rename_i after hrun
      cases run
      exact fits_runFrame hrun (show 0 < 2 ^ 256 by decide)

end EthLib.Execution.Blocks.PqRegistrations
