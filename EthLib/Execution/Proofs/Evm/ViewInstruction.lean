module

public import EthLib.Execution.Proofs.Evm.ViewMap
public import EthLib.Execution.Proofs.Evm.ApprovalReads
import EthLib.Base.Proofs.Except

/-!
# Frame views and recorded reads in EVM instructions

Changing the view and earlier reads commutes with each ordinary instruction.

The change keeps all frame information that [EIP-8141, Introspection][eip] makes available.

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm.ExecutionMap

open EthLib.Execution.State
open EthLib.Base (Address Bytes32 Fork U256)

variable (v : ExecutionMap) {fork : Fork} {Meter : Type} [GasMeter Meter]

omit [GasMeter Meter] in
/-- A pop keeps the view, and the view has no effect on the word popped. -/
theorem popWord_evm (e : Evm fork Meter) :
    popWord (v.evm e) = (fun p => (p.1, v.evm p.2)) <$> popWord e := by
  simp only [popWord, evm]
  cases e.stack.pop <;> rfl

omit [GasMeter Meter] in
/-- A push keeps the view. -/
theorem pushWord_evm (e : Evm fork Meter) (x : U256) :
    pushWord (v.evm e) x = v.evm <$> pushWord e x := by
  simp only [pushWord, evm]
  cases e.stack.push x <;> rfl

/-- The execution gas charge is independent of the view. -/
theorem chargeGas_evm (e : Evm fork Meter) (amount : Nat) :
    chargeGas (v.evm e) amount = v.evm <$> chargeGas e amount := by
  simp only [chargeGas, evm]
  cases GasMeter.charge e.gas amount <;> rfl

/-- The state gas charge is independent of the view. -/
theorem chargeStateGas_evm (e : Evm fork Meter) (amount : Nat) :
    chargeStateGas (v.evm e) amount = v.evm <$> chargeStateGas e amount := by
  simp only [chargeStateGas, evm]
  cases GasMeter.chargeState e.gas amount <;> rfl

/-- Expanding memory also costs the same under the changed view. -/
theorem chargeGasAndMemory_evm (e : Evm fork Meter) (cost : Nat)
    (ranges : List (U256 × U256)) :
    chargeGasAndMemory (v.evm e) cost ranges = v.evm <$> chargeGasAndMemory e cost ranges := by
  simp only [chargeGasAndMemory, chargeGas_evm, bind_map_left, map_bind, map_pure]
  rfl

omit [GasMeter Meter] in
private theorem popTopics_eq (e : Evm fork Meter) (n : Nat) :
    popTopics (v.evm e) n = (fun p => (p.1, v.evm p.2)) <$> popTopics e n := by
  induction n generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_evm, bind_map_left, map_bind, map_pure, ih]

private def Commutes (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ e, run (v.evm e) = v.evm <$> run e

omit [GasMeter Meter] in
/-- The warm or cold access and the resulting warm set are independent of the view. -/
theorem accessAddress_evm (e : Evm fork Meter) (a : Address) :
    accessAddress (v.evm e) a = ((accessAddress e a).1, v.evm (accessAddress e a).2) := by
  unfold accessAddress
  split <;> rfl

omit [GasMeter Meter] in
private theorem accessStorageKey_eq (e : Evm fork Meter) (a : Address) (key : Bytes32) :
    accessStorageKey (v.evm e) a key =
      ((accessStorageKey e a key).1, v.evm (accessStorageKey e a key).2) := by
  unfold accessStorageKey
  split <;> rfl

omit [GasMeter Meter] in
/-- Recording an account read keeps the view. -/
theorem recordAccountRead_evm (e : Evm fork Meter) (a : Address) :
    recordAccountRead (v.evm e) a = v.evm (recordAccountRead e a) := by
  simp only [recordAccountRead, evm, ReadMap.recordAccountRead]

omit [GasMeter Meter] in
private theorem recordStorageRead_eq (e : Evm fork Meter) (a : Address) (key : Bytes32) :
    recordStorageRead (v.evm e) a key = v.evm (recordStorageRead e a key) := by
  simp only [recordStorageRead, evm, ReadMap.recordStorageRead]

private theorem map_keepReads (e : Evm fork Meter) (rest : Except EvmError (Evm fork Meter)) :
    v.evm <$> keepReads e id rest = keepReads (v.evm e) id (v.evm <$> rest) := by
  cases rest with
  | ok => rfl
  | error err =>
    by_cases h : err.aborts <;> simp only [keepReads, h, ↓reduceIte, Functor.map, Except.map]
    rfl

omit [GasMeter Meter] in
private theorem frame_eq (e : Evm fork Meter) :
    (v.evm e).message.txEnv.frame = e.message.txEnv.frame.map v.map := rfl

-- SSTORE uses the frame index for both the owner of a charge and the recipient of a refill.
private theorem refillSlotStateGas_eq (e : Evm fork Meter) (a : Address) (key : Bytes32)
    (amount : Nat) :
    refillSlotStateGas (v.evm e) a key amount = v.evm (refillSlotStateGas e a key amount) := by
  simp only [refillSlotStateGas, frame_eq]
  cases e.message.txEnv.frame <;> simp only [Option.map, ViewMap.index_map] <;> rfl

private theorem chargeSlotStateGas_eq (e : Evm fork Meter) (a : Address) (key : Bytes32)
    (amount : Nat) :
    chargeSlotStateGas (v.evm e) a key amount = v.evm <$> chargeSlotStateGas e a key amount := by
  simp only [chargeSlotStateGas, chargeStateGas_evm, bind_map_left, map_bind]
  refine congrArg (fun k => _ >>= k) (funext fun x => ?_)
  simp only [frame_eq]
  cases x.message.txEnv.frame <;>
    simp only [Option.map, ViewMap.index_map, apply_ite (Functor.map _), map_pure]
  rfl

omit [GasMeter Meter] in
private theorem available_eq (e : Evm fork Meter) :
    available (v.evm e).message.txEnv.frame = v.map <$> available e.message.txEnv.frame := by
  simp only [evm, message, ViewMap.message]
  cases e.message.txEnv.frame <;> rfl

omit [GasMeter Meter] in
private theorem transfer_eq (r : ReadMap) (s : TransactionState) (a b : Address) :
    selfdestructTransfer fork (r.state s) a b = r.state <$> selfdestructTransfer fork s a b := by
  simp only [selfdestructTransfer, ReadMap.moveEther, ReadMap.createEther, bind_map_left,
    ReadMap.setAccountBalance, map_bind, map_pure, apply_ite (Functor.map _)]
  rfl

-- Push the view through the stack and gas operations, then compare the two continuations.
local macro "move_view" : tactic =>
  `(tactic| (simp only [popWord_evm, pushWord_evm, chargeGas_evm, chargeGasAndMemory_evm,
               chargeStateGas_evm, apply_ite (Functor.map _), popTopics_eq, bind_map_left,
               map_bind, map_pure,
               bind_assoc, accessAddress_evm, accessStorageKey_eq, recordAccountRead_evm,
               recordStorageRead_eq, map_keepReads, refillSlotStateGas_eq, chargeSlotStateGas_eq,
               state_evm, ReadMap.setStorage, transfer_eq, mapError_state,
               selfDelegateState, ReadMap.storeCode,
               available_eq, ViewMap.txParam_map, ViewMap.frameParam_map,
               ViewMap.frameData_map, ViewMap.hasClaim_map, pure_bind]
             try dsimp only [ExecutionMap.evm, ExecutionMap.message, ViewMap.message]
             repeat' (first
               | rfl
               | refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
               | simp only [map_bind, map_pure]
               | split)))

private theorem stackOnlyStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : stackOnlyStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [stackOnlyStep, reduceCtorEq] at h
  all_goals (try split at h) <;> cases h
  all_goals
    intro e
    simp only [unaryOp, binaryOp, ternaryOp, expStep, keccak256Step, popStep, pushN, dupN,
      swapN, dupnStep, swapnStep, exchangeStep]
    move_view

private theorem controlFlowStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : controlFlowStep op = some run) : v.Commutes run := by
  cases op <;> simp only [controlFlowStep, reduceCtorEq] at h <;> cases h
  all_goals
    intro e
    first
    | rfl
    | simp only [jumpStep, jumpiStep, readFrame, jumpdestStep]
      move_view

private theorem memoryDataStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : memoryDataStep op = some run) : v.Commutes run := by
  cases op <;> simp only [memoryDataStep, reduceCtorEq] at h <;> cases h
  all_goals
    intro e
    simp only [mloadStep, mstoreStep, mstore8Step, mcopyStep, calldataloadStep, copyToMemory,
      returndatacopyStep, readFrame]
    move_view

private theorem returnOpStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : returnOpStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [returnOpStep, reduceCtorEq] at h
  all_goals (try split at h) <;> cases h
  all_goals
    intro e
    simp only [returnStep, revertStep, haltWithOutput]
    move_view

private theorem environmentStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : environmentStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [environmentStep, reduceCtorEq] at h
  all_goals (try split at h) <;> cases h
  all_goals
    intro e
    simp only [readNumber, readFrame, blockhashStep, blobhashStep]
    move_view

private theorem transientStorageStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : transientStorageStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals
    intro e
    simp only [tloadStep, tstoreStep, vouchStep]
    move_view

private theorem logOpStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : logOpStep op = some run) : v.Commutes run := by
  cases op <;> simp only [logOpStep, reduceCtorEq] at h
  cases h
  intro e
  simp only [logStep]
  move_view

private theorem setselfdelegateOpStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : setselfdelegateOpStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [setselfdelegateOpStep, reduceCtorEq] at h
  cases h
  intro e
  simp only [setselfdelegateStep]
  move_view

private theorem accountStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : accountStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [accountStep, reduceCtorEq] at h
  all_goals (try split at h) <;> cases h
  all_goals
    intro e
    simp only [balanceStep, extcodesizeStep, extcodecopyStep, extcodehashStep, readFrame]
    move_view

private theorem storageStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : storageStep op = some run) : v.Commutes run := by
  cases op <;> simp only [storageStep, reduceCtorEq] at h <;> cases h
  all_goals
    intro e
    simp only [sloadStep, sstoreStep]
    move_view

private theorem selfdestructOpStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : selfdestructOpStep fork op = some run) : v.Commutes run := by
  cases op <;> simp only [selfdestructOpStep, reduceCtorEq] at h
  cases h
  intro e
  simp only [selfdestructStep, finishSelfdestruct]
  move_view

private theorem approveStep_eq : v.Commutes (approveStep (fork := fork) (Meter := Meter)) := by
  intro e
  simp only [approveStep, popWord_evm, chargeGasAndMemory_evm, bind_map_left, map_bind, map_pure,
    available_eq, ViewMap.attemptApproval_map, state_evm, ReadMap.attemptApproval_state,
    apply_ite (Functor.map _)]
  -- The view is read after the three operands and the charge for memory.
  iterate 4 refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
  refine congrArg (fun k => _ >>= k) (funext fun w => ?_)
  -- The static and target checks read only the mode and resolved target of the current frame.
  rcases v.mode_target_map w with ⟨h, h'⟩ | ⟨f, g, h, h', hm, ht⟩
  · rw [h, h']
    rfl
  simp only [h, h', available, Base.ok_bind, hm, ht, evm, message, ViewMap.message]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  generalize attemptApproval _ _ _ _ _ _ = outcome
  cases outcome <;> try rfl
  -- A successful approval pays the same state gas from the same pool.
  simp only [chargeStateGas, bind_assoc, pure_bind, map_bind, map_pure]
  rfl

private theorem frameStep_eq {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : frameStep fork op = some run) : v.Commutes run := by
  unfold frameStep at h
  split at h
  · cases op <;> simp only [reduceCtorEq] at h <;> cases h
    all_goals try with_reducible exact v.approveStep_eq
    all_goals
      intro e
      simp only [txparamStep, framedataloadStep, frameCopy, frameparamStep, hasclaimStep]
      move_view
  · cases h

/-- An ordinary instruction respects the changes to the view and earlier reads. -/
theorem instruction_evm {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : instruction fork op = some run) (e : Evm fork Meter) :
    run (v.evm e) = v.evm <$> run e := by
  exact instruction_cases (goal := v.Commutes run) h v.stackOnlyStep_eq v.controlFlowStep_eq
    v.memoryDataStep_eq v.returnOpStep_eq v.environmentStep_eq v.accountStep_eq v.storageStep_eq
    v.transientStorageStep_eq v.logOpStep_eq v.selfdestructOpStep_eq v.frameStep_eq
    v.setselfdelegateOpStep_eq e

end EthLib.Execution.Evm.ExecutionMap

namespace EthLib.Execution.Evm.ViewMap

open EthLib.Base (Address Fork U256)

variable (v : ViewMap) {fork : Fork} {Meter : Type} [GasMeter Meter]

omit [GasMeter Meter] in
/-- A pop keeps the view, and the view has no effect on the word popped. -/
theorem popWord_evm (e : Evm fork Meter) :
    popWord (v.evm e) = (fun p => (p.1, v.evm p.2)) <$> popWord e :=
  v.execution.popWord_evm e

omit [GasMeter Meter] in
/-- A push keeps the view. -/
theorem pushWord_evm (e : Evm fork Meter) (x : U256) :
    pushWord (v.evm e) x = v.evm <$> pushWord e x :=
  v.execution.pushWord_evm e x

/-- The execution gas charge is independent of the view. -/
theorem chargeGas_evm (e : Evm fork Meter) (amount : Nat) :
    chargeGas (v.evm e) amount = v.evm <$> chargeGas e amount :=
  v.execution.chargeGas_evm e amount

/-- The state gas charge is independent of the view. -/
theorem chargeStateGas_evm (e : Evm fork Meter) (amount : Nat) :
    chargeStateGas (v.evm e) amount = v.evm <$> chargeStateGas e amount :=
  v.execution.chargeStateGas_evm e amount

/-- Expanding memory also costs the same under the changed view. -/
theorem chargeGasAndMemory_evm (e : Evm fork Meter) (cost : Nat)
    (ranges : List (U256 × U256)) :
    chargeGasAndMemory (v.evm e) cost ranges = v.evm <$> chargeGasAndMemory e cost ranges :=
  v.execution.chargeGasAndMemory_evm e cost ranges

omit [GasMeter Meter] in
/-- The warm or cold access and the resulting warm set are independent of the view. -/
theorem accessAddress_evm (e : Evm fork Meter) (a : Address) :
    accessAddress (v.evm e) a = ((accessAddress e a).1, v.evm (accessAddress e a).2) :=
  v.execution.accessAddress_evm e a

omit [GasMeter Meter] in
/-- Recording an account read keeps the view. -/
theorem recordAccountRead_evm (e : Evm fork Meter) (a : Address) :
    recordAccountRead (v.evm e) a = v.evm (recordAccountRead e a) := rfl

/-- Changing the view before an ordinary instruction changes only the view in its result. -/
theorem instruction_evm {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : instruction fork op = some run) (e : Evm fork Meter) :
    run (v.evm e) = v.evm <$> run e :=
  v.execution.instruction_evm h e

end EthLib.Execution.Evm.ViewMap
