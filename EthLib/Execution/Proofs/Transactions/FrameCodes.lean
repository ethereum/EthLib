module

public import EthLib.Execution.Proofs.Transactions.Codes
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: a frame transaction keeps the code of each account available

A frame transaction on a block that holds every code keeps every code, now and before it.

Its checks only read, and each step of its frames keeps every code.

So it never aborts for a missing code, and its checks never fail for one.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- Whether the state is on the block `parent` and its pending code hashes are valid. -/
private def PendingOn (parent : BlockState) (state : TransactionState) : Prop :=
  state.parent = parent ∧ PendingCodesValid state

/-- A change that keeps the pending code hashes, the code writes and the block keeps them valid. -/
private theorem PendingOn.of_same {parent : BlockState} {state state' : TransactionState}
    (pending : state'.pendingCode = state.pendingCode)
    (codes : state'.codeWrites = state.codeWrites)
    (hp : state'.parent = state.parent) (valid : PendingOn parent state) :
    PendingOn parent state' :=
  ⟨hp.trans valid.1, pendingCodesValid_of_codes pending
    (fun _ _ read => by simp only [TransactionState.getCode, codes, hp]; exact read) valid.2⟩

/-- A relation of states that keeps the block and valid pending code hashes. -/
private def KeepsPending (a b : TransactionState) : Prop :=
  b.parent = a.parent ∧ (PendingCodesValid a → PendingCodesValid b)

/-- The first frame of the call of a frame keeps the block and valid pending code hashes. -/
private theorem keepsPending_framePrepare {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {state : TransactionState} {first : FirstFrame fork FrameGasMeter}
    (h : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first) :
    KeepsPending state first.state :=
  framePrepare_rel (R := KeepsPending) (fun _ => ⟨rfl, id⟩)
    (fun hab hbc => ⟨hbc.1.trans hab.1, fun v => hbc.2 (hab.2 v)⟩)
    (fun _ _ => ⟨rfl, pendingCodesValid_of_codes rfl fun _ _ read => read⟩) h

/-- Each step of a frame transaction keeps the block and valid pending code hashes. -/
private theorem frameSteps_pendingOn (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (PendingOn parent) where
  read _ valid := valid.of_same rfl rfl rfl
  clearTransient valid := valid.of_same rfl rfl rfl
  withReads valid _ := valid.of_same rfl rfl rfl
  claim valid h :=
    have hc := proveClaim_sameWrites h
    valid.of_same (proveClaim_pendingCode h) hc.1.codeWrites hc.2.1
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsPending _ _ := rel_of_approved (P := KeepsPending)
      (fun _ => ⟨rfl, id⟩)
      (fun hab hbc => ⟨hbc.1.trans hab.1, fun v => hbc.2 (hab.2 v)⟩)
      (fun h => ⟨TransactionState.parent_incrementNonce h, pendingCodesValid_modifyState h⟩)
      (fun h => ⟨TransactionState.parent_setAccountBalance h, pendingCodesValid_modifyState h⟩)
      (fun h => ⟨TransactionState.parent_setStorage h, pendingCodesValid_setStorage h⟩) h
    exact ⟨keeps.1.trans valid.1, keeps.2 valid.2⟩
  call valid hprep hrun := by
    have keeps := keepsPending_framePrepare hprep
    exact ⟨(parent_processMessage hrun).trans (keeps.1.trans valid.1),
      pendingCodesValid_processMessage hrun (keeps.2 valid.2)⟩
  writePending _ _ _ _ vrun :=
    ⟨(TransactionState.parent_writePendingCode _ _).trans vrun.1,
      pendingCodesValid_writePendingCode vrun.2⟩
  setDelegate _ _ valid h :=
    ⟨(TransactionState.parent_setCode h).trans valid.1, pendingCodesValid_setCode h valid.2⟩
  restore vrun vpoint _ :=
    ⟨vrun.1, pendingCodesValid_restoreTxState (vrun.1.trans vpoint.1.symm) vpoint.2⟩

/-- Each frame of a frame transaction keeps the pending code hashes valid. -/
theorem pendingCodesValid_executeFrame {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (valid : PendingCodesValid run.state) : PendingCodesValid outcome.run.state :=
  ((frameSteps_pendingOn run.state.parent).executeFrame h ⟨rfl, valid⟩).2

/-- Whether the state holds every code, now and before the transaction, on the block `parent`.

Its pending code hashes are valid, so that their write keeps every code. -/
def FrameCodes (parent : BlockState) (state : TransactionState) : Prop :=
  AllCodes state ∧ state.parent = parent ∧ PendingCodesValid state

/-- A change that keeps the writes, the pending code hashes and the block keeps every code. -/
theorem FrameCodes.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.parent = state.parent)
    (pending : state'.pendingCode = state.pendingCode)
    (valid : FrameCodes parent state) : FrameCodes parent state' :=
  ⟨.of_same (h.getCode hp) (h.getAccount hp) hp valid.1,
    PendingOn.of_same pending h.codeWrites hp valid.2⟩

/-- A relation of states that keeps every code and the block. -/
private def KeepsCodes (a b : TransactionState) : Prop :=
  (AllCodes a → AllCodes b) ∧ b.parent = a.parent

/-- Each step of a frame transaction keeps every code, the block and valid pending code hashes. -/
theorem frameSteps_codes (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameCodes parent) where
  read _ valid := ⟨valid.1.recordAccountRead _, PendingOn.of_same rfl rfl rfl valid.2⟩
  clearTransient valid := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1,
    PendingOn.of_same rfl rfl rfl valid.2⟩
  withReads valid _ := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1,
    PendingOn.of_same rfl rfl rfl valid.2⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameCodes.of_sameWrites hc.1 hc.2.1 (proveClaim_pendingCode h) valid
  approve henv valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsCodes _ _ := rel_of_approved (P := KeepsCodes)
      (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun h => ⟨fun v => ⟨hasCodes_incrementNonce h v.1, hasPreCodes_modifyState h v.2⟩,
        TransactionState.parent_incrementNonce h⟩)
      (fun h => ⟨fun v => ⟨hasCodes_setAccountBalance h v.1, hasPreCodes_modifyState h v.2⟩,
        TransactionState.parent_setAccountBalance h⟩)
      (fun h => ⟨fun v => ⟨hasCodes_setStorage h v.1, hasPreCodes_setStorage h v.2⟩,
        TransactionState.parent_setStorage h⟩) h
    exact ⟨keeps.1 valid.1, (frameSteps_pendingOn parent (blockEnv := blockEnv)
      (gasPrice := gasPrice) (precompiles := precompiles)).approve henv valid.2 h⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsCodes _ _ := framePrepare_rel (R := KeepsCodes) (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨fun v => v.recordAccountRead _, rfl⟩) hprep
    have vfirst := keeps.1 valid.1
    have pending := (keepsPending_framePrepare hprep).2 valid.2.2
    exact ⟨⟨hasCodes_processMessage hrun vfirst.1 fun _ => pending,
      hasPreCodes_processMessage hrun vfirst.2⟩,
      (frameSteps_pendingOn parent).call valid.2 hprep hrun⟩
  writePending valid hprep hrun hnone vrun :=
    ⟨allCodes_writePendingCode vrun.1 fun _ => vrun.2.2,
      (frameSteps_pendingOn parent).writePending valid.2 hprep hrun hnone vrun.2⟩
  setDelegate hf hz valid h :=
    ⟨⟨hasCodes_setCode h valid.1.1, hasPreCodes_setCode h valid.1.2⟩,
      (frameSteps_pendingOn parent (blockEnv := blockEnv) (gasPrice := gasPrice)
        (precompiles := precompiles)).setDelegate hf hz valid.2 h⟩
  restore vrun vpoint _ := by
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨⟨hasCodes_restoreTxState hp vpoint.1.1, hasPreCodes_restoreTxState hp vpoint.1.2⟩,
      vrun.2.1, pendingCodesValid_restoreTxState hp vpoint.2.2⟩

/-- The deletion of the marked accounts keeps the pending code hashes, the codes and the block. -/
private theorem fields_deleteMarkedAccounts {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address}
    (h : deleteMarkedAccounts fork state marked = .ok state') :
    state'.pendingCode = state.pendingCode ∧ state'.codeWrites = state.codeWrites ∧
      state'.parent = state.parent :=
  deleteMarkedAccounts_rel
    (R := fun a b => b.pendingCode = a.pendingCode ∧ b.codeWrites = a.codeWrites ∧
      b.parent = a.parent)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hab hbc => ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩)
    (fun _ _ _ hmid => by
      refine ⟨?_, ?_, TransactionState.parent_clearAccountPreservingBalance hmid⟩ <;>
        dsimp only [TransactionState.clearAccountPreservingBalance] at hmid
      · exact (TransactionState.pendingCode_modifyState hmid).trans rfl
      · exact (codeWrites_modifyState hmid).trans rfl)
    (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) h

/-- A frame transaction that passes its checks keeps every code, when its block holds every code.

That holds for the accounts at its end and for those before it. -/
theorem processFrameTransaction_codes {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput}
    (available : HasCodes (TransactionState.ofBlock block))
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    HasCodes out.state ∧ HasPreCodes out.state := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameCodes block included.state :=
    FrameCodes.of_sameWrites hw hp (checkFrameInclusion_pendingCode hcheck)
      ⟨allCodes_ofBlock available, rfl, pendingCodesValid_ofBlock block⟩
  -- A credit changes only a balance.
  exact ((frameSteps_codes block).processFrameTransaction (fun valid h =>
    ⟨⟨hasCodes_createEther h valid.1.1, hasPreCodes_modifyState h valid.1.2⟩,
      (TransactionState.parent_createEther h).trans valid.2.1,
      pendingCodesValid_modifyState h valid.2.2⟩)
    -- The deletion of the marked accounts leaves the empty code.
    (fun valid h =>
      have f := fields_deleteMarkedAccounts h
      ⟨allCodes_deleteMarkedAccounts valid.1 h, f.2.2.trans valid.2.1,
        pendingCodesValid_of_codes f.1
          (fun _ _ read => by simp only [TransactionState.getCode, f.2.1, f.2.2]; exact read)
          valid.2.2⟩) h vin).1

/-- A frame transaction never aborts for a missing code, when its block holds every code. -/
theorem processFrameTransaction_ne_missingCode {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (available : HasCodes (TransactionState.ofBlock block))
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (codeHash : Hash32) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles ≠ .error (.aborted (.state (.missingCode codeHash))) := by
  intro h
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameCodes block included.state :=
    FrameCodes.of_sameWrites hw hp (checkFrameInclusion_pendingCode hcheck)
      ⟨allCodes_ofBlock available, rfl, pendingCodesValid_ofBlock block⟩
  rcases (frameSteps_codes block).processFrameTransaction_error h vin with
    hf | ⟨s, address, amount, e', -, he, hee⟩
  · rcases hf with hf | ⟨index, frame, run, s, vs, -, ⟨read, hprep, -⟩ | ⟨first, hprep, hrun⟩⟩ |
      ⟨index, frame, run, vs, claimed⟩
    -- An approval aborts only for a missing nonce manager.
    · cases hf.1
    -- The first frame looks up only codes that the state holds.
    · exact noMissRead_prepareFirstFrame vs.1 codeHash read hprep
    · have keeps : KeepsCodes _ _ := framePrepare_rel (R := KeepsCodes) (fun _ => ⟨id, rfl⟩)
        (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
        (fun _ _ => ⟨fun v => v.recordAccountRead _, rfl⟩) hprep
      exact processMessage_ne_missingCode (keeps.1 vs.1).1
        (fun _ => (keepsPending_framePrepare hprep).2 vs.2.2) codeHash hrun
    -- The claim reads the code of an account, or calls its verifier, on a state with every code.
    · have vread := vs.1.recordAccountRead (env.tx.resolveTarget frame)
      rcases proveClaim_error claimed with ⟨se, hse, he⟩ | ⟨_, -, -, hrun⟩
      · obtain ⟨code, hcode⟩ := vread.1 (env.tx.resolveTarget frame)
        rw [hcode] at hse
        cases hse
      · exact processMessage_ne_missingCode vread.1
          (fun _ => pendingCodesValid_of_codes rfl (fun _ _ read => read) vs.2.2) codeHash hrun
  -- A credit fails only for an overflow of the balance.
  · cases hee
    refine modifyState_ne_missingCode (fun account c hc => ?_) codeHash he
    unfold Account.credit at hc
    split at hc <;> cases hc

/-- The checks of a frame transaction never fail for a missing code. -/
theorem checkFrameInclusion_ne_missingCode {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction} (codeHash : Hash32) :
    checkFrameInclusion chainId env used state tx ≠ .error (.missingCode codeHash) := by
  intro h
  rcases checkFrameInclusion_error h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

end EthLib.Execution.Transactions
