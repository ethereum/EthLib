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

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- Whether the state holds every code, now and before the transaction, on the block `parent`. -/
def FrameCodes (parent : BlockState) (state : TransactionState) : Prop :=
  AllCodes state ∧ state.parent = parent

/-- A change that keeps the writes and the block keeps every code. -/
theorem FrameCodes.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.parent = state.parent)
    (valid : FrameCodes parent state) : FrameCodes parent state' :=
  ⟨.of_same (h.getCode hp) (h.getAccount hp) hp valid.1, hp.trans valid.2⟩

/-- A relation of states that keeps every code and the block. -/
private def KeepsCodes (a b : TransactionState) : Prop :=
  (AllCodes a → AllCodes b) ∧ b.parent = a.parent

/-- Each step of a frame transaction keeps every code and the block. -/
theorem frameSteps_codes (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameCodes parent) where
  read _ valid := ⟨valid.1.recordAccountRead _, valid.2⟩
  clearTransient valid := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1, valid.2⟩
  withReads valid _ := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1, valid.2⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameCodes.of_sameWrites hc.1 hc.2.1 valid
  approve _ valid h := by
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
    exact ⟨keeps.1 valid.1, keeps.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsCodes _ _ := framePrepare_rel (R := KeepsCodes) (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨fun v => v.recordAccountRead _, rfl⟩) hprep
    have vfirst := keeps.1 valid.1
    exact ⟨⟨hasCodes_processMessage hrun vfirst.1, hasPreCodes_processMessage hrun vfirst.2⟩,
      (parent_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  restore vrun vpoint _ := by
    have hp : _ := vrun.2.trans vpoint.2.symm
    exact ⟨⟨hasCodes_restoreTxState hp vpoint.1.1, hasPreCodes_restoreTxState hp vpoint.1.2⟩,
      vrun.2⟩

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
    FrameCodes.of_sameWrites hw hp ⟨allCodes_ofBlock available, rfl⟩
  -- A credit changes only a balance.
  exact ((frameSteps_codes block).processFrameTransaction (fun valid h =>
    ⟨⟨hasCodes_createEther h valid.1.1, hasPreCodes_modifyState h valid.1.2⟩,
      (TransactionState.parent_createEther h).trans valid.2⟩) h vin).1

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
    FrameCodes.of_sameWrites hw hp ⟨allCodes_ofBlock available, rfl⟩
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
      exact processMessage_ne_missingCode (keeps.1 vs.1).1 codeHash hrun
    -- The claim reads the code of an account, or calls its verifier, on a state with every code.
    · have vread := vs.1.recordAccountRead (env.tx.resolveTarget frame)
      rcases proveClaim_error claimed with ⟨se, hse, he⟩ | ⟨_, _, _, _, -, -, -, hrun⟩
      · obtain ⟨code, hcode⟩ := vread.1 (env.tx.resolveTarget frame)
        rw [hcode] at hse
        cases hse
      · exact processMessage_ne_missingCode vread.1 codeHash hrun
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
