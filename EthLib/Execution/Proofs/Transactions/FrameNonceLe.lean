module

public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: a frame transaction lowers no nonce

The checks of a frame transaction only read.

Each step of its frames keeps or raises every nonce.

An approval raises the nonce of the sender and sets a balance.

A rollback returns to an earlier state, whose nonces are at least those of the start.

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

/-- Every nonce of `start` is at most that of the state, and the state sits on the same block. -/
def FrameNonceLe (start state : TransactionState) : Prop :=
  NonceLe start state ∧ state.blockState = start.blockState

/-- A change that keeps the accounts and the block keeps the order of nonces. -/
private theorem FrameNonceLe.of_getAccountOptional {start state state' : TransactionState}
    (h : ∀ address, state'.getAccountOptional address = state.getAccountOptional address)
    (hp : state'.blockState = state.blockState) (valid : FrameNonceLe start state) :
    FrameNonceLe start state' :=
  ⟨valid.1.trans (NonceLe.of_getAccountOptional h), hp.trans valid.2⟩

/-- Each step of a frame transaction keeps or raises every nonce of `start`, on the same block. -/
theorem frameSteps_nonceLe (start : TransactionState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameNonceLe start) where
  read _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  storageRead _ _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  vouch _ _ _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  clearTransient valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  withReads valid _ := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameNonceLe.of_getAccountOptional (hc.1.getAccountOptional hc.2.1) hc.2.1 valid
  approve _ valid h := by
    -- An approval raises a nonce and sets a balance.
    have keeps : FrameNonceLe _ _ := rel_of_approved_guarded (P := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun guard h =>
        ⟨nonceLe_incrementNonce guard h, TransactionState.blockState_incrementNonce h⟩)
      (fun h => ⟨nonceLe_setAccountBalance h, TransactionState.blockState_setAccountBalance h⟩) h
    exact ⟨valid.1.trans keeps.1, keeps.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : FrameNonceLe _ _ := framePrepare_rel (R := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨NonceLe.of_getAccountOptional fun _ => rfl, rfl⟩) hprep
    exact ⟨(valid.1.trans keeps.1).trans fun address => nonce_le_processMessage hrun address,
      (blockState_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  writePending _ _ _ _ valid :=
    -- The write of pending code only adopts code hashes.
    ⟨(TransactionState.writePendingCode_induction (P := NonceLe start) fork valid.1
      (fun t a c _ ht => ht.trans (nonceLe_adoptCode t a c)) (fun t ht => ht)),
      (TransactionState.blockState_writePendingCode fork _).trans valid.2⟩
  setKeyWord _ _ _ valid h :=
    ⟨valid.1.trans (nonceLe_setStorage h), (TransactionState.blockState_setStorage h).trans valid.2⟩
  setDelegate _ _ valid h :=
    ⟨valid.1.trans (nonceLe_setCode h), (TransactionState.blockState_setCode h).trans valid.2⟩
  restore vrun vpoint _ :=
    -- The rollback reads every account of the earlier state.
    ⟨vpoint.1.trans (nonceLe_restoreTxState (vrun.2.trans vpoint.2.symm)),
      vrun.2⟩

/-- A frame transaction that passes its checks lowers no nonce of the block it runs on. -/
theorem processFrameTransaction_nonceLe {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput}
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    NonceLe (.ofBlock block) out.state := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- The checks only read.
  have hblock : NonceLe (.ofBlock block) included.state :=
    NonceLe.of_getAccountOptional fun address => hw.getAccountOptional hp address
  obtain ⟨run, hrun, -, hpaid⟩ := processFrameTransaction_eq_ok h
  obtain ⟨-, keeps, -⟩ := hpaid.facts
  have vrun := (frameSteps_nonceLe included.state).runFrames _ _ _ run hrun
    (FrameSteps.loopHas_start ⟨NonceLe.refl _, rfl⟩)
  -- The two credits of the fees keep every nonce, and no account is deleted.
  intro address
  rw [(keeps address).1]
  exact Nat.le_trans (hblock address) (vrun.1 address)

end EthLib.Execution.Transactions
