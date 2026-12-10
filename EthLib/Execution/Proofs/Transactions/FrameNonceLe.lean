module

public import EthLib.Execution.Proofs.Transactions.FrameMarks
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.Fresh
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: a frame transaction lowers no nonce

The checks of a frame transaction only read.

Each step of its frames keeps or raises every nonce.

An approval raises the nonce of the sender, sets a balance and writes storage of the nonce manager.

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
  NonceLe start state ∧ state.parent = start.parent

/-- A change that keeps the accounts and the block keeps the order of nonces. -/
private theorem FrameNonceLe.of_getAccountOptional {start state state' : TransactionState}
    (h : ∀ address, state'.getAccountOptional address = state.getAccountOptional address)
    (hp : state'.parent = state.parent) (valid : FrameNonceLe start state) :
    FrameNonceLe start state' :=
  ⟨valid.1.trans (NonceLe.of_getAccountOptional h), hp.trans valid.2⟩

/-- Each step of a frame transaction keeps or raises every nonce of `start`, on the same block. -/
theorem frameSteps_nonceLe (start : TransactionState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameNonceLe start) where
  read _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  clearTransient valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  withReads valid _ := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameNonceLe.of_getAccountOptional (hc.1.getAccountOptional hc.2.1) hc.2.1 valid
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : FrameNonceLe _ _ := rel_of_approved (P := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun h => ⟨nonceLe_incrementNonce h, TransactionState.parent_incrementNonce h⟩)
      (fun h => ⟨nonceLe_setAccountBalance h, TransactionState.parent_setAccountBalance h⟩)
      (fun h => ⟨nonceLe_setStorage h, TransactionState.parent_setStorage h⟩) h
    exact ⟨valid.1.trans keeps.1, keeps.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : FrameNonceLe _ _ := framePrepare_rel (R := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨NonceLe.of_getAccountOptional fun _ => rfl, rfl⟩) hprep
    exact ⟨(valid.1.trans keeps.1).trans fun address => nonce_le_processMessage hrun address,
      (parent_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  writePending _ _ _ _ valid :=
    -- The write of pending code only adopts code hashes.
    ⟨(TransactionState.writePendingCode_induction (P := NonceLe start) fork valid.1
      (fun t a c _ ht => ht.trans (nonceLe_adoptCode t a c)) (fun t ht => ht)),
      (TransactionState.parent_writePendingCode fork _).trans valid.2⟩
  setDelegate _ _ valid h :=
    ⟨valid.1.trans (nonceLe_setCode h), (TransactionState.parent_setCode h).trans valid.2⟩
  restore vrun vpoint _ :=
    -- The rollback reads every account of the earlier state.
    ⟨vpoint.1.trans (nonceLe_restoreTxState (vrun.2.trans vpoint.2.symm)),
      vrun.2⟩

/-- Every nonce of `start` is at most that of the state, which sits on the same block.

Each account that the state created was created in `start`, or had nonce 0 there. -/
def FrameCreatedFresh (start state : TransactionState) : Prop :=
  FrameNonceLe start state ∧
    ∀ address ∈ state.createdAccounts,
      address ∈ start.createdAccounts ∨ (start.getAccount address).nonce = 0

/-- Each step of a frame transaction keeps the order of nonces, and creates only fresh accounts. -/
theorem frameSteps_createdFresh (start : TransactionState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameCreatedFresh start) := by
  have N := frameSteps_nonceLe (blockEnv := blockEnv) (env := env) (gasPrice := gasPrice)
    (precompiles := precompiles) start
  exact {
    read a valid := ⟨N.read a valid.1, by simpa using valid.2⟩
    clearTransient valid := ⟨N.clearTransient valid.1, valid.2⟩
    withReads valid h := ⟨N.withReads valid.1 h, valid.2⟩
    claim valid h := ⟨N.claim valid.1 h,
      (proveClaim_sameWrites h).2.2 ▸ valid.2⟩
    approve henv valid h := ⟨N.approve henv valid.1 h,
      (rel_of_approved (P := fun a b => b.createdAccounts = a.createdAccounts) (fun _ => rfl)
        (fun hab hbc => hbc.trans hab) TransactionState.createdAccounts_modifyState
        TransactionState.createdAccounts_modifyState TransactionState.createdAccounts_setStorage
        h) ▸ valid.2⟩
    call {index frame run state first ended} valid hprep hrun := by
      refine ⟨N.call valid.1 hprep hrun, fun a ha => ?_⟩
      -- The first frame only records reads, so it keeps the nonces and the created accounts.
      have hle : NonceLe start first.state := valid.1.1.trans (framePrepare_rel (R := NonceLe)
        NonceLe.refl (fun hab hbc => hab.trans hbc)
        (fun _ _ => NonceLe.of_getAccountOptional fun _ => rfl) hprep)
      have hcr := createdAccounts_prepareFirstFrame hprep
      -- A call runs code only at an account that holds code.
      have fr := createsFresh_processMessage hrun fun hs =>
        .inl (codeHash_prepareFirstFrame rfl hprep hs)
      by_cases hold : a ∈ first.state.createdAccounts
      · exact valid.2 a (hcr ▸ hold)
      · rcases fr.fresh a ha hold with h0 | h0
        · exact .inr (Nat.le_zero.mp (h0.1 ▸ hle a))
        · exact h0.elim
    writePending valid hprep hrun hnone vrun :=
      ⟨N.writePending valid.1 hprep hrun hnone vrun.1,
        fun a ha => vrun.2 a (by
          rwa [(TransactionState.writePendingCode_fields fork _).2.2.2.1] at ha)⟩
    setDelegate hf hz valid h := ⟨N.setDelegate hf hz valid.1 h,
      fun a ha => valid.2 a (by rwa [TransactionState.createdAccounts_setCode h] at ha)⟩
    restore vrun vpoint _ :=
      ⟨⟨vpoint.1.1.trans (nonceLe_restoreTxState (vrun.1.2.trans vpoint.1.2.symm)), vrun.1.2⟩,
        vrun.2⟩ }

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
  have hfork : .dencun ≤ fork := Nat.le_trans (by decide) included.since
  -- The checks only read, and create no account.
  have hblock : NonceLe (.ofBlock block) included.state :=
    NonceLe.of_getAccountOptional fun address => hw.getAccountOptional hp address
  have hnone : ∀ address, address ∉ included.state.createdAccounts := fun address => by
    rw [checkFrameInclusion_createdAccounts hcheck]
    simp [TransactionState.ofBlock]
  obtain ⟨run, paid, hrun, -, hpaid, hdel⟩ := processFrameTransaction_eq_ok h
  obtain ⟨-, keeps, -⟩ := hpaid.facts
  have vrun := (frameSteps_createdFresh included.state).runFrames _ _ _ run hrun
    (FrameSteps.loopHas_start ⟨⟨NonceLe.refl _, rfl⟩, fun a ha => .inl ha⟩)
  -- The frames mark only accounts that the transaction created.
  have created := (markSteps_created hfork).runFrames hfork _ _ _ run hrun
    (loopMarks_start (fun _ h => nomatch h))
  -- The accounts that the frames mark were created in the transaction, with nonce 0 in the block.
  intro address
  by_cases hmarked : address ∈ run.journal.marked
  · -- A marked account had nonce 0 when the frames started.
    rcases vrun.2 address (created address hmarked) with hc | h0
    · exact absurd hc (hnone address)
    · exact Nat.le_trans (hblock address) (Nat.le_trans (Nat.le_of_eq h0) (Nat.zero_le _))
  · -- Another account keeps the nonce it had after the frames.
    have hacc := (sameOutside_deleteMarkedAccounts hdel).getAccount_eq
      (address := address) (by simpa using hmarked)
    rw [hacc, (keeps address).1]
    exact Nat.le_trans (hblock address) (vrun.1.1 address)

end EthLib.Execution.Transactions
