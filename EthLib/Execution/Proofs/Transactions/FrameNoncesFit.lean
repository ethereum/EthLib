module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.NoncesFit

/-!
# Proofs: a frame transaction keeps every nonce at most `2^64 - 1`

EIP-2681 limits every nonce to `2^64 - 1`.

The checks of a frame transaction only read, and each step of its frames keeps the bound.

An approval raises the nonce of the sender only below the greatest sequence, by EIP-8250.

Keyed nonces write storage of the nonce manager, and change no nonce.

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

/-- Every nonce of the state is within the bound, and the state sits on the block `parent`. -/
def FrameNoncesFit (parent : BlockState) (state : TransactionState) : Prop :=
  state.NoncesFit ∧ state.parent = parent

/-- A change that keeps the writes and the block keeps the bound. -/
theorem FrameNoncesFit.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.parent = state.parent)
    (valid : FrameNoncesFit parent state) : FrameNoncesFit parent state' :=
  ⟨NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun address =>
    (h.getAccountOptional hp address).symm) valid.1, hp.trans valid.2⟩

/-- A relation of states that keeps the bound and the block. -/
private def KeepsNonces (a b : TransactionState) : Prop :=
  (a.NoncesFit → b.NoncesFit) ∧ b.parent = a.parent

/-- Each step of a frame transaction keeps every nonce within the bound, and the block. -/
theorem frameSteps_noncesFit (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameNoncesFit parent) where
  read _ valid := ⟨NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) valid.1,
    valid.2⟩
  clearTransient valid :=
    ⟨NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) valid.1, valid.2⟩
  withReads valid _ :=
    ⟨NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) valid.1, valid.2⟩
  claim valid h :=
    FrameNoncesFit.of_sameWrites (proveClaim_sameWrites h).1 (proveClaim_sameWrites h).2.1 valid
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have hp : _ = _ := rel_of_approved (P := fun a b : TransactionState => b.parent = a.parent)
      (fun _ => rfl) (fun hab hbc => hbc.trans hab)
      (fun h => TransactionState.parent_incrementNonce h)
      (fun h => TransactionState.parent_setAccountBalance h)
      (fun h => TransactionState.parent_setStorage h) h
    exact ⟨noncesFit_attemptApproval h valid.1, hp.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsNonces _ _ := framePrepare_rel (R := KeepsNonces) (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨fun v => NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun _ => rfl) v,
        rfl⟩) hprep
    exact ⟨noncesFit_processMessage (keeps.1 valid.1) hrun,
      (parent_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  writePending _ _ _ _ valid :=
    -- The write of pending code only adopts code hashes.
    ⟨TransactionState.writePendingCode_induction (P := TransactionState.NoncesFit) fork valid.1
      (fun t a c _ ht => NoncesFit.of_nonceLe (nonceLe_adoptCode_rev t a c) ht) (fun t ht => ht),
      (TransactionState.parent_writePendingCode fork _).trans valid.2⟩
  setDelegate _ _ valid h :=
    -- A write of code raises no nonce.
    ⟨NoncesFit.of_nonceLe (fun other => by
      obtain ⟨hself, hother⟩ := TransactionState.getAccount_setCode h
      by_cases hne : other = env.tx.sender
      · subst hne
        rw [hself]
        exact Nat.le_refl _
      · unfold TransactionState.getAccount
        rw [hother other hne]
        exact Nat.le_refl _) valid.1,
      (TransactionState.parent_setCode h).trans valid.2⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.trans vpoint.2.symm
    exact ⟨NoncesFit.of_nonceLe (NonceLe.of_getAccountOptional fun address =>
      (TransactionState.getAccountOptional_restoreTxState hp address).symm) vpoint.1, vrun.2⟩

/-- The checks of a frame transaction keep every nonce within the bound, since they only read. -/
theorem checkFrameInclusion_noncesFit {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork} (hfit : state.NoncesFit)
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    included.state.NoncesFit := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites h
  exact (FrameNoncesFit.of_sameWrites hw hp ⟨hfit, rfl⟩ (parent := state.parent)).1

/-- A frame transaction that passes its checks keeps every nonce within the bound. -/
theorem processFrameTransaction_noncesFit {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput} (hfit : block.NoncesFit)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    out.state.NoncesFit := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameNoncesFit block included.state :=
    FrameNoncesFit.of_sameWrites hw hp ⟨hfit, rfl⟩
  -- A credit changes only a balance.
  --
  -- The deletion of the marked accounts lowers nonces only.
  refine ((frameSteps_noncesFit block).processFrameTransaction (fun valid h => ⟨fun address => ?_,
    (TransactionState.parent_createEther h).trans valid.2⟩)
    (fun valid h => ⟨NoncesFit.of_nonceLe (nonce_deleteMarkedAccounts_le h) valid.1,
      (parent_createdAccounts_deleteMarkedAccounts h).1.trans valid.2⟩) h vin).1
  rw [(TransactionState.getAccount_createEther h address).2.1]
  exact valid.1 address

end EthLib.Execution.Transactions
