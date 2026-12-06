module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.Rebuild
public import EthLib.Execution.Transactions.FrameInclusion

/-!
# Proofs: a frame transaction from Spurious Dragon keeps the rebuild property

The checks of a frame transaction only read the state.

Its frames run in order, and a failed batch or `ASSERT` frame restores an earlier state.

Each frame keeps the rebuild property, and so does each restored state.

The fees at the end only add ether.

Keyed nonces write the storage of the nonce manager, by [EIP-8250][eip-8250].

An approval of EIP-8141 triggers those writes.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#behavior
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-state
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## Reads and transient storage -/

/-- Emptying the transient storage keeps the rebuild property. -/
theorem _root_.EthLib.Execution.Evm.RebuildState.clearTransient {block : BlockState}
    {tx : TransactionState} (valid : RebuildState fork block tx) :
    RebuildState fork block { tx with transientStorage := ∅ } :=
  -- The rebuild property reads no transient storage.
  ⟨⟨valid.parent, valid.code, valid.plain, valid.clears, valid.delegations⟩, valid.created⟩

/-- The checks of a frame transaction keep the rebuild property, since they only read. -/
theorem checkFrameInclusion_rebuildState {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {block : BlockState} {state : TransactionState}
    {tx : FrameTransactions.FrameTransaction} {included : FrameIncluded fork}
    (valid : RebuildState fork block state)
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    RebuildState fork block included.state := by
  unfold checkFrameInclusion at h
  split at h
  · obtain ⟨validation, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨checked, hcheck, h⟩ := bind_ok_iff.mp h
    cases h
    have vread : RebuildState fork block (state.recordAccountRead tx.sender) :=
      valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
    obtain ⟨hw, hp, hc⟩ := sameWrites_checkNonceSet (mapError_ok_iff.mp hcheck)
    exact vread.of_sameWrites hw hp hc
  · cases h

/-! ## One frame -/

/-- An approval keeps the rebuild property, when keyed nonces find the nonce manager ready.

It consumes the nonce domain by EIP-8250, then sets the balance of the payer by EIP-8141. -/
theorem _root_.EthLib.Execution.Evm.RebuildState.attemptApproval {block : BlockState}
    {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat} (valid : RebuildState fork block state)
    (nm : view.env.tx.nonceKeys = [] ∨ NonceManagerReady block)
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    RebuildState fork block state' := by
  rcases attemptApproval_approved h with rfl | ⟨mid, target, value, hcons, hb, -, -⟩
  · exact valid
  -- Keyed nonces need a nonce or code at the nonce manager in the block, so in the state too.
  have hnm : view.env.tx.nonceKeys = [] ∨ HasNonceOrCode state NONCE_MANAGER :=
    nm.imp_right fun nm => Classical.byContradiction fun hnot => (valid.plain _ hnot).1 nm
  exact ((valid.consumeNonceSet hnm hcons).setAccountBalance hb).1

/-- From Spurious Dragon, each step of a frame transaction keeps the rebuild property.

Keyed nonces need a nonce or code at the nonce manager. -/
theorem frameSteps_rebuildState (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address}
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block) :
    FrameSteps fork blockEnv env gasPrice precompiles (RebuildState fork block) where
  read _ valid := valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
  clearTransient valid := valid.clearTransient
  withReads valid _ := valid.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl
  claim valid h :=
    have hc := proveClaim_sameWrites h
    valid.of_sameWrites hc.1 hc.2.1 hc.2.2
  approve henv valid h := valid.attemptApproval (henv ▸ nm) h
  call {index frame run state first ended} valid hprep hrun := by
    -- The message of a frame is a call with no authorization, which runs at its target.
    obtain ⟨vfirst, -, -, hcode⟩ := prepareFirstFrame_rebuildState_of_caller
      (fun _ _ hmem => absurd hmem List.not_mem_nil) valid (fun _ ht => Option.some.inj ht) hprep
    exact (processMessage_rebuildState hfork vfirst (hcode (Option.some_ne_none _))
      (fun _ hv => by rw [txEnv_prepareFirstFrame hprep] at hv; cases hv; exact nm) hrun).1
  restore vrun vpoint _ := vpoint.restoreTxState vrun

/-! ## The transaction -/

/-- From Spurious Dragon, the frames and the fees of a frame transaction keep the rebuild property.

Keyed nonces need a nonce or code at the nonce manager, since an approval writes their slots. -/
theorem processFrameTransaction_rebuildState (hfork : .spuriousDragon ≤ fork)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {block : BlockState} {out : FrameTxOutput}
    (valid : RebuildState fork block state)
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    RebuildState fork block out.state :=
  (frameSteps_rebuildState hfork nm).processFrameTransaction
    (fun valid h => (valid.createEther h).1) h valid

end EthLib.Execution.Transactions
