module

public import EthLib.Execution.Proofs.Transactions.FrameMarks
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

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-state
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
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

/-! ## The pending code hashes -/

/-- From Hegotá, each pending code hash is valid, and its code is no delegation indicator. -/
abbrev PendingRebuild (fork : Fork) (tx : TransactionState) : Prop :=
  .hegota ≤ fork → PendingCodesValid tx ∧ PendingApart tx

/-- A state with no pending code hash has the property. -/
theorem pendingRebuild_of_pendingCode_eq_empty {tx : TransactionState}
    (h : tx.pendingCode = ∅) : PendingRebuild fork tx :=
  fun _ => ⟨pendingCodesValid_of_pendingCode_eq_empty h, fun _ _ hp => by simp [h] at hp⟩

/-- The same pending code hashes and the same codes keep the property. -/
private theorem PendingRebuild.of_same {tx tx' : TransactionState}
    (hp : tx'.pendingCode = tx.pendingCode) (hc : ∀ hash, tx'.getCode hash = tx.getCode hash)
    (h : PendingRebuild fork tx) : PendingRebuild fork tx' := fun hf =>
  ⟨pendingCodesValid_of_codes hp (fun hash _ read => (hc hash).trans read) (h hf).1,
    PendingApart.of_same hp hc (h hf).2⟩

/-- A change of one account keeps the property. -/
private theorem PendingRebuild.modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx')
    (v : PendingRebuild fork tx) : PendingRebuild fork tx' :=
  v.of_same (TransactionState.pendingCode_modifyState h)
    (congrFun (TransactionState.getCode_modifyState h))

/-- A write of code that is no delegation of EIP-7702 keeps the property. -/
private theorem PendingRebuild.setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (hcode : isValidDelegation code = false)
    (h : tx.setCode fork address code = .ok tx') (v : PendingRebuild fork tx) :
    PendingRebuild fork tx' := fun hf =>
  ⟨pendingCodesValid_setCode h (v hf).1, fun a codeHash hpend stored hread => by
    rw [TransactionState.pendingCode_setCode h] at hpend
    by_cases hk : codeHash = keccak256 code
    -- The code under the hash of the new code is that code, or the empty code.
    · by_cases he : codeHash = EMPTY_CODE_HASH
      · rw [he, getCode_empty_hash] at hread
        cases hread
        exact isValidDelegation_empty
      · rw [hk, TransactionState.getCode_setCode_self h fun e => he (hk.trans e)] at hread
        cases hread
        exact hcode
    · rw [TransactionState.getCode_setCode_of_ne h hk] at hread
      exact (v hf).2 a codeHash hpend stored hread⟩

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

From Hegotá, it also keeps each pending code hash valid and apart from the indicators.

Keyed nonces need a nonce or code at the nonce manager.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem frameSteps_rebuildState (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address}
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    FrameSteps fork blockEnv env gasPrice precompiles
      (fun s => RebuildState fork block s ∧ PendingRebuild fork s) where
  read _ valid := ⟨valid.1.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl,
    valid.2.of_same rfl fun _ => rfl⟩
  clearTransient valid := ⟨valid.1.clearTransient, valid.2.of_same rfl fun _ => rfl⟩
  withReads valid _ := ⟨valid.1.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl,
    valid.2.of_same rfl fun _ => rfl⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    ⟨valid.1.of_sameWrites hc.1 hc.2.1 hc.2.2, valid.2.of_same (proveClaim_pendingCode h)
      fun _ => by simp only [TransactionState.getCode, hc.1.codeWrites, hc.2.1]⟩
  approve henv valid h := by
    refine ⟨valid.1.attemptApproval (henv ▸ nm) h, ?_⟩
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    exact rel_of_approved (P := fun a b => PendingRebuild fork a → PendingRebuild fork b)
      (fun _ => id) (fun hab hbc v => hbc (hab v)) (fun h => PendingRebuild.modifyState h)
      (fun h => PendingRebuild.modifyState h)
      (fun h => PendingRebuild.of_same (by
        unfold TransactionState.setStorage at h
        split at h <;> cases h <;> rfl) (TransactionState.getCode_setStorage h)) h valid.2
  call {index frame run state first ended} valid hprep hrun := by
    -- The message of a frame is a call with no authorization, which runs at its target.
    obtain ⟨vfirst, -, -, hcode⟩ := prepareFirstFrame_rebuildState_of_caller
      (fun _ _ hmem => absurd hmem List.not_mem_nil) valid.1 (fun _ ht => Option.some.inj ht)
      hprep
    refine ⟨(processMessage_rebuildState hfork vfirst (hcode (Option.some_ne_none _))
      (fun _ hv => by rw [txEnv_prepareFirstFrame hprep] at hv; cases hv; exact nm) hrun).1,
      fun hf => ?_⟩
    -- The first frame only records reads, so it keeps the pending code hashes and every code.
    have pfirst : PendingRebuild fork first.state :=
      framePrepare_rel (R := fun a b => PendingRebuild fork a → PendingRebuild fork b)
        (fun _ => id) (fun hab hbc v => hbc (hab v))
        (fun _ _ v => v.of_same rfl fun _ => rfl) hprep valid.2
    exact ⟨pendingCodesValid_processMessage hrun (pfirst hf).1,
      PendingApart.processMessage hf hrun (pfirst hf).2⟩
  -- From Hegotá, the write leaves no pending code hash.
  writePending {index frame run state first ended} _ _ _ _ vrun := by
    refine ⟨vrun.1.writePendingCode_of vrun.2 nonempty, fun hf => ?_⟩
    have hempty : (ended.val.state.writePendingCode fork).pendingCode = ∅ := by
      have hn : ¬fork < .hegota := Nat.not_lt_of_le hf
      simp [TransactionState.writePendingCode, hn]
    exact pendingRebuild_of_pendingCode_eq_empty hempty hf
  -- The indicator of EIP-7851 is no delegation of EIP-7702.
  setDelegate {state state' delegate} hf _ valid h :=
    have hind : isValidDelegation (ecdsaDisabledIndicator delegate) = false :=
      isValidDelegation_eq_false_of_isEcdsaDisabledDelegation
        (isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate)
    ⟨valid.1.setCode_ecdsaDisabledIndicator hf (nonempty hf delegate) h,
      PendingRebuild.setCode hind h valid.2⟩
  restore {state point} vrun vpoint _ :=
    have hpar := vrun.1.parent.trans vpoint.1.parent.symm
    ⟨vpoint.1.restoreTxState vrun.1,
      PendingRebuild.of_same (tx := point) rfl (TransactionState.getCode_restoreTxState hpar)
        vpoint.2⟩

/-! ## The transaction -/

/-- From Cancun, a frame transaction keeps the rebuild property.

Its frames and its fees keep it, and so does the deletion of the accounts that its frames marked.

Keyed nonces need a nonce or code at the nonce manager, since an approval writes their slots.

From Hegotá, the state must hold no pending code hash.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem processFrameTransaction_rebuildState (hfork : .dencun ≤ fork)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {block : BlockState} {out : FrameTxOutput}
    (valid : RebuildState fork block state)
    (hpending : .hegota ≤ fork → state.pendingCode = ∅)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    RebuildState fork block out.state := by
  have steps := frameSteps_rebuildState (blockEnv := blockEnv) (env := env)
    (gasPrice := fees.gasPrice) (precompiles := precompiles) (Nat.le_trans (by decide) hfork) nm
    nonempty
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have vrun := (steps.runFrames _ _ _ run hrun (FrameSteps.loopHas_start
    ⟨valid, fun hf => pendingRebuild_of_pendingCode_eq_empty (hpending hf) hf⟩)).1
  -- The frames mark only accounts that the transaction created.
  have created := (markSteps_created hfork).runFrames hfork _ _ _ run hrun
    (loopMarks_start (fun _ h => nomatch h))
  split at h
  · obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, hd, h⟩ := bind_ok_iff.mp h
    cases h
    have hmid := mapError_ok_iff.mp hmid
    have htipped := mapError_ok_iff.mp htipped
    have hd := mapError_ok_iff.mp hd
    -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    have vtipped : RebuildState fork block tipped :=
      ((vrun.createEther hmid).1.createEther htipped).1
    have hcreated : tipped.createdAccounts = run.state.createdAccounts := by
      rw [TransactionState.createdAccounts_modifyState htipped,
        TransactionState.createdAccounts_modifyState hmid]
    -- A created account had no nonce or code in the block, so its deletion keeps the property.
    exact { toRebuildEnd := deleteMarkedAccounts_rebuildEnd vtipped.toRebuildEnd
              (fun a ha => vtipped.created a (hcreated ▸ created a ha)) hd
            created := fun a ha =>
              vtipped.created a ((parent_createdAccounts_deleteMarkedAccounts hd).2 ▸ ha) }
  · cases h

end EthLib.Execution.Transactions
