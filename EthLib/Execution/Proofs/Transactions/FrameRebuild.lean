module

public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Transactions.Rebuild
public import EthLib.Execution.Transactions.FrameInclusion
public import EthLib.Execution.Transactions.FrameProcess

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

/-- Recording the reads of a list of keys of the nonce manager keeps the writes. -/
theorem sameWrites_recordNonceReads (state : TransactionState) (sender : Address) :
    ∀ keys : List U256, SameWrites (recordNonceReads state sender keys) state ∧
      (recordNonceReads state sender keys).parent = state.parent ∧
      (recordNonceReads state sender keys).createdAccounts = state.createdAccounts := by
  intro keys
  induction keys generalizing state with
  | nil => exact ⟨SameWrites.refl _, rfl, rfl⟩
  | cons key keys ih =>
    obtain ⟨hw, hp, hc⟩ := ih (state.recordStorageRead NONCE_MANAGER (nonceSlot sender key))
    exact ⟨hw.trans (SameWrites.recordStorageRead _ _ _), hp, hc⟩

/-- The check of the nonce domain only reads. -/
theorem sameWrites_checkNonceSet {state checked : TransactionState} {tx : FrameTransaction}
    (h : checkNonceSet state tx = .ok checked) :
    SameWrites checked state ∧ checked.parent = state.parent ∧
      checked.createdAccounts = state.createdAccounts := by
  unfold checkNonceSet at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨SameWrites.recordAccountRead _ _, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact sameWrites_recordNonceReads _ _ _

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

/-- The default code of a `VERIFY` frame approves only by an approval. -/
theorem defaultVerifyCode_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {frame : Frame}
    (h : defaultVerifyCode fork state view pool st frame = .approved state' pool' st') :
    ∃ scope, attemptApproval fork state view pool st scope = .approved state' pool' st' := by
  unfold defaultVerifyCode at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact ⟨_, h⟩
      · cases h
    · cases h

/-- From Spurious Dragon, one frame keeps the rebuild property of the loop state.

Keyed nonces need a nonce or code at the nonce manager. -/
theorem executeFrame_rebuildState (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome} (valid : RebuildState fork block run.state)
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block)
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    RebuildState fork block outcome.run.state := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  -- The frame reads its target, then its caller when it sends value.
  have v1 : RebuildState fork block (run.state.recordAccountRead target) :=
    valid.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
  generalize (if frame.mode = FrameMode.sender then env.tx.sender else ENTRY_POINT) = origin at h
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have v2 : RebuildState fork block s2 := by
    subst hs2
    split
    · exact v1.of_sameWrites (SameWrites.recordAccountRead _ _) rfl rfl
    · exact v1
  split at h
  · cases h
    exact valid
  split at h
  · split at h
    · rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := defaultVerifyCode_approved hd
      exact v1.attemptApproval nm ha
    · cases h
      exact v1
    · cases h
      exact v1
    · cases h
  split at h
  · cases h
    exact v2
  split at h
  · split at h
    · cases h
    · cases h
      exact v2.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    -- The message of a frame is a call with no authorization, which runs at its target.
    obtain ⟨vfirst, -, -, hcode⟩ := prepareFirstFrame_rebuildState_of_caller
      (fun _ _ hmem => absurd hmem List.not_mem_nil) v2 (fun _ ht => Option.some.inj ht) hprep
    have vrun := (processMessage_rebuildState hfork vfirst (hcode (Option.some_ne_none _))
      (fun _ hv => by rw [txEnv_prepareFirstFrame hprep] at hv; cases hv; exact nm) hrun).1
    split at h <;>
    · cases h
      exact vrun

/-! ## The loop -/

/-- A rollback keeps the rebuild property that the loop state and the point both have. -/
theorem rebuildState_rollback {block : BlockState} {run : FrameRun} {point : FrameCheckpoint}
    (vrun : RebuildState fork block run.state) (vpoint : RebuildState fork block point.run.state) :
    RebuildState fork block (run.rollback point).state :=
  vpoint.restoreTxState vrun

/-- The loop state, and each point that it can roll back to, have the rebuild property. -/
def FrameLoopRebuild (fork : Fork) (block : BlockState) (loop : FrameLoop) : Prop :=
  RebuildState fork block loop.run.state ∧
    (∀ point, loop.batch = some point → RebuildState fork block point.run.state) ∧
    (∀ point, loop.prefixEnd = some point → RebuildState fork block point.run.state)

/-- From Spurious Dragon, the frames from any index on keep the rebuild property of the loop.

Keyed nonces need a nonce or code at the nonce manager. -/
theorem runFrames_rebuildState (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address}
    (nm : env.tx.nonceKeys = [] ∨ NonceManagerReady block) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      FrameLoopRebuild fork block loop →
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      RebuildState fork block run.state
  | [], _, loop, run, valid, h => by
    cases h
    exact valid.1
  | frame :: rest, index, loop, run, valid, h => by
    rw [runFrames] at h
    -- A frame with the atomic batch flag may open a batch at the loop state.
    have v1 : FrameLoopRebuild fork block (if frame.flags.atomicBatch = true ∧
        loop.batch.isNone = true then { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · refine ⟨valid.1, fun point hp => ?_, valid.2.2⟩
        cases hp
        exact valid.1
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      refine runFrames_rebuildState hfork nm rest (index + 1) _ run ?_ h
      unfold FrameLoopRebuild at v1 ⊢
      split
      · exact v1
      · exact ⟨v1.1, (fun _ hp => nomatch hp), v1.2.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    -- The frame runs after the transient storage goes.
    have vout := executeFrame_rebuildState hfork v1.1.clearTransient nm (mapError_ok_iff.mp hout)
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    -- A failed `ASSERT` frame rolls back to the end of the validation prefix.
    · cases h
      dsimp only [rr]
      split
      · exact rebuildState_rollback vout (v1.2.2 _ ‹_›)
      · exact vout
    refine runFrames_rebuildState hfork nm rest (index + 1) l3 run ?_ h
    unfold FrameLoopRebuild at v1 ⊢
    -- A failed frame of a batch rolls back to the start of the batch.
    have w2 : RebuildState fork block l2.run.state ∧
        (∀ point, l2.batch = some point → RebuildState fork block point.run.state) ∧
        (∀ point, l2.prefixEnd = some point → RebuildState fork block point.run.state) := by
      dsimp only [l2, l1]
      split
      · rename_i point hpoint
        have vback := rebuildState_rollback (point := point) (run := r2) vout (v1.2.1 _ hpoint)
        split
        · split
          · exact ⟨vback, (fun _ hp => nomatch hp), v1.2.2⟩
          · exact ⟨vback, v1.2.1, v1.2.2⟩
        · split
          · exact ⟨vout, (fun _ hp => nomatch hp), v1.2.2⟩
          · exact ⟨vout, v1.2.1, v1.2.2⟩
      · exact ⟨vout, v1.2.1, v1.2.2⟩
    -- The validation prefix may end here, at the loop state.
    dsimp only [l3]
    split
    · refine ⟨w2.1, w2.2.1, fun point hp => ?_⟩
      cases hp
      exact w2.1
    · exact w2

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
    RebuildState fork block out.state := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  -- The loop starts with no batch and no prefix end.
  have vrun : RebuildState fork block run.state := by
    refine runFrames_rebuildState hfork nm _ _ _ run ?_ hrun
    exact ⟨valid, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
  split at h
  · obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    cases h
    -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    exact ((vrun.createEther (mapError_ok_iff.mp hpaid)).1.createEther
      (mapError_ok_iff.mp htipped)).1
  · cases h

end EthLib.Execution.Transactions
