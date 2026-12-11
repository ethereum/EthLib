module

public import EthLib.Execution.Proofs.Transactions.FrameMarks
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.Fresh

/-!
# Proofs: a frame transaction writes no storage at an address with no account

Each step of a frame transaction keeps a nonce or code wherever the state holds one.

APPROVE writes the slots of the nonce manager for keyed nonces, by EIP-8250.

So a frame transaction with keyed nonces never fails for no account.

This holds when the nonce manager holds a nonce or code before it.

Sources: [EIP-8141][eip-8141], [EIP-8250][eip-8250].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-state
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- The state has valid pending code hashes and sits on the block `parent`.

It also has a nonce or code at `address`, unless `K` holds. -/
def FrameHasNonceOrCode (K : Prop) (parent : BlockState) (address : Address)
    (state : TransactionState) : Prop :=
  PendingCodesValid state ∧ state.parent = parent ∧ (K ∨ HasNonceOrCode state address)

/-- A relation of states that keeps valid pending code hashes, a nonce or code, the block. -/
private def KeepsAt (address : Address) (a b : TransactionState) : Prop :=
  (PendingCodesValid a → PendingCodesValid b) ∧
    (HasNonceOrCode a address → HasNonceOrCode b address) ∧ b.parent = a.parent

/-- A record of a read keeps valid pending code hashes, a nonce or code, and the block. -/
private theorem keepsAt_read (address : Address) (state : TransactionState) (other : Address) :
    KeepsAt address state (state.recordAccountRead other) :=
  ⟨fun v => v, ((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 address, rfl⟩

private theorem KeepsAt.refl (address : Address) (a : TransactionState) : KeepsAt address a a :=
  ⟨id, id, rfl⟩

private theorem KeepsAt.trans {address : Address} {a b c : TransactionState}
    (hab : KeepsAt address a b) (hbc : KeepsAt address b c) : KeepsAt address a c :=
  ⟨fun v => hbc.1 (hab.1 v), fun v => hbc.2.1 (hab.2.1 v), hbc.2.2.trans hab.2.2⟩

/-- From Spurious Dragon, each step of a frame transaction keeps a nonce or code at `address`.

It keeps the block and the validity of the pending code hashes too.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem frameSteps_hasNonceOrCode (hfork : .spuriousDragon ≤ fork) (K : Prop)
    (parent : BlockState) (address : Address) (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameHasNonceOrCode K parent address) where
  read other valid :=
    ⟨valid.1, valid.2.1, valid.2.2.imp_right (keepsAt_read address _ other).2.1⟩
  clearTransient valid :=
    ⟨valid.1, valid.2.1,
      valid.2.2.imp_right ((keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address)⟩
  withReads valid _ :=
    ⟨valid.1, valid.2.1,
      valid.2.2.imp_right ((keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address)⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    ⟨pendingCodesValid_of_codes (proveClaim_pendingCode h)
      (fun hash _ r => by rw [hc.1.getCode hc.2.1]; exact r) valid.1,
      hc.2.1.trans valid.2.1, valid.2.2.imp_right ((hc.1.keepsNonceOrCode hc.2.1).2 address)⟩
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsAt address _ _ := rel_of_approved (P := KeepsAt address)
      (KeepsAt.refl address) (fun hab hbc => hab.trans hbc)
      (fun h => ⟨pendingCodesValid_modifyState h, (keepsNonceOrCode_incrementNonce h).2 address,
        TransactionState.parent_incrementNonce h⟩)
      (fun h => ⟨pendingCodesValid_modifyState h, (keepsNonceOrCode_setAccountBalance h).2 address,
        TransactionState.parent_setAccountBalance h⟩)
      (fun h => ⟨pendingCodesValid_setStorage h, (keepsNonceOrCode_setStorage h).2 address,
        TransactionState.parent_setStorage h⟩)
      h
    exact ⟨keeps.1 valid.1, keeps.2.2.trans valid.2.1, valid.2.2.imp_right keeps.2.1⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsAt address _ _ := framePrepare_rel (R := KeepsAt address)
      (KeepsAt.refl address) (fun hab hbc => hab.trans hbc) (keepsAt_read address) hprep
    exact ⟨pendingCodesValid_processMessage hrun (keeps.1 valid.1),
      (parent_processMessage hrun).trans (keeps.2.2.trans valid.2.1),
      valid.2.2.imp_right fun v =>
        (keepsNonceOrCode_processMessage hfork hrun).2 address (keeps.2.1 v)⟩
  writePending _ _ _ _ valid := by
    refine ⟨pendingCodesValid_writePendingCode valid.1,
      (TransactionState.parent_writePendingCode fork _).trans valid.2.1,
      valid.2.2.imp_right fun v => ?_⟩
    by_cases hlt : fork < .hegota
    · rw [TransactionState.writePendingCode_of_lt _ hlt]
      exact v
    -- The write adopts pending hashes of indicators, so none is the hash of the empty code.
    · exact TransactionState.writePendingCode_induction
        (P := fun t => HasNonceOrCode t address) fork v
        (fun t a c hm ht => (keepsNonceOrCode_adoptCode
          (valid.1.ne_empty (nonempty (Nat.le_of_not_lt hlt)) hm)).2 address ht)
        (fun t ht => ht)
  -- The indicator of EIP-7851 is code, so the account of the write keeps a nonce or code.
  setDelegate hf _ valid h :=
    ⟨pendingCodesValid_setCode h valid.1, (TransactionState.parent_setCode h).trans valid.2.1,
      valid.2.2.imp_right ((keepsNonceOrCode_setCode_of_ne_empty (nonempty hf _) h).2 address)⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨pendingCodesValid_restoreTxState hp vpoint.1, vrun.2.1,
      vpoint.2.2.imp_right fun v => (keepsNonceOrCode_of_getAccountOptional
        (TransactionState.getAccountOptional_restoreTxState hp)).2 address v⟩

/-- From Spurious Dragon, each step keeps a nonce or code at `address`, which it does not create.

A call never creates an account with a nonce or code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem frameSteps_hasNonceOrCode_fresh (hfork : .spuriousDragon ≤ fork) (parent : BlockState)
    (address : Address) (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles fun s =>
      FrameHasNonceOrCode False parent address s ∧ address ∉ s.createdAccounts := by
  have N := frameSteps_hasNonceOrCode (blockEnv := blockEnv) (env := env) (gasPrice := gasPrice)
    (precompiles := precompiles) hfork False parent address nonempty
  exact {
    read a valid := ⟨N.read a valid.1, by simpa using valid.2⟩
    clearTransient valid := ⟨N.clearTransient valid.1, valid.2⟩
    withReads valid h := ⟨N.withReads valid.1 h, valid.2⟩
    claim valid h := ⟨N.claim valid.1 h, fun hm =>
      valid.2 (by rwa [(proveClaim_sameWrites h).2.2] at hm)⟩
    approve henv valid h := ⟨N.approve henv valid.1 h, fun hm => valid.2 (by
      rwa [rel_of_approved (P := fun a b => b.createdAccounts = a.createdAccounts) (fun _ => rfl)
        (fun hab hbc => hbc.trans hab) TransactionState.createdAccounts_modifyState
        TransactionState.createdAccounts_modifyState TransactionState.createdAccounts_setStorage
        h] at hm)⟩
    call {index frame run state first ended} valid hprep hrun := by
      refine ⟨N.call valid.1 hprep hrun, fun hm => ?_⟩
      -- The first frame only records reads, so the account keeps its nonce or code.
      have keeps : KeepsAt address _ _ := framePrepare_rel (R := KeepsAt address)
        (KeepsAt.refl address) (fun hab hbc => hab.trans hbc) (keepsAt_read address) hprep
      have hnc := keeps.2.1 (valid.1.2.2.resolve_left id)
      have fresh1 : address ∉ first.state.createdAccounts := by
        rw [createdAccounts_prepareFirstFrame hprep]
        exact valid.2
      -- A call runs code only at an account that holds code.
      have fr := createsFresh_processMessage hrun fun hs =>
        .inl (codeHash_prepareFirstFrame rfl hprep hs)
      rcases fr.fresh address hm fresh1 with h0 | h0
      · rcases hnc with hn | hc
        · omega
        · exact hc h0.2
      · exact h0.elim
    writePending valid hprep hrun hnone vrun :=
      ⟨N.writePending valid.1 hprep hrun hnone vrun.1, fun hm => vrun.2 (by
        rwa [(TransactionState.writePendingCode_fields fork _).2.2.2.1] at hm)⟩
    setDelegate hf hz valid h := ⟨N.setDelegate hf hz valid.1 h, fun hm =>
      valid.2 (by rwa [TransactionState.createdAccounts_setCode h] at hm)⟩
    restore vrun vpoint g := ⟨N.restore vrun.1 vpoint.1 g, vrun.2⟩ }

/-- A frame transaction that passes its checks keeps a nonce or code.

That holds at every address that has one in the block state.

Such an account is never created, so its frames never mark it for deletion.

No indicator of EIP-7851 may have the hash of the empty code. -/
theorem processFrameTransaction_hasNonceOrCode
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput} {address : Address}
    (hnc : HasNonceOrCode (.ofBlock block) address) (nonempty : IndicatorsNotEmpty)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    HasNonceOrCode out.state address := by
  -- A frame transaction passes its checks only from Hegotá.
  have hfork : .hegota ≤ fork := included.since
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- The checks only read, and create no account.
  have vin : FrameHasNonceOrCode False block address included.state ∧
      address ∉ included.state.createdAccounts :=
    ⟨⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      .inr ((hw.keepsNonceOrCode hp).2 address hnc)⟩, by
        rw [checkFrameInclusion_createdAccounts hcheck]
        simp [TransactionState.ofBlock]⟩
  obtain ⟨run, paid, hrun, -, hpaid, hdel⟩ := processFrameTransaction_eq_ok h
  obtain ⟨-, keeps, -⟩ := hpaid.facts
  -- The frames keep the nonce or code, and never create the account.
  have vrun := (frameSteps_hasNonceOrCode_fresh (Nat.le_trans (by decide) hfork) block
    address fun _ => nonempty).runFrames _ _ _ run hrun (FrameSteps.loopHas_start vin)
  -- The credits keep every nonce and code.
  have vpaid : HasNonceOrCode paid address := by
    unfold HasNonceOrCode
    rw [(keeps address).1, (keeps address).2]
    exact vrun.1.2.2.resolve_left id
  -- The frames mark only created accounts, so the deletion keeps the account.
  have created := (markSteps_created (Nat.le_trans (by decide) hfork)).runFrames
    (Nat.le_trans (by decide) hfork) _ _ _ run hrun (loopMarks_start (fun _ h => nomatch h))
  have hacc := (sameOutside_deleteMarkedAccounts hdel).getAccount_eq
    (address := address) (by simpa using fun mem => vrun.2 (created address mem))
  unfold HasNonceOrCode
  rw [hacc]
  exact vpaid

/-- A frame transaction that passes its checks never fails for a storage write with no account.

That holds from Spurious Dragon.

Keyed nonces need a nonce or code at the nonce manager in the block state.

APPROVE writes the slots of the nonce manager for keyed nonces, by EIP-8250.

An abort of the call of a frame is ruled out by the proof for calls.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem processFrameTransaction_ne_noAccount (hfork : .spuriousDragon ≤ fork)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (ready : env.tx.nonceKeys = [] ∨ HasNonceOrCode (.ofBlock block) NONCE_MANAGER)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (address : Address) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee included.state
      precompiles ≠ .error (.aborted (.state (.noAccount address))) := by
  intro h
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- With keys, the nonce manager keeps a nonce or code along the transaction.
  let P := FrameHasNonceOrCode (env.tx.nonceKeys = []) block NONCE_MANAGER
  have steps : FrameSteps fork blockEnv env fees.gasPrice precompiles P :=
    frameSteps_hasNonceOrCode hfork _ block NONCE_MANAGER nonempty
  have vin : P included.state :=
    ⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      ready.imp_right fun hnc => (hw.keepsNonceOrCode hp).2 _ hnc⟩
  rcases steps.processFrameTransaction_error h vin with
    aborts | ⟨_, _, _, _, -, credited, he⟩
  · rcases aborts with ⟨-, keys, s, vs, absent⟩ | ⟨index, frame, run, s, vs, -,
      ⟨read, prepared, -⟩ | ⟨first, prepared, ran⟩⟩ | ⟨index, frame, run, vs, claimed⟩
    -- An approval aborts only for keyed nonces with no account at the nonce manager.
    · have hnc := vs.2.2.resolve_left keys
      unfold HasNonceOrCode TransactionState.getAccount at hnc
      rw [absent] at hnc
      simp [EMPTY_ACCOUNT] at hnc
    · exact prepareFirstFrame_ne_state (fun _ h => by cases h) read prepared
    -- The call of the frame runs its code at its target, and keyed nonces find the manager.
    · have keeps : KeepsAt NONCE_MANAGER _ _ := framePrepare_rel (R := KeepsAt NONCE_MANAGER)
        (KeepsAt.refl NONCE_MANAGER) (fun hab hbc => hab.trans hbc)
        (keepsAt_read NONCE_MANAGER) prepared
      have approve : ApproveHosted fork first.message.txEnv first.state := by
        intro view hview
        rw [txEnv_prepareFirstFrame prepared] at hview
        cases hview
        refine vs.2.2.imp id fun v => settled_of_getAccount ?_
        rcases keeps.2.1 v with hn | hc
        · exact .inl (Nat.pos_iff_ne_zero.mp hn)
        · exact .inr hc
      exact processMessage_ne_noAccount approve (hosts_prepareFirstFrame rfl prepared) address ran
    -- The claim reads code, or calls its verifier at an account with code, in the frame.
    · rcases proveClaim_error claimed with ⟨se, hse, he⟩ |
        ⟨code, hcode, -, ran⟩
      · cases he
        exact getCode_ne_noAccount _ _ _ hse
      · have approve : ApproveHosted fork
            (proofMessage fork blockEnv env fees.gasPrice precompiles index frame run code).txEnv
            (run.state.recordAccountRead (env.tx.resolveTarget frame)) := by
          intro view hview
          rw [(proofMessage_fields code).1] at hview
          cases hview
          refine vs.2.2.imp id fun v => settled_of_getAccount ?_
          rcases (keepsAt_read NONCE_MANAGER _ _).2.1 v with hn | hc
          · exact .inl (Nat.pos_iff_ne_zero.mp hn)
          · exact .inr hc
        exact processMessage_ne_noAccount approve (fun _ => settled_of_getAccount (.inr hcode))
          address ran
  -- A credit fails only for an overflow of the balance.
  · cases he
    cases TransactionState.error_createEther credited

end EthLib.Execution.Transactions
