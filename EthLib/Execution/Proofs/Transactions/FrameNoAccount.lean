module

public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.Fresh

/-!
# Proofs: a frame transaction writes no storage at an address with no account

Each step of a frame transaction keeps a nonce or code wherever the state holds one.

A frame transaction never fails for no account, whatever state it starts from.

Sources: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- The state has valid pending code hashes and sits on the block `parent`.

It also has a nonce or code at `address`. -/
def FrameHasNonceOrCode (parent : BlockState) (address : Address)
    (state : TransactionState) : Prop :=
  PendingCodesValid state ∧ state.blockState = parent ∧ HasNonceOrCode state address

/-- A relation of states that keeps valid pending code hashes, a nonce or code, the block. -/
private def KeepsAt (address : Address) (a b : TransactionState) : Prop :=
  (PendingCodesValid a → PendingCodesValid b) ∧
    (HasNonceOrCode a address → HasNonceOrCode b address) ∧ b.blockState = a.blockState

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
theorem frameSteps_hasNonceOrCode (hfork : .spuriousDragon ≤ fork) (parent : BlockState)
    (address : Address) (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameHasNonceOrCode parent address) where
  read other valid :=
    ⟨valid.1, valid.2.1, (keepsAt_read address _ other).2.1 valid.2.2⟩
  storageRead _ _ valid := valid
  vouch _ _ _ valid := valid
  clearTransient valid :=
    ⟨valid.1, valid.2.1,
      (keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address valid.2.2⟩
  withReads valid _ :=
    ⟨valid.1, valid.2.1,
      (keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address valid.2.2⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    ⟨pendingCodesValid_of_codes (proveClaim_pendingCode h)
      (fun hash _ r => by rw [hc.1.getCode hc.2.1]; exact r) valid.1,
      hc.2.1.trans valid.2.1, (hc.1.keepsNonceOrCode hc.2.1).2 address valid.2.2⟩
  approve _ valid h := by
    -- An approval raises a nonce and sets a balance.
    have keeps : KeepsAt address _ _ := rel_of_approved_guarded (P := KeepsAt address)
      (KeepsAt.refl address) (fun hab hbc => hab.trans hbc)
      (fun guard h => ⟨pendingCodesValid_modifyState h,
        (keepsNonceOrCode_incrementNonce guard h).2 address,
        TransactionState.blockState_incrementNonce h⟩)
      (fun h => ⟨pendingCodesValid_modifyState h, (keepsNonceOrCode_setAccountBalance h).2 address,
        TransactionState.blockState_setAccountBalance h⟩)
      h
    exact ⟨keeps.1 valid.1, keeps.2.2.trans valid.2.1, keeps.2.1 valid.2.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsAt address _ _ := framePrepare_rel (R := KeepsAt address)
      (KeepsAt.refl address) (fun hab hbc => hab.trans hbc) (keepsAt_read address) hprep
    exact ⟨pendingCodesValid_processMessage hrun (keeps.1 valid.1),
      (blockState_processMessage hrun).trans (keeps.2.2.trans valid.2.1),
      (keepsNonceOrCode_processMessage hfork hrun).2 address (keeps.2.1 valid.2.2)⟩
  writePending _ _ _ _ valid := by
    refine ⟨pendingCodesValid_writePendingCode valid.1,
      (TransactionState.blockState_writePendingCode fork _).trans valid.2.1,
      ?_⟩
    have v := valid.2.2
    by_cases hlt : fork < .hegota
    · rw [TransactionState.writePendingCode_of_lt _ hlt]
      exact v
    -- The write adopts pending hashes of indicators, so none is the hash of the empty code.
    · exact TransactionState.writePendingCode_induction
        (P := fun t => HasNonceOrCode t address) fork v
        (fun t a c hm ht => (keepsNonceOrCode_adoptCode
          (valid.1.ne_empty (nonempty (Nat.le_of_not_lt hlt)) hm)).2 address ht)
        (fun t ht => ht)
  setKeyWord _ _ _ valid h :=
    ⟨pendingCodesValid_setStorage h valid.1,
      (TransactionState.blockState_setStorage h).trans valid.2.1,
      (keepsNonceOrCode_setStorage h).2 address valid.2.2⟩
  -- The indicator of EIP-7851 is code, so the account of the write keeps a nonce or code.
  setDelegate hf _ valid h :=
    ⟨pendingCodesValid_setCode h valid.1, (TransactionState.blockState_setCode h).trans valid.2.1,
      (keepsNonceOrCode_setCode_of_ne_empty (nonempty hf _) h).2 address valid.2.2⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨pendingCodesValid_restoreTxState hp vpoint.1, vrun.2.1,
      (keepsNonceOrCode_of_getAccountOptional
        (TransactionState.getAccountOptional_restoreTxState hp)).2 address vpoint.2.2⟩

/-- From Spurious Dragon, each step keeps a nonce or code at `address`, which it does not create.

A call never creates an account with a nonce or code.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem frameSteps_hasNonceOrCode_fresh (hfork : .spuriousDragon ≤ fork) (parent : BlockState)
    (address : Address) (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles fun s =>
      FrameHasNonceOrCode parent address s ∧ address ∉ s.createdAccounts := by
  have N := frameSteps_hasNonceOrCode (blockEnv := blockEnv) (env := env) (gasPrice := gasPrice)
    (precompiles := precompiles) hfork parent address nonempty
  exact {
    read a valid := ⟨N.read a valid.1, by simpa using valid.2⟩
    storageRead a key valid := ⟨N.storageRead a key valid.1, valid.2⟩
    vouch a key value valid := ⟨N.vouch a key value valid.1, valid.2⟩
    clearTransient valid := ⟨N.clearTransient valid.1, valid.2⟩
    withReads valid h := ⟨N.withReads valid.1 h, valid.2⟩
    claim valid h := ⟨N.claim valid.1 h, fun hm =>
      valid.2 (by rwa [(proveClaim_sameWrites h).2.2] at hm)⟩
    approve henv valid h := ⟨N.approve henv valid.1 h, fun hm => valid.2 (by
      rwa [rel_of_approved (P := fun a b => b.createdAccounts = a.createdAccounts) (fun _ => rfl)
        (fun hab hbc => hbc.trans hab) TransactionState.createdAccounts_modifyState
        TransactionState.createdAccounts_modifyState h] at hm)⟩
    call {index frame run state first ended} valid hprep hrun := by
      refine ⟨N.call valid.1 hprep hrun, fun hm => ?_⟩
      -- The first frame only records reads, so the account keeps its nonce or code.
      have keeps : KeepsAt address _ _ := framePrepare_rel (R := KeepsAt address)
        (KeepsAt.refl address) (fun hab hbc => hab.trans hbc) (keepsAt_read address) hprep
      have hnc := keeps.2.1 valid.1.2.2
      have fresh1 : address ∉ first.state.createdAccounts := by
        rw [createdAccounts_prepareFirstFrame hprep]
        exact valid.2
      -- A call runs code only at an account that holds code.
      have fr := createsFresh_processMessage hrun fun hs =>
        .inl (codeHash_prepareFirstFrame rfl hprep hs)
      rcases fr.fresh address hm fresh1 with h0 | h0
      · rcases hnc with hn | hc
        · rw [h0.1] at hn
          exact absurd hn (by decide)
        · exact hc h0.2
      · exact h0.elim
    writePending valid hprep hrun hnone vrun :=
      ⟨N.writePending valid.1 hprep hrun hnone vrun.1, fun hm => vrun.2 (by
        rwa [(TransactionState.writePendingCode_fields fork _).2.2.2.1] at hm)⟩
    setKeyWord hf host read valid h := ⟨N.setKeyWord hf host read valid.1 h, fun hm =>
      valid.2 (by rwa [TransactionState.createdAccounts_setStorage h] at hm)⟩
    setDelegate hf hz valid h := ⟨N.setDelegate hf hz valid.1 h, fun hm =>
      valid.2 (by rwa [TransactionState.createdAccounts_setCode h] at hm)⟩
    restore vrun vpoint g := ⟨N.restore vrun.1 vpoint.1 g, vrun.2⟩ }

/-- A frame transaction that passes its checks keeps a nonce or code.

That holds at every address that has one in the block state.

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
  have vin : FrameHasNonceOrCode block address included.state ∧
      address ∉ included.state.createdAccounts :=
    ⟨⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      (hw.keepsNonceOrCode hp).2 address hnc⟩, by
        rw [checkFrameInclusion_createdAccounts hcheck]
        simp [TransactionState.ofBlock]⟩
  obtain ⟨run, hrun, -, hpaid⟩ := processFrameTransaction_eq_ok h
  obtain ⟨-, keeps, -⟩ := hpaid.facts
  -- The frames keep the nonce or code, and never create the account.
  have vrun := (frameSteps_hasNonceOrCode_fresh (Nat.le_trans (by decide) hfork) block
    address fun _ => nonempty).runFrames _ _ _ run hrun (FrameSteps.loopHas_start vin)
  -- The credits keep every nonce and code.
  unfold HasNonceOrCode
  rw [(keeps address).1, (keeps address).2]
  exact vrun.1.2.2

/-- A frame transaction never fails for a storage write with no account.

An abort of the call of a frame is ruled out by the proof for calls. -/
theorem processFrameTransaction_ne_noAccount
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {state : TransactionState} (address : Address) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles ≠ .error (.aborted (.state (.noAccount address))) := by
  intro h
  rcases FrameSteps.always.processFrameTransaction_error h trivial with
    aborts | ⟨_, _, _, _, -, credited, he⟩
  · rcases aborts with ⟨index, frame, run, s, -, -,
      ⟨read, prepared, -⟩ | ⟨first, prepared, ran⟩⟩ | ⟨index, frame, run, -, claimed⟩
    · exact prepareFirstFrame_ne_state (fun _ h => by cases h) read prepared
    -- The call of the frame runs its code at its target.
    · exact processMessage_ne_noAccount (hosts_prepareFirstFrame rfl prepared) address ran
    -- The claim reads code, or calls its verifier at an account with code, in the frame.
    · rcases proveClaim_error claimed with ⟨se, hse, he⟩ |
        ⟨code, hcode, -, ran⟩
      · cases he
        exact getCode_ne_noAccount _ _ _ hse
      · exact processMessage_ne_noAccount (fun _ => settled_of_getAccount (.inr hcode))
          address ran
  -- A credit fails only for an overflow of the balance.
  · cases he
    cases TransactionState.error_createEther credited

end EthLib.Execution.Transactions
