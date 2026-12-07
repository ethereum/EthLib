module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode

/-!
# Proofs: a frame transaction writes no storage at an address with no account

Each step of a frame transaction keeps a nonce or code wherever the state holds one.

APPROVE writes the slots of the nonce manager for keyed nonces, by EIP-8250.

So a frame transaction with keyed nonces never fails for no account.

This holds when the nonce manager holds a nonce or code before it.

Sources: [EIP-8141][eip-8141], [EIP-8250][eip-8250].

[eip-8141]: https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8141.md#behavior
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

It keeps the block and the validity of the pending code hashes too. -/
theorem frameSteps_hasNonceOrCode (hfork : .spuriousDragon ≤ fork) (K : Prop)
    (parent : BlockState) (address : Address) {blockEnv : BlockEnvironment fork}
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
  writePending _ _ _ _ valid :=
    -- The write adopts pending code hashes, which are valid, so none is empty.
    ⟨pendingCodesValid_writePendingCode valid.1,
      (TransactionState.parent_writePendingCode fork _).trans valid.2.1,
      valid.2.2.imp_right fun v => TransactionState.writePendingCode_induction
        (P := fun t => HasNonceOrCode t address) fork v
        (fun t a c hm ht => (keepsNonceOrCode_adoptCode (valid.1 a c hm).1).2 address ht)
        (fun t ht => ht)⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨pendingCodesValid_restoreTxState hp vpoint.1, vrun.2.1,
      vpoint.2.2.imp_right fun v => (keepsNonceOrCode_of_getAccountOptional
        (TransactionState.getAccountOptional_restoreTxState hp)).2 address v⟩

/-- From Spurious Dragon, a frame transaction that passes its checks keeps a nonce or code.

That holds at every address that has one in the block state. -/
theorem processFrameTransaction_hasNonceOrCode (hfork : .spuriousDragon ≤ fork)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput} {address : Address}
    (hnc : HasNonceOrCode (.ofBlock block) address)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    HasNonceOrCode out.state address := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameHasNonceOrCode False block address included.state :=
    ⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      .inr ((hw.keepsNonceOrCode hp).2 address hnc)⟩
  -- A credit keeps every nonce and code.
  have vout := (frameSteps_hasNonceOrCode hfork False block address).processFrameTransaction
    (fun valid h => ⟨pendingCodesValid_modifyState h valid.1,
      (TransactionState.parent_createEther h).trans valid.2.1,
      valid.2.2.imp_right ((keepsNonceOrCode_createEther h).2 address)⟩) h vin
  exact vout.2.2.resolve_left id

/-- A frame transaction that passes its checks never fails for a storage write with no account.

That holds from Spurious Dragon.

Keyed nonces need a nonce or code at the nonce manager in the block state.

APPROVE writes the slots of the nonce manager for keyed nonces, by EIP-8250.

An abort of the call of a frame is ruled out by the proof for calls. -/
theorem processFrameTransaction_ne_noAccount (hfork : .spuriousDragon ≤ fork)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (ready : env.tx.nonceKeys = [] ∨ HasNonceOrCode (.ofBlock block) NONCE_MANAGER)
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (address : Address) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee included.state
      precompiles ≠ .error (.aborted (.state (.noAccount address))) := by
  intro h
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- With keys, the nonce manager keeps a nonce or code along the transaction.
  let P := FrameHasNonceOrCode (env.tx.nonceKeys = []) block NONCE_MANAGER
  have steps : FrameSteps fork blockEnv env fees.gasPrice precompiles P :=
    frameSteps_hasNonceOrCode hfork _ block NONCE_MANAGER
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
