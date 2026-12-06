module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode

/-!
# Proofs: a frame transaction writes no storage at an address with no account

Each step of a frame transaction keeps a nonce or code wherever the state holds one.

APPROVE writes the slots of the nonce manager for keyed nonces, by EIP-8250.

So a frame transaction with keyed nonces never fails for no account.

This holds when the nonce manager holds a nonce or code before it.

Sources: [EIP-8141][eip-8141], [EIP-8250][eip-8250].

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

/-- The state has a nonce or code at `address`, and sits on the block `parent`. -/
def FrameHasNonceOrCode (parent : BlockState) (address : Address) (state : TransactionState) :
    Prop :=
  HasNonceOrCode state address ∧ state.parent = parent

/-- A relation of states that keeps a nonce or code at `address`, and the block. -/
private def KeepsAt (address : Address) (a b : TransactionState) : Prop :=
  (HasNonceOrCode a address → HasNonceOrCode b address) ∧ b.parent = a.parent

/-- A record of a read keeps a nonce or code at every address, and the block. -/
private theorem keepsAt_read (address : Address) (state : TransactionState) (other : Address) :
    KeepsAt address state (state.recordAccountRead other) :=
  ⟨((SameWrites.recordAccountRead _ _).keepsNonceOrCode rfl).2 address, rfl⟩

/-- From Spurious Dragon, each step of a frame transaction keeps a nonce or code at `address`.

It keeps the block too. -/
theorem frameSteps_hasNonceOrCode (hfork : .spuriousDragon ≤ fork) (parent : BlockState)
    (address : Address) {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameHasNonceOrCode parent address) where
  read other valid := ⟨(keepsAt_read address _ other).1 valid.1, valid.2⟩
  clearTransient valid :=
    ⟨(keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address valid.1, valid.2⟩
  withReads valid _ :=
    ⟨(keepsNonceOrCode_of_getAccountOptional fun _ => rfl).2 address valid.1, valid.2⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    ⟨(hc.1.keepsNonceOrCode hc.2.1).2 address valid.1, hc.2.1.trans valid.2⟩
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsAt address _ _ := rel_of_approved (P := KeepsAt address)
      (fun _ => ⟨id, rfl⟩) (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun h => ⟨(keepsNonceOrCode_incrementNonce h).2 address,
        TransactionState.parent_incrementNonce h⟩)
      (fun h => ⟨(keepsNonceOrCode_setAccountBalance h).2 address,
        TransactionState.parent_setAccountBalance h⟩)
      (fun h => ⟨(keepsNonceOrCode_setStorage h).2 address, TransactionState.parent_setStorage h⟩)
      h
    exact ⟨keeps.1 valid.1, keeps.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsAt address _ _ := framePrepare_rel (R := KeepsAt address)
      (fun _ => ⟨id, rfl⟩) (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (keepsAt_read address) hprep
    exact ⟨(keepsNonceOrCode_processMessage hfork hrun).2 address (keeps.1 valid.1),
      (parent_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.trans vpoint.2.symm
    exact ⟨(keepsNonceOrCode_of_getAccountOptional
      (TransactionState.getAccountOptional_restoreTxState hp)).2 address vpoint.1, vrun.2⟩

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
  have vin : FrameHasNonceOrCode block address included.state :=
    ⟨(hw.keepsNonceOrCode hp).2 address hnc, hp⟩
  -- A credit keeps every nonce and code.
  exact ((frameSteps_hasNonceOrCode hfork block address).processFrameTransaction (fun valid h =>
    ⟨(keepsNonceOrCode_createEther h).2 address valid.1,
      (TransactionState.parent_createEther h).trans valid.2⟩) h vin).1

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
  let P := fun s => env.tx.nonceKeys = [] ∨ FrameHasNonceOrCode block NONCE_MANAGER s
  have steps : FrameSteps fork blockEnv env fees.gasPrice precompiles P := by
    have base := frameSteps_hasNonceOrCode hfork block NONCE_MANAGER (blockEnv := blockEnv)
      (env := env) (gasPrice := fees.gasPrice) (precompiles := precompiles)
    exact {
      read := fun a v => v.imp_right (base.read a)
      clearTransient := fun v => v.imp_right base.clearTransient
      withReads := fun v hr => v.imp_right (base.withReads · hr)
      claim := fun v hc => v.imp_right (base.claim · hc)
      approve := fun he v ha => v.imp_right (base.approve he · ha)
      call := fun v hprep hrun => v.imp_right (base.call · hprep hrun)
      restore := fun vrun vpoint hle => vrun.elim .inl fun vr =>
        vpoint.elim .inl fun vp => .inr (base.restore vr vp hle) }
  have vin : P included.state :=
    ready.imp_right fun hnc => ⟨(hw.keepsNonceOrCode hp).2 _ hnc, hp⟩
  rcases steps.processFrameTransaction_error h vin with
    aborts | ⟨_, _, _, _, -, credited, he⟩
  · rcases aborts with ⟨-, keys, s, vs, absent⟩ | ⟨index, frame, run, s, vs, -,
      ⟨read, prepared, -⟩ | ⟨first, prepared, ran⟩⟩ | ⟨index, frame, run, vs, claimed⟩
    -- An approval aborts only for keyed nonces with no account at the nonce manager.
    · have hnc := (vs.resolve_left keys).1
      unfold HasNonceOrCode TransactionState.getAccount at hnc
      rw [absent] at hnc
      simp [EMPTY_ACCOUNT] at hnc
    · exact prepareFirstFrame_ne_state (fun _ h => by cases h) read prepared
    -- The call of the frame runs its code at its target, and keyed nonces find the manager.
    · have keeps : KeepsAt NONCE_MANAGER _ _ := framePrepare_rel (R := KeepsAt NONCE_MANAGER)
        (fun _ => ⟨id, rfl⟩) (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
        (keepsAt_read NONCE_MANAGER) prepared
      have approve : ApproveHosted fork first.message.txEnv first.state := by
        intro view hview
        rw [txEnv_prepareFirstFrame prepared] at hview
        cases hview
        refine vs.imp id fun v => settled_of_getAccount ?_
        rcases keeps.1 v.1 with hn | hc
        · exact .inl (Nat.pos_iff_ne_zero.mp hn)
        · exact .inr hc
      exact processMessage_ne_noAccount approve (hosts_prepareFirstFrame rfl prepared) address ran
    -- The claim reads code, or calls its verifier at an account with code, in the frame.
    · rcases proveClaim_error claimed with ⟨se, hse, he⟩ |
        ⟨message, substate, meter, held, hframe, -, hcode, ran⟩
      · cases he
        exact getCode_ne_noAccount _ _ _ hse
      · have approve : ApproveHosted fork message.txEnv
            (run.state.recordAccountRead (env.tx.resolveTarget frame)) := by
          intro view hview
          rw [hframe] at hview
          cases hview
          refine vs.imp id fun v => settled_of_getAccount ?_
          rcases (keepsAt_read NONCE_MANAGER _ _).1 v.1 with hn | hc
          · exact .inl (Nat.pos_iff_ne_zero.mp hn)
          · exact .inr hc
        exact processMessage_ne_noAccount approve (fun _ => settled_of_getAccount (.inr hcode))
          address ran
  -- A credit fails only for an overflow of the balance.
  · cases he
    cases TransactionState.error_createEther credited

end EthLib.Execution.Transactions
