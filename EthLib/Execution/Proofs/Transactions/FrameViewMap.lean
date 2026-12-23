module

public import EthLib.Execution.Proofs.Evm.ViewMap
public import EthLib.Execution.Proofs.Transactions.FrameWitness
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: the frame view after proof replacement

The EVM and the [default code][default] see the same frame parameters and claims.

The [approval checks][approval] see the same scope, target, payer and escrow.

[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code
[approval]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

private theorem proofReplacements_at {fs gs : List Frame}
    (changes : List.Forall₂ ProofReplacement fs gs) (i : Nat) :
    (fs[i]? = none ∧ gs[i]? = none) ∨
      ∃ f g, fs[i]? = some f ∧ gs[i]? = some g ∧ ProofReplacement f g := by
  induction changes generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons head _ ih =>
    cases i with
    | zero => exact .inr ⟨_, _, rfl, rfl, head⟩
    | succ i => exact ih i

private theorem attemptApproval_of_proofReplacements (w : FrameView) {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement w.env.tx.frames frames) (fork : Fork)
    (state : TransactionState) (pool : Nat) (st : FrameTxState) (scope : Nat) :
    attemptApproval fork state
        { w with env := { w.env with tx := { w.env.tx with frames } } } pool st scope =
      attemptApproval fork state w pool st scope := by
  -- Approval reads the flags and resolved target of the current frame.
  rcases proofReplacements_at changes w.index with ⟨h, h'⟩ | ⟨f, g, h, h', change⟩
  · simp only [attemptApproval, FrameView.frame?, h, h']
  · rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;>
      simp only [attemptApproval, FrameView.frame?, h, h'] <;> rfl

private theorem changesForView {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) (w : FrameView) :
    List.Forall₂ ProofReplacement w.env.tx.frames
      (if w.env.tx = tx then frames else w.env.tx.frames) := by
  split
  · subst tx
    exact changes
  · exact List.forall₂_same.mpr fun _ _ => .inl rfl

/-- Change the proof bytes of this transaction at any call depth and leave other views alone. -/
noncomputable def proofViewMap {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames) : ViewMap where
  map w := { w with env := { w.env with tx := { w.env.tx with
    frames := if w.env.tx = tx then frames else w.env.tx.frames } } }
  index_map _ := rfl
  mode_target_map w := by
    rcases proofReplacements_at (changesForView changes w) w.index with
      ⟨h, h'⟩ | ⟨f, g, h, h', change⟩
    · exact .inl ⟨h, h'⟩
    · refine .inr ⟨f, g, h, h', ?_⟩
      rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl⟩
  attemptApproval_map fork state w := by
    exact attemptApproval_of_proofReplacements w (changesForView changes w) fork state
  txParam_map w := by exact txParam_of_proofReplacements w (changesForView changes w)
  frameParam_map w := by exact frameParam_of_proofReplacements w (changesForView changes w)
  frameData_map w := by exact frameData_of_proofReplacements w (changesForView changes w)
  hasClaim_map w a b := by
    simp only [FrameTxEnv.hasClaim, provesClaim_of_proofReplacements w.env
      (changesForView changes w)]
    rfl

/-- On a view of the transaction, the change puts in the new frames and keeps index and receipts. -/
theorem proofViewMap_apply {tx : FrameTransaction} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement tx.frames frames)
    (env : FrameTxEnv) (h : env.tx = tx) (i : Nat) (rs : List FrameReceipt) :
    (proofViewMap changes).map { env, index := i, receipts := rs } =
      { env := { env with tx := { tx with frames } }, index := i, receipts := rs } := by
  simp only [proofViewMap, h, ↓reduceIte]

/-! ## Native operations of the default code -/

variable {env : FrameTxEnv} {frames : List Frame}
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)

include changes

private theorem provesKey_of_proofReplacements (verifier : Address) (key : ByteArray) :
    provesKey { env with tx := { env.tx with frames } } verifier key =
      provesKey env verifier key := by
  simp only [provesKey, provesClaim_of_proofReplacements env changes]
  rfl

private theorem checkAccountKey_of_proofReplacements (fork : Fork) (state : TransactionState)
    (target : Address) (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    checkAccountKey fork state { env with tx := { env.tx with frames } } target gas warm =
      checkAccountKey fork state env target gas warm := by
  simp only [checkAccountKey, provesKey_of_proofReplacements changes]

private theorem senderKeyCheck_of_proofReplacements (fork : Fork) (state : TransactionState)
    (target : Address) (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    senderKeyCheck fork state { env with tx := { env.tx with frames } } target gas warm =
      senderKeyCheck fork state env target gas warm := by
  simp only [senderKeyCheck, FrameTxEnv.provesWordClaim,
    provesClaim_of_proofReplacements env changes, checkAccountKey_of_proofReplacements changes]
  rfl

/-- Proof replacement keeps the result of a native verification and any approval it makes. -/
theorem verifyApproval_of_proofReplacements (fork : Fork) (state : TransactionState)
    (i : Nat) (rs : List FrameReceipt) (pool : Nat) (st : FrameTxState) (frame : Frame)
    (empty : Bool) (check : KeyCheck) :
    verifyApproval fork state
        { env := { env with tx := { env.tx with frames } }, index := i, receipts := rs }
        pool st frame empty check =
      verifyApproval fork state { env, index := i, receipts := rs } pool st frame empty check := by
  have approval := attemptApproval_of_proofReplacements { env, index := i, receipts := rs }
    changes fork state pool st
  simp only [verifyApproval, defaultVerifyCode, FrameTxEnv.provesWordClaim,
    provesClaim_of_proofReplacements env changes, approval]
  rfl

/-- The verification frame reads the same key slots and pays for the same reads. -/
theorem verifyKeyCheck_of_proofReplacements (fork : Fork) (state : TransactionState)
    (frame : Frame) (target : Address) (empty : Bool) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    verifyKeyCheck fork state { env with tx := { env.tx with frames } }
        frame target empty gas warm =
      verifyKeyCheck fork state env frame target empty gas warm := by
  simp only [verifyKeyCheck, checkAccountKey_of_proofReplacements changes]

/-- The vouch operation checks the same sender key and produces the same outcome. -/
theorem executeVouch_of_proofReplacements (fork : Fork) (frame : Frame) (run : FrameRun)
    (target : Address) (access : Nat) (warm : Std.ExtTreeSet Address) :
    executeVouch fork { env with tx := { env.tx with frames } } frame run target access warm =
      executeVouch fork env frame run target access warm := by
  simp only [executeVouch, senderKeyCheck_of_proofReplacements changes]

/-- Proof replacement preserves the stored key check for set-delegate. -/
theorem keyedSetDelegateCheck_of_proofReplacements (fork : Fork) (state : TransactionState)
    (target : Address) (delegate : Option WalletDelegate) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    keyedSetDelegateCheck fork state { env with tx := { env.tx with frames } }
        target delegate gas warm =
      keyedSetDelegateCheck fork state env target delegate gas warm := by
  simp only [keyedSetDelegateCheck, checkAccountKey_of_proofReplacements changes]

/-- Proof replacement preserves the checks of both keys and the outcome of set-key. -/
theorem executeSetKey_of_proofReplacements (fork : Fork) (index : Nat) (frame : Frame)
    (run : FrameRun) (gas : Nat) (warm : Std.ExtTreeSet Address) :
    executeSetKey fork { env with tx := { env.tx with frames } } index frame run gas warm =
      executeSetKey fork env index frame run gas warm := by
  simp only [executeSetKey, prepareSetKey, senderKeyCheck_of_proofReplacements changes,
    provesKey_of_proofReplacements changes]
  rfl

/-- Proof replacement preserves set-delegate for a sender without code. -/
theorem setDelegateOperation_of_proofReplacements (fork : Fork) (state : TransactionState)
    (frame : Frame) (gasLeft pool : Nat) :
    setDelegateOperation fork state { env with tx := { env.tx with frames } } frame gasLeft pool =
      setDelegateOperation fork state env frame gasLeft pool := by
  simp only [setDelegateOperation, FrameTxEnv.provesWordClaim,
    provesClaim_of_proofReplacements env changes]
  rfl

end EthLib.Execution.Transactions
