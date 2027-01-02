module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.Transactions.DefaultVerify
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.Noninterference
public import EthLib.Execution.Proofs.Transactions.SetDelegate
public import EthLib.Execution.Proofs.Transactions.SetKey
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: a property of the state that each step of a frame transaction keeps

The checks of a frame transaction only read.

Its frames then change the state by a few kinds of step.

It records reads and empties the transient storage.

It proves the claim of a proof frame, which only records reads.

It writes an indicator, a vouch or the words of the sender's key through the default code.

A frame can approve a scope or run a call.

A failed batch restores the earlier state.

A property that each of these steps keeps holds at the end of the frames.

It holds at the end of the transaction when the two credits of ether at the end also keep it.

Each abort of the frames comes from one of these steps, on a state with the property.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## The checks -/


/-- The checks of a frame transaction only read, so they keep the writes and the block. -/
theorem checkFrameInclusion_sameWrites {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    SameWrites included.state state ∧ included.state.blockState = state.blockState := by
  rw [checkFrameInclusion_state h]
  exact ⟨SameWrites.recordAccountRead _ _, rfl⟩

/-- The checks of a frame transaction keep the created accounts. -/
theorem checkFrameInclusion_createdAccounts {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    included.state.createdAccounts = state.createdAccounts := by
  rw [checkFrameInclusion_state h]
  rfl

/-- The checks of a frame transaction keep the pending code hashes. -/
theorem checkFrameInclusion_pendingCode {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    included.state.pendingCode = state.pendingCode := by
  rw [checkFrameInclusion_state h]
  rfl

/-- The checks of a frame transaction only add reads. -/
theorem checkFrameInclusion_readsMore {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    state.ReadsMore included.state := by
  rw [checkFrameInclusion_state h]
  exact TransactionState.ReadsMore.recordAccountRead _ _

/-! ## The steps -/

/-- The default code of a `VERIFY` frame approves only by an approval. -/
theorem defaultVerifyCode_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {frame : Frame}
    (h : defaultVerifyCode fork state view pool st frame = .approved state' pool' st') :
    ∃ scope, attemptApproval fork state view pool st scope = .approved state' pool' st' :=
  ⟨_, (defaultVerifyCode_eq_approved_iff.mp h).2.2.2⟩

/-- Approval by either form of the default code requires the approval step itself. -/
theorem verifyApproval_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {frame : Frame} {empty : Bool} {check : KeyCheck}
    (h : verifyApproval fork state view pool st frame empty check = .approved state' pool' st') :
    ∃ scope, attemptApproval fork state view pool st scope = .approved state' pool' st' := by
  unfold verifyApproval at h
  split at h
  · exact defaultVerifyCode_approved h
  split at h <;> first | cases h | exact ⟨_, h⟩

/-- An account without code refuses `VERIFY` without its secp256k1 claim.

A claim of another verifier, such as the leanSPHINCS one, does not count. -/
theorem defaultVerifyCode_refused_of_provesWordClaim_eq_false {state : TransactionState}
    {view : FrameView} {pool : Nat} {st : FrameTxState} {frame : Frame}
    (h : view.env.provesWordClaim SECP256K1_VERIFIER.toU256 (view.env.tx.resolveTarget frame).toU256
      (U256.fromBeBytes view.env.signatureHash) = false) :
    defaultVerifyCode fork state view pool st frame = .refused :=
  defaultVerifyCode_eq_refused_iff.mpr (.inr (.inr (.inl h)))

/-- The first state of the call of a frame, when the call of the frame at `index` starts. -/
abbrev framePrepare (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) (state : TransactionState) :
    Except (EvmError × TransactionState) (FirstFrame fork FrameGasMeter) :=
  prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat
    (frameCall fork blockEnv env gasPrice precompiles index frame run).1 state
    (frameCall fork blockEnv env gasPrice precompiles index frame run).2 []
    ((∅ : Std.ExtTreeSet Address).insert env.tx.sender)

/-- The call of a frame starts with the approval context of the loop and a view of the frame. -/
theorem framePrepare_frame {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {run : FrameRun}
    {state : TransactionState} {first : FirstFrame fork FrameGasMeter}
    (h : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first) :
    first.substate.frame = run.st ∧
      first.message.txEnv.frame = some { env, index, receipts := run.receipts } := by
  refine ⟨?_, by rw [txEnv_prepareFirstFrame h]; rfl⟩
  have htarget : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (env.tx.resolveTarget frame) := rfl
  obtain ⟨_, -, _, _, _, -, -, -, ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ :=
    prepareFirstFrame_call_eq_ok htarget h <;>
  rfl

/-- The first frame of the call of a frame only records reads, since it has no authorization.

So it keeps a reflexive and transitive relation that holds of each record of a read. -/
theorem framePrepare_rel {R : TransactionState → TransactionState → Prop}
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (read : ∀ s a, R s (s.recordAccountRead a)) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {state : TransactionState}
    {first : FirstFrame fork FrameGasMeter}
    (h : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first) :
    R state first.state := by
  have htarget : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (env.tx.resolveTarget frame) := rfl
  obtain ⟨done, hdone, read0, _, _, hread, -, -, hframe⟩ := prepareFirstFrame_call_eq_ok htarget h
  -- With no authorization, the delegations keep the state.
  have hdone' : done.state = state := by
    unfold applyAuthorizations at hdone
    cases hdone
    rfl
  have base : R state read0 := by
    rw [hread, hdone']
    split
    · exact read _ _
    · exact refl _
  rcases hframe with ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩
  · exact trans base (read _ _)
  · exact trans (trans base (read _ _)) (read _ _)

/-- The claim of a proof frame only adds reads to the loop state. -/
theorem proveClaim_readsMore {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {holds : Bool} {state : TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state)) :
    run.state.ReadsMore state := by
  unfold proveClaim at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  -- Each branch keeps the state, records the read of the verifier, or copies the reads of its run.
  all_goals try first
    | cases h; done
    | cases h; exact .refl _
    | cases h; exact .recordAccountRead _ _
  rename_i hrun
  cases h
  have hr := readsLe_processMessage hrun
  exact (TransactionState.ReadsMore.recordAccountRead _ _).trans
    ⟨rfl, hr.accountReads, hr.storageReads⟩

/-- A property `P` of the state that each step of the frame transaction with `env` keeps. -/
structure FrameSteps (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (P : TransactionState → Prop) :
    Prop where
  /-- A record of a read keeps it. -/
  read : ∀ {state : TransactionState} (address : Address), P state →
    P (state.recordAccountRead address)
  /-- The default code can read the storage of a keyed account. -/
  storageRead : ∀ {state : TransactionState} (address : Address) (key : Bytes32), P state →
    P (state.recordStorageRead address key)
  /-- The default code can set or clear one vouch of an account. -/
  vouch : ∀ {state : TransactionState} (address : Address) (key : Bytes32) (value : U256), P state →
    P (state.setVouchStorage address key value)
  /-- Emptying the transient storage keeps it. -/
  clearTransient : ∀ {state : TransactionState}, P state →
    P { state with transientStorage := ∅ }
  /-- The reads of a call of a frame that failed to start stay, and keep it. -/
  withReads : ∀ {index : Nat} {frame : Frame} {run : FrameRun} {state read : TransactionState}
    {e : EvmError}, P state →
    framePrepare fork blockEnv env gasPrice precompiles index frame run state = .error (e, read) →
    P (state.withReadsOf read)
  /-- The claim of a proof frame keeps it. -/
  claim : ∀ {index : Nat} {frame : Frame} {run : FrameRun} {holds : Bool}
    {state : TransactionState}, P run.state →
    proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state) →
    P state
  /-- An approval of the transaction keeps it. -/
  approve : ∀ {state state' : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}, view.env = env → P state →
    attemptApproval fork state view pool st scope = .approved state' pool' st' → P state'
  /-- The call of a frame keeps it. -/
  call : ∀ {index : Nat} {frame : Frame} {run : FrameRun} {state : TransactionState}
    {first : FirstFrame fork FrameGasMeter} {ended}, P state →
    framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first →
    processMessage fork first.message first.state first.substate first.meter first.held =
      .ok ended →
    P ended.val.state
  /-- The write of the pending code hashes after a call of a frame that succeeds keeps it. -/
  writePending : ∀ {index : Nat} {frame : Frame} {run : FrameRun} {state : TransactionState}
    {first : FirstFrame fork FrameGasMeter} {ended}, P state →
    framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first →
    processMessage fork first.message first.state first.substate first.meter first.held =
      .ok ended →
    ended.val.error = none → P ended.val.state →
    P (ended.val.state.writePendingCode fork)
  /-- An indicator written by set-delegate or set-key preserves the property. -/
  setDelegate : ∀ {state state' : TransactionState} {delegate : Address}, .hegota ≤ fork →
    delegate ≠ NULL_ADDRESS → P state →
    state.setCode fork env.tx.sender (ecdsaDisabledIndicator delegate) = .ok state' → P state'
  /-- Set-key writes the words of the key to slots it has read at the sender. -/
  setKeyWord : ∀ {state state' : TransactionState} {slot : Bytes32} {word : U256},
    .hegota ≤ fork →
    (IndicatorsNotEmpty → (state.getAccount env.tx.sender).codeHash ≠ EMPTY_CODE_HASH) →
    slot ∈ state.storageReads.getD env.tx.sender ∅ → P state →
    state.setStorage env.tx.sender slot word = .ok state' → P state'
  /-- A rollback to an earlier state with the property, from a state with it, keeps it.

  The state holds every read of the earlier one. -/
  restore : ∀ {state point : TransactionState}, P state → P point → point.ReadsLe state →
    P (state.restoreTxState point)

/-- What the loop records after a frame. -/
def FrameOutcome.record (o : FrameOutcome) : FrameRun :=
  { o.run with
    receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
    st := { o.run.st with refunds := ∅ }
    journal := { o.run.journal with refund := o.run.journal.refund + o.refund } }

/-- An `if` equals one of its two branches. -/
theorem frameResult_cases {α : Sort _} {c : Prop} [Decidable c]
    {yes no result : α} (h : (if c then yes else no) = result) :
    (c ∧ yes = result) ∨ (¬c ∧ no = result) := by
  by_cases selected : c
  · rw [ite_eq_left selected] at h
    exact .inl ⟨selected, h⟩
  · rw [ite_eq_right selected] at h
    exact .inr ⟨selected, h⟩

namespace FrameSteps

variable {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address} {P : TransactionState → Prop}

/-- Every step keeps the property that always holds. -/
theorem always : FrameSteps fork blockEnv env gasPrice precompiles fun _ => True where
  read _ _ := trivial
  storageRead _ _ _ := trivial
  vouch _ _ _ _ := trivial
  clearTransient _ := trivial
  withReads _ _ := trivial
  claim _ _ := trivial
  approve _ _ _ := trivial
  call _ _ _ := trivial
  writePending _ _ _ _ _ := trivial
  setDelegate _ _ _ _ := trivial
  setKeyWord _ _ _ _ _ := trivial
  restore _ _ _ := trivial

/-! ## One frame -/

/-- Recording a key check preserves a property closed under storage reads. -/
theorem keyReads (steps : FrameSteps fork blockEnv env gasPrice precompiles P)
    (check : KeyCheck) (target : Address) {state : TransactionState} (valid : P state) :
    P (check.record state target) := by
  rw [KeyCheck.record_eq]
  generalize check.slots = slots
  induction slots generalizing state with
  | nil => exact valid
  | cons slot rest ih => exact ih (steps.storageRead _ slot valid)

/-- One frame keeps the property of the loop state. -/
theorem executeFrame (steps : FrameSteps fork blockEnv env gasPrice precompiles P)
    {index : Nat} {frame : Frame} {run : FrameRun} {outcome : FrameOutcome}
    (h : Transactions.executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok outcome)
    (valid : P run.state) : P outcome.run.state := by
  unfold Transactions.executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  -- The frame reads its target, then its caller when it sends value.
  have v1 : P (run.state.recordAccountRead target) := steps.read _ valid
  generalize horigin : frameOrigin env frame = origin at h
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have v2 : P s2 := by
    subst hs2
    split
    · exact steps.read _ v1
    · exact v1
  -- A proof frame keeps only the state of its claim.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    exact steps.claim valid hc
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact valid
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := verifyApproval_approved hd
      exact steps.keyReads _ _ (steps.approve rfl v1 ha)
    · cases h
      exact steps.keyReads _ _ v1
    · cases h
      exact steps.keyReads _ _ v1
    · cases h
  split at h
  · cases h
    exact v2
  -- A vouch keeps the paid reads, and only a success writes to vouch storage.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h
      · cases h
        exact steps.vouch _ _ _ (steps.keyReads _ _ v2)
      · cases h
        exact steps.keyReads _ _ v2
    · cases h
      exact v2
  -- A keyed sender pays for its reads whether the write succeeds or fails.
  split at h
  · rename_i hruns
    split at h
    · cases h
      exact steps.keyReads _ _ v2
    · cases h
      exact steps.keyReads _ _ v2
    · cases h
    · rename_i hw
      cases h
      obtain ⟨_, hzero, hset⟩ := keyedSetDelegateOperation_eq_written hw
      exact steps.keyReads _ _
        (steps.setDelegate (hegota_le_of_runsKeyedSetDelegate hruns) hzero v2 hset)
  split at h
  · rename_i hruns
    cases h
    have active := (runsDefaultOperation_sender hruns).1
    exact executeSetKey_preserves (fun slot => steps.storageRead _ slot)
      (steps.setDelegate active (by decide)) (steps.setKeyWord active) v2
  split at h
  · rename_i hprep
    split at h
    · cases h
    · cases h
      exact steps.withReads v2 hprep
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    have v3 := steps.call v2 hprep hrun
    split at h
    · rename_i hnone
      have v4 := steps.writePending v2 hprep hrun (Option.isNone_iff_eq_none.mp hnone) v3
      split at h
      -- The set-delegate operation writes the indicator, or rolls back to before the call.
      · rename_i hruns
        have back : s2.ReadsLe evm.state := (framePrepare_rel TransactionState.ReadsLe.refl
          (fun hab hbc => hab.trans hbc)
          (fun _ _ => (TransactionState.ReadsMore.recordAccountRead _ _).readsLe) hprep).trans
          (readsLe_processMessage hrun)
        split at h
        · cases h
          exact steps.restore v3 v2 back
        · cases h
          exact steps.restore v3 v2 back
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, hzero, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
          exact steps.setDelegate (hegota_le_of_runsSetDelegate hruns) hzero v4 hset
      · cases h
        exact v4
    · cases h
      exact v3

/-- Each step of a frame transaction holds every read of a state before it. -/
theorem readsLe (base : TransactionState) :
    FrameSteps fork blockEnv env gasPrice precompiles (base.ReadsLe ·) where
  read _ valid := valid.trans ((TransactionState.ReadsMore.recordAccountRead _ _).readsLe)
  storageRead _ _ valid := valid.trans (TransactionState.ReadsMore.recordStorageRead _ _ _).readsLe
  vouch _ _ _ valid := ⟨valid.accountReads, valid.storageReads⟩
  clearTransient valid := ⟨valid.accountReads, valid.storageReads⟩
  withReads valid hprep := valid.trans (by
    have hr := readsLe_prepareFirstFrame_error hprep
    exact ⟨hr.accountReads, hr.storageReads⟩)
  claim valid h := valid.trans (proveClaim_readsMore h).readsLe
  approve _ valid h := valid.trans (rel_of_approved TransactionState.ReadsLe.refl
    (fun hab hbc => hab.trans hbc) (fun h => readsLe_modifyState h)
    (fun h => readsLe_modifyState h) h)
  call valid hprep hrun := valid.trans ((framePrepare_rel TransactionState.ReadsLe.refl
    (fun hab hbc => hab.trans hbc)
    (fun _ _ => (TransactionState.ReadsMore.recordAccountRead _ _).readsLe) hprep).trans
    (readsLe_processMessage hrun))
  writePending _ _ _ _ valid := valid.trans (readsLe_writePendingCode _)
  setDelegate _ _ valid h := valid.trans (readsLe_setCode h)
  setKeyWord _ _ _ valid h := valid.trans (readsLe_setStorage h)
  restore valid _ _ := ⟨valid.accountReads, valid.storageReads⟩

/-- One frame holds every read of the loop state before it. -/
theorem executeFrame_readsLe {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    (h : Transactions.executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok outcome) : run.state.ReadsLe outcome.run.state :=
  (readsLe run.state).executeFrame h (TransactionState.ReadsLe.refl _)

/-- The aborts of a frame: an abort of its call or of its claim.

The call starts from a state with the property, where its caller holds the value of the frame.

The claim of a proof frame starts from a loop state with the property. -/
def FrameAborts (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (P : TransactionState → Prop)
    (e : EvmError) : Prop :=
  (∃ index frame run state, P state ∧
      -- A frame that sends value calls only once its caller can pay it.
      (frame.value ≠ 0 →
        frame.value.toNat ≤ (state.getAccount (frameOrigin env frame)).balance.toNat) ∧
      -- The call fails to start with an error that aborts.
      ((∃ read, framePrepare fork blockEnv env gasPrice precompiles index frame run state =
          .error (e, read) ∧ e.aborts = true) ∨
        -- Or the call starts, then aborts.
        ∃ first, framePrepare fork blockEnv env gasPrice precompiles index frame run state =
          .ok first ∧
          processMessage fork first.message first.state first.substate first.meter first.held =
            .error e)) ∨
    -- Or the claim of a proof frame aborts, from a loop state with the property.
    ∃ index frame run, P run.state ∧
      proveClaim fork blockEnv env gasPrice precompiles index frame run = .error e

/-- The default code of a `VERIFY` frame never aborts. -/
theorem defaultVerifyCode_aborted {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {frame : Frame} {e : StateError}
    (h : defaultVerifyCode fork state view pool st frame = .aborted e) : False := by
  unfold defaultVerifyCode at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact attemptApproval_aborted h
  · cases h

/-- An abort of one frame is an abort of its call or of its claim. -/
theorem executeFrame_error (steps : FrameSteps fork blockEnv env gasPrice precompiles P)
    {index : Nat} {frame : Frame} {run : FrameRun} {e : EvmError}
    (h : Transactions.executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .error e)
    (valid : P run.state) : FrameAborts fork blockEnv env gasPrice precompiles P e := by
  unfold Transactions.executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  have v1 : P (run.state.recordAccountRead target) := steps.read _ valid
  generalize horigin : frameOrigin env frame = origin at h
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have v2 : P s2 := by
    subst hs2
    split
    · exact steps.read _ v1
    · exact v1
  -- The claim of a proof frame aborts from the loop state.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    rcases bind_eq_error h with hc | ⟨_, -, h⟩
    · exact .inr ⟨_, _, _, valid, hc⟩
    · cases h
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · cases h
    · cases h
    · cases h
    · rename_i hd
      unfold verifyApproval at hd
      split at hd
      · exact (defaultVerifyCode_aborted hd).elim
      split at hd <;> first | cases hd | exact (attemptApproval_aborted hd).elim
  split at h
  · cases h
  rename_i hpays
  -- The caller holds the value, or the frame sends none.
  have pays : frame.value ≠ 0 →
      frame.value.toNat ≤ (s2.getAccount (frameOrigin env frame)).balance.toNat := fun hv => by
    rw [horigin]
    exact Nat.le_of_not_lt fun hlt => hpays ⟨hv, hlt⟩
  -- A vouch always returns a receipt.
  split at h
  · cases h
  -- Replacing a keyed indicator never aborts.
  split at h
  · split at h
    · cases h
    · cases h
    · rename_i habort
      exact absurd habort (keyedSetDelegateOperation_ne_aborted _ _ _ _ _ _)
    · cases h
  split at h
  · cases h
  split at h
  · rename_i read hprep
    split at h
    · cases h
      exact .inl ⟨_, _, _, _, v2, pays, .inl ⟨read, hprep, by assumption⟩⟩
    · cases h
  · rename_i first hprep
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · exact .inl ⟨_, _, _, _, v2, pays, .inr ⟨first, hprep, h⟩⟩
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h
          -- The set-delegate operation never aborts.
          · rename_i habort
            exact absurd habort (setDelegateOperation_ne_aborted _ _ _ _ _ _)
          · cases h
        · cases h
      · cases h

/-! ## The loop -/

/-- The loop state, and the point that it can roll back to, have the property.

The loop state holds every read of the point. -/
def LoopHas (P : TransactionState → Prop) (loop : FrameLoop) : Prop :=
  P loop.run.state ∧
    ∀ point, loop.batch = some point → P point.run.state ∧
      point.run.state.ReadsLe loop.run.state

/-- A frame with the atomic batch flag may open a batch at the loop state.

This keeps the property. -/
theorem LoopHas.openBatch {loop : FrameLoop} (valid : LoopHas P loop) (index : Nat)
    (frame : Frame) :
    LoopHas P (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
  split
  · refine ⟨valid.1, fun point hp => ?_⟩
    cases hp
    exact ⟨valid.1, .refl _⟩
  · exact valid

/-- A skipped frame keeps the property. -/
theorem LoopHas.skip {loop : FrameLoop} (valid : LoopHas P loop) (batched : Bool)
    (run : FrameRun) (hrun : run.state = loop.run.state) :
    LoopHas P (if batched = true then { loop with run } else
      { loop with run, batch := none, skip := false }) := by
  unfold LoopHas at valid ⊢
  split
  · exact ⟨hrun ▸ valid.1, hrun ▸ valid.2⟩
  · exact ⟨hrun ▸ valid.1, fun _ hp => nomatch hp⟩

/-- A new loop state with the property, which holds every read of the old one, keeps it. -/
theorem LoopHas.step {loop : FrameLoop} (valid : LoopHas P loop) {run : FrameRun}
    (vrun : P run.state) (grows : loop.run.state.ReadsLe run.state) :
    P run.state ∧
      ∀ point, loop.batch = some point → P point.run.state ∧ point.run.state.ReadsLe run.state :=
  ⟨vrun, fun point hp => ⟨(valid.2 point hp).1, (valid.2 point hp).2.trans grows⟩⟩

/-- A rollback of a loop state with the property, to a point of the loop, keeps it.

The rolled back state keeps the reads of the loop state. -/
theorem rollback (steps : FrameSteps fork blockEnv env gasPrice precompiles P) {run : FrameRun}
    {point : FrameCheckpoint} (vrun : P run.state)
    (vpoint : P point.run.state ∧ point.run.state.ReadsLe run.state) :
    P (run.rollback point).state ∧ run.state.ReadsLe (run.rollback point).state :=
  ⟨steps.restore vrun vpoint.1 vpoint.2, ⟨fun _ h => h, fun _ _ h => h⟩⟩

/-- The loop after a frame, whose run has the property, keeps the property of the loop.

The run holds every read of the loop state before the frame. -/
theorem LoopHas.after (steps : FrameSteps fork blockEnv env gasPrice precompiles P)
    {loop : FrameLoop} (valid : LoopHas P loop) {run : FrameRun} (vrun : P run.state)
    (grows : loop.run.state.ReadsLe run.state) (failed ends : Prop)
    [Decidable failed] [Decidable ends] :
    let l1 : FrameLoop := { loop with run }
    LoopHas P (match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1) := by
  intro l1
  have w1 : LoopHas P l1 := valid.step vrun grows
  -- A failed frame of a batch rolls back to the start of the batch.
  dsimp only [l1]
  split
  · rename_i point hpoint
    obtain ⟨vback, gback⟩ := steps.rollback vrun (w1.2 _ hpoint)
    have wback := LoopHas.step (loop := l1) w1 vback gback
    split
    · split
      · exact ⟨vback, fun _ hp => nomatch hp⟩
      · exact wback
    · split
      · exact ⟨vrun, fun _ hp => nomatch hp⟩
      · exact w1
  · exact w1

/-- The frames from any index on keep the property of the loop. -/
theorem runFrames (steps : FrameSteps fork blockEnv env gasPrice precompiles P) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      Transactions.runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      LoopHas P loop → P run.state
  | [], _, loop, run, h, valid => by
    cases h
    exact valid.1
  | frame :: rest, index, loop, run, h, valid => by
    rw [Transactions.runFrames] at h
    have v1 := valid.openBatch index frame
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      exact runFrames steps rest (index + 1) _ run h (v1.skip _ _ rfl)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    -- The frame runs after the transient storage goes.
    have vout := steps.executeFrame (mapError_ok_iff.mp hout) (steps.clearTransient v1.1)
    have gout : loop.run.state.ReadsLe outcome.run.state :=
      have g := executeFrame_readsLe (mapError_ok_iff.mp hout)
      ⟨fun a ha => g.accountReads a ha, fun a k hk => g.storageReads a k hk⟩
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    exact runFrames steps rest (index + 1) l2 run h (v1.after steps (run := r2) vout gout _ _)

/-- An abort of the frames from any index on is an abort of one of their frames. -/
theorem runFrames_error (steps : FrameSteps fork blockEnv env gasPrice precompiles P) :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (e : EvmError),
      Transactions.runFrames fork blockEnv env gasPrice precompiles frames index loop =
        .error (.aborted e) →
      LoopHas P loop → FrameAborts fork blockEnv env gasPrice precompiles P e
  | [], _, _, _, h, _ => by cases h
  | frame :: rest, index, loop, e, h, valid => by
    rw [Transactions.runFrames] at h
    have v1 := valid.openBatch index frame
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases hskip : loop.skip = true
    -- A frame of a failed batch never runs.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      exact runFrames_error steps rest (index + 1) _ e h (v1.skip _ _ rfl)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    rcases bind_eq_error h with h | ⟨outcome, hout, h⟩
    · obtain ⟨e', he', hee⟩ := mapError_eq_error h
      cases hee
      exact steps.executeFrame_error he' (steps.clearTransient v1.1)
    have vout := steps.executeFrame (mapError_ok_iff.mp hout) (steps.clearTransient v1.1)
    have gout : loop.run.state.ReadsLe outcome.run.state :=
      have g := executeFrame_readsLe (mapError_ok_iff.mp hout)
      ⟨fun a ha => g.accountReads a ha, fun a k hk => g.storageReads a k hk⟩
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    exact runFrames_error steps rest (index + 1) l2 e h (v1.after steps (run := r2) vout gout _ _)

/-! ## The transaction -/

/-- The loop before the first frame has the property of its state. -/
theorem loopHas_start {tx : FrameTransaction} {state : TransactionState} (valid : P state) :
    LoopHas P (.start tx state) :=
  ⟨valid, fun _ hp => nomatch hp⟩

variable {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
  {state : TransactionState}

/-- The frames and the fees of a frame transaction keep the property.

The two credits of ether at the end must keep it too. -/
theorem processFrameTransaction (steps : FrameSteps fork blockEnv env fees.gasPrice precompiles P)
    (credit : ∀ {s s' : TransactionState} {address : Address} {amount : U256}, P s →
      s.createEther fork address amount = .ok s' → P s')
    {out : FrameTxOutput}
    (h : Transactions.processFrameTransaction fork blockEnv validation env fees baseFee
      blobBaseFee state precompiles = .ok out)
    (valid : P state) : P out.state := by
  unfold Transactions.processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  have vrun := steps.runFrames _ _ _ run hrun (loopHas_start valid)
  split at h
  · obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    cases h
    -- The payer gets the rest of the escrow, then the coinbase gets the tip.
    exact credit (credit vrun (mapError_ok_iff.mp hpaid)) (mapError_ok_iff.mp htipped)
  · cases h

/-- An abort of a frame transaction is an abort of a frame, or of a credit of its fees.

The first credit starts from a state with the property.

The second starts from one credit after such a state. -/
theorem processFrameTransaction_error
    (steps : FrameSteps fork blockEnv env fees.gasPrice precompiles P) {e : EvmError}
    (h : Transactions.processFrameTransaction fork blockEnv validation env fees baseFee
      blobBaseFee state precompiles = .error (.aborted e))
    (valid : P state) :
    FrameAborts fork blockEnv env fees.gasPrice precompiles P e ∨
      ∃ (s : TransactionState) (address : Address) (amount : U256) (e' : StateError),
        (P s ∨ ∃ (s0 : TransactionState) (address0 : Address) (amount0 : U256), P s0 ∧
          s0.createEther fork address0 amount0 = .ok s) ∧
        s.createEther fork address amount = .error e' ∧ e = .state e' := by
  unfold Transactions.processFrameTransaction at h
  rcases bind_eq_error h with h | ⟨run, hrun, h⟩
  · exact .inl (steps.runFrames_error _ _ _ e h (loopHas_start valid))
  have vrun := steps.runFrames _ _ _ run hrun (loopHas_start valid)
  split at h
  · rcases bind_eq_error h with h | ⟨paid, hpaid, h⟩
    · obtain ⟨e', he', hee⟩ := mapError_eq_error h
      cases hee
      exact .inr ⟨_, _, _, e', .inl vrun, he', rfl⟩
    rcases bind_eq_error h with h | ⟨_, -, h⟩
    · obtain ⟨e', he', hee⟩ := mapError_eq_error h
      cases hee
      exact .inr ⟨_, _, _, e', .inr ⟨_, _, _, vrun, mapError_ok_iff.mp hpaid⟩, he', rfl⟩
    · cases h
  · cases h

end FrameSteps

end EthLib.Execution.Transactions
