module

public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Evm.Call.PendingRead

/-!
# Proofs: a frame transaction depends only on what it records

Run the same frame transaction on two block states that agree on three sets.

The sets name accounts, slots and code hashes.

When the first run ends with its reads in the sets, the second gives the same output.

Their states differ, and agree on the sets.

The sets must cover the block the runs start from, with its code hashes.

The sets play the part of a block access list in [EIP-7928, Scope and Inclusion][bal].

The frames follow [EIP-8141][eip-8141].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Fork} {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop}

/-! ## The checks -/

section Checks

/-- The checks of a frame transaction read its sender. -/
theorem reads_checkFrameInclusion {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    tx.sender ∈ included.state.accountReads := by
  rw [checkFrameInclusion_state h]
  exact (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)

/-- A frame transaction accepted on a state is accepted alike on an agreeing state.

Its reads must be in the sets.

The two results differ only in their states, which agree. -/
theorem checkFrameInclusion_agrees {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state other : TransactionState} {tx : FrameTransaction}
    (hagree : AgreesOn account slot code state other) {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included)
    (hreads : ReadsIn account slot included.state) :
    ∃ included', checkFrameInclusion chainId env used other tx = .ok included' ∧
      included' = { included with state := included'.state } ∧
      AgreesOn account slot code included.state included'.state := by
  obtain ⟨hv, h1, h2, h3, hfee, hnonce, hstate⟩ := checkFrameInclusion_eq_ok_iff.mp h
  have hs : account tx.sender := hreads.account _ (reads_checkFrameInclusion h)
  have hag := hagree.recordAccountRead tx.sender
  -- The nonce check reads only the account of the sender, which agrees.
  have hnonce' : checkFrameNonce (other.recordAccountRead tx.sender) tx = .ok () := by
    unfold checkFrameNonce at hnonce ⊢
    rw [hag.getAccount_eq (.inr hs)]
    exact hnonce
  refine ⟨{ included with state := other.recordAccountRead tx.sender },
    checkFrameInclusion_eq_ok_iff.mpr ⟨hv, h1, h2, h3, hfee, hnonce', rfl⟩, rfl, ?_⟩
  rw [hstate]
  exact hag

end Checks

/-! ## The pending code hashes

From Hegotá, SETSELFDELEGATE records a pending code hash for the account of its frame.

The end of a frame that succeeds adopts each one, so each such account must be in the sets.

That account was read when its frame started. -/

section Pending

variable {Meter : Type} [GasMeter Meter]

/-- More reads and the same pending code hashes keep the invariant, from Hegotá. -/
private theorem pendingRead_of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx')
    (hp : .hegota ≤ fork → PendingRead tx) : .hegota ≤ fork → PendingRead tx' :=
  fun hf => PendingRead.of_readsLe h.readsLe (by rw [h.rest]; rfl) (hp hf)

/-- The call of a frame keeps every address with a pending code hash among the reads. -/
private theorem pendingRead_frameCall {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {state : TransactionState} {first : FirstFrame fork FrameGasMeter} {ended}
    (hprep : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first)
    (hrun : processMessage fork first.message first.state first.substate first.meter first.held =
      .ok ended)
    (hp : PendingRead state) : PendingRead ended.val.state := by
  have r := framePrepare_rel (R := fun a b => a.ReadsLe b ∧ b.pendingCode = a.pendingCode)
    (fun _ => ⟨.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
    (fun s a => ⟨(TransactionState.ReadsMore.recordAccountRead s a).readsLe, rfl⟩) hprep
  have hcur : first.message.currentTarget ∈ first.state.accountReads := by
    rw [currentTarget_prepareFirstFrame hprep]
    exact currentRead_prepareFirstFrame (fun t ht => (Option.some.inj ht).symm) hprep
  exact ((processMessage_pendingRead first.message.gas).1 _ _ _ _ _ rfl _ hrun).2 hcur
    (PendingRead.of_readsLe r.1 r.2 hp)

/-- The write of the pending code hashes keeps every write read, when each pending one is read. -/
private theorem writesRead_writePendingCode {tx : TransactionState}
    (w : WritesRead fork tx) (hp : .hegota ≤ fork → PendingRead tx) :
    WritesRead fork (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt _ hfork]
    exact w
  have hp := hp (Nat.le_of_not_lt hfork)
  refine (TransactionState.writePendingCode_induction
    (P := fun t => t.accountReads = tx.accountReads ∧ WritesRead fork t) fork ⟨rfl, w⟩
    ?_ ?_).2
  · intro t a h ha ⟨hr, wt⟩
    refine ⟨(TransactionState.adoptCode_fields t a h).2.2.2.2.2.2.1.trans hr,
      wt.adoptCode h fun _ => hr ▸ hp a ?_⟩
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [ha]; rfl)
  · intro t ⟨hr, wt⟩
    exact ⟨hr, wt.account, wt.slot⟩

end Pending

/-! ## What the frames keep -/

section Keeps

/-- What the frames of a transaction keep of the state, from the block `block`.

The block and the origin of the code hashes stay, and every write is read.

From Hegotá, every address with a pending code hash is read. -/
def FrameKeeps (fork : Fork) (block : BlockState) (s : TransactionState) : Prop :=
  KeepsCodeOrigin fork (.ofBlock block) s ∧ WritesRead fork s ∧
    (.hegota ≤ fork → ∀ address ∈ s.pendingCode, address ∈ s.accountReads)

/-- Each step of a frame transaction keeps the block and the origin of the code hashes.

It also keeps the reads of the writes. -/
theorem frameSteps_frameKeeps (block : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameKeeps fork block) where
  read _ valid := ⟨valid.1.trans (.of_readsMore (.recordAccountRead _ _)),
    valid.2.1.of_readsMore (.recordAccountRead _ _),
    pendingRead_of_readsMore (.recordAccountRead _ _) valid.2.2⟩
  storageRead _ _ valid := ⟨valid.1.trans (.of_readsMore (.recordStorageRead _ _ _)),
    valid.2.1.of_readsMore (.recordStorageRead _ _ _),
    pendingRead_of_readsMore (.recordStorageRead _ _ _) valid.2.2⟩
  vouch _ _ _ valid := ⟨valid.1.trans ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h,
    fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩, ⟨valid.2.1.account,
    valid.2.1.slot⟩, valid.2.2⟩
  clearTransient valid := ⟨valid.1.trans ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h,
    fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩, ⟨valid.2.1.account,
    valid.2.1.slot⟩, valid.2.2⟩
  withReads := fun {_ _ _ state read _} valid hprep => by
    have hr := readsLe_prepareFirstFrame_error hprep
    have hm : state.ReadsMore (state.withReadsOf read) := ⟨rfl, hr.accountReads, hr.storageReads⟩
    exact ⟨valid.1.trans (.of_readsMore hm), valid.2.1.of_readsMore hm,
      pendingRead_of_readsMore hm valid.2.2⟩
  claim valid h := ⟨valid.1.trans (.of_readsMore (proveClaim_readsMore h)),
    valid.2.1.of_readsMore (proveClaim_readsMore h),
    pendingRead_of_readsMore (proveClaim_readsMore h) valid.2.2⟩
  approve _ valid h := by
    refine ⟨valid.1.trans (rel_of_approved (P := KeepsCodeOrigin fork) KeepsCodeOrigin.refl
      KeepsCodeOrigin.trans (fun h => .incrementNonce h) (fun h => .setAccountBalance h) h),
      ?_, ?_⟩
    · rcases attemptApproval_approved h with rfl | ⟨mid, _, _, hc, hb, -, -⟩
      · exact valid.2.1
      · exact (valid.2.1.modifyState hc).modifyState hb
    -- An approval writes no pending code hash and keeps every read.
    · have r := rel_of_approved
        (P := fun a b : TransactionState => a.ReadsLe b ∧ b.pendingCode = a.pendingCode)
        (fun _ => ⟨.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
        (fun h => ⟨readsLe_modifyState h, TransactionState.pendingCode_modifyState h⟩)
        (fun h => ⟨readsLe_modifyState h, TransactionState.pendingCode_modifyState h⟩) h
      exact fun hf => PendingRead.of_readsLe r.1 r.2 (valid.2.2 hf)
  call valid hprep hrun := by
    have kfirst : KeepsCodeOrigin fork _ _ := framePrepare_rel (R := KeepsCodeOrigin fork)
      KeepsCodeOrigin.refl KeepsCodeOrigin.trans
      (fun _ _ => .of_readsMore (.recordAccountRead _ _)) hprep
    have wfirst := framePrepare_rel
      (R := fun a b => WritesRead fork a → WritesRead fork b)
      (fun _ w => w) (fun hab hbc w => hbc (hab w))
      (fun _ _ w => w.of_readsMore (.recordAccountRead _ _)) hprep valid.2.1
    exact ⟨(valid.1.trans kfirst).trans (keepsCodeOrigin_processMessage hrun),
      writesRead_processMessage hrun wfirst,
      fun hf => pendingRead_frameCall hprep hrun (valid.2.2 hf)⟩
  -- The write empties the pending code hashes from Hegotá, and keeps every read.
  writePending _ _ _ _ valid := ⟨valid.1.trans (keepsCodeOrigin_writePendingCode _),
    writesRead_writePendingCode valid.2.1 valid.2.2, fun hf a ha => by
      rw [TransactionState.writePendingCode,
        ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hf))] at ha
      simp at ha⟩
  setKeyWord _ _ read valid h :=
    ⟨valid.1.trans (.setStorage h), valid.2.1.setStorage h read, fun hf =>
      PendingRead.of_readsLe (readsLe_setStorage h) (TransactionState.pendingCode_setStorage h)
        (valid.2.2 hf)⟩
  setDelegate _ _ valid h := ⟨valid.1.trans (.setCode h), valid.2.1.setCode h, fun hf =>
    PendingRead.of_readsLe (readsLe_setCode h) (TransactionState.pendingCode_setCode h)
      (valid.2.2 hf)⟩
  restore vrun vpoint hr := ⟨vpoint.1.trans
      (KeepsCodeOrigin.restoreTxState hr (vrun.1.blockState.trans vpoint.1.blockState.symm)),
    vpoint.2.1.restoreTxState hr, fun hf a ha => hr.accountReads a (vpoint.2.2 hf a ha)⟩

end Keeps

/-! ## One frame -/

section Frame

/-- The call of a frame reads the loop state only for its approvals, receipts and warm accesses. -/
theorem frameCall_state {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame} (s s' : TransactionState)
    (st : FrameTxState) (receipts : List FrameReceipt) (journal : FrameJournal) :
    frameCall fork blockEnv env gasPrice precompiles index frame ⟨s, st, receipts, journal⟩ =
      frameCall fork blockEnv env gasPrice precompiles index frame ⟨s', st, receipts, journal⟩ :=
  rfl

/-- The default code of a `VERIFY` frame gives agreeing approvals on agreeing states.

The sets must hold the target of the frame and the sender. -/
theorem defaultVerifyCode_agrees {s1 s2 : TransactionState} (h : AgreesOn account slot code s1 s2)
    {view : FrameView} {frame : Frame} (hframe : view.frame? = some frame)
    (htarget : account (view.env.tx.resolveTarget frame)) (hsender : account view.env.tx.sender)
    (pool : Nat) (st : FrameTxState) :
    ApprovalAgrees account slot code (defaultVerifyCode fork s1 view pool st frame)
      (defaultVerifyCode fork s2 view pool st frame) := by
  unfold defaultVerifyCode
  dsimp only
  by_cases hs : frame.flags.toNat % 4 = 0
  · simp only [hs, ↓reduceIte]
    rfl
  simp only [hs, ↓reduceIte]
  split
  · rfl
  split
  · exact attemptApproval_agrees h hframe htarget hsender _ _ _
  · rfl

/-- An approval agrees when both forms of the default code see the same key check. -/
private theorem verifyApproval_agrees {s1 s2 : TransactionState}
    -- The states agree on the three sets.
    (h : AgreesOn account slot code s1 s2)
    -- The view selects this frame.
    {view : FrameView} {frame : Frame} (hframe : view.frame? = some frame)
    -- The target belongs to the agreed accounts.
    (htarget : account (view.env.tx.resolveTarget frame))
    -- So does the sender.
    (hsender : account view.env.tx.sender)
    -- Both runs use the same state gas, approvals, code category and key check.
    (pool : Nat) (st : FrameTxState) (empty : Bool) (check : KeyCheck) :
    -- Each approval outcome other than an abort has a matching outcome.
    ApprovalAgrees account slot code (verifyApproval fork s1 view pool st frame empty check)
      (verifyApproval fork s2 view pool st frame empty check) := by
  unfold verifyApproval
  split
  · exact defaultVerifyCode_agrees h hframe htarget hsender _ _
  split
  · rfl
  · rfl
  · exact attemptApproval_agrees h hframe htarget hsender _ _ _

/-- Recording the same key slots in both states keeps their agreement. -/
private theorem KeyCheck.record_agrees (check : KeyCheck) {s1 s2 : TransactionState}
    (h : AgreesOn account slot code s1 s2) (target : Address) :
    AgreesOn account slot code (check.record s1 target) (check.record s2 target) := by
  rw [KeyCheck.record_eq, KeyCheck.record_eq]
  generalize check.slots = keys
  induction keys generalizing s1 s2 with
  | nil => exact h
  | cons k rest ih => exact ih (h.recordStorageRead target k)

/-- If the sets cover the recorded reads, they cover every slot of the key check. -/
private theorem KeyCheck.slots_of_readsIn (check : KeyCheck) {s : TransactionState}
    {target : Address} (h : ReadsIn account slot (check.record s target)) :
    ∀ k ∈ check.slots, slot target k := by
  rw [KeyCheck.record_eq] at h
  generalize check.slots = keys at h ⊢
  -- Each step keeps the earlier reads and records its own slot.
  suffices ReadsIn account slot s ∧ ∀ k ∈ keys, slot target k from this.2
  induction keys generalizing s with
  | nil => exact ⟨h, by simp⟩
  | cons k rest ih =>
    rw [List.foldl_cons] at h
    obtain ⟨hread, hall⟩ := ih h
    refine ⟨ReadsIn.of_readsLe (TransactionState.ReadsMore.recordStorageRead s target k).readsLe
      hread, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hrest
    · exact hread.slot _ _ ((TransactionState.mem_storageReads_recordStorageRead _ _ _ _ _).mpr
        (.inl ⟨rfl, rfl⟩))
    · exact hall j hrest

/-- The result, cost and slots of an account key check depend only on the slots it paid for. -/
private theorem checkAccountKey_agrees {s1 s2 : TransactionState}
    -- The states agree on the three sets.
    (h : AgreesOn account slot code s1 s2)
    -- Both checks use the same transaction, target, execution gas and warm slots.
    {env : FrameTxEnv} {target : Address} {gas : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    -- Every slot paid for by the first check belongs to the agreed slots.
    (hp : ∀ k ∈ (checkAccountKey fork s1 env target gas warm).slots, slot target k) :
    -- The second check gives exactly the same result.
    checkAccountKey fork s2 env target gas warm = checkAccountKey fork s1 env target gas warm := by
  unfold checkAccountKey at hp ⊢
  dsimp only at hp ⊢
  -- Both runs halt at the same point if gas cannot cover the first two words.
  split
  · rfl
  rename_i hfirst
  rw [ite_eq_right hfirst] at hp
  split
  · rfl
  rename_i hboth
  rw [ite_eq_right hboth] at hp
  -- Every later outcome has read both words, even for a malformed length.
  have ha := hp KEY_SLOT.toBeBytes (by (repeat' split) <;> simp)
  have hb := hp (U256.toBeBytes (KEY_SLOT + 1)) (by (repeat' split) <;> simp)
  rw [h.getStorage_eq (.inr (.inr ha)), h.getStorage_eq (.inr (.inr hb))]
  split
  · rfl
  rename_i hvalid
  split
  · rename_i hlong
    split
    · rfl
    rename_i hall
    -- Only a long key with enough gas depends on the third word.
    rw [ite_eq_right hvalid, ite_eq_left hlong, ite_eq_right hall] at hp
    have hc := hp (U256.toBeBytes (KEY_SLOT + 2)) (by simp)
    rw [h.getStorage_eq (.inr (.inr hc))]
  · rfl

/-- Checking the sender's key depends only on the sender and its paid slots. -/
private theorem senderKeyCheck_agrees {s1 s2 : TransactionState}
    (h : AgreesOn account slot code s1 s2)
    {env : FrameTxEnv} {target : Address} {gas : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    (ht : account target)
    (hp : ∀ k ∈ (senderKeyCheck fork s1 env target gas warm).slots, slot target k) :
    senderKeyCheck fork s2 env target gas warm = senderKeyCheck fork s1 env target gas warm := by
  unfold senderKeyCheck at hp ⊢
  rw [h.getAccount_eq (.inr ht)]
  split
  · rfl
  rename_i keyed
  rw [ite_eq_right keyed] at hp
  exact checkAccountKey_agrees h hp

/-- The preliminary checks of a VERIFY frame read no storage. -/
private theorem verifyKeyCheck_agrees {s1 s2 : TransactionState}
    -- The states agree on the three sets.
    (h : AgreesOn account slot code s1 s2)
    -- The inputs apart from the state agree.
    {env : FrameTxEnv} {frame : Frame} {target : Address} {empty : Bool} {gas : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    -- The first run records every paid slot in the sets.
    (hp : ∀ k ∈ (verifyKeyCheck fork s1 env frame target empty gas warm).slots, slot target k) :
    -- Both runs perform the same check.
    verifyKeyCheck fork s2 env frame target empty gas warm =
      verifyKeyCheck fork s1 env frame target empty gas warm := by
  unfold verifyKeyCheck at hp ⊢
  split
  · rfl
  rename_i hcheck
  rw [ite_eq_right hcheck] at hp
  exact checkAccountKey_agrees h hp

/-- The claim of a proof frame with its reads in the sets holds alike on an agreeing state.

The two states after it agree. -/
theorem proveClaim_agrees {block : BlockState} (covers : CoversBlock block account code)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    (hsender : account env.tx.sender) {run : FrameRun}
    {other : TransactionState} (hagree : AgreesOn account slot code run.state other)
    (horigin : CodeOrigin fork block run.state) {holds : Bool} {state : TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state))
    (hreads : ReadsIn account slot state) :
    ∃ state', proveClaim fork blockEnv env gasPrice precompiles index frame
        { run with state := other } = .ok (holds, state') ∧
      AgreesOn account slot code state state' := by
  unfold proveClaim at h ⊢
  dsimp only at h ⊢
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  -- The access to the verifier costs the same in both runs.
  by_cases hlt : frame.limits.execution.toNat <
      accountAccessCost fork (decide ¬env.tx.resolveTarget frame ∈ proofFrameWarm fork)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h ⊢
    cases h
    exact ⟨_, rfl, hagree⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h ⊢
  -- A protocol verifier reads no state.
  by_cases hver : isProtocolVerifier fork (env.tx.resolveTarget frame) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hver)] at h ⊢
    cases h
    exact ⟨_, rfl, hagree⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hver)] at h ⊢
  have hag1 := hagree.recordAccountRead (env.tx.resolveTarget frame)
  have hmem1 : (env.tx.resolveTarget frame) ∈
      (run.state.recordAccountRead (env.tx.resolveTarget frame)).accountReads :=
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
  by_cases hpre : (env.tx.resolveTarget frame) ∈ precompileAddresses fork
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpre)] at h ⊢
    cases h
    exact ⟨_, rfl, hag1⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hpre)] at h ⊢
  -- The state after the claim holds every read of the verifier.
  have hgrow : (run.state.recordAccountRead (env.tx.resolveTarget frame)).ReadsLe state := by
    have h' := h
    split at h'
    · cases h'
      exact .refl _
    split at h'
    · cases h'
    split at h'
    · cases h'
      exact .refl _
    split at h'
    · cases h'
    · rename_i hrun
      cases h'
      have hr := readsLe_processMessage hrun
      exact ⟨hr.accountReads, hr.storageReads⟩
  have hin : ∀ a, a ∈ (run.state.recordAccountRead (env.tx.resolveTarget frame)).accountReads →
      account a :=
    fun a ha => hreads.account _ (hgrow.accountReads _ ha)
  have ht : account (env.tx.resolveTarget frame) := hin _ hmem1
  rw [hag1.getAccount_eq (.inr ht)]
  by_cases hempty :
      ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash = EMPTY_CODE_HASH
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)] at h ⊢
    cases h
    exact ⟨_, rfl, hag1⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)] at h ⊢
  -- Both runs fetch the same code for the verifier.
  have horigin1 : CodeOrigin fork block
      (run.state.recordAccountRead (env.tx.resolveTarget frame)) :=
    horigin.of_readsMore (.recordAccountRead _ _)
  have hcode : (other.recordAccountRead (env.tx.resolveTarget frame)).getCode
      ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash =
      (run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
        ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
          (env.tx.resolveTarget frame)).codeHash := by
    refine hag1.getCode_eq ?_
    rcases horigin1.1 (env.tx.resolveTarget frame) with he | hw | heq | ⟨-, _, hp⟩
    · exact .inl he
    · exact .inr (.inl hw)
    · rw [heq]
      exact .inr (.inr (covers.code (env.tx.resolveTarget frame) ht))
    -- The fresh state of the block has no pending code hash.
    · simp [TransactionState.ofBlock] at hp
  rw [hcode]
  generalize Except.mapError EvmError.state
    ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getCode
      ((run.state.recordAccountRead (env.tx.resolveTarget frame)).getAccount
        (env.tx.resolveTarget frame)).codeHash) = fetched at h ⊢
  rcases fetched with _ | verifierCode
  · cases h
  dsimp only at h ⊢
  by_cases hdel : isDelegation fork verifierCode = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdel)] at h ⊢
    cases h
    exact ⟨_, rfl, hag1⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hdel)] at h ⊢
  split at h
  · cases h
  rename_i ended hrun
  cases h
  -- A contract verifier runs alike.
  obtain ⟨⟨evm', hheld'⟩, hrun', hrest, hstate⟩ := processMessage_agrees covers
    (fun view hview => by
      obtain rfl := (Option.some.inj hview).symm
      exact hsender)
    hag1 horigin1 hmem1 hrun ⟨hreads.account, hreads.slot⟩
  dsimp only at hrest hstate
  -- The message and the substate of the claim read no state.
  split
  · next heq => cases heq.symm.trans hrun'
  next v heq =>
  cases heq.symm.trans hrun'
  dsimp only
  generalize evm'.state = s' at hrest hstate
  subst hrest
  exact ⟨_, rfl, hag1.withReadsOf hstate.tracker⟩

/-- Two outcomes of the set-delegate operation agree: the same case, with agreeing states. -/
inductive SetDelegateAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) : SetDelegateOutcome → SetDelegateOutcome → Prop where
  /-- Both revert. -/
  | reverted : SetDelegateAgrees account slot code .reverted .reverted
  /-- Both halt. -/
  | halted : SetDelegateAgrees account slot code .halted .halted
  /-- Both abort with the same error. -/
  | aborted (e : StateError) : SetDelegateAgrees account slot code (.aborted e) (.aborted e)
  /-- Both write, with agreeing states and the same gas left in each pool. -/
  | written {state state' : TransactionState} (gasLeft pool : Nat) :
    AgreesOn account slot code state state' →
    SetDelegateAgrees account slot code (.written state gasLeft pool) (.written state' gasLeft pool)

/-- Both forms of set-delegate write the same indicator on agreeing states. -/
private theorem SetDelegateAgrees.of_setCode {state other : TransactionState}
    -- The states agree on the three sets.
    (hagree : AgreesOn account slot code state other)
    -- The sender belongs to the agreed accounts.
    {sender : Address} (hsender : account sender)
    -- Both writes have the same delegate and remaining gas.
    (delegate : Address) (gasLeft pool : Nat) :
    -- The outcomes agree, including any error of the write.
    SetDelegateAgrees account slot code
      (match state.setCode fork sender (ecdsaDisabledIndicator delegate) with
        | .error e => .aborted e
        | .ok updated => .written updated gasLeft pool)
      (match other.setCode fork sender (ecdsaDisabledIndicator delegate) with
        | .error e => .aborted e
        | .ok updated => .written updated gasLeft pool) := by
  have hset := hagree.setCode fork (.inr hsender) (ecdsaDisabledIndicator delegate)
  revert hset
  cases state.setCode fork sender (ecdsaDisabledIndicator delegate) <;>
    cases other.setCode fork sender (ecdsaDisabledIndicator delegate) <;>
    intro hset <;> simp only [ExceptRel] at hset
  · subst hset
    exact .aborted _
  · exact .written _ _ hset

/-- The set-delegate operation gives agreeing outcomes on agreeing states, at an agreed sender. -/
theorem setDelegateOperation_agrees {state other : TransactionState}
    (hagree : AgreesOn account slot code state other) {env : FrameTxEnv}
    (hsender : account env.tx.sender) (frame : Frame) (gasLeft pool : Nat) :
    SetDelegateAgrees account slot code (setDelegateOperation fork state env frame gasLeft pool)
      (setDelegateOperation fork other env frame gasLeft pool) := by
  unfold setDelegateOperation
  dsimp only [nonceStateGas]
  -- Both states agree on whether the sender is alive.
  rw [hagree.isAccountAlive_eq (.inr hsender)]
  by_cases hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH
  rotate_left
  · rw [dite_eq_right hsize, dite_eq_right hsize]
    exact .reverted
  rw [dite_eq_left hsize, dite_eq_left hsize]
  by_cases hbad : setDelegateAddress frame.data hsize = NULL_ADDRESS ∨
      setDelegateAddress frame.data hsize = DEFAULT_ACCOUNT
  · rw [ite_eq_left hbad, ite_eq_left hbad]
    exact .reverted
  rw [ite_eq_right hbad, ite_eq_right hbad]
  cases hclaim : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash)
  · simp only [Bool.not_false, ↓reduceIte]
    exact .reverted
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize (if state.isAccountAlive env.tx.sender then 0
    else GasCosts.NEW_ACCOUNT_STATE_GAS) = c
  by_cases hpay : pool < c + GasCosts.AUTH_BASE_STATE_GAS ∨
      gasLeft < GasCosts.SETSELFDELEGATE_WRITE_GAS
  · rw [ite_eq_left hpay, ite_eq_left hpay]
    exact .halted
  rw [ite_eq_right hpay, ite_eq_right hpay]
  exact SetDelegateAgrees.of_setCode (fork := fork) hagree hsender
    (setDelegateAddress frame.data hsize) _ _

/-- The set-delegate key check depends only on the slots it paid to read. -/
private theorem keyedSetDelegateCheck_agrees {s1 s2 : TransactionState}
    -- The states agree on the three sets.
    (h : AgreesOn account slot code s1 s2)
    -- Both runs receive the same delegation request and gas.
    {env : FrameTxEnv} {target : Address} {delegate : Option WalletDelegate} {gas : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    -- The sets cover the first run's paid reads.
    (hp : ∀ k ∈ (keyedSetDelegateCheck fork s1 env target delegate gas warm).slots, slot target k) :
    -- Both key checks give the same result and read the same slots.
    keyedSetDelegateCheck fork s2 env target delegate gas warm =
      keyedSetDelegateCheck fork s1 env target delegate gas warm := by
  cases delegate with
  | none => rfl
  | some _ => exact checkAccountKey_agrees h hp

/-- For a keyed sender, the same key check gives agreeing set-delegate outcomes. -/
private theorem keyedSetDelegateOperation_agrees {state other : TransactionState}
    -- The states agree on the three sets.
    (hagree : AgreesOn account slot code state other) {env : FrameTxEnv}
    -- The sender belongs to the agreed accounts.
    (hsender : account env.tx.sender)
    -- The request, key check and state gas agree.
    (delegate : Option WalletDelegate) (check : KeyCheck) (pool : Nat) :
    -- The two operations give agreeing outcomes.
    SetDelegateAgrees account slot code
      (keyedSetDelegateOperation fork state env delegate check pool)
      (keyedSetDelegateOperation fork other env delegate check pool) := by
  unfold keyedSetDelegateOperation
  split
  · exact .reverted
  · exact .reverted
  · exact .halted
  · rename_i address _
    split
    · exact .halted
    · exact SetDelegateAgrees.of_setCode (fork := fork) hagree hsender address.val _ _

/-- Checking the sender's key depends only on the sender and its paid slots. -/
private theorem senderKeyCheck_agrees {s1 s2 : TransactionState}
    (h : AgreesOn account slot code s1 s2)
    {env : FrameTxEnv} {target : Address} {gas : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    (ht : account target)
    (hp : ∀ k ∈ (senderKeyCheck fork s1 env target gas warm).slots, slot target k) :
    senderKeyCheck fork s2 env target gas warm = senderKeyCheck fork s1 env target gas warm := by
  unfold senderKeyCheck at hp ⊢
  rw [h.getAccount_eq (.inr ht)]
  split
  · rfl
  rename_i keyed
  rw [ite_eq_right keyed] at hp
  exact checkAccountKey_agrees h hp

/-- Pricing ordered writes consults only the slots visited before the first halt. -/
private theorem priceKeyWords_agrees {s t : TransactionState}
    (h : AgreesOn account slot code s t) {sender : Address} {index : Nat}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    {p : KeyPayment} {words : List (Bytes32 × U256)}
    (hp : ∀ k ∈ (priceKeyWords fork s sender index warm p words).slots, slot sender k) :
    priceKeyWords fork t sender index warm p words =
      priceKeyWords fork s sender index warm p words := by
  induction words generalizing p with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨key, new⟩ := item
    rw [priceKeyWords, priceKeyWords]
    rw [priceKeyWords] at hp
    split
    · rfl
    · rename_i enough
      rw [ite_eq_right enough] at hp
      dsimp only at hp ⊢
      have here : slot sender key := hp key (by split <;> exact List.mem_cons_self)
      rw [h.getStorageOriginal_eq (.inr here), h.getStorage_eq (.inr (.inr here))]
      split
      · rfl
      · rename_i next he
        rw [he] at hp
        rw [ih (p := next) (fun k hk => hp k (List.mem_cons_of_mem _ hk))]

/-- The price includes the sender's existence, the current key and any written slots. -/
private theorem priceSetKey_agrees {s t : TransactionState} (h : AgreesOn account slot code s t)
    -- The covered accounts include the sender.
    {env : FrameTxEnv} (ha : account env.tx.sender) {index pool : Nat} {st : FrameTxState}
    {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)} {check : KeyCheck}
    {words : List (Bytes32 × U256)}
    -- The covered slots include all reads by this pricing attempt.
    (hp : ∀ k ∈ (priceSetKey fork s env index pool st warm check words).slots,
      slot env.tx.sender k) :
    -- Both states produce the same plan.
    priceSetKey fork t env index pool st warm check words =
      priceSetKey fork s env index pool st warm check words := by
  unfold priceSetKey at hp ⊢
  dsimp only [nonceStateGas] at hp ⊢
  rw [h.getAccount_eq (.inr ha), h.isAccountAlive_eq (.inr ha)]
  generalize (if (s.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH then
    GasCosts.SETSELFDELEGATE_WRITE_GAS else 0) = cost at hp ⊢
  generalize (if (s.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH then
    (if s.isAccountAlive env.tx.sender then 0 else GasCosts.NEW_ACCOUNT_STATE_GAS) +
      GasCosts.AUTH_BASE_STATE_GAS else 0) = charge at hp ⊢
  split
  · rfl
  · rename_i ok
    rw [ite_eq_right ok] at hp
    generalize he : priceKeyWords fork s env.tx.sender index _ _ words = bill at hp ⊢
    have seen : ∀ k ∈ bill.slots, slot env.tx.sender k := by
      intro k hk
      apply hp
      split <;> exact List.mem_append_right _ hk
    rw [← he] at seen
    rw [priceKeyWords_agrees h seen, he]

/-- Both runs read the same current key and stop at the same check or charge. -/
private theorem prepareSetKey_agrees {s t : TransactionState} (h : AgreesOn account slot code s t)
    {env : FrameTxEnv} (ha : account env.tx.sender) {index gas pool : Nat} {data : ByteArray}
    {st : FrameTxState} {warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)}
    (hp : ∀ k ∈ (prepareSetKey fork s env index data gas pool st warm).slots,
      slot env.tx.sender k) :
    prepareSetKey fork t env index data gas pool st warm =
      prepareSetKey fork s env index data gas pool st warm := by
  unfold prepareSetKey at hp ⊢
  by_cases size : 53 ≤ data.size ∧ data.size ≤ 85
  · rw [dite_eq_left size] at hp
    rw [dite_eq_left size, dite_eq_left size]
    dsimp only at hp ⊢
    generalize he : senderKeyCheck fork s env env.tx.sender gas warm = check at hp ⊢
    have seen : ∀ k ∈ check.slots, slot env.tx.sender k := by
      intro k hk
      apply hp
      split
      · unfold priceSetKey
        dsimp only
        generalize (if (s.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH then
          GasCosts.SETSELFDELEGATE_WRITE_GAS else 0) = cost
        generalize (if (s.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH then
          nonceStateGas s env.tx + GasCosts.AUTH_BASE_STATE_GAS else 0) = charge
        split
        · exact hk
        · split <;> exact List.mem_append_left _ hk
      · exact hk
    rw [← he] at seen
    rw [senderKeyCheck_agrees h ha seen, he]
    split
    · rename_i yes
      rw [ite_eq_left yes] at hp
      exact priceSetKey_agrees h ha hp
    · rfl
  · rw [dite_eq_right size, dite_eq_right size]

/-- Installing the indicator and writing each paid word preserve agreement. -/
private theorem storeKey_agrees {s t : TransactionState} (h : AgreesOn account slot code s t)
    {sender : Address} (ha : account sender) (words : List (Bytes32 × U256)) :
    TransactionState.AgreesOnExcept account slot code (storeKey fork s sender words)
      (storeKey fork t sender words) := by
  have write {a b : TransactionState} (hab : AgreesOn account slot code a b) :
      TransactionState.AgreesOnExcept account slot code (writeKeyWords sender a words)
        (writeKeyWords sender b words) := by
    induction words generalizing a b with
    | nil => exact hab
    | cons item rest ih =>
      obtain ⟨key, new⟩ := item
      have hw := (hab.recordStorageRead sender key).setStorage (.inr ha) key new
      rw [writeKeyWords, writeKeyWords]
      generalize (a.recordStorageRead sender key).setStorage sender key new = left at hw ⊢
      generalize (b.recordStorageRead sender key).setStorage sender key new = right at hw ⊢
      cases left <;> cases right
      · exact hw
      · exact False.elim hw
      · exact False.elim hw
      · exact ih hw
  unfold storeKey
  rw [h.getAccount_eq (.inr ha)]
  split
  · have hc := h.setCode fork (.inr ha) (ecdsaDisabledIndicator DEFAULT_ACCOUNT)
    generalize s.setCode fork sender (ecdsaDisabledIndicator DEFAULT_ACCOUNT) = left at hc ⊢
    generalize t.setCode fork sender (ecdsaDisabledIndicator DEFAULT_ACCOUNT) = right at hc ⊢
    cases left <;> cases right
    · exact hc
    · exact False.elim hc
    · exact False.elim hc
    · exact write hc
  · exact write h

/-- The frame keeps the sender's recorded reads even if a charge fails. -/
private theorem applySetKey_reads (fork : Fork) (sender : Address) (budget pool : Nat)
    (run : FrameRun) (warm : Std.ExtTreeSet Address) (plan : SetKeyPlan) :
    ((KeyCheck.mk none plan.gasLeft plan.slots).record run.state sender).ReadsLe
      (applySetKey fork sender budget pool run warm plan).run.state := by
  unfold applySetKey
  dsimp only
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact storeKey_preserves
        (fun key v => v.trans (TransactionState.ReadsMore.recordStorageRead _ _ key).readsLe)
        (fun v e => v.trans (readsLe_setCode e))
        (fun _ _ v e => v.trans (readsLe_setStorage e)) (.refl _) (by assumption)

/-- A frame with its reads in the sets gives the same outcome on an agreeing state.

The two outcomes differ only in their loop states, which agree.

The frame is the frame at `index` of the transaction.

The sets hold its sender.

The state sits on the block that the sets cover, with code hashes from it. -/
theorem executeFrame_agrees {block : BlockState} (covers : CoversBlock block account code)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    (hframe : env.tx.frames[index]? = some frame) (hsender : account env.tx.sender)
    {run : FrameRun}
    {other : TransactionState} (hagree : AgreesOn account slot code run.state other)
    -- The state of the run sits on the block `block`.
    (hparent : run.state.blockState = block)
    -- Each account of that state has no code, a written code, or its code hash in `block`.
    (horigin : CodeOrigin fork block run.state)
    -- From Hegotá, a frame that succeeds adopts each pending code hash at its account.
    (hpending : .hegota ≤ fork →
      ∀ address ∈ run.state.pendingCode, address ∈ run.state.accountReads)
    {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (hreads : ReadsIn account slot outcome.run.state) :
    ∃ outcome', executeFrame fork blockEnv env gasPrice precompiles index frame
        { run with state := other } = .ok outcome' ∧
      outcome' = { outcome with run := { outcome.run with state := outcome'.run.state } } ∧
      AgreesOn account slot code outcome.run.state outcome'.run.state := by
  unfold executeFrame at h ⊢
  dsimp only [frameWarm] at h ⊢
  -- A proof frame keeps only the state of its claim, which agrees.
  by_cases hproof : frame.mode = .proof
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hproof)] at h ⊢
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨state', hc', hag⟩ := proveClaim_agrees covers hsender hagree
      horigin hc hreads
    rw [hc']
    exact ⟨_, rfl, rfl, hag⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hproof)] at h ⊢
  generalize htdef : env.tx.resolveTarget frame = target at h ⊢
  have hag1 := hagree.recordAccountRead target
  have hmem1 : target ∈ (run.state.recordAccountRead target).accountReads :=
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
  -- The access to the target costs the same in both runs.
  by_cases hlt : frame.limits.execution.toNat < accountAccessCost fork (decide ¬target ∈
      (run.journal.warmAddresses.insert blockEnv.coinbase).insertMany (precompileAddresses fork))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h ⊢
    cases h
    exact ⟨_, rfl, rfl, hagree⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h ⊢
  -- Once the target is covered, both runs see the same delegation indicator.
  have hkey : account target → isKeyedAccount fork (other.recordAccountRead target) target =
      isKeyedAccount fork (run.state.recordAccountRead target) target := by
    intro ht
    unfold isKeyedAccount TransactionState.getAccountCode
    rw [getCode_getAccount_eq covers hag1 (horigin.of_readsMore (.recordAccountRead _ _)) ht]
  by_cases hv : frame.mode = FrameMode.verify ∧ frameHasPrecompile fork precompiles target = false ∧
      (!isProtocolVerifier fork target) = true ∧
      (((run.state.recordAccountRead target).getAccount target).codeHash = EMPTY_CODE_HASH ∨
        isKeyedAccount fork (run.state.recordAccountRead target) target = true)
  -- The default code of a VERIFY frame reads the target and possibly its stored key.
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    generalize he : (((run.state.recordAccountRead target).getAccount target).codeHash ==
      EMPTY_CODE_HASH) = empty at h
    generalize hc : verifyKeyCheck fork (run.state.recordAccountRead target) env frame target
      empty _ run.journal.warmKeys = check at h
    -- Each outcome keeps the target read and all the paid key reads.
    have covered : account target ∧ ∀ k ∈ check.slots, slot target k := by
      have h' := h
      split at h'
      · rename_i hd
        cases h'
        obtain ⟨scope, ha⟩ := verifyApproval_approved hd
        have hle : TransactionState.ReadsLe _ _ := rel_of_approved TransactionState.ReadsLe.refl
          (fun hab hbc => hab.trans hbc) (fun h => readsLe_modifyState h)
          (fun h => readsLe_modifyState h) ha
        exact ⟨hreads.account _ (hle.accountReads _ hmem1), check.slots_of_readsIn hreads⟩
      · cases h'
        exact ⟨hreads.account _ hmem1, check.slots_of_readsIn hreads⟩
      · cases h'
        exact ⟨hreads.account _ hmem1, check.slots_of_readsIn hreads⟩
      · cases h'
    obtain ⟨ht, hp⟩ := covered
    rw [← hc] at hp
    -- Both runs dispatch alike and check exactly the same key.
    rw [hkey ht, hag1.getAccount_eq (.inr ht), ite_eq_left_of_eq_true _ _ (eq_true hv),
      he, verifyKeyCheck_agrees hag1 hp, hc]
    have hdv := verifyApproval_agrees (fork := fork) hag1
      (view := ⟨env, index, run.receipts⟩) hframe (htdef ▸ ht) hsender
      frame.limits.state.toNat run.st empty check
    cases hd : verifyApproval fork (run.state.recordAccountRead target)
      ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame empty check with
    | approved st' pool' stt =>
      rw [hd] at h hdv
      cases h
      obtain ⟨state', heq, hagS⟩ := hdv
      rw [heq]
      exact ⟨_, rfl, rfl, check.record_agrees hagS target⟩
    | refused | halted =>
      rw [hd] at h hdv
      cases h
      change _ = _ at hdv
      rw [hdv]
      exact ⟨_, rfl, rfl, check.record_agrees hag1 target⟩
    | aborted e =>
      rw [hd] at h
      cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
  generalize hodef : frameOrigin env frame = origin at h ⊢
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  generalize hs2' : (if frame.value ≠ 0 then (other.recordAccountRead target).recordAccountRead
    origin else other.recordAccountRead target) = s2' at ⊢
  -- The frame reads its target, then its caller when it sends value.
  have hm2 : run.state.ReadsMore s2 := by
    subst hs2
    split
    · exact (TransactionState.ReadsMore.recordAccountRead _ _).trans
        (TransactionState.ReadsMore.recordAccountRead _ _)
    · exact TransactionState.ReadsMore.recordAccountRead _ _
  have hag2 : AgreesOn account slot code s2 s2' := by
    subst hs2 hs2'
    split
    · exact hag1.recordAccountRead _
    · exact hag1
  have ht2 : target ∈ s2.accountReads := by
    subst hs2
    split
    · exact (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr hmem1)
    · exact hmem1
  have ho2 : frame.value ≠ 0 → origin ∈ s2.accountReads := fun hne => by
    subst hs2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
    exact (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
  have hparent2 : s2.blockState = block := by
    rw [hm2.rest]
    exact hparent
  have horigin2 : CodeOrigin fork block s2 := horigin.of_readsMore hm2
  -- Every later state of the frame holds the reads of `s2`.
  have hgrow : s2.ReadsLe outcome.run.state := by
    have h' := h
    split at h'
    · cases h'
      exact .refl _
    split at h'
    -- A vouch keeps every paid read even if no write follows.
    · have steps := FrameSteps.readsLe (blockEnv := blockEnv) (env := env)
        (gasPrice := gasPrice) (precompiles := precompiles) s2
      unfold executeVouch at h'
      dsimp only at h'
      split at h'
      · split at h'
        · cases h'
          exact steps.vouch _ _ _ (steps.keyReads _ _ (.refl _))
        · cases h'
          exact steps.keyReads _ _ (.refl _)
      · cases h'
        exact .refl _
    split at h'
    -- A keyed sender keeps the entry reads whether it writes a new indicator or fails.
    · have steps := FrameSteps.readsLe (blockEnv := blockEnv) (env := env)
        (gasPrice := gasPrice) (precompiles := precompiles) s2
      split at h'
      · cases h'
        exact steps.keyReads _ _ (.refl _)
      · cases h'
        exact steps.keyReads _ _ (.refl _)
      · cases h'
      · rename_i hw
        cases h'
        obtain ⟨_, -, hset⟩ := keyedSetDelegateOperation_eq_written hw
        exact steps.keyReads _ _ (readsLe_setCode hset)
    split at h'
    · cases h'
      exact executeSetKey_preserves
        (fun key v => v.trans (TransactionState.ReadsMore.recordStorageRead _ _ key).readsLe)
        (fun v e => v.trans (readsLe_setCode e))
        (fun _ _ v e => v.trans (readsLe_setStorage e)) (.refl _)
    split at h'
    · rename_i read hprep
      split at h'
      · cases h'
      · cases h'
        have hr := readsLe_prepareFirstFrame_error hprep
        exact ⟨hr.accountReads, hr.storageReads⟩
    · rename_i first hprep
      obtain ⟨⟨evm, _⟩, hrun, h'⟩ := bind_ok_iff.mp h'
      have hle := (framePrepare_rel (R := TransactionState.ReadsLe) TransactionState.ReadsLe.refl
        (fun hab hbc => hab.trans hbc)
        (fun _ _ => (TransactionState.ReadsMore.recordAccountRead _ _).readsLe) hprep).trans
        (readsLe_processMessage hrun)
      split at h'
      · split at h'
        -- The set-delegate operation rolls back, or writes after the pending code hashes.
        · split at h'
          · cases h'
            exact ⟨hle.accountReads, hle.storageReads⟩
          · cases h'
            exact ⟨hle.accountReads, hle.storageReads⟩
          · cases h'
          · rename_i hw
            cases h'
            obtain ⟨_, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
            exact (hle.trans (readsLe_writePendingCode _)).trans (readsLe_setCode hset)
        · cases h'
          exact hle.trans (readsLe_writePendingCode _)
      · cases h'
        exact hle
  have ht : account target := hreads.account _ (hgrow.accountReads _ ht2)
  have ho : frame.value ≠ 0 → account origin := fun hne =>
    hreads.account _ (hgrow.accountReads _ (ho2 hne))
  have hacc : (other.recordAccountRead target).getAccount target =
      (run.state.recordAccountRead target).getAccount target := hag1.getAccount_eq (.inr ht)
  rw [hkey ht, hacc, ite_eq_right_of_eq_false _ _ (eq_false hv)]
  -- The caller pays the value alike.
  have hpay : (frame.value ≠ 0 ∧ (s2'.getAccount origin).balance.toNat < frame.value.toNat) ↔
      (frame.value ≠ 0 ∧ (s2.getAccount origin).balance.toNat < frame.value.toNat) := by
    constructor
    · rintro ⟨hne, hlt⟩
      rw [hag2.getAccount_eq (.inr (ho hne))] at hlt
      exact ⟨hne, hlt⟩
    · rintro ⟨hne, hlt⟩
      rw [hag2.getAccount_eq (.inr (ho hne))]
      exact ⟨hne, hlt⟩
  by_cases hval : frame.value ≠ 0 ∧ (s2.getAccount origin).balance.toNat < frame.value.toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hval)] at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hpay.mpr hval))]
    cases h
    exact ⟨_, rfl, rfl, hag2⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hval)] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hpay.mp hval))]
  -- Both runs choose the same selector and see the same account code.
  have hroute : runsDefaultOperation fork s2' env frame target precompiles VOUCH_SELECTOR =
      runsDefaultOperation fork s2 env frame target precompiles VOUCH_SELECTOR := by
    unfold runsDefaultOperation isKeyedAccount TransactionState.getAccountCode
    rw [getCode_getAccount_eq covers hag2 horigin2 ht, hag2.getAccount_eq (.inr ht)]
  rw [hroute]
  by_cases hv : runsDefaultOperation fork s2 env frame target precompiles VOUCH_SELECTOR = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h ⊢
    unfold executeVouch at h ⊢
    dsimp only at h ⊢
    by_cases size : frame.data.size = VOUCH_DATA_LENGTH
    · rw [dite_eq_left size] at h ⊢
      generalize hc : senderKeyCheck fork s2 env target _ run.journal.warmKeys = check at h
      have hp : ∀ k ∈ check.slots, slot target k := by
        have h' := h
        split at h' <;> cases h' <;>
          exact check.slots_of_readsIn (s := s2) ⟨hreads.account, hreads.slot⟩
      rw [← hc] at hp
      rw [senderKeyCheck_agrees hag2 ht hp, hc]
      split at h
      · rename_i ok
        rw [ite_eq_left ok]
        cases h
        exact ⟨_, rfl, rfl, (check.record_agrees hag2 target).setVouchStorage _ _ _⟩
      · rename_i fail
        rw [ite_eq_right fail]
        cases h
        exact ⟨_, rfl, rfl, check.record_agrees hag2 target⟩
    · rw [dite_eq_right size] at h ⊢
      cases h
      exact ⟨_, rfl, rfl, hag2⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h ⊢
  -- Both runs agree on whether the target holds the default indicator.
  have hdispatch : runsKeyedSetDelegate fork s2' env frame target precompiles =
      runsKeyedSetDelegate fork s2 env frame target precompiles := by
    unfold runsKeyedSetDelegate isKeyedAccount TransactionState.getAccountCode
    rw [getCode_getAccount_eq covers hag2 horigin2 ht]
  rw [hdispatch]
  by_cases hk : runsKeyedSetDelegate fork s2 env frame target precompiles = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at h ⊢
    generalize setDelegateRecipient frame.data = delegate at h ⊢
    generalize hc : keyedSetDelegateCheck fork s2 env target delegate _
      run.journal.warmKeys = check at h
    -- Even a revert or a halt records every paid slot.
    have hp : ∀ k ∈ check.slots, slot target k := by
      have h' := h
      split at h' <;> cases h' <;> exact check.slots_of_readsIn hreads
    rw [← hc] at hp
    rw [keyedSetDelegateCheck_agrees hag2 hp, hc]
    have hsd := keyedSetDelegateOperation_agrees (fork := fork) hag2 hsender delegate check
      frame.limits.state.toNat
    generalize keyedSetDelegateOperation fork s2 env delegate check frame.limits.state.toNat =
      a at h hsd
    generalize keyedSetDelegateOperation fork s2' env delegate check frame.limits.state.toNat =
      b at hsd ⊢
    cases hsd with
    | reverted | halted =>
      cases h
      exact ⟨_, rfl, rfl, check.record_agrees hag2 target⟩
    | aborted e => cases h
    | written gasLeft pool hag =>
      cases h
      exact ⟨_, rfl, rfl, check.record_agrees hag target⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at h ⊢
  -- Set-key records every slot used to decide the charge, including on failure.
  have hroute : runsDefaultOperation fork s2' env frame target precompiles SET_KEY_SELECTOR =
      runsDefaultOperation fork s2 env frame target precompiles SET_KEY_SELECTOR := by
    unfold runsDefaultOperation isKeyedAccount TransactionState.getAccountCode
    rw [getCode_getAccount_eq covers hag2 horigin2 ht, hag2.getAccount_eq (.inr ht)]
  rw [hroute]
  by_cases hs : runsDefaultOperation fork s2 env frame target precompiles SET_KEY_SELECTOR = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h ⊢
    unfold executeSetKey at h ⊢
    dsimp only at h ⊢
    generalize he : prepareSetKey fork s2 env index _ _ _ _ _ = plan at h
    cases h
    have hp := ReadsIn.of_readsLe (applySetKey_reads _ _ _ _ _ _ plan) hreads
    have seen : ∀ k ∈ plan.slots, slot env.tx.sender k :=
      KeyCheck.slots_of_readsIn _ hp
    rw [← he] at seen
    rw [prepareSetKey_agrees hag2 hsender seen, he]
    have hr := (KeyCheck.mk none plan.gasLeft plan.slots).record_agrees hag2 env.tx.sender
    unfold applySetKey
    dsimp only
    cases plan.writes with
    | none => exact ⟨_, rfl, rfl, hr⟩
    | some item =>
      obtain ⟨paid, words⟩ := item
      dsimp only
      have hw := storeKey_agrees (fork := fork) hr hsender words
      generalize storeKey fork ((KeyCheck.mk none plan.gasLeft plan.slots).record s2 env.tx.sender)
        env.tx.sender words = left at hw ⊢
      generalize storeKey fork ((KeyCheck.mk none plan.gasLeft plan.slots).record s2' env.tx.sender)
        env.tx.sender words = right at hw ⊢
      cases left <;> cases right
      · exact ⟨_, rfl, rfl, hr⟩
      · exact False.elim hw
      · exact False.elim hw
      · exact ⟨_, rfl, rfl, hw⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h ⊢
  rw [frameCall_state s2' s2]
  split at h
  -- The call fails to start.
  · rename_i e read hprep
    split at h
    · cases h
    rename_i habort
    cases h
    obtain ⟨read', h2, hread⟩ := prepareFirstFrame_agrees_error covers hag2 hparent2 horigin2
      hprep ⟨hreads.account, hreads.slot⟩
    rw [h2]
    dsimp only
    simp only [habort, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, hag2.withReadsOf hread.tracker⟩
  -- The call starts, then runs.
  · rename_i first hprep
    obtain ⟨⟨evm, hheld⟩, hrun, h⟩ := bind_ok_iff.mp h
    have hout : evm.state.ReadsLe outcome.run.state := by
      have h' := h
      split at h'
      · split at h'
        · split at h'
          · cases h'
            exact ⟨fun _ h => h, fun _ _ h => h⟩
          · cases h'
            exact ⟨fun _ h => h, fun _ _ h => h⟩
          · cases h'
          · rename_i hw
            cases h'
            obtain ⟨_, -, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
            exact (readsLe_writePendingCode _).trans (readsLe_setCode hset)
        · cases h'
          exact readsLe_writePendingCode _
      · cases h'
        exact .refl _
    have hreadsE : ReadsIn account slot evm.state := ReadsIn.of_readsLe hout hreads
    obtain ⟨first', h2, hsame, hfirst⟩ := prepareFirstFrame_agrees covers hag2 hparent2 horigin2
      hprep (ReadsIn.of_readsLe (readsLe_processMessage hrun) hreadsE)
    have hframe1 : FrameReadsIn account first.message.txEnv := by
      rw [txEnv_prepareFirstFrame hprep]
      intro view hview
      obtain rfl := (Option.some.inj hview).symm
      exact hsender
    have hcurrent : first.message.currentTarget ∈ first.state.accountReads := by
      rw [currentTarget_prepareFirstFrame hprep]
      exact currentRead_prepareFirstFrame (fun t ht => (Option.some.inj ht).symm) hprep
    have horigin1 := horigin2.of_keepsCodeOrigin (keepsCodeOrigin_prepareFirstFrame hprep)
    obtain ⟨⟨evm', hheld'⟩, hrun', hrest, hstate⟩ := processMessage_agrees covers hframe1
      hfirst horigin1 hcurrent hrun hreadsE
    dsimp only at hrest hstate
    rw [h2]
    dsimp only
    rw [hsame]
    dsimp only
    rw [hrun']
    dsimp only [bind, Except.bind]
    generalize evm'.state = s' at hrest hstate
    subst hrest
    by_cases he : evm.error.isNone = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
      -- From Hegotá, each pending code hash sits at an account that the frame read.
      have hwp := hstate.writePendingCode fork fun hf a ha => .inr (hreadsE.account a
        (pendingRead_frameCall hprep hrun (pendingRead_of_readsMore hm2 hpending hf) a ha))
      by_cases hr : runsSetDelegate fork env frame
          ((run.state.recordAccountRead target).getAccount target) precompiles = true
      -- The set-delegate operation runs alike on both states.
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
        have hsd := setDelegateOperation_agrees (fork := fork) hwp hsender frame
          (GasMeter.gasLeft evm.gas) (GasMeter.reservoir evm.gas)
        generalize setDelegateOperation fork (evm.state.writePendingCode fork) env frame
          (GasMeter.gasLeft evm.gas) (GasMeter.reservoir evm.gas) = A at h hsd
        generalize setDelegateOperation fork (s'.writePendingCode fork) env frame
          (GasMeter.gasLeft evm.gas) (GasMeter.reservoir evm.gas) = B at hsd ⊢
        cases hsd with
        | reverted =>
          cases h
          exact ⟨_, rfl, rfl, hstate.restoreTxState hag2.tracker⟩
        | halted =>
          cases h
          exact ⟨_, rfl, rfl, hstate.restoreTxState hag2.tracker⟩
        | aborted e => cases h
        | written gasLeft pool hag =>
          cases h
          exact ⟨_, rfl, rfl, hag⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
        cases h
        exact ⟨_, rfl, rfl, hwp⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he)] at h
      cases h
      rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      exact ⟨_, rfl, rfl, hstate⟩

end Frame

/-! ## The loop -/

section Loop

variable {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-- The frames from any index on keep every read of the loop state. -/
theorem runFrames_readsLe :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      loop.run.state.ReadsLe run.state
  | [], _, loop, run, h => by
    cases h
    exact .refl _
  | frame :: rest, index, loop, run, h => by
    rw [runFrames] at h
    have e0 : loop.run.state = (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop).run.state := by
      split <;> rfl
    rw [e0]
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h
    by_cases hskip : loop.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      have g := runFrames_readsLe rest (index + 1) _ run h
      split at g <;> exact g
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have gout : loop.run.state.ReadsLe outcome.run.state :=
      have g := FrameSteps.executeFrame_readsLe (mapError_ok_iff.mp hout)
      ⟨fun a ha => g.accountReads a ha, fun a k hk => g.storageReads a k hk⟩
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    have g2 : r2.state.ReadsLe l2.run.state := by
      dsimp only [l2, l1]
      repeat' split
      all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    exact gout.trans (g2.trans (runFrames_readsLe rest (index + 1) l2 run h))

/-- Two loop states that are equal up to their states, which agree.

That holds of the run, and of the point that the loop can roll back to. -/
def LoopAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (loop loop' : FrameLoop) : Prop :=
  ∃ s sb : TransactionState,
    loop' = { loop with
      run := { loop.run with state := s }
      batch := loop.batch.map fun p => { p with run := { p.run with state := sb } } } ∧
    AgreesOn account slot code loop.run.state s ∧
    (∀ p, loop.batch = some p → AgreesOn account slot code p.run.state sb)

/-- A frame with the atomic batch flag may open a batch, alike in two agreeing loops. -/
theorem LoopAgrees.openBatch {loop loop' : FrameLoop}
    (hrel : LoopAgrees account slot code loop loop') (index : Nat) (frame : Frame) :
    LoopAgrees account slot code
      (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop)
      (if frame.flags.atomicBatch = true ∧ loop'.batch.isNone = true then
        { loop' with batch := some ⟨index, loop'.run⟩ } else loop') := by
  obtain ⟨s, sb, rfl, has, hab⟩ := hrel
  simp only [Option.isNone_map]
  by_cases hc : frame.flags.atomicBatch = true ∧ loop.batch.isNone = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine ⟨s, s, rfl, has, fun p hp => ?_⟩
    cases hp
    exact has
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact ⟨s, sb, rfl, has, hab⟩

/-- A skipped frame keeps two loops in agreement. -/
theorem LoopAgrees.skip {loop loop' : FrameLoop} (hrel : LoopAgrees account slot code loop loop')
    (batched : Bool) :
    LoopAgrees account slot code
      (if batched = true then
        { loop with run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] } }
      else { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        batch := none
        skip := false })
      (if batched = true then
        { loop' with run := { loop'.run with receipts := loop'.run.receipts ++ [skippedReceipt] } }
      else { loop' with
        run := { loop'.run with receipts := loop'.run.receipts ++ [skippedReceipt] }
        batch := none
        skip := false }) := by
  obtain ⟨s, sb, rfl, has, hab⟩ := hrel
  cases batched
  · exact ⟨s, sb, rfl, has, fun _ hp => nomatch hp⟩
  · exact ⟨s, sb, rfl, has, hab⟩

/-- The loop after a frame keeps two loops in agreement, when the runs after the frame agree. -/
theorem LoopAgrees.after {loop loop' : FrameLoop} (hrel : LoopAgrees account slot code loop loop')
    {run : FrameRun} {t : TransactionState} (ht : AgreesOn account slot code run.state t)
    (failed ends ends' : Prop) [Decidable failed] [Decidable ends]
    [Decidable ends'] (hends : ends' ↔ ends) :
    let l1 : FrameLoop := { loop with run }
    let l1' : FrameLoop := { loop' with run := { run with state := t } }
    LoopAgrees account slot code
      (match l1.batch with
        | some point =>
          if failed then
            if ends then { l1 with run := run.rollback point, batch := none }
            else { l1 with run := run.rollback point, skip := true }
          else if ends then { l1 with batch := none } else l1
        | none => l1)
      (match l1'.batch with
        | some point =>
          if failed then
            if ends' then { l1' with run := { run with state := t }.rollback point, batch := none }
            else { l1' with run := { run with state := t }.rollback point, skip := true }
          else if ends' then { l1' with batch := none } else l1'
        | none => l1') := by
  obtain ⟨s, sb, rfl, -, hab⟩ := hrel
  intro l1 l1'
  -- A failed frame of a batch rolls both loops back to the start of the batch.
  dsimp only [l1', l1]
  cases hb : loop.batch with
  | none => exact ⟨t, sb, rfl, ht, fun p hp => nomatch hp⟩
  | some p =>
    dsimp only [Option.map]
    have hr := ht.restoreTxState (hab p hb).tracker
    by_cases hf : failed
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
      by_cases he : ends
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
        exact ⟨_, sb, rfl, hr, fun p hp => nomatch hp⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
        exact ⟨_, sb, rfl, hr, fun q hq => by cases hq; exact hab p hb⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
      by_cases he : ends
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
        exact ⟨t, sb, rfl, ht, fun p hp => nomatch hp⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
        exact ⟨t, sb, rfl, ht, fun q hq => by cases hq; exact hab p hb⟩

/-- The frames from any index on give the same run on two agreeing loops.

The two runs differ only in their states, which agree.

The first loop keeps what the frames keep, and its run ends with its reads in the sets. -/
theorem runFrames_agrees {block : BlockState} (covers : CoversBlock block account code)
    (hsender : account env.tx.sender) :
    ∀ (frames : List Frame) (index : Nat) (loop loop' : FrameLoop) (run : FrameRun),
      env.tx.frames.drop index = frames →
      FrameSteps.LoopHas (FrameKeeps fork block) loop →
      LoopAgrees account slot code loop loop' →
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      ReadsIn account slot run.state →
      ∃ run', runFrames fork blockEnv env gasPrice precompiles frames index loop' = .ok run' ∧
        run' = { run with state := run'.state } ∧ AgreesOn account slot code run.state run'.state
  | [], _, loop, loop', run, _, _, hrel, h, _ => by
    cases h
    obtain ⟨s, sb, rfl, has, -⟩ := hrel
    exact ⟨_, rfl, rfl, has⟩
  | frame :: rest, index, loop, loop', run, hdrop, valid, hrel, h, hreads => by
    have hframe : env.tx.frames[index]? = some frame := by
      have := congrArg (fun l => l[0]?) hdrop
      simpa using this
    have hdrop' : env.tx.frames.drop (index + 1) = rest := by
      rw [← List.drop_drop, hdrop]
      rfl
    rw [runFrames] at h ⊢
    have v1 := valid.openBatch index frame
    have r1 := hrel.openBatch index frame
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1 r1
    generalize (if frame.flags.atomicBatch = true ∧ loop'.batch.isNone = true then
      { loop' with batch := some ⟨index, loop'.run⟩ } else loop') = loop' at r1 ⊢
    clear valid hrel
    -- A frame of a failed batch never runs.
    by_cases hskip : loop.skip = true
    · have hskip' : loop'.skip = true := by
        obtain ⟨s, sb, rfl, -, -⟩ := r1
        exact hskip
      rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hskip')]
      exact runFrames_agrees covers hsender rest (index + 1) _ _ run hdrop'
        (v1.skip frame.flags.atomicBatch
          { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] } rfl)
        (r1.skip frame.flags.atomicBatch) h hreads
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    obtain ⟨s, sb, rfl, has, hab⟩ := r1
    dsimp only at h ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)]
    -- A `SENDER` frame needs the approval of execution, alike in both loops.
    by_cases hsa : frame.mode = FrameMode.sender ∧ (!loop.run.st.senderApproved) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsa)] at h
      cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsa)] at h ⊢
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have hex := mapError_ok_iff.mp hout
    -- The frame runs after the transient storage goes.
    have keeps := frameSteps_frameKeeps (fork := fork) block (blockEnv := blockEnv) (env := env)
      (gasPrice := gasPrice) (precompiles := precompiles)
    have vclear := keeps.clearTransient v1.1
    have vout := keeps.executeFrame hex vclear
    have gout : loop.run.state.ReadsLe outcome.run.state :=
      have g := FrameSteps.executeFrame_readsLe hex
      ⟨fun a ha => g.accountReads a ha, fun a k hk => g.storageReads a k hk⟩
    have hclear : AgreesOn account slot code { loop.run.state with transientStorage := ∅ }
        { s with transientStorage := ∅ } := by
      obtain ⟨aw, sw, cw, ca, sc, -, ar, sr, pc, vs⟩ := has.tracker
      exact ⟨has.blockState, ⟨aw, sw, cw, ca, sc, rfl, ar, sr, pc, vs⟩⟩
    -- Every read of the frame stays to the end of the run.
    have hgrowO : outcome.run.state.ReadsLe run.state := by
      have h' := h
      by_cases hcf : frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcf)] at h'
        cases h'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcf)] at h'
      by_cases hvf : frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hvf)] at h'
        cases h'
      rw [ite_eq_right_of_eq_false _ _ (eq_false hvf)] at h'
      refine TransactionState.ReadsLe.trans ?_ (runFrames_readsLe rest (index + 1) _ run h')
      repeat' split
      all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    obtain ⟨outcome', hex', hsameO, hagO⟩ := executeFrame_agrees covers hframe hsender
      (run := { loop.run with state := { loop.run.state with transientStorage := ∅ } }) hclear
      vclear.1.blockState ((CodeOrigin.ofBlock block).of_keepsCodeOrigin vclear.1)
      vclear.2.2 hex (ReadsIn.of_readsLe hgrowO hreads)
    dsimp only at hex'
    rw [hex']
    dsimp only [Except.mapError, bind, Except.bind]
    generalize outcome'.run.state = t at hsameO hagO
    subst hsameO
    dsimp only
    -- A failed proof frame makes both runs invalid.
    by_cases hcf : frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcf)] at h
      cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcf)] at h ⊢
    -- A failed `VERIFY` frame makes both runs invalid.
    by_cases hvf : frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvf)] at h
      cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvf)] at h ⊢
    exact runFrames_agrees covers hsender rest (index + 1) _ _ run hdrop'
      (v1.after keeps (run := { outcome.run with
        receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++ [outcome.receipt]
        st := { outcome.run.st with refunds := ∅ }
        journal := { outcome.run.journal with
          refund := outcome.run.journal.refund + outcome.refund } })
        vout gout _ _)
      (LoopAgrees.after ⟨s, sb, rfl, has, hab⟩ (run := { outcome.run with
        receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++ [outcome.receipt]
        st := { outcome.run.st with refunds := ∅ }
        journal := { outcome.run.journal with
          refund := outcome.run.journal.refund + outcome.refund } })
        hagO _ _ _ (by simp only [Option.isSome_map])) h hreads

end Loop

/-! ## The transaction -/

section Transaction

/-- A success related to a result makes that result a success, with a related value. -/
private theorem exists_ok_of_exceptRel {ε α β : Type} {r : α → β → Prop} {x : Except ε α}
    {y : Except ε β} {a : α} (h : ExceptRel r x y) (hx : x = .ok a) :
    ∃ b, y = .ok b ∧ r a b := by
  subst hx
  cases y with
  | error e => exact (ExceptRel.ok_error h).elim
  | ok b => exact ⟨b, rfl, h⟩

variable {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
  {fees : FrameFees} {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}

/-- A frame transaction keeps every read of the state it starts from. -/
theorem readsLe_processFrameTransaction {state : TransactionState} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    state.ReadsLe out.state :=
  (FrameSteps.readsLe state).processFrameTransaction
    (fun valid h => valid.trans (readsLe_modifyState h)) h (.refl state)

/-- A frame transaction run on two agreeing states gives the same output.

The two outputs differ only in their states, which agree.

The first state adds only reads to the block that the sets cover.

The first run ends with its reads in the sets.

The sets hold the sender. -/
theorem processFrameTransaction_agrees {block : BlockState}
    (covers : CoversBlock block account code) (hsender : account env.tx.sender)
    {state other : TransactionState}
    (hagree : AgreesOn account slot code state other)
    (hstart : (TransactionState.ofBlock block).ReadsMore state) {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out)
    (hreads : ReadsIn account slot out.state) :
    ∃ out', processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee other
        precompiles = .ok out' ∧
      out' = { out with state := out'.state } ∧
      AgreesOn account slot code out.state out'.state := by
  -- The checks only read, so the frames start with every write read.
  have hkeeps : FrameKeeps fork block state := by
    refine ⟨.of_readsMore hstart, (WritesRead.ofBlock block).of_readsMore hstart, fun _ a ha => ?_⟩
    -- The fresh state of the block has no pending code hash, and reads add none.
    have hpc : state.pendingCode = (TransactionState.ofBlock block).pendingCode := by
      rw [hstart.rest]
      rfl
    rw [hpc] at ha
    simp [TransactionState.ofBlock] at ha
  unfold processFrameTransaction at h ⊢
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  split at h
  · rename_i payer hpayer
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    cases h
    have hpaid := mapError_ok_iff.mp hpaid
    have htipped := mapError_ok_iff.mp htipped
    -- The credits read the payer and the coinbase.
    have hleT := readsLe_modifyState htipped
    have hreadsRun : ReadsIn account slot run.state :=
      ReadsIn.of_readsLe ((readsLe_modifyState hpaid).trans hleT) hreads
    have hp : account payer :=
      hreads.account _ (hleT.accountReads _ (TransactionState.mem_accountReads_modifyState hpaid))
    have hc : account blockEnv.coinbase :=
      hreads.account _ (TransactionState.mem_accountReads_modifyState htipped)
    obtain ⟨run', hrun', hsame, hagR⟩ := runFrames_agrees covers hsender env.tx.frames 0
      (.start env.tx state) (.start env.tx other) run (List.drop_zero)
      (FrameSteps.loopHas_start hkeeps)
      ⟨other, other, rfl, hagree, fun _ hp => nomatch hp⟩
      hrun hreadsRun
    dsimp only
    obtain ⟨paid', hpaid', hagP⟩ := exists_ok_of_exceptRel
      (hagR.createEther fork (.inr hp) _) hpaid
    obtain ⟨tipped', htipped', hagT⟩ := exists_ok_of_exceptRel
      (hagP.createEther fork (.inr hc) _) htipped
    rw [hrun']
    dsimp only [bind, Except.bind]
    generalize run'.state = r' at hsame hpaid' hagR
    subst hsame
    dsimp only
    rw [hpayer]
    dsimp only
    rw [hpaid']
    dsimp only [Except.mapError, bind, Except.bind]
    rw [htipped']
    exact ⟨_, rfl, rfl, hagT⟩
  · cases h

/-- A frame transaction accepted and run on a block state runs alike on an agreeing block state.

It is accepted there with an agreeing state, and gives the same output up to an agreeing state.

The sets cover the first block, and the run ends with its reads in the sets. -/
theorem frameTransaction_agrees {chainId : UInt64} {blockEnv : BlockEnvironment fork}
    {used : BlockGas} {block other : BlockState} {tx : FrameTransaction}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    (covers : CoversBlock block account code)
    (hagree : BlockState.AgreesOn account slot code block other)
    {included : FrameIncluded fork}
    {out : FrameTxOutput}
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv included.validation (included.env tx) included.fees
      baseFee blobBaseFee included.state precompiles = .ok out)
    (hreads : ReadsIn account slot out.state) :
    ∃ s', checkFrameInclusion chainId blockEnv used (.ofBlock other) tx =
        .ok { included with state := s' } ∧
      AgreesOn account slot code included.state s' ∧
      ∃ out', processFrameTransaction fork blockEnv included.validation (included.env tx)
          included.fees baseFee blobBaseFee s' precompiles = .ok out' ∧
        out' = { out with state := out'.state } ∧
        AgreesOn account slot code out.state out'.state := by
  have hreadsI := ReadsIn.of_readsLe (readsLe_processFrameTransaction h) hreads
  have hs := reads_checkFrameInclusion hcheck
  obtain ⟨included', hcheck', hsame, hagI⟩ :=
    checkFrameInclusion_agrees (TransactionState.AgreesOn.ofBlock hagree) hcheck hreadsI
  refine ⟨included'.state, hcheck'.trans (congrArg _ hsame), hagI, ?_⟩
  exact processFrameTransaction_agrees (env := included.env tx) (validation := included.validation)
    (fees := included.fees) covers (hreadsI.account _ hs) hagI
    (checkFrameInclusion_readsMore hcheck) h hreads

end Transaction

end EthLib.Execution.Transactions
