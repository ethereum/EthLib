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

The sets must hold the nonce manager when the transaction has nonce keys.

The sets play the part of a block access list in [EIP-7928, Scope and Inclusion][bal].

The frames follow [EIP-8141][eip-8141].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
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

/-- The reads of the nonce keys keep every read before them. -/
theorem readsLe_recordNonceReads (sender : Address) :
    ∀ (keys : List U256) (state : TransactionState),
      state.ReadsLe (recordNonceReads state sender keys)
  | [], state => .refl state
  | key :: keys, state =>
    (TransactionState.ReadsMore.recordStorageRead state NONCE_MANAGER
      (nonceSlot sender key)).readsLe.trans (readsLe_recordNonceReads sender keys _)

/-- The reads of the nonce keys hold the slot of each key. -/
theorem mem_recordNonceReads (sender : Address) :
    ∀ (keys : List U256) (state : TransactionState), ∀ key ∈ keys,
      nonceSlot sender key ∈
        (recordNonceReads state sender keys).storageReads.getD NONCE_MANAGER ∅
  | [], _, _, hk => nomatch hk
  | k :: keys, state, key, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (readsLe_recordNonceReads sender keys _).storageReads _ _
        ((TransactionState.mem_storageReads_recordStorageRead _ _ _ _ _).mpr (.inl ⟨rfl, rfl⟩))
    · exact mem_recordNonceReads sender keys _ key hk

/-- The reads of the nonce keys keep the agreement of two states. -/
theorem _root_.EthLib.Execution.State.TransactionState.AgreesOn.recordNonceReads
    {s1 s2 : TransactionState} (h : AgreesOn account slot code s1 s2) (sender : Address)
    (keys : List U256) :
    AgreesOn account slot code (FrameTransactions.recordNonceReads s1 sender keys)
      (FrameTransactions.recordNonceReads s2 sender keys) := by
  induction keys generalizing s1 s2 with
  | nil => exact h
  | cons key keys ih => exact ih (h.recordStorageRead _ _)

/-- The check of the nonce domain succeeds alike on an agreeing state.

The sets must hold the sender and the slot of each nonce key. -/
theorem checkNonceSet_agrees {s1 s2 c1 : TransactionState} {tx : FrameTransaction}
    (h : AgreesOn account slot code s1 s2) (hsender : account tx.sender)
    (hslots : ∀ key ∈ tx.nonceKeys, slot NONCE_MANAGER (nonceSlot tx.sender key))
    (hc : checkNonceSet s1 tx = .ok c1) :
    ∃ c2, checkNonceSet s2 tx = .ok c2 ∧ AgreesOn account slot code c1 c2 := by
  have hseq : ∀ key ∈ tx.nonceKeys,
      currentNonceSeq s2 tx.sender key = currentNonceSeq s1 tx.sender key := fun key hk => by
    unfold currentNonceSeq
    rw [h.getStorage_eq (.inr (.inr (hslots key hk)))]
  unfold checkNonceSet at hc ⊢
  split at hc
  · rename_i hempty
    rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)]
    obtain ⟨u, hu, hc⟩ := bind_ok_iff.mp hc
    cases hc
    refine ⟨_, ?_, h.recordAccountRead _⟩
    rw [h.getAccount_eq (.inr hsender), hu]
    rfl
  · rename_i hempty
    rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)]
    obtain ⟨u, hu, hc⟩ := bind_ok_iff.mp hc
    cases hc
    refine ⟨_, ?_, h.recordNonceReads _ _⟩
    have key : ∀ (F G : U256 → PUnit → Except NonceError (ForInStep PUnit)) (X : TransactionState),
        (∀ x ∈ tx.nonceKeys, F x = G x) → forIn tx.nonceKeys PUnit.unit G = .ok u →
        (do forIn tx.nonceKeys PUnit.unit F; pure X : Except NonceError TransactionState) =
          .ok X := by
      intro F G X hFG hG
      have hfor : ∀ l : List U256, (∀ x ∈ l, F x = G x) →
          forIn l PUnit.unit F = forIn l PUnit.unit G := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hl
          simp only [List.forIn_cons, hl x List.mem_cons_self,
            ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
      rw [hfor _ hFG, hG]
      rfl
    exact key _ _ _ (fun x hx => by simp only [hseq x hx]) hu

/-- The check of the nonce domain keeps every read, and reads the slot of each nonce key. -/
theorem reads_checkNonceSet {s c : TransactionState} {tx : FrameTransaction}
    (hc : checkNonceSet s tx = .ok c) :
    s.ReadsLe c ∧ ∀ key ∈ tx.nonceKeys,
      nonceSlot tx.sender key ∈ c.storageReads.getD NONCE_MANAGER ∅ := by
  unfold checkNonceSet at hc
  split at hc
  · rename_i hempty
    obtain ⟨_, -, hc⟩ := bind_ok_iff.mp hc
    cases hc
    refine ⟨(TransactionState.ReadsMore.recordAccountRead _ _).readsLe, fun key hk => ?_⟩
    rw [List.isEmpty_iff] at hempty
    rw [hempty] at hk
    cases hk
  · obtain ⟨_, -, hc⟩ := bind_ok_iff.mp hc
    cases hc
    exact ⟨readsLe_recordNonceReads _ _ _, mem_recordNonceReads _ _ _⟩

/-- The checks of a frame transaction read its sender and the slot of each of its nonce keys. -/
theorem reads_checkFrameInclusion {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (h : checkFrameInclusion chainId env used state tx = .ok included) :
    tx.sender ∈ included.state.accountReads ∧ ∀ key ∈ tx.nonceKeys,
      nonceSlot tx.sender key ∈ included.state.storageReads.getD NONCE_MANAGER ∅ := by
  unfold checkFrameInclusion at h
  split at h
  · obtain ⟨validation, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨checked, hcheck, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hle, hkeys⟩ := reads_checkNonceSet (mapError_ok_iff.mp hcheck)
    exact ⟨hle.accountReads _
      ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)), hkeys⟩
  · cases h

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
  unfold checkFrameInclusion at h ⊢
  split at h
  · rename_i since
    rw [dite_eq_left_of_eq_true (eq_true since)]
    obtain ⟨validation, hv, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hcap, h⟩ := bind_ok_iff.mp h
    obtain ⟨fees, hfees, h⟩ := bind_ok_iff.mp h
    obtain ⟨checked, hcheck, h⟩ := bind_ok_iff.mp h
    cases h
    have hcheck := mapError_ok_iff.mp hcheck
    obtain ⟨hle, hkeys⟩ := reads_checkNonceSet hcheck
    have hs : account tx.sender := hreads.account _ (hle.accountReads _
      ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)))
    have hslots : ∀ key ∈ tx.nonceKeys, slot NONCE_MANAGER (nonceSlot tx.sender key) :=
      fun key hk => hreads.slot _ _ (hkeys key hk)
    have hacc := (hagree.recordAccountRead tx.sender).getAccount_eq (.inr hs)
    obtain ⟨c2, hc2, hagreeC⟩ := checkNonceSet_agrees (hagree.recordAccountRead tx.sender) hs
      hslots hcheck
    refine ⟨⟨since, validation, fees,
      ((state.recordAccountRead tx.sender).getAccount tx.sender).nonce, c2⟩, ?_, rfl, hagreeC⟩
    rw [hv]
    dsimp only [bind, Except.bind, frameReservations]
    rw [hcap]
    dsimp only
    rw [hfees]
    dsimp only
    rw [hc2, hacc]
    rfl
  · cases h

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
private theorem writesRead_writePendingCode {frame : Option FrameView} {tx : TransactionState}
    (w : WritesRead fork frame tx) (hp : .hegota ≤ fork → PendingRead tx) :
    WritesRead fork frame (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt _ hfork]
    exact w
  have hp := hp (Nat.le_of_not_lt hfork)
  refine (TransactionState.writePendingCode_induction
    (P := fun t => t.accountReads = tx.accountReads ∧ WritesRead fork frame t) fork ⟨rfl, w⟩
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

/-- The reads of every write depend on the transaction of the frame only, not on the frame. -/
theorem _root_.EthLib.Execution.Evm.WritesRead.of_env {v v' : FrameView} {s : TransactionState}
    (w : WritesRead fork (some v) s) (he : v'.env = v.env) : WritesRead fork (some v') s := by
  refine ⟨w.account, fun hp a k hk => (w.slot hp a k hk).imp_right ?_⟩
  rintro ⟨view, hv, ha, k', hk', hkey⟩
  cases hv
  exact ⟨v', rfl, ha, k', he ▸ hk', he ▸ hkey⟩

/-- What the frames of a transaction with `env` keep of the state, from the block `block`.

The block and the origin of the code hashes stay, and every write is read.

From Hegotá, every address with a pending code hash is read. -/
def FrameKeeps (fork : Fork) (block : BlockState) (env : FrameTxEnv) (s : TransactionState) :
    Prop :=
  KeepsCodeOrigin fork (.ofBlock block) s ∧ WritesRead fork (some ⟨env, 0, []⟩) s ∧
    (.hegota ≤ fork → ∀ address ∈ s.pendingCode, address ∈ s.accountReads)

/-- Each step of a frame transaction keeps the block and the origin of the code hashes.

It also keeps the reads of the writes. -/
theorem frameSteps_frameKeeps (block : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameKeeps fork block env) where
  read _ valid := ⟨valid.1.trans (.of_readsMore (.recordAccountRead _ _)),
    valid.2.1.of_readsMore (.recordAccountRead _ _),
    pendingRead_of_readsMore (.recordAccountRead _ _) valid.2.2⟩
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
  approve henv valid h := by
    refine ⟨valid.1.trans (rel_of_approved (P := KeepsCodeOrigin fork) KeepsCodeOrigin.refl
      KeepsCodeOrigin.trans (fun h => .incrementNonce h) (fun h => .setAccountBalance h)
      (fun h => .setStorage h) h), ?_, ?_⟩
    · rcases attemptApproval_approved h with rfl | ⟨mid, _, _, hc, hb, -, -⟩
      · exact valid.2.1
      · rw [henv] at hc
        exact (valid.2.1.consumeNonceSet (view := ⟨env, 0, []⟩) rfl hc).modifyState hb
    -- An approval writes no pending code hash and keeps every read.
    · have r := rel_of_approved
        (P := fun a b : TransactionState => a.ReadsLe b ∧ b.pendingCode = a.pendingCode)
        (fun _ => ⟨.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
        (fun h => ⟨readsLe_modifyState h, TransactionState.pendingCode_modifyState h⟩)
        (fun h => ⟨readsLe_modifyState h, TransactionState.pendingCode_modifyState h⟩)
        (fun h => ⟨readsLe_setStorage h, TransactionState.pendingCode_setStorage h⟩) h
      exact fun hf => PendingRead.of_readsLe r.1 r.2 (valid.2.2 hf)
  call valid hprep hrun := by
    have kfirst : KeepsCodeOrigin fork _ _ := framePrepare_rel (R := KeepsCodeOrigin fork)
      KeepsCodeOrigin.refl KeepsCodeOrigin.trans
      (fun _ _ => .of_readsMore (.recordAccountRead _ _)) hprep
    have wfirst := framePrepare_rel
      (R := fun a b => WritesRead fork (some ⟨env, 0, []⟩) a →
        WritesRead fork (some ⟨env, 0, []⟩) b)
      (fun _ w => w) (fun hab hbc w => hbc (hab w))
      (fun _ _ w => w.of_readsMore (.recordAccountRead _ _)) hprep valid.2.1
    have henv := txEnv_prepareFirstFrame hprep
    refine ⟨(valid.1.trans kfirst).trans (keepsCodeOrigin_processMessage hrun), ?_,
      fun hf => pendingRead_frameCall hprep hrun (valid.2.2 hf)⟩
    have w1 : WritesRead fork _ _ := writesRead_processMessage hrun
      (by rw [henv]; exact wfirst.of_env (by rfl))
    rw [henv] at w1
    change WritesRead fork (some (FrameView.mk env _ _)) _ at w1
    exact w1.of_env (by rfl)
  -- The write empties the pending code hashes from Hegotá, and keeps every read.
  writePending _ _ _ _ valid := ⟨valid.1.trans (keepsCodeOrigin_writePendingCode _),
    writesRead_writePendingCode valid.2.1 valid.2.2, fun hf a ha => by
      rw [TransactionState.writePendingCode,
        ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hf))] at ha
      simp at ha⟩
  setDelegate _ _ valid h := ⟨valid.1.trans (.setCode h), valid.2.1.setCode h, fun hf =>
    PendingRead.of_readsLe (readsLe_setCode h) (TransactionState.pendingCode_setCode h)
      (valid.2.2 hf)⟩
  restore vrun vpoint hr := ⟨vpoint.1.trans
      (KeepsCodeOrigin.restoreTxState hr (vrun.1.parent.trans vpoint.1.parent.symm)),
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

The sets must hold the target of the frame, the sender and its nonce domain. -/
theorem defaultVerifyCode_agrees {s1 s2 : TransactionState} (h : AgreesOn account slot code s1 s2)
    {view : FrameView} {frame : Frame} (hframe : view.frame? = some frame)
    (htarget : account (view.env.tx.resolveTarget frame)) (hsender : account view.env.tx.sender)
    (hslots : ∀ key ∈ view.env.tx.nonceKeys,
      slot NONCE_MANAGER (nonceSlot view.env.tx.sender key))
    (hnm : view.env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) (pool : Nat) (st : FrameTxState) :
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
  · exact attemptApproval_agrees h hframe htarget hsender hslots hnm _ _ _
  · rfl

/-- The claim of a proof frame with its reads in the sets holds alike on an agreeing state.

The two states after it agree. -/
theorem proveClaim_agrees {block : BlockState} (covers : CoversBlock block account code)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    (hframe : env.tx.frames[index]? = some frame) (hproof : frame.mode = .proof)
    (hsender : account env.tx.sender)
    (hslots : ∀ key ∈ env.tx.nonceKeys, slot NONCE_MANAGER (nonceSlot env.tx.sender key))
    (hnm : env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) {run : FrameRun}
    {other : TransactionState} (hagree : AgreesOn account slot code run.state other)
    (horigin : CodeOrigin fork block run.state) {holds : Bool} {state : TransactionState}
    (h : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (holds, state))
    (hreads : ReadsIn account slot state) :
    ∃ state', proveClaim fork blockEnv env gasPrice precompiles index frame
        { run with state := other } = .ok (holds, state') ∧
      AgreesOn account slot code state state' := by
  unfold proveClaim at h ⊢
  dsimp only at h ⊢
  generalize frame.resolveClaim (U256.fromBeBytes env.signatureHash) = claim at h ⊢
  obtain ⟨key, msg, proof⟩ := claim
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
  -- A contract verifier runs alike, in a proof frame, which is no assertion frame.
  obtain ⟨⟨evm', hheld'⟩, hrun', hrest, hstate⟩ := processMessage_agrees covers
    (fun view hview => by
      obtain rfl := (Option.some.inj hview).symm
      exact ⟨hsender, hslots, hnm⟩)
    hag1 horigin1 hmem1
    (fun ⟨view, fr, hv, hf, hm⟩ => by
      obtain rfl := (Option.some.inj hv).symm
      change env.tx.frames[index]? = some fr at hf
      rw [hframe] at hf
      cases hf
      rw [hproof] at hm
      cases hm)
    hrun ⟨hreads.account, hreads.slot⟩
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

/-- The set-delegate operation gives agreeing outcomes on agreeing states, at an agreed sender. -/
theorem setDelegateOperation_agrees {state other : TransactionState}
    (hagree : AgreesOn account slot code state other) {env : FrameTxEnv}
    (hsender : account env.tx.sender) (frame : Frame) (gasLeft pool : Nat) :
    SetDelegateAgrees account slot code (setDelegateOperation fork state env frame gasLeft pool)
      (setDelegateOperation fork other env frame gasLeft pool) := by
  unfold setDelegateOperation
  dsimp only
  -- Both states agree on whether the sender is alive.
  rw [hagree.isAccountAlive_eq (.inr hsender)]
  by_cases hsize : frame.data.size = SET_DELEGATE_DATA_LENGTH
  rotate_left
  · rw [dite_eq_right hsize, dite_eq_right hsize]
    exact .reverted
  rw [dite_eq_left hsize, dite_eq_left hsize]
  by_cases hzero : setDelegateAddress frame.data hsize = NULL_ADDRESS
  · rw [ite_eq_left hzero, ite_eq_left hzero]
    exact .reverted
  rw [ite_eq_right hzero, ite_eq_right hzero]
  cases hclaim : env.hasClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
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
  -- Both writes of the indicator agree.
  have hset := hagree.setCode fork (.inr hsender)
    (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize))
  revert hset
  cases state.setCode fork env.tx.sender
      (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) <;>
    cases other.setCode fork env.tx.sender
      (ecdsaDisabledIndicator (setDelegateAddress frame.data hsize)) <;>
    intro hset <;> simp only [ExceptRel] at hset
  · subst hset
    exact .aborted _
  · exact .written _ _ hset

/-- A frame with its reads in the sets gives the same outcome on an agreeing state.

The two outcomes differ only in their loop states, which agree.

The frame is the frame at `index` of the transaction.

The sets hold its sender and nonce domain.

The state sits on the block that the sets cover, with code hashes from it.

Its writes are read. -/
theorem executeFrame_agrees {block : BlockState} (covers : CoversBlock block account code)
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    (hframe : env.tx.frames[index]? = some frame) (hsender : account env.tx.sender)
    (hslots : ∀ key ∈ env.tx.nonceKeys, slot NONCE_MANAGER (nonceSlot env.tx.sender key))
    (hnm : env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) {run : FrameRun}
    {other : TransactionState} (hagree : AgreesOn account slot code run.state other)
    (hparent : run.state.parent = block) (horigin : CodeOrigin fork block run.state)
    (hwrites : WritesRead fork (some ⟨env, index, run.receipts⟩) run.state)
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
    obtain ⟨state', hc', hag⟩ := proveClaim_agrees covers hframe hproof hsender hslots hnm hagree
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
  by_cases hv : frame.mode = FrameMode.verify ∧ ¬target ∈ precompileAddresses fork ∧
      (!isProtocolVerifier fork target) = true ∧
      ((run.state.recordAccountRead target).getAccount target).codeHash = EMPTY_CODE_HASH
  -- The default code of a `VERIFY` frame.
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    have hdv := fun ht : account target => defaultVerifyCode_agrees (fork := fork) hag1
      (view := ⟨env, index, run.receipts⟩) hframe (htdef ▸ ht) hsender hslots hnm
      frame.limits.state.toNat run.st
    have hgoal : ∀ ht : account target, ((other.recordAccountRead target).getAccount
        target).codeHash = EMPTY_CODE_HASH := fun ht => by
      rw [hag1.getAccount_eq (.inr ht)]
      exact hv.2.2.2
    cases hd : defaultVerifyCode fork (run.state.recordAccountRead target)
      ⟨env, index, run.receipts⟩ frame.limits.state.toNat run.st frame with
    | approved st' pool' stt =>
      rw [hd] at h
      cases h
      obtain ⟨scope, ha⟩ := defaultVerifyCode_approved hd
      have hle : TransactionState.ReadsLe _ _ := rel_of_approved TransactionState.ReadsLe.refl
        (fun hab hbc => hab.trans hbc) (fun h => readsLe_modifyState h)
        (fun h => readsLe_modifyState h) (fun h => readsLe_setStorage h) ha
      have ht : account target := hreads.account _ (hle.accountReads _ hmem1)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hv.1, hv.2.1, hv.2.2.1, hgoal ht⟩)]
      have hd2 := hdv ht
      rw [hd] at hd2
      obtain ⟨state', heq, hagS⟩ := hd2
      rw [heq]
      exact ⟨_, rfl, rfl, hagS⟩
    | refused =>
      rw [hd] at h
      cases h
      have ht : account target := hreads.account _ hmem1
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hv.1, hv.2.1, hv.2.2.1, hgoal ht⟩)]
      have hd2 := hdv ht
      rw [hd] at hd2
      change _ = _ at hd2
      rw [hd2]
      exact ⟨_, rfl, rfl, hag1⟩
    | halted =>
      rw [hd] at h
      cases h
      have ht : account target := hreads.account _ hmem1
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hv.1, hv.2.1, hv.2.2.1, hgoal ht⟩)]
      have hd2 := hdv ht
      rw [hd] at hd2
      change _ = _ at hd2
      rw [hd2]
      exact ⟨_, rfl, rfl, hag1⟩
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
  have hparent2 : s2.parent = block := by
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
            obtain ⟨_, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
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
  rw [hacc, ite_eq_right_of_eq_false _ _ (eq_false hv)]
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
  rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hpay.mp hval)), frameCall_state s2' s2]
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
            obtain ⟨_, -, -, -, -, -, -, hset⟩ := setDelegateOperation_eq_written hw
            exact (readsLe_writePendingCode _).trans (readsLe_setCode hset)
        · cases h'
          exact readsLe_writePendingCode _
      · cases h'
        exact .refl _
    have hreadsE : ReadsIn account slot evm.state := ReadsIn.of_readsLe hout hreads
    obtain ⟨first', h2, hsame, hfirst⟩ := prepareFirstFrame_agrees covers hag2 hparent2 horigin2
      hprep (ReadsIn.of_readsLe (readsLe_processMessage hrun) hreadsE)
    have hframe1 : FrameReadsIn account slot first.message.txEnv := by
      rw [txEnv_prepareFirstFrame hprep]
      intro view hview
      obtain rfl := (Option.some.inj hview).symm
      exact ⟨hsender, hslots, hnm⟩
    have hcurrent : first.message.currentTarget ∈ first.state.accountReads := by
      rw [currentTarget_prepareFirstFrame hprep]
      exact currentRead_prepareFirstFrame (fun t ht => (Option.some.inj ht).symm) hprep
    have hwrites1 : AssertFrame first.message.txEnv →
        WritesRead fork first.message.txEnv.frame first.state := fun _ => by
      rw [txEnv_prepareFirstFrame hprep]
      exact rel_prepareFirstFrame
        (R := fun a b => WritesRead fork (some ⟨env, index, run.receipts⟩) a →
          WritesRead fork (some ⟨env, index, run.receipts⟩) b)
        (fun _ w => w) (fun hab hbc w => hbc (hab w))
        (fun s a w => w.of_readsMore (.recordAccountRead s a))
        (fun h w => w.modifyState h) (fun h w => w.setCode h) hprep (hwrites.of_readsMore hm2)
    have horigin1 := horigin2.of_keepsCodeOrigin (keepsCodeOrigin_prepareFirstFrame hprep)
    obtain ⟨⟨evm', hheld'⟩, hrun', hrest, hstate⟩ := processMessage_agrees covers hframe1
      hfirst horigin1 hcurrent hwrites1 hrun hreadsE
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
          ((run.state.recordAccountRead target).getAccount target) = true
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
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 l3 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
      dsimp only [rr]
      split
      · exact gout.trans ⟨fun _ h => h, fun _ _ h => h⟩
      · exact gout
    have g3 : r2.state.ReadsLe l3.run.state := by
      dsimp only [l3, l2, l1]
      repeat' split
      all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    exact gout.trans (g3.trans (runFrames_readsLe rest (index + 1) l3 run h))

/-- Two loop states that are equal up to their states, which agree.

That holds of the run, and of each point that the loop can roll back to. -/
def LoopAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (loop loop' : FrameLoop) : Prop :=
  ∃ s sb sp : TransactionState,
    loop' = { loop with
      run := { loop.run with state := s }
      batch := loop.batch.map fun p => { p with run := { p.run with state := sb } }
      prefixEnd := loop.prefixEnd.map fun p => { p with run := { p.run with state := sp } } } ∧
    AgreesOn account slot code loop.run.state s ∧
    (∀ p, loop.batch = some p → AgreesOn account slot code p.run.state sb) ∧
    (∀ p, loop.prefixEnd = some p → AgreesOn account slot code p.run.state sp)

/-- A frame with the atomic batch flag may open a batch, alike in two agreeing loops. -/
theorem LoopAgrees.openBatch {loop loop' : FrameLoop}
    (hrel : LoopAgrees account slot code loop loop') (index : Nat) (frame : Frame) :
    LoopAgrees account slot code
      (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop)
      (if frame.flags.atomicBatch = true ∧ loop'.batch.isNone = true then
        { loop' with batch := some ⟨index, loop'.run⟩ } else loop') := by
  obtain ⟨s, sb, sp, rfl, has, hab, hap⟩ := hrel
  simp only [Option.isNone_map]
  by_cases hc : frame.flags.atomicBatch = true ∧ loop.batch.isNone = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine ⟨s, s, sp, rfl, has, fun p hp => ?_, hap⟩
    cases hp
    exact has
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact ⟨s, sb, sp, rfl, has, hab, hap⟩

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
  obtain ⟨s, sb, sp, rfl, has, hab, hap⟩ := hrel
  cases batched
  · exact ⟨s, sb, sp, rfl, has, (fun _ hp => nomatch hp), hap⟩
  · exact ⟨s, sb, sp, rfl, has, hab, hap⟩

/-- The loop after a frame keeps two loops in agreement, when the runs after the frame agree. -/
theorem LoopAgrees.after {loop loop' : FrameLoop} (hrel : LoopAgrees account slot code loop loop')
    {run : FrameRun} {t : TransactionState} (ht : AgreesOn account slot code run.state t)
    (index : Nat) (failed ends ends' : Prop) [Decidable failed] [Decidable ends]
    [Decidable ends'] (hends : ends' ↔ ends) :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    let l1' : FrameLoop := { loop' with run := { run with state := t } }
    let l2' : FrameLoop := match l1'.batch with
      | some point =>
        if failed then
          if ends' then { l1' with run := { run with state := t }.rollback point, batch := none }
          else { l1' with run := { run with state := t }.rollback point, skip := true }
        else if ends' then { l1' with batch := none } else l1'
      | none => l1'
    LoopAgrees account slot code
      (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
        { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2)
      (if l2'.prefixEnd.isNone ∧ l2'.run.st.payer.isSome then
        { l2' with prefixEnd := some ⟨index + 1, l2'.run⟩ } else l2') := by
  obtain ⟨s, sb, sp, rfl, has, hab, hap⟩ := hrel
  intro l1 l2 l1' l2'
  -- First the rollback of a batch, then the end of the validation prefix.
  have h2 : ∃ s2 sb2 : TransactionState,
      l2' = { l2 with
        run := { l2.run with state := s2 }
        batch := l2.batch.map fun p => { p with run := { p.run with state := sb2 } }
        prefixEnd := l2.prefixEnd.map fun p => { p with run := { p.run with state := sp } } } ∧
      AgreesOn account slot code l2.run.state s2 ∧
      (∀ p, l2.batch = some p → AgreesOn account slot code p.run.state sb2) ∧
      l2.prefixEnd = loop.prefixEnd := by
    dsimp only [l2', l1', l2, l1]
    cases hb : loop.batch with
    | none => exact ⟨t, sb, rfl, ht, (fun p hp => nomatch hp), rfl⟩
    | some p =>
      dsimp only [Option.map]
      have hr := ht.restoreTxState (hab p hb).tracker
      by_cases hf : failed
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
        by_cases he : ends
        · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
            ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
          exact ⟨_, sb, rfl, hr, (fun p hp => nomatch hp), rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
          exact ⟨_, sb, rfl, hr, fun q hq => by cases hq; exact hab p hb, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
        by_cases he : ends
        · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
            ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
          exact ⟨t, sb, rfl, ht, (fun p hp => nomatch hp), rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
          exact ⟨t, sb, rfl, ht, fun q hq => by cases hq; exact hab p hb, rfl⟩
  obtain ⟨s2, sb2, heq, has2, hab2, hpe⟩ := h2
  rw [heq]
  simp only [Option.isNone_map]
  by_cases hc : l2.prefixEnd.isNone = true ∧ l2.run.st.payer.isSome = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine ⟨s2, sb2, s2, ?_, has2, hab2, fun p hp => ?_⟩
    · rfl
    · cases hp
      exact has2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact ⟨s2, sb2, sp, rfl, has2, hab2, fun p hp => hap p (hpe ▸ hp)⟩

/-- A failed unbatched ASSERT restores the validation checkpoint and skips the suffix.

The run keeps the failed frame's reads and applies the rollback to the receipts. -/
theorem runFrames_failedAssert_rollback {frame : Frame} {rest : List Frame}
    {index : Nat} {loop : FrameLoop} {outcome : FrameOutcome} {point : FrameCheckpoint}
    (unbatched : frame.flags.atomicBatch = false) (active : loop.skip = false)
    (assertion : frame.mode = .assert) (failed : outcome.receipt.status = .failure)
    (saved : loop.prefixEnd = some point)
    (executed : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome) :
    runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok { point.run with
        state := outcome.run.state.restoreTxState point.run.state
        receipts := (point.run.receipts ++
          ((applyRefunds outcome.run.receipts outcome.run.st.refunds ++
            [outcome.receipt]).drop point.first).map FrameReceipt.unrolled) ++
          rest.map (fun _ => skippedReceipt) } := by
  have notSender : ¬ (frame.mode = FrameMode.sender ∧ (!loop.run.st.senderApproved) = true) := by
    rintro ⟨mode, _⟩
    rw [assertion] at mode
    cases mode
  have notProof :
      ¬ (frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure) := by
    rintro ⟨mode, _⟩
    rw [assertion] at mode
    cases mode
  have notVerify :
      ¬ (frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure) := by
    rintro ⟨mode, _⟩
    rw [assertion] at mode
    cases mode
  have assertFailed :
      frame.mode = FrameMode.assert ∧ outcome.receipt.status = FrameStatus.failure :=
    ⟨assertion, failed⟩
  rw [runFrames]
  simp only [unbatched, Bool.false_eq_true, false_and, ↓reduceIte, active, notSender]
  rw [executed]
  dsimp only [Except.mapError, bind, Except.bind]
  simp only [assertFailed, ↓reduceIte, saved] <;> rfl

/-- The rollback keeps the writes and approval state of the saved validation checkpoint. -/
theorem runFrames_failedAssert_writes {frame : Frame} {rest : List Frame}
    {index : Nat} {loop : FrameLoop} {outcome : FrameOutcome} {point : FrameCheckpoint}
    {run : FrameRun} (unbatched : frame.flags.atomicBatch = false) (active : loop.skip = false)
    (assertion : frame.mode = .assert) (failed : outcome.receipt.status = .failure)
    (saved : loop.prefixEnd = some point)
    (executed : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (computed : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok run) :
    run.state.accountWrites = point.run.state.accountWrites ∧
      run.state.storageWrites = point.run.state.storageWrites ∧
      run.state.codeWrites = point.run.state.codeWrites ∧ run.st = point.run.st := by
  have restored := runFrames_failedAssert_rollback (rest := rest)
    unbatched active assertion failed saved executed
  rw [restored] at computed
  cases computed
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The frames from any index on give the same run on two agreeing loops.

The two runs differ only in their states, which agree.

The first loop keeps what the frames keep, and its run ends with its reads in the sets. -/
theorem runFrames_agrees {block : BlockState} (covers : CoversBlock block account code)
    (hsender : account env.tx.sender)
    (hslots : ∀ key ∈ env.tx.nonceKeys, slot NONCE_MANAGER (nonceSlot env.tx.sender key))
    (hnm : env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) :
    ∀ (frames : List Frame) (index : Nat) (loop loop' : FrameLoop) (run : FrameRun),
      env.tx.frames.drop index = frames →
      FrameSteps.LoopHas (FrameKeeps fork block env) loop →
      LoopAgrees account slot code loop loop' →
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      ReadsIn account slot run.state →
      ∃ run', runFrames fork blockEnv env gasPrice precompiles frames index loop' = .ok run' ∧
        run' = { run with state := run'.state } ∧ AgreesOn account slot code run.state run'.state
  | [], _, loop, loop', run, _, _, hrel, h, _ => by
    cases h
    obtain ⟨s, sb, sp, rfl, has, -, -⟩ := hrel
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
        obtain ⟨s, sb, sp, rfl, -, -, -⟩ := r1
        exact hskip
      rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hskip')]
      exact runFrames_agrees covers hsender hslots hnm rest (index + 1) _ _ run hdrop'
        (v1.skip frame.flags.atomicBatch
          { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] } rfl)
        (r1.skip frame.flags.atomicBatch) h hreads
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    obtain ⟨s, sb, sp, rfl, has, hab, hap⟩ := r1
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
      obtain ⟨aw, sw, cw, ca, sc, -, ar, sr, pc⟩ := has.tracker
      exact ⟨has.parent, ⟨aw, sw, cw, ca, sc, rfl, ar, sr, pc⟩⟩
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
      by_cases haf : frame.mode = FrameMode.assert ∧ outcome.receipt.status = FrameStatus.failure
      · rw [ite_eq_left_of_eq_true _ _ (eq_true haf)] at h'
        cases h'
        split <;> exact ⟨fun _ h => h, fun _ _ h => h⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false haf)] at h'
        refine TransactionState.ReadsLe.trans ?_ (runFrames_readsLe rest (index + 1) _ run h')
        repeat' split
        all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    obtain ⟨outcome', hex', hsameO, hagO⟩ := executeFrame_agrees covers hframe hsender hslots hnm
      (run := { loop.run with state := { loop.run.state with transientStorage := ∅ } }) hclear
      vclear.1.parent ((CodeOrigin.ofBlock block).of_keepsCodeOrigin vclear.1)
      (vclear.2.1.of_env (by rfl)) vclear.2.2 hex (ReadsIn.of_readsLe hgrowO hreads)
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
    -- A failed `ASSERT` frame rolls both runs back to the end of the validation prefix.
    by_cases haf : frame.mode = FrameMode.assert ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true haf)] at h ⊢
      cases h
      cases hpe : loop.prefixEnd with
      | none => exact ⟨_, rfl, rfl, hagO⟩
      | some p => exact ⟨_, rfl, rfl, hagO.restoreTxState (hap p hpe).tracker⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false haf)] at h ⊢
    exact runFrames_agrees covers hsender hslots hnm rest (index + 1) _ _ run hdrop'
      (v1.after keeps (run := { outcome.run with
        receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++ [outcome.receipt]
        st := { outcome.run.st with refunds := ∅ }
        journal := { outcome.run.journal with
          refund := outcome.run.journal.refund + outcome.refund } })
        vout gout index _ _)
      (LoopAgrees.after ⟨s, sb, sp, rfl, has, hab, hap⟩ (run := { outcome.run with
        receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++ [outcome.receipt]
        st := { outcome.run.st with refunds := ∅ }
        journal := { outcome.run.journal with
          refund := outcome.run.journal.refund + outcome.refund } })
        hagO index _ _ _ (by simp only [Option.isSome_map])) h hreads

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
    (fun valid h => valid.trans (readsLe_modifyState h))
    (fun valid h => valid.trans (readsLe_deleteMarkedAccounts h)) h (.refl state)

/-- A frame transaction run on two agreeing states gives the same output.

The two outputs differ only in their states, which agree.

The first state adds only reads to the block that the sets cover.

The first run ends with its reads in the sets.

The sets hold the sender, the slot of each nonce key, and the nonce manager when there are keys. -/
theorem processFrameTransaction_agrees {block : BlockState}
    (covers : CoversBlock block account code) (hsender : account env.tx.sender)
    (hslots : ∀ key ∈ env.tx.nonceKeys, slot NONCE_MANAGER (nonceSlot env.tx.sender key))
    (hnm : env.tx.nonceKeys ≠ [] → account NONCE_MANAGER) {state other : TransactionState}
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
  have hkeeps : FrameKeeps fork block env state := by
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
    obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
    cases h
    have hpaid := mapError_ok_iff.mp hpaid
    have htipped := mapError_ok_iff.mp htipped
    have hdeleted := mapError_ok_iff.mp hdeleted
    -- The deletion of the marked accounts reads each one, from Glamsterdam.
    have hleD := readsLe_deleteMarkedAccounts hdeleted
    have hmarked : fork ≥ .glamsterdam → ∀ address ∈ run.journal.marked, account address :=
      fun hg address mem => hreads.account _ (mem_accountReads_deleteMarkedAccounts hg hdeleted mem)
    -- The credits read the payer and the coinbase.
    have hleT := (readsLe_modifyState htipped).trans hleD
    have hreadsRun : ReadsIn account slot run.state :=
      ReadsIn.of_readsLe ((readsLe_modifyState hpaid).trans hleT) hreads
    have hp : account payer :=
      hreads.account _ (hleT.accountReads _ (TransactionState.mem_accountReads_modifyState hpaid))
    have hc : account blockEnv.coinbase :=
      hreads.account _ (hleD.accountReads _ (TransactionState.mem_accountReads_modifyState htipped))
    obtain ⟨run', hrun', hsame, hagR⟩ := runFrames_agrees covers hsender hslots hnm env.tx.frames 0
      (.start env.tx state) (.start env.tx other) run (List.drop_zero)
      (FrameSteps.loopHas_start hkeeps)
      ⟨other, other, other, rfl, hagree, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp)⟩
      hrun hreadsRun
    dsimp only
    obtain ⟨paid', hpaid', hagP⟩ := exists_ok_of_exceptRel
      (hagR.createEther fork (.inr hp) _) hpaid
    obtain ⟨tipped', htipped', hagT⟩ := exists_ok_of_exceptRel
      (hagP.createEther fork (.inr hc) _) htipped
    obtain ⟨deleted', hdeleted', hagD⟩ := deleteMarkedAccounts_agrees hagT hmarked hdeleted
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
    dsimp only [Except.mapError, bind, Except.bind]
    rw [hdeleted']
    exact ⟨_, rfl, rfl, hagD⟩
  · cases h

/-- A frame transaction accepted and run on a block state runs alike on an agreeing block state.

It is accepted there with an agreeing state, and gives the same output up to an agreeing state.

The sets cover the first block, and the run ends with its reads in the sets.

The sets hold the nonce manager when the transaction has nonce keys. -/
theorem frameTransaction_agrees {chainId : UInt64} {blockEnv : BlockEnvironment fork}
    {used : BlockGas} {block other : BlockState} {tx : FrameTransaction}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    (covers : CoversBlock block account code)
    (hagree : BlockState.AgreesOn account slot code block other)
    (hnm : tx.nonceKeys ≠ [] → account NONCE_MANAGER) {included : FrameIncluded fork}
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
  obtain ⟨hs, hkeys⟩ := reads_checkFrameInclusion hcheck
  obtain ⟨included', hcheck', hsame, hagI⟩ :=
    checkFrameInclusion_agrees (TransactionState.AgreesOn.ofBlock hagree) hcheck hreadsI
  refine ⟨included'.state, hcheck'.trans (congrArg _ hsame), hagI, ?_⟩
  exact processFrameTransaction_agrees (env := included.env tx) (validation := included.validation)
    (fees := included.fees) covers (hreadsI.account _ hs)
    (fun key hk => hreadsI.slot _ _ (hkeys key hk)) hnm hagI
    (checkFrameInclusion_readsMore hcheck) h hreads

end Transaction

end EthLib.Execution.Transactions
