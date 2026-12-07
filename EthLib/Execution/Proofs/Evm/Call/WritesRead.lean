module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.Evm.Call.ToDelete

/-!
# Proofs: every write of a run is also a read

A transaction state records the accounts and the slots that the transaction read.

From Paris, each account that it writes is one that it read, and so is each slot.

The one exception is the nonce domain of a frame transaction, which APPROVE writes.

The checks of the transaction read that domain before any frame runs, by [EIP-8250][eip-8250].

A rollback restores earlier writes and keeps the reads, so it keeps that too.

So every step, run and message keeps it.

Before Paris, a message gives its target an empty account without a read, so it holds from Paris.

[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-state
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.FrameTransactions (NONCE_MANAGER nonceSlot consumeNonceSet)
open EthLib.Execution.State (Account StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The invariant -/

/-- A slot of the nonce domain of the sender of a frame transaction. -/
def NonceSlot (frame : Option FrameView) (address : Address) (key : Bytes32) : Prop :=
  ∃ view, frame = some view ∧ address = NONCE_MANAGER ∧
    ∃ k ∈ view.env.tx.nonceKeys, key = nonceSlot view.env.tx.sender k

/-- From Paris, each written account is read, and so is each written slot but the nonce domain. -/
structure WritesRead (fork : Fork) (frame : Option FrameView) (tx : TransactionState) :
    Prop where
  /-- Each written account is read. -/
  account : .paris ≤ fork → ∀ address, address ∈ tx.accountWrites → address ∈ tx.accountReads
  /-- Each written slot is read, or lies in the nonce domain. -/
  slot : .paris ≤ fork → ∀ address key, (tx.storageWrites.slot address key).isSome →
    key ∈ tx.storageReads.getD address ∅ ∨ NonceSlot frame address key

namespace WritesRead

variable {frame : Option FrameView} {tx tx' : TransactionState}

/-- A state with no write has every write read. -/
theorem ofBlock (block : State.BlockState) :
    WritesRead fork frame (TransactionState.ofBlock block) :=
  ⟨fun _ _ h => by simp [TransactionState.ofBlock] at h,
    fun _ _ _ h => by simp [TransactionState.ofBlock, State.StorageMap.slot] at h⟩

/-- A state that only adds reads keeps every write read. -/
theorem of_readsMore (w : WritesRead fork frame tx) (h : tx.ReadsMore tx') :
    WritesRead fork frame tx' := by
  have haw : tx'.accountWrites = tx.accountWrites := by rw [h.rest]; rfl
  have hsw : tx'.storageWrites = tx.storageWrites := by rw [h.rest]; rfl
  refine ⟨fun hp a ha => h.accountReads _ (w.account hp a (haw ▸ ha)), fun hp a k hk => ?_⟩
  rcases w.slot hp a k (hsw ▸ hk) with hr | hn
  · exact .inl (h.storageReads _ _ hr)
  · exact .inr hn

/-- A write of a read account keeps every write read. -/
theorem setAccount (w : WritesRead fork frame tx) {address : Address}
    (ha : address ∈ tx.accountReads) (value : Option Account) :
    WritesRead fork frame (tx.setAccount address value) := by
  refine ⟨fun hp a hmem => ?_, fun hp a k hk => w.slot hp a k hk⟩
  simp only [TransactionState.setAccount, Std.ExtTreeMap.mem_insert] at hmem ⊢
  rcases hmem with heq | hmem
  · rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp heq]
    exact ha
  · exact w.account hp a hmem

/-- A wipe of the storage of an address keeps every write read. -/
theorem destroyStorage (w : WritesRead fork frame tx) (address : Address) :
    WritesRead fork frame (tx.destroyStorage address) := by
  refine ⟨fun hp a hmem => w.account hp a hmem, fun hp a k hk => ?_⟩
  by_cases ha : a = address
  · subst ha
    simp [TransactionState.destroyStorage, State.StorageMap.slot] at hk
  · have hk' : (tx.storageWrites.slot a k).isSome := by
      simpa [TransactionState.destroyStorage, State.StorageMap.slot,
        Std.ExtTreeMap.getElem?_erase, Ne.symm ha] using hk
    rcases w.slot hp a k hk' with hr | hn
    · exact .inl (TransactionState.mem_storageReads_destroyStorage_of_mem hr)
    · exact .inr hn

/-- A change of one account keeps every write read: it reads the account first. -/
theorem modifyState (w : WritesRead fork frame tx) {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    WritesRead fork frame tx' := by
  obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  have hr : address ∈ (tx.recordAccountRead address).accountReads :=
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
  have w1 := (w.of_readsMore (.recordAccountRead tx address)).setAccount hr (some account)
  split
  · exact (w1.destroyStorage address).setAccount hr none
  · exact w1

/-- A write of a slot that is read, or in the nonce domain, keeps every write read. -/
theorem setStorage (w : WritesRead fork frame tx) {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx')
    (hk : key ∈ tx.storageReads.getD address ∅ ∨ NonceSlot frame address key) :
    WritesRead fork frame tx' := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  cases h
  refine ⟨fun hp a hmem => ?_, fun hp a k hslot => ?_⟩
  · exact (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr
      (.inr (w.account hp a hmem))
  · by_cases hak : a = address ∧ k = key
    · obtain ⟨rfl, rfl⟩ := hak
      exact hk
    · have hk' : (tx.storageWrites.slot a k).isSome := by
        by_cases ha : a = address
        · subst ha
          have hne : k ≠ key := fun he => hak ⟨rfl, he⟩
          have hget : ∀ (m : State.StorageMap), (m.getD a ∅)[k]? = m.slot a k := by
            intro m
            simp only [State.StorageMap.slot, Std.ExtTreeMap.getD_eq_getD_getElem?]
            cases m[a]? <;> simp
          rw [← hget]
          rw [← hget] at hslot
          simpa [TransactionState.recordAccountRead, Std.ExtTreeMap.getElem?_insert,
            Ne.symm hne] using hslot
        · simpa [TransactionState.recordAccountRead, State.StorageMap.slot,
            Std.ExtTreeMap.getElem?_insert, Ne.symm ha] using hslot
      exact w.slot hp a k hk'

/-- A rollback to a state whose writes are read keeps them read: it keeps the later reads. -/
theorem restoreTxState {snapshot : TransactionState} (w : WritesRead fork frame snapshot)
    (h : snapshot.ReadsLe tx) : WritesRead fork frame (tx.restoreTxState snapshot) := by
  refine ⟨fun hp a hmem => h.accountReads _ (w.account hp a hmem), fun hp a k hk => ?_⟩
  rcases w.slot hp a k hk with hr | hn
  · exact .inl (h.storageReads _ _ hr)
  · exact .inr hn

/-- A write of code keeps every write read. -/
theorem setCode (w : WritesRead fork frame tx) {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') : WritesRead fork frame tx' := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · exact w.modifyState h
  · exact (show WritesRead fork frame { tx with codeWrites := tx.codeWrites.insert _ code } from
      ⟨w.account, w.slot⟩).modifyState h

/-- An adoption of code at an account read from Paris keeps every write read. -/
theorem adoptCode (w : WritesRead fork frame tx) {address : Address} (codeHash : Base.Hash32)
    (ha : .paris ≤ fork → address ∈ tx.accountReads) :
    WritesRead fork frame (tx.adoptCode address codeHash) := by
  rcases TransactionState.adoptCode_cases tx address codeHash with h | ⟨account, -, -, h⟩
  · rw [h]
    exact w
  · rw [h]
    exact ⟨fun hp => (w.setAccount (ha hp) (some { account with codeHash })).account hp,
      fun hp => (w.setAccount (ha hp) (some { account with codeHash })).slot hp⟩

/-- The write of the pending code hash of an account read from Paris keeps every write read. -/
theorem writePendingCodeOf (w : WritesRead fork frame tx) {address : Address}
    (ha : .paris ≤ fork → address ∈ tx.accountReads) :
    WritesRead fork frame (tx.writePendingCodeOf address) := by
  unfold TransactionState.writePendingCodeOf
  split
  · next codeHash _ =>
    have w' := w.adoptCode codeHash ha
    exact ⟨w'.account, w'.slot⟩
  · exact w

/-- A move of ether keeps every write read. -/
theorem moveEther (w : WritesRead fork frame tx) {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : WritesRead fork frame tx' := by
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (w.modifyState h1).modifyState h2

/-- The move of the balance of a destroyed account keeps every write read. -/
theorem selfdestructTransfer (w : WritesRead fork frame tx) {originator beneficiary : Address}
    (h : Evm.selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    WritesRead fork frame tx' := by
  unfold Evm.selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (w.moveEther h1).modifyState h
    · cases h
      exact w.moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (w.modifyState h1).modifyState h

/-- The consumption of the nonce domain of the frame keeps every write read. -/
theorem consumeNonceSet (w : WritesRead fork frame tx) {view : FrameView}
    (hview : frame = some view) (h : consumeNonceSet fork tx view.env.tx = .ok tx') :
    WritesRead fork frame tx' := by
  unfold FrameTransactions.consumeNonceSet at h
  split at h
  · exact w.modifyState h
  · dsimp only at h
    -- Each key writes one slot of the nonce domain.
    have hkeys : ∀ k ∈ view.env.tx.nonceKeys,
        NonceSlot frame NONCE_MANAGER (nonceSlot view.env.tx.sender k) :=
      fun k hk => ⟨view, hview, rfl, k, hk, rfl⟩
    revert h hkeys
    generalize view.env.tx.nonceKeys = keys
    induction keys generalizing tx with
    | nil =>
      intro h _
      cases h
      exact w
    | cons key keys ih =>
      intro h hkeys
      rw [List.foldlM_cons] at h
      obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
      exact ih (w.setStorage hmid (.inr (hkeys key List.mem_cons_self))) h
        fun k hk => hkeys k (List.mem_cons_of_mem _ hk)

end WritesRead

/-! ## Steps and messages -/

/-- Each write of a step keeps every write read, for the nonce domain of any frame. -/
theorem stepRules_writesRead (frame : Option FrameView) :
    StepRules fork (fun a b : Evm fork Meter =>
      WritesRead fork frame a.state → WritesRead fork frame b.state) where
  trans hab hbc w := hbc (hab w)
  static h w := w.of_readsMore h.tracker
  sstore _ _ _ _ h hr w := w.setStorage h (.inl hr)
  tstore _ _ _ _ w := ⟨w.account, w.slot⟩
  log _ hs _ _ _ w := hs ▸ w
  selfdestruct _ _ h w := by
    obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
    exact w.selfdestructTransfer hst
  incrementNonce _ _ _ h w := w.modifyState h
  setPendingCode _ _ _ _ _ w := ⟨w.account, w.slot⟩
  incorporate h w := by
    rw [state_incorporateChild]
    exact h w

/-- A successful APPROVE keeps every write read: it writes only the nonce domain of its frame. -/
theorem writesRead_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after)
    (w : WritesRead fork evm.message.txEnv.frame evm.state) :
    WritesRead fork evm.message.txEnv.frame after.state := by
  rcases (approveStep_writes_view h).2 with hs | ⟨view, _, _, _, hview, ha⟩
  · rw [hs]
    exact w
  rcases attemptApproval_approved ha with hs | ⟨mid, _, _, hc, hb, -, -⟩
  · rw [hs]
    exact w
  · exact (w.consumeNonceSet hview hc).modifyState hb

/-- Every successful step keeps every write read, for the nonce domain of its own frame.

A message that it sends must end in a frame whose writes are read when those of its caller are. -/
theorem writesRead_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b : Evm fork Meter => WritesRead fork evm.message.txEnv.frame a.state →
        WritesRead fork evm.message.txEnv.frame b.state)
      (fun caller _ child => WritesRead fork evm.message.txEnv.frame caller.state →
        WritesRead fork evm.message.txEnv.frame child.state) evm :=
  (stepRules_writesRead evm.message.txEnv.frame).step_of_approve
    (fun _ ha w => writesRead_approveStep ha w) h

/-- The state that a message enters keeps every write read: from Paris, it moves only ether. -/
theorem writesRead_entered {frame : Option FrameView} {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (w : WritesRead fork frame state) : WritesRead fork frame entry := by
  -- Before Paris, the invariant says nothing.
  by_cases hp : .paris ≤ fork
  · have hstart : startState fork message state = state := by
      unfold startState
      exact ite_eq_right_of_eq_false _ _
        (eq_false fun hlt => absurd (Nat.lt_of_lt_of_le hlt hp) (Nat.lt_irrefl _))
    rcases h with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
    · rw [hstart]
      exact w
    · rw [hstart] at hm
      exact w.moveEther hm
  · exact ⟨fun h => absurd h hp, fun h => absurd h hp⟩

/-- A preparation of a creation keeps every write read. -/
theorem writesRead_prepareCreation {frame : Option FrameView} {state prepared : TransactionState}
    {address : Address} (h : prepareCreation fork state address = .ok prepared)
    (w : WritesRead fork frame state) : WritesRead fork frame prepared := by
  have wiped : WritesRead fork frame ((state.destroyStorage address).markAccountCreated address) :=
    have w' := w.destroyStorage address
    ⟨w'.account, w'.slot⟩
  unfold prepareCreation at h
  split at h
  · exact wiped.modifyState (Base.mapError_ok_iff.mp h)
  · cases h
    exact wiped

/-- From Paris, a preparation of a creation reads the account it creates. -/
theorem mem_accountReads_prepareCreation {state prepared : TransactionState} {address : Address}
    (hp : .paris ≤ fork) (h : prepareCreation fork state address = .ok prepared) :
    address ∈ prepared.accountReads := by
  unfold prepareCreation at h
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hp
  simp only [ge_iff_le, hsd, ite_true] at h
  rw [(TransactionState.reads_incrementNonce (Base.mapError_ok_iff.mp h)).1]
  exact Std.ExtTreeSet.mem_insert_self

/-- By induction on gas, calls and creations keep every write read, every read and the message.

The creation needs the message: the deposit of code writes the account of the creation. -/
private theorem writesRead_message_induction [LawfulGasMeter Meter] (frame : Option FrameView)
    (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = frame → (state.ReadsLe ended.val.state ∧
          (WritesRead fork frame state → WritesRead fork frame ended.val.state)) ∧
          ended.val.message = message) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = frame → (state.ReadsLe ended.val.state ∧
          (WritesRead fork frame state → WritesRead fork frame ended.val.state)) ∧
          ended.val.message = message) :=
  have rules := (stepRules_readsLe.and (stepRules_writesRead frame)).and stepRules_messageCode
  rules.toFrameStepRules.processMessage_of_incorporate rules.selfdestruct
    (Q := (· = frame))
    (fun hq ha => ⟨⟨readsLe_approveStep ha, fun w => hq ▸ writesRead_approveStep ha (hq ▸ w)⟩,
      (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩)
    (M := fun message state _ _ ended => (state.ReadsLe ended.state ∧
      (WritesRead fork frame state → WritesRead fork frame ended.state)) ∧ ended.message = message)
    (fun hentry hrun => by
      have hle := (readsLe_entered hentry).trans hrun.1.1
      refine ⟨⟨hle.trans (readsLe_rollbackOnError _ _), fun w => ?_⟩,
        (message_rollbackOnError _ _).trans hrun.2.1⟩
      have wend := hrun.1.2 (writesRead_entered hentry w)
      unfold rollbackOnError
      split
      · exact w.restoreTxState hle
      · exact wend)
    (fun hp hm hd => by
      have hprep := readsLe_prepareCreation hp
      refine ⟨⟨(hprep.trans hm.1.1).trans (readsLe_depositCode hd), fun w => ?_⟩,
        (message_depositCode hd).trans hm.2⟩
      have wend := hm.1.2 (writesRead_prepareCreation hp w)
      rcases (depositCode_cases hd).2.2 with hs | hs | hs | hs
      · rw [hs]
        exact w.restoreTxState (hprep.trans hm.1.1)
      · rw [hs]
        exact wend
      · exact wend.setCode hs
      -- The account of the creation is the one that the preparation read.
      · rw [hs, hm.2]
        exact wend.writePendingCodeOf fun hpa =>
          hm.1.1.accountReads _ (mem_accountReads_prepareCreation hpa hp))
    (fun h => ⟨by rw [state_incorporateChild]; exact h.1, message_incorporateChild _ _,
      code_incorporateChild _ _⟩) n

/-- By induction on gas, calls and creations keep every write read, and every read. -/
private theorem writesRead_induction [LawfulGasMeter Meter] (frame : Option FrameView) (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = frame → state.ReadsLe ended.val.state ∧
          (WritesRead fork frame state → WritesRead fork frame ended.val.state)) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        message.txEnv.frame = frame → state.ReadsLe ended.val.state ∧
          (WritesRead fork frame state → WritesRead fork frame ended.val.state)) :=
  ⟨fun message state substate meter held hn ended h hq =>
      ((writesRead_message_induction frame n).1 message state substate meter held hn ended h hq).1,
    fun message state substate meter held hn ended h hq =>
      ((writesRead_message_induction frame n).2 message state substate meter held hn ended h hq).1⟩

/-- A call keeps every write read, for the nonce domain of its own frame. -/
theorem writesRead_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (w : WritesRead fork message.txEnv.frame state) :
    WritesRead fork message.txEnv.frame ended.val.state :=
  ((writesRead_induction message.txEnv.frame message.gas).1 message state substate meter held rfl
    ended h rfl).2 w

/-- A creation keeps every write read, for the nonce domain of its own frame. -/
theorem writesRead_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (w : WritesRead fork message.txEnv.frame state) :
    WritesRead fork message.txEnv.frame ended.val.state :=
  ((writesRead_induction message.txEnv.frame message.gas).2 message state substate meter held rfl
    ended h rfl).2 w

end EthLib.Execution.Evm
