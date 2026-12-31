module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.Evm.Call.ToDelete

/-!
# Proofs: every write of a run is also a read

A transaction state records the accounts and the slots that the transaction read.

From Paris, each account that it writes is one that it read, and so is each slot.

A rollback restores earlier writes and keeps the reads, so it keeps that too.

So every step, run and message keeps it.

Before Paris, a message gives its target an empty account without a read, so it holds from Paris.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (Account StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The invariant -/

/-- From Paris, each written account is read, and so is each written slot. -/
structure WritesRead (fork : Fork) (tx : TransactionState) : Prop where
  /-- Each written account is read. -/
  account : .paris ≤ fork → ∀ address, address ∈ tx.accountWrites → address ∈ tx.accountReads
  /-- Each written slot is read. -/
  slot : .paris ≤ fork → ∀ address key, (tx.storageWrites.slot address key).isSome →
    key ∈ tx.storageReads.getD address ∅

namespace WritesRead

variable {tx tx' : TransactionState}

/-- A state with no write has every write read. -/
theorem ofBlock (block : State.BlockState) :
    WritesRead fork (TransactionState.ofBlock block) :=
  ⟨fun _ _ h => by simp [TransactionState.ofBlock] at h,
    fun _ _ _ h => by simp [TransactionState.ofBlock, State.StorageMap.slot] at h⟩

/-- A state that only adds reads keeps every write read. -/
theorem of_readsMore (w : WritesRead fork tx) (h : tx.ReadsMore tx') :
    WritesRead fork tx' := by
  have haw : tx'.accountWrites = tx.accountWrites := by rw [h.rest]; rfl
  have hsw : tx'.storageWrites = tx.storageWrites := by rw [h.rest]; rfl
  exact ⟨fun hp a ha => h.accountReads _ (w.account hp a (haw ▸ ha)),
    fun hp a k hk => h.storageReads _ _ (w.slot hp a k (hsw ▸ hk))⟩

/-- A write of a read account keeps every write read. -/
theorem setAccount (w : WritesRead fork tx) {address : Address}
    (ha : address ∈ tx.accountReads) (value : Option Account) :
    WritesRead fork (tx.setAccount address value) := by
  refine ⟨fun hp a hmem => ?_, fun hp a k hk => w.slot hp a k hk⟩
  simp only [TransactionState.setAccount, Std.ExtTreeMap.mem_insert] at hmem ⊢
  rcases hmem with heq | hmem
  · rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp heq]
    exact ha
  · exact w.account hp a hmem

/-- A wipe of the storage of an address keeps every write read. -/
theorem destroyStorage (w : WritesRead fork tx) (address : Address) :
    WritesRead fork (tx.destroyStorage address) := by
  refine ⟨fun hp a hmem => w.account hp a hmem, fun hp a k hk => ?_⟩
  by_cases ha : a = address
  · subst ha
    simp [TransactionState.destroyStorage, State.StorageMap.slot] at hk
  · have hk' : (tx.storageWrites.slot a k).isSome := by
      simpa [TransactionState.destroyStorage, State.StorageMap.slot,
        Std.ExtTreeMap.getElem?_erase, Ne.symm ha] using hk
    exact TransactionState.mem_storageReads_destroyStorage_of_mem (w.slot hp a k hk')

/-- A change of one account keeps every write read: it reads the account first. -/
theorem modifyState (w : WritesRead fork tx) {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    WritesRead fork tx' := by
  obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  have hr : address ∈ (tx.recordAccountRead address).accountReads :=
    (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
  have w1 := (w.of_readsMore (.recordAccountRead tx address)).setAccount hr (some account)
  split
  · exact (w1.destroyStorage address).setAccount hr none
  · exact w1

/-- A write of a slot that is read keeps every write read. -/
theorem setStorage (w : WritesRead fork tx) {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx')
    (hk : key ∈ tx.storageReads.getD address ∅) :
    WritesRead fork tx' := by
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
theorem restoreTxState {snapshot : TransactionState} (w : WritesRead fork snapshot)
    (h : snapshot.ReadsLe tx) : WritesRead fork (tx.restoreTxState snapshot) := by
  exact ⟨fun hp a hmem => h.accountReads _ (w.account hp a hmem),
    fun hp a k hk => h.storageReads _ _ (w.slot hp a k hk)⟩

/-- A write of code keeps every write read. -/
theorem setCode (w : WritesRead fork tx) {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') : WritesRead fork tx' := by
  unfold TransactionState.setCode at h
  revert h
  dsimp only [TransactionState.storeCode]
  split
  · exact w.modifyState
  · exact (show WritesRead fork { tx with codeWrites := tx.codeWrites.insert _ code } from
      ⟨w.account, w.slot⟩).modifyState

/-- An adoption of code at an account read from Paris keeps every write read. -/
theorem adoptCode (w : WritesRead fork tx) {address : Address} (codeHash : Base.Hash32)
    (ha : .paris ≤ fork → address ∈ tx.accountReads) :
    WritesRead fork (tx.adoptCode address codeHash) := by
  rcases TransactionState.adoptCode_cases tx address codeHash with h | ⟨account, -, -, h⟩
  · rw [h]
    exact w
  · rw [h]
    exact ⟨fun hp => (w.setAccount (ha hp) (some { account with codeHash })).account hp,
      fun hp => (w.setAccount (ha hp) (some { account with codeHash })).slot hp⟩

/-- A move of ether keeps every write read. -/
theorem moveEther (w : WritesRead fork tx) {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : WritesRead fork tx' := by
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (w.modifyState h1).modifyState h2

/-- The move of the balance of a destroyed account keeps every write read. -/
theorem selfdestructTransfer (w : WritesRead fork tx) {originator beneficiary : Address}
    (h : Evm.selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    WritesRead fork tx' := by
  unfold Evm.selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (w.moveEther h1).modifyState h
    · cases h
      exact w.moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (w.modifyState h1).modifyState h

end WritesRead

/-! ## Steps and messages -/

/-- Each write of a step keeps every write read. -/
theorem stepRules_writesRead :
    StepRules fork (fun a b : Evm fork Meter =>
      WritesRead fork a.state → WritesRead fork b.state) where
  trans hab hbc w := hbc (hab w)
  static h w := w.of_readsMore h.tracker
  sstore _ _ _ _ h hr w := w.setStorage h hr
  tstore _ _ _ w := ⟨w.account, w.slot⟩
  vouch _ _ _ w := ⟨w.account, w.slot⟩
  log _ hs _ _ _ w := hs ▸ w
  selfdestruct _ _ h w := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact w.selfdestructTransfer hst
  incrementNonce _ _ _ h w := w.modifyState h
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact fun w => ⟨w.account, w.slot⟩
  incorporate h w := by
    rw [state_incorporateChild]
    exact h w

/-- A successful APPROVE keeps every write read: it changes only two accounts, and reads both. -/
theorem writesRead_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after)
    (w : WritesRead fork evm.state) :
    WritesRead fork after.state := by
  rcases (approveStep_writes_view h).2 with ⟨hs, -⟩ | ⟨_, -, _, _, _, -, -, -, ha⟩
  · rw [hs]
    exact w
  exact rel_of_approved (P := fun a b => WritesRead fork a → WritesRead fork b) (fun _ => id)
    (fun hab hbc w => hbc (hab w)) (fun hn w => w.modifyState hn)
    (fun hb w => w.modifyState hb) ha w

/-- Every successful step keeps every write read.

A message that it sends must end in a frame whose writes are read when those of its caller are. -/
theorem writesRead_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b : Evm fork Meter => WritesRead fork a.state →
        WritesRead fork b.state)
      (fun caller _ child => WritesRead fork caller.state →
        WritesRead fork child.state) evm :=
  stepRules_writesRead.step_of_approve
    (fun _ ha w => writesRead_approveStep ha w) h

/-- The state that a message enters keeps every write read: from Paris, it moves only ether. -/
theorem writesRead_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (w : WritesRead fork state) : WritesRead fork entry := by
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
theorem writesRead_prepareCreation {state prepared : TransactionState}
    {address : Address} (h : prepareCreation fork state address = .ok prepared)
    (w : WritesRead fork state) : WritesRead fork prepared := by
  have wiped : WritesRead fork ((state.destroyStorage address).markAccountCreated address) :=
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
  obtain ⟨_, -, read, -⟩ := TransactionState.reads_modifyState (Base.mapError_ok_iff.mp h)
  rw [read]
  exact Std.ExtTreeSet.mem_insert_self

/-- By induction on gas, calls and creations keep every write read, every read and the message.

The creation needs the message: the deposit of code writes the account of the creation. -/
private theorem writesRead_message_induction [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        (state.ReadsLe ended.val.state ∧
          (WritesRead fork state → WritesRead fork ended.val.state)) ∧
          ended.val.message = message) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        (state.ReadsLe ended.val.state ∧
          (WritesRead fork state → WritesRead fork ended.val.state)) ∧
          ended.val.message = message) :=
  have rules := (stepRules_readsLe.and stepRules_writesRead).and stepRules_messageCode
  have hall := rules.toFrameStepRules.processMessage_of_incorporate rules.selfdestruct
    (Q := fun _ => True)
    (fun _ ha => ⟨⟨readsLe_approveStep ha, writesRead_approveStep ha⟩,
      (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩)
    (M := fun message state _ _ ended => (state.ReadsLe ended.state ∧
      (WritesRead fork state → WritesRead fork ended.state)) ∧ ended.message = message)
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
      rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
      · rw [hs]
        exact w.restoreTxState (hprep.trans hm.1.1)
      · rw [hs]
        exact wend
      · exact wend.setCode hs
      -- From Paris, the preparation of the creation read the account that adopts the indicator.
      · rw [hs]
        refine ⟨(wend.adoptCode codeHash ?_).account, (wend.adoptCode codeHash ?_).slot⟩
        all_goals
          intro hpf
          rw [hm.2]
          exact hm.1.1.accountReads _ (mem_accountReads_prepareCreation hpf hp))
    (fun h => ⟨by rw [state_incorporateChild]; exact h.1, message_incorporateChild _ _,
      code_incorporateChild _ _⟩) n
  ⟨fun message state substate meter held hn ended h =>
      hall.1 message state substate meter held hn ended h trivial,
    fun message state substate meter held hn ended h =>
      hall.2 message state substate meter held hn ended h trivial⟩

/-- By induction on gas, calls and creations keep every write read, and every read. -/
private theorem writesRead_induction [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧
          (WritesRead fork state → WritesRead fork ended.val.state)) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        state.ReadsLe ended.val.state ∧
          (WritesRead fork state → WritesRead fork ended.val.state)) :=
  ⟨fun message state substate meter held hn ended h =>
      ((writesRead_message_induction n).1 message state substate meter held hn ended h).1,
    fun message state substate meter held hn ended h =>
      ((writesRead_message_induction n).2 message state substate meter held hn ended h).1⟩

/-- A call keeps every write read. -/
theorem writesRead_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended)
    (w : WritesRead fork state) :
    WritesRead fork ended.val.state :=
  ((writesRead_induction message.gas).1 message state substate meter held rfl
    ended h).2 w

/-- A creation keeps every write read. -/
theorem writesRead_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (w : WritesRead fork state) :
    WritesRead fork ended.val.state :=
  ((writesRead_induction message.gas).2 message state substate meter held rfl
    ended h).2 w

end EthLib.Execution.Evm
