module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: every code hash comes from the block or from a write

A transaction state fetches the code of an account by its code hash.

So the code that a run fetches depends only on the block and on the codes that the run wrote.

Take a state where each account has no code, a written code, or a code hash of the block.

That hash is the one of the account in the block, or of an account that the transaction read.

The last case is the code that SETCODEFROM adopts from Hegotá, by EIP-8298.

Every call and every creation keeps that, whether its frame ends with an error or not.

Source: [EIP-7928, Scope and Inclusion][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Execution.State
  (Account BlockState EMPTY_CODE_HASH StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A relation of states -/

/-- A code hash in `tx'` that is empty, written, or in `tx` at the account or at one `tx'` read. -/
def HashFrom (tx tx' : TransactionState) (address : Address) (codeHash : Hash32) : Prop :=
  codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx'.codeWrites ∨
    codeHash = (tx.getAccount address).codeHash ∨
    ∃ source ∈ tx'.accountReads, codeHash = (tx.getAccount source).codeHash

/-- The second state has the block, the reads and every written code of the first.

The code hash of each account of the second comes from the first. -/
structure KeepsCodeOrigin (tx tx' : TransactionState) : Prop where
  /-- Every read of the first state is a read of the second. -/
  readsLe : tx.ReadsLe tx'
  /-- The block stays. -/
  parent : tx'.parent = tx.parent
  /-- Every written code stays. -/
  codeWrites : ∀ codeHash, codeHash ∈ tx.codeWrites → codeHash ∈ tx'.codeWrites
  /-- Each code hash comes from the first state. -/
  codeHash : ∀ address, HashFrom tx tx' address (tx'.getAccount address).codeHash

/-- Each account has no code, a written code, or a block code hash of it or of a read account. -/
def CodeOrigin (block : BlockState) (tx : TransactionState) : Prop :=
  ∀ address, HashFrom (.ofBlock block) tx address (tx.getAccount address).codeHash

/-- A hash from one state stays from it once the second state reads and writes more. -/
theorem HashFrom.mono {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (h : HashFrom a b address codeHash) (hr : b.ReadsLe c)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) :
    HashFrom a c address codeHash := by
  rcases h with he | hw' | heq | ⟨source, hs, heq⟩
  · exact .inl he
  · exact .inr (.inl (hw _ hw'))
  · exact .inr (.inr (.inl heq))
  · exact .inr (.inr (.inr ⟨source, hr.accountReads _ hs, heq⟩))

/-- A hash of the second state from the first comes from any state that the first comes from. -/
theorem HashFrom.trans {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (hab : ∀ address, HashFrom a b address (b.getAccount address).codeHash)
    (hbr : b.ReadsLe c)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (h : HashFrom b c address codeHash) : HashFrom a c address codeHash := by
  rcases h with he | hw | heq | ⟨source, hs, heq⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    exact (hab address).mono hbr hbw
  · rw [heq]
    rcases (hab source).mono hbr hbw with he | hw | heq' | ⟨source', hs', heq'⟩
    · exact .inl he
    · exact .inr (.inl hw)
    · exact .inr (.inr (.inr ⟨source, hs, heq'⟩))
    · exact .inr (.inr (.inr ⟨source', hs', heq'⟩))

/-- A state keeps the origin of its own code hashes. -/
theorem KeepsCodeOrigin.refl (tx : TransactionState) : KeepsCodeOrigin tx tx :=
  ⟨.refl tx, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl))⟩

/-- Two states in a row that each keep the origin of the code hashes keep it together. -/
theorem KeepsCodeOrigin.trans {a b c : TransactionState} (hab : KeepsCodeOrigin a b)
    (hbc : KeepsCodeOrigin b c) : KeepsCodeOrigin a c :=
  ⟨hab.readsLe.trans hbc.readsLe, hbc.parent.trans hab.parent,
    fun h hh => hbc.codeWrites h (hab.codeWrites h hh),
    fun x => (hbc.codeHash x).trans hab.codeHash hbc.readsLe hbc.codeWrites⟩

/-- A state with the same writes and more reads keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    KeepsCodeOrigin tx tx' := by
  have hw := h.rest
  refine ⟨h.readsLe, by rw [hw]; rfl, fun _ hc => by rw [hw]; exact hc, fun x => ?_⟩
  refine .inr (.inr (.inl ?_))
  rw [hw]
  rfl

/-- The fresh state of a block has the code hashes of that block. -/
theorem CodeOrigin.ofBlock (block : BlockState) : CodeOrigin block (.ofBlock block) :=
  fun _ => .inr (.inr (.inl rfl))

/-- A later state that keeps the origin of the code hashes inherits it from an earlier state. -/
theorem CodeOrigin.of_keepsCodeOrigin {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin block tx) (hk : KeepsCodeOrigin tx tx') : CodeOrigin block tx' :=
  fun x => (hk.codeHash x).trans hinv hk.readsLe hk.codeWrites

/-- A state with more reads and the same writes keeps the origin of the code hashes. -/
theorem CodeOrigin.of_readsMore {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin block tx) (h : tx.ReadsMore tx') : CodeOrigin block tx' :=
  hinv.of_keepsCodeOrigin (.of_readsMore h)

/-! ## Writes of a state -/

/-- A change of one account keeps the written codes. -/
theorem codeWrites_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- An adoption of code keeps the written codes. -/
theorem codeWrites_adoptCode {tx tx' : TransactionState} {address : Address} {codeHash : Hash32}
    (h : tx.adoptCode fork address codeHash = .ok tx') : tx'.codeWrites = tx.codeWrites := by
  obtain ⟨mid, hmid, rfl⟩ := TransactionState.adoptCode_eq_ok h
  have := codeWrites_modifyState hmid
  exact this

/-- A move of ether keeps the written codes. -/
theorem codeWrites_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (codeWrites_modifyState h2).trans (codeWrites_modifyState h1)

/-- A touch of an account keeps the written codes. -/
theorem codeWrites_touchAccount (tx : TransactionState) (address : Address) :
    (tx.touchAccount address).codeWrites = tx.codeWrites := by
  unfold TransactionState.touchAccount
  split <;> rfl

/-- A write of storage keeps the written codes. -/
theorem codeWrites_setStorage {tx tx' : TransactionState} {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  · cases h
    rfl

/-- A write of code keeps the written codes, or adds the code under one hash. -/
theorem codeWrites_setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') :
    tx'.codeWrites = tx.codeWrites ∨
      ∃ codeHash, tx'.codeWrites = tx.codeWrites.insert codeHash code := by
  dsimp only [TransactionState.setCode] at h
  split at h
  · exact .inl (codeWrites_modifyState h)
  · exact .inr ⟨_, codeWrites_modifyState h⟩

/-- A change of one account keeps the origin of the code hashes when the new hash has one.

The new hash is the empty one, a written one, the old one, or that of an account read before. -/
theorem KeepsCodeOrigin.modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ updated, f (tx.getAccount address) = .ok updated →
      updated.codeHash = EMPTY_CODE_HASH ∨ updated.codeHash ∈ tx.codeWrites ∨
        updated.codeHash = (tx.getAccount address).codeHash ∨
        ∃ source ∈ tx.accountReads, updated.codeHash = (tx.getAccount source).codeHash)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin tx tx' := by
  obtain ⟨updated, hupd, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  have hw := codeWrites_modifyState h
  refine ⟨readsLe_modifyState h, TransactionState.parent_modifyState h, fun _ hc => hw ▸ hc,
    fun x => ?_⟩
  unfold HashFrom
  rw [hw]
  by_cases hx : x = address
  · subst hx
    rw [hself]
    rcases hf updated hupd with he | hw' | heq | ⟨source, hs, heq⟩
    · exact .inl he
    · exact .inr (.inl hw')
    · exact .inr (.inr (.inl heq))
    · exact .inr (.inr (.inr ⟨source, (readsLe_modifyState h).accountReads _ hs, heq⟩))
  · rw [hother x hx]
    exact .inr (.inr (.inl rfl))

/-- A change of one account that keeps its code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.modifyState_of_keeps {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    (hf : ∀ account updated, f account = .ok updated → updated.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin tx tx' :=
  .modifyState (fun _ hupd => .inr (.inr (.inl (hf _ _ hupd)))) h

/-- A credit keeps the code hash of an account. -/
theorem codeHash_credit {address : Address} {amount : U256} {account updated : Account}
    (h : Account.credit address amount account = .ok updated) :
    updated.codeHash = account.codeHash := by
  rw [Account.credit_frame h]

/-- A move of ether keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.moveEther {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : KeepsCodeOrigin tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => by
    rw [Account.debit_frame hf]) h1).trans
    (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h2)

/-- A write of a balance keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.setAccountBalance {tx tx' : TransactionState}
    {address : Address} {amount : U256}
    (h : tx.setAccountBalance fork address amount = .ok tx') : KeepsCodeOrigin tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A rise of a nonce keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.incrementNonce {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : KeepsCodeOrigin tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A successful move of the balance of a self-destructing account keeps the origin. -/
private theorem KeepsCodeOrigin.selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    KeepsCodeOrigin tx tx' := by
  unfold Evm.selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (KeepsCodeOrigin.moveEther h1).trans (KeepsCodeOrigin.setAccountBalance h)
    · cases h
      exact KeepsCodeOrigin.moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h1).trans
      (KeepsCodeOrigin.setAccountBalance h)

/-- A write of storage keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.setStorage {tx tx' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : tx.setStorage address key value = .ok tx') :
    KeepsCodeOrigin tx tx' := by
  refine ⟨readsLe_setStorage h, TransactionState.parent_setStorage h, fun _ hc => ?_,
    fun x => .inr (.inr (.inl ?_))⟩
  · unfold TransactionState.setStorage at h
    split at h
    · cases h
    · cases h
      exact hc
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_setStorage h]

/-- A write of code keeps the origin of the code hashes.

It first records the code, unless the code is empty. -/
theorem KeepsCodeOrigin.setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    KeepsCodeOrigin tx tx' := by
  dsimp only [TransactionState.setCode] at h
  split at h
  · exact .modifyState (fun _ hupd => by cases hupd; exact .inl (by assumption)) h
  · have hk := KeepsCodeOrigin.modifyState (h := h) fun _ hupd => by
      cases hupd
      exact .inr (.inl Std.ExtTreeMap.mem_insert_self)
    refine KeepsCodeOrigin.trans ?_ hk
    exact ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ hx => Std.ExtTreeMap.mem_insert.mpr (.inr hx),
      fun _ => .inr (.inr (.inl rfl))⟩

/-- An adoption of the code hash of an account read before keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.adoptCode {tx tx' : TransactionState} {address source : Address}
    (hr : source ∈ tx.accountReads)
    (h : tx.adoptCode fork address (tx.getAccount source).codeHash = .ok tx') :
    KeepsCodeOrigin tx tx' := by
  obtain ⟨mid, hmid, rfl⟩ := TransactionState.adoptCode_eq_ok h
  have hk := KeepsCodeOrigin.modifyState (h := hmid) fun _ hupd => by
    cases hupd
    exact .inr (.inr (.inr ⟨source, hr, rfl⟩))
  -- The record of the adopting address changes no account, read or written code.
  exact hk.trans
    ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl))⟩

/-- A rollback to a snapshot on the same block keeps the snapshot's origin of the code hashes. -/
private theorem KeepsCodeOrigin.restoreTxState {tx snapshot : TransactionState}
    (hr : snapshot.ReadsLe tx) (hp : tx.parent = snapshot.parent) :
    KeepsCodeOrigin snapshot (tx.restoreTxState snapshot) := by
  -- The written codes never shrink, since a rollback restores those of its snapshot.
  have hs := sameWrites_restoreTxState tx snapshot
  -- The reads of the rollback are those of the frame that it undoes.
  refine ⟨⟨hr.accountReads, hr.storageReads⟩, hp, fun _ hc => hs.codeWrites ▸ hc,
    fun x => .inr (.inr (.inl ?_))⟩
  rw [hs.getAccount hp x]

/-- A touch of an account keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.touchAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin tx (tx.touchAccount address) := by
  have hw := codeWrites_touchAccount tx address
  obtain ⟨hacc, hst⟩ := TransactionState.reads_touchAccount tx address
  refine ⟨⟨fun x hx => hacc ▸ hx, fun x k hk => hst ▸ hk⟩,
    TransactionState.parent_touchAccount tx address, fun _ hc => hw ▸ hc,
    fun x => .inr (.inr (.inl ?_))⟩
  by_cases hne : x = address
  · subst hne
    rw [TransactionState.getAccount_touchAccount_self]
  · rw [TransactionState.getAccount_touchAccount hne]

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    KeepsCodeOrigin evm.state after.state := by
  obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
  exact .selfdestructTransfer hst

/-! ## Steps of a frame -/

/-- Each write of a step keeps the origin of the code hashes, in any frame.

A step changes no code hash, except SETCODEFROM, which adopts the hash of an account it read. -/
theorem stepRules_keepsCodeOrigin :
    StepRules fork (fun a b : Evm fork Meter => KeepsCodeOrigin a.state b.state) where
  trans := KeepsCodeOrigin.trans
  static h := .of_readsMore h.tracker
  sstore _ _ _ _ h := .setStorage h
  tstore _ _ _ _ :=
    ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl))⟩
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := keepsCodeOrigin_finishSelfdestruct h
  incrementNonce _ _ _ h := .incrementNonce h
  adoptCode _ _ _ _ hr h := .adoptCode hr h
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsCodeOrigin evm.state after.state :=
  rel_approveStep KeepsCodeOrigin.refl KeepsCodeOrigin.trans KeepsCodeOrigin.incrementNonce
    KeepsCodeOrigin.setAccountBalance KeepsCodeOrigin.setStorage h

/-! ## Messages -/

/-- The state that a message enters keeps the origin of the code hashes of its sender state. -/
theorem keepsCodeOrigin_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) :
    KeepsCodeOrigin state entry := by
  have hstart : KeepsCodeOrigin state (startState fork message state) := by
    unfold startState
    split
    · exact .touchAccount state message.currentTarget
    · exact .refl state
  rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact hstart.trans (.moveEther hm)

/-- A rollback on error keeps the origin of the code hashes, when the frame keeps it. -/
private theorem keepsCodeOrigin_rollbackOnError {snapshot : TransactionState}
    {ended : Evm fork Meter} (hk : KeepsCodeOrigin snapshot ended.state) :
    KeepsCodeOrigin snapshot (rollbackOnError snapshot ended).state := by
  unfold rollbackOnError
  split
  -- A rollback restores a snapshot with the same block.
  · exact .restoreTxState hk.readsLe hk.parent
  · exact hk

/-- A preparation of a creation keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_prepareCreation {state prepared : TransactionState}
    {address : Address} (hp : prepareCreation fork state address = .ok prepared) :
    KeepsCodeOrigin state prepared := by
  have hwipe :
      KeepsCodeOrigin state ((state.destroyStorage address).markAccountCreated address) :=
    ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩, rfl,
      fun _ hc => hc, fun _ => .inr (.inr (.inl rfl))⟩
  unfold prepareCreation at hp
  split at hp
  · exact hwipe.trans (.incrementNonce (Base.mapError_ok_iff.mp hp))
  · cases hp
    exact hwipe

/-- A deposit of code keeps the origin of the code hashes of the state before the creation. -/
private theorem keepsCodeOrigin_depositCode {state prepared : TransactionState}
    {address : Address} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state address = .ok prepared)
    (hk : KeepsCodeOrigin prepared evm.state) (hd : depositCode fork state evm = .ok after) :
    KeepsCodeOrigin state after.state := by
  have hprep := keepsCodeOrigin_prepareCreation hp
  rcases (depositCode_cases hd).2.2 with hs | hs | hs
  · rw [hs]
    exact .restoreTxState (hprep.readsLe.trans hk.readsLe) (hk.parent.trans hprep.parent)
  · rw [hs]
    exact hprep.trans hk
  -- A creation gives its address the hash of a code that it writes first.
  · exact (hprep.trans hk).trans (.setCode hs)

/-- By induction on gas, calls and creations keep the origin of the code hashes. -/
private theorem keepsCodeOrigin_induction [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        KeepsCodeOrigin state ended.val.state) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        KeepsCodeOrigin state ended.val.state) :=
  stepRules_keepsCodeOrigin.processMessage_of_approve keepsCodeOrigin_approveStep
    (M := fun _ state _ _ ended => KeepsCodeOrigin state ended.state)
    (fun hentry hrun =>
      keepsCodeOrigin_rollbackOnError ((keepsCodeOrigin_entered hentry).trans hrun))
    (fun hp hm hd => keepsCodeOrigin_depositCode hp hm hd)
    (fun h => h) n

/-- A call that returns a frame keeps the origin of the code hashes of the state it starts from. -/
theorem keepsCodeOrigin_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended) :
    KeepsCodeOrigin state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).1 message state substate meter held rfl ended h

/-- A creation that returns a frame keeps the origin of the code hashes of its start state. -/
theorem keepsCodeOrigin_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsCodeOrigin state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).2 message state substate meter held rfl ended h

end EthLib.Execution.Evm
