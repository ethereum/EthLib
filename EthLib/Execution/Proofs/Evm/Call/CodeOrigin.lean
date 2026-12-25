module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: every code hash comes from the block or from a write

A transaction state fetches the code of an account by its code hash.

So the code that a run fetches depends only on the block and on the codes that the run wrote.

Take a state where each account has no code, a written code, or a code hash of the block.

That hash is the one of the account in the block.

From Hegotá, SETSELFDELEGATE records a pending hash, by EIP-7851, and stores its code first.

A later write adopts a pending hash, so each one is written or empty.

Every call and every creation keeps that, whether its frame ends with an error or not.

Source: [EIP-7928, Scope and Inclusion][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State
  (Account BlockState EMPTY_CODE_HASH StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A relation of states -/

/-- A code hash in `tx'` that is empty, written, the account's own hash in `tx`, or pending in `tx`.

A hash pending in `tx` comes only from Hegotá, and the end of a top-level frame writes it. -/
def HashFrom (fork : Fork) (tx tx' : TransactionState) (address : Address) (codeHash : Hash32) :
    Prop :=
  codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx'.codeWrites ∨
    codeHash = (tx.getAccount address).codeHash ∨
    .hegota ≤ fork ∧ ∃ other : Address, tx.pendingCode[other]? = some codeHash

/-- A code hash in `tx'` that is empty, written, or pending in `tx`. -/
def SourceFrom (tx tx' : TransactionState) (codeHash : Hash32) : Prop :=
  codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx'.codeWrites ∨
    ∃ other : Address, tx.pendingCode[other]? = some codeHash

/-- From Hegotá, each code hash pending in `tx'` comes from `tx`.

SETSELFDELEGATE records it, and the end of a top-level frame adopts it. -/
def PendingFrom (fork : Fork) (tx tx' : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
    .hegota ≤ fork →
    SourceFrom tx tx' codeHash

/-- A state whose pending code hashes are pending in another takes them from it. -/
theorem PendingFrom.of_sub {tx tx' : TransactionState}
    (h : ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
      tx.pendingCode[address]? = some codeHash) : PendingFrom fork tx tx' :=
  fun address _ hp _ => .inr (.inr ⟨address, h _ _ hp⟩)

/-- A code read at a hash that the second state did not write is the code of the first. -/
theorem getCode_eq_of_not_mem {tx tx' : TransactionState} (hp : tx'.blockState = tx.blockState)
    (hw : ∀ codeHash, codeHash ∈ tx.codeWrites → codeHash ∈ tx'.codeWrites) {codeHash : Hash32}
    (hn : codeHash ∉ tx'.codeWrites) : tx'.getCode codeHash = tx.getCode codeHash := by
  have h' : tx'.codeWrites[codeHash]? = none :=
    Option.not_isSome_iff_eq_none.mp fun h => hn (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr h)
  have h : tx.codeWrites[codeHash]? = none :=
    Option.not_isSome_iff_eq_none.mp fun h =>
      hn (hw _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr h))
  unfold TransactionState.getCode
  rw [h, h', hp]

/-- The second state has the block, the reads and every written code of the first.

The code hash of each account of the second comes from the first, and so does each pending one. -/
structure KeepsCodeOrigin (fork : Fork) (tx tx' : TransactionState) : Prop where
  /-- Every read of the first state is a read of the second. -/
  readsLe : tx.ReadsLe tx'
  /-- The block stays. -/
  blockState : tx'.blockState = tx.blockState
  /-- Every written code stays. -/
  codeWrites : ∀ codeHash, codeHash ∈ tx.codeWrites → codeHash ∈ tx'.codeWrites
  /-- Each code hash comes from the first state. -/
  codeHash : ∀ address, HashFrom fork tx tx' address (tx'.getAccount address).codeHash
  /-- Each pending code hash comes from the first state. -/
  pending : PendingFrom fork tx tx'

/-- Each account has no code, a written code, or its own code hash of the block.

From Hegotá, each pending code hash is empty or written. -/
def CodeOrigin (fork : Fork) (block : BlockState) (tx : TransactionState) : Prop :=
  (∀ address, HashFrom fork (.ofBlock block) tx address (tx.getAccount address).codeHash) ∧
    PendingFrom fork (.ofBlock block) tx

/-- A hash from one state stays from it once the second state writes more. -/
theorem HashFrom.mono {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (h : HashFrom fork a b address codeHash)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) :
    HashFrom fork a c address codeHash := by
  rcases h with he | hw' | heq | hp
  · exact .inl he
  · exact .inr (.inl (hw _ hw'))
  · exact .inr (.inr (.inl heq))
  · exact .inr (.inr (.inr hp))

/-- A source hash from one state stays from it once the second state writes more. -/
theorem SourceFrom.mono {a b c : TransactionState} {codeHash : Hash32}
    (h : SourceFrom a b codeHash)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) :
    SourceFrom a c codeHash := by
  rcases h with he | hw' | hp
  · exact .inl he
  · exact .inr (.inl (hw _ hw'))
  · exact .inr (.inr hp)

/-- From Hegotá, a source hash is a hash from the same state at any account. -/
theorem SourceFrom.hashFrom {tx tx' : TransactionState} {codeHash : Hash32}
    (hfork : .hegota ≤ fork) (h : SourceFrom tx tx' codeHash) (address : Address) :
    HashFrom fork tx tx' address codeHash := by
  rcases h with he | hw | hp
  · exact .inl he
  · exact .inr (.inl hw)
  · exact .inr (.inr (.inr ⟨hfork, hp⟩))

/-- A source hash of the second state from the first comes from any state the first comes from.

From Hegotá, the pending hashes of the first must come from that state too. -/
theorem SourceFrom.trans {a b c : TransactionState} {codeHash : Hash32}
    (hpab : PendingFrom fork a b)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (hfork : .hegota ≤ fork) (h : SourceFrom b c codeHash) : SourceFrom a c codeHash := by
  rcases h with he | hw | ⟨other, hp⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · exact (hpab other codeHash hp hfork).mono hbw

/-- A hash of the second state from the first comes from any state that the first comes from.

From Hegotá, the pending hashes of the first must come from that state too. -/
theorem HashFrom.trans {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (hab : ∀ address, HashFrom fork a b address (b.getAccount address).codeHash)
    (hpab : PendingFrom fork a b)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (h : HashFrom fork b c address codeHash) : HashFrom fork a c address codeHash := by
  rcases h with he | hw | heq | ⟨hfk, other, hp⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    exact (hab address).mono hbw
  · exact ((hpab other codeHash hp hfk).mono hbw).hashFrom hfk address

/-- A code hash that comes from a block state is empty, written, or the hash of the account there.

A block state has no pending code hash. -/
theorem HashFrom.ofBlock {block : BlockState} {tx : TransactionState} {address : Address}
    {codeHash : Hash32} (h : HashFrom fork (.ofBlock block) tx address codeHash) :
    codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx.codeWrites ∨
      codeHash = ((TransactionState.ofBlock block).getAccount address).codeHash := by
  rcases h with h | h | h | ⟨-, other, pending⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · simp [TransactionState.ofBlock] at pending

/-- Pending hashes of the second state from the first come from any state the first comes from.
-/
theorem PendingFrom.trans {a b c : TransactionState} (hpab : PendingFrom fork a b)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (hpbc : PendingFrom fork b c) : PendingFrom fork a c :=
  fun address codeHash hp hfork => (hpbc address codeHash hp hfork).trans hpab hbw hfork

/-- A state keeps the origin of its own code hashes. -/
theorem KeepsCodeOrigin.refl (tx : TransactionState) : KeepsCodeOrigin fork tx tx :=
  ⟨.refl tx, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩

/-- Two states in a row that each keep the origin of the code hashes keep it together. -/
theorem KeepsCodeOrigin.trans {a b c : TransactionState} (hab : KeepsCodeOrigin fork a b)
    (hbc : KeepsCodeOrigin fork b c) : KeepsCodeOrigin fork a c :=
  ⟨hab.readsLe.trans hbc.readsLe, hbc.blockState.trans hab.blockState,
    fun h hh => hbc.codeWrites h (hab.codeWrites h hh),
    fun x => (hbc.codeHash x).trans hab.codeHash hab.pending hbc.codeWrites,
    hab.pending.trans hbc.codeWrites hbc.pending⟩

/-- A state with the same writes and more reads keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    KeepsCodeOrigin fork tx tx' := by
  have hw := h.rest
  have hpc : tx'.pendingCode = tx.pendingCode := by rw [hw]; rfl
  refine ⟨h.readsLe, by rw [hw]; rfl, fun _ hc => by rw [hw]; exact hc, fun x => ?_,
    .of_sub fun _ _ hp => hpc ▸ hp⟩
  refine .inr (.inr (.inl ?_))
  rw [hw]
  rfl

/-- The fresh state of a block has the code hashes of that block. -/
theorem CodeOrigin.ofBlock (block : BlockState) : CodeOrigin fork block (.ofBlock block) :=
  ⟨fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩

/-- A later state that keeps the origin of the code hashes inherits it from an earlier state. -/
theorem CodeOrigin.of_keepsCodeOrigin {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin fork block tx) (hk : KeepsCodeOrigin fork tx tx') :
    CodeOrigin fork block tx' :=
  ⟨fun x => (hk.codeHash x).trans hinv.1 hinv.2 hk.codeWrites,
    hinv.2.trans hk.codeWrites hk.pending⟩

/-- A state with more reads and the same writes keeps the origin of the code hashes. -/
theorem CodeOrigin.of_readsMore {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin fork block tx) (h : tx.ReadsMore tx') : CodeOrigin fork block tx' :=
  hinv.of_keepsCodeOrigin (.of_readsMore h)

/-! ## Writes of a state -/

/-- A change of one account keeps the written codes. -/
theorem codeWrites_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- An adoption of code keeps the written codes. -/
theorem codeWrites_adoptCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.adoptCode address codeHash).codeWrites = tx.codeWrites :=
  (TransactionState.adoptCode_fields tx address codeHash).2.2.1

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
  obtain ⟨-, rfl⟩ := (TransactionState.setStorage_eq_ok_iff ..).1 h
  rfl

/-- A write of code keeps the written codes, or adds the code under one hash. -/
theorem codeWrites_setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') :
    tx'.codeWrites = tx.codeWrites ∨
      ∃ codeHash, tx'.codeWrites = tx.codeWrites.insert codeHash code := by
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
  split at h
  · exact .inl (codeWrites_modifyState h)
  · exact .inr ⟨_, codeWrites_modifyState h⟩

/-- Storing a code keeps every written code. -/
theorem mem_codeWrites_storeCode (tx : TransactionState) (code : ByteArray) {codeHash : Hash32}
    (h : codeHash ∈ tx.codeWrites) : codeHash ∈ (tx.storeCode code).codeWrites := by
  dsimp only [TransactionState.storeCode]
  split
  · exact h
  · exact Std.ExtTreeMap.mem_insert.mpr (.inr h)

/-- Storing a code writes it under its hash, unless that hash is the hash of the empty code. -/
theorem hash_mem_codeWrites_storeCode (tx : TransactionState) (code : ByteArray) :
    keccak256 code = EMPTY_CODE_HASH ∨ keccak256 code ∈ (tx.storeCode code).codeWrites := by
  dsimp only [TransactionState.storeCode]
  -- Naming the hash at the key type of the code map lets the insert lemma match it.
  obtain ⟨k, hk⟩ : ∃ k : Hash32, k = keccak256 code := ⟨_, rfl⟩
  rw [← hk]
  by_cases he : k = EMPTY_CODE_HASH
  · exact .inl he
  · simp only [he, ↓reduceIte]
    exact .inr (Std.ExtTreeMap.mem_insert_self (t := tx.codeWrites) (k := k) (v := code))

/-- A change of one account keeps the origin of the code hashes when the new hash has one.

The new hash is the empty one, a written one, or the old one. -/
theorem KeepsCodeOrigin.modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ updated, f (tx.getAccount address) = .ok updated →
      updated.codeHash = EMPTY_CODE_HASH ∨ updated.codeHash ∈ tx.codeWrites ∨
        updated.codeHash = (tx.getAccount address).codeHash)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin fork tx tx' := by
  obtain ⟨updated, hupd, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  have hw := codeWrites_modifyState h
  have hpc := TransactionState.pendingCode_modifyState h
  refine ⟨readsLe_modifyState h, TransactionState.blockState_modifyState h, fun _ hc => hw ▸ hc,
    fun x => ?_, .of_sub fun _ _ hp => hpc ▸ hp⟩
  unfold HashFrom
  rw [hw]
  by_cases hx : x = address
  · subst hx
    rw [hself]
    rcases hf updated hupd with he | hw' | heq
    · exact .inl he
    · exact .inr (.inl hw')
    · exact .inr (.inr (.inl heq))
  · rw [hother x hx]
    exact .inr (.inr (.inl rfl))

/-- A change of one account that keeps its code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.modifyState_of_keeps {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    (hf : ∀ account updated, f account = .ok updated → updated.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState (fun _ hupd => .inr (.inr (hf _ _ hupd))) h

/-- A credit keeps the code hash of an account. -/
theorem codeHash_credit {address : Address} {amount : U256} {account updated : Account}
    (h : Account.credit address amount account = .ok updated) :
    updated.codeHash = account.codeHash := by
  rw [Account.credit_frame h]

/-- A move of ether keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.moveEther {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : KeepsCodeOrigin fork tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => by
    rw [Account.debit_frame hf]) h1).trans
    (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h2)

/-- A write of a balance keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.setAccountBalance {tx tx' : TransactionState}
    {address : Address} {amount : U256}
    (h : tx.setAccountBalance fork address amount = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A rise of a nonce keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.incrementNonce {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A successful move of the balance of a self-destructing account keeps the origin. -/
private theorem KeepsCodeOrigin.selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (KeepsCodeOrigin.moveEther h1).trans (KeepsCodeOrigin.setAccountBalance h)
  · exact KeepsCodeOrigin.moveEther h1
  · exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h1).trans
      (KeepsCodeOrigin.setAccountBalance h)

/-- A write of storage keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.setStorage {tx tx' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : tx.setStorage address key value = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  have hsame : ∀ x, (tx'.getAccount x).codeHash = (tx.getAccount x).codeHash := fun x => by
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_setStorage h]
  have hpc : tx'.pendingCode = tx.pendingCode := by
    unfold TransactionState.setStorage at h
    split at h
    · cases h
    · cases h
      rfl
  refine ⟨readsLe_setStorage h, TransactionState.blockState_setStorage h, fun _ hc => ?_,
    fun x => .inr (.inr (.inl (hsame x))), .of_sub fun _ _ hp => hpc ▸ hp⟩
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  · cases h
    exact hc

/-- A write of code keeps the origin of the code hashes.

It first records the code, unless the code is empty. -/
theorem KeepsCodeOrigin.setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
  split at h
  · exact .modifyState (fun _ hupd => by cases hupd; exact .inl (by assumption)) h
  · have hk := KeepsCodeOrigin.modifyState (h := h) (fun _ hupd => by
      cases hupd
      exact .inr (.inl Std.ExtTreeMap.mem_insert_self))
    refine KeepsCodeOrigin.trans ?_ hk
    exact ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ hx => Std.ExtTreeMap.mem_insert.mpr (.inr hx),
      fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩

/-- A state that changes at most the code hash of one account, with the rest of `tx`.

Its block, reads, written codes and pending code hashes are those of `tx`. -/
private theorem KeepsCodeOrigin.of_codeHash {tx tx' : TransactionState} {address : Address}
    {codeHash : Hash32} (hp : tx'.blockState = tx.blockState) (hr : tx.ReadsLe tx')
    (hw : tx'.codeWrites = tx.codeWrites) (hpc : tx'.pendingCode = tx.pendingCode)
    (hother : ∀ x, x ≠ address → (tx'.getAccount x).codeHash = (tx.getAccount x).codeHash)
    (hself : (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash ∨
      (tx'.getAccount address).codeHash = codeHash)
    (hfrom : HashFrom fork tx tx' address codeHash) : KeepsCodeOrigin fork tx tx' := by
  refine ⟨hr, hp, fun _ hc => hw ▸ hc, fun x => ?_, .of_sub fun _ _ h => hpc ▸ h⟩
  by_cases hx : x = address
  · subst hx
    rcases hself with heq | heq
    · exact .inr (.inr (.inl heq))
    · rw [heq]
      exact hfrom
  · exact .inr (.inr (.inl (hother x hx)))

/-- From Hegotá, an adoption of a pending code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.adoptCode_of_pending {tx : TransactionState} {address other : Address}
    {codeHash : Hash32} (hfork : .hegota ≤ fork)
    (hpending : tx.pendingCode[other]? = some codeHash) :
    KeepsCodeOrigin fork tx (tx.adoptCode address codeHash) := by
  obtain ⟨hp, -, hw, -, -, -, hreads, hsreads, hpc⟩ :=
    TransactionState.adoptCode_fields tx address codeHash
  refine .of_codeHash (address := address) hp ⟨fun _ h => hreads ▸ h, fun _ _ h => hsreads ▸ h⟩
    hw hpc (fun x hx => ?_) ?_ (.inr (.inr (.inr ⟨hfork, other, hpending⟩)))
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_of_ne tx _ hx]
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional address
    · exact .inl rfl
    · exact .inr rfl

/-- Clearing a pending code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.clearPendingCode (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.clearPendingCode address) :=
  ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
    .of_sub fun other codeHash h => by
      simp only [TransactionState.clearPendingCode, Std.ExtTreeMap.getElem?_erase] at h
      split at h
      · cases h
      · exact h⟩

/-- The record of an indicator of EIP-7851 as pending keeps the origin of the code hashes.

The indicator is stored under its hash, so that hash is written or empty. -/
theorem KeepsCodeOrigin.selfDelegate (tx : TransactionState) (authority delegate : Address) :
    KeepsCodeOrigin fork tx (selfDelegateState tx authority delegate) := by
  obtain ⟨hp, -, -, -, -, -, hreads, hsreads⟩ := selfDelegateState_fields tx authority delegate
  -- The hash of the indicator is empty, or written by the store.
  have hstored := hash_mem_codeWrites_storeCode tx (ecdsaDisabledIndicator delegate)
  rw [← codeWrites_selfDelegateState] at hstored
  have hwrites : ∀ h, h ∈ tx.codeWrites →
      h ∈ (selfDelegateState tx authority delegate).codeWrites := fun _ hh => by
    rw [codeWrites_selfDelegateState]
    exact mem_codeWrites_storeCode tx _ hh
  have hget : ∀ (a : Address) (h : Hash32),
      (selfDelegateState tx authority delegate).pendingCode[a]? = some h →
      h = keccak256 (ecdsaDisabledIndicator delegate) ∨ tx.pendingCode[a]? = some h := by
    intro a h ha
    rw [pendingCode_selfDelegateState] at ha
    obtain ⟨k, hk⟩ : ∃ k : Hash32, k = keccak256 (ecdsaDisabledIndicator delegate) := ⟨_, rfl⟩
    rw [← hk] at ha ⊢
    rw [Std.ExtTreeMap.getElem?_insert] at ha
    split at ha
    · cases ha
      exact .inl rfl
    · exact .inr ha
  have hsame : ∀ x, ((selfDelegateState tx authority delegate).getAccount x).codeHash =
      (tx.getAccount x).codeHash := fun x => by rw [getAccount_selfDelegateState]
  refine ⟨⟨fun _ h => hreads ▸ h, fun _ _ h => hsreads ▸ h⟩, hp, hwrites,
    fun x => .inr (.inr (.inl (hsame x))), fun a h ha _ => ?_⟩
  rcases hget a h ha with rfl | ho
  · exact hstored.elim .inl fun hw => .inr (.inl hw)
  · exact .inr (.inr ⟨a, ho⟩)

/-- The clear of the pending code hashes keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_clearPending (tx : TransactionState) :
    KeepsCodeOrigin fork tx { tx with pendingCode := ∅ } :=
  ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
    .of_sub fun _ _ h => by simp at h⟩

/-- The write of the pending code hashes keeps the origin of the code hashes.

Each adopted hash is pending in the state before the write. -/
theorem keepsCodeOrigin_writePendingCode (tx : TransactionState) :
    KeepsCodeOrigin fork tx (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt _ hfork]
    exact .refl tx
  have hk : .hegota ≤ fork := Nat.le_of_not_lt hfork
  unfold TransactionState.writePendingCode
  simp only [hfork, ↓reduceIte]
  refine KeepsCodeOrigin.trans ?_ (keepsCodeOrigin_clearPending _)
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have mem : ∀ p ∈ tx.pendingCode.toList, tx.pendingCode[p.1]? = some p.2 := fun p hp =>
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  generalize tx.pendingCode.toList = l at mem
  -- Each adoption keeps the pending code hashes, so the next one is still pending.
  suffices ∀ t, KeepsCodeOrigin fork tx t → t.pendingCode = tx.pendingCode →
      KeepsCodeOrigin fork tx (l.foldl (fun t p => t.adoptCode p.1 p.2) t) from
    this tx (.refl tx) rfl
  induction l with
  | nil => exact fun t ht _ => ht
  | cons p l ih =>
    intro t ht hpc
    have hp : t.pendingCode[p.1]? = some p.2 := by
      rw [hpc]
      exact mem p List.mem_cons_self
    exact ih (fun q hq => mem q (List.mem_cons_of_mem _ hq)) _
      (ht.trans (.adoptCode_of_pending hk hp))
      ((TransactionState.adoptCode_fields t p.1 p.2).2.2.2.2.2.2.2.2.trans hpc)

/-- A rollback to a snapshot on the same block state keeps the snapshot's origin of each hash. -/
theorem KeepsCodeOrigin.restoreTxState {tx snapshot : TransactionState}
    (hr : snapshot.ReadsLe tx) (hp : tx.blockState = snapshot.blockState) :
    KeepsCodeOrigin fork snapshot (tx.restoreTxState snapshot) := by
  -- The written codes never shrink, since a rollback restores those of its snapshot.
  have hs := sameWrites_restoreTxState tx snapshot
  -- The reads of the rollback are those of the frame that it undoes.
  refine ⟨⟨hr.accountReads, hr.storageReads⟩, hp, fun _ hc => hs.codeWrites ▸ hc,
    fun x => .inr (.inr (.inl ?_)), .of_sub fun _ _ h => h⟩
  rw [hs.getAccount hp x]

/-- A touch of an account keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.touchAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.touchAccount address) := by
  have hw := codeWrites_touchAccount tx address
  obtain ⟨hacc, hst⟩ := TransactionState.reads_touchAccount tx address
  have hsame : ∀ x, ((tx.touchAccount address).getAccount x).codeHash =
      (tx.getAccount x).codeHash := fun x => by
    by_cases hne : x = address
    · subst hne
      rw [TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount hne]
  have hpc : (tx.touchAccount address).pendingCode = tx.pendingCode := by
    unfold TransactionState.touchAccount
    split <;> rfl
  exact ⟨⟨fun x hx => hacc ▸ hx, fun x k hk => hst ▸ hk⟩,
    TransactionState.blockState_touchAccount tx address, fun _ hc => hw ▸ hc,
    fun x => .inr (.inr (.inl (hsame x))), .of_sub fun _ _ h => hpc ▸ h⟩

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    KeepsCodeOrigin fork evm.state after.state := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact .selfdestructTransfer run.stateOk

/-! ## Steps of a frame -/

/-- Each write of a step keeps the origin of the code hashes, in any frame.

A step changes no code hash.

From Hegotá, SETSELFDELEGATE stores an indicator and records its hash as pending. -/
theorem stepRules_keepsCodeOrigin :
    StepRules fork (fun a b : Evm fork Meter => KeepsCodeOrigin fork a.state b.state) where
  trans := KeepsCodeOrigin.trans
  static h := .of_readsMore h.tracker
  sstore _ _ _ _ h _ := .setStorage h
  tstore _ _ _ :=
    ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
      .of_sub fun _ _ h => h⟩
  vouch _ _ _ :=
    ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
      .of_sub fun _ _ h => h⟩
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := keepsCodeOrigin_finishSelfdestruct h
  incrementNonce _ _ _ h := .incrementNonce h
  selfDelegate _ evm delegate _ _ _ _ := .selfDelegate evm.state evm.message.currentTarget delegate
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsCodeOrigin fork evm.state after.state :=
  rel_approveStep KeepsCodeOrigin.refl KeepsCodeOrigin.trans KeepsCodeOrigin.incrementNonce
    KeepsCodeOrigin.setAccountBalance h

/-! ## Messages -/

/-- The state that a message enters keeps the origin of the code hashes of its sender state. -/
theorem keepsCodeOrigin_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) :
    KeepsCodeOrigin fork state entry := by
  have hstart : KeepsCodeOrigin fork state (startState fork message state) := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact .touchAccount state message.currentTarget
    · exact .refl state
  rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact hstart.trans (.moveEther hm)

/-- A rollback on error keeps the origin of the code hashes, when the frame keeps it. -/
private theorem keepsCodeOrigin_rollbackOnError {snapshot : TransactionState}
    {ended : Evm fork Meter} (hk : KeepsCodeOrigin fork snapshot ended.state) :
    KeepsCodeOrigin fork snapshot (rollbackOnError snapshot ended).state := by
  rcases rollbackOnError_cases snapshot ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  -- A rollback restores a snapshot with the same block state.
  · exact .restoreTxState hk.readsLe hk.blockState
  · exact hk

/-- A preparation of a creation keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_prepareCreation {state prepared : TransactionState}
    {address : Address} (hp : prepareCreation fork state address = .ok prepared) :
    KeepsCodeOrigin fork state prepared := by
  have hwipe :
      KeepsCodeOrigin fork state ((state.destroyStorage address).markAccountCreated address) :=
    ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩, rfl,
      fun _ hc => hc, fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩
  rcases prepareCreation_eq_ok hp with ⟨-, hp⟩ | ⟨-, rfl⟩
  · exact hwipe.trans (.incrementNonce hp)
  · exact hwipe

/-- A deposit of code keeps the origin of the code hashes of the state before the creation. -/
private theorem keepsCodeOrigin_depositCode {state prepared : TransactionState}
    {address : Address} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state address = .ok prepared)
    (hk : KeepsCodeOrigin fork prepared evm.state) (hd : depositCode fork state evm = .ok after) :
    KeepsCodeOrigin fork state after.state := by
  have hprep := keepsCodeOrigin_prepareCreation hp
  rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, hpending, hs⟩
  · rw [hs]
    exact .restoreTxState (hprep.readsLe.trans hk.readsLe) (hk.blockState.trans hprep.blockState)
  · rw [hs]
    exact hprep.trans hk
  -- A creation gives its address the hash of a code that it writes first.
  · exact (hprep.trans hk).trans (.setCode hs)
  -- From Hegotá, or the hash of an indicator pending for it, which it then clears.
  · rw [hs]
    obtain ⟨hf, hp⟩ := pendingIndicator_eq_some hpending
    exact ((hprep.trans hk).trans (.adoptCode_of_pending hf hp)).trans (.clearPendingCode _ _)

/-- By induction on gas, calls and creations keep the origin of the code hashes. -/
private theorem keepsCodeOrigin_induction [LawfulGasMeter Meter]
    -- The gas of the message.
    (n : Nat) :
    -- The first part covers every call, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The call ends with `ended`, whether its frame ends with an error or not.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The end state keeps the block state, the written codes and the origin of each hash.
        KeepsCodeOrigin fork state ended.val.state) ∧
    -- The second part covers every creation, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The creation ends with `ended`, whether its frame ends with an error or not.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The end state keeps the block state, the written codes and the origin of each hash.
        KeepsCodeOrigin fork state ended.val.state) :=
  stepRules_keepsCodeOrigin.processMessage_of_approve keepsCodeOrigin_approveStep
    (M := fun _ state _ _ ended => KeepsCodeOrigin fork state ended.state)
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
    KeepsCodeOrigin fork state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).1 message state substate meter held rfl ended h

/-- A creation that returns a frame keeps the origin of the code hashes of its start state. -/
theorem keepsCodeOrigin_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsCodeOrigin fork state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).2 message state substate meter held rfl ended h

end EthLib.Execution.Evm
