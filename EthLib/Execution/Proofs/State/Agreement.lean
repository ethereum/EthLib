module

public import EthLib.Base.Proofs.ExceptRel
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: transaction states that agree on accessed accounts, slots and code

The theorems say when two transaction states agree.

They also say which lookups and updates keep them in agreement.

Two plain states can agree too, on a set of addresses and a set of slots.

A plain state can also be a part of another one.

Two plain states read alike if they have the same accounts, words and code of each account.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base

/-! ## Agreement of two states -/

/-- Two states agree on two sets: of addresses and of slots.

Their codes may differ. -/
structure State.AgreesOn (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (state other : State) : Prop where
  /-- Each address of the first set has the same optional account in both states. -/
  account : ∀ address, account address →
    other.getAccountOptional address = state.getAccountOptional address
  /-- Each slot of the second set has the same storage word in both states. -/
  slot : ∀ address key, slot address key →
    other.getStorage address key = state.getStorage address key

/-- Agreement of two states is symmetric. -/
theorem State.AgreesOn.symm {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {state other : State} (h : State.AgreesOn account slot state other) :
    State.AgreesOn account slot other state where
  account address held := (h.account address held).symm
  slot address key held := (h.slot address key held).symm

/-- A state is a part of another one, and it misses nothing on two sets: of addresses and of slots.

Outside the two sets, it may hold some accounts and words of the other state.

The two states may hold different codes. -/
structure State.PartOf (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (part whole : State) : Prop where
  /-- Each account of the part is the one of the whole state. -/
  accounts : ∀ address found, part.getAccountOptional address = some found →
    whole.getAccountOptional address = some found
  /-- Each word of the part is the one of the whole state. -/
  words : ∀ address key word, StorageMap.slot part.storage address key = some word →
    whole.getStorage address key = word
  /-- The part has all that the whole state has on the two sets. -/
  complete : part.AgreesOn account slot whole

/-! ## Agreement of two block states -/

/-- Two block states agree on three sets: of addresses, slots and code hashes. -/
structure BlockState.AgreesOn (account : Address → Prop)
    (slot : Address → Bytes32 → Prop) (code : Hash32 → Prop) (block other : BlockState) :
    Prop where
  /-- Each address of the first set has the same optional account in both block states. -/
  account : ∀ address, account address →
    (TransactionState.ofBlock other).getAccountOptional address =
      (TransactionState.ofBlock block).getAccountOptional address
  /-- Each slot of the second set has the same storage word in both block states. -/
  slot : ∀ address key, slot address key →
    (TransactionState.ofBlock other).getStorage address key =
      (TransactionState.ofBlock block).getStorage address key
  /-- Each code hash of the third set fetches the same code in both block states. -/
  code : ∀ codeHash, code codeHash →
    (TransactionState.ofBlock other).getCode codeHash =
      (TransactionState.ofBlock block).getCode codeHash

namespace BlockState.AgreesOn

/-- Every block state agrees with itself on any predicates. -/
theorem refl (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (block : BlockState) :
    AgreesOn account slot code block block :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement of block states is symmetric. -/
theorem symm {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {code : Hash32 → Prop} {block other : BlockState}
    (h : AgreesOn account slot code block other) :
    AgreesOn account slot code other block :=
  ⟨fun a ha => (h.account a ha).symm, fun a k hs => (h.slot a k hs).symm,
    fun c hc => (h.code c hc).symm⟩

/-- Agreement of block states is transitive. -/
theorem trans {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {code : Hash32 → Prop} {a b c : BlockState}
    (hab : AgreesOn account slot code a b)
    (hbc : AgreesOn account slot code b c) :
    AgreesOn account slot code a c :=
  ⟨fun x hx => (hbc.account x hx).trans (hab.account x hx),
    fun x k hx => (hbc.slot x k hx).trans (hab.slot x k hx),
    fun x hx => (hbc.code x hx).trans (hab.code x hx)⟩

/-- Agreement on some sets implies agreement on any of their subsets. -/
theorem mono {account account' : Address → Prop}
    {slot slot' : Address → Bytes32 → Prop} {code code' : Hash32 → Prop}
    {block other : BlockState} (h : AgreesOn account slot code block other)
    (ha : ∀ x, account' x → account x) (hs : ∀ x k, slot' x k → slot x k)
    (hc : ∀ x, code' x → code x) :
    AgreesOn account' slot' code' block other :=
  ⟨fun x hx => h.account x (ha x hx), fun x k hx => h.slot x k (hs x k hx),
    fun x hx => h.code x (hc x hx)⟩

end BlockState.AgreesOn

/-- Two block states have the same accounts and words, and the same code of each account. -/
abbrev BlockState.ReadsAlike (block other : BlockState) : Prop :=
  BlockState.AgreesOn (fun _ => True) (fun _ _ => True)
    -- The code hashes are those of the accounts, so a code that no account has may differ.
    (fun codeHash => ∃ address,
      ((TransactionState.ofBlock block).getAccount address).codeHash = codeHash) block other

/-- Reading alike is symmetric. -/
theorem BlockState.ReadsAlike.symm {block other : BlockState} (h : block.ReadsAlike other) :
    other.ReadsAlike block := by
  refine ⟨fun address _ => (h.account address trivial).symm,
    fun address key _ => (h.slot address key trivial).symm, ?_⟩
  rintro _ ⟨address, rfl⟩
  refine (h.code _ ⟨address, ?_⟩).symm
  simp only [TransactionState.getAccount, h.account address trivial]

/-! ## Two states that read alike -/

/-- Two states have the same accounts and words, and the same code of each account.

A code that no account has may still differ. -/
structure State.ReadsAlike (state other : State) : Prop
    extends State.AgreesOn (fun _ => True) (fun _ _ => True) state other where
  /-- The code hash of each account gives the same code, or the same error, in both states. -/
  code : ∀ address account, state.getAccountOptional address = some account →
    other.getCode account.codeHash = state.getCode account.codeHash

/-- Reading alike is symmetric. -/
theorem State.ReadsAlike.symm {state other : State} (h : state.ReadsAlike other) :
    other.ReadsAlike state where
  toAgreesOn := h.toAgreesOn.symm
  code address account held :=
    (h.code address account ((h.account address trivial).symm.trans held)).symm

/-- Two states that read alike start two blocks alike. -/
theorem State.ReadsAlike.blockState {state other : State} (h : state.ReadsAlike other) :
    BlockState.ReadsAlike
      { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }
      { preState := other, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } := by
  refine ⟨fun address _ => ?_, fun address key _ => ?_, ?_⟩
  · simpa only [← BlockState.getAccountOptional_applyChanges, BlockState.applyChanges_ofPreState]
      using h.account address trivial
  · simpa only [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState]
      using h.slot address key trivial
  · rintro _ ⟨address, rfl⟩
    simp only [TransactionState.getAccount, ← BlockState.getAccountOptional_applyChanges,
      ← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState]
    cases held : state.getAccountOptional address with
    | none => simp [State.getCode, EMPTY_ACCOUNT]
    | some account => exact h.code address account held

/-- Two block states that read alike end two blocks alike. -/
theorem BlockState.ReadsAlike.applyChanges {block other : BlockState} (h : block.ReadsAlike other) :
    block.applyChanges.ReadsAlike other.applyChanges where
  account address _ := by
    simpa only [BlockState.getAccountOptional_applyChanges] using h.account address trivial
  slot address key _ := by
    simpa only [BlockState.getStorage_applyChanges] using h.slot address key trivial
  code address account held := by
    rw [BlockState.getAccountOptional_applyChanges] at held
    simpa only [BlockState.getCode_applyChanges] using
      h.code _ ⟨address, by simp [TransactionState.getAccount, held]⟩

namespace TransactionState

/-! ## Two states with the same tracker overlay -/

/-- Two transaction states carry the same writes, wipes, transient storage, creations and reads.

They also carry the same vouches.

Only their block states may differ. -/
structure SameTracker (tx other : TransactionState) : Prop where
  /-- Both states have the same written accounts. -/
  accountWrites : other.accountWrites = tx.accountWrites
  /-- Both states have the same written storage words. -/
  storageWrites : other.storageWrites = tx.storageWrites
  /-- Both states have the same written codes. -/
  codeWrites : other.codeWrites = tx.codeWrites
  /-- Both states have the same created accounts. -/
  createdAccounts : other.createdAccounts = tx.createdAccounts
  /-- Both states have the same storage wipes. -/
  storageClears : other.storageClears = tx.storageClears
  /-- Both states have the same transient storage. -/
  transientStorage : other.transientStorage = tx.transientStorage
  /-- Both states have the same recorded account reads. -/
  accountReads : other.accountReads = tx.accountReads
  /-- Both states have the same recorded storage reads. -/
  storageReads : other.storageReads = tx.storageReads
  /-- Both states have the same pending code hashes. -/
  pendingCode : other.pendingCode = tx.pendingCode
  /-- Both states hold the same vouches. -/
  vouchStorage : other.vouchStorage = tx.vouchStorage

namespace SameTracker

/-- Every transaction state has the same tracker as itself. -/
theorem refl (tx : TransactionState) : SameTracker tx tx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Having the same tracker is symmetric. -/
theorem symm {tx other : TransactionState} (h : SameTracker tx other) : SameTracker other tx :=
  ⟨h.accountWrites.symm, h.storageWrites.symm, h.codeWrites.symm, h.createdAccounts.symm,
    h.storageClears.symm, h.transientStorage.symm, h.accountReads.symm, h.storageReads.symm,
    h.pendingCode.symm, h.vouchStorage.symm⟩

/-- Having the same tracker is transitive. -/
theorem trans {a b c : TransactionState} (hab : SameTracker a b) (hbc : SameTracker b c) :
    SameTracker a c :=
  ⟨hbc.accountWrites.trans hab.accountWrites, hbc.storageWrites.trans hab.storageWrites,
    hbc.codeWrites.trans hab.codeWrites, hbc.createdAccounts.trans hab.createdAccounts,
    hbc.storageClears.trans hab.storageClears, hbc.transientStorage.trans hab.transientStorage,
    hbc.accountReads.trans hab.accountReads, hbc.storageReads.trans hab.storageReads,
    hbc.pendingCode.trans hab.pendingCode, hbc.vouchStorage.trans hab.vouchStorage⟩

/-- Two fresh transaction states have the same tracker. -/
theorem ofBlock (block other : BlockState) : SameTracker (.ofBlock block) (.ofBlock other) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SameTracker

/-! ## Agreement of two transaction states -/

/-- Two transaction states agree on three sets of addresses, slots and code hashes.

Their block states agree there, and both states carry the same tracker. -/
structure AgreesOn (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (tx other : TransactionState) : Prop where
  /-- Their block states agree on the three sets. -/
  blockState : BlockState.AgreesOn account slot code tx.blockState other.blockState
  /-- Both transaction states carry the same tracker. -/
  tracker : SameTracker tx other

/-- Two results agree when both fail with the same error or both succeed with agreeing states. -/
abbrev AgreesOnExcept {ε : Type} (account : Address → Prop)
    (slot : Address → Bytes32 → Prop) (code : Hash32 → Prop) :
    Except ε TransactionState → Except ε TransactionState → Prop :=
  ExceptRel (AgreesOn account slot code)

namespace AgreesOn

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop} {tx other : TransactionState}

/-- Every transaction state agrees with itself on any predicates. -/
theorem refl (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (tx : TransactionState) :
    AgreesOn account slot code tx tx :=
  ⟨.refl account slot code tx.blockState, .refl tx⟩

/-- Agreement of transaction states is symmetric. -/
theorem symm (h : AgreesOn account slot code tx other) :
    AgreesOn account slot code other tx :=
  ⟨h.blockState.symm, h.tracker.symm⟩

/-- Agreement of transaction states is transitive. -/
theorem trans {a b c : TransactionState}
    (hab : AgreesOn account slot code a b)
    (hbc : AgreesOn account slot code b c) :
    AgreesOn account slot code a c :=
  ⟨hab.blockState.trans hbc.blockState, hab.tracker.trans hbc.tracker⟩

/-- Agreement on some sets implies agreement on any of their subsets. -/
theorem mono {account' : Address → Prop} {slot' : Address → Bytes32 → Prop}
    {code' : Hash32 → Prop} (h : AgreesOn account slot code tx other)
    (ha : ∀ x, account' x → account x) (hs : ∀ x k, slot' x k → slot x k)
    (hc : ∀ x, code' x → code x) :
    AgreesOn account' slot' code' tx other :=
  ⟨h.blockState.mono ha hs hc, h.tracker⟩

/-- Two fresh transaction states agree when their block states do. -/
theorem ofBlock {block block' : BlockState}
    (h : BlockState.AgreesOn account slot code block block') :
    AgreesOn account slot code (.ofBlock block) (.ofBlock block') :=
  ⟨h, .ofBlock block block'⟩

/-! ## Lookups on agreeing states

Lookups inside the agreed sets, or at what the tracker wrote, give the same value in both.
-/

/-- At an agreed address, both states read the same optional account before the transaction. -/
theorem getPreStateAccountOptional_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : account address) :
    other.getPreStateAccountOptional address = tx.getPreStateAccountOptional address := by
  have hblockState := h.blockState.account address ha
  simpa [getAccountOptional, TransactionState.ofBlock, getPreStateAccountOptional] using hblockState

/-- At an agreed address, both states read the same account before the transaction. -/
theorem getPreStateAccount_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : account address) :
    other.getPreStateAccount address = tx.getPreStateAccount address := by
  simp [getPreStateAccount, h.getPreStateAccountOptional_eq ha]

/-- At a written or agreed address, both states read the same optional account. -/
theorem getAccountOptional_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.getAccountOptional address = tx.getAccountOptional address := by
  unfold getAccountOptional
  rw [h.tracker.accountWrites]
  cases hw : tx.accountWrites[address]? with
  | some _ => rfl
  | none =>
    rcases ha with hmem | ha
    · rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, hw] at hmem
      cases hmem
    · exact h.getPreStateAccountOptional_eq ha

/-- At a written or agreed address, both states read the same account. -/
theorem getAccount_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.getAccount address = tx.getAccount address := by
  simp [getAccount, h.getAccountOptional_eq ha]

/-- At a written or agreed address, both states agree on whether the address has an account. -/
theorem accountExists_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.accountExists address = tx.accountExists address := by
  simp [accountExists, h.getAccountOptional_eq ha]

/-- At a written or agreed address, both states agree on whether the account is empty. -/
theorem accountExistsAndIsEmpty_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.accountExistsAndIsEmpty address = tx.accountExistsAndIsEmpty address := by
  simp [accountExistsAndIsEmpty, h.getAccountOptional_eq ha]

/-- At a written or agreed address, both states agree on whether the account is alive. -/
theorem isAccountAlive_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.isAccountAlive address = tx.isAccountAlive address := by
  simp [isAccountAlive, h.getAccountOptional_eq ha]

/-- At a written, wiped or agreed slot, both states read the same storage word. -/
theorem getStorage_eq (h : AgreesOn account slot code tx other)
    {address : Address} {key : Bytes32}
    (hs : (tx.storageWrites.slot address key).isSome ∨ address ∈ tx.storageClears ∨
      slot address key) :
    other.getStorage address key = tx.getStorage address key := by
  unfold getStorage
  rw [h.tracker.storageWrites, h.tracker.storageClears]
  cases hw : tx.storageWrites.slot address key with
  | some _ => rfl
  | none =>
    by_cases hc : address ∈ tx.storageClears
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      change (TransactionState.ofBlock other.blockState).getStorage address key =
        (TransactionState.ofBlock tx.blockState).getStorage address key
      rcases hs with hmem | hmem | hs
      · rw [hw] at hmem
        cases hmem
      · exact absurd hmem hc
      · exact h.blockState.slot address key hs

/-- At an agreed slot or a created account, both read the same word from before the transaction. -/
theorem getStorageOriginal_eq (h : AgreesOn account slot code tx other)
    {address : Address} {key : Bytes32}
    (hs : address ∈ tx.createdAccounts ∨ slot address key) :
    other.getStorageOriginal address key = tx.getStorageOriginal address key := by
  unfold getStorageOriginal
  rw [h.tracker.createdAccounts]
  by_cases hc : address ∈ tx.createdAccounts
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    change (TransactionState.ofBlock other.blockState).getStorage address key =
      (TransactionState.ofBlock tx.blockState).getStorage address key
    rcases hs with hmem | hs
    · exact absurd hmem hc
    · exact h.blockState.slot address key hs

/-- Both states read the same transient storage word at every address and key. -/
theorem getTransientStorage_eq (h : AgreesOn account slot code tx other)
    (address : Address) (key : Bytes32) :
    other.getTransientStorage address key = tx.getTransientStorage address key := by
  simp [getTransientStorage, h.tracker.transientStorage]

/-- Both states read the same vouch storage word at every address and key. -/
theorem getVouchStorage_eq (h : AgreesOn account slot code tx other)
    (address : Address) (key : Bytes32) :
    other.getVouchStorage address key = tx.getVouchStorage address key := by
  simp [getVouchStorage, h.tracker.vouchStorage]

/-- At a written or agreed hash, or the empty-code hash, both states fetch the same code. -/
theorem getCode_eq (h : AgreesOn account slot code tx other) {codeHash : Hash32}
    (hc : codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx.codeWrites ∨ code codeHash) :
    other.getCode codeHash = tx.getCode codeHash := by
  unfold getCode
  by_cases hempty : codeHash = EMPTY_CODE_HASH
  · simp [hempty]
  · simp only [hempty, ↓reduceIte, h.tracker.codeWrites]
    cases hw : tx.codeWrites[codeHash]? with
    | some _ => rfl
    | none =>
      rcases hc with he | hmem | hc
      · exact absurd he hempty
      · rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, hw] at hmem
        cases hmem
      · simpa [getCode, TransactionState.ofBlock, hempty] using h.blockState.code codeHash hc

/-- At a written or agreed address, deployability agrees, since [EIP-684][eip684] reads the account.

[eip684]: https://eips.ethereum.org/EIPS/eip-684#specification -/
theorem accountDeployable_eq (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    other.accountDeployable address = tx.accountDeployable address :=
  accountDeployable_congr (h.getAccount_eq ha)

/-! ## Preservation under tracker updates

Tracker writes, recorded reads, rollback and the end of a transaction keep that agreement.
-/

/-- Recording an account read preserves agreement. -/
theorem recordAccountRead (h : AgreesOn account slot code tx other)
    (address : Address) :
    AgreesOn account slot code (tx.recordAccountRead address)
      (other.recordAccountRead address) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, by simp [TransactionState.recordAccountRead, ar], sr, pc, vs⟩

/-- Recording a storage read preserves agreement. -/
theorem recordStorageRead (h : AgreesOn account slot code tx other)
    (address : Address) (key : Bytes32) :
    AgreesOn account slot code (tx.recordStorageRead address key)
      (other.recordStorageRead address key) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, ar, by simp [TransactionState.recordStorageRead, sr], pc, vs⟩

/-- Taking the reads of two states with the same tracker preserves agreement. -/
theorem withReadsOf {reads reads' : TransactionState}
    (h : AgreesOn account slot code tx other) (hr : SameTracker reads reads') :
    AgreesOn account slot code (tx.withReadsOf reads) (other.withReadsOf reads') := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, _, _, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, hr.accountReads, hr.storageReads, pc, vs⟩

/-- Setting an account to the same value in both states preserves agreement. -/
theorem setAccount (h : AgreesOn account slot code tx other) (address : Address)
    (value : Option Account) :
    AgreesOn account slot code (tx.setAccount address value)
      (other.setAccount address value) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨by simp [TransactionState.setAccount, aw], sw, cw, ca, sc, ts, ar, sr, pc, vs⟩

/-- Marking an account as created in both states preserves agreement. -/
theorem markAccountCreated (h : AgreesOn account slot code tx other)
    (address : Address) :
    AgreesOn account slot code (tx.markAccountCreated address)
      (other.markAccountCreated address) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, by simp [TransactionState.markAccountCreated, ca], sc, ts, ar, sr, pc, vs⟩

/-- Setting a transient storage word in both states preserves agreement. -/
theorem setTransientStorage (h : AgreesOn account slot code tx other)
    (address : Address) (key : Bytes32) (value : U256) :
    AgreesOn account slot code (tx.setTransientStorage address key value)
      (other.setTransientStorage address key value) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, by simp [TransactionState.setTransientStorage, ts], ar, sr, pc, vs⟩

/-- Setting a vouch storage word in both states preserves agreement. -/
theorem setVouchStorage (h : AgreesOn account slot code tx other)
    (address : Address) (key : Bytes32) (value : U256) :
    AgreesOn account slot code (tx.setVouchStorage address key value)
      (other.setVouchStorage address key value) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, by simp [TransactionState.setVouchStorage, vs]⟩

/-- Wiping the storage of an address in both states preserves agreement. -/
theorem destroyStorage (h : AgreesOn account slot code tx other)
    (address : Address) :
    AgreesOn account slot code (tx.destroyStorage address)
      (other.destroyStorage address) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, by simp [TransactionState.destroyStorage, sw], cw, ca,
    by simp [TransactionState.destroyStorage, sc], ts, ar,
    by simp [TransactionState.destroyStorage, sw, sr], pc, vs⟩

/-- Deleting an account in both states preserves agreement. -/
theorem destroyAccount (h : AgreesOn account slot code tx other)
    (address : Address) :
    AgreesOn account slot code (tx.destroyAccount address)
      (other.destroyAccount address) :=
  (h.destroyStorage address).setAccount address none

/-- Touching an agreed or written address in both states preserves agreement. -/
theorem touchAccount (h : AgreesOn account slot code tx other) {address : Address}
    (ha : address ∈ tx.accountWrites ∨ account address) :
    AgreesOn account slot code (tx.touchAccount address)
      (other.touchAccount address) := by
  unfold TransactionState.touchAccount
  rw [h.accountExists_eq ha]
  split
  · exact h
  · exact h.setAccount address (some EMPTY_ACCOUNT)

/-- Deleting touched empty accounts at written or agreed addresses preserves agreement. -/
theorem destroyTouchedEmptyAccounts (h : AgreesOn account slot code tx other)
    (fork : Fork) {touched : List Address}
    (ha : ∀ address ∈ touched, address ∈ tx.accountWrites ∨ account address) :
    AgreesOn account slot code (tx.destroyTouchedEmptyAccounts fork touched)
      (other.destroyTouchedEmptyAccounts fork touched) := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact h
  · induction touched generalizing tx other with
    | nil => exact h
    | cons address rest ih =>
      have hhead : address ∈ tx.accountWrites ∨ account address := ha address List.mem_cons_self
      simp only [List.foldl_cons, h.accountExistsAndIsEmpty_eq hhead]
      split
      · refine ih (h.destroyAccount address) fun x hx => ?_
        rcases ha x (List.mem_cons_of_mem _ hx) with hw | hacc
        · by_cases heq : x = address
          · subst heq
            exact .inl (by simp [TransactionState.destroyAccount, TransactionState.setAccount,
              TransactionState.destroyStorage])
          · exact .inl (by simpa [TransactionState.destroyAccount, TransactionState.setAccount,
              TransactionState.destroyStorage, Std.ExtTreeMap.mem_insert, Ne.symm heq] using hw)
        · exact .inr hacc
      · exact ih h fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- Writing a storage word at a written or agreed address gives the same outcome and agrees. -/
theorem setStorage (h : AgreesOn account slot code tx other) {address : Address}
    (ha : address ∈ tx.accountWrites ∨ account address) (key : Bytes32) (value : U256) :
    AgreesOnExcept account slot code (tx.setStorage address key value)
      (other.setStorage address key value) := by
  unfold AgreesOnExcept ExceptRel TransactionState.setStorage
  rw [h.getAccountOptional_eq ha]
  by_cases hnone : (tx.getAccountOptional address).isNone = true
  · simp [hnone]
  · simp only [hnone]
    obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := (h.recordAccountRead address).tracker
    exact ⟨h.blockState, aw, by simp [sw], cw, ca, sc, ts, ar, sr, pc, vs⟩

/-- Changing an account at a written or agreed address gives the same outcome and agrees. -/
theorem modifyState (h : AgreesOn account slot code tx other) (fork : Fork)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address)
    (f : Account → Except StateError Account) :
    AgreesOnExcept account slot code (tx.modifyState fork address f)
      (other.modifyState fork address f) := by
  unfold AgreesOnExcept ExceptRel TransactionState.modifyState
  simp only [getAccount_recordAccountRead, h.getAccount_eq ha]
  cases f (tx.getAccount address) with
  | error _ => rfl
  | ok updated =>
    dsimp only [bind, Except.bind, pure, Except.pure]
    have hset := (h.recordAccountRead address).setAccount address (some updated)
    have hwritten : address ∈ ((tx.recordAccountRead address).setAccount address
        (some updated)).accountWrites := by
      simp [TransactionState.setAccount]
    rw [hset.accountExistsAndIsEmpty_eq (.inl hwritten)]
    by_cases hempty :
        (decide (fork ≥ Fork.paris) &&
          ((tx.recordAccountRead address).setAccount address
            (some updated)).accountExistsAndIsEmpty address) = true
    · simp only [hempty, ↓reduceIte]
      exact hset.destroyAccount address
    · simp only [hempty]
      exact hset

/-- Moving ether between written or agreed addresses gives the same outcome and agrees. -/
theorem moveEther (h : AgreesOn account slot code tx other) (fork : Fork)
    {sender recipient : Address} (hs : sender ∈ tx.accountWrites ∨ account sender)
    (hr : recipient ∈ tx.accountWrites ∨ account recipient) (amount : U256) :
    AgreesOnExcept account slot code (tx.moveEther fork sender recipient amount)
      (other.moveEther fork sender recipient amount) := by
  unfold TransactionState.moveEther
  refine (h.modifyState fork hs (Account.debit sender amount)).bind fun hmid hm1 _ => ?_
  refine hmid.modifyState fork ?_ (Account.credit recipient amount)
  rcases hr with hw | hacc
  · refine .inl ?_
    by_cases heq : recipient = sender
    · subst heq
      obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp hm1
      split <;> simp [TransactionState.destroyAccount, TransactionState.setAccount,
        TransactionState.destroyStorage]
    · obtain ⟨_, -, rfl⟩ := modifyState_eq_ok_iff.mp hm1
      split <;> simpa [TransactionState.destroyAccount, TransactionState.setAccount,
        TransactionState.destroyStorage, TransactionState.recordAccountRead,
        Std.ExtTreeMap.mem_insert, Ne.symm heq] using hw
  · exact .inr hacc

/-- Adding newly created ether at a written or agreed address gives the same outcome and agrees. -/
theorem createEther (h : AgreesOn account slot code tx other) (fork : Fork)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) (amount : U256) :
    AgreesOnExcept account slot code (tx.createEther fork address amount)
      (other.createEther fork address amount) :=
  h.modifyState fork ha (Account.credit address amount)

/-- Setting the balance at a written or agreed address gives the same outcome and agrees. -/
theorem setAccountBalance (h : AgreesOn account slot code tx other) (fork : Fork)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) (amount : U256) :
    AgreesOnExcept account slot code (tx.setAccountBalance fork address amount)
      (other.setAccountBalance fork address amount) :=
  h.modifyState fork ha _

/-- Adding one to the nonce at a written or agreed address gives the same outcome and agrees. -/
theorem incrementNonce (h : AgreesOn account slot code tx other) (fork : Fork)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    AgreesOnExcept account slot code (tx.incrementNonce fork address)
      (other.incrementNonce fork address) :=
  h.modifyState fork ha _

/-- Setting code at a written or agreed address gives the same outcome and agrees. -/
theorem setCode (h : AgreesOn account slot code tx other) (fork : Fork)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) (bytes : ByteArray) :
    AgreesOnExcept account slot code (tx.setCode fork address bytes)
      (other.setCode fork address bytes) := by
  unfold TransactionState.setCode
  refine AgreesOn.modifyState ?_ fork ?_ _
  · dsimp only [TransactionState.storeCode]
    split
    · exact h
    · obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
      exact ⟨h.blockState, aw, sw, by simp [cw], ca, sc, ts, ar, sr, pc, vs⟩
  · dsimp only [TransactionState.storeCode]
    split <;> exact ha

/-- Storing a code in both states preserves agreement. -/
theorem storeCode (h : AgreesOn account slot code tx other) (bytes : ByteArray) :
    AgreesOn account slot code (tx.storeCode bytes) (other.storeCode bytes) := by
  dsimp only [TransactionState.storeCode]
  split
  · exact h
  · obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
    exact ⟨h.blockState, aw, sw, by simp [cw], ca, sc, ts, ar, sr, pc, vs⟩

/-- Recording a pending code hash in both states preserves agreement. -/
theorem setPendingCode (h : AgreesOn account slot code tx other) (address : Address)
    (codeHash : Hash32) :
    AgreesOn account slot code (tx.setPendingCode address codeHash)
      (other.setPendingCode address codeHash) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, ar, sr, by simp [TransactionState.setPendingCode, pc], vs⟩

/-- Clearing a pending code hash in both states preserves agreement. -/
theorem clearPendingCode (h : AgreesOn account slot code tx other) (address : Address) :
    AgreesOn account slot code (tx.clearPendingCode address)
      (other.clearPendingCode address) := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, pc, vs⟩ := h.tracker
  exact ⟨aw, sw, cw, ca, sc, ts, ar, sr, by simp [TransactionState.clearPendingCode, pc], vs⟩

/-- Adopting a code hash at a written or agreed address preserves agreement. -/
theorem adoptCode (h : AgreesOn account slot code tx other)
    {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) (codeHash : Hash32) :
    AgreesOn account slot code (tx.adoptCode address codeHash)
      (other.adoptCode address codeHash) := by
  have hget : other.getAccountOptional address = tx.getAccountOptional address :=
    h.getAccountOptional_eq ha
  unfold TransactionState.adoptCode
  rw [hget]
  split
  · next acc _ =>
    split
    · exact h
    · exact h.setAccount address (some { acc with codeHash })
  · exact h

/-- An adoption of code keeps every written account written. -/
theorem mem_accountWrites_adoptCode {tx : TransactionState} {address other : Address}
    (codeHash : Hash32) (h : other ∈ tx.accountWrites) :
    other ∈ (tx.adoptCode address codeHash).accountWrites := by
  rcases TransactionState.adoptCode_cases tx address codeHash with e | ⟨_, -, -, e⟩
  · rwa [e]
  · rw [e]
    simpa [TransactionState.setAccount, Std.ExtTreeMap.mem_insert] using Or.inr h

/-- Adopting a list of code hashes preserves agreement when each address is written or agreed. -/
theorem foldl_adoptCode (l : List (Address × Hash32)) :
    ∀ {t t' : TransactionState}, AgreesOn account slot code t t' →
      (∀ p ∈ l, p.1 ∈ t.accountWrites ∨ account p.1) →
      AgreesOn account slot code (l.foldl (fun t p => t.adoptCode p.1 p.2) t)
        (l.foldl (fun t p => t.adoptCode p.1 p.2) t') := by
  induction l with
  | nil => exact fun h _ => h
  | cons p l ih =>
    intro t t' h hl
    refine ih (h.adoptCode (hl p List.mem_cons_self) p.2) fun q hq => ?_
    rcases hl q (List.mem_cons_of_mem _ hq) with hw | hacc
    · exact .inl (mem_accountWrites_adoptCode _ hw)
    · exact .inr hacc

/-- Writing every pending code hash preserves agreement when each is at a written or agreed address.

Before Hegotá the write changes nothing. -/
theorem writePendingCode (h : AgreesOn account slot code tx other) (fork : Fork)
    (ha : .hegota ≤ fork →
      ∀ address ∈ tx.pendingCode, address ∈ tx.accountWrites ∨ account address) :
    AgreesOn account slot code (tx.writePendingCode fork) (other.writePendingCode fork) := by
  unfold TransactionState.writePendingCode
  split
  · exact h
  · rename_i hlt
    rw [h.tracker.pendingCode, Std.ExtTreeMap.foldl_eq_foldl_toList,
      Std.ExtTreeMap.foldl_eq_foldl_toList]
    have mem : ∀ p ∈ tx.pendingCode.toList, p.1 ∈ tx.accountWrites ∨ account p.1 := fun p hp =>
      ha (Nat.le_of_not_lt hlt) p.1 (by
        have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp
        simp [Std.ExtTreeMap.mem_iff_isSome_getElem?, this])
    have hh := foldl_adoptCode tx.pendingCode.toList h mem
    refine ⟨hh.blockState, ?_⟩
    obtain ⟨aw, sw, cw, ca, sc, ts, ar, sr, -, vs⟩ := hh.tracker
    exact ⟨aw, sw, cw, ca, sc, ts, ar, sr, rfl, vs⟩

/-- Clearing an account at a written or agreed address keeps its balance, outcome and agreement. -/
theorem clearAccountPreservingBalance (h : AgreesOn account slot code tx other)
    (fork : Fork) {address : Address} (ha : address ∈ tx.accountWrites ∨ account address) :
    AgreesOnExcept account slot code (tx.clearAccountPreservingBalance fork address)
      (other.clearAccountPreservingBalance fork address) := by
  unfold TransactionState.clearAccountPreservingBalance
  exact (h.destroyStorage address).modifyState fork ha _

/-- Rolling back two agreeing states to snapshots with the same tracker preserves agreement. -/
theorem restoreTxState {snapshot snapshot' : TransactionState}
    (h : AgreesOn account slot code tx other) (hs : SameTracker snapshot snapshot') :
    AgreesOn account slot code (tx.restoreTxState snapshot)
      (other.restoreTxState snapshot') := by
  refine ⟨h.blockState, ?_⟩
  obtain ⟨_, _, _, ca, _, _, ar, sr, _, _⟩ := h.tracker
  exact ⟨hs.accountWrites, hs.storageWrites, hs.codeWrites, ca, hs.storageClears,
    hs.transientStorage, ar, sr, hs.pendingCode, hs.vouchStorage⟩

/-- Moving two agreeing transactions into their blocks gives agreeing states for the next one.

The new blocks also agree on everything the transaction wrote or wiped. -/
theorem incorporateTxIntoBlock (h : AgreesOn account slot code tx other) :
    AgreesOn (fun a => a ∈ tx.accountWrites ∨ account a)
      (fun a k => (tx.storageWrites.slot a k).isSome ∨ a ∈ tx.storageClears ∨ slot a k)
      (fun c => c = EMPTY_CODE_HASH ∨ c ∈ tx.codeWrites ∨ code c)
      tx.incorporateTxIntoBlock other.incorporateTxIntoBlock := by
  refine ⟨⟨fun a ha => ?_, fun a k hs => ?_, fun c hc => ?_⟩, .ofBlock _ _⟩
  · change other.incorporateTxIntoBlock.getAccountOptional a =
      tx.incorporateTxIntoBlock.getAccountOptional a
    rw [getAccountOptional_incorporateTxIntoBlock, getAccountOptional_incorporateTxIntoBlock]
    exact h.getAccountOptional_eq ha
  · change other.incorporateTxIntoBlock.getStorage a k =
      tx.incorporateTxIntoBlock.getStorage a k
    rw [getStorage_incorporateTxIntoBlock, getStorage_incorporateTxIntoBlock]
    exact h.getStorage_eq hs
  · change other.incorporateTxIntoBlock.getCode c = tx.incorporateTxIntoBlock.getCode c
    rw [getCode_incorporateTxIntoBlock, getCode_incorporateTxIntoBlock]
    exact h.getCode_eq hc

end AgreesOn

/-! ## Agreement on the reads and writes of a tracker

The sets that matter are those a transaction read and wrote.

[EIP-7928, Scope and Inclusion][eip7928] asks a block access list to name them.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

/-- The addresses that a transaction state read or wrote. -/
def accessedAccount (endState : TransactionState) (address : Address) : Prop :=
  address ∈ endState.accountReads ∨ address ∈ endState.accountWrites

/-- The storage slots that a transaction state read or wrote. -/
def accessedSlot (endState : TransactionState) (address : Address) (key : Bytes32) : Prop :=
  key ∈ endState.storageReads.getD address ∅ ∨
    (endState.storageWrites.slot address key).isSome

/-- The code hashes, before the transaction, of the addresses that a transaction read or wrote. -/
def accessedCode (block : BlockState) (endState : TransactionState) (codeHash : Hash32) : Prop :=
  ∃ address, accessedAccount endState address ∧
    ((TransactionState.ofBlock block).getAccount address).codeHash = codeHash

/-- Two block states agree on the accounts and slots that a transaction read or wrote.

A block access list does not name the code of the accessed addresses.

So that agreement is an assumption beyond it. -/
abbrev _root_.EthLib.Execution.State.BlockState.AgreesOnTracker (endState : TransactionState)
    (block other : BlockState) : Prop :=
  BlockState.AgreesOn
    (TransactionState.accessedAccount endState)
    (TransactionState.accessedSlot endState)
    -- The block states also agree on the code under the code hash of each accessed address.
    (TransactionState.accessedCode block endState)
    -- The first block state decides which code hashes count.
    block other

/-- Two block states that agree on a transaction's accesses give agreeing fresh states. -/
theorem AgreesOn.ofTracker {block other : BlockState} {endState : TransactionState}
    (h : BlockState.AgreesOnTracker endState block other) :
    AgreesOn
      (accessedAccount endState)
      (accessedSlot endState)
      (accessedCode block endState)
      (.ofBlock block) (.ofBlock other) :=
  .ofBlock h

/-! ## Satisfiability witness -/

/-- Two distinct block states can agree on every tracker predicate while differing outside them. -/
theorem exists_agreesOnTracker_ne :
    -- Some addresses, slots, a code hash, an end state and two block states exist.
    ∃ (address unread : Address) (key unreadKey : Bytes32) (codeHash : Hash32)
      (endState : TransactionState) (block other : BlockState),
      -- The two block states differ.
      block ≠ other ∧
      -- The transaction read or wrote the account at `address`.
      accessedAccount endState address ∧
      -- It read or wrote the slot `key` of that account.
      accessedSlot endState address key ∧
      -- The code hash is the one, in the first block state, of an address that it read or wrote.
      accessedCode block endState codeHash ∧
      -- The two block states agree on every account, slot and code that the transaction accessed.
      BlockState.AgreesOnTracker endState block other ∧
      -- They differ on the account at `unread`.
      (TransactionState.ofBlock block).getAccount unread ≠
        (TransactionState.ofBlock other).getAccount unread ∧
      -- They differ on the slot `unreadKey` of the account at `address`.
      (TransactionState.ofBlock block).getStorage address unreadKey ≠
        (TransactionState.ofBlock other).getStorage address unreadKey := by
  let address : Address := toAddressMasked 0
  let unread : Address := toAddressMasked 1
  let key : Bytes32 := Vector.replicate 32 0
  let unreadKey : Bytes32 := Vector.replicate 32 1
  let bytes : ByteArray := ⟨#[0x00]⟩
  let codeHash : Hash32 := Cryptography.Hash.Keccak.keccak256 bytes
  let contract : Account := { nonce := 1, balance := 0, codeHash }
  let rich : Account := { EMPTY_ACCOUNT with balance := 1 }
  let baseAccounts : Std.ExtTreeMap Address Account :=
    (∅ : Std.ExtTreeMap Address Account).insert address contract
  let baseCode : Std.ExtTreeMap Hash32 ByteArray :=
    (∅ : Std.ExtTreeMap Hash32 ByteArray).insert codeHash bytes
  let otherSlots : Std.ExtTreeMap Bytes32 U256 :=
    (∅ : Std.ExtTreeMap Bytes32 U256).insert unreadKey 1
  let block : BlockState := ⟨⟨baseAccounts, ∅, baseCode⟩, ∅, ∅, ∅, ∅⟩
  let other : BlockState :=
    ⟨⟨baseAccounts.insert unread rich,
      (∅ : StorageMap).insert address otherSlots, baseCode⟩, ∅, ∅, ∅, ∅⟩
  let endState : TransactionState :=
    ((TransactionState.ofBlock block).recordAccountRead address).recordStorageRead address key
  have hne_unread_addr : unread ≠ address := by decide
  have hne_key : unreadKey ≠ key := by decide
  have hacc_eq : ∀ a, accessedAccount endState a ↔ a = address := by
    intro a
    simp only [accessedAccount, endState, TransactionState.ofBlock, recordAccountRead,
      recordStorageRead, Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.not_mem_empty,
      Std.ExtTreeMap.not_mem_empty, Std.compare_eq_iff_eq, or_false]
    exact ⟨Eq.symm, Eq.symm⟩
  have hget_addr_block : (TransactionState.ofBlock block).getAccount address = contract := by
    simp [block, baseAccounts, TransactionState.ofBlock, getAccount, getAccountOptional,
      State.getAccountOptional]
  have hslot_eq : ∀ a k, accessedSlot endState a k ↔ a = address ∧ k = key := by
    intro a k
    simp only [accessedSlot, endState, TransactionState.ofBlock, recordAccountRead,
      recordStorageRead, StorageMap.slot, Std.ExtTreeMap.getElem?_empty, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, or_false]
    by_cases ha : a = address
    · subst ha
      simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert_self,
        Std.ExtTreeMap.getElem?_empty, Option.getD_some, Option.getD_none,
        Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.not_mem_empty, Std.compare_eq_iff_eq,
        or_false, true_and]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp [Std.ExtTreeMap.getD_eq_getD_getElem?, Ne.symm ha, ha]
  have hagree : BlockState.AgreesOnTracker endState block other := by
    refine ⟨fun a ha => ?_, fun a k hs => ?_, fun h hc => ?_⟩
    · rw [(hacc_eq a).mp ha]
      simp only [block, other, baseAccounts, TransactionState.ofBlock, getAccountOptional,
        State.getAccountOptional, Std.ExtTreeMap.getElem?_empty,
        Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
      simp [hne_unread_addr]
    · obtain ⟨rfl, rfl⟩ := (hslot_eq a k).mp hs
      simp [block, other, otherSlots, TransactionState.ofBlock, getStorage, State.getStorage,
        StorageMap.slot, Option.bind_none, Std.ExtTreeSet.not_mem_empty, hne_key]
    · obtain ⟨a, ha, rfl⟩ := hc
      rw [(hacc_eq a).mp ha, hget_addr_block]
      by_cases hempty : contract.codeHash = EMPTY_CODE_HASH
      · simp [getCode, hempty]
      · simp [block, other, baseCode, contract, TransactionState.ofBlock, getCode, State.getCode,
          hempty]
  have hdiff_acc : (TransactionState.ofBlock block).getAccount unread ≠
      (TransactionState.ofBlock other).getAccount unread := by
    intro heq
    have hbal := congrArg Account.balance heq
    simp [block, other, baseAccounts, rich, TransactionState.ofBlock, getAccount,
      getAccountOptional, State.getAccountOptional, EMPTY_ACCOUNT, Ne.symm hne_unread_addr] at hbal
  have hdiff_slot : (TransactionState.ofBlock block).getStorage address unreadKey ≠
      (TransactionState.ofBlock other).getStorage address unreadKey := by
    intro heq
    simp [block, other, otherSlots, TransactionState.ofBlock, getStorage, State.getStorage,
      StorageMap.slot, Option.bind_none, Std.ExtTreeSet.not_mem_empty] at heq
  refine ⟨address, unread, key, unreadKey, codeHash, endState, block, other,
    fun hblk => hdiff_acc (by rw [hblk]),
    (hacc_eq address).mpr rfl,
    (hslot_eq address key).mpr ⟨rfl, rfl⟩,
    ⟨address, (hacc_eq address).mpr rfl, hget_addr_block ▸ rfl⟩,
    hagree, hdiff_acc, hdiff_slot⟩

end TransactionState

end EthLib.Execution.State
