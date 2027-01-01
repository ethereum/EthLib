module

public import EthLib.Execution.Blocks.ApplyAccessList
public import EthLib.Execution.Proofs.Blocks.BodyFollow
public import EthLib.Execution.Proofs.Blocks.Codes
public import EthLib.Execution.Proofs.Blocks.EmptyStorage
public import EthLib.Execution.Proofs.State.Agreement
import EthLib.Base.Proofs.ExtTreeMap
import EthLib.Execution.Proofs.State.Root

/-!
# Proofs: a block access list applied to a state

From Glamsterdam, a part of the state before a block and its list give that part after the block.

From the whole state before the block, the list gives the state root of the header.

The header holds only the hash of the list, so the other case is a Keccak-256 collision.

Premises: those of the rebuild, no empty account and, for a part, no storage without an account.

Sources: [EIP-7928][eip7928] for the list, and [EIP-8189][eip8189] for snap/2.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions (EmptyAccountsHoldNoStorage HasCodes Transaction)
open EthLib.Serialization.Rlp

/-! ## One entry -/

/-- The value of a field after its changes, read from the last one. -/
private theorem valueAfter_eq {α β : Type} (changes : List α) (value : α → β) (before : β) :
    valueAfter changes value before = (changes.getLast?.map value).getD before := by
  unfold valueAfter
  cases changes.getLast? <;> rfl

/-- An entry writes the account at its address, or deletes it when the changes leave it empty.

It keeps the account at each other address. -/
theorem getAccountOptional_applyAccountChanges (state : State) (changes : AccountChanges)
    (address : Address) :
    -- The account at an address after the entry is as below.
    (applyAccountChanges state changes).getAccountOptional address =
      if changes.address = address then
        -- At the address of the entry, there is none when the changes leave the account empty.
        if changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT) =
          EMPTY_ACCOUNT then none
        -- Else it is the account after the changes, from the empty account when there was none.
        else some (changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT))
      -- At another address, it is the account before, or none.
      else state.getAccountOptional address := by
  rw [applyAccountChanges, BlockState.getAccountOptional_applyChanges]
  by_cases here : changes.address = address
  · subst here
    simp [TransactionState.getAccountOptional, TransactionState.ofBlock]
  · simp [TransactionState.getAccountOptional, TransactionState.ofBlock, here]

/-- An entry with distinct slots writes each of its keys once, with the last word of its slot. -/
private theorem lookup_wordsAfter {changes : AccountChanges}
    (slots : (changes.storageChanges.map (·.slot)).Nodup) (key : Bytes32) :
    (changes.wordsAfter.map (·.1)).Nodup ∧
      changes.wordsAfter.lookup key =
        ((changes.storageChanges.find? (·.slot = U256.fromBeBytes key)).bind
          (·.changes.getLast?)).map (·.value) := by
  unfold AccountChanges.wordsAfter
  generalize changes.storageChanges = written at slots ⊢
  induction written with
  | nil => simp
  | cons first rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at slots
    obtain ⟨distinct, found⟩ := ih slots.2
    rw [List.filterMap_cons, List.find?_cons]
    cases last : first.changes.getLast? with
    | none =>
      -- A slot with no change writes no key, and no other entry of the slot follows.
      refine ⟨by simpa [last] using distinct, ?_⟩
      by_cases here : first.slot = U256.fromBeBytes key
      · have absent : rest.find? (·.slot = U256.fromBeBytes key) = none :=
          List.find?_eq_none.mpr fun other member => by simpa [← here] using slots.1 other member
        simpa [here, last, absent] using found
      · simpa [here, last] using found
    | some change =>
      refine ⟨?_, ?_⟩
      · simp only [Option.map_some, List.map_cons, List.nodup_cons]
        -- Two slots with the same 32 bytes are the same slot.
        refine ⟨fun member => ?_, distinct⟩
        obtain ⟨⟨_, _⟩, listed, rfl⟩ := List.mem_map.mp member
        obtain ⟨other, member, same⟩ := List.mem_filterMap.mp listed
        obtain ⟨_, -, same⟩ := Option.map_eq_some_iff.mp same
        exact slots.1 other member (U256.toBeBytes_inj (congrArg Prod.fst same))
      · by_cases here : first.slot = U256.fromBeBytes key
        · simp [here, last, U256.toBeBytes_fromBeBytes]
        · have ne : key ≠ first.slot.toBeBytes := fun same => here (by
            rw [same, U256.fromBeBytes_toBeBytes])
          simpa [here, List.lookup_cons, beq_false_of_ne ne] using found

/-- An entry with distinct slots gives each slot that it writes its last word.

It keeps every other word, but an entry that deletes its account leaves no word there. -/
theorem getStorage_applyAccountChanges (state : State) {changes : AccountChanges}
    -- The entry writes each slot at most once.
    (slots : (changes.storageChanges.map (·.slot)).Nodup) (address : Address) (key : Bytes32) :
    -- The word at a key after the entry is as below.
    (applyAccountChanges state changes).getStorage address key =
      if changes.address = address then
        -- At the address of the entry, it is 0 when the changes leave the account empty.
        if changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT) =
          EMPTY_ACCOUNT then 0
        -- Else it is the last word of its slot, or the word before.
        else (((changes.storageChanges.find? (·.slot = U256.fromBeBytes key)).bind
          (·.changes.getLast?)).map (·.value)).getD (state.getStorage address key)
      -- At another address, it is the word before.
      else state.getStorage address key := by
  obtain ⟨distinct, found⟩ := lookup_wordsAfter slots key
  rw [applyAccountChanges, BlockState.getStorage_applyChanges, ← found,
    ← getElem?_ofList_eq_lookup distinct]
  by_cases empty : changes.accountAfter ((state.getAccountOptional changes.address).getD
    EMPTY_ACCOUNT) = EMPTY_ACCOUNT <;> by_cases here : changes.address = address
  · subst here
    simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot, empty]
  · simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot, empty, here]
  · subst here
    cases written : (Std.ExtTreeMap.ofList changes.wordsAfter compare)[key]? <;>
      simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot, empty, written]
  · simp [TransactionState.getStorage, TransactionState.ofBlock, StorageMap.slot, empty, here]

/-- An entry adds each of its codes under the hash of the code, and keeps the other codes. -/
theorem getCode_applyAccountChanges (state : State) (changes : AccountChanges) (hash : Hash32) :
    (applyAccountChanges state changes).getCode hash =
      if hash = EMPTY_CODE_HASH then .ok .empty
      else match (Std.ExtTreeMap.ofList changes.newCodes compare)[hash]? with
        | some code => .ok code
        | none => state.getCode hash := by
  rw [applyAccountChanges, BlockState.getCode_applyChanges]
  simp only [TransactionState.getCode, TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty]
  rfl

/-- A nonempty hash keys a code of the entry exactly when some code change has code with it. -/
theorem AccountChanges.mem_ofList_newCodes_iff (changes : AccountChanges) {hash : Hash32}
    (nonempty : hash ≠ EMPTY_CODE_HASH) :
    hash ∈ Std.ExtTreeMap.ofList changes.newCodes compare ↔
      ∃ change ∈ changes.codeChanges, keccak256 change.code = hash := by
  rw [Std.ExtTreeMap.mem_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨_, code⟩, listed, rfl⟩
    obtain ⟨change, member, same⟩ := List.mem_filterMap.mp listed
    refine ⟨change, member, ?_⟩
    dsimp only at same
    split at same <;> cases same
    rfl
  · rintro ⟨change, member, same⟩
    exact ⟨(hash, change.code), List.mem_filterMap.mpr
      ⟨change, member, by simp [same, nonempty]⟩, rfl⟩

/-- After an entry, a hash has a code if it had one before, or if the entry holds a code with it. -/
private theorem exists_getCode_applyAccountChanges {state : State} (changes : AccountChanges)
    {hash : Hash32} (held : (∃ code, state.getCode hash = .ok code) ∨
      ∃ change ∈ changes.codeChanges, keccak256 change.code = hash) :
    ∃ code, (applyAccountChanges state changes).getCode hash = .ok code := by
  rw [getCode_applyAccountChanges]
  split
  · exact ⟨_, rfl⟩
  · rename_i nonempty
    split
    · exact ⟨_, rfl⟩
    · rename_i missing
      refine held.resolve_right fun recorded => ?_
      have stored := (changes.mem_ofList_newCodes_iff nonempty).mpr recorded
      rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, missing] at stored
      cases stored

/-! ## A list -/

/-- The first entry of a list with distinct addresses is the only one at its address. -/
private theorem entry?_cons_self {changes : AccountChanges} {rest : BlockAccessList}
    (addresses : ((changes :: rest).map (·.address)).Nodup) :
    BlockAccessList.entry? (changes :: rest) changes.address = some changes ∧
      BlockAccessList.entry? rest changes.address = none := by
  refine ⟨by simp [BlockAccessList.entry?], List.find?_eq_none.mpr fun other member same => ?_⟩
  exact (List.nodup_cons.mp addresses).1 (List.mem_map.mpr ⟨other, member, by simpa using same⟩)

/-- A list with distinct addresses gives each account its last values in the list.

A field with no change keeps its value.

An address with no account reads as the empty account. -/
theorem getD_getAccountOptional_applyAccessList {state : State} {bal : BlockAccessList}
    -- The list names each address at most once.
    (addresses : (bal.map (·.address)).Nodup) (address : Address) :
    -- The account that an address reads after the list is as below.
    ((applyAccessList state bal).getAccountOptional address).getD EMPTY_ACCOUNT =
      -- Its nonce is the last one in the list, or else its nonce before.
      { nonce := bal.nonceAfter address
          ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce
        -- Its balance is the last one in the list, or else its balance before.
        balance := bal.balanceAfter address
          ((state.getAccountOptional address).getD EMPTY_ACCOUNT).balance
        -- Its code hash is that of its last code in the list, or else its code hash before.
        codeHash := bal.codeHashAfter address
          ((state.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash } := by
  unfold applyAccessList
  induction bal generalizing state with
  | nil => rfl
  | cons changes rest ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.mp addresses).2,
      getAccountOptional_applyAccountChanges]
    by_cases here : changes.address = address
    · subst here
      obtain ⟨found, absent⟩ := entry?_cons_self addresses
      -- A deleted account reads as the empty account that the entry left.
      have read : ∀ after : Account,
          (if after = EMPTY_ACCOUNT then none else some after).getD EMPTY_ACCOUNT = after :=
        fun after => by split <;> simp_all
      rw [ite_eq_left rfl, read]
      simp only [BlockAccessList.nonceAfter, BlockAccessList.balanceAfter,
        BlockAccessList.codeHashAfter, absent, found, AccountChanges.accountAfter, valueAfter_eq]
      -- The code hash is left, since its type stands there as the digest of Keccak-256.
      exact congrArg (Account.mk _ _) (valueAfter_eq _ _ _)
    · simp [here, BlockAccessList.nonceAfter, BlockAccessList.balanceAfter,
        BlockAccessList.codeHashAfter, BlockAccessList.entry?]

/-- No list leaves an empty account at an address where the state held no empty account. -/
theorem getAccountOptional_applyAccessList_ne_empty {state : State} (bal : BlockAccessList)
    {address : Address} (noEmpty : state.getAccountOptional address ≠ some EMPTY_ACCOUNT) :
    (applyAccessList state bal).getAccountOptional address ≠ some EMPTY_ACCOUNT := by
  unfold applyAccessList
  induction bal generalizing state with
  | nil => exact noEmpty
  | cons changes rest ih =>
    refine ih ?_
    rw [getAccountOptional_applyAccountChanges]
    split
    · split <;> simp_all
    · exact noEmpty

/-- A list with distinct addresses and slots gives each key its last word in the list.

A key with no change keeps its word, but the list leaves no word at an account that it deletes. -/
theorem getStorage_applyAccessList {state : State} {bal : BlockAccessList}
    -- The list names each address at most once.
    (addresses : (bal.map (·.address)).Nodup)
    -- Each entry writes each slot at most once.
    (slots : ∀ changes ∈ bal, (changes.storageChanges.map (·.slot)).Nodup)
    (address : Address) (key : Bytes32) :
    -- The word at a key after the list is as below.
    (applyAccessList state bal).getStorage address key =
      -- It is 0 when the entry of the address leaves its account empty.
      if (bal.entry? address).map
          (·.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT)) =
        some EMPTY_ACCOUNT then 0
      -- Else it is the last word in the list, or else the word before.
      else bal.storageAfter address key (state.getStorage address key) := by
  unfold applyAccessList
  induction bal generalizing state with
  | nil => simp [BlockAccessList.entry?, BlockAccessList.storageAfter]
  | cons changes rest ih =>
    rw [List.foldl_cons,
      ih (List.nodup_cons.mp addresses).2 fun other member => slots other (.tail _ member),
      getStorage_applyAccountChanges _ (slots changes List.mem_cons_self)]
    by_cases here : changes.address = address
    · subst here
      obtain ⟨found, absent⟩ := entry?_cons_self addresses
      by_cases empty : changes.accountAfter ((state.getAccountOptional changes.address).getD
        EMPTY_ACCOUNT) = EMPTY_ACCOUNT <;>
        simp [BlockAccessList.storageAfter, absent, found, empty]
    · simp [here, BlockAccessList.storageAfter, BlockAccessList.entry?,
        getAccountOptional_applyAccountChanges]

/-- Applying `valueAfter` twice with the same list keeps the value from the first application. -/
private theorem valueAfter_idem {α β : Type} (changes : List α) (value : α → β) (before : β) :
    valueAfter changes value (valueAfter changes value before) =
      valueAfter changes value before := by
  simp only [valueAfter_eq]
  cases changes.getLast? <;> rfl

/-- Applying an entry to an account twice gives the same account as applying it once. -/
private theorem accountAfter_idem (changes : AccountChanges) (before : Account) :
    changes.accountAfter (changes.accountAfter before) = changes.accountAfter before := by
  obtain ⟨nonce, balance, codeHash⟩ := before
  simp only [AccountChanges.accountAfter, valueAfter_idem]
  congr 1
  exact valueAfter_idem _ _ _

/-- A list with distinct addresses gives each address its optional account as below. -/
private theorem getAccountOptional_applyAccessList {state : State} {bal : BlockAccessList}
    -- The list names each address at most once.
    (addresses : (bal.map (·.address)).Nodup) (address : Address) :
    -- An address named by the list takes its updated account, or `none` when left empty.
    (applyAccessList state bal).getAccountOptional address =
      match bal.entry? address with
      | none => state.getAccountOptional address
      | some changes =>
        let after := changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT)
        if after = EMPTY_ACCOUNT then none else some after := by
  unfold applyAccessList
  induction bal generalizing state with
  | nil => simp [BlockAccessList.entry?]
  | cons changes rest ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.mp addresses).2,
      getAccountOptional_applyAccountChanges]
    by_cases here : changes.address = address
    · subst here
      obtain ⟨found, absent⟩ := entry?_cons_self addresses
      simp [absent, found]
    · simp [here, BlockAccessList.entry?]

/-- Applying a list with distinct addresses a second time leaves every account unchanged.

Deleted accounts remain absent. -/
theorem getAccountOptional_applyAccessList_idem {state : State} {bal : BlockAccessList}
    -- The list names each address at most once.
    (addresses : (bal.map (·.address)).Nodup) (address : Address) :
    -- Replaying the list gives the same optional account as applying it once.
    (applyAccessList (applyAccessList state bal) bal).getAccountOptional address =
      (applyAccessList state bal).getAccountOptional address := by
  rw [getAccountOptional_applyAccessList addresses, getAccountOptional_applyAccessList addresses]
  cases found : bal.entry? address with
  | none => rfl
  | some changes =>
    dsimp only
    by_cases empty : changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT) =
        EMPTY_ACCOUNT
    · have same : changes.accountAfter EMPTY_ACCOUNT = EMPTY_ACCOUNT := by
        simpa [empty] using accountAfter_idem changes
          ((state.getAccountOptional address).getD EMPTY_ACCOUNT)
      simp [empty, same]
    · simp [empty, accountAfter_idem]

/-- Applying a list with distinct addresses and slots a second time leaves storage unchanged. -/
theorem getStorage_applyAccessList_idem {state : State} {bal : BlockAccessList}
    -- The list names each address at most once.
    (addresses : (bal.map (·.address)).Nodup)
    -- Each entry writes each slot at most once.
    (slots : ∀ changes ∈ bal, (changes.storageChanges.map (·.slot)).Nodup)
    (address : Address) (key : Bytes32) :
    -- Replaying the list gives the same storage word as applying it once.
    (applyAccessList (applyAccessList state bal) bal).getStorage address key =
      (applyAccessList state bal).getStorage address key := by
  rw [getStorage_applyAccessList addresses slots, getStorage_applyAccessList addresses slots,
    getAccountOptional_applyAccessList addresses]
  cases found : bal.entry? address with
  | none =>
    simp [BlockAccessList.storageAfter, found]
  | some changes =>
    dsimp only
    by_cases empty : changes.accountAfter ((state.getAccountOptional address).getD EMPTY_ACCOUNT) =
        EMPTY_ACCOUNT
    · have same : changes.accountAfter EMPTY_ACCOUNT = EMPTY_ACCOUNT := by
        simpa [empty] using accountAfter_idem changes
          ((state.getAccountOptional address).getD EMPTY_ACCOUNT)
      simp [empty, same]
    · simp only [empty, ↓reduceIte, Option.getD_some, Option.map_some, accountAfter_idem,
        Option.some.injEq, BlockAccessList.storageAfter, found, Option.bind_some]
      cases changes.storageChanges.find? (·.slot = U256.fromBeBytes key) with
      | none => rfl
      | some slotChanges =>
        simp only [Option.bind_some]
        cases slotChanges.changes.getLast? <;> rfl

/-- After any list, the state holds the code of the account at an address.

It needs the state before to hold the code of the account there, if it had one. -/
theorem exists_getCode_applyAccessList {state : State} (bal : BlockAccessList) {address : Address}
    {account : Account}
    -- The state holds the code of the account at the address, if there is one.
    (held : ∀ before, state.getAccountOptional address = some before →
      ∃ code, state.getCode before.codeHash = .ok code)
    -- The address has the account `account` after the list.
    (read : (applyAccessList state bal).getAccountOptional address = some account) :
    -- The state after the list holds the code of that account.
    ∃ code, (applyAccessList state bal).getCode account.codeHash = .ok code := by
  unfold applyAccessList at read ⊢
  induction bal generalizing state with
  | nil => exact held account read
  | cons changes rest ih =>
    refine ih (fun account read => exists_getCode_applyAccountChanges changes ?_) read
    rw [getAccountOptional_applyAccountChanges] at read
    split at read
    · split at read
      · cases read
      · cases read
        simp only [AccountChanges.accountAfter, valueAfter]
        split
        · -- The code hash is that of the last code of the entry.
          rename_i change last
          exact .inr ⟨change, List.mem_of_getLast? last, rfl⟩
        · -- An address with no account has the hash of the empty code, which every state holds.
          cases before : state.getAccountOptional address with
          | none => exact .inl ⟨.empty, by simp [State.getCode, EMPTY_ACCOUNT]⟩
          | some account => exact .inl (held account before)
    · exact .inl (held account read)

/-- After any list, each code read has the hash that it is read under, if that held before. -/
theorem keccak256_eq_of_getCode_applyAccessList {state : State} (bal : BlockAccessList)
    -- Each code read in the state before has its hash.
    (sound : ∀ hash code, state.getCode hash = .ok code → keccak256 code = hash)
    {hash : Hash32} {code : ByteArray}
    -- The state after the list gives `code` under `hash`.
    (read : (applyAccessList state bal).getCode hash = .ok code) :
    -- The Keccak-256 hash of `code` is `hash`.
    keccak256 code = hash := by
  unfold applyAccessList at read
  induction bal generalizing state with
  | nil => exact sound hash code read
  | cons changes rest ih =>
    refine ih (fun hash code read => ?_) read
    rw [getCode_applyAccountChanges] at read
    split at read
    · rename_i empty
      cases read
      exact empty.symm
    · split at read
      · rename_i stored
        cases read
        obtain ⟨change, -, same⟩ := List.mem_filterMap.mp (mem_of_getElem?_ofList stored)
        dsimp only at same
        split at same
        · cases same
        · cases same
          rfl
      · exact sound hash code read

/-! ## A block -/

/-- The encodings of a list and of the list that a block builds are a Keccak-256 collision. -/
def CollidesWithBuilt {fork : Fork} (chain : BlockChain) (block : Block fork Transaction)
    (bal : BlockAccessList) : Prop :=
  ∃ hashes output bytes built,
    -- The hashes `hashes` come from the recent blocks of the chain.
    recentHashes chain.recent = .ok hashes ∧
    -- The body runs on the state of the chain, in the environment of the header.
    applyBody chain.config (blockEnvironment chain.config hashes block.header) block
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } = .ok output ∧
    -- The list encodes to `bytes`.
    Codec.encode bal = .ok bytes ∧
    -- The list that the body built encodes to `built`.
    Codec.encode output.body.accessListBuilder.build = .ok built ∧
    -- The two encodings differ, and Keccak-256 gives them the same hash.
    IsCollision keccak256 (bytes, built)

/-- The list that the block builds is no collision with that list, so the case can fail. -/
theorem not_collidesWithBuilt_build {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {hashes : List Hash32} {output : BlockOutput fork}
    -- The hashes `hashes` come from the recent blocks of the chain.
    (hhashes : recentHashes chain.recent = .ok hashes)
    -- The body runs on the state of the chain and gives `output`.
    (hbody : applyBody chain.config (blockEnvironment chain.config hashes block.header) block
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } = .ok output) :
    -- That list and the list that the body built are no Keccak-256 collision.
    ¬ CollidesWithBuilt chain block output.body.accessListBuilder.build := by
  rintro ⟨hashes', output', bytes, built, hhashes', hbody', hbytes, hbuilt, distinct, -⟩
  rw [hhashes] at hhashes'
  cases hhashes'
  rw [hbody] at hbody'
  cases hbody'
  rw [hbytes] at hbuilt
  cases hbuilt
  exact distinct rfl

/-- Two optional accounts that are not the empty account are equal when they read the same. -/
private theorem eq_of_getD_eq {first second : Option Account}
    (noEmpty : first ≠ some EMPTY_ACCOUNT) (noEmptySecond : second ≠ some EMPTY_ACCOUNT)
    (same : first.getD EMPTY_ACCOUNT = second.getD EMPTY_ACCOUNT) : first = second := by
  cases first <;> cases second <;> simp_all

/-- The list of a builder names each address once, and writes each slot of an address once. -/
private theorem nodup_build (builder : AccessListBuilder) :
    (builder.build.map (·.address)).Nodup ∧
      ∀ changes ∈ builder.build, (changes.storageChanges.map (·.slot)).Nodup := by
  -- A built list passes the checks of EIP-7928, so its addresses and slots are distinct.
  have checked := (acceptsToken_build builder
    (BlockAccessList.itemCount builder.build * BlockAccessList.ITEM_COST)
    ).mpr (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)).symm)
  exact ⟨BlockAccessList.nodup_addresses_of_check checked, fun changes member =>
    BlockAccessList.nodup_slots_of_checkAccount
      (((BlockAccessList.check_eq_ok_iff _ _).mp checked).1 changes member)⟩

/-- Take a list with distinct addresses and slots that rebuilds `post` from `pre` at an address.

Applied to a state with the account of `pre` there, the list gives the account of `post` there.

It turns a word of `pre` into that of `post`, or into 0 when `post` has no account there. -/
private theorem reads_applyAccessList {pre post state : State} {bal : BlockAccessList}
    {address : Address}
    -- The list names each address at most once, and writes each slot of an address at most once.
    (distinct : (bal.map (·.address)).Nodup ∧
      ∀ changes ∈ bal, (changes.storageChanges.map (·.slot)).Nodup)
    -- The state `pre` has no empty account there.
    (noEmpty : pre.getAccountOptional address ≠ some EMPTY_ACCOUNT)
    -- Nor does the state `post`.
    (noEmptyPost : post.getAccountOptional address ≠ some EMPTY_ACCOUNT)
    -- The list rebuilds the balance, the nonce, the code hash and the words there.
    (rebuilt : ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
        bal.balanceAfter address
          ((pre.getAccountOptional address).getD EMPTY_ACCOUNT).balance ∧
      ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
        bal.nonceAfter address
          ((pre.getAccountOptional address).getD EMPTY_ACCOUNT).nonce ∧
      ((post.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash =
        bal.codeHashAfter address
          ((pre.getAccountOptional address).getD EMPTY_ACCOUNT).codeHash ∧
      ∀ key, post.getStorage address key =
        bal.storageAfter address key (pre.getStorage address key))
    -- The state `state` has the account of `pre` there.
    (same : pre.getAccountOptional address = state.getAccountOptional address) :
    -- After the list, it has the account of `post` there.
    post.getAccountOptional address =
        (applyAccessList state bal).getAccountOptional address ∧
      -- Take a key that has the same word in `pre` and in `state`.
      ∀ key, pre.getStorage address key = state.getStorage address key →
        -- After the list, its word is that of `post`.
        post.getStorage address key =
            (applyAccessList state bal).getStorage address key ∨
          -- Else there is no account there, and its word is 0 after the list.
          post.getAccountOptional address = none ∧
            (applyAccessList state bal).getStorage address key = 0 := by
  obtain ⟨balance, nonce, codeHash, words⟩ := rebuilt
  obtain ⟨addresses, slots⟩ := distinct
  have account : post.getAccountOptional address =
      (applyAccessList state bal).getAccountOptional address := by
    refine eq_of_getD_eq noEmptyPost
      (getAccountOptional_applyAccessList_ne_empty _ (same ▸ noEmpty)) ?_
    rw [getD_getAccountOptional_applyAccessList addresses, ← same, ← balance, ← nonce, ← codeHash]
  refine ⟨account, fun key word => ?_⟩
  have read := getStorage_applyAccessList (state := state) addresses slots address key
  rw [← same, ← word, ← words key] at read
  split at read
  · -- The entry leaves the account empty, so `post` has none there.
    rename_i deleted
    obtain ⟨changes, found, empty⟩ := Option.map_eq_some_iff.mp deleted
    have after : (post.getAccountOptional address).getD EMPTY_ACCOUNT =
        changes.accountAfter ((pre.getAccountOptional address).getD EMPTY_ACCOUNT) := by
      rw [account, getD_getAccountOptional_applyAccessList addresses, ← same]
      simp only [BlockAccessList.nonceAfter, BlockAccessList.balanceAfter,
        BlockAccessList.codeHashAfter, found, Option.bind_some, AccountChanges.accountAfter,
        valueAfter_eq]
      -- The code hash is left, since its type stands there as the digest of Keccak-256.
      exact congrArg (Account.mk _ _) (valueAfter_eq _ _ _).symm
    rw [empty] at after
    refine .inr ⟨?_, read⟩
    cases held : post.getAccountOptional address with
    | none => rfl
    | some other => exact absurd (by simpa [held] using after) (held ▸ noEmptyPost)
  · exact .inl read.symm

/-- From Glamsterdam, the list of a block updates the part of the state that a node holds.

That part is any set of addresses, and any slots at those addresses.

After the list, it reads as in the state after the block, or else there is a collision.

The premises are on the whole state before the block, and not on what the node holds elsewhere. -/
theorem agreesOn_applyAccessList_of_stateTransition
    -- The fork, the chain, the block, the seal flag, the state after the block, a state and a list.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post state : State} {bal : BlockAccessList}
    -- The held addresses and the held slots.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- No account in the state before the block is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The list has the hash in the header.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork))
    -- Each held slot is at a held address.
    (owned : ∀ address key, slot address key → account address)
    -- The state `state` agrees with the state before the block on the held part.
    (agrees : state.AgreesOn account slot chain.state) :
    -- Case 1: after the list, `state` agrees with the state after the block on the same part.
    (applyAccessList state bal).AgreesOn account slot post ∨
      -- Case 2: the list and the one that the block built are a Keccak-256 collision.
      CollidesWithBuilt chain block bal := by
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hFork
  obtain ⟨hashes, output, hhashes, hbody, hhash, rebuilt⟩ :=
    stateTransition_rebuild_of_wipeAllowed hFork hcode hdelegations hwipes h
  rcases BlockAccessList.hash_binding hbal hhash with rfl | ⟨bytes, built, hbytes, hbuilt, hcollide⟩
  · have reads := fun address held => reads_applyAccessList (nodup_build _) (noEmpty address)
      (stateTransition_noEmptyAccount paris noEmpty h address) (rebuilt address)
      (agrees.account address held)
    refine .inl ⟨fun address held => (reads address held).1, fun address key held => ?_⟩
    refine ((reads address (owned address key held)).2 key (agrees.slot address key held)).elim id
      fun ⟨absent, word⟩ => ?_
    -- The block leaves no word at an address without an account, so the word is 0 there too.
    obtain ⟨-, -, _, _, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
    rw [BlockState.getAccountOptional_applyChanges] at absent
    rw [word, BlockState.getStorage_applyChanges]
    exact emptyAccountsHoldNoStorage_applyBody paris noStorage hbody address
      (by simp [TransactionState.EmptyAt, TransactionState.getAccount, absent, EMPTY_ACCOUNT]) key
  · exact .inr ⟨hashes, output, bytes, built, hhashes, hbody, hbytes, hbuilt, hcollide⟩

/-- From Glamsterdam, the list of a block gives the state root of its header, or else a collision.

It applies to the whole state before the block, and no transaction runs.

The premises are those of the rebuild from that list, and no empty account before the block. -/
theorem stateRoot_applyAccessList_of_stateTransition
    -- The fork, the chain, the block, the seal flag, the state after the block and a list.
    {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {bal : BlockAccessList}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- No account in the state before the block is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- Each code read in that state has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the body wipes had a nonce or code, or no storage, before it.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The list has the hash in the header.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork)) :
    -- Case 1: after the list, the state before the block has the state root in the header.
    stateRoot keccak256 (applyAccessList chain.state bal) = .ok block.header.stateRoot ∨
      -- Case 2: the list and the one that the block built are a Keccak-256 collision.
      CollidesWithBuilt chain block bal := by
  obtain ⟨hashes, output, hhashes, hbody, hhash, rebuilt⟩ :=
    stateTransition_rebuild_of_wipeAllowed hFork hcode hdelegations hwipes h
  rcases BlockAccessList.hash_binding hbal hhash with rfl | ⟨bytes, built, hbytes, hbuilt, hcollide⟩
  · have reads := fun address => reads_applyAccessList (nodup_build _) (noEmpty address)
      (stateTransition_noEmptyAccount (Nat.le_trans (by decide) hFork) noEmpty h address)
      (rebuilt address) rfl
    -- The transition checked the root of the state after the block against the header.
    refine .inl ((stateRoot_congr keccak256 (fun address => (reads address).1)
      fun address held key => ?_).symm.trans (of_stateTransition h).2)
    rw [getD_storage, getD_storage]
    -- The root reads only words at an address with an account, which the list does not delete.
    refine ((reads address).2 key rfl).resolve_right fun deleted => ?_
    simpa [show post.accounts[address]? = none from deleted.1] using
      Std.ExtTreeMap.mem_iff_isSome_getElem?.mp held
  · exact .inr ⟨hashes, output, bytes, built, hhashes, hbody, hbytes, hbuilt, hcollide⟩

/-! ## The transactions of a block

From Dencun, the changes of a list up to the last transaction give the state after them. -/

/-- The part of a built list up to a position names each address and each of its slots once too. -/
private theorem nodup_build_upTo (builder : AccessListBuilder) (j : BlockAccessIndex) :
    ((builder.build.upTo j).map (·.address)).Nodup ∧
      ∀ changes ∈ builder.build.upTo j, (changes.storageChanges.map (·.slot)).Nodup := by
  refine ⟨by simpa [BlockAccessList.upTo, Function.comp_def] using (nodup_build builder).1,
    fun changes member => ?_⟩
  obtain ⟨entry, listed, rfl⟩ := List.mem_map.mp member
  simpa [Function.comp_def] using (nodup_build builder).2 entry listed

/-- A block state and a state hold two codes under one hash, which are a Keccak-256 collision. -/
def CodesCollide (block : BlockState) (state : State) : Prop :=
  ∃ codeHash first second,
    -- The block state holds `first` under the code hash.
    (TransactionState.ofBlock block).getCode codeHash = .ok first ∧
    -- The state holds `second` under it.
    state.getCode codeHash = .ok second ∧
    -- The two codes differ, and Keccak-256 gives them the same hash.
    IsCollision keccak256 (first, second)

/-- From Dencun, a list with the changes of some transactions gives the state after them.

The transactions run in order, after the system calls at the start of a block.

The only other case is a Keccak-256 collision of two codes. -/
theorem readsAlike_applyAccessList_of_applyTransactions
    -- The fork, the environment, the state before the block, the parent hash and the transactions.
    {fork : Fork} {env : BlockEnvironment fork} {pre : State} {parentHash : Hash32}
    {transactions : List Transaction}
    -- The body after the system calls, the output of the transactions, and a builder.
    {started : BodyState} {output : BodyOutput fork} {last : AccessListBuilder}
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Assumed of the state before, as on mainnet: no account is empty.
    (noEmpty : pre.NoEmptyAccount)
    -- Assumed of it too: no empty or absent account holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed of it too: it holds the code of each account.
    (available : pre.HasCodes)
    -- Assumed of it too: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed of it too: no account with nonce 0 has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- There are fewer than 2^32 transactions, so each position fits in 32 bits.
    (hlength : transactions.length < 2 ^ 32)
    -- The system calls at the start run on that state, and give `started`.
    (hstart : startSystemCalls env parentHash
      (.init { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started)
    -- The transactions run in order, and give `output`.
    (h : applyTransactions env started transactions = .ok output)
    -- Each account whose storage they wipe had a nonzero nonce or code, or no storage, in `pre`.
    --
    -- At any other account, the list does not show that the storage is gone.
    (hwipes : ∀ address ∈ output.block.storageClears, WipeAllowed pre address)
    -- The builder `last` holds the changes that they record.
    (same : last.SameChangesThrough (UInt32.ofNat transactions.length)
      output.body.accessListBuilder) :
    -- Case 1: the block state reads as the list gives it.
    output.block.ReadsAlike
        { preState := applyAccessList pre (last.build.upTo (UInt32.ofNat transactions.length))
          accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ } ∨
      -- Case 2: two codes are a Keccak-256 collision.
      CodesCollide output.block
        (applyAccessList pre (last.build.upTo (UInt32.ofNat transactions.length))) := by
  refine Classical.or_iff_not_imp_right.mpr fun noCollision => ?_
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hfork
  have ready := RebuildReady.start hcode hdelegations
  -- The builder follows the block through the system calls and the transactions.
  have keeps := keepsFollowable_rebuildReady hfork pre env
  obtain ⟨startReady, -, startTracks, startIndex⟩ :=
    startSystemCalls_tracks (base := ⟨pre, ∅, ∅, ∅, ∅⟩) keeps ready hstart
  obtain ⟨after, later, tracks, index⟩ := applyTransactions_tracks (base := ⟨pre, ∅, ∅, ∅, ∅⟩)
    keeps transactions 0 ⟨started, .zero, 0, [], [], []⟩ output startReady
    (by rw [startIndex]; exact Nat.le_refl _) (by omega) h
  have follows := tracks hwipes
    (startTracks (WipesIn.of_clearsLe hwipes later) (AccessListBuilder.Tracks.init _))
  have hindex : output.body.accessListBuilder.blockAccessIndex ≤
      UInt32.ofNat transactions.length := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hlength]
    omega
  -- The calls keep the other properties that are assumed of the state before.
  have noEmptyAfter : output.block.applyChanges.NoEmptyAccount := fun address empty => by
    have adds := bodyInvariant_addsNoEmptyAccount paris (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩)
    rw [BlockState.getAccountOptional_applyChanges] at empty
    have held := adds.applyTransactions (adds.startSystemCalls (.refl _) hstart) h address empty
    rw [← BlockState.getAccountOptional_applyChanges, BlockState.applyChanges_ofPreState] at held
    exact noEmpty address held
  have noStorageAfter : EmptyAccountsHoldNoStorage output.block :=
    emptyAccountsHoldNoStorage_applyTransactions paris
      ((bodyInvariant_emptyAccountsHoldNoStorage paris).startSystemCalls noStorage hstart) h
  have availableAfter : HasCodes (.ofBlock output.block) := bodyInvariant_hasCodes.applyTransactions
    (bodyInvariant_hasCodes.startSystemCalls
      ((State.hasCodes_ofState_iff pre).mpr available) hstart) h
  -- So the list turns the accounts and words of `pre` into those of the block state.
  have reads := fun address => reads_applyAccessList (pre := pre) (state := pre)
    (post := output.block.applyChanges)
    (nodup_build_upTo last (UInt32.ofNat transactions.length)) (noEmpty address)
    (noEmptyAfter address) (by
      rw [BlockState.getAccountOptional_applyChanges]
      refine ⟨follows.balance_build_upTo hindex same address,
        follows.nonce_build_upTo hindex same address,
        follows.codeHash_build_upTo hindex same address, fun key => ?_⟩
      rw [BlockState.getStorage_applyChanges]
      exact follows.storage_build_upTo hindex same address key) rfl
  refine ⟨fun address _ => ?_, fun address key _ => ?_, ?_⟩
  · rw [← BlockState.getAccountOptional_applyChanges, BlockState.applyChanges_ofPreState,
      ← BlockState.getAccountOptional_applyChanges, (reads address).1]
  · rw [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState,
      ← BlockState.getStorage_applyChanges]
    refine ((reads address).2 key rfl).elim Eq.symm fun ⟨absent, word⟩ => ?_
    -- The transactions leave no word at an address without an account, so the word is 0 there too.
    rw [BlockState.getAccountOptional_applyChanges] at absent
    rw [word, BlockState.getStorage_applyChanges]
    exact (noStorageAfter address
      (by simp [TransactionState.EmptyAt, TransactionState.getAccount, absent, EMPTY_ACCOUNT])
      key).symm
  · rintro _ ⟨address, rfl⟩
    obtain ⟨first, held⟩ := availableAfter address
    obtain ⟨second, claimed⟩ : ∃ code,
        (applyAccessList pre (last.build.upTo (UInt32.ofNat transactions.length))).getCode
          ((TransactionState.ofBlock output.block).getAccount address).codeHash = .ok code := by
      rw [TransactionState.getAccount, ← BlockState.getAccountOptional_applyChanges,
        (reads address).1]
      cases read : (applyAccessList pre
          (last.build.upTo (UInt32.ofNat transactions.length))).getAccountOptional address with
      | none => exact ⟨.empty, by simp [State.getCode, EMPTY_ACCOUNT]⟩
      | some account => exact exists_getCode_applyAccessList _ (available address) read
    rw [held, ← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState, claimed]
    -- Both codes have the code hash of the account, so they are equal or collide.
    refine congrArg Except.ok (Classical.byContradiction fun distinct => noCollision
      ⟨_, first, second, held, claimed, Ne.symm distinct, (after.code _ _ held).trans
        (keccak256_eq_of_getCode_applyAccessList _ (fun codeHash code read => ?_) claimed).symm⟩)
    exact ready.code codeHash code (by
      rwa [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState])

end EthLib.Execution.Blocks
