module

public import EthLib.Execution.Network.SnapSync
public import EthLib.Execution.Proofs.Blocks.ApplyAccessList
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.State.Root

/-!
# Proofs: what a node on snap/2 downloads is right at its last pivot

EthLib chooses to apply each entry of a list, even at an account that the node lacks.

Each field there is then right or unset, so a later download only has to add.

The node must write the account of a slot before the slot, or with it.

Without that, an entry can delete the slots that the node holds at an account that it lacks.

Sources: Synchronization Algorithm of [EIP-8189][eip8189] and of [snap][snap].

[eip8189]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md#synchronization-algorithm
[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-! ## One download -/

/-- After a download, an address has the account of the part, or the one that the node held. -/
theorem getAccountOptional_writePart (state part : State) (address : Address) :
    (writePart state part).getAccountOptional address =
      (part.getAccountOptional address).or (state.getAccountOptional address) := by
  rw [writePart, BlockState.getAccountOptional_applyChanges]
  simp only [TransactionState.getAccountOptional, TransactionState.ofBlock,
    State.getAccountOptional, Std.ExtTreeMap.getElem?_empty, Std.ExtTreeMap.getElem?_map]
  cases part.accounts[address]? <;> rfl

/-- After a download, a slot has the word of the part, or the one that the node held. -/
theorem getStorage_writePart (state part : State) (address : Address) (key : Bytes32) :
    (writePart state part).getStorage address key =
      (StorageMap.slot part.storage address key).getD (state.getStorage address key) := by
  rw [writePart, BlockState.getStorage_applyChanges]
  simp only [TransactionState.getStorage, TransactionState.ofBlock]
  cases StorageMap.slot part.storage address key <;> simp [StorageMap.slot, State.getStorage]

/-- After a download, a hash has the code of the part, or the one that the node held. -/
theorem getCode_writePart (state part : State) (hash : Hash32) :
    (writePart state part).getCode hash =
      if hash = EMPTY_CODE_HASH then .ok .empty
      else match part.code[hash]? with
        | some code => .ok code
        | none => state.getCode hash := by
  rw [writePart, BlockState.getCode_applyChanges]
  simp only [TransactionState.getCode, TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty]
  rfl

/-- A word that a node stores after a download comes from the part, or the node stored it before. -/
private theorem slot_writePart {state part : State} {address : Address} {key : Bytes32}
    {word : U256} (held : StorageMap.slot (writePart state part).storage address key = some word) :
    StorageMap.slot part.storage address key = some word ∨
      StorageMap.slot state.storage address key = some word := by
  simp only [writePart, BlockState.applyChanges, StorageMap.slot] at held ⊢
  rw [getElem?_foldl_of_step (F := fun _ slots old =>
    let merged := BlockState.applySlots (old.getD ∅) slots
    if merged.isEmpty then none else some merged)] at held
  · simp only [getElem?_foldl_erase, Std.ExtTreeSet.not_mem_empty, ↓reduceIte] at held
    cases new : part.storage[address]? with
    | none => exact .inr (by simpa [new] using held)
    | some slots =>
      have merged : (BlockState.applySlots (state.storage[address]?.getD ∅) slots)[key]? =
          some word := by
        simp only [new] at held
        split at held
        · cases held
        · exact held
      rw [BlockState.getElem?_applySlots] at merged
      cases written : slots[key]? with
      | some value =>
        by_cases zero : value = 0 <;> simp [written, zero] at merged
        exact .inl (by simp [written, merged])
      | none =>
        refine .inr ?_
        cases old : state.storage[address]? <;> simp_all
  · intro acc k v k'
    by_cases hk : k = k' <;> split <;> simp_all [Std.ExtTreeMap.getElem?_erase,
      Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?]

/-- Two parts of one state, written one over the other, are a part of it on both sets.

So a node can take in several answers at one block. -/
theorem partOf_writePart {part other whole : State} {account more : Address → Prop}
    {slot moreSlots : Address → Bytes32 → Prop} (first : part.PartOf account slot whole)
    (second : other.PartOf more moreSlots whole) :
    (writePart part other).PartOf (fun address => account address ∨ more address)
      (fun address key => slot address key ∨ moreSlots address key) whole := by
  refine ⟨fun address found held => ?_, fun address key word held => ?_,
    ⟨fun address asked => ?_, fun address key asked => ?_⟩⟩
  · rw [getAccountOptional_writePart] at held
    cases new : other.getAccountOptional address with
    | some account => exact second.accounts address found (by simpa [new] using held)
    | none => exact first.accounts address found (by simpa [new] using held)
  · exact (slot_writePart held).elim (second.words address key word) (first.words address key word)
  · rw [getAccountOptional_writePart]
    cases new : other.getAccountOptional address with
    | some account => exact second.accounts address account new
    | none =>
      refine asked.elim (first.complete.account address) fun asked => ?_
      -- The state has no account there, so the first part has none.
      have missing := (second.complete.account address asked).trans new
      cases old : part.getAccountOptional address with
      | none => exact missing
      | some account => cases missing.symm.trans (first.accounts address account old)
  · rw [getStorage_writePart]
    cases new : StorageMap.slot other.storage address key with
    | some word => exact second.words address key word new
    | none =>
      refine asked.elim (first.complete.slot address key) fun asked => ?_
      -- The state has the word 0 there, and so has the first part.
      have zero : whole.getStorage address key = 0 :=
        (second.complete.slot address key asked).trans (by simp [State.getStorage, new])
      cases old : StorageMap.slot part.storage address key with
      | none => exact zero.trans (by simp [State.getStorage, old])
      | some word =>
        exact (first.words address key word old).trans (by simp [State.getStorage, old])

/-! ## What the node holds at a block -/

/-- The account at an address, or the empty account. -/
private abbrev read (state : State) (address : Address) : Account :=
  (state.getAccountOptional address).getD EMPTY_ACCOUNT

/-- What a node on snap/2 holds in `state` at a block with the state `pivot`. -/
private structure Synced (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (state pivot : State) : Prop where
  /-- What the node downloaded is as in the state of the block. -/
  agrees : state.AgreesOn account slot pivot
  /-- Each downloaded slot is at a downloaded address. -/
  owned : ∀ address key, slot address key → account address
  /-- Each nonce is right or 0. -/
  nonce : ∀ address, (read state address).nonce = (read pivot address).nonce ∨
    (read state address).nonce = 0
  /-- Each balance is right or 0. -/
  balance : ∀ address, (read state address).balance = (read pivot address).balance ∨
    (read state address).balance = 0
  /-- Each code hash is right or that of the empty code. -/
  codeHash : ∀ address, (read state address).codeHash = (read pivot address).codeHash ∨
    (read state address).codeHash = EMPTY_CODE_HASH
  /-- Each word is right or 0. -/
  word : ∀ address key, state.getStorage address key = pivot.getStorage address key ∨
    state.getStorage address key = 0
  /-- The node holds no empty account. -/
  noEmpty : state.NoEmptyAccount

/-- Where the state of the block has no account, the node holds none. -/
private theorem Synced.absent {state pivot : State} {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} (h : Synced account slot state pivot) {address : Address}
    (missing : pivot.getAccountOptional address = none) :
    state.getAccountOptional address = none := by
  have noEmpty := h.noEmpty address
  have nonce := h.nonce address
  have balance := h.balance address
  have codeHash := h.codeHash address
  simp only [read, missing] at nonce balance codeHash
  cases held : state.getAccountOptional address with
  | none => rfl
  | some found =>
    -- An account whose fields are all unset is the empty one, which the node does not hold.
    rw [held] at noEmpty nonce balance codeHash
    refine absurd (congrArg some ?_) noEmpty
    cases found
    simp_all [EMPTY_ACCOUNT]

/-- The first download gives the node what it holds at its first pivot. -/
private theorem synced_of_partOf {part pivot : State} {account : Address → Prop}
    {slot : Address → Bytes32 → Prop}
    -- The download is a part of the state of the pivot.
    (h : part.PartOf account slot pivot)
    -- No account in that state is empty.
    (noEmpty : pivot.NoEmptyAccount)
    -- Each downloaded slot is at a downloaded address.
    (owned : ∀ address key, slot address key → account address) :
    -- The node holds that part, and each other field is unset.
    Synced account slot part pivot := by
  have reads : ∀ address, read part address = read pivot address ∨
      read part address = EMPTY_ACCOUNT := fun address => by
    cases found : part.getAccountOptional address with
    | none => exact .inr (by simp [read, found])
    | some account => exact .inl (by simp [read, found, h.accounts address account found])
  exact {
    agrees := h.complete
    owned
    nonce := fun address => (reads address).imp (congrArg Account.nonce) (congrArg Account.nonce)
    balance := fun address =>
      (reads address).imp (congrArg Account.balance) (congrArg Account.balance)
    codeHash := fun address =>
      (reads address).imp (congrArg Account.codeHash) (congrArg Account.codeHash)
    word := fun address key => by
      cases found : StorageMap.slot part.storage address key with
      | none => exact .inr (by simp [State.getStorage, found])
      | some word =>
        exact .inl (by simp [State.getStorage, found, ← h.words address key word found])
    noEmpty := fun address empty => noEmpty address (h.accounts address _ empty) }

/-- A download adds its addresses and its slots to those that the node downloaded before. -/
private theorem Synced.writePart {state part pivot : State} {account more : Address → Prop}
    {slot moreSlots : Address → Bytes32 → Prop} (h : Synced account slot state pivot)
    -- The download is a part of the state of the pivot.
    (partOf : part.PartOf more moreSlots pivot)
    -- No account in that state is empty.
    (noEmpty : pivot.NoEmptyAccount)
    -- Each new slot is at an address that the node downloaded before, or downloads now.
    (owned : ∀ address key, moreSlots address key → account address ∨ more address) :
    -- The node holds both parts of the state.
    Synced (fun address => account address ∨ more address)
      (fun address key => slot address key ∨ moreSlots address key) (writePart state part)
      pivot := by
  have reads : ∀ address, read (Network.writePart state part) address = read pivot address ∨
      read (Network.writePart state part) address = read state address := fun address => by
    simp only [read, getAccountOptional_writePart]
    cases found : part.getAccountOptional address with
    | none => exact .inr rfl
    | some account => exact .inl (by rw [partOf.accounts address account found]; rfl)
  refine ⟨⟨fun address asked => ?_, fun address key asked => ?_⟩, fun address key asked => ?_,
    fun address => ?_, fun address => ?_, fun address => ?_, fun address key => ?_,
    fun address => ?_⟩
  · rw [getAccountOptional_writePart]
    cases found : part.getAccountOptional address with
    | some account => exact partOf.accounts address account found
    | none =>
      refine asked.elim (h.agrees.account address) fun new => ?_
      -- The pivot has no account there, so the lists left none, and nothing has to be deleted.
      have missing := (partOf.complete.account address new).trans found
      exact missing.trans (h.absent missing).symm
  · rw [getStorage_writePart]
    cases found : StorageMap.slot part.storage address key with
    | some word => exact partOf.words address key word found
    | none =>
      refine asked.elim (h.agrees.slot address key) fun new => ?_
      -- The word is 0 at the pivot, and the node holds the right word or 0.
      have zero : pivot.getStorage address key = 0 :=
        (partOf.complete.slot address key new).trans (by simp [State.getStorage, found])
      exact zero.trans ((h.word address key).elim (·.trans zero) id).symm
  · exact asked.elim (.inl <| h.owned address key ·) (owned address key)
  · rcases reads address with same | same <;> rw [same]
    exacts [.inl rfl, h.nonce address]
  · rcases reads address with same | same <;> rw [same]
    exacts [.inl rfl, h.balance address]
  · rcases reads address with same | same <;> rw [same]
    exacts [.inl rfl, h.codeHash address]
  · rw [getStorage_writePart]
    cases found : StorageMap.slot part.storage address key with
    | some word => exact .inl (partOf.words address key word found).symm
    | none => exact h.word address key
  · rw [getAccountOptional_writePart]
    cases found : part.getAccountOptional address with
    | some account =>
      exact fun empty => noEmpty address (partOf.accounts address _ (found.trans empty))
    | none => exact h.noEmpty address

/-- A field that a list sets has the same value on any base, and another stays right or unset. -/
private theorem getD_or {α : Type} {last : Option α} {held right unset : α}
    (h : held = right ∨ held = unset) :
    last.getD held = last.getD right ∨ last.getD held = unset := by
  cases last with
  | none => exact h
  | some _ => exact .inl rfl

/-- The list that a block builds brings what the node holds to the state after the block. -/
private theorem Synced.applyAccessList {pre post state : State} (builder : AccessListBuilder)
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    (h : Synced account slot state pre)
    -- After the list, what the node downloaded is as in `post`.
    (agrees : (applyAccessList state builder.build).AgreesOn account slot post)
    -- The list rebuilds the balance, the nonce, the code hash and the words of `post` from `pre`.
    (rebuilt : ∀ address, (read post address).balance =
        builder.build.balanceAfter address (read pre address).balance ∧
      (read post address).nonce = builder.build.nonceAfter address (read pre address).nonce ∧
      (read post address).codeHash =
        builder.build.codeHashAfter address (read pre address).codeHash ∧
      ∀ key, post.getStorage address key =
        builder.build.storageAfter address key (pre.getStorage address key)) :
    -- After the list, the node holds the same part of the state after the block.
    Synced account slot (applyAccessList state builder.build) post := by
  have checked := (acceptsToken_build .glamsterdam builder
    (BlockAccessList.itemCount builder.build * BlockAccessList.ITEM_COST)
    ).mpr (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)).symm)
  have addresses := BlockAccessList.nodup_addresses_of_check checked
  have slots := fun changes member => BlockAccessList.nodup_slots_of_checkAccount
    (((BlockAccessList.check_eq_ok_iff _ _ _).mp checked).1 changes member)
  have reads := getD_getAccountOptional_applyAccessList (state := state) addresses
  refine ⟨agrees, h.owned, fun address => ?_, fun address => ?_, fun address => ?_,
    fun address key => ?_, fun address =>
      getAccountOptional_applyAccessList_ne_empty _ (h.noEmpty address)⟩
  · rw [read, reads, (rebuilt address).2.1]
    exact getD_or (h.nonce address)
  · rw [read, reads, (rebuilt address).1]
    exact getD_or (h.balance address)
  · rw [read, reads, (rebuilt address).2.2.1]
    exact getD_or (h.codeHash address)
  · rw [getStorage_applyAccessList addresses slots, (rebuilt address).2.2.2 key]
    split
    · -- The entry leaves the account empty in `state`, so its words are 0.
      exact .inr rfl
    · exact getD_or (h.word address key)

/-! ## The whole sync -/

/-- From Glamsterdam, each account and each slot that a node downloaded is right at its last pivot.

The parts may come in any order, but the account of a slot must come before the slot, or with it.

A download only adds, so nothing that the lists wrote before has to be deleted.

The only other case is a collision of a list with the one that its block built. -/
theorem agreesOn_snapSync
    -- The first pivot and the last one, the blocks after the first, and what the node takes in.
    {first last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {held : State} {moves : List (BlockAccessList × State)}
    -- The addresses and the slots that the node downloads after `i` blocks.
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo first blocks last)
    -- The next four are assumed of the state of the first pivot, as on mainnet.
    --
    -- No account there is empty.
    (noEmpty : first.state.NoEmptyAccount)
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- The first download is a part of the state of the first pivot.
    (start : held.PartOf (account 0) (slot 0) first.state)
    -- What the node downloads after some more blocks is a part of the state there.
    (parts : ∀ i bal part pivot, moves[i]? = some (bal, part) →
      ChainRunTo first (blocks.take (i + 1)) pivot →
        part.PartOf (account (i + 1)) (slot (i + 1)) pivot.state)
    -- Since EthLib applies each entry, the account of a slot comes before the slot, or with it.
    (owned : ∀ i ≤ blocks.length, ∀ address key, slot i address key →
      ∃ j ≤ i, account j address) :
    -- Case 1: what the node downloaded at some block is as in the state of the last pivot.
    (snapSync held moves).AgreesOn (fun address => ∃ i ≤ blocks.length, account i address)
        (fun address key => ∃ i ≤ blocks.length, slot i address key) last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        (moves.map Prod.fst)[i]? = some bal ∧
        -- The blocks before it lead from the first pivot to `before`.
        ChainRunTo first (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  -- Take what the node holds at a pivot, and the downloads after it.
  have all : ∀ {known : Address → Prop} {knownSlots : Address → Bytes32 → Prop},
      Synced known knownSlots held first.state →
      (∀ i < blocks.length, ∀ address key, slot (i + 1) address key →
        known address ∨ ∃ j ≤ i, account (j + 1) address) →
      (snapSync held moves).AgreesOn
          (fun address => known address ∨ ∃ i < blocks.length, account (i + 1) address)
          (fun address key =>
            knownSlots address key ∨ ∃ i < blocks.length, slot (i + 1) address key)
          last.state ∨
        ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
          (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
          (moves.map Prod.fst)[i]? = some bal ∧ ChainRunTo first (blocks.take i) before ∧
          CollidesWithBuilt before block bal := by
    clear start owned
    induction run generalizing held moves account slot with
    | nil =>
      cases hbals
      exact fun h _ => .inl ⟨fun address asked => h.agrees.account address (by simpa using asked),
        fun address key asked => h.agrees.slot address key (by simpa using asked)⟩
    | cons checkSeal transition tail ih =>
      cases hbals with
      | @cons move _ _ _ listed rest =>
        obtain ⟨bal, part⟩ := move
        obtain ⟨hFork, hbal⟩ := listed
        have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
        have wipes := hwipes 0 _ _ _ rfl (.nil _)
        intro known knownSlots h owned
        obtain ⟨hashes, output, hhashes, hbody, hhash, rebuilt⟩ :=
          stateTransition_rebuild_of_wipeAllowed hFork hcode hdelegations wipes transition
        rcases BlockAccessList.hash_binding hbal hhash with
          rfl | ⟨bytes, built, hbytes, hbuilt, hcollide⟩
        · -- The list is the one that the block built, so the two do not collide.
          have agrees := (agreesOn_applyAccessList_of_stateTransition hFork noEmpty noStorage
            hcode hdelegations wipes transition hbal h.owned h.agrees).resolve_right
            (not_collidesWithBuilt_build hhashes hbody)
          -- The block keeps each premise on the state, so the rest of the run meets them too.
          have noEmptyPost := stateTransition_noEmptyAccount paris noEmpty transition
          have ready := rebuildReady_stateTransition (Nat.le_trans (by decide) hFork)
            (.start hcode hdelegations) transition
          have next := (h.applyAccessList _ agrees rebuilt).writePart
            (parts 0 _ _ _ rfl (.cons checkSeal transition (.nil _))) noEmptyPost
            fun address key asked =>
              (owned 0 (Nat.zero_lt_succ _) address key asked).imp_right
                fun ⟨j, le, found⟩ => Nat.le_zero.mp le ▸ found
          refine (ih (account := fun i => account (i + 1)) (slot := fun i => slot (i + 1))
            noEmptyPost (emptyAccountsHoldNoStorage_stateTransition paris noStorage transition)
            ready.code ready.delegations rest (fun i fork block before found first =>
              hwipes (i + 1) fork block before found (.cons checkSeal transition first))
            (fun i bal part pivot found first =>
              parts (i + 1) bal part pivot found (.cons checkSeal transition first)) next
            fun i inside address key asked => ?_).imp (fun agrees => ?_) ?_
          · rcases owned (i + 1) (Nat.succ_lt_succ inside) address key asked with
              old | ⟨_ | j, le, found⟩
            · exact .inl (.inl old)
            · exact .inl (.inr found)
            · exact .inr ⟨j, Nat.le_of_succ_le_succ le, found⟩
          · simp only [List.length_cons, Nat.exists_lt_succ_left, ← or_assoc]
            exact agrees
          · rintro ⟨i, _, _, _, _, found, given, first, collided⟩
            exact ⟨i + 1, _, _, _, _, found, given, .cons checkSeal transition first, collided⟩
        · exact .inr ⟨0, _, _, _, _, rfl, rfl, .nil _, hashes, output, bytes, built, hhashes,
            hbody, hbytes, hbuilt, hcollide⟩
  refine (all (synced_of_partOf start noEmpty fun address key asked => ?_)
    fun i inside address key asked => ?_).imp_left fun agrees => ?_
  · obtain ⟨j, le, found⟩ := owned 0 (Nat.zero_le _) address key asked
    exact Nat.le_zero.mp le ▸ found
  · rcases owned (i + 1) inside address key asked with ⟨_ | j, le, found⟩
    · exact .inl found
    · exact .inr ⟨j, Nat.le_of_succ_le_succ le, found⟩
  · simpa only [← Nat.lt_succ_iff, Nat.exists_lt_succ_left] using agrees

/-! ## Which code hashes the node still needs -/

/-- The first part, a later part or a block access list has code under this hash.

It matters only away from the hash of empty code, which every state reads without an entry.

Each [code change][code] supplies its bytes, even if the same account changes code again.

[code]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7928.md#code -/
def CodeSupplied (held : State) (moves : List (BlockAccessList × State)) (hash : Hash32) : Prop :=
  hash ∈ held.code ∨ ∃ move ∈ moves,
    (∃ entry ∈ move.1, ∃ change ∈ entry.codeChanges, keccak256 change.code = hash) ∨
    hash ∈ move.2.code

/-- Writing a map adds its keys to those at which a read succeeds. -/
private theorem exists_getCode_of_writes
    -- A state before and after a write, and the map of codes it writes.
    {state after : State} {hash : Hash32} {writes : Std.ExtTreeMap Hash32 ByteArray}
    -- Only a nonempty hash needs an entry.
    (nonempty : hash ≠ EMPTY_CODE_HASH)
    -- The node looks in the writes before it reads the earlier state.
    (read : after.getCode hash = if hash = EMPTY_CODE_HASH then .ok .empty
      else match writes[hash]? with
        | some code => .ok code
        | none => state.getCode hash) :
    -- A code is available exactly when the state already held one or the map adds one.
    (∃ code, after.getCode hash = .ok code) ↔
    (∃ code, state.getCode hash = .ok code) ∨ hash ∈ writes := by
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?]
  simp only [read, ite_eq_right nonempty]
  cases writes[hash]? <;> simp

/-- A list adds exactly the nonempty hashes of all the codes it records. -/
private theorem exists_getCode_applyAccessList_iff (state : State) (bal : BlockAccessList)
    {hash : Hash32} (nonempty : hash ≠ EMPTY_CODE_HASH) :
    (∃ code, (applyAccessList state bal).getCode hash = .ok code) ↔
    (∃ code, state.getCode hash = .ok code) ∨
    ∃ entry ∈ bal, ∃ change ∈ entry.codeChanges, keccak256 change.code = hash := by
  induction bal generalizing state with
  | nil => simp [applyAccessList]
  | cons entry rest ih =>
    rw [show applyAccessList state (entry :: rest) =
      applyAccessList (applyAccountChanges state entry) rest from rfl, ih]
    rw [exists_getCode_of_writes nonempty (getCode_applyAccountChanges state entry hash),
      entry.mem_ofList_newCodes_iff nonempty]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- Away from the hash of empty code, a state has an entry exactly when a read there succeeds. -/
private theorem mem_code_iff (state : State) {hash : Hash32} (nonempty : hash ≠ EMPTY_CODE_HASH) :
    hash ∈ state.code ↔ ∃ code, state.getCode hash = .ok code := by
  simp only [Std.ExtTreeMap.mem_iff_isSome_getElem?, State.getCode, ite_eq_right nonempty]
  cases state.code[hash]? <;> simp

/-- A read at a nonempty hash succeeds after sync exactly when some write supplied it. -/
theorem exists_getCode_snapSync_iff (held : State) (moves : List (BlockAccessList × State))
    {hash : Hash32} (nonempty : hash ≠ EMPTY_CODE_HASH) :
    (∃ code, (snapSync held moves).getCode hash = .ok code) ↔ CodeSupplied held moves hash := by
  induction moves generalizing held with
  | nil =>
    simpa [snapSync, CodeSupplied] using (mem_code_iff held nonempty).symm
  | cons move rest ih =>
    -- Each move writes the list first, then the part downloaded at the new pivot.
    rw [show snapSync held (move :: rest) =
      snapSync (writePart (applyAccessList held move.1) move.2) rest from rfl]
    rw [ih, CodeSupplied, mem_code_iff _ nonempty]
    rw [exists_getCode_of_writes nonempty (getCode_writePart _ _ _),
      exists_getCode_applyAccessList_iff _ _ nonempty, ← mem_code_iff _ nonempty]
    simp only [CodeSupplied, List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- The node holds every code after sync exactly when writes supplied the right hashes.

Each nonempty code hash of an account that remains after the last move needs a write. -/
theorem hasCodes_snapSync_iff (held : State) (moves : List (BlockAccessList × State)) :
    (snapSync held moves).HasCodes ↔
    ∀ address account, (snapSync held moves).getAccountOptional address = some account →
      account.codeHash ≠ EMPTY_CODE_HASH → CodeSupplied held moves account.codeHash := by
  constructor
  · intro available address account found nonempty
    exact (exists_getCode_snapSync_iff held moves nonempty).mp (available address account found)
  · intro supplied address account found
    by_cases empty : account.codeHash = EMPTY_CODE_HASH
    · exact ⟨.empty, by simp [State.getCode, empty]⟩
    exact (exists_getCode_snapSync_iff held moves empty).mpr (supplied address account found empty)

/-- Every code read after sync has its hash if every code read at the start and in each part does.

This holds even for code that no final account uses. -/
theorem keccak256_eq_of_getCode_snapSync {held : State} {moves : List (BlockAccessList × State)}
    -- Each code read in the state the node starts with has its hash.
    (start : ∀ hash code, held.getCode hash = .ok code → keccak256 code = hash)
    -- Each code read in a part downloaded at a later pivot has its hash.
    (parts : ∀ move ∈ moves, ∀ hash code, move.2.getCode hash = .ok code →
      keccak256 code = hash)
    -- A read succeeds in the state after all the moves.
    {hash : Hash32} {code : ByteArray} (read : (snapSync held moves).getCode hash = .ok code) :
    -- The bytes hash to the key of the read.
    keccak256 code = hash := by
  induction moves generalizing held with
  | nil => exact start hash code read
  | cons move rest ih =>
    refine ih (fun h c lookup => ?_) (fun next member => parts next (.tail _ member)) read
    -- A move reads the part first, then the state after the list.
    rw [getCode_writePart] at lookup
    split at lookup
    · rename_i empty
      cases lookup
      exact empty.symm
    · rename_i nonempty
      split at lookup
      · rename_i stored
        apply parts move (.head _) h c
        simpa only [State.getCode, ite_eq_right nonempty, stored] using lookup
      · exact keccak256_eq_of_getCode_applyAccessList _ start lookup

end EthLib.Execution.Network

namespace EthLib.Execution.State

open EthLib.Base

/-! ## The state root at the last pivot -/

/-- States that agree where either holds an account or a nonzero word have one state root.

Only the words at the accounts of the second state count. -/
theorem stateRoot_eq_of_agreesOn (hash : ByteArray → Hash32) {state other : State}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- The two states agree on the addresses `account` and the slots `slot`.
    (agrees : state.AgreesOn account slot other)
    -- The addresses include each one where either state holds an account.
    (accounts : ∀ address, address ∈ state.accounts ∨ address ∈ other.accounts → account address)
    -- At each account of `other`, the slots include each key with a nonzero word in either state.
    (slots : ∀ address ∈ other.accounts, ∀ key,
      state.getStorage address key ≠ 0 ∨ other.getStorage address key ≠ 0 → slot address key) :
    -- The two state roots are equal, or fail with the same error.
    stateRoot hash state = stateRoot hash other := by
  refine (stateRoot_congr hash (fun address => ?_) fun address held key => ?_).symm
  · -- Outside the addresses both states lack the account.
    by_cases found : address ∈ state.accounts ∨ address ∈ other.accounts
    · exact agrees.account address (accounts address found)
    rw [not_or] at found
    rw [Std.ExtTreeMap.getElem?_eq_none found.1, Std.ExtTreeMap.getElem?_eq_none found.2]
  · -- Other keys read as zero on both sides, even if one stores an explicit zero.
    rw [getD_storage, getD_storage]
    by_cases word : state.getStorage address key ≠ 0 ∨ other.getStorage address key ≠ 0
    · exact agrees.slot address key (slots address held key word)
    simp only [not_or, Decidable.not_not] at word
    rw [word.1, word.2]

end EthLib.Execution.State
