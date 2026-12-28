module

public import EthLib.Execution.Proofs.Network.SnapRangePart
public import EthLib.Execution.Proofs.Network.SnapSync
import EthLib.Base.Proofs.ExtTreeMap
import EthLib.Execution.Proofs.Network.Snap
import EthLib.Execution.Proofs.State.Root

/-!
# Proofs: a node on snap/2 agrees with its last pivot on the ranges it checked

Each download checks against the root of its pivot, also for the account that gives a storage root.

The node may take several answers at one pivot and none at the next.

Checked ByteCodes answers and the lists give the codes that the node holds and their hashes.

With full coverage, the node computes the state root in the last header.

Sources: [EIP-8189][eip8189], steps 3 to 7, and [snap][snap], steps 2 to 5.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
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
open EthLib.Serialization.Rlp (Item)

/-! ## At one pivot -/

/-- What a node writes from accepted ranges at one state root.

Each case fixes the part, the addresses and slots it covers, and where a collision can occur.

The last argument tests for that collision in the state of the pivot.

Codes are left free: the agreement below ignores them. -/
inductive RangeDownload (root : Hash32) :
    State → (Address → Prop) → (Address → Bytes32 → Prop) → (State → Prop) → Prop
  /-- The node writes no account and no word at this pivot. -/
  | empty {code : Std.ExtTreeMap Hash32 ByteArray} :
      RangeDownload root { accounts := ∅, storage := ∅, code := code }
      (fun _ => False) (fun _ _ => False) (fun _ => False)
  /-- The node takes the accounts at the listed addresses that the answer covers. -/
  | accounts {part : State} {addresses : List Address}
      {start : Hash32} {entries : List (RangeEntry Item)} {proof : List ByteArray}
      {answer : RangeAnswer}
      -- The node checks the answer against the state root.
      (checked : verifyAccountRange root start entries proof = .ok answer)
      -- The node reads the answer at each covered address on its list.
      (reads : ∀ address ∈ addresses,
        answer.Covers start (entries.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) →
          part.getAccountOptional address = (accountAt? entries address).map (·.1))
      -- It takes no other account.
      (outside : ∀ address : Address, ¬(address ∈ addresses ∧
        answer.Covers start (entries.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩)) →
          part.getAccountOptional address = none)
      -- It takes no storage word.
      (noWords : ∀ address key, StorageMap.slot part.storage address key = none) :
      RangeDownload root part
        (fun address => address ∈ addresses ∧
          answer.Covers start (entries.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩))
        -- Proof of absence of an account covers all its slots.
        (fun address _ => address ∈ addresses ∧
          answer.Covers start (entries.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) ∧
          accountAt? entries address = none)
        -- A collision must be at a covered address on the list.
        (fun state => ∃ data, stateEntries keccak256 state = .ok data ∧
          ∃ address ∈ addresses,
            answer.Covers start (entries.getLast?.map (·.hash))
              (keccak256 ⟨address.toArray⟩) ∧
            CollidesInRange data root start (entries.filterMap fun entry =>
              (fullAccount entry.data).map fun value => (entry.hash, value))
              proof ⟨address.toArray⟩)
  /-- The node takes the words of one range against the storage root of a checked account. -/
  | storage {part : State} {address : Address} {keys : List Bytes32}
      {origin : Hash32} {entries : List (RangeEntry Item)} {nodes : List ByteArray}
      {accounts : RangeAnswer} {checkedAccount : Account} {storageHash : Hash32}
      {roots : List Hash32} {start : Hash32} {slots ranges : List (List (RangeEntry ByteArray))}
      {proof : List ByteArray} {answer : RangeAnswer} {index : Nat}
      {range : List (RangeEntry ByteArray)}
      -- A block access list gives no new storage root, so check the account at this pivot.
      (checked : verifyAccountRange root origin entries nodes = .ok accounts)
      -- The answer covers this address.
      (covered : accounts.Covers origin (entries.getLast?.map (·.hash))
        (keccak256 ⟨address.toArray⟩))
      -- The account at that address gives the storage root.
      (found : accountAt? entries address = some (checkedAccount, storageHash))
      -- The node checks the answer for storage against the requested roots.
      (verified : verifyStorageRanges roots start slots proof = .ok answer)
      -- A proof alone gives one empty range.
      (shape : ranges = if slots.isEmpty then [[]] else slots)
      -- Take the range at this position.
      (selected : ranges[index]? = some range)
      -- The checked storage root must be at the same position.
      (atRoot : roots[index]? = some storageHash)
      -- The node takes each covered word on its list.
      (reads : ∀ key ∈ keys, answer.CoversSlot roots start ranges index key →
        StorageMap.slot part.storage address key = wordAt? range key)
      -- It takes no other word.
      (outside : ∀ other key,
        ¬(other = address ∧ key ∈ keys ∧ answer.CoversSlot roots start ranges index key) →
        StorageMap.slot part.storage other key = none)
      -- The node may already hold the account, so this part adds only slots.
      (noAccounts : ∀ other, part.getAccountOptional other = none) :
      RangeDownload root part (fun _ => False)
        (fun other key =>
          other = address ∧ key ∈ keys ∧ answer.CoversSlot roots start ranges index key)
        -- A collision can occur at the address that gave the root, or at a covered slot key.
        (fun state =>
          (∃ data, stateEntries keccak256 state = .ok data ∧
            CollidesInRange data root origin (entries.filterMap fun entry =>
              (fullAccount entry.data).map fun value => (entry.hash, value))
              nodes ⟨address.toArray⟩)
          ∨ ∃ data, storageEntries (state.storage.getD address ∅) = .ok data ∧
            ∃ key ∈ keys, answer.CoversSlot roots start ranges index key ∧
              CollidesInRange data storageHash
                (if roots.length = 1 then start else Vector.replicate 32 0)
                (range.map fun slot => (slot.hash, slot.data))
                (if index + 1 < ranges.length then [] else proof) ⟨key.toArray⟩)
  /-- Writing one download over another at the same root covers both sets. -/
  | write {part more accounts others slots rest collision another}
      (first : RangeDownload root part accounts slots collision)
      (second : RangeDownload root more others rest another) :
      RangeDownload root (writePart part more) (fun address => accounts address ∨ others address)
        (fun address key => slots address key ∨ rest address key)
        (fun state => collision state ∨ another state)

/-- A download gives a part of the state at its root, or a range check gives a collision. -/
theorem RangeDownload.partOf
    -- The pivot state and root, the part, its coverage and its possible collisions.
    {state part : State} {root : Hash32} {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} {collision : State → Prop}
    -- The node took this part from ranges checked at that root.
    (download : RangeDownload root part account slot collision)
    -- The state has that root.
    (hroot : stateRoot keccak256 state = .ok root)
    -- Assumed of the state, as on mainnet: an absent account holds no nonzero word.
    (absent : ∀ address key, state.getAccountOptional address = none →
      state.getStorage address key = 0) :
    -- The part agrees on the covered addresses and slots, unless a range gives a collision.
    part.PartOf account slot state ∨ collision state := by
  obtain ⟨data, hdata, -⟩ := stateRoot_eq_ok_iff.mp hroot
  induction download with
  | empty =>
    left
    exact ⟨by simp [State.getAccountOptional], by simp [StorageMap.slot], ⟨nofun, nofun⟩⟩
  | accounts checked reads outside noWords =>
    exact (partOf_of_verifyAccountRange hdata hroot absent checked reads outside noWords).imp_right
      fun found => ⟨data, hdata, found⟩
  | storage checked covered found verified shape selected atRoot reads outside noAccounts =>
    -- The checked account supplies the storage root even if this part writes no account.
    rcases accountAt?_of_verifyAccountRange hdata hroot checked covered with current | collision
    · split at current
      · obtain ⟨hash, hhash, same⟩ := current
        cases same.symm.trans found
        obtain ⟨words, hwords, -⟩ := storageRoot_eq_ok_iff.mp hhash
        exact (partOf_of_verifyStorageRanges hwords hhash verified shape selected atRoot
          reads outside noAccounts).imp_right fun hit => .inr ⟨words, hwords, hit⟩
      · cases current.symm.trans found
    · exact .inr (.inl ⟨data, hdata, collision⟩)
  | write _ _ first second =>
    rcases first with first | hit
    · exact second.imp (partOf_writePart first) Or.inr
    · exact .inr (.inl hit)

/-! ## Codes from checked replies -/

/-- The codes a node writes at one pivot, from pairs of requests and [ByteCodes answers][codes].

[EIP-8189][messages] keeps these messages unchanged.

[codes]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#bytecodes-0x05
[messages]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#unchanged-messages -/
structure CodeDownload (part : State) (answers : List (List Hash32 × List ByteArray)) : Prop where
  /-- The node checks each reply against the requested hashes. -/
  checked : ∀ answer ∈ answers, codesAnswer answer.1 answer.2
  /-- The node keys the returned bytes by their own hashes; the empty code hash is unconstrained. -/
  writes : ∀ hash, hash ≠ EMPTY_CODE_HASH → part.code[hash]? =
    (Std.ExtTreeMap.ofList (α := Hash32) ((answers.flatMap Prod.snd).map fun code =>
      (keccak256 code, code)) compare)[hash]?

/-- A download supplies a nonempty hash exactly when a reply returned code requested under it. -/
theorem CodeDownload.mem_code_iff {part : State} {answers : List (List Hash32 × List ByteArray)}
    (download : CodeDownload part answers) {hash : Hash32} (nonempty : hash ≠ EMPTY_CODE_HASH) :
    hash ∈ part.code ↔
    ∃ answer ∈ answers, hash ∈ answer.1 ∧ ∃ code ∈ answer.2, keccak256 code = hash := by
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, download.writes hash nonempty,
    ← Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.mem_ofList, List.contains_iff_mem,
    List.map_map, List.mem_map]
  constructor
  · rintro ⟨code, member, same⟩
    obtain ⟨answer, listed, returned⟩ := List.mem_flatMap.mp member
    -- The check makes the hashes of the returned codes a sublist of the request.
    exact ⟨answer, listed, (sublist_of_codesAnswer (download.checked answer listed)).subset
      (List.mem_map.mpr ⟨code, returned, same⟩), code, returned, same⟩
  · rintro ⟨answer, listed, -, code, returned, same⟩
    exact ⟨code, List.mem_flatMap.mpr ⟨answer, listed, returned⟩, same⟩

/-- Each code read from a download has its hash, since the node keys each code by its hash. -/
theorem CodeDownload.keccak256_eq_of_getCode {part : State}
    {answers : List (List Hash32 × List ByteArray)} (download : CodeDownload part answers)
    (hash : Hash32) (code : ByteArray) (read : part.getCode hash = .ok code) :
    keccak256 code = hash := by
  unfold State.getCode at read
  split at read
  · rename_i empty
    cases read
    exact empty.symm
  · rename_i nonempty
    rw [download.writes hash nonempty] at read
    split at read
    · rename_i stored
      cases read
      obtain ⟨_, _, same⟩ := List.mem_map.mp (mem_of_getElem?_ofList stored)
      cases same
      rfl
    · cases read

/-- After checked downloads, the node holds every code exactly when answers or lists cover them.

An answer that requested it, or a list, supplied each nonempty code hash of a final account. -/
theorem hasCodes_snapSync_iff_of_codeDownload
    -- The initial state, the moves and the replies at each pivot.
    {held : State} {moves : List (BlockAccessList × State)}
    {answers : Nat → List (List Hash32 × List ByteArray)}
    -- Away from the empty code hash, the first part holds exactly the codes returned at pivot 0.
    (start : CodeDownload held (answers 0))
    -- The same holds for the part at each later pivot and the codes returned there.
    (parts : ∀ i move, moves[i]? = some move → CodeDownload move.2 (answers (i + 1))) :
    -- The node holds the code of every account after sync exactly when,
    (snapSync held moves).HasCodes ↔
    -- for each final account whose code is not empty,
    ∀ address account, (snapSync held moves).getAccountOptional address = some account →
      account.codeHash ≠ EMPTY_CODE_HASH →
      -- an answer at one of the pivots requested and returned the code,
      (∃ i ≤ moves.length, ∃ answer ∈ answers i, account.codeHash ∈ answer.1 ∧
        ∃ code ∈ answer.2, keccak256 code = account.codeHash) ∨
      -- or a list recorded the code.
      ∃ move ∈ moves, ∃ entry ∈ move.1, ∃ change ∈ entry.codeChanges,
        keccak256 change.code = account.codeHash := by
  rw [hasCodes_snapSync_iff]
  refine forall_congr' fun _ => forall_congr' fun account => imp_congr_right fun _ =>
    imp_congr_right fun nonempty => ?_
  rw [CodeSupplied, start.mem_code_iff nonempty]
  constructor
  · rintro (answered | ⟨move, member, recorded | downloaded⟩)
    · exact .inl ⟨0, Nat.zero_le _, answered⟩
    · exact .inr ⟨move, member, recorded⟩
    · -- The part of the move at position `i` comes from the answers at pivot `i + 1`.
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
      exact .inl ⟨i + 1, List.getElem?_eq_some_iff.mp found |>.1,
        ((parts i move found).mem_code_iff nonempty).mp downloaded⟩
  · rintro (⟨_ | i, bound, answered⟩ | ⟨move, member, recorded⟩)
    · exact .inl answered
    · have inside : i < moves.length := bound
      exact .inr ⟨moves[i], List.getElem_mem inside, .inr
        (((parts i _ (List.getElem?_eq_getElem inside)).mem_code_iff nonempty).mpr answered)⟩
    · exact .inr ⟨move, member, .inl recorded⟩

/-! ## Along a run of blocks -/

/-- The pivot after a move has the root of its header, and only zero words at empty accounts. -/
private theorem pivot_of_move
    -- The run through the block at position i, and the moves of the node.
    {first pivot : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {moves : List (BlockAccessList × State)} {i : Nat} {move : BlockAccessList × State}
    -- No empty or absent account at the first pivot holds storage.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each move has the list of one block from Glamsterdam on.
    (hbals : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- The node makes this move.
    (found : moves[i]? = some move)
    -- The blocks through that position lead to this pivot.
    (steps : ChainRunTo first (blocks.take (i + 1)) pivot) :
    -- The header at that position holds the root of the pivot state.
    ∃ entry, blocks[i]? = some entry ∧
      -- The transition checked that root against the state after this block.
      stateRoot keccak256 pivot.state = .ok entry.2.header.stateRoot ∧
      -- No empty or absent account holds storage there.
      EmptyAccountsHoldNoStorage
        { preState := pivot.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } := by
  induction hbals generalizing first i with
  | nil => simp at found
  | @cons _ entry _ _ listed _ ih =>
    obtain ⟨fork, block⟩ := entry
    obtain ⟨hFork, -⟩ := listed
    rw [List.take_succ_cons] at steps
    cases steps with
    | cons _ transition tail =>
      have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
      have next := emptyAccountsHoldNoStorage_stateTransition paris noStorage transition
      cases i with
      | zero =>
        rw [List.take_zero] at tail
        cases tail
        exact ⟨_, rfl, (of_stateTransition transition).2, next⟩
      | succ i => exact ih next found tail

/-- From Glamsterdam, verified downloads agree with the last pivot unless a hash collides. -/
theorem agreesOn_snapSync_of_rangeDownload
    -- The first pivot and the last one, the blocks after the first, and what the node takes in.
    {first last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {held : State} {moves : List (BlockAccessList × State)}
    -- The addresses and the slots that the node downloads after `i` blocks.
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- The initial root and the collision cases of the ranges checked at each pivot.
    {root : Hash32} {collision : Nat → State → Prop}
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
    (hwipes : ∀ i fork (block : Block fork Transaction) before,
      blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Assumed: the root that the node trusts is that of its first pivot.
    (hroot : stateRoot keccak256 first.state = .ok root)
    -- The node starts with answers checked at that root.
    (start : RangeDownload root held (account 0) (slot 0) (collision 0))
    -- After each block the node checks its new answers at the state root in that header.
    (parts : ∀ i bal part entry, moves[i]? = some (bal, part) → blocks[i]? = some entry →
      RangeDownload entry.2.header.stateRoot part (account (i + 1)) (slot (i + 1))
        (collision (i + 1)))
    -- EthLib applies every entry of a list, so the node takes a slot's account no later than it.
    (owned : ∀ i ≤ blocks.length, ∀ address key, slot i address key →
      ∃ j ≤ i, account j address) :
    -- Case 1: what the node downloaded at some block is as in the state of the last pivot.
    (snapSync held moves).AgreesOn (fun address => ∃ i ≤ blocks.length, account i address)
        (fun address key => ∃ i ≤ blocks.length, slot i address key) last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      (∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        (moves.map Prod.fst)[i]? = some bal ∧
        -- The blocks before it lead from the first pivot to `before`.
        ChainRunTo first (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal) ∨
      -- Case 3: the first `i` blocks lead to a pivot where a download was checked.
      ∃ i ≤ blocks.length, ∃ pivot, ChainRunTo first (blocks.take i) pivot ∧
        -- A range checked there gives a Keccak-256 collision in that state.
        collision i pivot.state := by
  -- Outside the range collisions, each checked download is a part at its own pivot.
  rw [← or_assoc]
  refine Classical.or_iff_not_imp_right.mpr fun intact => ?_
  have initial :=
    (start.partOf hroot (getStorage_eq_zero_of_emptyAccountsHoldNoStorage noStorage)).resolve_right
      fun found => intact ⟨0, Nat.zero_le _, first, .nil _, found⟩
  refine agreesOn_snapSync run noEmpty noStorage hcode hdelegations hbals hwipes initial ?_ owned
  intro i bal part pivot found steps
  obtain ⟨entry, atBlock, checked, empty⟩ := pivot_of_move noStorage hbals found steps
  have download := parts i bal part entry found atBlock
  exact
    (download.partOf checked (getStorage_eq_zero_of_emptyAccountsHoldNoStorage empty)).resolve_right
      fun collision =>
        intact ⟨i + 1, (List.getElem?_eq_some_iff.mp atBlock).1, pivot, steps, collision⟩

/-- From Glamsterdam, checked snap/2 downloads give the last header's state root, or a collision.

They must cover each account of the node or the last pivot, and each nonzero word at the latter.

If the pivot never moved, the last header is that of the first pivot, with the trusted root. -/
theorem stateRoot_snapSync_of_rangeDownload
    -- The first pivot and the last one, the blocks after the first, and what the node takes in.
    {first last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {held : State} {moves : List (BlockAccessList × State)}
    -- The addresses and the slots that the node downloads after `i` blocks.
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- The initial root and the collision cases of the ranges checked at each pivot.
    {root : Hash32} {collision : Nat → State → Prop}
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
    (hwipes : ∀ i fork (block : Block fork Transaction) before,
      blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Assumed: the root that the node trusts is that of its first pivot.
    (hroot : stateRoot keccak256 first.state = .ok root)
    -- The initial ranges pass at that root.
    (start : RangeDownload root held (account 0) (slot 0) (collision 0))
    -- Each later part passes at the root of its own header.
    (parts : ∀ i bal part entry, moves[i]? = some (bal, part) → blocks[i]? = some entry →
      RangeDownload entry.2.header.stateRoot part (account (i + 1)) (slot (i + 1))
        (collision (i + 1)))
    -- EthLib applies every entry of a list, so the node takes a slot's account no later than it.
    (owned : ∀ i ≤ blocks.length, ∀ address key, slot i address key →
      ∃ j ≤ i, account j address)
    -- The downloads cover each address where the node or the last pivot holds an account.
    (accounts : ∀ address,
      address ∈ (snapSync held moves).accounts ∨ address ∈ last.state.accounts →
        ∃ i ≤ blocks.length, account i address)
    -- At each account of the last pivot, they cover each slot nonzero in either state.
    (slots : ∀ address ∈ last.state.accounts, ∀ key,
      (snapSync held moves).getStorage address key ≠ 0 ∨
        last.state.getStorage address key ≠ 0 →
        ∃ i ≤ blocks.length, slot i address key) :
    -- The node computes the state root in the last header, the trusted root if there is none,
    stateRoot keccak256 (snapSync held moves) =
        .ok ((blocks.getLast?.map (·.2.header.stateRoot)).getD root) ∨
      -- or, at a position `i` of the run with the block `block`,
      (∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- the list given for that block is `bal`,
        (moves.map Prod.fst)[i]? = some bal ∧
        -- the blocks before it lead from the first pivot to `before`,
        ChainRunTo first (blocks.take i) before ∧
        -- and that list and the one that the block built on `before` are a Keccak-256 collision,
        CollidesWithBuilt before block bal) ∨
      -- or the first `i` blocks lead to a pivot where a download was checked,
      ∃ i ≤ blocks.length, ∃ pivot, ChainRunTo first (blocks.take i) pivot ∧
        -- and a range checked there gives a Keccak-256 collision in that state.
        collision i pivot.state := by
  -- Keep the two collision cases at the positions where the checks took place.
  refine (agreesOn_snapSync_of_rangeDownload run noEmpty noStorage hcode hdelegations hbals
    hwipes hroot start parts owned).imp_left fun agrees => ?_
  rw [stateRoot_eq_of_agreesOn keccak256 agrees accounts slots]
  cases finalBlock : blocks.getLast? with
  | none =>
    -- Without a block the last pivot is the first one.
    rw [List.getLast?_eq_none_iff] at finalBlock
    subst finalBlock
    cases run
    exact hroot
  | some entry =>
    -- The last transition leaves no later block to change the state.
    obtain ⟨fork, block⟩ := entry
    rw [List.getLast?_eq_getElem?] at finalBlock
    obtain ⟨_, _, _, _, transition, tail⟩ := run.exists_split finalBlock
    rw [List.drop_eq_nil_of_le (by omega)] at tail
    cases tail
    exact (of_stateTransition transition).2

end EthLib.Execution.Network
