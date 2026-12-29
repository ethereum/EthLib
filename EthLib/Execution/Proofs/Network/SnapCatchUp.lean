module

public import EthLib.Execution.Network.SnapCatchUp
public import EthLib.Execution.Network.SnapRange
public import EthLib.Execution.Proofs.Blocks.AccessListChain
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.Forall2
import EthLib.Execution.Proofs.Blocks.AccessListComplete
import EthLib.Execution.Proofs.Network.Snap
import EthLib.Execution.Proofs.Trie.Range

/-!
# Proofs: the block access lists of a peer give a node the right state

From Glamsterdam, an accepted answer updates the part of the state that a node holds.

That part stays right, or an entry and the list that its block built collide under Keccak-256.

Four premises are on the state before the blocks, and the node has the hash in each header.

Each block passes its transition, with premises on its fork and on the storage that it wipes.

Source: [EIP-8189, Synchronization Algorithm][eip8189], steps 4 and 5.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions
open EthLib.Serialization.Rlp

/-- Two errors with one code come from one constructor. -/
theorem CatchUpError.code_injective (e₁ e₂ : CatchUpError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective CatchUpError.code

/-- An error of an answer with access lists never has the code of a snap message error. -/
theorem CatchUpError.code_ne_snap (e : CatchUpError) (r : SnapError) : e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [CatchUpError.code, SnapError.code] <;> decide

/-- An error of an answer with access lists never has the code of a range answer error. -/
theorem CatchUpError.code_ne_range (e : CatchUpError) (r : SnapRangeError) : e.code ≠ r.code := by
  cases r with
  | range r =>
    have := Trie.RangeError.le_code r
    cases e <;> simp only [CatchUpError.code, SnapRangeError.code] <;> intro h <;>
      rw [← h] at this <;> exact absurd this (by decide)
  | _ => cases e <;> simp only [CatchUpError.code, SnapRangeError.code] <;> decide

/-- An entry of an answer is a Keccak-256 collision with the list that its block builds.

The entry stands before the first list that the peer does not have. -/
def AnswerCollides (chain : BlockChain) (blocks : List ((fork : Fork) × Block fork Transaction))
    (lists : List Encoded) : Prop :=
  ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (entry : Encoded)
    (before : BlockChain) (hashes : List Hash32) (output : BlockOutput fork) (built : ByteArray),
    -- The block at position `i` of the run is `block`.
    blocks[i]? = some ⟨fork, block⟩ ∧
    -- The entry of the answer at that position is `entry`, before the first absent list.
    (listsBeforeGap lists)[i]? = some entry ∧
    -- The blocks before it lead from the first chain to `before`.
    ChainRunTo chain (blocks.take i) before ∧
    -- The hashes `hashes` come from the recent blocks of `before`.
    recentHashes before.recent = .ok hashes ∧
    -- The body of the block runs on the state of `before` and gives `output`.
    applyBody before.config (blockEnvironment before.config hashes block.header) block
      { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } = .ok output ∧
    -- The list that the body built encodes to `built`.
    Codec.encode output.body.accessListBuilder.build = .ok built ∧
    -- The bytes of the entry differ from `built`, and Keccak-256 gives them the same hash.
    IsCollision keccak256 (entry.bytes, built)

variable {state : State} {expected : List Hash32} {lists : List Encoded}

/-- An entry before the first gap is the entry at its position, and is not the empty string. -/
private theorem of_getElem?_listsBeforeGap {i : Nat} {entry : Encoded}
    -- The entry stands at the position `i`, before the first list that the peer does not have.
    (kept : (listsBeforeGap lists)[i]? = some entry) :
    -- It stands at that position of the answer, and is not the empty string.
    lists[i]? = some entry ∧ entry.item ≠ .bytes .empty := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp kept
  have front : listsBeforeGap lists <+: lists := List.takeWhile_prefix _
  refine ⟨by rw [front.getElem inside, List.getElem?_eq_getElem], ?_⟩
  simpa using List.all_eq_true.mp List.all_takeWhile _ (List.getElem_mem inside)

/-- The entries before the first gap of a decoded answer encode the lists that they decode to. -/
private theorem forall₂_of_mapM_decode {bals : List BlockAccessList}
    -- Each entry before the first gap decodes, and these entries give the lists `bals`.
    (decoded : (listsBeforeGap lists).mapM (fun entry => (Codec.decode (α := BlockAccessList)
      entry.bytes).mapError CatchUpError.decoding) = .ok bals) :
    -- Each of these entries is not the empty string, and encodes its list in `bals`.
    List.Forall₂ (fun (entry : Encoded) bal => entry.item ≠ .bytes .empty ∧
      Codec.encode bal = .ok entry.bytes) (listsBeforeGap lists) bals :=
  (forall₂_mem_of_mapM_ok decoded).imp fun _ _ ⟨member, read⟩ =>
    ⟨by simpa using List.all_eq_true.mp List.all_takeWhile _ member,
      Codec.encode_decode (mapError_ok_iff.mp read)⟩

/-- An answer is accepted exactly when it passes the check and encodes lists up to its first gap.

The first gap is an entry for an absent list, or the end of the answer.

The new state comes from these lists, applied in order, and the count is their number. -/
theorem catchUp_eq_ok_iff {next : State} {count : Nat} :
    -- The node accepts the answer, with the new state `next` and the count `count`.
    catchUp state expected lists = .ok (next, count) ↔
      -- The answer passes the check against the hashes.
      accessListsAnswer expected lists ∧
        ∃ (front rest : List Encoded) (bals : List BlockAccessList),
          -- The answer is `front`, then `rest`.
          lists = front ++ rest ∧
          -- No entry of `front` is the empty string, and each one encodes its list in `bals`.
          List.Forall₂ (fun entry bal =>
            entry.item ≠ .bytes .empty ∧ Codec.encode bal = .ok entry.bytes) front bals ∧
          -- The answer ends after `front`, or the peer does not have the next list.
          (∀ entry ∈ rest.head?, entry.item = .bytes .empty) ∧
          -- The lists applied in order give the new state.
          bals.foldl applyAccessList state = next ∧
          -- The count is their number.
          bals.length = count := by
  simp only [catchUp, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, exists_and_left, exists_const]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨bals, decoded, folded, counted⟩
    have listed := forall₂_of_mapM_decode decoded
    refine ⟨_, _, List.takeWhile_append_dropWhile.symm, bals, listed, fun entry first => ?_,
      folded, counted⟩
    -- The rest starts with the first entry that is not kept, which is the empty string.
    have stopped := List.head?_dropWhile_not (fun entry : Encoded => entry.item != .bytes .empty)
      lists
    rw [Option.mem_def.mp first] at stopped
    simpa using stopped
  · rintro ⟨front, rest, same, bals, listed, gap, folded, counted⟩
    have before : listsBeforeGap lists = front := by
      rw [same]
      refine List.takeWhile_append_of_head? (fun entry member => ?_) fun entry first => ?_
      · obtain ⟨_, -, present, -⟩ := exists_mem_of_forall₂ listed member
        simpa using present
      · simpa using gap entry first
    refine ⟨bals, ?_, folded, counted⟩
    rw [before]
    exact mapM_eq_ok_iff.mpr ⟨listed.length_eq.symm, fun i inside => mapError_ok_iff.mpr
      (Codec.decode_encode ((List.forall₂_iff_get.mp listed).2 i inside _).2)⟩

/-- Catch-up succeeds exactly when the reply passes and its lists apply up to the first gap. -/
theorem catchUpResponse_eq_ok_iff
    -- The local headers, decoded messages and result.
    {headers : List (Header .glamsterdam)} {request response : SnapMessage}
    {next : State} {count : Nat} :
    -- The node accepts the reply and advances by this many blocks.
    catchUpResponse state headers request response = .ok (next, count) ↔
      -- The whole reply passes the check against the request and headers.
      SnapMessage.checkAccessListsResponse headers request response = true ∧
      -- The same headers supply the hashes for the state update.
      catchUp state (accessListHashes headers) response.encodedItems = .ok (next, count) := by
  simp only [catchUpResponse, bind_ok_iff, ensure_ok_iff, SnapMessage.checkAccessListsResponse,
    Bool.and_eq_true, catchUp_eq_ok_iff]
  simp [and_assoc]

/-- The headers of the blocks applied form a prefix, so their list hashes occur in order. -/
theorem accessListHashes_of_header_prefix
    -- The local headers and the blocks whose lists the node applies.
    {headers : List (Header .glamsterdam)} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The run uses the actual headers, including their fork, up to the first gap.
    (aligned : blocks.map (fun b => (⟨b.1, b.2.header⟩ : (f : Fork) × Header f)) <+:
      headers.map (fun h => ⟨.glamsterdam, h⟩))
    -- Take a position, fork and block.
    (i : Nat) (fork : Fork) (block : Block fork Transaction)
    -- The run has this block at that position.
    (found : blocks[i]? = some ⟨fork, block⟩) :
    -- The header supplies the hash used by the catch-up at this position.
    ∃ hFork : .glamsterdam ≤ fork,
      (accessListHashes headers)[i]? = some (block.header.blockAccessListHash hFork) := by
  obtain ⟨inside, atBlock⟩ := List.getElem?_eq_some_iff.mp found
  have same := aligned.getElem (i := i) (by simpa using inside)
  have inHeaders : i < headers.length := Nat.lt_of_lt_of_le inside (by
    simpa using aligned.length_le)
  rw [List.getElem_map, List.getElem_map, atBlock] at same
  -- Equal tagged headers give the fork and the field without assuming hash injectivity.
  have forkEq : fork = .glamsterdam := congrArg Sigma.fst same
  subst fork
  have headerEq : block.header = headers[i] := eq_of_heq (Sigma.mk.inj same).2
  exact ⟨by decide, by simp [accessListHashes, List.getElem?_eq_getElem inHeaders, headerEq]⟩

/-- An entry of a checked answer that is not the empty string has the hash at its position. -/
private theorem hash_of_accessListsAnswer {i : Nat} {entry : Encoded}
    -- The answer passes the check against the hashes.
    (checked : accessListsAnswer expected lists)
    -- The entry stands at the position `i` of the answer.
    (sent : lists[i]? = some entry)
    -- It is not the empty string, which stands for an absent list.
    (present : entry.item ≠ .bytes .empty) :
    -- The hash at that position is the hash of its bytes.
    expected[i]? = some (keccak256 entry.bytes) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp sent
  obtain ⟨short, each⟩ := accessListsAnswer_eq_true_iff.mp checked
  have inHashes := Nat.lt_of_lt_of_le inside short
  exact List.getElem?_eq_some_iff.mpr
    ⟨inHashes, ((each i inside inHashes).resolve_left present).symm⟩

/-- From Glamsterdam, an accepted answer updates the part of the state that a node holds.

For valid blocks with the hashes in their headers, that part agrees with the state after them.

Or the answer holds a collision with the list that one of these blocks built. -/
theorem _root_.EthLib.Execution.Blocks.ChainRunTo.agreesOn_of_catchUp
    -- The chains before and after a run of blocks, and these blocks.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The new state of the node, the held addresses and the held slots.
    {next : State} {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- The node accepts the answer, and moves over as many blocks as the run has.
    (caught : catchUp state expected lists = .ok (next, blocks.length))
    -- Each block is from Glamsterdam or later, and the node has the hash in its header.
    (hashes : ∀ (i : Nat) (fork : Fork) (block : Block fork Transaction),
      blocks[i]? = some ⟨fork, block⟩ → ∃ hFork : .glamsterdam ≤ fork,
        expected[i]? = some (block.header.blockAccessListHash hFork))
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- Assumed of the state before the run, as on mainnet: no account is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- Assumed there: no empty or absent account holds a nonzero word.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed there, as on mainnet: each code read has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed there, as on mainnet: no account with nonce 0 has the code hash of a delegation.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Assumed of each block: an account whose storage it wipes had a nonce or code, or no storage.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo chain (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Each held slot is at a held address.
    (owned : ∀ address key, slot address key → account address)
    -- The state of the node agrees with the state before the run on the held part.
    (agrees : state.AgreesOn account slot chain.state) :
    -- Case 1: its new state agrees with the state after the run on the same part.
    next.AgreesOn account slot last.state ∨
      -- Case 2: the answer holds a Keccak-256 collision with the list of one of the blocks.
      AnswerCollides chain blocks lists := by
  simp only [catchUp, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, exists_and_left, exists_const] at caught
  obtain ⟨checked, bals, decoded, rfl, count⟩ := caught
  have given := forall₂_of_mapM_decode decoded
  -- Each applied list encodes to the bytes of its entry, which have the hash at its position.
  have encoded (i : Nat) (inside : i < bals.length) : ∃ entry,
      (listsBeforeGap lists)[i]? = some entry ∧ Codec.encode bals[i] = .ok entry.bytes ∧
        expected[i]? = some (keccak256 entry.bytes) := by
    have inFront : i < (listsBeforeGap lists).length := given.length_eq ▸ inside
    have kept := List.getElem?_eq_getElem inFront
    obtain ⟨sent, present⟩ := of_getElem?_listsBeforeGap kept
    exact ⟨_, kept, ((List.forall₂_iff_get.mp given).2 i inFront inside).2,
      hash_of_accessListsAnswer checked sent present⟩
  have listed : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks := by
    refine List.forall₂_iff_get.mpr ⟨count, fun i inside inRun => ?_⟩
    obtain ⟨entry, -, bytes, hash⟩ := encoded i inside
    obtain ⟨hFork, header⟩ := hashes i _ _ (List.getElem?_eq_getElem inRun)
    exact ⟨hFork, bind_ok_iff.mpr
      ⟨_, bytes, congrArg Except.ok (Option.some.inj (hash.symm.trans header))⟩⟩
  refine (run.agreesOn_foldl_applyAccessList noEmpty noStorage hcode hdelegations listed hwipes
    owned agrees).imp_right ?_
  rintro ⟨i, fork, block, bal, before, found, applied, first, recent, output, bytes, built, hrecent,
    hbody, hbytes, hbuilt, collided⟩
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp applied
  obtain ⟨entry, kept, same, -⟩ := encoded i inside
  cases same.symm.trans hbytes
  exact ⟨i, fork, block, entry, before, recent, output, built, found, kept, first, hrecent, hbody,
    hbuilt, collided⟩

/-- A checked answer for valid blocks from Glamsterdam is refused only when it holds a collision.

The hashes of the check must be those in the headers of these blocks.

After the check, the only reason left to refuse is an entry that encodes no list. -/
theorem _root_.EthLib.Execution.Blocks.ChainRunTo.answerCollides_of_catchUp
    -- The chains before and after a run of blocks, these blocks, and an error.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {error : CatchUpError}
    -- The answer passes the check against the hashes.
    (checked : accessListsAnswer expected lists)
    -- The node refuses the answer.
    (refused : catchUp state expected lists = .error error)
    -- The run has a block for each entry before the first list that the peer does not have.
    (covered : (listsBeforeGap lists).length ≤ blocks.length)
    -- Each block is from Glamsterdam or later, and the node has the hash in its header.
    (hashes : ∀ (i : Nat) (fork : Fork) (block : Block fork Transaction),
      blocks[i]? = some ⟨fork, block⟩ → ∃ hFork : .glamsterdam ≤ fork,
        expected[i]? = some (block.header.blockAccessListHash hFork))
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last) :
    -- The answer holds a Keccak-256 collision with the list of one of the blocks.
    AnswerCollides chain blocks lists := by
  -- The answer passes the check, so some entry before the gap does not decode.
  have failed : (listsBeforeGap lists).mapM (fun entry => (Codec.decode (α := BlockAccessList)
      entry.bytes).mapError CatchUpError.decoding) = .error error := by
    simp only [catchUp, ensure, checked, ↓reduceIte, bind, Except.bind] at refused
    split at refused
    · rename_i failed
      cases refused
      exact failed
    · cases refused
  obtain ⟨i, inside, undecoded, -⟩ := mapM_error failed
  obtain ⟨_, undecoded, -⟩ := mapError_eq_error_iff.mp undecoded
  have kept := List.getElem?_eq_getElem inside
  obtain ⟨sent, present⟩ := of_getElem?_listsBeforeGap kept
  have hash := hash_of_accessListsAnswer checked sent present
  have found := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside covered)
  obtain ⟨before, _, _, first, transition, -⟩ := run.exists_split found
  obtain ⟨hFork, header⟩ := hashes i _ _ found
  obtain ⟨recent, output, hrecent, hbody, hhash⟩ := stateTransition_accessList hFork transition
  obtain ⟨built, hbuilt, hashed⟩ := bind_ok_iff.mp hhash
  refine ⟨i, _, _, _, before, recent, output, built, found, kept, first, hrecent, hbody, hbuilt,
    fun same => ?_,
    (Option.some.inj (hash.symm.trans header)).trans (Except.ok.inj hashed).symm⟩
  -- The encoding of the built list decodes, and the bytes of the entry do not.
  dsimp only at same
  rw [same, Codec.decode_encode hbuilt] at undecoded
  cases undecoded

/-- When each applied entry encodes the list that its block builds, the collision case fails. -/
theorem not_answerCollides_of_built {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each entry before the first absent list encodes the list that its block builds.
    (built : ∀ i fork (block : Block fork Transaction) entry before hashes output,
      blocks[i]? = some ⟨fork, block⟩ → (listsBeforeGap lists)[i]? = some entry →
      ChainRunTo chain (blocks.take i) before → recentHashes before.recent = .ok hashes →
      applyBody before.config (blockEnvironment before.config hashes block.header) block
        { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
        Codec.encode output.body.accessListBuilder.build = .ok entry.bytes) :
    -- The answer holds no collision with the list of a block of the run.
    ¬AnswerCollides chain blocks lists := by
  rintro ⟨i, fork, block, entry, before, hashes, output, bytes, found, kept, first, hhashes, hbody,
    hbytes, distinct, -⟩
  cases (built i fork block entry before hashes output found kept first hhashes hbody).symm.trans
    hbytes
  exact distinct rfl

/-- From Glamsterdam, a node accepts the answer of an honest peer for valid blocks.

Each entry is the empty string or encodes the list that its block built.

The hashes of the check must be those in the headers of these blocks. -/
theorem _root_.EthLib.Execution.Blocks.ChainRunTo.exists_catchUp_eq_ok_of_built
    -- The chains before and after a run of blocks, and these blocks.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The answer has at most one entry for each block of the run.
    (short : lists.length ≤ blocks.length)
    -- Each block is from Glamsterdam or later, and the node has the hash in its header.
    (hashes : ∀ (i : Nat) (fork : Fork) (block : Block fork Transaction),
      blocks[i]? = some ⟨fork, block⟩ → ∃ hFork : .glamsterdam ≤ fork,
        expected[i]? = some (block.header.blockAccessListHash hFork))
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- Each entry other than the empty string encodes the list that its block builds.
    (built : ∀ i fork (block : Block fork Transaction) entry before hashes output,
      blocks[i]? = some ⟨fork, block⟩ → lists[i]? = some entry → entry.item ≠ .bytes .empty →
      ChainRunTo chain (blocks.take i) before → recentHashes before.recent = .ok hashes →
      applyBody before.config (blockEnvironment before.config hashes block.header) block
        { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ } = .ok output →
        Codec.encode output.body.accessListBuilder.build = .ok entry.bytes) :
    -- The node accepts the answer, and moves over the lists before the first absent one.
    ∃ next, catchUp state expected lists = .ok (next, (listsBeforeGap lists).length) := by
  -- The answer passes the check, since each present entry encodes the list that its block built.
  have checked : accessListsAnswer expected lists := by
    refine accessListsAnswer_eq_true_iff.mpr ⟨Nat.le_of_not_lt fun long => ?_, fun i hi _ => ?_⟩
    · obtain ⟨_, header⟩ := hashes _ _ _
        (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le long short))
      simp at header
    · refine or_iff_not_imp_left.mpr fun present => ?_
      have found := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi short)
      obtain ⟨before, _, _, first, transition, -⟩ := run.exists_split found
      obtain ⟨hFork, header⟩ := hashes i _ _ found
      obtain ⟨recent, output, hrecent, hbody, hhash⟩ := stateTransition_accessList hFork transition
      obtain ⟨_, encoded, hashed⟩ := bind_ok_iff.mp hhash
      rw [built i _ _ _ before recent output found (List.getElem?_eq_getElem hi) present first
        hrecent hbody] at encoded
      cases encoded
      exact (Except.ok.inj hashed).trans (List.getElem?_eq_some_iff.mp header).2.symm
  -- After the check, a refusal would need a collision, and the answer holds none.
  match answered : catchUp state expected lists with
  | .ok (next, count) =>
    -- The count is the number of lists that the entries before the first gap decode to.
    have caught := answered
    simp only [catchUp, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq, exists_and_left, exists_const] at caught
    obtain ⟨-, bals, decoded, -, counted⟩ := caught
    exact ⟨next, by rw [← counted, (forall₂_of_mapM_decode decoded).length_eq]⟩
  | .error _ =>
    have front : listsBeforeGap lists <+: lists := List.takeWhile_prefix _
    refine absurd (run.answerCollides_of_catchUp checked answered
      (Nat.le_trans front.length_le short) hashes) (not_answerCollides_of_built ?_)
    intro i fork block entry before hashes output found kept
    obtain ⟨sent, present⟩ := of_getElem?_listsBeforeGap kept
    exact built i fork block entry before hashes output found sent present

/-- When the available lists are right, a node accepts an answer by the rule of a peer.

It moves over the lists before the first absent one.

The node must expect a hash for each entry of the answer.

A list is right when it has the expected hash and encodes a block access list. -/
theorem exists_catchUp_eq_ok_of_servesAccessLists
    -- The available lists of the peer, by block hash, and the hashes of the request.
    {stored : Hash32 → Option Encoded} {hashes : List Hash32}
    -- The answer follows the rule for the request.
    (served : servesAccessLists stored hashes lists = true)
    -- The node expects a hash for each entry of the answer.
    (long : lists.length ≤ expected.length)
    -- At each position of the answer, the available list, if any, has the expected hash.
    (right : ∀ (i : Nat) (hash : Hash32) (list : Encoded), i < lists.length →
      hashes[i]? = some hash → stored hash = some list →
        expected[i]? = some (keccak256 list.bytes))
    -- At each position before the first absent list, the available list encodes an access list.
    (encodes : ∀ (i : Nat) (hash : Hash32) (list : Encoded), i < (listsBeforeGap lists).length →
      hashes[i]? = some hash → stored hash = some list →
        ∃ bal : BlockAccessList, Codec.encode bal = .ok list.bytes) :
    -- The node accepts the answer, and moves over the lists before the first absent one.
    ∃ next, catchUp state expected lists = .ok (next, (listsBeforeGap lists).length) := by
  have checked := accessListsAnswer_of_servesAccessLists served long right
  obtain ⟨short, each⟩ := servesAccessLists_eq_true_iff.mp served
  -- Each entry before the first absent list is an available list, so it decodes.
  obtain ⟨bals, decoded⟩ : ∃ bals, (listsBeforeGap lists).mapM (fun entry => (Codec.decode
      (α := BlockAccessList) entry.bytes).mapError CatchUpError.decoding) = .ok bals := by
    refine mapM_exists_ok fun entry member => ?_
    obtain ⟨i, kept⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨sent, present⟩ := of_getElem?_listsBeforeGap kept
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp sent
    have asked := Nat.lt_of_lt_of_le hi short
    rw [each i hi asked] at present ⊢
    cases found : stored hashes[i] with
    | none => simp [found] at present
    | some list =>
      obtain ⟨bal, encoded⟩ := encodes i _ list (List.getElem?_eq_some_iff.mp kept).1
        (List.getElem?_eq_getElem asked) found
      exact ⟨bal, mapError_ok_iff.mpr (Codec.decode_encode encoded)⟩
  refine ⟨bals.foldl applyAccessList state, ?_⟩
  simp only [catchUp, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, exists_and_left, exists_const]
  exact ⟨checked, bals, decoded, rfl, mapM_ok_length decoded⟩

/-- An answer by the rule starts with a list when the first requested list is available.

That list must not be the empty string itself, and the answer must have at least one entry. -/
theorem length_listsBeforeGap_pos_of_servesAccessLists
    -- The available lists of the peer, by block hash, and the hashes of the request.
    {stored : Hash32 → Option Encoded} {first : Hash32} {rest : List Hash32}
    -- The answer follows the rule for the request.
    (served : servesAccessLists stored (first :: rest) lists = true)
    -- It has at least one entry.
    (sent : lists ≠ [])
    -- The list of the first requested block is available.
    {list : Encoded} (available : stored first = some list)
    -- That list is not the empty string, which stands for an absent list.
    (present : list.item ≠ .bytes .empty) :
    -- The answer has at least one list before the first absent one.
    0 < (listsBeforeGap lists).length := by
  obtain ⟨entry, _, rfl⟩ := List.exists_cons_of_ne_nil sent
  have nonempty := (item_eq_empty_iff_of_servesAccessLists served (i := 0) rfl rfl
    (by simpa [available] using present)).not.mpr (by simp [available])
  simp [listsBeforeGap, nonempty]

/-- An answer by the rule keeps as many lists as its length or the blocks before an unavailable one.

Each available list of a requested block is assumed not to be the empty string itself. -/
theorem length_listsBeforeGap_of_servesAccessLists
    -- The available lists of the peer, by block hash, and the hashes of the request.
    {stored : Hash32 → Option Encoded} {hashes : List Hash32}
    -- No available list of a requested block is the empty string, which marks an absent list.
    (present : ∀ hash ∈ hashes, ∀ entry, stored hash = some entry → entry.item ≠ .bytes .empty)
    -- The answer is the entries of the request in order, possibly cut at the tail.
    (served : servesAccessLists stored hashes lists = true) :
    -- The kept entries number the answer length or the blocks before an unavailable list, if fewer.
    (listsBeforeGap lists).length =
      min lists.length (hashes.findIdx fun hash => (stored hash).isNone) := by
  -- An answer by the rule is the first entries of the full answer.
  have cut := List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp served)
  conv_lhs => rw [listsBeforeGap, cut, ← List.take_takeWhile, List.length_take]
  congr 1
  -- Over the full answer, the kept entries are those before the first absent list.
  clear cut served
  rw [accessListsWanted, List.takeWhile_map, List.length_map, List.takeWhile_eq_take_findIdx_not,
    List.length_take, Nat.min_eq_left List.findIdx_le_length]
  induction hashes with
  | nil => rfl
  | cons hash rest ih =>
    have later := ih fun other member => present other (List.mem_cons_of_mem _ member)
    cases found : stored hash with
    | none => simp [List.findIdx_cons, accessListEntry, found]
    | some entry =>
      simpa [List.findIdx_cons, accessListEntry, found,
        present hash List.mem_cons_self entry found] using later

/-- An accepted answer by the rule counts its length or the blocks before an unavailable list.

Each available list of a requested block is assumed not to be the empty string itself. -/
theorem catchUp_count_of_servesAccessLists
    -- The available lists by block hash, the request, and the result of the catch-up.
    {stored : Hash32 → Option Encoded} {hashes : List Hash32} {next : State} {count : Nat}
    -- No available list of a requested block is the empty string, which marks an absent list.
    (present : ∀ hash ∈ hashes, ∀ entry, stored hash = some entry → entry.item ≠ .bytes .empty)
    -- The answer follows the rule for the request.
    (served : servesAccessLists stored hashes lists = true)
    -- The node accepts the answer, and applies `count` lists to reach `next`.
    (accepted : catchUp state expected lists = .ok (next, count)) :
    -- The count is the answer length or the blocks before an unavailable list, if fewer.
    count = min lists.length (hashes.findIdx fun hash => (stored hash).isNone) := by
  -- The returned count is the number of entries decoded before the first absent list.
  simp only [catchUp, bind_ok_iff, ensure_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, exists_and_left, exists_const] at accepted
  obtain ⟨_, bals, decoded, _, rfl⟩ := accepted
  rw [mapM_ok_length decoded, length_listsBeforeGap_of_servesAccessLists present served]

end EthLib.Execution.Network
