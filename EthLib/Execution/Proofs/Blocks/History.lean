module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Evm.Instructions.EnvironmentData

/-!
# Proofs: the history behind BLOCKHASH

The hashes that BLOCKHASH reads come from the recent blocks of the chain.

The Yellow Paper ([`Paper.tex`][yp], Appendix H.2) defines BLOCKHASH by a walk up the parent hashes.

The two agree when the recent blocks are linked and reach back far enough.

From Paris, the transition of a block reads only the last 255 recent blocks of its chain.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Transactions
open EthLib.Execution.State (State)
open EthLib.Execution.Evm (InAncestorWindow ancestorHash ancestorHash_of_length_lt recentHash?)

/-- Two recent blocks are linked when the second is numbered one above the first.

The second also names the hash of the first as its parent hash. -/
def Linked (a b : RecentBlock) : Prop :=
  b.header.number = a.header.number + 1 ∧ ∃ h, a.header.hash = .ok h ∧ b.header.parentHash = h

/-- A list of recent blocks is linked when each block is linked to the next one. -/
def LinkedList : List RecentBlock → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Linked a b ∧ LinkedList (b :: rest)

/-- A chain has its history in order when its recent blocks are linked and not empty.

It has at least as many recent blocks as the number of its last block, capped at 255. -/
def HistoryOk (chain : BlockChain) : Prop :=
  LinkedList chain.recent ∧ ∃ last, chain.recent.getLast? = some last ∧
    min last.header.number 255 ≤ chain.recent.length

/-! ## Linked lists -/

/-- A block linked to the last block of a linked list extends the list. -/
theorem LinkedList.append_singleton {l : List RecentBlock} {x : RecentBlock}
    (hl : LinkedList l) (hx : ∀ y, l.getLast? = some y → Linked y x) :
    LinkedList (l ++ [x]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨hx a rfl, trivial⟩
    | cons b rest =>
      refine ⟨hl.1, ?_⟩
      exact ih hl.2 fun y hy => hx y (by simpa using hy)

/-- The end of a linked list is linked. -/
theorem LinkedList.drop {l : List RecentBlock} (hl : LinkedList l) (k : Nat) :
    LinkedList (l.drop k) := by
  induction k generalizing l with
  | zero => exact hl
  | succ k ih =>
    cases l with
    | nil => trivial
    | cons a t =>
      cases t with
      | nil => simp [LinkedList]
      | cons b rest => exact ih hl.2

/-- Two blocks next to each other in a linked list are linked. -/
theorem LinkedList.linked_getElem {l : List RecentBlock} (hl : LinkedList l) {i : Nat}
    (hi : i + 1 < l.length) : Linked l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b rest =>
      cases i with
      | zero => exact hl.1
      | succ i => exact ih hl.2 (by simpa using hi)

/-- Each block of a linked list is numbered the last number minus its distance from the end. -/
theorem LinkedList.number_getElem {l : List RecentBlock} (hl : LinkedList l) {i : Nat}
    (hi : i < l.length) (hne : l ≠ []) :
    l[i].header.number + (l.length - 1 - i) = (l.getLast hne).header.number := by
  induction l generalizing i with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      have : i = 0 := by simpa using hi
      subst this
      simp
    | cons b rest =>
      cases i with
      | zero =>
        have h1 := ih hl.2 (i := 0) (by simp) (by simp)
        have h2 := hl.1.1
        have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast (by simp) :=
          List.getLast_cons_cons ..
        rw [hlast]
        simp only [List.getElem_cons_zero, List.length_cons] at h1 h2 ⊢
        omega
      | succ i =>
        have h1 := ih hl.2 (i := i) (by simpa using hi) (by simp)
        simpa [List.getLast_cons] using h1

/-! ## The history of a chain -/

variable {fork : Fork}

/-- A block that passes its transition keeps the history of its chain in order. -/
theorem stateTransition_historyOk {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hok : HistoryOk chain)
    (h : stateTransition chain block checkSeal = .ok post) :
    HistoryOk (chain.addBlock block post) := by
  obtain ⟨hlinked, last, hlast, hlen⟩ := hok
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, hblockState, hnumber, hhash⟩ := checkBlock_link run.checksOk
  obtain rfl : parent = last := Option.some.inj (hblockState.symm.trans hlast)
  have hnew : Linked parent ⟨fork, block.header, block.ommers⟩ :=
    ⟨hnumber, block.header.parentHash, hhash, rfl⟩
  refine ⟨?_, ⟨fork, block.header, block.ommers⟩, BlockChain.addBlock_getLast?, ?_⟩
  · have hextend :
        LinkedList (chain.recent ++ [(⟨fork, block.header, block.ommers⟩ : RecentBlock)]) := by
      refine hlinked.append_singleton fun y hy => ?_
      have hyl : y = parent := Option.some.inj (hy.symm.trans hlast)
      rw [hyl]
      exact hnew
    rw [BlockChain.addBlock_recent]
    exact hextend.drop _
  · simp only [BlockChain.addBlock, List.length_drop, List.length_append, List.length_singleton,
      hnumber]
    omega

/-- A chain whose only recent block is a genesis block has its history in order. -/
theorem genesis_historyOk {chain : BlockChain} {genesis : RecentBlock}
    (hrecent : chain.recent = [genesis]) (hnumber : genesis.header.number = 0) :
    HistoryOk chain := by
  refine ⟨by simp [hrecent, LinkedList], genesis, by simp [hrecent], ?_⟩
  simp [hrecent, hnumber]

/-- On a chain with its history in order, the next block has enough hashes for its window.

They number at least 256, or the count of blocks before it when that is fewer. -/
theorem recentHashes_length {chain : BlockChain} {hashes : List Hash32} {last : RecentBlock}
    (hok : HistoryOk chain) (hlast : chain.recent.getLast? = some last)
    (h : recentHashes chain.recent = .ok hashes) :
    min (last.header.number + 1) 256 ≤ hashes.length := by
  obtain ⟨-, last', hlast', hlen⟩ := hok
  obtain rfl : last = last' := (Option.some.inj (hlast'.symm.trans hlast)).symm
  rcases recentHashes_eq_ok_iff.mp h with ⟨hnil, -⟩ | ⟨l, hash, hl, -, hh⟩
  · simp [hnil] at hlast
  · rw [hh, List.length_append, List.length_map, List.length_drop, List.length_singleton]
    omega

/-! ## The window of BLOCKHASH -/

/-- The number of a recent block of a chain with its history in order is set by its position. -/
theorem HistoryOk.number_getElem {chain : BlockChain} {last : RecentBlock}
    (hok : HistoryOk chain) (hlast : chain.recent.getLast? = some last) {i : Nat}
    (hi : i < chain.recent.length) :
    chain.recent[i].header.number + (chain.recent.length - 1 - i) = last.header.number := by
  have hne : chain.recent ≠ [] := by rintro h; simp [h] at hlast
  have := hok.1.number_getElem hi hne
  rw [this]
  have hl : chain.recent.getLast hne = last :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
  rw [hl]

/-- Two recent blocks with one number are one block, on a chain with its history in order. -/
theorem HistoryOk.eq_of_number {chain : BlockChain} {last : RecentBlock}
    (hok : HistoryOk chain) (hlast : chain.recent.getLast? = some last) {a b : RecentBlock}
    (ha : a ∈ chain.recent) (hb : b ∈ chain.recent) (h : a.header.number = b.header.number) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have h1 := hok.number_getElem hlast hi
  have h2 := hok.number_getElem hlast hj
  have : i = j := by omega
  subst this
  rfl

/-- BLOCKHASH reads the hash of each of the last 256 blocks before the current one. -/
theorem ancestorHash_of_historyOk {chain : BlockChain} {hashes : List Hash32} {last : RecentBlock}
    -- The chain has its history in order.
    (hok : HistoryOk chain)
    -- The last recent block of the chain is `last`.
    (hlast : chain.recent.getLast? = some last)
    -- The recent blocks of the chain give the list of hashes `hashes`.
    (hhashes : recentHashes chain.recent = .ok hashes) {n : Nat}
    -- Block `n` is before the current block, which is numbered one above the last recent block.
    (hlt : n < last.header.number + 1)
    -- The current block is at most 256 blocks above block `n`.
    (hwin : last.header.number + 1 ≤ n + 256) :
    -- The list of hashes has an entry `h` for `n`, so the fallback to 0 for a short list is unused.
    ∃ h, hashes.reverse[last.header.number + 1 - n - 1]? = some h ∧
      -- In the current block, BLOCKHASH of `n` gives `h` read as a big-endian word.
      ancestorHash hashes (last.header.number + 1) n = U256.fromBeBytes h ∧
      -- The entry for `n` is the hash of the last recent block when `n` is its number.
      ((n = last.header.number ∧ last.header.hash = .ok h) ∨
        -- Otherwise it is the parent hash of the recent block numbered `n + 1`.
        ∃ b ∈ chain.recent, b.header.number = n + 1 ∧ b.header.parentHash = h) ∧
      -- When a recent block is numbered `n`, the hash is its hash.
      ∀ b ∈ chain.recent, b.header.number = n → b.header.hash = .ok h := by
  obtain ⟨last', hlast', hlen⟩ := hok.2
  obtain rfl : last = last' := (Option.some.inj (hlast'.symm.trans hlast)).symm
  rcases recentHashes_eq_ok_iff.mp hhashes with ⟨hnil, -⟩ | ⟨l, hash, hl, hhash, hhs⟩
  · simp [hnil] at hlast
  obtain rfl : last = l := (Option.some.inj (hl.symm.trans hlast)).symm
  -- The kept blocks are the last 255 recent ones.
  have hKlen : (chain.recent.drop (chain.recent.length - 255)).length =
      min chain.recent.length 255 := by
    simp only [List.length_drop]
    omega
  -- The hashes, newest first, start with the hash of the last block.
  have hrev : hashes.reverse = hash ::
      ((chain.recent.drop (chain.recent.length - 255)).map (·.header.parentHash)).reverse := by
    rw [hhs]
    simp
  have hbh : ancestorHash hashes (last.header.number + 1) n =
      match hashes.reverse[last.header.number + 1 - n - 1]? with
      | some hash => U256.fromBeBytes hash
      | none => 0 := by
    have hc : n < last.header.number + 1 ∧ last.header.number + 1 ≤ n + 256 := ⟨hlt, hwin⟩
    simp only [ancestorHash, InAncestorWindow, recentHash?, hc, and_self, ↓reduceIte]
    rfl
  by_cases hk : last.header.number = n
  · -- The block is the last one, whose hash comes first.
    have hzero : last.header.number + 1 - n - 1 = 0 := by omega
    have hget : hashes.reverse[last.header.number + 1 - n - 1]? = some hash := by
      rw [hzero, hrev]
      rfl
    refine ⟨hash, hget, by rw [hbh, hget], .inl ⟨hk.symm, hhash⟩, fun b hb hbn => ?_⟩
    have hmem : last ∈ chain.recent := List.mem_of_mem_getLast? (by simp [hlast])
    obtain rfl := hok.eq_of_number hlast hb hmem (by omega)
    exact hhash
  · -- The block is older than the last one: its hash is the parent hash of the block after it.
    obtain ⟨k, hk⟩ : ∃ k, last.header.number - n = k + 1 :=
      ⟨last.header.number - n - 1, by omega⟩
    have hkm : k + 1 ≤ (chain.recent.drop (chain.recent.length - 255)).length := by
      rw [hKlen]
      omega
    have hi : chain.recent.length - (k + 1) < chain.recent.length := by
      rw [hKlen] at hkm
      omega
    have hnum := hok.number_getElem hlast hi
    -- The block after it is numbered `n + 1`.
    have hnum' : chain.recent[chain.recent.length - (k + 1)].header.number = n + 1 := by omega
    have hidx : last.header.number + 1 - n - 1 = k + 1 := by omega
    have hpos : (chain.recent.drop (chain.recent.length - 255)).length - 1 - k +
        (chain.recent.length - 255) = chain.recent.length - (k + 1) := by
      rw [hKlen]
      omega
    have hget : hashes.reverse[last.header.number + 1 - n - 1]? =
        some chain.recent[chain.recent.length - (k + 1)].header.parentHash := by
      rw [hidx, hrev, List.getElem?_cons_succ, List.getElem?_reverse (by simp; omega),
        List.length_map, List.getElem?_map, List.getElem?_drop, Nat.add_comm, hpos,
        List.getElem?_eq_getElem hi]
      rfl
    refine ⟨_, hget, by rw [hbh, hget], .inr ⟨_, List.getElem_mem hi, hnum', rfl⟩,
      fun b hb hbn => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hnj := hok.number_getElem hlast hj
    have hj1 : j + 1 < chain.recent.length := by omega
    obtain ⟨-, h', hh', hblockState⟩ := hok.1.linked_getElem hj1
    have hsame : chain.recent[j + 1] = chain.recent[chain.recent.length - (k + 1)] := by
      simp only [show j + 1 = chain.recent.length - (k + 1) by omega]
    rw [hsame] at hblockState
    rw [hblockState]
    exact hh'

/-! ## Along a run of blocks -/

/-- In a block numbered `current`, a chain gives BLOCKHASH the hash of each of the 256 before it. -/
def Window (chain : BlockChain) (current : Nat) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes → ∀ n, n < current → current ≤ n + 256 →
    -- For each such block number `n`, the list of hashes has an entry, and BLOCKHASH reads it.
    ∃ h, hashes.reverse[current - n - 1]? = some h ∧
      ancestorHash hashes current n = U256.fromBeBytes h ∧
      -- The entry is the hash of the last recent block when `n` is its number.
      ((∃ last, chain.recent.getLast? = some last ∧ n = last.header.number ∧
          last.header.hash = .ok h) ∨
        -- Otherwise it is the parent hash of the recent block numbered `n + 1`.
        ∃ b ∈ chain.recent, b.header.number = n + 1 ∧ b.header.parentHash = h) ∧
      -- When a recent block is numbered `n`, the entry is its hash.
      ∀ b ∈ chain.recent, b.header.number = n → b.header.hash = .ok h

/-- A block that passes its transition on a chain with its history in order has its window. -/
theorem stateTransition_window {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hok : HistoryOk chain)
    (h : stateTransition chain block checkSeal = .ok post) :
    Window chain block.header.number := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, hblockState, hnumber, -⟩ := checkBlock_link run.checksOk
  intro hashes hhashes n hlt hwin
  rw [hnumber] at hlt hwin ⊢
  obtain ⟨h, hget, hhash, hwhich, hall⟩ :=
    ancestorHash_of_historyOk hok hblockState hhashes hlt hwin
  refine ⟨h, hget, hhash, ?_, hall⟩
  rcases hwhich with ⟨hn, hh⟩ | hb
  · exact .inl ⟨parent, hblockState, hn, hh⟩
  · exact .inr hb

/-- Every block of a run has its window, on the chain that it runs on.

The chain before the first block is the given chain.

The chain before each later block is the chain after the block before it. -/
def Windows : BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  | _, [] => True
  | chain, ⟨_, block⟩ :: rest => ∃ checkSeal post,
      stateTransition chain block checkSeal = .ok post ∧ Window chain block.header.number ∧
        Windows (chain.addBlock block post) rest

/-- On a run of blocks from a chain with its history in order, every block has its window.

A run from a genesis block is such a run, by the theorem on genesis chains.

So in every block of the run, BLOCKHASH reads the hash of each of the 256 blocks before it. -/
theorem ChainRun.windows {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (hok : HistoryOk chain) : Windows chain blocks := by
  induction run with
  | nil => trivial
  | cons checkSeal transition tail ih =>
    exact ⟨checkSeal, _, transition, stateTransition_window hok transition,
      ih (stateTransition_historyOk hok transition)⟩

/-- The blocks of a run follow the last recent block of its chain as a linked list.

Each block is numbered one above the block before it and names its hash as the parent hash. -/
theorem ChainRun.linkedList {chain : BlockChain}
    -- Each block passes its transition on the chain after the blocks before it.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    -- The last recent block of the chain before the run.
    {parent : RecentBlock} (last : chain.recent.getLast? = some parent) :
    -- That block, then the recent form of each block of the run, is linked.
    LinkedList (parent :: blocks.map fun entry =>
      { fork := entry.1, header := entry.2.header, ommers := entry.2.ommers }) := by
  induction run generalizing parent with
  | nil => trivial
  | cons _ transition _ ih =>
    obtain ⟨steps, _⟩ := stateTransition_steps transition
    obtain ⟨prev, prevAt, number, hash⟩ := checkBlock_link steps.checksOk
    rw [last, Option.some.injEq] at prevAt
    subst prev
    exact ⟨⟨number, _, hash, rfl⟩, ih BlockChain.addBlock_getLast?⟩

/-! ## Too few recent blocks -/

/-- A chain with fewer recent blocks than a history in order needs gives 0 inside the window. -/
theorem ancestorHash_of_short {chain : BlockChain} {hashes : List Hash32} {last : RecentBlock}
    -- The last recent block of the chain is `last`.
    (hlast : chain.recent.getLast? = some last)
    -- The recent blocks of the chain give the list of hashes `hashes`.
    (hhashes : recentHashes chain.recent = .ok hashes)
    -- The last block is numbered `m`, and the chain keeps `k` recent blocks, with `k < min m 255`.
    (hshort : chain.recent.length < min last.header.number 255) :
    -- Block `m - k - 1` is before the next block, numbered `m + 1`.
    last.header.number - chain.recent.length - 1 < last.header.number + 1 ∧
      -- The next block is at most 256 blocks above block `m - k - 1`, inside the window.
      last.header.number + 1 ≤ last.header.number - chain.recent.length - 1 + 256 ∧
      -- The list of hashes holds no entry for it, so BLOCKHASH gives 0.
      ancestorHash hashes (last.header.number + 1)
        (last.header.number - chain.recent.length - 1) = 0 := by
  refine ⟨by omega, by omega, ancestorHash_of_length_lt ?_⟩
  rcases recentHashes_eq_ok_iff.mp hhashes with ⟨hnil, -⟩ | ⟨l, hash, -, -, hh⟩
  · simp [hnil] at hlast
  · rw [hh, List.length_append, List.length_map, List.length_drop, List.length_singleton]
    omega

/-! ## The recent blocks that a transition reads -/

/-- Keeping the last 255 recent blocks twice keeps the same blocks as keeping them once. -/
private theorem drop_drop_recent (l : List RecentBlock) :
    (l.drop (l.length - 255)).drop ((l.drop (l.length - 255)).length - 255) =
      l.drop (l.length - 255) := by
  rw [List.length_drop, show l.length - (l.length - 255) - 255 = 0 by omega, List.drop_zero]

/-- The recent hashes of the last 255 recent blocks are those of all the recent blocks. -/
private theorem recentHashes_drop_recent (l : List RecentBlock) :
    recentHashes (l.drop (l.length - 255)) = recentHashes l := by
  unfold recentHashes; rw [drop_drop_recent]

/-- From Paris, the checks of a block read the same from the last 255 recent blocks. -/
private theorem checkBlock_drop_recent (config : ChainConfig) (checkSeal : Bool)
    (l : List RecentBlock) {fork : Fork} (block : Block fork Transaction)
    (paris : .paris ≤ fork) :
    checkBlock config checkSeal (l.drop (l.length - 255)) block =
      checkBlock config checkSeal l block := by
  -- The last of the last 255 recent blocks is the last recent block: the parent.
  have hlast : (l.drop (l.length - 255)).getLast? = l.getLast? := by
    rw [List.getLast?_drop]
    split
    · cases l with
      | nil => rfl
      | cons a t => rename_i h; simp only [List.length_cons] at h; omega
    · rfl
  -- The ommer checks, which read the other recent blocks, run only before Paris.
  have hlt : ¬ fork < .paris := Std.not_lt.mpr paris
  unfold checkBlock
  simp only [hlast, hlt, ite_false]

/-- The body of a block reads only the last 255 recent blocks of its chain.

It reads them for the hashes that BLOCKHASH gives. -/
theorem runBody_drop_recent (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (overrides : BodyOverrides) (blobGasPrice : Option Nat) :
    runBody { chain with recent := chain.recent.drop (chain.recent.length - 255) } block overrides
      blobGasPrice = runBody chain block overrides blobGasPrice := by
  -- The body reads the recent blocks only through their hashes.
  simp only [runBody_unfold, recentHashes_drop_recent]

/-- From Paris, the transition of a block reads only the last 255 recent blocks of its chain.

The parent is the last of them, and a block from Paris has no ommers to check against the others.
-/
theorem stateTransition_drop_recent (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) (checkSeal : Bool) (paris : .paris ≤ fork) :
    stateTransition { chain with recent := chain.recent.drop (chain.recent.length - 255) } block
      checkSeal = stateTransition chain block checkSeal := by
  -- The checks read the same parent, and the ommer checks do not run from Paris.
  have hcheck := checkBlock_drop_recent chain.config checkSeal chain.recent block paris
  simp only [stateTransition_unfold, hcheck, runBody_drop_recent]

end EthLib.Execution.Blocks
