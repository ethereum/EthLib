module

public import EthLib.Execution.Proofs.Blocks.History
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryReads

/-!
# Proofs: the history contract and BLOCKHASH

The module compares the parent hashes stored under [EIP-2935, Block processing][eip] with BLOCKHASH.

[Yellow Paper, Appendix H.2][yp] gives BLOCKHASH a window of 256 blocks.

[eip]: https://eips.ethereum.org/EIPS/eip-2935#block-processing
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks.HistoryStorage

open EthLib.Base (Fork Hash32 U256)
open EthLib.Execution.Evm (ancestorHash)
open EthLib.Execution.State (State BlockState)
open EthLib.Execution.Transactions (Transaction)
open EthLib.Execution.Blocks.SystemContract (storageOf)

/-- The block state before any writes. -/
def blockStart (s : State) : BlockState :=
  { preState := s, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

/-- The storage words of the history contract before the next block starts. -/
def historyWords (s : State) : U256 → U256 :=
  storageOf (.ofBlock (blockStart s)) HISTORY_STORAGE_ADDRESS

variable {fork : Fork} {start chain : BlockChain} {block : Block fork Transaction}
  {allowed : BlockChain → (f : Fork) → Block f Transaction → Prop}
  {parent : RecentBlock} {checkSeal : Bool} {post : State}

/-- The block numbered `q + 1` names `hash` as its parent hash.

It is the current block or a block on a run from the start to the current chain. -/
def ParentHashOn (allowed : BlockChain → (f : Fork) → Block f Transaction → Prop)
    (start chain : BlockChain) (block : Block fork Transaction) (q : Nat) (hash : Hash32) : Prop :=
  (block.header.number = q + 1 ∧ block.header.parentHash = hash) ∨
    ∃ (c : BlockChain) (f : Fork) (b : Block f Transaction) (check : Bool) (s : State),
      start.Reaches allowed c ∧ allowed c f b ∧ stateTransition c b check = .ok s ∧
      (c.addBlock b s).Reaches allowed chain ∧
      b.header.number = q + 1 ∧ b.header.parentHash = hash

/-- An accepted block follows the last recent block and names its hash. -/
private theorem link (first : start.recent.getLast? = some parent)
    (transition : stateTransition start block checkSeal = .ok post) :
    block.header.number = parent.header.number + 1 ∧
    parent.header.hash = .ok block.header.parentHash := by
  obtain ⟨steps, -⟩ := stateTransition_steps transition
  obtain ⟨prev, last, number, hash⟩ := checkBlock_link steps.checksOk
  obtain rfl : prev = parent := Option.some.inj (last.symm.trans first)
  exact ⟨number, hash⟩

/-- A run can drop older blocks from the recent list but cannot replace them. -/
theorem recent_of_reaches
    -- The run extends the initial chain by admitted blocks.
    (run : start.Reaches allowed chain)
    -- The recent blocks are linked and cover the window of BLOCKHASH.
    (ok : HistoryOk start)
    -- The last block before the run is the parent of its first block.
    (first : start.recent.getLast? = some parent) :
    -- The reached chain still has its history in order.
    HistoryOk chain ∧
    -- Its last block is at least as high as the initial parent.
    ∃ last, chain.recent.getLast? = some last ∧ parent.header.number ≤ last.header.number ∧
      -- Each recent block that old was already in the list before the run.
      ∀ b ∈ chain.recent, b.header.number ≤ parent.header.number → b ∈ start.recent := by
  induction run generalizing parent with
  | refl => exact ⟨ok, parent, first, Nat.le_refl _, fun _ h _ => h⟩
  | @step _ _ _ b _ _ _ transition _ ih =>
    have number := (link first transition).1
    obtain ⟨kept, last, endAt, le, older⟩ :=
      ih (stateTransition_historyOk ok transition) BlockChain.addBlock_getLast?
    change b.header.number ≤ last.header.number at le
    refine ⟨kept, last, endAt, by omega, fun a mem h => ?_⟩
    have ha := older a mem (show a.header.number ≤ b.header.number by omega)
    -- Dropping a prefix cannot introduce an older block.
    rw [BlockChain.addBlock_recent] at ha
    rcases List.mem_append.mp (List.mem_of_mem_drop ha) with hmem | hmem
    · exact hmem
    · obtain rfl := List.mem_singleton.mp hmem
      change b.header.number ≤ parent.header.number at h
      omega

/-- Inside the 8191-block window, each slot holds the hash written or its initial word. -/
theorem storage_of_reaches
    -- Each admitted transition on a reachable chain writes only its parent hash.
    (step : ∀ {c : BlockChain} {f : Fork} {b : Block f Transaction} {check : Bool} {s : State},
      start.Reaches allowed c → allowed c f b → stateTransition c b check = .ok s →
      ∀ i, historyWords s i = if i = slot (b.header.number - 1)
        then U256.fromBeBytes b.header.parentHash else historyWords c.state i)
    -- The admitted transitions reach the chain before the current block.
    (run : start.Reaches allowed chain)
    -- The initial history is in order.
    (ok : HistoryOk start)
    -- Its last block is the first parent whose hash is written.
    (first : start.recent.getLast? = some parent)
    -- The current block passes its transition.
    (transition : stateTransition chain block checkSeal = .ok post)
    -- These are the hashes supplied to BLOCKHASH.
    {hashes : List Hash32} (hashesOk : recentHashes chain.recent = .ok hashes)
    -- The opening call of the current block writes its parent hash.
    {read : U256 → U256} (write : ∀ i, read i = if i = slot (block.header.number - 1)
      then U256.fromBeBytes block.header.parentHash else historyWords chain.state i)
    -- The queried number precedes the current block.
    {q : Nat} (hlt : q < block.header.number)
    -- It is at most 8191 blocks behind.
    (hwindow : block.header.number ≤ q + HISTORY_SERVE_WINDOW) :
    -- For a number written on the run, the slot holds a hash.
    (parent.header.number ≤ q → ∃ hash : Hash32, read (slot q) = U256.fromBeBytes hash ∧
      -- Within 256 blocks, BLOCKHASH gives the same word.
      (block.header.number ≤ q + 256 → ancestorHash hashes block.header.number q =
        U256.fromBeBytes hash) ∧
      -- The block numbered `q + 1` supplied the hash.
      ParentHashOn allowed start chain block q hash) ∧
    -- A number before the first write keeps its initial word.
    (q < parent.header.number → read (slot q) = historyWords start.state (slot q)) := by
  induction run generalizing parent with
  | refl =>
    obtain ⟨number, hash⟩ := link first transition
    constructor
    · intro h
      have eq : q = parent.header.number := by omega
      refine ⟨block.header.parentHash, ?_, ?_, .inl ⟨by omega, rfl⟩⟩
      · rw [write, show block.header.number - 1 = q by omega, ite_eq_left rfl]
      · -- The current parent is the last recent block.
        intro short
        rw [number] at hlt short ⊢
        obtain ⟨_, -, answer, -, atNumber⟩ :=
          ancestorHash_of_historyOk ok first hashesOk hlt short
        have mem := List.mem_of_mem_getLast? first
        rw [Except.ok.inj ((atNumber parent mem eq.symm).symm.trans hash)] at answer
        exact answer
    · intro h
      exact storage_unchanged_of_lt write (by omega) (by omega)
  | @step start chain f b s admitted check tr tail ih =>
    have number := (link first tr).1
    have after := stateTransition_historyOk ok tr
    have wrote := step (.refl _) admitted tr
    -- A chain reached by the tail is reachable from the original start.
    obtain ⟨later, before⟩ := ih (fun pre => step (.step admitted check tr pre))
      after BlockChain.addBlock_getLast? transition hashesOk write
    change b.header.number ≤ q → _ at later
    change q < b.header.number → read (slot q) = historyWords s (slot q) at before
    obtain ⟨kept, last, endAt, le, older⟩ :=
      recent_of_reaches tail after BlockChain.addBlock_getLast?
    change b.header.number ≤ last.header.number at le
    have current := (link endAt transition).1
    constructor
    · intro h
      rcases Nat.eq_or_lt_of_le h with eq | lt
      · -- The first block of the run writes the queried slot and the tail keeps it.
        refine ⟨b.header.parentHash, ?_, ?_, .inr ⟨start, f, b, check, s, .refl _, admitted,
          tr, tail, by omega, rfl⟩⟩
        · rw [before (by omega), wrote, show b.header.number - 1 = q by omega, ite_eq_left rfl]
        · intro short
          rw [current] at hlt short ⊢
          obtain ⟨hash, -, answer, which, -⟩ :=
            ancestorHash_of_historyOk kept endAt hashesOk hlt short
          rcases which with ⟨_, -⟩ | ⟨a, mem, height, hhash⟩
          · omega
          -- The recent block numbered `q + 1` can only be that first block.
          have ha := older a mem (show a.header.number ≤ b.header.number by omega)
          have same := after.eq_of_number BlockChain.addBlock_getLast? ha
            (List.mem_of_mem_getLast? BlockChain.addBlock_getLast?)
            (show a.header.number = b.header.number by omega)
          rw [← hhash, same] at answer
          exact answer
      · -- A later block supplies the hash, so extend the run before that block.
        obtain ⟨hash, stored, answer, source⟩ := later (by omega)
        refine ⟨hash, stored, answer, ?_⟩
        rcases source with cur | ⟨c, g, a, check', t, pre, rest⟩
        · exact .inl cur
        · exact .inr ⟨c, g, a, check', t, .step admitted check tr pre, rest⟩
    · -- All writes to the ring are above the query and too close to reuse its slot.
      intro h
      exact (before (by omega)).trans (storage_unchanged_of_lt wrote (by omega) (by omega))

end EthLib.Execution.Blocks.HistoryStorage
