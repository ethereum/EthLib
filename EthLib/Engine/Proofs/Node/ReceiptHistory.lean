module

public import EthLib.Engine.Proofs.Node.View
public import EthLib.Execution.Proofs.Rpc.Filter
public import EthLib.Execution.Proofs.Rpc.Receipt
import EthLib.Engine.Proofs.ForkchoiceUpdated
import EthLib.Engine.Proofs.Node.Ancestry
import EthLib.Engine.Proofs.Node.Replay

/-!
# Proofs: canonical transaction lookup and side-block receipt stability

When a node advances and a found block stays canonical, transaction lookups keep their answers.

Even if that block leaves the canonical chain after a reorg, its lookup by hash stays unchanged.

Its block receipts and every hash-scoped log filter also keep their exact answers.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Rpc
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (RecentBlock)
open EthLib.Execution.Transactions (Transaction)

variable {n later : Node} {v w : ChainView} {id : Nat} {setup : TrustedSetup} {root h : Hash32}

/-- Every record produced by mapping `validRecord` agrees with `validRecord` at its own hash. -/
private theorem validRecord_of_mem_mapM {hs : List Hash32} {rs : List BlockRecord}
    (run : hs.mapM n.validRecord = some rs) {r : BlockRecord} (mem : r ∈ rs) :
    n.validRecord r.hash = some r := by
  induction hs generalizing rs with
  | nil => simp at run; subst rs; cases mem
  | cons a hs ih =>
    rw [List.mapM_cons] at run
    cases ha : n.validRecord a with
    | none => simp [ha] at run
    | some b =>
      cases ht : hs.mapM n.validRecord with
      | none => simp [ha, ht] at run
      | some bs =>
        simp [ha, ht] at run
        subst rs
        rcases List.mem_cons.mp mem with eq | inside
        · subst r
          rw [(Node.validRecord_some ha).1]
          exact ha
        · exact ih ht inside

/-- A chain view of a node anchored above a missing parent hash. -/
private structure HistorySnapshot (n : Node) (v : ChainView) (root : Hash32) : Prop where
  view : ∃ id setup, n.chainView id setup = some v
  missing : n.blocks[root]? = none
  bottom : v.lowest.block.header.parentHash = root

/-- Extract the config and per-record `validRecord` agreement from a chain view. -/
private theorem view_config_and_records (view : n.chainView id setup = some v) :
    v.config = n.config ∧
      ∀ r ∈ v.canonical ++ v.side, n.validRecord r.hash = some r := by
  unfold Node.chainView at view
  cases hc : n.canonicalHashes.mapM n.validRecord with
  | none => simp only [hc, bind, Option.bind_none, reduceCtorEq] at view
  | some cs =>
    cases hd : (n.validHashes.filter (· ∉ n.canonicalHashes)).mapM n.validRecord with
    | none =>
      simp only [decide_not] at hd
      simp [hc, hd] at view
    | some ds =>
      by_cases empty : cs = []
      · simp only [hc, hd, bind, Option.bind_some, empty, ↓reduceDIte, reduceCtorEq] at view
      · simp only [hc, hd, bind, Option.bind_some, empty, ↓reduceDIte,
          Option.some.injEq] at view
        subst v
        refine ⟨rfl, ?_⟩
        intro r mem
        rcases List.mem_append.mp mem with hm | hm
        · exact validRecord_of_mem_mapM hc hm
        · exact validRecord_of_mem_mapM hd hm

/-- Every block record in a snapshot view is stored as a valid block in the node. -/
private theorem history_snapshot_lookup (snap : HistorySnapshot n v root) {r : BlockRecord}
    (mem : r ∈ v.canonical ++ v.side) :
    ∃ pow, n.blocks[r.hash]? = some
      { full := ⟨r.fork, r.block⟩, powTotalDifficulty := pow, validity := .valid r.postState } := by
  obtain ⟨_, _, view⟩ := snap.view
  exact Node.lookup_of_mem_chainView view mem

/-- Each canonical record in reverse order links either to the anchor parent or to its successor. -/
private theorem history_canonical_link (snap : HistorySnapshot n v root) {r : BlockRecord}
    {tail : List BlockRecord} (suffix : r :: tail <:+ v.canonical.reverse) :
    (tail = [] ∧ r.block.header.parentHash = root) ∨
      ∃ b rest, tail = b :: rest ∧ b.hash = r.block.header.parentHash := by
  obtain ⟨pre, eq⟩ := suffix
  cases tail with
  | nil =>
    have endEq := congrArg List.getLast? eq
    rw [List.getLast?_reverse, List.head?_eq_some_head v.nonempty] at endEq
    have same : r = v.lowest := by simpa [ChainView.lowest] using endEq
    exact .inl ⟨rfl, same ▸ snap.bottom⟩
  | cons b rest =>
    obtain ⟨_, _, view⟩ := snap.view
    have seq := Node.canonical_hashes_of_chainView view
    rw [← List.map_reverse, ← eq, List.map_append, List.map_cons, List.map_cons] at seq
    have here : (chainOf n.payloadTree n.forkchoice.headBlockHash)[pre.length]? =
        some r.hash := by
      rw [← seq, List.getElem?_append_right (by simp)]
      simp
    have next : (chainOf n.payloadTree n.forkchoice.headBlockHash)[pre.length + 1]? =
        some b.hash := by
      rw [← seq, List.getElem?_append_right (by simp)]
      simp
    obtain ⟨a, payload, found, read, parent⟩ := getElem?_succ_chainOf next
    rw [here, Option.some.injEq] at found
    subst a
    obtain ⟨pow, saved⟩ := history_snapshot_lookup snap (r := r) (List.mem_append_left _ (by
      rw [← List.mem_reverse, ← eq]
      simp))
    rw [Node.payloadTree_lookup, saved, Option.map_some, Option.some.injEq] at read
    subst payload
    exact .inr ⟨b, rest, rfl, parent⟩

/-- The head of any suffix of the reversed canonical chain belongs to the view's records. -/
private theorem mem_of_canonical_reverse_suffix {a : BlockRecord} {xs : List BlockRecord}
    (s : a :: xs <:+ v.canonical.reverse) : a ∈ v.canonical ++ v.side :=
  List.mem_append_left _ (List.mem_reverse.mp (s.subset (List.mem_cons_self ..)))

/-- A canonical suffix whose head points to the missing anchor parent has no further records. -/
private theorem suffix_nil_of_parent_eq_root (snap : HistorySnapshot n v root) {a : BlockRecord}
    {xs : List BlockRecord} (s : a :: xs <:+ v.canonical.reverse)
    (p : a.block.header.parentHash = root) : xs = [] := by
  rcases history_canonical_link snap s with h | ⟨b, rest, rfl, hb⟩
  · exact h.1
  obtain ⟨_, seen⟩ := history_snapshot_lookup snap
    (mem_of_canonical_reverse_suffix ((List.suffix_cons _ _).trans s))
  rw [hb, p, snap.missing] at seen
  contradiction

/-- Adjacent records in a reversed canonical suffix match parent hash to child hash. -/
private theorem next_hash_eq_parentHash (snap : HistorySnapshot n v root) {a b : BlockRecord}
    {xs : List BlockRecord} (s : a :: b :: xs <:+ v.canonical.reverse) :
    b.hash = a.block.header.parentHash := by
  rcases history_canonical_link snap s with ⟨bad, _⟩ | ⟨c, rest, e, hc⟩
  · contradiction
  cases e
  exact hc

/-- Two snapshots that agree on records by hash share the entire canonical prefix below a hash. -/
private theorem canonical_suffix_eq
    -- The earlier snapshot is rooted above the missing anchor parent.
    (left : HistorySnapshot n v root)
    -- The later snapshot is rooted above the same missing anchor parent.
    (right : HistorySnapshot later w root)
    -- Records with the same hash are identical across the two views.
    (agree : ∀ a ∈ v.canonical ++ v.side, ∀ b ∈ w.canonical ++ w.side,
      a.hash = b.hash → a = b)
    {a b : BlockRecord} {xs ys : List BlockRecord}
    -- Both views contain reversed canonical suffixes starting at matching hashes.
    (l : a :: xs <:+ v.canonical.reverse) (r : b :: ys <:+ w.canonical.reverse)
    -- The heads of both suffixes share the same block hash.
    (eq : a.hash = b.hash) :
    -- The two reversed canonical suffixes are identical.
    a :: xs = b :: ys := by
  induction xs generalizing a b ys with
  | nil =>
    have ab := agree a (mem_of_canonical_reverse_suffix l)
      b (mem_of_canonical_reverse_suffix r) eq
    subst b
    rcases history_canonical_link left l with ⟨_, p⟩ | ⟨_, _, bad, _⟩
    · rw [suffix_nil_of_parent_eq_root right r p]
    contradiction
  | cons c xs ih =>
    have ab := agree a (mem_of_canonical_reverse_suffix l)
      b (mem_of_canonical_reverse_suffix r) eq
    subst b
    cases ys with
    | nil =>
      rcases history_canonical_link right r with ⟨_, p⟩ | ⟨_, _, bad, _⟩
      · have := suffix_nil_of_parent_eq_root left l p
        contradiction
      contradiction
    | cons d ys =>
      exact congrArg (List.cons a) (ih ((List.suffix_cons _ _).trans l)
        ((List.suffix_cons _ _).trans r)
        ((next_hash_eq_parentHash left l).trans (next_hash_eq_parentHash right r).symm))

/-- Finding a transaction is preserved whenever its block remains canonical in the later view. -/
private theorem findTransaction_preserved
    -- The earlier snapshot is rooted above the missing anchor parent.
    (left : HistorySnapshot n v root)
    -- The later snapshot is rooted above the same missing anchor parent.
    (right : HistorySnapshot later w root)
    -- Records with the same hash are identical across the two views.
    (agree : ∀ a ∈ v.canonical ++ v.side, ∀ b ∈ w.canonical ++ w.side,
      a.hash = b.hash → a = b)
    {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The earlier view finds the transaction in record `r`.
    (found : v.findTransaction h = some (r, tx, i))
    -- The later view still holds `r`'s hash on its canonical chain.
    (kept : ∃ b ∈ w.canonical, b.hash = r.hash) :
    -- The later view finds the exact same record, transaction, and index.
    w.findTransaction h = some (r, tx, i) := by
  unfold ChainView.findTransaction at found ⊢
  obtain ⟨xs, a, us, lv, hf, early⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨p, _, ep⟩ := Option.map_eq_some_iff.mp hf
  cases ep
  obtain ⟨b, hb, eq⟩ := kept
  obtain ⟨ys, vs, lw⟩ := List.append_of_mem hb
  have l : r :: xs.reverse <:+ v.canonical.reverse := ⟨us.reverse, by simp [lv]⟩
  have s : b :: ys.reverse <:+ w.canonical.reverse := ⟨vs.reverse, by simp [lw]⟩
  have same : r = b ∧ xs = ys := by
    simpa using canonical_suffix_eq left right agree l s eq.symm
  obtain ⟨rfl, rfl⟩ := same
  exact List.findSome?_eq_some_iff.mpr ⟨xs, r, vs, lw, hf, early⟩

/-- Looking up a member record by its hash returns that exact record. -/
private theorem byHash_of_mem_chainView (view : n.chainView id setup = some v) {a : BlockRecord}
    (mem : a ∈ v.canonical ++ v.side) : v.byHash a.hash = some a := by
  unfold ChainView.byHash
  cases e : (v.canonical ++ v.side).find? (·.hash == a.hash) with
  | none => exact False.elim ((List.find?_eq_none.mp e) a mem (by simp))
  | some b =>
    have eq : b.hash = a.hash := by simpa using List.find?_some e
    have hb := (view_config_and_records view).2 b (List.mem_of_find?_eq_some e)
    rw [eq] at hb
    exact hb.symm.trans ((view_config_and_records view).2 a mem)

/-- Hash-pinned block receipts reduce to the record's receipt infos under the view's config. -/
private theorem blockReceipts_of_byHash {r : BlockRecord} (read : v.byHash r.hash = some r) :
    v.blockReceipts (.hash r.hash false) = (some <$> r.receiptInfos v.config) := by
  simp only [ChainView.blockReceipts, ChainView.resolve, read, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

/-- A hash-pinned log filter selects the single matching block record. -/
private theorem filterBlocks_of_byHash {r : BlockRecord} (read : v.byHash r.hash = some r)
    {f : Rpc.Filter} (eq : f.blocks = .hash r.hash) :
    v.filterBlocks f.blocks = .ok [r] := by
  simp only [eq, ChainView.filterBlocks, read]

/-- Shared record, config, and canonical-prefix facts across two reachable node views. -/
private theorem receipt_history_core {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post : State.State} {total : Nat} {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i)) :
    -- Both views resolve the record by hash, share config, and preserve canonical hits.
    v.byHash r.hash = some r ∧
    w.byHash r.hash = some r ∧
    w.config = v.config ∧
    ((∃ b ∈ w.canonical, b.hash = r.hash) → w.findTransaction txid = some (r, tx, i)) := by
  have left : HistorySnapshot n v anchor.header.parentHash :=
    ⟨⟨id, setup, first⟩, run.lookup_eq_none boundary, oldBase⟩
  have right : HistorySnapshot later w anchor.header.parentHash :=
    ⟨⟨id, setup, last⟩, boundary, newBase⟩
  have valid : ∀ a ∈ v.canonical ++ v.side, n.validPostState a.hash = some a.postState := by
    intro a ha
    obtain ⟨_, saved⟩ := history_snapshot_lookup left ha
    exact Node.validPostState_eq_some_iff.mpr ⟨_, saved, rfl⟩
  have agree : ∀ a ∈ v.canonical ++ v.side, ∀ b ∈ w.canonical ++ w.side,
      a.hash = b.hash → a = b := by
    intro a ha b hb eq
    have stable := Node.Reachable.validRecord_eq init prefixRun run boundary (valid a ha)
    rw [(view_config_and_records first).2 a ha, eq, (view_config_and_records last).2 b hb] at stable
    exact Option.some.inj stable.symm
  have mem : r ∈ v.canonical ++ v.side :=
    List.mem_append_left _ (ChainView.findTransaction_some found).1
  obtain ⟨b, hb, eq⟩ := Node.mem_chainView_of_validPostState last
    (run.validPostState (valid r mem))
  have rb := agree r mem b hb eq.symm
  subst b
  have old := byHash_of_mem_chainView first mem
  have new := byHash_of_mem_chainView last hb
  have cfgEq : w.config = v.config :=
    (view_config_and_records last).1.trans (run.config.trans (view_config_and_records first).1.symm)
  exact ⟨old, new, cfgEq, fun kept => findTransaction_preserved left right agree found kept⟩

/-- Transaction lookup keeps its match whenever its block remains canonical in a later view. -/
theorem Node.Reachable.findTransaction_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i))
    -- The block containing that transaction remains canonical in the later view.
    (kept : ∃ b ∈ w.canonical, b.hash = r.hash) :
    -- The later view finds the exact same block record, transaction, and index.
    w.findTransaction txid = some (r, tx, i) :=
  (receipt_history_core init prefixRun run boundary first last oldBase newBase txid found).2.2.2
    kept

/-- A transaction receipt keeps its answer whenever its block remains canonical in a later view. -/
theorem Node.Reachable.transactionReceipt_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i))
    -- The block containing that transaction remains canonical in the later view.
    (kept : ∃ b ∈ w.canonical, b.hash = r.hash) :
    -- Both views return the exact same transaction receipt.
    w.transactionReceipt txid = v.transactionReceipt txid := by
  have ⟨_, _, cfgEq, pres⟩ :=
    receipt_history_core init prefixRun run boundary first last oldBase newBase txid found
  have same := pres kept
  simp only [ChainView.transactionReceipt, same, found, cfgEq]

/-- Transaction-by-hash lookup keeps its answer whenever its block stays canonical later. -/
theorem Node.Reachable.transactionByHash_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i))
    -- The block containing that transaction remains canonical in the later view.
    (kept : ∃ b ∈ w.canonical, b.hash = r.hash) :
    -- Both views return the exact same transaction-by-hash result.
    w.transactionByHash txid = v.transactionByHash txid := by
  have ⟨_, _, _, pres⟩ :=
    receipt_history_core init prefixRun run boundary first last oldBase newBase txid found
  have same := pres kept
  simp only [ChainView.transactionByHash, same, found]

/-- The block containing a found transaction remains readable by hash even after a reorg. -/
theorem Node.Reachable.byHash_eq_of_findTransaction {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i)) :
    -- The later view still resolves that block record by hash.
    w.byHash r.hash = some r :=
  (receipt_history_core init prefixRun run boundary first last oldBase newBase txid found).2.1

/-- Hash-pinned block receipts for a found transaction's block survive later steps and reorgs. -/
theorem Node.Reachable.blockReceipts_hash_eq_of_findTransaction {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i)) :
    -- Both views return the exact same block receipts for that block hash.
    w.blockReceipts (.hash r.hash false) = v.blockReceipts (.hash r.hash false) := by
  have ⟨old, new, cfgEq, _⟩ :=
    receipt_history_core init prefixRun run boundary first last oldBase newBase txid found
  rw [blockReceipts_of_byHash old, blockReceipts_of_byHash new, cfgEq]

/-- Hash-scoped log filters for a found transaction's block survive later steps and reorgs. -/
theorem Node.Reachable.getLogs_hash_eq_of_findTransaction {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node exposes a chain view.
    (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The transaction hash queried in the earlier view.
    (txid : Hash32) {r : BlockRecord} {tx : Transaction} {i : Nat}
    -- The transaction is found in the earlier view.
    (found : v.findTransaction txid = some (r, tx, i))
    -- The filter targets that block by hash.
    (f : Rpc.Filter) (target : f.blocks = .hash r.hash) :
    -- Both views return the exact same logs for the filter.
    w.getLogs f = v.getLogs f := by
  have ⟨old, new, cfgEq, _⟩ :=
    receipt_history_core init prefixRun run boundary first last oldBase newBase txid found
  unfold ChainView.getLogs
  rw [filterBlocks_of_byHash old target, filterBlocks_of_byHash new target]
  simp only [bind, Except.bind, ChainView.matchingLogs, cfgEq]

end EthLib.Engine
