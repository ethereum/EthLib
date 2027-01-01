module

public import EthLib.Engine.Proofs.Node.View
public import EthLib.Execution.Rpc.Methods
import EthLib.Engine.Proofs.Node.Replay
import EthLib.Engine.Proofs.Node.ValidView
import EthLib.Execution.Proofs.Rpc.Filter

/-!
# Proofs: block and receipt lookups of a node across later steps

A block in the view of a node reached from a starting block keeps its lookup by hash later on.

So do its receipts for a hash query without the canonical flag, and its hash-pinned logs.

This holds even after a reorg takes the block off the canonical chain.

A transaction of a canonical block keeps its lookup and its receipt while its block stays canonical.

It assumes that the later node knows no block under the parent hash of the starting block.
-/

public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Rpc
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (RecentBlock)
open EthLib.Execution.Transactions (Transaction)

variable {n later : Node} {v w : ChainView} {id id' : Nat} {setup setup' : TrustedSetup}
  {h : Hash32}

/-- A view finds each of its blocks by the block's hash. -/
private theorem byHash_of_mem_chainView (view : n.chainView id setup = some v) {a : BlockRecord}
    (mem : a ∈ v.canonical ++ v.side) : v.byHash a.hash = some a := by
  unfold ChainView.byHash
  cases e : (v.canonical ++ v.side).find? (·.hash == a.hash) with
  | none => exact False.elim ((List.find?_eq_none.mp e) a mem (by simp))
  | some b =>
    have eq : b.hash = a.hash := by simpa using List.find?_some e
    have hb := Node.validRecord_of_mem_chainView view (List.mem_of_find?_eq_some e)
    rw [eq] at hb
    exact hb.symm.trans (Node.validRecord_of_mem_chainView view mem)

/-- Two views of reachable nodes hold the same record under each hash they share. -/
private theorem records_agree {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post : State.State} {total : Nat} {start : Node}
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    (prefixRun : Node.Reachable start n) (run : Node.Reachable n later)
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    (first : n.chainView id setup = some v) (last : later.chainView id' setup' = some w) :
    ∀ a ∈ v.canonical ++ v.side, ∀ b ∈ w.canonical ++ w.side, a.hash = b.hash → a = b := by
  intro a ha b hb eq
  obtain ⟨_, saved⟩ := Node.lookup_of_mem_chainView first ha
  have stable := Node.Reachable.validRecord_eq init prefixRun run boundary
    (Node.validPostState_eq_some_iff.mpr ⟨_, saved, rfl⟩)
  rw [Node.validRecord_of_mem_chainView first ha, eq,
    Node.validRecord_of_mem_chainView last hb] at stable
  exact Option.some.inj stable.symm

/-- Two views of reachable nodes read the same chain config. -/
private theorem config_eq_of_reachable (run : Node.Reachable n later)
    (first : n.chainView id setup = some v) (last : later.chainView id' setup' = some w) :
    w.config = v.config :=
  (Node.config_of_chainView last).trans
    (run.config.trans (Node.config_of_chainView first).symm)

/-- A block that a view finds by hash is found, as the same record, in every later view.

This holds even when a reorg takes the block off the canonical chain.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.byHash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post : State.State} {total : Nat} {start : Node} {r : BlockRecord}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the block `r` under the hash `h`.
    (found : v.byHash h = some r) :
    -- The later view finds the same block under that hash.
    w.byHash h = some r := by
  have mem : r ∈ v.canonical ++ v.side := List.mem_of_find?_eq_some found
  have hash : r.hash = h := by simpa using List.find?_some found
  subst h
  obtain ⟨_, saved⟩ := Node.lookup_of_mem_chainView first mem
  obtain ⟨b, hb, eq⟩ := Node.mem_chainView_of_validPostState last
    (run.validPostState (Node.validPostState_eq_some_iff.mpr ⟨_, saved, rfl⟩))
  obtain rfl := records_agree init prefixRun run boundary first last r mem b hb eq.symm
  exact byHash_of_mem_chainView last hb

/-- The receipts of a block pinned by hash, without the canonical flag, never change later.

This holds even when a reorg takes the block off the canonical chain.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.blockReceipts_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post : State.State} {total : Nat} {start : Node} {r : BlockRecord}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the block `r` under the hash `h`.
    (found : v.byHash h = some r) :
    -- Both views return the same receipts, or the same error, for that hash.
    w.blockReceipts (.hash h false) = v.blockReceipts (.hash h false) := by
  simp only [ChainView.blockReceipts, ChainView.resolve, found,
    Node.Reachable.byHash_eq init prefixRun run boundary first last found,
    config_eq_of_reachable run first last, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The logs of a filter that pins a block by hash never change later.

This holds even when a reorg takes the block off the canonical chain.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.getLogs_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post : State.State} {total : Nat} {start : Node} {r : BlockRecord}
    {f : Rpc.Filter}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the block `r` under the hash `h`.
    (found : v.byHash h = some r)
    -- The filter reads the block of `h`.
    (target : f.blocks = .hash h) :
    -- Both views return the same logs, or the same error, for the filter.
    w.getLogs f = v.getLogs f :=
  ChainView.getLogs_hash_eq_of_byHash_eq (config_eq_of_reachable run first last) target
    ((Node.Reachable.byHash_eq init prefixRun run boundary first last found).trans found.symm)

/-- Two lists of blocks, each from one view, with the same hashes are the same list. -/
private theorem eq_of_map_hash_eq
    (agree : ∀ a ∈ v.canonical ++ v.side, ∀ b ∈ w.canonical ++ w.side, a.hash = b.hash → a = b) :
    ∀ {xs ys : List BlockRecord}, (∀ a ∈ xs, a ∈ v.canonical ++ v.side) →
      (∀ b ∈ ys, b ∈ w.canonical ++ w.side) → xs.map (·.hash) = ys.map (·.hash) → xs = ys
  | [], [], _, _, _ => rfl
  | a :: xs, b :: ys, inV, inW, eq => by
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [agree a (inV a List.mem_cons_self) b (inW b List.mem_cons_self) eq.1,
      eq_of_map_hash_eq agree (fun x hx => inV x (List.mem_cons_of_mem _ hx))
        (fun y hy => inW y (List.mem_cons_of_mem _ hy)) eq.2]

/-- Finding a transaction keeps its answer while its block stays canonical in a later view.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.findTransaction_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node} {r : BlockRecord} {tx : Transaction} {index : Nat}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the transaction of hash `h` in the block `r`, at `index`.
    (found : v.findTransaction h = some (r, tx, index))
    -- The block `r` is still canonical in the later view.
    (kept : (w.canonicalByHash r.hash).isSome) :
    -- The later view finds the same block, transaction and index.
    w.findTransaction h = some (r, tx, index) := by
  have agree := records_agree init prefixRun run boundary first last
  unfold ChainView.findTransaction at found ⊢
  obtain ⟨below, a, above, split, hit, early⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨p, _, ep⟩ := Option.map_eq_some_iff.mp hit
  cases ep
  obtain ⟨b, held⟩ := Option.isSome_iff_exists.mp kept
  have hb : b ∈ w.canonical := List.mem_of_find?_eq_some held
  have eq : b.hash = r.hash := by simpa using List.find?_some held
  obtain ⟨below', above', split'⟩ := List.append_of_mem hb
  -- Below a block, both canonical chains are the walk from it, which the later node keeps.
  have walkOld := Node.Reachable.ancestors_eq_take_canonical init prefixRun
    (run.lookup_eq_none boundary) first split (below.length + below'.length + 1)
  have walkNew := Node.Reachable.ancestors_eq_take_canonical init (prefixRun.trans run) boundary
    last split' (below.length + below'.length + 1)
  obtain ⟨_, saved⟩ := Node.lookup_of_mem_chainView first
    (List.mem_append_left _ (split ▸ List.mem_append_right _ List.mem_cons_self))
  have kept := run.keeps.ancestors_eq
    (prefixRun.validParents (Node.validParents_of_ofAnchor init)) boundary
    (below.length + below'.length + 1) (Node.validPostState_eq_some_iff.mpr ⟨_, saved, rfl⟩)
  rw [walkOld, ← eq, walkNew, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
    at kept
  -- The block, then the blocks below it, are all blocks of the canonical chain.
  have inChain {c : BlockRecord} {xs ys : List BlockRecord} {x : BlockRecord}
      (hx : x ∈ c :: xs.reverse) : x ∈ xs ++ c :: ys := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_reverse.mp hx)
  have inV : ∀ x ∈ r :: below.reverse, x ∈ v.canonical ++ v.side := fun x hx =>
    List.mem_append_left _ (split ▸ inChain hx)
  have inW : ∀ x ∈ b :: below'.reverse, x ∈ w.canonical ++ w.side := fun x hx =>
    List.mem_append_left _ (split' ▸ inChain hx)
  obtain ⟨rfl, same⟩ := List.cons.inj (eq_of_map_hash_eq agree inV inW kept.symm)
  rw [← List.reverse_inj.mp same] at split'
  exact List.findSome?_eq_some_iff.mpr ⟨below, r, above', split', hit, early⟩

/-- A transaction receipt keeps its answer while its block stays canonical in a later view.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.transactionReceipt_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node} {r : BlockRecord} {tx : Transaction} {index : Nat}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the transaction of hash `h` in the block `r`, at `index`.
    (found : v.findTransaction h = some (r, tx, index))
    -- The block `r` is still canonical in the later view.
    (kept : (w.canonicalByHash r.hash).isSome) :
    -- Both views return the same receipt, or the same error, for that hash.
    w.transactionReceipt h = v.transactionReceipt h := by
  simp only [ChainView.transactionReceipt, found, config_eq_of_reachable run first last,
    Node.Reachable.findTransaction_eq_of_canonical init prefixRun run boundary first last found
      kept]

/-- A transaction lookup by hash keeps its answer while its block stays canonical in a later view.

It assumes that the later node knows no block under the parent hash of the starting block. -/
theorem Node.Reachable.transactionByHash_eq_of_canonical {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post : State.State} {total : Nat}
    {start : Node} {r : BlockRecord} {tx : Transaction} {index : Nat}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the anchor's parent hash, which would close a cycle.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The earlier node has the view `v`.
    (first : n.chainView id setup = some v)
    -- The later node has the view `w`, under any network ID and trusted setup.
    (last : later.chainView id' setup' = some w)
    -- The earlier view finds the transaction of hash `h` in the block `r`, at `index`.
    (found : v.findTransaction h = some (r, tx, index))
    -- The block `r` is still canonical in the later view.
    (kept : (w.canonicalByHash r.hash).isSome) :
    -- Both views return the same transaction, or the same error, for that hash.
    w.transactionByHash h = v.transactionByHash h := by
  simp only [ChainView.transactionByHash, found,
    Node.Reachable.findTransaction_eq_of_canonical init prefixRun run boundary first last found
      kept]

end EthLib.Engine
