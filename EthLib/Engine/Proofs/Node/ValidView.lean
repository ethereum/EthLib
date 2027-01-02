module

public import EthLib.Engine.Proofs.Node.View
import all EthLib.Engine.Proofs.Node.Ancestry
import all EthLib.Engine.Proofs.Node.ReplayRuns
import all EthLib.Engine.Proofs.Node.View
import EthLib.Execution.Proofs.Blocks.History
import EthLib.Execution.Proofs.Rpc.View

/-!
# Proofs: the chain view of a reachable execution node is valid

A node reached from a starting block gives a valid RPC view.

Each later block ran on the last 255 blocks to its parent, which hold every hash it can read.

BLOCKHASH reads only the 256 most recent block hashes ([Yellow Paper][yp], Appendix H.2).

The head is valid, since the [forkchoice update][paris] applies only to a valid head.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[paris]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc (BlockRecord ChainView)
open EthLib.Execution.State (State stateRoot)

namespace Node

variable {node : Node} {anchor : RecentBlock} {initial : State}

/-! ## The walk from a valid block -/

/-- The numbers decrease on the way back to the anchor, so the walk never repeats a hash. -/
private theorem Runs.ancestors_nodup_number_le
    -- Each valid block is the anchor or has passed the transition on its parent.
    (runs : node.Runs anchor initial)
    -- The node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- Start at a valid block with any fuel.
    {hash : Hash32} {b : KnownBlock} {post : State} (fuel : Nat)
    -- The node stores the block at this hash.
    (hb : node.blocks[hash]? = some b)
    -- It marks the block valid with the state after it.
    (hv : b.validity = .valid post) :
    -- The hashes on the walk are distinct.
    (ancestors node.payloadTree fuel hash).Nodup ∧
      -- No block on the walk has a higher number than the first.
      ∀ x ∈ ancestors node.payloadTree fuel hash, ∀ c, node.blocks[x]? = some c →
        c.toRecentBlock.header.number ≤ b.toRecentBlock.header.number := by
  induction fuel generalizing hash b post with
  | zero => simp [ancestors]
  | succ fuel ih =>
    simp only [ancestors, payloadTree_lookup, hb, Option.map_some]
    have tail : (ancestors node.payloadTree fuel b.toKnownPayload.parentHash).Nodup ∧
        ∀ x ∈ ancestors node.payloadTree fuel b.toKnownPayload.parentHash,
          ∀ c, node.blocks[x]? = some c →
            c.toRecentBlock.header.number < b.toRecentBlock.header.number := by
      rcases runs hash b post hb hv with ⟨before, hp, -, hst⟩ | ⟨ha, -⟩
      · obtain ⟨p, hlookup, hvalid⟩ := validPostState_eq_some_iff.mp hp
        obtain ⟨nd, bound⟩ := ih hlookup hvalid
        -- The last recent block checked by the transition is the stored parent.
        obtain ⟨run, -⟩ := stateTransition_steps hst
        obtain ⟨parent, last, number, -⟩ := checkBlock_link run.checksOk
        rw [(chainAt_last before hlookup).1, Option.some.injEq] at last
        subst parent
        exact ⟨nd, fun x hx c hc => Nat.lt_of_le_of_lt (bound x hx c hc)
          (Nat.lt_of_succ_le number.ge)⟩
      · rw [show b.toKnownPayload.parentHash = anchor.header.parentHash from
          congrArg (fun r : RecentBlock => r.header.parentHash) ha, ancestors_of_lookup_none root]
        simp
    refine ⟨List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _) (tail.2 hash h b hb), tail.1⟩, ?_⟩
    intro x hx c hc
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hb] at hc
      cases hc
      exact Nat.le_refl _
    · exact (tail.2 x hx c hc).le

/-- A walk of any length from a valid block gives the first hashes of its whole chain. -/
private theorem Runs.ancestors_eq_take_chainOf (runs : node.Runs anchor initial)
    (root : node.blocks[anchor.header.parentHash]? = none)
    {hash : Hash32} {post : State} (hs : node.validPostState hash = some post) (n : Nat) :
    ancestors node.payloadTree n hash = (chainOf node.payloadTree hash).take n := by
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp hs
  let fuel := node.payloadTree.size + n
  -- Even with extra fuel the walk visits at most as many blocks as the tree holds.
  have nd := (runs.ancestors_nodup_number_le root fuel hb hv).1
  have bound := ByHash.length_le_size (m := node.payloadTree) nd fun _ hx =>
    Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_iff_exists.mpr (lookup_of_mem_ancestors hx))
  unfold chainOf
  rw [ancestors_eq_take_of_le _ hash (Nat.le_add_left n _),
    ancestors_eq_take_of_le _ hash (fuel := node.payloadTree.size) (Nat.le_add_right _ n),
    List.take_of_length_le bound]

/-! ## The chain before a canonical block -/

variable {networkId : Nat} {setup : TrustedSetup} {v : ChainView} {checkSeal : Bool}

/-- Looking up the hashes of a canonical prefix recovers its recent blocks in order. -/
private theorem lookup_hashes_eq_recent (view : node.chainView networkId setup = some v)
    (rs : List BlockRecord) (mem : ∀ r ∈ rs, r ∈ v.canonical) :
    (rs.map (·.hash)).filterMap (fun x => (node.blocks[x]?).map (·.toRecentBlock)) =
      rs.map BlockRecord.recent := by
  rw [List.filterMap_map, ← List.filterMap_eq_map']
  refine filterMap_congr fun r hr => ?_
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view (List.mem_append_left _ (mem r hr))
  simp only [Function.comp_apply, hb, Option.map_some]
  rfl

/-- The parent is the previous record, and its recent blocks are the last 255 records to it. -/
private theorem canonical_parent
    -- The node returns the view.
    (view : node.chainView networkId setup = some v)
    -- With any fuel the walk from the head reads the canonical hashes, newest first.
    (walk : ∀ n, ancestors node.payloadTree n node.forkchoice.headBlockHash =
      (v.canonical.map (·.hash)).reverse.take n)
    -- The canonical block at index i has a successor.
    (i : Nat) (hi : i + 1 < v.canonical.length) :
    -- The successor names the block as its parent.
    v.canonical[i + 1].block.header.parentHash = v.canonical[i].hash ∧
      -- The recent blocks at the parent are the last 255 records of this prefix, or all if fewer.
      node.recentTo v.canonical[i].hash =
        ((v.canonical.take (i + 1)).map BlockRecord.recent).drop (i + 1 - 255) := by
  have prev : i < v.canonical.length := by omega
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view
    (List.mem_append_left _ (List.getElem_mem hi))
  -- Split the walk at the successor and continue at its parent.
  have split : (v.canonical.map (·.hash)).reverse =
      ((v.canonical.drop (i + 2)).map (·.hash)).reverse ++ v.canonical[i + 1].hash ::
        ((v.canonical.take (i + 1)).map (·.hash)).reverse := by
    conv => lhs; rw [← List.take_append_drop (i + 1) v.canonical, List.drop_eq_getElem_cons hi]
    simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  have tail : ∀ n, ancestors node.payloadTree n v.canonical[i + 1].block.header.parentHash =
      ((v.canonical.take (i + 1)).map (·.hash)).reverse.take n :=
    ancestors_parentHash_eq_take (tree := node.payloadTree) (start := node.forkchoice.headBlockHash)
      (hash := v.canonical[i + 1].hash) (left := ((v.canonical.drop (i + 2)).map (·.hash)).reverse)
      (by rw [payloadTree_lookup, hb]; rfl) (fun n => by rw [walk, split])
  -- One step identifies the parent hash.
  have link : v.canonical[i + 1].block.header.parentHash = v.canonical[i].hash := by
    have h := tail 1
    rw [List.take_succ_eq_append_getElem prev, List.map_append, List.reverse_append] at h
    cases hp : node.payloadTree[v.canonical[i + 1].block.header.parentHash]? <;>
      simp [ancestors, hp] at h
    exact h
  refine ⟨link, ?_⟩
  -- Reverse the bounded walk to put the records back in execution order.
  rw [recentTo, ← link, tail, List.take_reverse, List.filterMap_reverse, List.reverse_reverse,
    List.length_map, List.length_take, Nat.min_eq_left hi.le, ← List.map_drop,
    lookup_hashes_eq_recent view _ (fun _ h => List.mem_of_mem_take (List.mem_of_mem_drop h)),
    List.map_drop]

/-- The view has no earlier history and no pending block. -/
theorem history_pending_of_chainView
    (view : node.chainView networkId setup = some v) :
    v.history = [] ∧ v.pending = none := by
  obtain ⟨hc, hs⟩ := mapM_of_chainView view
  unfold chainView at view
  simp only [hc, hs, Option.bind_eq_bind, Option.bind_some, v.nonempty, ↓reduceDIte,
    Option.some.injEq] at view
  exact ⟨congrArg ChainView.history view.symm, congrArg ChainView.pending view.symm⟩

/-- The state and the body of a valid record come from the transition on the full prefix. -/
private theorem Runs.follows
    -- Each valid block is the anchor or has passed the transition on its parent.
    (runs : node.Runs anchor initial)
    -- The anchor has no known parent.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The node returns the view.
    (view : node.chainView networkId setup = some v)
    -- The canonical record at index i has a successor.
    (i : Nat) (hi : i + 1 < v.canonical.length)
    -- The first record is the parent of the second.
    (link : v.canonical[i + 1].block.header.parentHash = v.canonical[i].hash)
    -- The node uses the last 255 records of the prefix through the parent.
    (recent : node.recentTo v.canonical[i].hash =
      ((v.canonical.take (i + 1)).map BlockRecord.recent).drop (i + 1 - 255)) :
    -- The second record follows the first, with or without a seal check.
    ChainView.Follows (v.chainAt i (by omega)) checkSeal v.canonical[i + 1] := by
  have cfg := config_of_chainView view
  obtain ⟨hist, -⟩ := history_pending_of_chainView view
  have prev : i < v.canonical.length := by omega
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view (List.mem_append_left _ (List.getElem_mem hi))
  obtain ⟨_, hp⟩ := lookup_of_mem_chainView view (List.mem_append_left _ (List.getElem_mem prev))
  have parent : node.validPostState v.canonical[i + 1].block.header.parentHash =
      some v.canonical[i].postState := by simp [link, validPostState, hp]
  rcases runs _ _ _ hb rfl with ⟨before, hs, paris, hst⟩ | ⟨ha, -⟩
  · simp only at hs paris hst
    rw [parent, Option.some.injEq] at hs
    subst before
    -- The record in the view is the one obtained by running this body on this parent.
    obtain ⟨hash, -, hr⟩ := exists_of_mem_mapM (mapM_of_chainView view).1 (List.getElem_mem hi)
    obtain ⟨rfl, -⟩ := validRecord_some hr
    simp only [validRecord, hb, parent] at hr
    have body := toOption_eq_some hr
    let chain := v.chainAt i prev
    have eq : node.chainAt v.canonical[i + 1].block.header.parentHash v.canonical[i].postState =
        { chain with recent := chain.recent.drop (chain.recent.length - 255) } := by
      simp only [chainAt, chain, ChainView.chainAt, link, cfg, hist, List.nil_append, recent,
        List.length_map, List.length_take, Nat.min_eq_left hi.le]
    -- From Paris both read only this suffix: its 255 parent hashes and last hash feed BLOCKHASH.
    rw [eq, stateTransition_drop_recent _ _ _ paris] at hst
    rw [eq] at body
    simp only [BlockRecord.ofRun, runBody_drop_recent] at body
    -- From Paris the seal check reads nothing.
    have sealed := (stateTransition_seal_of_paris_le _ _ checkSeal paris).trans hst
    exact ChainView.follows_of_ofRun sealed body
  · -- The anchor cannot follow another record because its parent is unknown.
    have h := congrArg (fun r : RecentBlock => r.header.parentHash) ha
    change v.canonical[i + 1].block.header.parentHash = anchor.header.parentHash at h
    rw [← h, link, hp] at root
    cases root

/-! ## Validity of the view -/

variable {config : ChainConfig} {transition : TransitionConfiguration} {total : Nat} {start : Node}

/-- Every record has its active fork and the state root of its header. -/
private theorem Runs.fork_stateRoot
    -- Each valid block is the anchor or has passed the transition on its parent.
    (runs : node.Runs anchor initial)
    -- The anchor has its active fork.
    (fork : node.config.activeFork anchor.header.number anchor.header.timestamp.toNat =
      some anchor.fork)
    -- Its header commits to the initial state.
    (state : stateRoot keccak256 initial = .ok anchor.header.stateRoot)
    -- The node returns the view.
    (view : node.chainView networkId setup = some v) {r : BlockRecord}
    -- The record belongs to the canonical chain or to a side branch.
    (mem : r ∈ v.canonical ++ v.side) :
    -- Its fork is active.
    v.config.activeFork r.block.header.number r.block.header.timestamp.toNat = some r.fork ∧
      -- The root of its stored state matches its header.
      stateRoot keccak256 r.postState = .ok r.block.header.stateRoot := by
  rw [config_of_chainView view]
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view mem
  rcases runs _ _ _ hb rfl with ⟨_, _, _, hst⟩ | ⟨ha, eq, -⟩
  · exact of_stateTransition hst
  · subst anchor initial
    exact ⟨fork, state⟩

/-- A node reached from a starting block whose header commits to its state gives a valid view.

It assumes that the node knows no block under the parent hash of the starting block.

The view is valid under either seal setting, since every later block is from Paris. -/
theorem valid_of_chainView
    -- The node starts at the anchor with the supplied state.
    (hStart : ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node from the starting node.
    (hr : Reachable start node)
    -- The node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The anchor is at its active fork.
    (fork : config.activeFork anchor.header.number anchor.header.timestamp.toNat = some anchor.fork)
    -- Its header commits to the supplied state.
    (state : stateRoot keccak256 initial = .ok anchor.header.stateRoot)
    -- The node returns the view.
    (view : node.chainView networkId setup = some v) :
    -- The view is valid, with or without a seal check.
    v.Valid checkSeal := by
  have runs := hr.runs hStart root
  have consistent := hr.consistent (consistent_of_ofAnchor hStart)
  have cfg : node.config = config := hr.config.trans (config_of_ofAnchor hStart)
  have fields {r : BlockRecord} (mem : r ∈ v.canonical ++ v.side) :=
    runs.fork_stateRoot (by rw [cfg]; exact fork) state view mem
  have lowest : v.lowest ∈ v.canonical := List.head_mem v.nonempty
  obtain ⟨hist, pending⟩ := history_pending_of_chainView view
  refine ⟨?_, ?_, by simp [hist], (fields (List.mem_append_left _ lowest)).2, ?_,
    by simp [pending]⟩
  · intro r mem
    obtain ⟨_, hb⟩ := lookup_of_mem_chainView view mem
    exact (consistent _ _ hb).1
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | side
    · exact (fields (List.mem_append_left _ lowest)).1
    · exact (fields (List.mem_append_right _ side)).1
  · intro i hi
    obtain ⟨_, hs⟩ := hr.head_valid hStart
    have walk := runs.ancestors_eq_take_chainOf root hs
    rw [← canonical_hashes_of_chainView view] at walk
    obtain ⟨link, recent⟩ := canonical_parent view walk i hi
    exact runs.follows root view i hi link recent

/-! ## The chain below a canonical block -/

/-- The walk from a canonical block of the view reads the canonical hashes from it, newest first.

It assumes that the node knows no block under the parent hash of the anchor. -/
theorem Reachable.ancestors_eq_take_canonical
    -- The node starts at the anchor with the supplied state.
    (hStart : ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node from the starting node.
    (hr : Reachable start node)
    -- The node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The node returns the view.
    (view : node.chainView networkId setup = some v)
    -- The blocks `below` and `above`, and the block `r` between them.
    {below above : List BlockRecord} {r : BlockRecord}
    -- The canonical chain is the blocks `below`, then the block `r`, then the blocks `above`.
    (split : v.canonical = below ++ r :: above)
    -- The walk takes at most `n` hashes.
    (n : Nat) :
    -- The walk from `r` reads `r`, then the blocks below it, newest first.
    ancestors node.payloadTree n r.hash = ((r :: below.reverse).map (·.hash)).take n := by
  obtain ⟨_, hs⟩ := hr.head_valid hStart
  have walk := (hr.runs hStart root).ancestors_eq_take_chainOf root hs
  rw [← canonical_hashes_of_chainView view, split] at walk
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append] at walk
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view
    (List.mem_append_left _ (split ▸ List.mem_append_right _ List.mem_cons_self))
  have hp := (payloadTree_lookup node r.hash).trans (by rw [hb, Option.map_some])
  cases n with
  | zero => simp [ancestors]
  | succ n =>
    simp only [ancestors, hp, List.map_cons, List.take_succ_cons, List.cons.injEq, true_and]
    rw [ancestors_parentHash_eq_take hp walk n, ← List.map_reverse]

/-- The lowest block of the view of a reachable node sits on the parent hash of the anchor.

It assumes that the node knows no block under that parent hash. -/
theorem lowest_parentHash_of_chainView
    -- The node starts at the anchor with the supplied state.
    (hStart : ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node from the starting node.
    (hr : Reachable start node)
    -- The node knows no block under the parent hash of the anchor.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The node returns the view.
    (view : node.chainView networkId setup = some v) :
    -- The parent of the lowest block is the parent of the anchor.
    v.lowest.block.header.parentHash = anchor.header.parentHash := by
  have split : v.canonical = [] ++ v.lowest :: v.canonical.tail := by
    rw [List.nil_append, ChainView.lowest, List.cons_head_tail]
  obtain ⟨pow, hb⟩ := lookup_of_mem_chainView view
    (List.mem_append_left _ (List.head_mem v.nonempty))
  -- The walk stops after the lowest block, so the node does not know its parent.
  have walk := hr.ancestors_eq_take_canonical hStart root view split 2
  rcases (hr.validParents (validParents_of_ofAnchor hStart)).parent _ _ _ hb rfl with
    ⟨s, hp⟩ | hp
  · obtain ⟨c, hc, -⟩ := validPostState_eq_some_iff.mp hp
    simp [ancestors, payloadTree_lookup, hb, hc, KnownBlock.toKnownPayload,
      ChainView.lowest] at walk
  · exact hp

end Node

end EthLib.Engine
