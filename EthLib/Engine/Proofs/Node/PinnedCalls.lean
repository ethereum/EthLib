module

public import EthLib.Engine.Proofs.Node.View
public import EthLib.Execution.Rpc.Estimate
import EthLib.Engine.Proofs.ForkchoiceUpdated
import EthLib.Engine.Proofs.Node.Ancestry
import EthLib.Engine.Proofs.Node.ReceiptHistory
import EthLib.Engine.Proofs.Node.ValidView
import EthLib.Execution.Proofs.Rpc.Estimate

/-!
# Proofs: calls pinned to a block hash keep their results across Engine API steps

A call, a gas estimate or an access-list request at a valid block hash keeps its result.

The parameter does not require a canonical block ([EIP-1898][eip1898]), so a reorg keeps it.

The requests run in the default environment of the block header.

It assumes that the later node knows no block under the parent hash of the anchor.

[eip1898]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1898.md#specification
-/

public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Rpc
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (RecentBlock)

variable {n : Node} {v : ChainView} {id : Nat} {setup : TrustedSetup} {root hash : Hash32}

/-- A chain view of a node whose lowest block sits on a parent hash that the node does not know. -/
private structure PinnedSnapshot (n : Node) (v : ChainView) (root : Hash32) : Prop where
  /-- The node gives the view under some network ID and trusted setup. -/
  view : ∃ id setup, n.chainView id setup = some v
  /-- Every valid block of the node sits on a valid parent or on the parent hash. -/
  valid : n.ValidParents root
  /-- The node knows no block under the parent hash. -/
  missing : n.blocks[root]? = none
  /-- The lowest block of the view sits on the parent hash. -/
  bottom : v.lowest.block.header.parentHash = root
  /-- The walk from a canonical block reads it, then the canonical blocks below it. -/
  walk : ∀ {below above : List BlockRecord} {r : BlockRecord},
    v.canonical = below ++ r :: above →
      ∀ k, ancestors n.payloadTree k r.hash = ((r :: below.reverse).map (·.hash)).take k

/-- Every block record in the view is stored as a valid block in the node. -/
private theorem snapshot_lookup (snap : PinnedSnapshot n v root) {r : BlockRecord}
    (mem : r ∈ v.canonical ++ v.side) :
    ∃ pow, n.blocks[r.hash]? = some
      { full := ⟨r.fork, r.block⟩, powTotalDifficulty := pow
        validity := .valid r.postState } := by
  obtain ⟨_, _, view⟩ := snap.view
  exact Node.lookup_of_mem_chainView view mem

/-- Each canonical block sits on the missing parent hash or on an older canonical block. -/
private theorem canonical_parent_link (snap : PinnedSnapshot n v root) {r : BlockRecord}
    {tail : List BlockRecord} (suffix : r :: tail <:+ v.canonical.reverse) :
    r.block.header.parentHash = root ∨
      ∃ b ∈ tail, b.hash = r.block.header.parentHash := by
  obtain ⟨pre, eq⟩ := suffix
  cases tail with
  | nil =>
    have endEq := congrArg List.getLast? eq
    rw [List.getLast?_reverse, List.head?_eq_some_head v.nonempty] at endEq
    have same : r = v.lowest := by simpa [ChainView.lowest] using endEq
    exact .inl (same ▸ snap.bottom)
  | cons b rest =>
    have split : v.canonical = (b :: rest).reverse ++ r :: pre.reverse := by
      rw [← List.reverse_reverse v.canonical, ← eq]
      simp
    obtain ⟨pow, saved⟩ := snapshot_lookup snap (r := r) (List.mem_append_left _ (by
      rw [split]
      simp))
    -- Two steps of the walk from the block read the block, then the next older one.
    have two := snap.walk split 2
    simp only [List.reverse_reverse, List.map_cons, List.take_succ_cons, List.take_zero,
      ancestors, Node.payloadTree_lookup, saved, Option.map_some, List.cons.injEq, true_and,
      KnownBlock.toKnownPayload, KnownBlock.toRecentBlock] at two
    cases parent : n.blocks[r.block.header.parentHash]? with
    | none => simp [parent] at two
    | some _ =>
      simp only [parent, Option.map_some, List.cons.injEq, and_true] at two
      exact .inr ⟨b, List.mem_cons_self .., two.symm⟩

/-- The view's ancestor walk is the node's walk, then the missing parent hash, within the budget. -/
private theorem ancestorWalk_eq_ancestors
    -- The snapshot is rooted above the missing parent hash.
    (snap : PinnedSnapshot n v root)
    -- The remaining step budget, the current hash and the canonical cursor.
    (k : Nat) (x : Hash32) (xs : List BlockRecord)
    -- The cursor is a suffix of the reversed canonical chain.
    (suffix : xs <:+ v.canonical.reverse)
    -- The walk reached the missing parent hash, or the current hash is valid and in the cursor.
    (ready : x = root ∨ (∃ state, n.validPostState x = some state) ∧
      (xs = v.canonical.reverse ∨ ∃ r ∈ xs, r.hash = x)) :
    -- The view's walk reads the node's walk, then the missing parent hash, within the budget.
    v.ancestorWalk [root] k x xs = (ancestors n.payloadTree k x ++ [root]).take k := by
  induction k generalizing x xs with
  | zero => rfl
  | succ k ih =>
    rw [ChainView.ancestorWalk]
    have member : ∀ r ∈ xs, r ∈ v.canonical ++ v.side := fun r hr =>
      List.mem_append_left _ (List.mem_reverse.mp (suffix.subset hr))
    have seen : ∀ r ∈ v.canonical ++ v.side, r.hash ≠ root := by
      intro r hr eq
      obtain ⟨_, info⟩ := snapshot_lookup snap hr
      rw [eq, snap.missing] at info
      contradiction
    by_cases stop : x = root
    · subst x
      have miss : v.side.find? (·.hash == root) = none :=
        List.find?_eq_none.mpr fun r hr he =>
          seen r (List.mem_append_right _ hr) (beq_iff_eq.mp he)
      have skip : xs.dropWhile (·.hash != root) = [] := by
        simpa using List.dropWhile_append_of_pos (l₂ := []) (p := (·.hash != root))
          fun r hr => bne_iff_ne.mpr (seen r (member r hr))
      simp [miss, skip, ancestors, Node.payloadTree_lookup, snap.missing]
    obtain ⟨⟨state, valid⟩, cursor⟩ := ready.resolve_left stop
    -- One step of the node's walk from a block of the view continues at its parent.
    have advance : ∀ r ∈ v.canonical ++ v.side, r.hash = x →
        ∀ ys : List BlockRecord, ys <:+ v.canonical.reverse →
        (ys = v.canonical.reverse ∨ r.block.header.parentHash = root ∨
          ∃ b ∈ ys, b.hash = r.block.header.parentHash) →
        x :: v.ancestorWalk [root] k r.block.header.parentHash ys =
          (ancestors n.payloadTree (k + 1) x ++ [root]).take (k + 1) := by
      intro r hr eq ys sub ok
      obtain ⟨_, info⟩ := snapshot_lookup snap hr
      rw [← eq]
      simp only [ancestors, Node.payloadTree_lookup, info, Option.map_some, List.cons_append,
        List.take_succ_cons]
      congr 1
      apply ih _ _ sub
      rcases snap.valid.parent _ _ _ info rfl with hp | endEq
      · rcases ok with full | endEq | found
        · exact .inr ⟨hp, .inl full⟩
        · exact .inl endEq
        · exact .inr ⟨hp, .inr found⟩
      · exact .inl endEq
    cases side : v.side.find? (·.hash == x) with
    | some r =>
      have hr := List.mem_append_right v.canonical (List.mem_of_find?_eq_some side)
      have eq : r.hash = x := by simpa using List.find?_some side
      apply advance r hr eq xs suffix
      rcases cursor with full | ⟨b, hb, eb⟩
      · exact .inl full
      obtain ⟨_, ir⟩ := snapshot_lookup snap hr
      obtain ⟨_, ib⟩ := snapshot_lookup snap (member b hb)
      have parents : r.block.header.parentHash = b.block.header.parentHash := by
        rw [eq] at ir
        rw [eb] at ib
        exact congrArg (fun z : KnownBlock => z.toRecentBlock.header.parentHash)
          (Option.some.inj (ir.symm.trans ib))
      obtain ⟨pre, tail, eqxs⟩ := List.append_of_mem hb
      have endSub : b :: tail <:+ xs := ⟨pre, eqxs.symm⟩
      right
      rw [parents]
      exact (canonical_parent_link snap (endSub.trans suffix)).imp_right fun ⟨a, ha, ea⟩ =>
        ⟨a, endSub.subset (List.mem_cons_of_mem _ ha), ea⟩
    | none =>
      have existsHere : ∃ b ∈ xs, b.hash = x := by
        rcases cursor with full | here
        · obtain ⟨_, _, hv⟩ := snap.view
          obtain ⟨b, hb, eb⟩ := Node.mem_chainView_of_validPostState hv valid
          rcases List.mem_append.mp hb with can | off
          · exact ⟨b, by rw [full]; exact List.mem_reverse.mpr can, eb⟩
          exact False.elim ((List.find?_eq_none.mp side b off) (beq_iff_eq.mpr eb))
        · exact here
      -- The search stops at the first canonical record with the current hash.
      cases eq : xs.dropWhile (·.hash != x) with
      | nil =>
        obtain ⟨b, hb, eb⟩ := existsHere
        have whole := List.takeWhile_append_dropWhile (p := (·.hash != x)) (l := xs)
        rw [eq, List.append_nil] at whole
        have passes := List.all_eq_true.mp (List.all_takeWhile (p := (·.hash != x)) (l := xs)) b
          (whole.symm ▸ hb)
        simp [eb] at passes
      | cons b tail =>
        have eb : b.hash = x := by
          simpa [eq] using List.head_dropWhile_not (·.hash != x) (l := xs) (by simp [eq])
        have sub : b :: tail <:+ xs := eq ▸ List.dropWhile_suffix (l := xs) (·.hash != x)
        have endSub := sub.trans suffix
        exact advance b (member b (sub.subset (List.mem_cons_self ..))) eb tail
          ((List.suffix_cons b tail).trans endSub) (.inr (canonical_parent_link snap endSub))

/-- The ancestor hashes of a block of the view are read from the node's blocks. -/
private theorem ancestorHashes_eq_ancestors (snap : PinnedSnapshot n v root) {r : BlockRecord}
    (mem : r ∈ v.canonical ++ v.side) :
    v.ancestorHashes r = ((ancestors n.payloadTree (min 256 r.block.header.number)
      r.block.header.parentHash ++ [root]).take (min 256 r.block.header.number)).reverse := by
  obtain ⟨_, _, view⟩ := snap.view
  obtain ⟨_, info⟩ := snapshot_lookup snap mem
  unfold ChainView.ancestorHashes
  simp only [(Node.history_pending_of_chainView view).1, List.reverse_nil, List.map_nil,
    snap.bottom]
  apply congrArg List.reverse
  apply ancestorWalk_eq_ancestors snap _ _ _ (List.suffix_refl _)
  rcases snap.valid.parent _ _ _ info rfl with valid | endEq
  · exact .inr ⟨valid, .inl rfl⟩
  · exact .inl endEq

/-- Both views prepare and run a call, and compute its gas limit, in the same way. -/
private theorem pinned_call_core {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    {id' : Nat} {setup' : TrustedSetup} {w : ChainView}
    -- The node starts from an anchor, and the earlier and later nodes are reachable in turn.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    (prefixRun : Node.Reachable start n) (run : Node.Reachable n later)
    -- The later node knows no block under the parent hash of the anchor.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid in the earlier node.
    (known : n.validPostState hash = some state)
    -- Both nodes give a chain view.
    (first : n.chainView id setup = some v) (last : later.chainView id' setup' = some w)
    -- The call runs in the default environment of the block header.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment) :
    -- Both views prepare the same call for the pinned block hash.
    (∀ tx, v.prepareCall tx (.hash hash false) c = w.prepareCall tx (.hash hash false) c) ∧
    -- Both views run the same call.
    (∀ tx, v.runCall tx (.hash hash false) c = w.runCall tx (.hash hash false) c) ∧
    -- Both views give the same gas limit for the estimate.
    (∀ g, v.estimateRequestGas g (.hash hash false) =
      w.estimateRequestGas g (.hash hash false)) := by
  have parents := prefixRun.validParents (Node.validParents_of_ofAnchor init)
  have missing := run.lookup_eq_none boundary
  have earlierSnapshot : PinnedSnapshot n v anchor.header.parentHash :=
    { view := ⟨id, setup, first⟩, valid := parents, missing
      bottom := Node.lowest_parentHash_of_chainView init prefixRun missing first
      walk := prefixRun.ancestors_eq_take_canonical init missing first }
  have laterSnapshot : PinnedSnapshot later w anchor.header.parentHash :=
    { view := ⟨id', setup', last⟩, valid := run.validParents parents, missing := boundary
      bottom := Node.lowest_parentHash_of_chainView init (prefixRun.trans run) boundary last
      walk := (prefixRun.trans run).ancestors_eq_take_canonical init boundary last }
  -- Both views find the same record under the hash.
  obtain ⟨held, heldMember, heldHash⟩ := Node.mem_chainView_of_validPostState first known
  obtain ⟨a, read⟩ : ∃ a, v.byHash hash = some a := by
    cases read : v.byHash hash with
    | none =>
      exact False.elim ((List.find?_eq_none.mp read held heldMember) (beq_iff_eq.mpr heldHash))
    | some a => exact ⟨a, rfl⟩
  have ha := List.mem_of_find?_eq_some read
  have ea : a.hash = hash := by simpa using List.find?_some read
  have laterRead := Node.Reachable.byHash_eq init prefixRun run boundary first last read
  have resolveEarlier : v.resolve (.hash hash false) = .ok (some a) := by
    simp only [ChainView.resolve, read, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have resolveLater : w.resolve (.hash hash false) = .ok (some a) := by
    simp only [ChainView.resolve, laterRead, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- The later node walks the same ancestors from the block.
  obtain ⟨pow, info⟩ := snapshot_lookup earlierSnapshot ha
  have kept := run.lookup info rfl
  have walks := run.keeps.ancestors_eq parents boundary
    (min 256 a.block.header.number + 1) known
  rw [← ea] at walks
  simp only [ancestors, Node.payloadTree_lookup, info, kept, Option.map_some, List.cons.injEq,
    true_and] at walks
  have hashes : v.ancestorHashes a = w.ancestorHashes a := by
    have laterMember : a ∈ w.canonical ++ w.side := List.mem_of_find?_eq_some laterRead
    rw [ancestorHashes_eq_ancestors earlierSnapshot ha,
      ancestorHashes_eq_ancestors laterSnapshot laterMember]
    exact congrArg (fun z => ((z ++ [anchor.header.parentHash]).take
      (min 256 a.block.header.number)).reverse) walks.symm
  have config : v.config = w.config :=
    (Node.config_of_chainView first).trans
      (run.config.symm.trans (Node.config_of_chainView last).symm)
  have environment : c.environment v a = c.environment w a := by
    rw [env]
    unfold ChainView.headerEnvironment
    rw [config, hashes]
  have prepare : ∀ tx, v.prepareCall tx (.hash hash false) c =
      w.prepareCall tx (.hash hash false) c := by
    intro tx
    simp only [ChainView.prepareCall, ChainView.ofBlock, resolveEarlier, resolveLater, bind,
      Except.bind, environment]
  have runs : ∀ tx, v.runCall tx (.hash hash false) c = w.runCall tx (.hash hash false) c := by
    intro tx
    unfold ChainView.runCall
    rw [prepare]
  have gas : ∀ g, v.estimateRequestGas g (.hash hash false) =
      w.estimateRequestGas g (.hash hash false) := by
    intro g
    simp only [ChainView.estimateRequestGas, ChainView.ofBlock, resolveEarlier, resolveLater, bind,
      Except.bind]
  exact ⟨prepare, runs, gas⟩

/-- A call at a valid block hash keeps its result across later node steps and reorgs.

It assumes that the later node knows no block under the parent hash of the anchor.

The request runs in the default environment of the block header. -/
theorem Node.Reachable.ethCall_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    {id' : Nat} {setup' : TrustedSetup} {w : ChainView}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the parent hash of the anchor.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid in the earlier node.
    (known : n.validPostState hash = some state)
    -- The earlier node gives a chain view.
    (first : n.chainView id setup = some v)
    -- The later node gives a chain view.
    (last : later.chainView id' setup' = some w)
    -- The call runs in the default environment of the block header.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is evaluated against both views.
    (tx : GenericTransaction) :
    -- Both views return the same call result for the pinned block hash.
    v.ethCall tx (.hash hash false) c = w.ethCall tx (.hash hash false) c := by
  have ⟨_, runs, _⟩ := pinned_call_core init prefixRun run boundary known first last c env
  unfold ChainView.ethCall
  rw [runs]

/-- A gas estimate at a valid block hash keeps its result across later node steps and reorgs.

It assumes that the later node knows no block under the parent hash of the anchor.

The request runs in the default environment of the block header. -/
theorem Node.Reachable.estimateGas_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    {id' : Nat} {setup' : TrustedSetup} {w : ChainView}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the parent hash of the anchor.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid in the earlier node.
    (known : n.validPostState hash = some state)
    -- The earlier node gives a chain view.
    (first : n.chainView id setup = some v)
    -- The later node gives a chain view.
    (last : later.chainView id' setup' = some w)
    -- The estimate runs in the default environment of the block header.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is estimated against both views.
    (tx : GenericTransaction) :
    -- Both views return the same gas estimate for the pinned block hash.
    v.estimateGas tx (.hash hash false) c = w.estimateGas tx (.hash hash false) c := by
  have ⟨prepare, runs, gas⟩ :=
    pinned_call_core init prefixRun run boundary known first last c env
  have completes : ∀ g, v.Completes tx (.hash hash false) c g ↔
      w.Completes tx (.hash hash false) c g := by
    intro g
    unfold ChainView.Completes
    rw [runs]
  unfold ChainView.estimateGas
  simp only [gas, prepare, runs, ChainView.searchGas_congr completes]

/-- An access list at a valid block hash keeps its result across later node steps and reorgs.

It assumes that the later node knows no block under the parent hash of the anchor.

The request runs in the default environment of the block header. -/
theorem Node.Reachable.createAccessList_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    {id' : Nat} {setup' : TrustedSetup} {w : ChainView}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier node is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later node is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The later node knows no block under the parent hash of the anchor.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid in the earlier node.
    (known : n.validPostState hash = some state)
    -- The earlier node gives a chain view.
    (first : n.chainView id setup = some v)
    -- The later node gives a chain view.
    (last : later.chainView id' setup' = some w)
    -- The request runs in the default environment of the block header.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is evaluated against both views.
    (tx : GenericTransaction) :
    -- Both views return the same access list for the pinned block hash.
    v.createAccessList tx (.hash hash false) c = w.createAccessList tx (.hash hash false) c := by
  have ⟨_, runs, _⟩ := pinned_call_core init prefixRun run boundary known first last c env
  unfold ChainView.createAccessList
  simp only [runs]

end EthLib.Engine
