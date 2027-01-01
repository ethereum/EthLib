module

public import EthLib.Engine.Proofs.Node.View
public import EthLib.Execution.Proofs.Rpc.Estimate
import EthLib.Engine.Proofs.ForkchoiceUpdated
import EthLib.Engine.Proofs.Node.Ancestry

/-!
# Proofs: hash-pinned RPC calls survive Engine API reorgs

A call, gas estimate, or access-list request pinned to a valid block hash keeps its result.

This holds across later payloads and fork-choice updates, even when the block leaves the main chain.

The anchor parent must stay outside the block map and the view must retain the same anchor base.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Execution EthLib.Execution.Rpc
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Execution.Blocks (RecentBlock)

variable {n : Node} {v : ChainView} {id : Nat} {setup : TrustedSetup} {root h : Hash32}

/-- A chain view of a node anchored above a missing parent hash. -/
private structure PinnedSnapshot (n : Node) (v : ChainView) (root : Hash32) : Prop where
  view : ∃ id setup, n.chainView id setup = some v
  valid : n.ValidParents root
  missing : n.blocks[root]? = none
  bottom : v.lowest.block.header.parentHash = root

/-- Extract the fixed configuration and history fields of a node's chain view. -/
private theorem chainView_fields (view : n.chainView id setup = some v) :
    v.config = n.config ∧ v.history = [] := by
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
        exact ⟨rfl, rfl⟩

/-- Every block record in the view is stored as a valid block in the node. -/
private theorem snapshot_lookup (snap : PinnedSnapshot n v root) {r : BlockRecord}
    (mem : r ∈ v.canonical ++ v.side) :
    ∃ pow, n.blocks[r.hash]? = some
      { full := ⟨r.fork, r.block⟩, powTotalDifficulty := pow, validity := .valid r.postState } := by
  obtain ⟨_, _, view⟩ := snap.view
  exact Node.lookup_of_mem_chainView view mem

/-- Each canonical block points either to the anchor parent or to the next canonical record. -/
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
    obtain ⟨pow, saved⟩ := snapshot_lookup snap (r := r) (List.mem_append_left _ (by
      rw [← List.mem_reverse, ← eq]
      simp))
    rw [Node.payloadTree_lookup, saved, Option.map_some, Option.some.injEq] at read
    subst payload
    exact .inr ⟨b, List.mem_cons_self .., parent⟩

/-- Dropping records with a different hash stops at the first matching record. -/
private theorem dropWhile_hash_of_mem (xs : List BlockRecord) (target : Hash32)
    (has : ∃ r ∈ xs, r.hash = target) :
    ∃ r tail, xs.dropWhile (·.hash != target) = r :: tail ∧ r.hash = target := by
  induction xs with
  | nil => obtain ⟨_, no, _⟩ := has; cases no
  | cons a xs ih =>
    by_cases same : a.hash = target
    · exact ⟨a, xs, by simp [same], same⟩
    obtain ⟨b, hb, eq⟩ := has
    have inside := (List.mem_cons.mp hb).resolve_left (fun e => same (e ▸ eq))
    rw [List.dropWhile_cons, ite_eq_left (bne_iff_ne.mpr same)]
    exact ih ⟨b, inside, eq⟩

/-- Dropping records with a different hash empties a list that misses the target. -/
private theorem dropWhile_hash_of_forall_ne (xs : List BlockRecord) (x : Hash32)
    (missing : ∀ r ∈ xs, r.hash ≠ x) : xs.dropWhile (·.hash != x) = [] := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    rw [List.dropWhile_cons, ite_eq_left (bne_iff_ne.mpr (missing a (List.mem_cons_self ..)))]
    exact ih fun b hb => missing b (List.mem_cons_of_mem _ hb)

/-- Walk ancestor hashes directly in a node's block map, stopping at the anchor parent. -/
private def nodeAncestorWalk (m : Node) (root : Hash32) : Nat → Hash32 → List Hash32
  | 0, _ => []
  | k + 1, x => x :: if x = root then [] else
      match m.blocks[x]? with
      | none => []
      | some b => nodeAncestorWalk m root k b.toRecentBlock.header.parentHash

/-- Unfold one step of the view's ancestor walk. -/
private theorem ancestorWalk_succ (v : ChainView) (older : List Hash32) (k : Nat) (x : Hash32)
    (xs : List BlockRecord) :
    -- The next step checks side blocks, then canonical records, then older history hashes.
    v.ancestorWalk older (k + 1) x xs = x ::
      (match v.side.find? (·.hash == x) with
      | some b => v.ancestorWalk older k b.block.header.parentHash xs
      | none =>
        match xs.dropWhile (·.hash != x) with
        | b :: rest => v.ancestorWalk older k b.block.header.parentHash rest
        | [] =>
          match older.dropWhile (· != x) with
          | _ :: rest => rest.take k
          | [] => []) := by
  rfl

/-- The view's ancestor walk agrees with the head-independent walk on any reachable later node. -/
private theorem ancestorWalk_eq_nodeAncestorWalk
    -- The earlier snapshot is rooted above the missing anchor parent.
    (snap : PinnedSnapshot n v root) {m : Node}
    -- The later node is reachable from the earlier node.
    (run : n.Reachable m)
    -- The remaining step budget, current hash, and canonical cursor.
    (k : Nat) (x : Hash32) (xs : List BlockRecord)
    -- The cursor is a suffix of the reversed canonical chain.
    (suffix : xs <:+ v.canonical.reverse)
    -- Either the walk reached the anchor parent or the current hash is valid and reachable.
    (ready : x = root ∨ (∃ state, n.validPostState x = some state) ∧
      (xs = v.canonical.reverse ∨ ∃ r ∈ xs, r.hash = x)) :
    -- Both ancestor walks produce the exact same hash list.
    v.ancestorWalk [root] k x xs = nodeAncestorWalk m root k x := by
  induction k generalizing x xs with
  | zero => rfl
  | succ k ih =>
    rw [ancestorWalk_succ, nodeAncestorWalk]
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
      have skip : xs.dropWhile (·.hash != root) = [] :=
        dropWhile_hash_of_forall_ne xs root fun r hr => seen r (member r hr)
      simp [miss, skip]
    obtain ⟨⟨state, valid⟩, cursor⟩ := ready.resolve_left stop
    have advance : ∀ r ∈ v.canonical ++ v.side, r.hash = x →
        ∀ ys : List BlockRecord, ys <:+ v.canonical.reverse →
        (ys = v.canonical.reverse ∨ r.block.header.parentHash = root ∨
          ∃ b ∈ ys, b.hash = r.block.header.parentHash) →
        v.ancestorWalk [root] k r.block.header.parentHash ys =
          (match m.blocks[x]? with
          | none => []
          | some b => nodeAncestorWalk m root k b.toRecentBlock.header.parentHash) := by
      intro r hr eq ys sub ok
      obtain ⟨_, info⟩ := snapshot_lookup snap hr
      have kept := run.lookup info rfl
      rw [← eq, kept]
      apply ih _ _ sub
      rcases snap.valid.parent _ _ _ info rfl with hp | endEq
      · rcases ok with full | endEq | found
        · exact .inr ⟨hp, .inl full⟩
        · exact .inl endEq
        · exact .inr ⟨hp, .inr found⟩
      · exact .inl endEq
    rw [ite_eq_right stop]
    congr 1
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
      obtain ⟨b, tail, eq, eb⟩ := dropWhile_hash_of_mem xs x existsHere
      have sub : b :: tail <:+ xs := eq ▸ List.dropWhile_suffix (l := xs) (·.hash != x)
      have endSub := sub.trans suffix
      rw [eq]
      exact advance b (member b (sub.subset (List.mem_cons_self ..))) eb tail
        ((List.suffix_cons b tail).trans endSub) (.inr (canonical_parent_link snap endSub))

/-- Resolving a valid block hash in the view fixes its header, post-state, and ancestor hashes. -/
private theorem resolve_pinned_block
    -- The earlier snapshot is rooted above the missing anchor parent.
    (snap : PinnedSnapshot n v root) {m : Node}
    -- The later node is reachable from the earlier node.
    (run : n.Reachable m) {post : State.State}
    -- The pinned block is valid in the earlier node.
    (known : n.validPostState h = some post) :
    -- The view resolves the hash to a record whose fields and ancestors match the later node.
    ∃ r, v.resolve (.hash h false) = .ok (some r) ∧ r.postState = post ∧
      (∃ b, m.blocks[h]? = some b ∧
        b.toRecentBlock = ⟨r.fork, r.block.header, r.block.ommers⟩) ∧
      v.ancestorHashes r =
        (nodeAncestorWalk m root (min 256 r.block.header.number)
          r.block.header.parentHash).reverse := by
  obtain ⟨_, _, view⟩ := snap.view
  obtain ⟨a, ha, ea⟩ := Node.mem_chainView_of_validPostState view known
  cases read : v.byHash h with
  | none =>
    exact False.elim ((List.find?_eq_none.mp read a ha) (beq_iff_eq.mpr ea))
  | some r =>
    have member := List.mem_of_find?_eq_some read
    have eq : r.hash = h := by simpa using List.find?_some read
    obtain ⟨pow, info⟩ := snapshot_lookup snap member
    have kept := run.lookup info rfl
    have parent := snap.valid.parent _ _ _ info rfl
    rw [eq] at info kept
    have same : r.postState = post := by
      have hv : n.validPostState h = some r.postState :=
        Node.validPostState_eq_some_iff.mpr ⟨_, info, rfl⟩
      exact Option.some.inj (hv.symm.trans known)
    refine ⟨r, ?_, same, ⟨_, kept, rfl⟩, ?_⟩
    · simp only [ChainView.resolve, read, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold ChainView.ancestorHashes
    rw [(chainView_fields view).2, snap.bottom]
    apply congrArg List.reverse
    apply ancestorWalk_eq_nodeAncestorWalk snap run _ _ _ (List.suffix_refl _)
    rcases parent with valid | endEq
    · exact .inr ⟨valid, .inl rfl⟩
    · exact .inl endEq

/-- Two views with identical call execution perform the same gas binary search. -/
private theorem searchGas_eq_of_runCall_eq {w : ChainView} {c : CallChoices} {p : BlockParam}
    (runs : ∀ tx, v.runCall tx p c = w.runCall tx p c) (tx : GenericTransaction) :
    v.searchGas tx p c = w.searchGas tx p c := by
  funext lo hi
  have same : ∀ gas, v.Completes tx p c gas ↔ w.Completes tx p c gas := by
    intro gas
    unfold ChainView.Completes
    rw [runs]
  induction lo, hi using ChainView.searchGas.induct v tx p c with
  | case1 lo hi inside mid yes ih =>
    have other := (same mid).mp yes
    dsimp only [mid] at yes other ih
    conv => lhs; rw [ChainView.searchGas]
    conv => rhs; rw [ChainView.searchGas]
    simp only [inside, yes, other, ↓reduceIte]
    exact ih
  | case2 lo hi inside mid no ih =>
    have other := mt (same mid).mpr no
    dsimp only [mid] at no other ih
    conv => lhs; rw [ChainView.searchGas]
    conv => rhs; rw [ChainView.searchGas]
    simp only [inside, no, other, ↓reduceIte]
    exact ih
  | case3 lo hi stop =>
    conv => lhs; rw [ChainView.searchGas]
    conv => rhs; rw [ChainView.searchGas]
    simp only [stop, ↓reduceIte]

/-- Core agreement of call preparation, execution, and gas ceiling across reachable views. -/
private theorem pinned_call_core {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The first snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The second snapshot is reachable from the first.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid at the earlier snapshot.
    (known : n.validPostState h = some state)
    -- The earlier node exposes a chain view.
    {w : ChainView} (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The call choices use the standard header environment.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment) :
    -- Prepared calls, executed calls, and gas ceilings all agree at the pinned block hash.
    (∀ tx, v.prepareCall tx (.hash h false) c = w.prepareCall tx (.hash h false) c) ∧
    (∀ tx, v.runCall tx (.hash h false) c = w.runCall tx (.hash h false) c) ∧
    (∀ g, v.estimateRequestGas g (.hash h false) = w.estimateRequestGas g (.hash h false)) := by
  have parents := prefixRun.validParents (Node.validParents_of_ofAnchor init)
  have left : PinnedSnapshot n v anchor.header.parentHash :=
    ⟨⟨id, setup, first⟩, parents, run.lookup_eq_none boundary, oldBase⟩
  have right : PinnedSnapshot later w anchor.header.parentHash :=
    ⟨⟨id, setup, last⟩, run.validParents parents, boundary, newBase⟩
  obtain ⟨a, ha, sa, ⟨b, hb, head⟩, hist⟩ := resolve_pinned_block left run known
  obtain ⟨d, hd, sd, ⟨e, he, header⟩, hist'⟩ :=
    resolve_pinned_block right .refl (run.validPostState known)
  have same := Option.some.inj (he.symm.trans hb)
  subst e
  have eq := head.symm.trans header
  have forks : a.fork = d.fork := congrArg RecentBlock.fork eq
  have limits : a.block.header.gasLimit = d.block.header.gasLimit :=
    congrArg (fun x => x.header.gasLimit) eq
  have hashes : v.ancestorHashes a = w.ancestorHashes d := by
    rw [hist, hist']
    exact congrArg (fun z : RecentBlock =>
      (nodeAncestorWalk later anchor.header.parentHash (min 256 z.header.number)
        z.header.parentHash).reverse) eq
  have config : v.config = w.config :=
    (chainView_fields first).1.trans (run.config.symm.trans (chainView_fields last).1.symm)
  have ce : c.environment v a = c.environment w d := by
    rw [env]
    unfold ChainView.headerEnvironment
    rw [config, hashes]
    exact congrArg (fun z : RecentBlock => (⟨z.fork, Blocks.blockEnvironment w.config
      (w.ancestorHashes d) z.header⟩ : CallEnvironment)) eq
  have prepare : ∀ tx, v.prepareCall tx (.hash h false) c = w.prepareCall tx (.hash h false) c := by
    intro tx
    simp only [ChainView.prepareCall, ChainView.ofBlock, ha, hd, bind, Except.bind, ce, sa, sd]
  have runs : ∀ tx, v.runCall tx (.hash h false) c = w.runCall tx (.hash h false) c := by
    intro tx
    unfold ChainView.runCall
    rw [prepare]
  have gas : ∀ g, v.estimateRequestGas g (.hash h false) =
      w.estimateRequestGas g (.hash h false) := by
    intro g
    simp only [ChainView.estimateRequestGas, ChainView.ofBlock, ha, hd, bind, Except.bind,
      forks, limits]
  exact ⟨prepare, runs, gas⟩

/-- A call pinned to a valid block hash keeps its result across later node steps and reorgs. -/
theorem Node.Reachable.ethCall_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid at the earlier snapshot.
    (known : n.validPostState h = some state)
    -- The earlier node exposes a chain view.
    {w : ChainView} (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The call choices use the standard header environment.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is evaluated against both views.
    (tx : GenericTransaction) :
    -- Both views return the exact same call result for the pinned block hash.
    v.ethCall tx (.hash h false) c = w.ethCall tx (.hash h false) c := by
  have ⟨_, runs, _⟩ :=
    pinned_call_core init prefixRun run boundary known first last oldBase newBase c env
  unfold ChainView.ethCall
  rw [runs]

/-- A gas estimate pinned to a valid block hash keeps its result across later steps and reorgs. -/
theorem Node.Reachable.estimateGas_hash_eq {cfg : ChainConfig} {tr : TransitionConfiguration}
    {anchor : RecentBlock} {post state : State.State} {total : Nat} {start later : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid at the earlier snapshot.
    (known : n.validPostState h = some state)
    -- The earlier node exposes a chain view.
    {w : ChainView} (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The estimate choices use the standard header environment.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is estimated against both views.
    (tx : GenericTransaction) :
    -- Both views return the exact same gas estimate for the pinned block hash.
    v.estimateGas tx (.hash h false) c = w.estimateGas tx (.hash h false) c := by
  have ⟨prepare, runs, gas⟩ :=
    pinned_call_core init prefixRun run boundary known first last oldBase newBase c env
  unfold ChainView.estimateGas
  simp only [gas, prepare, runs, searchGas_eq_of_runCall_eq runs tx]

/-- An access-list request pinned to a valid block hash keeps its result across later steps. -/
theorem Node.Reachable.createAccessList_hash_eq {cfg : ChainConfig}
    {tr : TransitionConfiguration} {anchor : RecentBlock} {post state : State.State}
    {total : Nat} {start later : Node}
    -- The node starts from an anchor.
    (init : Node.ofAnchor cfg tr anchor post total = some start)
    -- The earlier snapshot is reachable from the start.
    (prefixRun : Node.Reachable start n)
    -- The later snapshot is reachable from the earlier one.
    (run : Node.Reachable n later)
    -- The anchor's parent remains outside the later block map.
    (boundary : later.blocks[anchor.header.parentHash]? = none)
    -- The pinned block is already valid at the earlier snapshot.
    (known : n.validPostState h = some state)
    -- The earlier node exposes a chain view.
    {w : ChainView} (first : n.chainView id setup = some v)
    -- The later node exposes a chain view.
    (last : later.chainView id setup = some w)
    -- The earlier view is rooted above the anchor parent.
    (oldBase : v.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The later view is rooted above the same anchor parent.
    (newBase : w.lowest.block.header.parentHash = anchor.header.parentHash)
    -- The access-list choices use the standard header environment.
    (c : CallChoices) (env : c.environment = ChainView.headerEnvironment)
    -- Any transaction request is evaluated against both views.
    (tx : GenericTransaction) :
    -- Both views return the exact same access list for the pinned block hash.
    v.createAccessList tx (.hash h false) c = w.createAccessList tx (.hash h false) c := by
  have ⟨_, runs, _⟩ :=
    pinned_call_core init prefixRun run boundary known first last oldBase newBase c env
  unfold ChainView.createAccessList
  simp only [runs]

end EthLib.Engine
