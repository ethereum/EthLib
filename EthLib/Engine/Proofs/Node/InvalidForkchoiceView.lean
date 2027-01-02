module

public import EthLib.Engine.Proofs.Node.Custody
public import EthLib.Engine.Proofs.Node.Replay
import all EthLib.Engine.Proofs.Node.Accepted
import all EthLib.Engine.Proofs.Node.LatestValid
import all EthLib.Engine.Proofs.Node.View

/-!
# Proofs: invalid ancestry and RPC block lookups after an `INVALID` forkchoice update

An `INVALID` update keeps canonical records and a nonzero latest valid hash ends the invalid path.

With a nonzero latest valid hash, RPC lookups differ exactly for prior misses by hash on its chain.

Source: [Engine API][paris] (`engine_forkchoiceUpdatedV1`).

[paris]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

public section

namespace EthLib.Engine.Node

open EthLib EthLib.Base EthLib.Engine EthLib.Execution.Rpc
open EthLib.Execution.Blocks (RecentBlock)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {n m : Node} {last : Hash32}

/-- An `INVALID` update sets no head, and a nonzero latest valid hash is the first valid block. -/
private theorem latestValidOnChain_of_invalid_update
    -- The transition configuration, the payload tree, the call and its response.
    {t : TransitionConfiguration} {tree : PayloadTree} {f : Option Hash32}
    {s : ForkchoiceState} {hs : Option Hash32} {ps : PayloadStatus}
    -- The update returns a payload status and an optional new head.
    (run : forkchoiceUpdated t tree f s = .ok { payloadStatus := ps, head := hs })
    -- The update rejects the requested head.
    (bad : ps.status = .invalid) :
    -- The node applies no head.
    hs = none ∧
    -- With a nonzero hash, the tree holds the requested head without a valid flag.
    ∀ last, ps.latestValidHash = some last → last ≠ ZERO_HASH →
      (∃ p, tree[s.headBlockHash]? = some p ∧ p.valid = false) ∧
      -- The hash names the first valid block on its chain.
      latestValidOnChain tree s.headBlockHash = some last := by
  cases known : tree[s.headBlockHash]? <;> simp only [forkchoiceUpdated, known] at run
  all_goals repeat' split at run
  all_goals simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at run
  all_goals obtain ⟨rfl, rfl⟩ := run
  all_goals simp_all
  -- Only a failed validation after the terminal check can give a nonzero hash.
  intro last name nz
  obtain ⟨w, b, hw, _, hl⟩ := latestValidHash_eq_some_iff.mp name
  split at hl
  · exact (nz hl).elim
  · exact hl.symm ▸ hw

/-- An `INVALID` update keeps forkchoice and a nonzero hash identifies an invalid head. -/
private theorem validateChain_of_invalid_custody_step
    -- The update and its response.
    {builder : Builder} {version : Nat} {params : Lean.Json} {r : ForkchoiceUpdatedResponse}
    -- The full update returns the response and the next node.
    (run : n.forkchoiceUpdatedCustodyStep builder version params = (.ok r, m))
    -- The response rejects the requested head.
    (bad : r.payloadStatus.status = .invalid) :
    -- The parameters identify the head that the node tried to validate.
    ∃ s attr, forkchoiceUpdatedParams version params = .ok (s, attr) ∧
      -- The resulting blocks are those of that validation.
      m.blocks = (n.validateChain n.blocks.size s.headBlockHash).blocks ∧
      -- The forkchoice state stays the same.
      m.forkchoice = n.forkchoice ∧
      -- With a nonzero hash the resulting node holds the requested head as invalid.
      ∀ last, r.payloadStatus.latestValidHash = some last → last ≠ ZERO_HASH →
        (∃ b, m.blocks[s.headBlockHash]? = some b ∧ b.validity = .invalid) ∧
        -- The hash names the first valid block on its chain.
        latestValidOnChain m.payloadTree s.headBlockHash = some last := by
  have h : (n.forkchoiceUpdatedStep version params).1 = .ok r := by
    rw [← forkchoiceUpdatedCustodyStep_answer n builder, run]
  cases accepted : (n.validateHead version params).headAccepted version params with
  | true =>
    rw [forkchoiceUpdatedStep_of_headAccepted _ _ _ accepted] at h
    cases h; cases bad
  | false =>
    rw [forkchoiceUpdatedStep_answer _ _ _ accepted] at h
    obtain ⟨answer, call, rfl⟩ := map_ok_iff.mp h
    obtain ⟨s, attr, status, head, hp, hu, he, -⟩ := forkchoiceUpdatedCall_ok_cases call
    obtain ⟨rfl, hl⟩ := latestValidOnChain_of_invalid_update hu (by rw [← he]; exact bad)
    have step : (n.forkchoiceUpdatedStep version params).2 = n.validateHead version params := by
      simp [forkchoiceUpdatedStep, accepted, forkchoiceUpdatedOnValidatedHead,
        appliedForkchoiceState, hp, hu]
    have out : (n.forkchoiceUpdatedCustodyStep builder version params).2 = m :=
      congrArg Prod.snd run
    rw [forkchoiceUpdatedCustodyStep_eq] at out
    have hf := (forkchoiceUpdatedBuildStep_keeps n builder version params).2.2
    rw [step] at hf
    have blocks := blocks_of_update run
    refine ⟨s, attr, hp, ?_, ?_, fun last name nz => ?_⟩
    · simpa [validateHead, hp] using blocks
    · rw [← out]; exact hf.trans (validateHead_forkchoice n version params).1
    · obtain ⟨⟨p, found, notValid⟩, latest⟩ := hl last (by rw [← he]; exact name) nz
      rw [payloadTree_lookup] at found
      obtain ⟨b, held, rfl⟩ := Option.map_eq_some_iff.mp found
      -- A head still accepted after validation would have answered `SYNCING`.
      simp only [headAccepted, hp, held, Option.any_some] at accepted
      change b.validity.isValid = false at notValid
      refine ⟨⟨b, by rw [blocks, held], ?_⟩, ?_⟩
      · cases hv : b.validity <;> simp [hv, Validity.isAccepted, Validity.isValid] at *
      · unfold payloadTree
        rw [blocks]
        exact latest

/-- An invalid update with a nonzero latest valid hash gives a path to that valid block. -/
theorem invalidDescent_of_forkchoiceUpdatedCustodyStep
    -- The execution anchor, the request and the response.
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    {builder : Builder} {version : Nat} {params : Lean.Json} {r : ForkchoiceUpdatedResponse}
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    -- The starting node holds only its anchor.
    (starts : ofAnchor config transition anchor initial total = some start)
    -- The node is reachable from that start.
    (reached : Reachable start n)
    -- The request names this forkchoice state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The update returns this response and node.
    (run : n.forkchoiceUpdatedCustodyStep builder version params = (.ok r, m))
    -- The response rejects the requested head.
    (bad : r.payloadStatus.status = .invalid)
    -- The response names a latest valid hash.
    (named : r.payloadStatus.latestValidHash = some last)
    -- A failed terminal check or a valid end before Paris would give zero.
    (nz : last ≠ ZERO_HASH) :
    -- The requested head and every block between it and the named valid ancestor are invalid.
    ∃ rest, m.InvalidDescent (state.headBlockHash :: rest) last ∧
      -- No hash repeats, including the valid end.
      (state.headBlockHash :: rest ++ [last]).Nodup := by
  obtain ⟨s, attr, hp, -, -, result⟩ := validateChain_of_invalid_custody_step run bad
  rw [decoded] at hp
  cases hp
  obtain ⟨⟨b, held, invalid⟩, latest⟩ := result last named nz
  have after : Reachable start m := by
    simpa only [run] using reached.forkchoiceUpdatedCustody builder version params
  have grounded := after.grounded (grounded_of_ofAnchor starts) (consistent_of_ofAnchor starts)
  obtain ⟨rest, v, path, distinct⟩ := grounded.descent _ b held invalid
  -- The walk on the updated tree and the invalid path have the same valid end.
  have same : v = last := Option.some.inj ((path.latestValidOnChain distinct).symm.trans latest)
  subst v
  exact ⟨rest, path, distinct⟩

/-- Chain validation keeps the lookup of every hash off the walk from the requested block. -/
private theorem validateChain_lookup_of_not_mem_ancestors (n : Node) {fuel : Nat} {top x : Hash32}
    (off : x ∉ ancestors n.payloadTree fuel top) :
    (n.validateChain fuel top).blocks[x]? = n.blocks[x]? := by
  induction fuel generalizing top with
  | zero => rfl
  | succ fuel ih =>
    simp only [validateChain]
    rcases hb : n.blocks[top]? with _ | ⟨block, pow, validity⟩
    · rfl
    cases validity with
    | valid _ | invalid => rfl
    | accepted version params =>
      simp only [ancestors, payloadTree_lookup, hb, Option.map_some, List.mem_cons, not_or] at off
      have inner := ih (top := block.2.header.parentHash) off.2
      dsimp only
      rcases (n.validateChain fuel block.2.header.parentHash).blocks[block.2.header.parentHash]?
        with _ | ⟨_, _, (_ | _ | _)⟩
      · exact inner
      · rw [executeOn_lookup_of_ne _ _ _ _ _ off.1]; exact inner
      · rw [recordBlock_lookup_of_ne _ _ off.1]; exact inner
      · exact inner

/-- Every valid block on the ancestor walk lies at or behind the first valid block. -/
private theorem mem_ancestors_of_find?_valid {tree : PayloadTree} {top x : Hash32} {fuel : Nat}
    (found : (ancestors tree fuel top).find? (fun y => (tree[y]?).any (·.valid)) = some last)
    (mem : x ∈ ancestors tree fuel top) (hx : (tree[x]?).any (·.valid) = true) :
    x ∈ ancestors tree fuel last := by
  induction fuel generalizing top with
  | zero => simp [ancestors] at mem
  | succ fuel ih =>
    cases ht : tree[top]? with
    | none => simp [ancestors, ht] at mem
    | some b =>
      cases hv : b.valid with
      | true =>
        simp [ancestors, ht, hv] at found
        exact found ▸ mem
      | false =>
        have ne : x ≠ top := by intro e; simp [e, ht, hv] at hx
        simp [ancestors, ht, hv] at found
        simp [ancestors, ht, ne] at mem
        exact (ancestors_prefix_of_le tree last (Nat.le_succ fuel)).subset (ih found mem)

/-- Two nodes with the same recent blocks have the same chain from each hash. -/
private theorem chainOf_eq_of_recent_eq
    (h : ∀ x : Hash32, (m.blocks[x]?).map KnownBlock.toRecentBlock =
      (n.blocks[x]?).map KnownBlock.toRecentBlock) (top : Hash32) :
    chainOf m.payloadTree top = chainOf n.payloadTree top := by
  have projections : Std.TreeMap.Equiv (m.blocks.map fun _ b => b.toRecentBlock)
      (n.blocks.map fun _ b => b.toRecentBlock) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro x
    simpa only [Std.TreeMap.getElem?_map] using h x
  have size : m.blocks.size = n.blocks.size := by simpa using projections.size_eq
  rw [chainOf, chainOf, ancestors_congr h,
    show m.payloadTree.size = n.payloadTree.size by simp [payloadTree, size]]

/-- A stored valid post-state agrees with validity in the payload tree. -/
private theorem validPostState_isSome (n : Node) (x : Hash32) :
    (n.validPostState x).isSome = (n.payloadTree[x]?).any (·.valid) := by
  rw [payloadTree_lookup, validPostState]
  rcases n.blocks[x]? with _ | ⟨_, _, validity⟩
  · rfl
  · cases validity <;> rfl

/-- After validation, a block is valid iff it was valid before or lies on the named chain. -/
private theorem valid_after_validation {top root : Hash32} (fresh : m.blocks[root]? = none)
    (parents : m.ValidParents root) (step : Reachable n m)
    (blocks : m.blocks = (n.validateChain n.blocks.size top).blocks)
    (paths : ∀ y, chainOf m.payloadTree y = chainOf n.payloadTree y)
    (hl : latestValidOnChain m.payloadTree top = some last) (x : Hash32) :
    (m.validPostState x).isSome ↔
      (n.validPostState x).isSome ∨ x ∈ chainOf n.payloadTree last := by
  constructor
  · intro hv
    by_cases hit : x ∈ chainOf n.payloadTree top
    · right
      rw [← paths] at hit ⊢
      rw [latestValidOnChain_eq] at hl
      exact mem_ancestors_of_find?_valid hl hit ((validPostState_isSome m x).symm.trans hv)
    · left
      have eq : m.blocks[x]? = n.blocks[x]? := by
        rw [blocks]
        exact validateChain_lookup_of_not_mem_ancestors n
          (by simpa [chainOf, payloadTree] using hit)
      simpa only [validPostState, eq] using hv
  · rintro (hv | hx)
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hv
      exact Option.isSome_iff_exists.mpr ⟨s, step.validPostState hs⟩
    · have h := (latestValidOnChain_spec hl).2
      rw [← validPostState_isSome] at h
      obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp h
      rw [← paths] at hx
      exact Option.isSome_iff_exists.mpr (parents.ancestors_valid fresh _ hs hx)

variable {networkId : Nat} {setup : TrustedSetup} {a b : ChainView}

/-- The safe, finalized and pending blocks of a node's chain view. -/
private theorem tags_of_chainView (view : n.chainView networkId setup = some a) :
    a.safe = namedBlock n.forkchoice.safeBlockHash ∧
    a.finalized = namedBlock n.forkchoice.finalizedBlockHash ∧ a.pending = none := by
  obtain ⟨hc, hs⟩ := mapM_of_chainView view
  simp only [chainView, hc, hs, Option.bind_eq_bind, Option.bind_some, a.nonempty, ↓reduceDIte,
    Option.some.injEq] at view
  exact ⟨congrArg ChainView.safe view.symm, congrArg ChainView.finalized view.symm,
    congrArg ChainView.pending view.symm⟩

/-- Every record found by hash in a chain view is the node's valid record of that hash. -/
private theorem validRecord_of_byHash (view : n.chainView networkId setup = some a) {x : Hash32}
    {r : BlockRecord} (found : a.byHash x = some r) : n.validRecord x = some r := by
  have hx : r.hash = x := by simpa using List.find?_some found
  exact hx ▸ validRecord_of_mem_chainView view (List.mem_of_find?_eq_some found)

/-- Block-parameter answers change iff the query is a hash miss on the named block's chain. -/
private theorem resolve_ne_iff_of_new_hits (canon : b.canonical = a.canonical)
    (tags : b.safe = a.safe ∧ b.finalized = a.finalized ∧ b.pending = a.pending)
    (keep : ∀ x r, a.byHash x = some r → b.byHash x = some r)
    (hits : ∀ x, (b.byHash x).isSome ↔ (a.byHash x).isSome ∨ x ∈ chainOf n.payloadTree last)
    (q : BlockParam) : b.resolve q ≠ a.resolve q ↔ ∃ x c, q = .hash x c ∧
      a.byHash x = none ∧ x ∈ chainOf n.payloadTree last := by
  obtain ⟨hs, hf, hp⟩ := tags
  cases q with
  | number num => simp [ChainView.resolve, ChainView.byNumber, canon]
  | tag t =>
    have eq : b.canonicalByHash = a.canonicalByHash := by
      funext x
      simp [ChainView.canonicalByHash, canon]
    cases t <;> simp [ChainView.resolve, ChainView.byTag, eq,
      ChainView.head, ChainView.lowest, canon, hs, hf, hp]
  | hash x c =>
    cases ha : a.byHash x with
    | some r => simp [ChainView.resolve, keep x r ha, ha, ChainView.canonicalByHash, canon]
    | none =>
      have hit := hits x
      simp only [ha, Option.isSome_none, Bool.false_eq_true, false_or] at hit
      cases hb : b.byHash x <;> simp [ChainView.resolve, ha, ← hit, hb]
      split <;> simp

/-- A custody step keeps the chains, the valid records and the absence of the root's block. -/
private theorem records_of_custody_step {node nextNode startNode : Node} {version : Nat}
    {params : Lean.Json} {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {postState : Execution.State.State} {totalDifficulty : Nat}
    {builder : Builder} {reply : Except EngineError ForkchoiceUpdatedResponse}
    -- The starting node knows the anchor as its only block.
    (initial : Node.ofAnchor config transition anchor postState totalDifficulty = some startNode)
    -- The node is reachable from that starting node.
    (reach : Reachable startNode node)
    -- The node knows no block under the anchor's parent hash, which would close a hash cycle.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a reply and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (reply, nextNode)) :
    -- The updated node is reachable from the node.
    Reachable node nextNode ∧
    -- The updated node still knows no block under the anchor's parent hash.
    nextNode.blocks[anchor.header.parentHash]? = none ∧
    -- The chain from each hash is the same.
    (∀ hash, chainOf nextNode.payloadTree hash = chainOf node.payloadTree hash) ∧
    -- Each valid record of the node is a record of the updated node.
    ∀ hash record, node.validRecord hash = some record →
      nextNode.validRecord hash = some record := by
  have step : Reachable node nextNode := by
    simpa only [run] using
      (Reachable.refl (start := node)).forkchoiceUpdatedCustody builder version params
  have same := recent_of_full (full_of_forkchoiceUpdatedCustodyStep run)
  have fresh : nextNode.blocks[anchor.header.parentHash]? = none := by
    simpa [root] using same anchor.header.parentHash
  refine ⟨step, fresh, chainOf_eq_of_recent_eq same, fun hash record h => ?_⟩
  obtain ⟨_, _, known⟩ := validRecord_some h
  exact (Reachable.validRecord_eq initial reach step fresh
    (validPostState_eq_some_iff.mpr ⟨_, known, rfl⟩)).trans h

/-- An `INVALID` forkchoice update keeps the canonical RPC records. -/
theorem forkchoiceUpdatedCustodyStep_invalid_canonical {node nextNode startNode : Node}
    {version : Nat} {params : Lean.Json} {config : ChainConfig}
    {transition : TransitionConfiguration} {anchor : RecentBlock}
    {postState : Execution.State.State} {totalDifficulty : Nat}
    {builder : Builder} {response : ForkchoiceUpdatedResponse}
    {networkId : Nat} {setup : TrustedSetup} {preView postView : ChainView}
    -- The starting node knows the anchor as its only block.
    (initial : Node.ofAnchor config transition anchor postState totalDifficulty = some startNode)
    -- The node is reachable from that starting node.
    (reach : Reachable startNode node)
    -- The node knows no block under the anchor's parent hash, which would close a hash cycle.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a response and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (.ok response, nextNode))
    -- The update rejects the proposed head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The chain view before the update.
    (pre : node.chainView networkId setup = some preView)
    -- The chain view after the update.
    (post : nextNode.chainView networkId setup = some postView) :
    -- The canonical block records agree in order, including receipts and logs.
    postView.canonical = preView.canonical := by
  obtain ⟨-, -, -, -, choice, -⟩ := validateChain_of_invalid_custody_step run invalid
  obtain ⟨-, -, paths, replay⟩ := records_of_custody_step initial reach root run
  obtain ⟨oldChain, -⟩ := mapM_of_chainView pre
  obtain ⟨newChain, -⟩ := mapM_of_chainView post
  have hashes : nextNode.canonicalHashes = node.canonicalHashes := by
    rw [canonicalHashes, choice, paths]; rfl
  rw [hashes] at newChain
  apply Option.some.inj
  rw [← newChain, ← oldChain]
  apply mapM_congr
  intro hash member
  have ok := isSome_mapM_iff.mp (by rw [oldChain]; rfl) hash member
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp ok
  exact (replay _ _ h).trans h.symm

/-- After an `INVALID` update naming a nonzero hash, RPC answers change exactly on its chain. -/
theorem forkchoiceUpdatedCustodyStep_invalid_resolve_ne_iff {node nextNode startNode : Node}
    {version : Nat} {params : Lean.Json} {latestHash : Hash32} {config : ChainConfig}
    {transition : TransitionConfiguration} {anchor : RecentBlock}
    {postState : Execution.State.State} {totalDifficulty : Nat}
    {builder : Builder} {response : ForkchoiceUpdatedResponse}
    {networkId : Nat} {setup : TrustedSetup} {preView postView : ChainView}
    -- The starting node knows the anchor as its only block.
    (initial : Node.ofAnchor config transition anchor postState totalDifficulty = some startNode)
    -- The node is reachable from that starting node.
    (reach : Reachable startNode node)
    -- The node knows no block under the anchor's parent hash, which would close a hash cycle.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a response and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (.ok response, nextNode))
    -- The update rejects the proposed head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The response names a latest valid hash.
    (named : response.payloadStatus.latestValidHash = some latestHash)
    -- The named hash is nonzero: neither a failed terminal check nor a PoW latest valid block.
    (nonzero : latestHash ≠ ZERO_HASH)
    -- The chain view before the update.
    (pre : node.chainView networkId setup = some preView)
    -- The chain view after the update.
    (post : nextNode.chainView networkId setup = some postView)
    -- Any RPC block query parameter.
    (query : BlockParam) :
    -- The resolved answer changes across the update.
    postView.resolve query ≠ preView.resolve query ↔
      -- The query looks up a block by hash with either canonicality flag.
      ∃ hash requireCanonical, query = .hash hash requireCanonical ∧
        -- The previous view held no record for that hash.
        preView.byHash hash = none ∧
        -- The hash lies at the named latest valid block or among its known ancestors.
        hash ∈ chainOf node.payloadTree latestHash := by
  obtain ⟨s, -, -, blocks, choice, latest⟩ := validateChain_of_invalid_custody_step run invalid
  obtain ⟨step, fresh, paths, replay⟩ := records_of_custody_step initial reach root run
  have canon :=
    forkchoiceUpdatedCustodyStep_invalid_canonical initial reach root run invalid pre post
  obtain ⟨oldSafe, oldFinal, oldPending⟩ := tags_of_chainView pre
  obtain ⟨newSafe, newFinal, newPending⟩ := tags_of_chainView post
  have hits (hash : Hash32) : (postView.byHash hash).isSome ↔
      (preView.byHash hash).isSome ∨ hash ∈ chainOf node.payloadTree latestHash := by
    simp only [ChainView.byHash, List.find?_isSome, beq_iff_eq, mem_chainView_iff post,
      mem_chainView_iff pre]
    exact valid_after_validation fresh
      ((reach.trans step).validParents (validParents_of_ofAnchor initial))
      step blocks paths (latest latestHash named nonzero).2 hash
  refine resolve_ne_iff_of_new_hits canon ?_ ?_ hits query
  · simp [oldSafe, oldFinal, oldPending, newSafe, newFinal, newPending, choice]
  · intro hash record found
    obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp ((hits hash).mpr (.inl (by rw [found]; rfl)))
    exact hs.trans ((validRecord_of_byHash post hs).symm.trans
      (replay _ _ (validRecord_of_byHash pre found)))

end EthLib.Engine.Node
