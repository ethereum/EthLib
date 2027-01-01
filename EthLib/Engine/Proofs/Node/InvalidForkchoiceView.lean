-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Engine.Proofs.Node.Custody
public import EthLib.Engine.Proofs.Node.Replay
import EthLib.Engine.Proofs.Node.View

/-!
# Proofs: RPC block lookups after an INVALID forkchoice update

An INVALID forkchoice update with a nonzero latest valid hash keeps canonical chain records.

RPC lookups differ only for prior misses by hash on the named latest valid block's chain.

Source: [Engine API][paris] (`engine_forkchoiceUpdatedV1`).

[paris]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

public section

namespace EthLib.Engine.Node

open EthLib EthLib.Base EthLib.Engine EthLib.Engine.Node EthLib.Execution.Rpc
open EthLib.Execution.Blocks (RecentBlock)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {n m : Node} {last : Hash32}

/-- A nonzero latest valid hash comes from the chain walk, not a terminal or PoW failure. -/
private theorem invalid_update {t : TransitionConfiguration} {tree : PayloadTree}
    {f : Option Hash32} {s : ForkchoiceState} {hs : Option Hash32} {ps : PayloadStatus}
    (run : forkchoiceUpdated t tree f s = .ok { payloadStatus := ps, head := hs })
    (bad : ps.status = .invalid) (name : ps.latestValidHash = some last) (nz : last ≠ ZERO_HASH) :
    hs = none ∧ latestValidOnChain tree s.headBlockHash = some last := by
  have pair : hs = none ∧ latestValidHash tree s.headBlockHash = some last := by
    cases known : tree[s.headBlockHash]? <;> simp only [forkchoiceUpdated, known] at run
    all_goals repeat' split at run
    all_goals simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at run
    all_goals obtain ⟨rfl, rfl⟩ := run
    all_goals simp_all
  obtain ⟨w, b, hw, _, hl⟩ := latestValidHash_eq_some_iff.mp pair.2
  split at hl
  · exact (nz hl).elim
  · exact ⟨pair.1, hl.symm ▸ hw⟩

/-- An INVALID custody step keeps forkchoice state and validates only along the requested head. -/
private theorem invalid_step {builder : Builder} {version : Nat} {params : Lean.Json}
    {r : ForkchoiceUpdatedResponse}
    (run : n.forkchoiceUpdatedCustodyStep builder version params = (.ok r, m))
    (bad : r.payloadStatus.status = .invalid) (name : r.payloadStatus.latestValidHash = some last)
    (nz : last ≠ ZERO_HASH) :
    ∃ top, m.blocks = (n.validateChain n.blocks.size top).blocks ∧ m.forkchoice = n.forkchoice ∧
      latestValidOnChain m.payloadTree top = some last := by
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
    obtain ⟨rfl, hl⟩ := invalid_update hu
      (by rw [← he]; exact bad) (by rw [← he]; exact name) nz
    have step : (n.forkchoiceUpdatedStep version params).2 = n.validateHead version params := by
      simp [forkchoiceUpdatedStep, accepted, forkchoiceUpdatedOnValidatedHead,
        appliedForkchoiceState, hp, hu]
    have out : (n.forkchoiceUpdatedCustodyStep builder version params).2 = m :=
      congrArg Prod.snd run
    rw [forkchoiceUpdatedCustodyStep_eq] at out
    obtain ⟨hb, _, hf⟩ := forkchoiceUpdatedBuildStep_keeps n builder version params
    rw [step] at hb hf
    have blocks : m.blocks = (n.validateHead version params).blocks := by rw [← out]; exact hb
    refine ⟨s.headBlockHash, ?_, ?_, ?_⟩
    · simpa [validateHead, hp] using blocks
    · rw [← out]; exact hf.trans (validateHead_forkchoice n version params).1
    · unfold payloadTree; rw [blocks]; exact hl

/-- Chain validation keeps every recent block and only changes verdicts on the requested path. -/
private theorem validation_path (n : Node) (fuel : Nat) (top x : Hash32) :
    let after := n.validateChain fuel top
    (after.blocks[x]?).map KnownBlock.toRecentBlock = (n.blocks[x]?).map KnownBlock.toRecentBlock ∧
    (x ∉ ancestors n.payloadTree fuel top → after.blocks[x]? = n.blocks[x]?) := by
  induction fuel generalizing top with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ fuel ih =>
    simp only [validateChain]
    rcases hb : n.blocks[top]? with _ | ⟨block, pow, validity⟩
    · exact ⟨rfl, fun _ => rfl⟩
    cases validity with
    | valid _ | invalid => exact ⟨rfl, fun _ => rfl⟩
    | accepted version params =>
      let parent := block.2.header.parentHash
      let prior := n.validateChain fuel parent
      obtain ⟨keep, off⟩ := ih parent
      simp only [ancestors, payloadTree_lookup, hb, Option.map_some, List.mem_cons]
      by_cases e : x = top
      · subst x
        simp only [hb, Option.map_some, true_or, not_true_eq_false, false_implies, and_true]
        rw [hb] at keep
        rcases prior.blocks[parent]? with _ | ⟨_, _, (post | _ | _)⟩
        · exact keep
        · simp only [executeOn]
          cases newPayloadOnChain prior.transition (prior.totalDifficulty parent)
              (prior.chainAt parent post) version params with
          | error _ => exact keep
          | ok answer =>
            simp only [recordExecution]
            cases answer.imported with
            | some _ => simp [recordBlock, KnownBlock.toRecentBlock]
            | none =>
              by_cases failed : answer.payloadStatus.status = .invalid
              · simp [failed, recordBlock, KnownBlock.toRecentBlock]
              · simp only [failed, ↓reduceIte]; exact keep
        · simp [recordBlock, KnownBlock.toRecentBlock]
        · exact keep
      · simp only [e, false_or]
        rcases prior.blocks[parent]? with _ | ⟨_, _, (_ | _ | _)⟩
        · exact ⟨keep, off⟩
        · rw [executeOn_lookup_of_ne _ _ _ _ _ e]; exact ⟨keep, off⟩
        · rw [recordBlock_lookup_of_ne _ _ e]; exact ⟨keep, off⟩
        · exact ⟨keep, off⟩

/-- Every valid block on the ancestor walk lies at or behind the first valid block. -/
private theorem first_valid {tree : PayloadTree} {top x : Hash32} {fuel : Nat}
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

/-- Matching recent-block projections give identical ancestor chains. -/
private theorem paths_eq (h : ∀ x : Hash32, (m.blocks[x]?).map KnownBlock.toRecentBlock =
    (n.blocks[x]?).map KnownBlock.toRecentBlock) (top : Hash32) :
    chainOf m.payloadTree top = chainOf n.payloadTree top := by
  have projections : Std.TreeMap.Equiv (m.blocks.map fun _ b => b.toRecentBlock)
      (n.blocks.map fun _ b => b.toRecentBlock) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro x
    simpa only [Std.TreeMap.getElem?_map] using h x
  have size : m.blocks.size = n.blocks.size := by simpa using projections.size_eq
  have walk (fuel : Nat) (x : Hash32) :
      ancestors m.payloadTree fuel x = ancestors n.payloadTree fuel x := by
    induction fuel generalizing x with
    | zero => rfl
    | succ fuel ih =>
      have eq := h x
      simp only [ancestors, payloadTree_lookup]
      cases hm : m.blocks[x]? <;> cases hn : n.blocks[x]? <;> simp [hm, hn] at eq ⊢
      rw [ih, KnownBlock.toKnownPayload, KnownBlock.toKnownPayload, eq]
  rw [chainOf, chainOf, walk,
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
      exact first_valid hl hit ((validPostState_isSome m x).symm.trans hv)
    · left
      have eq : m.blocks[x]? = n.blocks[x]? := by
        rw [blocks]
        exact (validation_path n n.blocks.size top x).2 (by simpa [chainOf, payloadTree] using hit)
      simpa only [validPostState, eq] using hv
  · rintro (hv | hx)
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hv
      exact Option.isSome_iff_exists.mpr ⟨s, step.validPostState hs⟩
    · have h := (latestValidOnChain_spec hl).2
      rw [← validPostState_isSome] at h
      obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp h
      rw [← paths] at hx
      exact Option.isSome_iff_exists.mpr (parents.ancestors_valid fresh _ hs hx)

variable {id : Nat} {setup : TrustedSetup} {a b : ChainView}

/-- Unpack the canonical, side, and tag fields of a node's chain view. -/
private theorem view_fields (view : n.chainView id setup = some a) :
    n.canonicalHashes.mapM n.validRecord = some a.canonical ∧
    (n.validHashes.filter (· ∉ n.canonicalHashes)).mapM n.validRecord = some a.side ∧
    a.safe = namedBlock n.forkchoice.safeBlockHash ∧
    a.finalized = namedBlock n.forkchoice.finalizedBlockHash ∧ a.pending = none := by
  simp only [chainView, Option.bind_eq_bind, Option.bind_eq_some_iff] at view
  obtain ⟨_, hc, _, hs, h⟩ := view
  split at h <;> cases h
  exact ⟨hc, hs, rfl, rfl, rfl⟩

/-- Every record found by hash in a chain view comes from the node's valid record. -/
private theorem lookup_some (view : n.chainView id setup = some a) {x : Hash32} {r : BlockRecord}
    (found : a.byHash x = some r) : n.validRecord x = some r := by
  have mem := List.mem_of_find?_eq_some found
  have hx : r.hash = x := by simpa using List.find?_some found
  obtain ⟨hc, hs, _⟩ := view_fields view
  have go {xs : List Hash32} {ys : List BlockRecord} (h : xs.mapM n.validRecord = some ys)
      (hr : r ∈ ys) : n.validRecord x = some r := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    rw [mapM_some_getElem? h] at hi
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hi
    rwa [← hx, (validRecord_some he).1]
  exact (List.mem_append.mp mem).elim (go hc) (go hs)

/-- Block-parameter answers change iff the query is a hash miss on the named block's chain. -/
private theorem resolve_delta (canon : b.canonical = a.canonical)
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

/-- Shared setup for canonical preservation and lookup change after an INVALID update. -/
private theorem invalid_view_facts {node nextNode startNode : Node} {version : Nat}
    {params : Lean.Json} {latestHash : Hash32} {config : ChainConfig}
    {transition : TransitionConfiguration} {anchor : RecentBlock}
    {postState : Execution.State.State} {totalDifficulty : Nat}
    {builder : Builder} {response : ForkchoiceUpdatedResponse}
    {networkId : Nat} {setup : TrustedSetup} {preView postView : ChainView}
    -- The starting node knows the anchor as its only block.
    (initial : Node.ofAnchor config transition anchor postState totalDifficulty = some startNode)
    -- The node is reachable from that starting node.
    (reach : Reachable startNode node)
    -- No block is stored under the anchor's parent hash.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a response and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (.ok response, nextNode))
    -- The update rejects the proposed head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The response names a latest valid hash.
    (named : response.payloadStatus.latestValidHash = some latestHash)
    -- The named hash is nonzero.
    (nonzero : latestHash ≠ ZERO_HASH)
    -- The chain view before the update.
    (pre : node.chainView networkId setup = some preView)
    -- The chain view after the update.
    (post : nextNode.chainView networkId setup = some postView) :
    -- Canonical records agree in order.
    postView.canonical = preView.canonical ∧
    -- Resolved answers differ only for prior hash misses on the named block's chain.
    ∀ query, postView.resolve query ≠ preView.resolve query ↔
      ∃ hash requireCanonical, query = .hash hash requireCanonical ∧
        preView.byHash hash = none ∧
        hash ∈ chainOf node.payloadTree latestHash := by
  obtain ⟨head, blocks, choice, latest⟩ := invalid_step run invalid named nonzero
  have step : Reachable node nextNode := by
    simpa only [run] using
      (Reachable.refl (start := node)).forkchoiceUpdatedCustody builder version params
  have later := reach.trans step
  have same (hash : Hash32) : (nextNode.blocks[hash]?).map KnownBlock.toRecentBlock =
      (node.blocks[hash]?).map KnownBlock.toRecentBlock := by
    rw [blocks]; exact (validation_path node node.blocks.size head hash).1
  have fresh : nextNode.blocks[anchor.header.parentHash]? = none := by
    simpa [root] using same anchor.header.parentHash
  have paths := paths_eq same
  have replay {hash : Hash32} {record : BlockRecord} (h : node.validRecord hash = some record) :
      nextNode.validRecord hash = some record := by
    obtain ⟨_, _, known⟩ := validRecord_some h
    exact (Reachable.validRecord_eq initial reach step fresh
      (validPostState_eq_some_iff.mpr ⟨_, known, rfl⟩)).trans h
  obtain ⟨oldChain, _, oldSafe, oldFinal, oldPending⟩ := view_fields pre
  obtain ⟨newChain, _, newSafe, newFinal, newPending⟩ := view_fields post
  have canon : postView.canonical = preView.canonical := by
    have hashes : nextNode.canonicalHashes = node.canonicalHashes := by
      rw [canonicalHashes, choice, paths]; rfl
    rw [hashes] at newChain
    apply Option.some.inj
    rw [← newChain, ← oldChain]
    apply mapM_congr
    intro hash member
    have ok := isSome_mapM_iff.mp (by rw [oldChain]; rfl) hash member
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp ok
    exact (replay h).trans h.symm
  have hits (hash : Hash32) : (postView.byHash hash).isSome ↔
      (preView.byHash hash).isSome ∨ hash ∈ chainOf node.payloadTree latestHash := by
    simp only [ChainView.byHash, List.find?_isSome, beq_iff_eq, mem_chainView_iff post,
      mem_chainView_iff pre]
    exact valid_after_validation fresh (later.validParents (validParents_of_ofAnchor initial))
      step blocks paths latest hash
  refine ⟨canon, resolve_delta canon ?_ ?_ hits⟩
  · simp [oldSafe, oldFinal, oldPending, newSafe, newFinal, newPending, choice]
  · intro hash record found
    obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp ((hits hash).mpr (.inl (by rw [found]; rfl)))
    exact hs.trans ((lookup_some post hs).symm.trans (replay (lookup_some pre found)))

/-- An INVALID forkchoice update with a nonzero latest valid hash keeps canonical RPC records. -/
theorem forkchoiceUpdatedCustodyStep_invalid_canonical {node nextNode startNode : Node}
    {version : Nat} {params : Lean.Json} {latestHash : Hash32} {config : ChainConfig}
    {transition : TransitionConfiguration} {anchor : RecentBlock}
    {postState : Execution.State.State} {totalDifficulty : Nat}
    {builder : Builder} {response : ForkchoiceUpdatedResponse}
    {networkId : Nat} {setup : TrustedSetup} {preView postView : ChainView}
    -- The starting node knows the anchor as its only block.
    (initial : Node.ofAnchor config transition anchor postState totalDifficulty = some startNode)
    -- The node is reachable from that starting node.
    (reach : Reachable startNode node)
    -- No block is stored under the anchor's parent hash.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a response and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (.ok response, nextNode))
    -- The update rejects the proposed head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The response names a latest valid hash.
    (named : response.payloadStatus.latestValidHash = some latestHash)
    -- The named hash is nonzero, ruling out terminal and proof-of-work failures.
    (nonzero : latestHash ≠ ZERO_HASH)
    -- The chain view before the update.
    (pre : node.chainView networkId setup = some preView)
    -- The chain view after the update.
    (post : nextNode.chainView networkId setup = some postView) :
    -- The canonical block records agree in order, including receipts and logs.
    postView.canonical = preView.canonical :=
  (invalid_view_facts initial reach root run invalid named nonzero pre post).1

/-- After an INVALID update naming a nonzero hash, RPC answers change only on its chain.

Answers differ exactly for prior misses by hash on the chain of the named latest valid block. -/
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
    -- No block is stored under the anchor's parent hash.
    (root : node.blocks[anchor.header.parentHash]? = none)
    -- The forkchoice update returns a response and the updated node.
    (run : node.forkchoiceUpdatedCustodyStep builder version params = (.ok response, nextNode))
    -- The update rejects the proposed head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The response names a latest valid hash.
    (named : response.payloadStatus.latestValidHash = some latestHash)
    -- The named hash is nonzero, ruling out terminal and proof-of-work failures.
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
        -- The hash lies at the named latest valid block or among its ancestors.
        hash ∈ chainOf node.payloadTree latestHash :=
  (invalid_view_facts initial reach root run invalid named nonzero pre post).2 query

end EthLib.Engine.Node
