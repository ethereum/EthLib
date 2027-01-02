module

public import EthLib.Consensus.Proofs.ForkChoice.OptimisticInterleave
public import EthLib.Engine.Proofs.Node.Agreement
public import EthLib.Engine.Proofs.Node.InvalidForkchoiceView
import EthLib.Engine.Proofs.Node.Accepted
import EthLib.Engine.Proofs.Node.LatestValid
import EthLib.Engine.Proofs.Node.Proposal

/-!
# Proofs: an invalid payload removes no block that an execution node knows as valid

From Capella to Fulu, an execution node may answer `INVALID` for the payload of a held block.

The beacon node removes from the block, or from a block whose held parent has the named hash.

That removal succeeds, and keeps every block valid at this node or another from the same start.

Otherwise the two execution nodes hold two blocks under one hash, a collision of Keccak-256.

See Paris [payload validation][validation], step 3, and [forkchoice updates][update], steps 4 and 9.

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[update]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

public section

namespace EthLib.Engine.Node

open EthLib EthLib.Base
open EthLib.Consensus.Store

variable {preset : Consensus.Preset} {fork : Fork} {store : Consensus.Store preset fork}

/-- The walk back from a block whose payload starts a path of invalid blocks stops on that path.

It stops at a held block whose payload the node knows as invalid, or it leaves the store. -/
private theorem firstInvalidBlock_on_descent {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- Each known parent sits below its child.
    (lower : store.ParentsBelow)
    -- The payload of each held block builds on the payload of its held parent.
    (link : ∀ (r : Consensus.Root) (block parent : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some block → store.blocks[block.parentRoot]? = some parent →
      (block.body.executionPayload range).parentHash =
        (parent.body.executionPayload range).blockHash)
    {node : Node}
    -- The node knows the payload of each held block, with the parent hash of that payload.
    (known : ∀ (r : Consensus.Root) (block : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some block →
      ∃ b, node.blocks[(block.body.executionPayload range).blockHash]? = some b ∧
        b.toRecentBlock.header.parentHash = (block.body.executionPayload range).parentHash)
    {latest v : Hash32}
    -- The hash `latest` names each held block whose payload has the hash `v`.
    (marked : ∀ (r : Consensus.Root) (block : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some block → (block.body.executionPayload range).blockHash = v →
      Consensus.marksLatestValid latest block = true) :
    -- A held block at `child`, below `root`, whose payload starts a path of invalid blocks.
    ∀ (child root : Consensus.Root) (block : Consensus.BeaconBlock preset fork)
      (rest : List Hash32), store.blocks[child]? = some block → block.parentRoot = root →
      node.InvalidDescent ((block.body.executionPayload range).blockHash :: rest) v →
      -- The walk from `root` succeeds,
      ∃ found, store.firstInvalidBlock latest child root = .ok found ∧
        -- and a root it finds is `child` or an ancestor, with a payload known as invalid,
        ∀ first, found = some first →
          (blockTree lower).Ancestor (some first) (some child) ∧
          ∃ value : Consensus.BeaconBlock preset fork, store.blocks[first]? = some value ∧
            (∃ c, node.blocks[(value.body.executionPayload range).blockHash]? = some c ∧
              c.validity = .invalid) ∧
            -- and a held parent that the hash `latest` names.
            ∃ p, store.blocks[value.parentRoot]? = some p ∧
              Consensus.marksLatestValid latest p = true := by
  intro child root
  induction child, root using firstInvalidBlock.induct (store := store)
    (latestValidHash := latest) with
  | case1 child root rootFound =>
    exact fun _ _ _ _ _ => ⟨none, firstInvalidBlock_of_unknown rootFound, fun _ h => by cases h⟩
  | case2 child root b rootFound marks =>
    intro block rest found parent descent
    obtain ⟨c, hc, hi, -⟩ := descent
    exact ⟨some child, firstInvalidBlock_of_named rootFound marks,
      fun first h => by cases h; exact ⟨.refl _, block, found, ⟨c, hc, hi⟩, b, parent ▸ rootFound,
        marks⟩⟩
  | case3 child root b rootFound unmarked orphan =>
    exact fun _ _ _ _ _ => ⟨none, firstInvalidBlock_of_orphan rootFound (by simpa using unmarked)
      orphan, fun _ h => by cases h⟩
  | case4 child root value rootFound unmarked p parentFound parentLower ih =>
    intro block rest found parent descent
    subst parent
    -- The payload of the parent is the next block of the path, and it is not its valid end.
    obtain ⟨c, hc, -, hp, hr⟩ := descent
    obtain ⟨c', hc', same⟩ := known child block found
    rw [hc] at hc'
    cases hc'
    have next : rest.headD v = (value.body.executionPayload range).blockHash := by
      rw [← link child block value found rootFound, ← same]
      exact hp.symm
    cases rest with
    | nil => exact absurd (marked _ value rootFound next.symm) (by simpa using unmarked)
    | cons x rest =>
      simp only [List.headD_cons] at next
      subst next
      obtain ⟨out, walked, spec⟩ := ih value rest rootFound rfl hr
      refine ⟨out, ?_, fun first h => ?_⟩
      · rw [firstInvalidBlock_of_parent rootFound (by simpa using unmarked) parentFound
          parentLower]
        exact walked
      · obtain ⟨above, spec⟩ := spec first h
        exact ⟨ancestor_of_parent lower found above, spec⟩
  | case5 child root b rootFound unmarked p parentFound notLower =>
    exact absurd (lower root b p rootFound parentFound) notLower

/-- A property that passes from each known parent to its child holds at each known block above. -/
private theorem descendant_induction (lower : store.ParentsBelow) (holds : Consensus.Root → Prop)
    (step : ∀ (r : Consensus.Root) b p, store.blocks[r]? = some b →
      store.blocks[b.parentRoot]? = some p → holds b.parentRoot → holds r)
    {first : Consensus.Root} {firstBlock : Consensus.BeaconBlock preset fork}
    (firstFound : store.blocks[first]? = some firstBlock) (start : holds first)
    {r : Consensus.Root} {b : Consensus.BeaconBlock preset fork} (found : store.blocks[r]? = some b)
    (above : (blockTree lower).Ancestor (some first) (some r)) : holds r := by
  obtain ⟨n, path⟩ := above
  induction n generalizing r b with
  | zero =>
    cases path
    exact start
  | succ n ih =>
    rw [Function.iterate_succ_apply, blockTree_parent_of found] at path
    obtain ⟨p, parentFound⟩ := known_of_ancestor lower firstFound ⟨n, path⟩
    exact step r b p found parentFound (ih parentFound path)

/-- A block whose parent has no valid post-state has none either, unless that parent is the root. -/
private theorem validPostState_eq_none_of_parent {node : Node} {root hash : Hash32}
    {b : KnownBlock} (parents : node.ValidParents root) (hb : node.blocks[hash]? = some b)
    (ne : b.toRecentBlock.header.parentHash ≠ root)
    (bad : node.validPostState b.toRecentBlock.header.parentHash = none) :
    node.validPostState hash = none := by
  cases hs : node.validPostState hash with
  | none => rfl
  | some s =>
    obtain ⟨c, hc, hv⟩ := validPostState_eq_some_iff.mp hs
    rw [hb] at hc
    cases hc
    rcases parents.parent hash b s hb hv with ⟨t, ht⟩ | same
    · rw [bad] at ht
      cases ht
    · exact absurd same ne

/-- The two stores remove from the same root and keep blocks valid at either execution node. -/
structure InvalidPayloadRemoval
    (config : Consensus.Config) (anchorState : Consensus.BeaconState preset fork)
    (anchorBlock block : Consensus.BeaconBlock preset fork)
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (store : Consensus.Store preset fork) (optimistic : Consensus.OptimisticStore preset fork)
    (next two : Node) (last : Hash32) (root first : Consensus.Root)
    (after : Consensus.Store preset fork)
    (kept : Consensus.OptimisticStore preset fork) : Prop where
  /-- If the walk finds no parent with the named payload, removal starts at the reported root. -/
  walk : ∃ found, store.firstInvalidBlock last root block.parentRoot = .ok found ∧
    first = found.getD root
  /-- The handler removes from the selected root. -/
  handler : store.onInvalidPayload block (some last) = store.removeDescendants first
  /-- Fork choice removes the first invalid block and its descendants. -/
  removed : store.removeDescendants first = .ok after
  /-- The first root is the reported root or the child of a block with the named payload. -/
  selection : first = root ∨ ∃ (value parent : Consensus.BeaconBlock preset fork),
    store.blocks[first]? = some value ∧ store.blocks[value.parentRoot]? = some parent ∧
    last = (parent.body.executionPayload range).blockHash
  /-- The answering node knows the payload at the first root as invalid. -/
  invalid : ∃ (value : Consensus.BeaconBlock preset fork) (d : KnownBlock),
    store.blocks[first]? = some value ∧
    next.blocks[(value.body.executionPayload range).blockHash]? = some d ∧ d.validity = .invalid
  /-- The optimistic store clears roots from the same block. -/
  cleared : optimistic.onInvalidatedPayload first = .ok kept
  /-- The two stores can take further steps together. -/
  steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock kept after
  /-- The first invalid block leaves. -/
  firstGone : after.blocks[first]? = none
  /-- The reported block leaves. -/
  gone : after.blocks[root]? = none
  /-- No remaining block has the reported block as its parent. -/
  remaining : ∀ (r : Consensus.Root) b, after.blocks[r]? = some b →
    store.blocks[r]? = some b ∧ b.parentRoot ≠ root
  /-- Every optimistic root stays exactly when its block stays. -/
  tracked : ∀ r ∈ optimistic.optimisticRoots, r ∈ kept.optimisticRoots ↔ after.blocks.contains r
  /-- Every held block with a payload valid at either execution node stays. -/
  valid : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
    store.blocks[r]? = some b →
    next.validPostState (b.body.executionPayload range).blockHash ≠ none ∨
      two.validPostState (b.body.executionPayload range).blockHash ≠ none →
    after.blocks[r]? = some b

/-- A marked payload has the given hash, even for the empty payload marked by zero. -/
private theorem hash_of_marked {last : Hash32} {p : Consensus.BeaconBlock preset fork}
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (marked : Consensus.marksLatestValid last p = true) :
    last = (p.body.executionPayload range).blockHash := by
  by_cases zero : last = Vector.replicate 32 0
  · rw [zero, Consensus.marksLatestValid_zero range] at marked
    rw [zero, marked]
    rfl
  · exact ((Consensus.marksLatestValid_of_ne_zero range zero).mp marked).symm

/-- Both stores remove from the root selected on a path of invalid payloads. -/
private theorem removals_of_invalidDescent {config : Consensus.Config}
    {anchorState : Consensus.BeaconState preset fork}
    {anchorBlock block : Consensus.BeaconBlock preset fork}
    {optimistic : Consensus.OptimisticStore preset fork} {root : Consensus.Root}
    {chain : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    {start next two : Node} {rest : List Hash32} {v last : Hash32}
    -- The fork is from Capella to Fulu.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The beacon node took any interleaved steps of its two stores from its anchor.
    (steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state holds the hash of the payload of the anchor block.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- The execution nodes share a starting block.
    (starts : Node.ofAnchor chain transition anchor post total = some start)
    -- The answering node is reachable after the reply.
    (rOne : Reachable start next)
    -- The other node is reachable from the same start.
    (reachedTwo : Reachable start two)
    -- The beacon node holds the block at the root.
    (held : store.blocks[root]? = some block)
    -- The reported payload starts a path of invalid blocks down to a valid one.
    (descent : next.InvalidDescent ((block.body.executionPayload range).blockHash :: rest) v)
    -- The hash does not mark the reported block.
    (unmarked : Consensus.marksLatestValid last block = false)
    -- It marks every held block at the valid end of the path.
    (names : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b → (b.body.executionPayload range).blockHash = v →
      Consensus.marksLatestValid last b = true)
    -- Each held payload has the same parent hash in both layers.
    (known : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b →
      ∃ k, next.blocks[(b.body.executionPayload range).blockHash]? = some k ∧
        k.toRecentBlock.header.parentHash = (b.body.executionPayload range).parentHash)
    -- Assume that the node `next` knows no block under the parent hash of the start.
    (unknownOne : next.blocks[anchor.header.parentHash]? = none)
    -- Assume that the node `two` knows no block under the parent hash of the start.
    (unknownTwo : two.blocks[anchor.header.parentHash]? = none) :
    -- The stores remove from the first invalid root and preserve each block valid at either node.
    (∃ first after kept, InvalidPayloadRemoval config anchorState anchorBlock block range
      store optimistic next two last root first after kept) ∨
    -- Or the two execution nodes hold two colliding blocks under one hash.
    ∃ (hash : Hash32) (b c : KnownBlock), next.blocks[hash]? = some b ∧
      two.blocks[hash]? = some c ∧ BlockCollision b c := by
  rcases Reachable.full_eq_or_collision starts rOne reachedTwo with full | clash
  swap
  · exact .inr clash
  rcases Reachable.validPostState_eq_none_or_collision starts rOne reachedTwo unknownOne
    unknownTwo with notValid | clash
  swap
  · exact .inr clash
  refine .inl ?_
  have before : fork < .glamsterdam := range.2
  -- The beacon store: parents below their children, each block at its root, linked payloads.
  have lower := (steps.premises anchorSlot fun gloas => absurd gloas
    (Nat.not_le_of_lt before)).2.2.1
  have rooted := steps.root held
  have link : ∀ (r : Consensus.Root) (b p : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b → store.blocks[b.parentRoot]? = some p →
      (b.body.executionPayload range).parentHash = (p.body.executionPayload range).blockHash :=
    fun _ _ _ found parentFound => steps.payload_parentHash capella anchorSlot genuine found
      parentFound
  -- The walk can leave the held chain before it reaches the valid end.
  obtain ⟨found, walked, spec⟩ := firstInvalidBlock_on_descent lower link known names root
    block.parentRoot block rest held rfl descent
  let first := found.getD root
  have removal : store.onInvalidPayload block (some last) = store.removeDescendants first := by
    rw [onInvalidPayload_of_unnamed before rooted unmarked, walked]
    rfl
  obtain ⟨above, value, firstFound, ⟨d, hFirst, hi⟩, rule⟩ :
      (blockTree lower).Ancestor (some first) (some root) ∧
      ∃ value : Consensus.BeaconBlock preset fork, store.blocks[first]? = some value ∧
        (∃ d, next.blocks[(value.body.executionPayload range).blockHash]? = some d ∧
          d.validity = .invalid) ∧
        (first = root ∨ ∃ p, store.blocks[value.parentRoot]? = some p ∧
          last = (p.body.executionPayload range).blockHash) := by
    unfold first
    cases found with
    | none =>
      obtain ⟨entry, hEntry, bad, -⟩ := descent
      exact ⟨.refl _, block, held, ⟨entry, hEntry, bad⟩, .inl rfl⟩
    | some first =>
      obtain ⟨above, value, firstFound, invalidThere, p, parentFound, marks⟩ := spec first rfl
      exact ⟨above, value, firstFound, invalidThere,
        .inr ⟨p, parentFound, hash_of_marked range marks⟩⟩
  obtain ⟨kept, after, optimisticOk, removed⟩ :=
    steps.removals_ok_of_lt_glamsterdam before anchorSlot first
  have gone := fun {r} {b} (found : store.blocks[r]? = some b) =>
    blocks_removeDescendants_eq_none_iff lower removed firstFound found
  have rootGone : after.blocks[root]? = none := (gone held).mpr above
  refine ⟨first, after, kept, ⟨⟨found, walked, rfl⟩, removal, removed,
    rule.imp_right (fun ⟨p, parentFound, named⟩ => ⟨value, p, firstFound, parentFound, named⟩),
    ⟨value, d, firstFound, hFirst, hi⟩, optimisticOk,
    .invalidatedBefore before steps optimisticOk removed,
    (gone firstFound).mpr (.refl _), rootGone,
    fun r b found => ⟨blocks_of_removeDescendants removed found, fun same => ?_⟩,
    fun _ => steps.onInvalidatedPayload_removeDescendants before anchorSlot optimisticOk removed,
    ?_⟩⟩
  · have := parent_of_removeDescendants lower removed found (parent := block)
      (by rw [same]; exact held)
    rw [same, rootGone] at this
    cases this
  intro r b hb valid
  cases stays : after.blocks[r]? with
  | some b' => rw [← blocks_of_removeDescendants removed stays, hb]
  | none =>
  exfalso
  -- No block above the first invalid one has a payload valid at either execution node.
  have spread := descendant_induction lower
    (fun r => ∀ b : Consensus.BeaconBlock preset fork, store.blocks[r]? = some b →
      next.validPostState (b.body.executionPayload range).blockHash = none ∧
        two.validPostState (b.body.executionPayload range).blockHash = none)
    (by
      intro r b p found parentFound up b' found'
      rw [found] at found'
      cases found'
      obtain ⟨upOne, upTwo⟩ := up p parentFound
      obtain ⟨k, hk, hp⟩ := known r b found
      obtain ⟨q, hq, -⟩ := known _ p parentFound
      rw [link r b p found parentFound] at hp
      -- The parent payload is known, so it is not the parent of the starting block.
      have ne : k.toRecentBlock.header.parentHash ≠ anchor.header.parentHash := by
        rw [hp]
        intro same
        rw [same, unknownOne] at hq
        cases hq
      refine ⟨validPostState_eq_none_of_parent (rOne.validParents
        (validParents_of_ofAnchor starts)) hk ne (by rw [hp]; exact upOne), ?_⟩
      cases hs : two.validPostState (b.body.executionPayload range).blockHash with
      | none => rfl
      | some s =>
        -- The other node holds the same block under that hash, with the same parent.
        obtain ⟨e, he, -⟩ := validPostState_eq_some_iff.mp hs
        have same : k.toRecentBlock = e.toRecentBlock := by
          rw [KnownBlock.toRecentBlock, KnownBlock.toRecentBlock, full _ k e hk he]
        rw [← hs]
        exact validPostState_eq_none_of_parent (reachedTwo.validParents
          (validParents_of_ofAnchor starts)) he (by rw [← same]; exact ne)
          (by rw [← same, hp]; exact upTwo))
    firstFound
    (by
      intro b' found'
      rw [firstFound, Option.some.injEq] at found'
      subst found'
      refine ⟨?_, notValid _ d hFirst hi⟩
      cases hs : next.validPostState (value.body.executionPayload range).blockHash with
      | none => rfl
      | some s =>
        obtain ⟨e, he, hv⟩ := validPostState_eq_some_iff.mp hs
        rw [hFirst, Option.some.injEq] at he
        subst he
        rw [hi] at hv
        cases hv)
    hb ((gone hb).mp stays) b hb
  rcases valid with h | h
  · exact h spread.1
  · exact h spread.2

/-- From Capella to Fulu, the removal for an invalid payload keeps each block known as valid.

A block valid at this execution node, or another from the same start, stays, or Keccak-256 collides.

The answer is to a request under a held payload hash; a new block and an update are not covered.

The anchor state must hold the anchor payload hash, which a genesis block of default body lacks.

The answering node must hold each held payload with its parent hash; a syncing node is not covered.

The anchor block must sit at or before the anchor slot.

Neither execution node may know a block under the parent hash of the start. -/
theorem onInvalidPayload_keeps_valid {config : Consensus.Config}
    {anchorState : Consensus.BeaconState preset fork}
    {anchorBlock block : Consensus.BeaconBlock preset fork}
    {optimistic : Consensus.OptimisticStore preset fork} {root : Consensus.Root}
    {chain : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    {start one next two : Node} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {status : PayloadStatus} {reason : Option PayloadError}
    -- The fork is from Capella to Fulu.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The beacon node took any interleaved steps of its two stores from its anchor.
    (steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state holds the hash of the payload of the anchor block.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- The execution node `one` of the beacon node and any other node `two` start from one block.
    (starts : Node.ofAnchor chain transition anchor post total = some start)
    (reachedOne : Reachable start one) (reachedTwo : Reachable start two)
    -- The beacon node holds the block at the root.
    (held : store.blocks[root]? = some block)
    -- The payload request of the block passes the checks before execution, as `checked`.
    (passes : checkNewPayload one.config version params = .ok (.ok checked))
    -- The checked block has the hash of the payload.
    (hashed : checked.block.header.hash = .ok (block.body.executionPayload range).blockHash)
    -- The execution node answers the request with the status `status`, and becomes `next`.
    (answer : one.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- That status is invalid.
    (invalid : status.status = .invalid)
    -- Assume `next` holds each held payload from Paris on, with a nonzero hash and its parent hash.
    (known : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b →
      (b.body.executionPayload range).blockHash ≠ Vector.replicate 32 0 ∧
      ∃ k, next.blocks[(b.body.executionPayload range).blockHash]? = some k ∧
        .paris ≤ k.toRecentBlock.fork ∧
        k.toRecentBlock.header.parentHash = (b.body.executionPayload range).parentHash)
    -- Assume that the node `next` knows no block under the parent hash of the start.
    (unknownOne : next.blocks[anchor.header.parentHash]? = none)
    -- Assume that the node `two` knows no block under the parent hash of the start.
    (unknownTwo : two.blocks[anchor.header.parentHash]? = none) :
    -- With the latest valid hash of the answer, the handler removes from a root `first`,
    (∃ first after kept, store.onInvalidPayload block status.latestValidHash =
        store.removeDescendants first ∧
      -- and that removal succeeds with the store `after`.
      store.removeDescendants first = .ok after ∧
      -- The root `first` is the root of the block, or its parent is named by the hash.
      (first = root ∨ ∃ (value parent : Consensus.BeaconBlock preset fork),
        store.blocks[first]? = some value ∧ store.blocks[value.parentRoot]? = some parent ∧
        status.latestValidHash = some (parent.body.executionPayload range).blockHash) ∧
      -- The node `next` knows the payload of the block at `first` as invalid.
      (∃ (value : Consensus.BeaconBlock preset fork) (d : KnownBlock),
        store.blocks[first]? = some value ∧
        next.blocks[(value.body.executionPayload range).blockHash]? = some d ∧
        d.validity = .invalid) ∧
      -- The optimistic store removes from the same root, with the store `kept`.
      optimistic.onInvalidatedPayload first = .ok kept ∧
      -- Both stores can take further steps together.
      Consensus.OptimisticStore.Interleaved config anchorState anchorBlock kept after ∧
      -- The block of the invalid payload is gone, and no block that is left has it as parent.
      after.blocks[root]? = none ∧
      (∀ (r : Consensus.Root) b, after.blocks[r]? = some b →
        store.blocks[r]? = some b ∧ b.parentRoot ≠ root) ∧
      -- Each block whose payload is valid at either execution node is still there.
      ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
        store.blocks[r]? = some b →
        next.validPostState (b.body.executionPayload range).blockHash ≠ none ∨
          two.validPostState (b.body.executionPayload range).blockHash ≠ none →
        after.blocks[r]? = some b) ∨
    -- Or the two execution nodes hold two colliding blocks under one hash.
    ∃ (hash : Hash32) (b c : KnownBlock), next.blocks[hash]? = some b ∧
      two.blocks[hash]? = some c ∧ BlockCollision b c := by
  have named := consistent_of_ofAnchor starts
  have rOne : Reachable start next := by
    have := Reachable.newPayload version params reachedOne
    rw [answer] at this
    exact this
  -- The execution node: the payload is invalid, with a path of invalid blocks to a valid one.
  have grounded := reachedOne.grounded (grounded_of_ofAnchor starts) named
  have groundedNext := rOne.grounded (grounded_of_ofAnchor starts) named
  obtain ⟨entry, hEntry, bad⟩ := newPayloadStep_invalid_known passes hashed answer invalid
  obtain ⟨rest, v, descent, distinct⟩ := groundedNext.descent _ entry hEntry bad
  obtain ⟨c, hc, latestOfDescent⟩ := descent.latestValidHash groundedNext distinct
  -- The answer carries the latest valid hash of the payload: the valid end, or zero before Paris.
  have latest : status.latestValidHash =
      some (if c.toRecentBlock.fork < .paris then ZERO_HASH else v) := by
    obtain ⟨st, lv⟩ := status
    simp only at invalid
    subst invalid
    exact (newPayloadStep_latestValidHash grounded passes hashed answer).trans latestOfDescent
  have nonzero := (known root block held).1
  have notEnd : (block.body.executionPayload range).blockHash ≠ v := fun same => by
    simp [same] at distinct
  -- The hash names no block with the invalid payload, and every held block with the valid end.
  have unmarked : Consensus.marksLatestValid
      (if c.toRecentBlock.fork < .paris then ZERO_HASH else v) block = false := by
    rw [Bool.eq_false_iff]
    intro marks
    have same := (hash_of_marked range marks).symm
    split at same
    · exact nonzero same
    · exact notEnd same
  have names : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b → (b.body.executionPayload range).blockHash = v →
      Consensus.marksLatestValid
        (if c.toRecentBlock.fork < .paris then ZERO_HASH else v) b = true := by
    intro r b found same
    obtain ⟨ne, k, hk, paris, -⟩ := known r b found
    rw [same, hc, Option.some.injEq] at hk
    subst hk
    have recent : ¬ c.toRecentBlock.fork < Fork.paris := Nat.not_lt.mpr paris
    simp only [recent, ↓reduceIte]
    rw [← same]
    exact (Consensus.marksLatestValid_of_ne_zero range ne).mpr rfl
  rw [latest]
  rcases removals_of_invalidDescent capella steps anchorSlot genuine starts rOne reachedTwo held
    descent unmarked names
    (fun r b hb => by obtain ⟨-, k, hk, -, hp⟩ := known r b hb; exact ⟨k, hk, hp⟩)
    unknownOne unknownTwo with result | clash
  · obtain ⟨first, after, kept, h⟩ := result
    refine .inl ⟨first, after, kept, h.handler, h.removed, ?_, h.invalid, h.cleared, h.steps,
      h.gone, h.remaining, h.valid⟩
    exact h.selection.imp_right fun ⟨b, p, hb, hp, eq⟩ => ⟨b, p, hb, hp, congrArg some eq⟩
  · exact .inr clash

/-- From Capella to Fulu, removal after an invalid update with a nonzero hash keeps valid blocks. -/
theorem onInvalidPayload_keeps_valid_of_forkchoiceUpdatedCustodyStep
    -- The stores, the execution nodes and the update.
    {config : Consensus.Config}
    {anchorState : Consensus.BeaconState preset fork}
    {anchorBlock block : Consensus.BeaconBlock preset fork}
    {optimistic : Consensus.OptimisticStore preset fork} {root : Consensus.Root}
    {chain : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    {start one next two : Node} {builder : Builder} {version : Nat} {params : Lean.Json}
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    {response : ForkchoiceUpdatedResponse} {last : Hash32}
    -- The fork is from Capella to Fulu.
    (capella : .shapella ≤ fork) {range : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The beacon node took any interleaved steps of its two stores from its anchor.
    (steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock optimistic store)
    -- Assume that the anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the anchor state holds the hash of the payload of the anchor block.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- The execution nodes share a starting block.
    (starts : Node.ofAnchor chain transition anchor post total = some start)
    -- The answering node is reachable before the update.
    (reachedOne : Reachable start one)
    -- The other node is reachable from the same start.
    (reachedTwo : Reachable start two)
    -- The beacon node holds the block at the root.
    (held : store.blocks[root]? = some block)
    -- The update parameters decode to this state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The requested head is the payload of the held block.
    (head : state.headBlockHash = (block.body.executionPayload range).blockHash)
    -- The update returns this response and the next node.
    (answer : one.forkchoiceUpdatedCustodyStep builder version params = (.ok response, next))
    -- The node rejects the head.
    (invalid : response.payloadStatus.status = .invalid)
    -- The response names the latest valid hash.
    (named : response.payloadStatus.latestValidHash = some last)
    -- A zero hash can signal a failed terminal check.
    (nonzero : last ≠ ZERO_HASH)
    -- Before the update each held payload hash gives a block with the same parent hash.
    (known : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some b →
      ∃ k, one.blocks[(b.body.executionPayload range).blockHash]? = some k ∧
        k.toRecentBlock.header.parentHash = (b.body.executionPayload range).parentHash)
    -- Assume that the node `one` knows no block under the parent hash of the start.
    (unknownOne : one.blocks[anchor.header.parentHash]? = none)
    -- Assume that the node `two` knows no block under the parent hash of the start.
    (unknownTwo : two.blocks[anchor.header.parentHash]? = none) :
    -- The stores remove from the first invalid root and preserve each block valid at either node.
    (∃ first after kept, InvalidPayloadRemoval config anchorState anchorBlock block range
      store optimistic next two last root first after kept) ∨
    -- Or the two execution nodes hold two colliding blocks under one hash.
    ∃ (hash : Hash32) (b c : KnownBlock), next.blocks[hash]? = some b ∧
      two.blocks[hash]? = some c ∧ BlockCollision b c := by
  obtain ⟨rest, descent, distinct⟩ := invalidDescent_of_forkchoiceUpdatedCustodyStep starts
    reachedOne decoded answer invalid named nonzero
  rw [head] at descent distinct
  have reached : Reachable start next := by
    simpa only [answer] using reachedOne.forkchoiceUpdatedCustody builder version params
  -- The invalid path cannot start at its own valid end.
  have unmarked : Consensus.marksLatestValid last block = false := by
    rw [Bool.eq_false_iff]
    intro marks
    have same := (hash_of_marked range marks).symm
    simp [same] at distinct
  have same := full_of_forkchoiceUpdatedCustodyStep answer
  refine removals_of_invalidDescent capella steps anchorSlot genuine starts reached reachedTwo
    held descent unmarked (fun _ _ _ => (Consensus.marksLatestValid_of_ne_zero range nonzero).mpr)
    ?_ ?_ unknownTwo
  · -- Validation changes verdicts but preserves the full blocks and their parent hashes.
    intro r b hb
    obtain ⟨k, hk, parent⟩ := known r b hb
    have h := same (b.body.executionPayload range).blockHash
    rw [hk, Option.map_some] at h
    obtain ⟨d, hd, full⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d, hd, by rw [KnownBlock.toRecentBlock, full]; exact parent⟩
  · simpa [unknownOne] using same anchor.header.parentHash

end EthLib.Engine.Node
