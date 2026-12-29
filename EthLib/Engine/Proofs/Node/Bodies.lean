module

public import EthLib.Engine.Node.Bodies
public import EthLib.Engine.Proofs.Node
public import EthLib.Engine.Proofs.PayloadBodies

/-!
# Proofs: the payload bodies of a node

With a store that serves a node, no answer holds the body of a block that the node knows as invalid.

An answer by range holds bodies of the chain of the node's head, and stops at that head.

Version 2 gives no block access list for a block before Glamsterdam.

A serving store may hold every block not known as invalid whose transactions encode.
-/

public section

namespace EthLib.Engine

open EthLib.Base

namespace BodyStore.Serves

variable {store : BodyStore} {node : Node}

/-- Each body of an answer by hash is that of the requested block, not known as invalid. -/
theorem bodiesByHash {hashes : List Hash32} {bodies : List (Option StoredBody)} {i : Nat}
    {hash : Hash32} {body : StoredBody}
    -- The store serves the node.
    (serves : store.Serves node)
    -- The request by hash gives the answer `bodies`.
    (answer : Engine.bodiesByHash store hashes = .ok bodies)
    -- Hash `i` of the request is `hash`.
    (requested : hashes[i]? = some hash)
    -- Entry `i` of the answer is the body `body`.
    (entry : bodies[i]? = some (some body)) :
    -- The node knows a block under that hash.
    ∃ b, node.blocks[hash]? = some b ∧
      -- It does not know that block as invalid.
      b.validity ≠ .invalid ∧
      -- The body has the fork of the block.
      body.fork = b.full.1 ∧
      -- The body is the block's, as version 1 answers it.
      b.bodyV1 = some body.toV1 := by
  rw [((bodiesByHash_eq_ok_iff store hashes bodies).1 answer).2, List.getElem?_map,
    requested] at entry
  exact serves.byHash hash body (Option.some.inj entry)

/-- An answer by hash gives `null` for a block that the node knows as invalid. -/
theorem bodiesByHash_invalid {hashes : List Hash32} {bodies : List (Option StoredBody)} {i : Nat}
    {hash : Hash32} {b : KnownBlock}
    -- The store serves the node.
    (serves : store.Serves node)
    -- The request by hash gives the answer `bodies`.
    (answer : Engine.bodiesByHash store hashes = .ok bodies)
    -- Hash `i` of the request is `hash`.
    (requested : hashes[i]? = some hash)
    -- The node knows the block `b` under that hash.
    (known : node.blocks[hash]? = some b)
    -- It knows that block as invalid.
    (invalid : b.validity = .invalid) :
    -- Entry `i` of the answer is `null`.
    bodies[i]? = some none := by
  have entry : bodies[i]? = some (store.byHash hash) := by
    rw [((bodiesByHash_eq_ok_iff store hashes bodies).1 answer).2, List.getElem?_map, requested]
    rfl
  cases held : store.byHash hash with
  | none => rw [entry, held]
  | some body =>
    obtain ⟨b', found, valid, -⟩ := serves.byHash hash body held
    rw [known, Option.some.injEq] at found
    subst found
    exact absurd invalid valid

/-- Each body of an answer by range is that of a block with its number on the chain of the head.

The node does not know that block as invalid. -/
theorem bodiesByRange {start count : UInt64} {bodies : List (Option StoredBody)} {i : Nat}
    {body : StoredBody}
    -- The store serves the node.
    (serves : store.Serves node)
    -- The request by range gives the answer `bodies`.
    (answer : Engine.bodiesByRange store start count = .ok bodies)
    -- Entry `i` of the answer is the body `body`.
    (entry : bodies[i]? = some (some body)) :
    -- A block `b` on the chain of the head is known under a hash.
    ∃ hash b, hash ∈ node.canonicalHashes ∧ node.blocks[hash]? = some b ∧
      -- The node does not know that block as invalid.
      b.validity ≠ .invalid ∧
      -- Its number is `start + i`.
      b.toRecentBlock.header.number = start.toNat + i ∧
      -- The body has the fork of the block.
      body.fork = b.full.1 ∧
      -- The body is the block's, as version 1 answers it.
      b.bodyV1 = some body.toV1 := by
  obtain ⟨hi, held⟩ := List.getElem?_eq_some_iff.mp entry
  rw [getElem_of_bodiesByRange_eq_ok answer i hi] at held
  exact serves.canonical _ body held

/-- An answer by range has `count` entries, or fewer when it passes the head of the node. -/
theorem length_bodiesByRange {start count : UInt64} {bodies : List (Option StoredBody)}
    {b : KnownBlock}
    -- The store serves the node.
    (serves : store.Serves node)
    -- The request by range gives the answer `bodies`.
    (answer : Engine.bodiesByRange store start count = .ok bodies)
    -- The node knows its head as the block `b`.
    (head : node.blocks[node.forkchoice.headBlockHash]? = some b) :
    -- The answer stops at the number of the head.
    bodies.length = min count.toNat (b.toRecentBlock.header.number + 1 - start.toNat) := by
  obtain ⟨b', head', latest⟩ := serves.latest
  rw [head, Option.some.injEq] at head'
  subst head'
  rw [length_of_bodiesByRange_eq_ok answer, latest]

/-- A known block as a stored body, with its version 1 body and no block access list. -/
private def storedOf (b : KnownBlock) (v1 : ExecutionPayloadBodyV1) : StoredBody :=
  { fork := b.full.1, transactions := v1.transactions, withdrawals := b.full.2.withdrawals
    blockAccessList := fun _ => none }

/-- The stored body of a known block has the block's body in version 1. -/
private theorem bodyV1_storedOf {b : KnownBlock} {v1 : ExecutionPayloadBodyV1}
    (body : b.bodyV1 = some v1) : b.bodyV1 = some (storedOf b v1).toV1 := by
  rw [body]
  simp only [KnownBlock.bodyV1, bind, Option.bind] at body
  split at body
  · cases body
  · cases body
    rfl

/-- The stored body of a known block, or none if the node knows it as invalid or it has no body. -/
private def fullEntry (b : KnownBlock) : Option StoredBody :=
  match b.validity with
  | .invalid => none
  | _ => b.bodyV1.map (storedOf b)

/-- A full entry is the stored body of a block not known as invalid. -/
private theorem fullEntry_eq_some {b : KnownBlock} {body : StoredBody}
    (entry : fullEntry b = some body) :
    b.validity ≠ .invalid ∧ body.fork = b.full.1 ∧ b.bodyV1 = some body.toV1 := by
  unfold fullEntry at entry
  split at entry
  · cases entry
  · rename_i valid
    obtain ⟨v1, body, rfl⟩ := Option.map_eq_some_iff.1 entry
    exact ⟨valid, rfl, bodyV1_storedOf body⟩

/-- A block not known as invalid, with a body, has a full entry. -/
private theorem isSome_fullEntry {b : KnownBlock} (valid : b.validity ≠ .invalid)
    (body : b.bodyV1.isSome) : (fullEntry b).isSome := by
  unfold fullEntry
  split
  · exact absurd ‹_› valid
  · simpa using body

/-- A node whose head is known, and not as invalid, has a store that serves it.

That needs the transactions of the head to encode. -/
theorem exists_of_head {b : KnownBlock} {v1 : ExecutionPayloadBodyV1}
    -- The node knows its head as the block `b`.
    (head : node.blocks[node.forkchoice.headBlockHash]? = some b)
    -- It does not know that block as invalid.
    (valid : b.validity ≠ .invalid)
    -- The block has the body `v1`, as version 1 answers it.
    (body : b.bodyV1 = some v1) :
    -- Some store serves the node.
    ∃ store : BodyStore, store.Serves node := by
  -- The body of the head, with no block access list.
  let stored := storedOf b v1
  have same : b.bodyV1 = some stored.toV1 := bodyV1_storedOf body
  let number := b.toRecentBlock.header.number
  refine ⟨{ byHash := fun _ => none
            canonical := fun n => if n = number then some stored else none
            latest := number
            latest_held := by simp
            maxRequest := MIN_BODIES_REQUEST_LIMIT
            le_maxRequest := Nat.le_refl _ }, ⟨?_, ?_, ?_⟩⟩
  -- No body by hash.
  · intro _ _ held
    cases held
  -- The one canonical body is the head's, on its own chain.
  · intro n body' held
    by_cases hn : n = number
    · simp only [hn, ite_true, Option.some.injEq] at held
      subst held
      have tree : node.payloadTree[node.forkchoice.headBlockHash]? = some b.toKnownPayload := by
        rw [Node.payloadTree_lookup, head]
        rfl
      refine ⟨_, b, ?_, head, valid, hn.symm, rfl, same⟩
      exact List.mem_reverse.mpr (mem_chainOf_self tree)
    · simp [hn] at held
  -- The latest block is the head.
  · exact ⟨b, head, rfl⟩

/-- Version 2 by hash gives a `null` access list for a block before Glamsterdam. -/
theorem getPayloadBodiesByHashV2_blockAccessList {hashes : List Hash32}
    {answer : List (Option ExecutionPayloadBodyV2)} {i : Nat} {hash : Hash32} {b : KnownBlock}
    {body : ExecutionPayloadBodyV2}
    -- The store serves the node.
    (serves : store.Serves node)
    -- Version 2 by hash gives the answer `answer`.
    (response : getPayloadBodiesByHashV2 store hashes = .ok answer)
    -- Hash `i` of the request is `hash`.
    (requested : hashes[i]? = some hash)
    -- The node knows the block `b` under that hash.
    (known : node.blocks[hash]? = some b)
    -- That block is before Glamsterdam.
    (before : b.full.1 < .glamsterdam)
    -- Entry `i` of the answer is the body `body`.
    (entry : answer[i]? = some (some body)) :
    -- The body has no block access list.
    body.blockAccessList = none := by
  obtain ⟨-, rfl⟩ := (getPayloadBodiesByHashV2_eq_ok_iff store hashes answer).1 response
  rw [List.getElem?_map, requested, Option.map_some, Option.some.injEq,
    Option.map_eq_some_iff] at entry
  obtain ⟨stored, held, rfl⟩ := entry
  obtain ⟨b', found, -, fork, -⟩ := serves.byHash hash stored held
  rw [known, Option.some.injEq] at found
  subst found
  -- Version 2, addition 1: `null` for a block before Amsterdam, the fork of the body.
  exact (StoredBody.toV2_blockAccessList_eq_none_iff stored).2 (.inl (fork ▸ before))

/-- Each body of version 2 by range is that of a block with its number on the chain of the head.

Its access list is `null` if that block is before Glamsterdam. -/
theorem getPayloadBodiesByRangeV2_blockAccessList {start count : UInt64}
    {answer : List (Option ExecutionPayloadBodyV2)} {i : Nat} {body : ExecutionPayloadBodyV2}
    -- The store serves the node.
    (serves : store.Serves node)
    -- Version 2 by range gives the answer `answer`.
    (response : getPayloadBodiesByRangeV2 store start count = .ok answer)
    -- Entry `i` of the answer is the body `body`.
    (entry : answer[i]? = some (some body)) :
    -- A block `b` on the chain of the head is known under a hash.
    ∃ hash b, hash ∈ node.canonicalHashes ∧ node.blocks[hash]? = some b ∧
      -- Its number is `start + i`.
      b.toRecentBlock.header.number = start.toNat + i ∧
      -- The body has no block access list if that block is before Glamsterdam.
      (b.full.1 < .glamsterdam → body.blockAccessList = none) := by
  obtain ⟨-, -, -, rfl⟩ :=
    (getPayloadBodiesByRangeV2_eq_ok_iff store start count answer).1 response
  obtain ⟨hi, held⟩ := List.getElem?_eq_some_iff.mp entry
  simp only [List.getElem_map, List.getElem_range, Option.map_eq_some_iff] at held
  obtain ⟨stored, held, rfl⟩ := held
  obtain ⟨hash, b, chain, known, -, number, fork, -⟩ := serves.canonical _ stored held
  -- Version 2, addition 1: `null` for a block before Amsterdam, the fork of the body.
  exact ⟨hash, b, chain, known, number, fun before =>
    (StoredBody.toV2_blockAccessList_eq_none_iff stored).2 (.inl (fork ▸ before))⟩

/-- A node whose head is known, and not as invalid, has a full store.

That needs the transactions of each block not known as invalid to encode.

It holds by hash each block that the node does not know as invalid.

By number, it holds such a block of each number on the chain of the head. -/
theorem exists_full {b : KnownBlock}
    -- The node knows its head as the block `b`.
    (head : node.blocks[node.forkchoice.headBlockHash]? = some b)
    -- It does not know that block as invalid.
    (valid : b.validity ≠ .invalid)
    -- The transactions of each known block that is not known as invalid encode.
    (encodes : ∀ (hash : Hash32) (known : KnownBlock), node.blocks[hash]? = some known →
      known.validity ≠ .invalid → known.bodyV1.isSome) :
    -- Some store serves the node.
    ∃ store : BodyStore, store.Serves node ∧
      -- It holds by hash each known block that is not known as invalid.
      (∀ (hash : Hash32) (known : KnownBlock), node.blocks[hash]? = some known →
        known.validity ≠ .invalid →
        (store.byHash hash).isSome) ∧
      -- It holds by number each such block on the chain of the head.
      ∀ (hash : Hash32) (known : KnownBlock), hash ∈ node.canonicalHashes →
        node.blocks[hash]? = some known →
        known.validity ≠ .invalid →
          (store.canonical known.toRecentBlock.header.number).isSome := by
  -- The canonical bodies of a number, from the blocks of the chain of the head.
  let atNumber (n : Nat) : List StoredBody := node.canonicalHashes.filterMap fun hash =>
    (node.blocks[hash]?.filter (·.toRecentBlock.header.number = n)).bind fullEntry
  have mem_atNumber {n : Nat} {hash : Hash32} {known : KnownBlock}
      (chain : hash ∈ node.canonicalHashes) (found : node.blocks[hash]? = some known)
      (valid : known.validity ≠ .invalid) (number : known.toRecentBlock.header.number = n) :
      (atNumber n).head?.isSome := by
    obtain ⟨body, entry⟩ := Option.isSome_iff_exists.1
      (isSome_fullEntry valid (encodes hash known found valid))
    refine List.isSome_head?.2
      (List.ne_nil_of_mem (a := body) (List.mem_filterMap.2 ⟨hash, chain, ?_⟩))
    rw [found, Option.filter_some, decide_eq_true number]
    exact entry
  have tree : node.payloadTree[node.forkchoice.headBlockHash]? = some b.toKnownPayload := by
    rw [Node.payloadTree_lookup, head]
    rfl
  have onChain : node.forkchoice.headBlockHash ∈ node.canonicalHashes :=
    List.mem_reverse.mpr (mem_chainOf_self tree)
  refine ⟨{ byHash := fun hash => node.blocks[hash]?.bind fullEntry
            canonical := fun n => (atNumber n).head?
            latest := b.toRecentBlock.header.number
            latest_held := mem_atNumber onChain head valid rfl
            maxRequest := MIN_BODIES_REQUEST_LIMIT
            le_maxRequest := Nat.le_refl _ }, ⟨?_, ?_, ⟨b, head, rfl⟩⟩, ?_, ?_⟩
  -- Each body by hash is the full entry of its block.
  · intro hash body held
    obtain ⟨known, found, entry⟩ := Option.bind_eq_some_iff.1 held
    exact ⟨known, found, fullEntry_eq_some entry⟩
  -- Each canonical body is the full entry of a block with its number on the chain.
  · intro n body held
    obtain ⟨hash, chain, entry⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? held)
    obtain ⟨known, filtered, entry⟩ := Option.bind_eq_some_iff.1 entry
    obtain ⟨found, number⟩ := Option.filter_eq_some_iff.1 filtered
    obtain ⟨valid, fork, body⟩ := fullEntry_eq_some entry
    exact ⟨hash, known, chain, found, valid, of_decide_eq_true number, fork, body⟩
  -- Each known block not known as invalid is held by hash.
  · intro hash known found valid
    simpa [found] using isSome_fullEntry valid (encodes hash known found valid)
  -- Each such block on the chain is held by its number.
  · intro hash known chain found valid
    exact mem_atNumber chain found valid rfl

end BodyStore.Serves

end EthLib.Engine
