module

public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.Reachable

/-!
# Proofs: what an invalid payload removes from the store

When the execution layer finds a payload invalid, the store drops some blocks.

The latest valid hash decides where the removal starts.

Every removal keeps linked bids, since it changes no block that it keeps.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- The elements that a monadic filter map in `Except` gives: the images of the list. -/
theorem mem_filterMapM_ok {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {out : List β}, l.filterMapM f = .ok out →
      ∀ y, y ∈ out ↔ ∃ x ∈ l, f x = .ok (some y)
  | [], out, mapped, y => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    simp [← mapped]
  | x :: l, out, mapped, y => by
    rw [List.filterMapM_cons, bind_ok_iff] at mapped
    obtain ⟨image, first, mapped⟩ := mapped
    cases image with
    | none =>
      rw [mem_filterMapM_ok mapped]
      constructor
      · rintro ⟨x', mem, ok⟩
        exact ⟨x', List.mem_cons_of_mem _ mem, ok⟩
      · rintro ⟨x', mem, ok⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [first] at ok
          cases ok
        · exact ⟨x', mem, ok⟩
    | some z =>
      simp only at mapped
      rw [bind_ok_iff] at mapped
      obtain ⟨rest, restOk, mapped⟩ := mapped
      simp only [pure, Except.pure, Except.ok.injEq] at mapped
      subst mapped
      rw [List.mem_cons, mem_filterMapM_ok restOk]
      constructor
      · rintro (rfl | ⟨x', mem, ok⟩)
        · exact ⟨x, List.mem_cons_self, first⟩
        · exact ⟨x', List.mem_cons_of_mem _ mem, ok⟩
      · rintro ⟨x', mem, ok⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [first, Except.ok.injEq, Option.some.injEq] at ok
          exact .inl ok.symm
        · exact .inr ⟨x', mem, ok⟩

/-- Outside the forks with a payload in the block body, the zero hash names every block.

Another hash names none. -/
theorem marksLatestValid_of_not_range {hash : Hash32} {block : BeaconBlock preset fork}
    (range : ¬ (.bellatrix ≤ fork ∧ fork < .glamsterdam)) :
    marksLatestValid hash block = true ↔ hash = Vector.replicate 32 0 := by
  simp [marksLatestValid, range]

/-- In the forks with a payload, the zero hash names exactly the blocks with the empty payload. -/
theorem marksLatestValid_zero {block : BeaconBlock preset fork}
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam) :
    marksLatestValid (Vector.replicate 32 0) block = true ↔
      block.body.executionPayload range = .empty preset fork := by
  simp [marksLatestValid, range]

/-- In the forks with a payload, a nonzero hash names the blocks whose payload has that hash. -/
theorem marksLatestValid_of_ne_zero {hash : Hash32} {block : BeaconBlock preset fork}
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam) (nonzero : hash ≠ Vector.replicate 32 0) :
    marksLatestValid hash block = true ↔
      (block.body.executionPayload range).blockHash = hash := by
  simp only [marksLatestValid, range, and_self, ↓reduceDIte, nonzero, ↓reduceIte,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · exact fun named => named.2
  · -- The empty payload has the zero hash, so a payload with another hash is not empty.
    refine fun same => ⟨fun empty => nonzero ?_, same⟩
    rw [← same, empty]
    rfl

/-- In the forks with a payload, a hash names only blocks whose payload has that hash. -/
theorem marksLatestValid_blockHash {hash : Hash32} {block : BeaconBlock preset fork}
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (marked : marksLatestValid hash block = true) :
    (block.body.executionPayload range).blockHash = hash := by
  by_cases zero : hash = Vector.replicate 32 0
  · -- The zero hash names the empty payload, whose hash is zero.
    rw [zero, marksLatestValid_zero range] at marked
    rw [zero, marked]
    rfl
  · exact (marksLatestValid_of_ne_zero range zero).mp marked

/-- The selected roots are exactly those of held blocks whose bids name this payload. -/
theorem mem_payloadRoots_iff {blocks : Std.TreeMap Root (BeaconBlock preset fork)}
    {gloas : .glamsterdam ≤ fork} {hash : Hash32} {root : Root} :
    root ∈ payloadRoots gloas blocks hash ↔ ∃ block, blocks[root]? = some block ∧
      (block.body.signedExecutionPayloadBid gloas).message.blockHash = hash := by
  rw [payloadRoots, List.mem_filter, Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem,
    Std.TreeMap.contains_eq_isSome_getElem?]
  cases blocks[root]? <;> simp

namespace Store

variable {store : Store preset fork}

/-- A block stays after a removal unless its root is removed. -/
theorem removeBlocks_blocks (roots : List Root) (root : Root) :
    (store.removeBlocks roots).blocks[root]? =
      if roots.contains root then none else store.blocks[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases store.blocks[root]? <;> by_cases removed : root ∈ roots <;> simp [removed]

/-- From Gloas, the payload of a block stays after a removal unless its root is removed. -/
theorem removeBlocks_payloads (roots : List Root) (gloas : .glamsterdam ≤ fork) (root : Root) :
    ((store.removeBlocks roots).payloads gloas)[root]? =
      if roots.contains root then none else (store.payloads gloas)[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases (store.payloads gloas)[root]? <;> by_cases removed : root ∈ roots <;> simp [removed]

/-- From Gloas, the timeliness of a block for its committee stays unless its root is removed. -/
theorem removeBlocks_ptcTimeliness (roots : List Root) (gloas : .glamsterdam ≤ fork)
    (root : Root) :
    ((store.removeBlocks roots).ptcTimeliness gloas)[root]? =
      if roots.contains root then none else (store.ptcTimeliness gloas)[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases (store.ptcTimeliness gloas)[root]? <;> by_cases removed : root ∈ roots <;>
    simp [removed]

/-- From Gloas, the timeliness votes for a block stay after a removal unless its root is removed. -/
theorem removeBlocks_payloadTimelinessVote (roots : List Root) (gloas : .glamsterdam ≤ fork)
    (root : Root) :
    ((store.removeBlocks roots).payloadTimelinessVote gloas)[root]? =
      if roots.contains root then none else (store.payloadTimelinessVote gloas)[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases (store.payloadTimelinessVote gloas)[root]? <;> by_cases removed : root ∈ roots <;>
    simp [removed]

/-- From Gloas, the availability votes for a block stay unless its root is removed. -/
theorem removeBlocks_payloadDataAvailabilityVote (roots : List Root)
    (gloas : .glamsterdam ≤ fork) (root : Root) :
    ((store.removeBlocks roots).payloadDataAvailabilityVote gloas)[root]? =
      if roots.contains root then none else (store.payloadDataAvailabilityVote gloas)[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases (store.payloadDataAvailabilityVote gloas)[root]? <;> by_cases removed : root ∈ roots <;>
    simp [removed]

/-- A state stays after a removal unless the root of its block is removed. -/
theorem removeBlocks_blockStates (roots : List Root) (root : Root) :
    (store.removeBlocks roots).blockStates[root]? =
      if roots.contains root then none else store.blockStates[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases store.blockStates[root]? <;> by_cases removed : root ∈ roots <;> simp [removed]

/-- The timeliness of a block stays after a removal unless its root is removed. -/
theorem removeBlocks_blockTimeliness (roots : List Root) (root : Root) :
    (store.removeBlocks roots).blockTimeliness[root]? =
      if roots.contains root then none else store.blockTimeliness[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases store.blockTimeliness[root]? <;> by_cases removed : root ∈ roots <;> simp [removed]

/-- The unrealized justification of a block stays after a removal unless its root is removed. -/
theorem removeBlocks_unrealizedJustifications (roots : List Root) (root : Root) :
    (store.removeBlocks roots).unrealizedJustifications[root]? =
      if roots.contains root then none else store.unrealizedJustifications[root]? := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']
  cases store.unrealizedJustifications[root]? <;> by_cases removed : root ∈ roots <;> simp [removed]

/-- A vote stays after a removal unless it is for a removed block. -/
theorem removeBlocks_latestMessages (roots : List Root) (validator : ValidatorIndex) :
    (store.removeBlocks roots).latestMessages[validator]? =
      store.latestMessages[validator]?.filter fun message => !roots.contains message.root := by
  simp only [removeBlocks, Std.TreeMap.getElem?_filter']

/-- The boost stays after a removal unless it is for a removed block. -/
theorem removeBlocks_proposerBoostRoot (roots : List Root) :
    (store.removeBlocks roots).proposerBoostRoot =
      if roots.contains store.proposerBoostRoot then Vector.replicate 32 0
      else store.proposerBoostRoot := by
  simp [removeBlocks]

/-- A removal keeps the clock. -/
theorem removeBlocks_timeMs (roots : List Root) :
    (store.removeBlocks roots).timeMs = store.timeMs := rfl

/-- A removal keeps the time of genesis. -/
theorem removeBlocks_genesisTimeMs (roots : List Root) :
    (store.removeBlocks roots).genesisTimeMs = store.genesisTimeMs := rfl

/-- A removal keeps the justified checkpoint. -/
theorem removeBlocks_justifiedCheckpoint (roots : List Root) :
    (store.removeBlocks roots).justifiedCheckpoint = store.justifiedCheckpoint := rfl

/-- A removal keeps the finalized checkpoint. -/
theorem removeBlocks_finalizedCheckpoint (roots : List Root) :
    (store.removeBlocks roots).finalizedCheckpoint = store.finalizedCheckpoint := rfl

/-- A removal keeps the unrealized justified checkpoint. -/
theorem removeBlocks_unrealizedJustifiedCheckpoint (roots : List Root) :
    (store.removeBlocks roots).unrealizedJustifiedCheckpoint =
      store.unrealizedJustifiedCheckpoint :=
  rfl

/-- A removal keeps the unrealized finalized checkpoint. -/
theorem removeBlocks_unrealizedFinalizedCheckpoint (roots : List Root) :
    (store.removeBlocks roots).unrealizedFinalizedCheckpoint =
      store.unrealizedFinalizedCheckpoint :=
  rfl

/-- A removal keeps the states of the checkpoints. -/
theorem removeBlocks_checkpointStates (roots : List Root) :
    (store.removeBlocks roots).checkpointStates = store.checkpointStates := rfl

/-- A removal keeps the equivocating validators. -/
theorem removeBlocks_equivocatingIndices (roots : List Root) :
    (store.removeBlocks roots).equivocatingIndices = store.equivocatingIndices := rfl

/-- The blocks that a removal of descendants drops are the known descendants of its root.

An unknown root leaves the store as it was. -/
theorem removeDescendants_eq {first : Root} {after : Store preset fork}
    (removed : store.removeDescendants first = .ok after) :
    (store.blocks.contains first = false ∧ after = store) ∨
      ∃ roots, store.blocks.contains first ∧
        (∀ root, root ∈ roots ↔ store.blocks.contains root ∧
          store.isAncestor { root } { root := first } = .ok true) ∧
        after = store.removeBlocks roots := by
  unfold removeDescendants at removed
  by_cases known : store.blocks.contains first
  · simp only [known, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at removed
    obtain ⟨roots, mapped, rest⟩ := removed
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    refine .inr ⟨roots, known, fun root => ?_, rest.symm⟩
    rw [mem_filterMapM_ok mapped]
    constructor
    · rintro ⟨x, mem, ok⟩
      rw [bind_ok_iff] at ok
      obtain ⟨descends, ancestor, ok⟩ := ok
      cases descends <;> simp only [pure, Except.pure, Except.ok.injEq, Bool.false_eq_true,
        ↓reduceIte, reduceCtorEq, Option.some.injEq] at ok
      subst ok
      exact ⟨by simpa using mem, ancestor⟩
    · rintro ⟨contains, ancestor⟩
      refine ⟨root, by simpa using contains, ?_⟩
      simp [ancestor, bind, Except.bind, pure, Except.pure]
  · simp only [known, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at removed
    exact .inl ⟨Bool.eq_false_iff.mpr known, removed.symm⟩

/-- The descent check from every known block to a known node can be read on well-formed chains. -/
private theorem keys_filterMapM_isAncestor_ok
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The block of the node is known.
    (found : store.blocks[node.root]? = some block)
    -- Each known block whose parent is unknown sits at or below the slot of that block.
    (orphansLe : ∀ (root : Root) (orphan : BeaconBlock preset fork),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ block.slot) :
    -- The check whether each known block descends from the node succeeds on every key.
    ∃ out, store.blocks.keys.filterMapM (fun known => do
      return if ← store.isAncestor { root := known } node then some known else none) =
        Except.ok (ε := ForkChoiceError) out :=
  filterMapM_ok_of_forall fun other mem => by
    obtain ⟨otherBlock, otherFound⟩ := Option.isSome_iff_exists.mp
      (Std.TreeMap.mem_iff_isSome_getElem?.mp (Std.TreeMap.mem_keys.mp mem))
    obtain ⟨b, decided⟩ := isAncestor_ok_of_orphans_le lower found orphansLe
      (start := ⟨other, .pending⟩) otherFound
    exact ⟨if b then some other else none, by
      simp only [bind, Except.bind, decided, pure, Except.pure]⟩

/-- The removal of a root and its descendants succeeds on a store whose chains are well formed.

Each known parent must sit below its child.

Each known block whose parent is unknown must sit at or below every known block. -/
theorem removeDescendants_ok (lower : store.ParentsBelow)
    (orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot)
    (first : Root) : ∃ after, store.removeDescendants first = .ok after := by
  by_cases known : store.blocks.contains first
  · have knownSome : (store.blocks[first]?).isSome = true := by
      rw [← Std.TreeMap.contains_eq_isSome_getElem?]
      exact known
    obtain ⟨firstBlock, firstFound⟩ := Option.isSome_iff_exists.mp knownSome
    obtain ⟨out, mapped⟩ := keys_filterMapM_isAncestor_ok lower (node := ⟨first, .pending⟩)
      firstFound fun r b found parentUnknown => orphansLe r first b firstBlock found parentUnknown
        firstFound
    refine ⟨store.removeBlocks out, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure] at mapped
    simp only [Store.removeDescendants, known, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, mapped]
  · exact ⟨store, by simp [Store.removeDescendants, known, pure, Except.pure]⟩

/-- The removal of a root and its descendants succeeds on a reachable store.

The anchor block must sit at or before the slot of the anchor state.

The parent root of the anchor must name no known block. -/
theorem Reachable.removeDescendants_ok {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) (first : Root) :
    ∃ after, store.removeDescendants first = .ok after :=
  Store.removeDescendants_ok (reachable.parentsBelow anchorSlot unknown)
    (fun _ _ _ _ found parentUnknown otherFound =>
      reachable.orphans_le anchorSlot found parentUnknown otherFound) first

/-- From Gloas, the removal for an invalid payload succeeds on a store with well-formed chains.

Each known parent must sit below its child.

Each known block whose parent is unknown must sit at or below every known block. -/
theorem removeFullDescendants_ok (gloas : .glamsterdam ≤ fork) (lower : store.ParentsBelow)
    (orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot)
    (first : Root) : ∃ after, store.removeFullDescendants gloas first = .ok after := by
  by_cases known : store.blocks.contains first
  · have knownSome : (store.blocks[first]?).isSome = true := by
      rw [← Std.TreeMap.contains_eq_isSome_getElem?]
      exact known
    obtain ⟨firstBlock, firstFound⟩ := Option.isSome_iff_exists.mp knownSome
    -- The descent check from each known block to the full node of the first block can be read.
    obtain ⟨out, mapped⟩ := keys_filterMapM_isAncestor_ok lower (node := ⟨first, .full⟩)
      firstFound fun r b found parentUnknown => orphansLe r first b firstBlock found parentUnknown
        firstFound
    simp only [bind, Except.bind, pure, Except.pure] at mapped
    simp only [Store.removeFullDescendants, known, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, mapped]
    exact ⟨_, rfl⟩
  · exact ⟨store, by
    simp only [removeFullDescendants, known, Bool.not_false, ↓reduceIte, pure, Except.pure]⟩

/-- From Gloas, the removal for an invalid payload succeeds on a reachable store.

The anchor block must sit at or before the slot of the anchor state.

The parent root of the anchor must name no known block. -/
theorem Reachable.removeFullDescendants_ok {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) (gloas : .glamsterdam ≤ fork)
    (first : Root) : ∃ after, store.removeFullDescendants gloas first = .ok after :=
  Store.removeFullDescendants_ok gloas (reachable.parentsBelow anchorSlot unknown)
    (fun _ _ _ _ found parentUnknown otherFound =>
      reachable.orphans_le anchorSlot found parentUnknown otherFound) first

/-- From Gloas, a known block does not descend from its own node with the payload. -/
theorem isAncestor_full_self {root : Root} {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork) (found : store.blocks[root]? = some block) :
    store.isAncestor { root } { root, payloadStatus := .full } = .ok false := by
  simp [isAncestor, block_ok_iff.mpr found,
    getAncestor_of_le (node := ⟨root, .pending⟩) found (UInt64.le_refl _), gloas, bind,
    Except.bind, pure, Except.pure]

/-- The blocks that a removal from Gloas drops are those built on the payload of its root. -/
theorem removeFullDescendants_eq
    -- The fork is Gloas or later, the root is `first` and the store after is `after`.
    {gloas : .glamsterdam ≤ fork} {first : Root} {after : Store preset fork}
    -- The removal from Gloas of the payload of the root gives `after`.
    (removed : store.removeFullDescendants gloas first = .ok after) :
    -- In the first case the root is unknown.
    (store.blocks.contains first = false ∧
      -- In that case the store stays as it was.
      after = store) ∨
      -- In the second case some roots are dropped, and the root is known.
      ∃ roots, store.blocks.contains first ∧
        -- The dropped roots are the known blocks that descend from the root with its payload.
        (∀ root, root ∈ roots ↔ store.blocks.contains root ∧
          store.isAncestor { root } { root := first, payloadStatus := .full } = .ok true) ∧
        -- The root itself is not dropped.
        first ∉ roots ∧
        -- The store drops those blocks, the votes for the root with its payload, and its payload.
        after = { store.removeBlocks roots with
          latestMessages := (store.removeBlocks roots).latestMessages.filter fun _ message =>
            !(message.root == first && message.payloadPresent gloas)
          payloads := fun _ => ((store.removeBlocks roots).payloads gloas).filter fun root _ =>
            root != first } := by
  unfold removeFullDescendants at removed
  by_cases known : store.blocks.contains first
  · simp only [known, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at removed
    obtain ⟨roots, mapped, rest⟩ := removed
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    have member : ∀ root, root ∈ roots ↔ store.blocks.contains root ∧
        store.isAncestor ⟨root, .pending⟩ ⟨first, .full⟩ = .ok true := fun root => by
      rw [mem_filterMapM_ok mapped]
      constructor
      · rintro ⟨x, mem, ok⟩
        rw [bind_ok_iff] at ok
        obtain ⟨descends, ancestor, ok⟩ := ok
        cases descends <;> simp only [pure, Except.pure, Except.ok.injEq, Bool.false_eq_true,
          ↓reduceIte, reduceCtorEq, Option.some.injEq] at ok
        subst ok
        exact ⟨by simpa using mem, ancestor⟩
      · rintro ⟨contains, ancestor⟩
        refine ⟨root, by simpa using contains, ?_⟩
        simp [ancestor, bind, Except.bind, pure, Except.pure]
    refine .inr ⟨roots, known, member, fun mem => ?_, rest.symm⟩
    -- The root itself stops its own walk while pending, so it does not descend from its payload.
    obtain ⟨-, descends⟩ := (member first).mp mem
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
    obtain ⟨firstBlock, firstFound⟩ := Option.isSome_iff_exists.mp known
    rw [isAncestor_full_self gloas firstFound] at descends
    cases descends
  · simp only [known, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at removed
    exact .inl ⟨Bool.eq_false_iff.mpr known, removed.symm⟩

/-- The roots whose walk reaches a node include every known child of each of them.

Each known parent must sit below its child. -/
theorem mem_of_parentRoot_mem {roots : List Root} {node : ForkChoiceNode}
    (below : store.ParentsBelow)
    (member : ∀ root, root ∈ roots ↔ store.blocks.contains root ∧
      store.isAncestor { root } node = .ok true)
    {root : Root} {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (parentMember : block.parentRoot ∈ roots) : root ∈ roots := by
  obtain ⟨contains, descends⟩ := (member _).mp parentMember
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at contains
  obtain ⟨parent, parentFound⟩ := Option.isSome_iff_exists.mp contains
  -- The child's walk passes through its parent, so it reaches the node too.
  refine (member root).mpr ⟨?_, isAncestor_of_parent found parentFound
    (below root block parent found parentFound) descends⟩
  rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
  rfl

/-- From Gloas, a known block loses its payload when the payload is found invalid.

The block itself stays. -/
theorem removeFullDescendants_self {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (removed : store.removeFullDescendants gloas first = .ok after)
    (known : store.blocks.contains first) :
    after.blocks[first]? = store.blocks[first]? ∧
      (after.payloads gloas).contains first = false := by
  rcases removeFullDescendants_eq removed with ⟨unknown, -⟩ | ⟨roots, -, -, notMem, rest⟩
  · simp [unknown] at known
  subst rest
  refine ⟨?_, ?_⟩
  · exact (removeBlocks_blocks roots first).trans (by simp [notMem])
  · simp only [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.getElem?_filter']
    simp

/-- A vote for a node with its payload names a known block, and says the payload is present. -/
private theorem getSupportedNode_full {gloas : .glamsterdam ≤ fork} {message : LatestMessage fork}
    {root : Root}
    (supported : store.getSupportedNode message = .ok { root, payloadStatus := .full }) :
    root = message.root ∧ message.payloadPresent gloas = true ∧
      ∃ block, store.blocks[message.root]? = some block := by
  unfold getSupportedNode at supported
  simp only [gloas, ↓reduceDIte, bind_ok_iff] at supported
  obtain ⟨block, found, rest⟩ := supported
  by_cases lt : block.slot < message.slot gloas
  · simp only [lt, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      ForkChoiceNode.mk.injEq] at rest
    obtain ⟨same, status⟩ := rest
    refine ⟨same.symm, ?_, block, block_ok_iff.mp found⟩
    cases present : message.payloadPresent gloas
    · simp [present] at status
    · rfl
  · simp [lt, pure, Except.pure] at rest

/-- From Gloas, no vote left after a removal supports the block of its root with its payload.

So no vote left adds weight to that node, or through that node to its ancestors. -/
theorem removeFullDescendants_getSupportedNode {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (removed : store.removeFullDescendants gloas first = .ok after)
    {validator : ValidatorIndex} {message : LatestMessage fork}
    (voted : after.latestMessages[validator]? = some message) :
    after.getSupportedNode message ≠ .ok { root := first, payloadStatus := .full } := by
  intro supported
  obtain ⟨same, present, block, found⟩ := getSupportedNode_full (gloas := gloas) supported
  subst same
  rcases removeFullDescendants_eq removed with ⟨unknown, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · have : after.blocks.contains message.root = true := by
      simp [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rw [this] at unknown
    cases unknown
  · simp only [Std.TreeMap.getElem?_filter'] at voted
    cases inner : (store.removeBlocks roots).latestMessages[validator]? with
    | none => simp [inner] at voted
    | some m =>
      simp only [inner, Option.filter] at voted
      split at voted
      · rename_i kept
        cases voted
        simp [present] at kept
      · cases voted

/-- From Gloas, a removal keeps every block built on its root without the payload.

Such a block descends from the node of the root without its payload. -/
theorem removeFullDescendants_of_empty {gloas : .glamsterdam ≤ fork} {first root : Root}
    {after : Store preset fork} (removed : store.removeFullDescendants gloas first = .ok after)
    (onEmpty : store.isAncestor { root } { root := first, payloadStatus := .empty } = .ok true) :
    after.blocks[root]? = store.blocks[root]? := by
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, mem, -, rfl⟩
  · rfl
  show (store.removeBlocks roots).blocks[root]? = _
  rw [removeBlocks_blocks]
  have outside : roots.contains root = false := by
    rw [Bool.eq_false_iff]
    intro inside
    obtain ⟨-, onFull⟩ := (mem root).mp (List.contains_iff_mem.mp inside)
    simp only [isAncestor, gloas, ↓reduceIte, bind, Except.bind] at onFull onEmpty
    rcases blockEq : store.block first with e | firstBlock
    · simp [blockEq] at onFull
    · rcases walk : store.getAncestor ⟨root, .pending⟩ firstBlock.slot with e | found
      · simp [blockEq, walk] at onFull
      · simp only [blockEq, walk, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at onFull onEmpty
        obtain ⟨-, full | pending⟩ := onFull <;> obtain ⟨-, empty | pending'⟩ := onEmpty <;>
          simp_all
  rw [outside]
  rfl

/-- The walk from Gloas stops at once when the block builds on the latest valid payload. -/
theorem firstInvalidPayload_of_named {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate : Root} {child : BeaconBlock preset fork}
    (named : (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash) :
    store.firstInvalidPayload gloas hash candidate child = .ok (some candidate) := by
  rw [firstInvalidPayload]
  simp [named, pure, Except.pure]

/-- The walk from Gloas ends at a block with an unknown parent that does not build on the hash. -/
theorem firstInvalidPayload_of_orphan {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate : Root} {child : BeaconBlock preset fork}
    (unnamed : (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    (parentFound : store.blocks[child.parentRoot]? = none) :
    store.firstInvalidPayload gloas hash candidate child = .ok none := by
  rw [firstInvalidPayload]
  simp only [unnamed, ↓reduceIte]
  split
  · rfl
  · simp_all

/-- The walk from Gloas makes the parent the candidate when the block builds on its payload.

That needs the parent known, at a lower slot, and the block not built on the hash. -/
theorem firstInvalidPayload_of_full {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate : Root} {child parent : BeaconBlock preset fork}
    (unnamed : (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    (parentFound : store.blocks[child.parentRoot]? = some parent)
    (parentLower : parent.slot < child.slot) (full : parentPayloadStatus child parent = .full) :
    store.firstInvalidPayload gloas hash candidate child =
      store.firstInvalidPayload gloas hash child.parentRoot parent := by
  conv => lhs; rw [firstInvalidPayload]
  simp only [unnamed, ↓reduceIte]
  split
  · simp_all
  · rename_i p same
    rw [parentFound, Option.some.injEq] at same
    subst same
    simp [parentLower, full]

/-- The walk from Gloas keeps its candidate when the block builds on its parent without payload.

That needs the parent known, at a lower slot, and the block not built on the hash. -/
theorem firstInvalidPayload_of_empty {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate : Root} {child parent : BeaconBlock preset fork}
    (unnamed : (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    (parentFound : store.blocks[child.parentRoot]? = some parent)
    (parentLower : parent.slot < child.slot) (empty : parentPayloadStatus child parent ≠ .full) :
    store.firstInvalidPayload gloas hash candidate child =
      store.firstInvalidPayload gloas hash candidate parent := by
  conv => lhs; rw [firstInvalidPayload]
  simp only [unnamed, ↓reduceIte]
  split
  · simp_all
  · rename_i p same
    rw [parentFound, Option.some.injEq] at same
    subst same
    simp [parentLower, empty]

/-- The walk from Gloas fails at a known parent that is not at a lower slot.

That needs the block not built on the hash. -/
theorem firstInvalidPayload_of_not_lower {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate : Root} {child parent : BeaconBlock preset fork}
    (unnamed : (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    (parentFound : store.blocks[child.parentRoot]? = some parent)
    (notLower : ¬ parent.slot < child.slot) :
    store.firstInvalidPayload gloas hash candidate child =
      .error (.parentSlotNotLower child.parentRoot) := by
  rw [firstInvalidPayload]
  simp only [unnamed, ↓reduceIte]
  split
  · simp_all
  · rename_i p same
    rw [parentFound, Option.some.injEq] at same
    subst same
    simp only [notLower, ↓reduceDIte]
    rfl

/-- The store after an invalid payload, by fork.

Before Gloas it is the store as it was, or the removal of a block and its descendants.

From Gloas it removes the payload at each root the verdict selects, with the blocks built on it. -/
theorem onInvalidPayload_eq {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    {after : Store preset fork}
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    -- Before Gloas, the store is unchanged.
    (fork < .glamsterdam ∧ after = store) ∨
      -- Or, before Gloas, a block leaves with its descendants.
      (fork < .glamsterdam ∧ ∃ first, store.removeDescendants first = .ok after) ∨
      -- Or, from Gloas, a list of full nodes leaves.
      ∃ (gloas : .glamsterdam ≤ fork) (root : Root) (firsts : List Root),
        -- The block hashes to this root.
        SszType.hashTreeRoot block = .ok root ∧
        -- The verdict on the block at that root selects these roots.
        store.invalidPayloadRoots gloas root block latestValidHash = .ok firsts ∧
        -- The store removes the full node at each of them, with its descendants.
        firsts.foldlM (fun s r => s.removeFullDescendants gloas r) store = .ok after := by
  unfold onInvalidPayload at invalidated
  rw [bind_ok_iff] at invalidated
  obtain ⟨root, rooted, rest⟩ := invalidated
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte, bind_ok_iff] at rest
    obtain ⟨firsts, selected, removed⟩ := rest
    refine .inr (.inr ⟨gloas, root, firsts, ?_, selected, removed⟩)
    -- The handler hashed the block before it selected any root.
    cases hashed : SszType.hashTreeRoot block <;> simp_all [Except.mapError]
  · simp only [gloas, ↓reduceDIte] at rest
    have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
    cases latestValidHash with
    | none =>
      simp only [pure_bind] at rest
      exact .inr (.inl ⟨before, root, rest⟩)
    | some hash =>
      by_cases marks : marksLatestValid hash block
      · simp only [marks, ↓reduceIte, pure_bind] at rest
        simp only [pure, Except.pure, Except.ok.injEq] at rest
        exact .inl ⟨before, rest.symm⟩
      · simp only [marks, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_ok_iff] at rest
        obtain ⟨found, -, rest⟩ := rest
        exact .inr (.inl ⟨before, _, rest⟩)

/-- After an invalid payload, each root keeps both its block and its state, or loses both. -/
theorem onInvalidPayload_blocks_blockStates {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork}
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) (root : Root) :
    (after.blocks[root]? = store.blocks[root]? ∧
        after.blockStates[root]? = store.blockStates[root]?) ∨
      (after.blocks[root]? = none ∧ after.blockStates[root]? = none) := by
  -- Every removal filters the blocks and states by the same roots.
  let kept (s : Store preset fork) :=
    (s.blocks[root]? = store.blocks[root]? ∧ s.blockStates[root]? = store.blockStates[root]?) ∨
      (s.blocks[root]? = none ∧ s.blockStates[root]? = none)
  have start : kept store := .inl ⟨rfl, rfl⟩
  have removal {s : Store preset fork} (roots : List Root) (holds : kept s) :
      kept (s.removeBlocks roots) := by
    unfold kept
    rw [removeBlocks_blocks, removeBlocks_blockStates]
    split
    · exact .inr ⟨rfl, rfl⟩
    · exact holds
  rcases onInvalidPayload_eq invalidated with ⟨-, rfl⟩ | ⟨-, _, removed⟩ | ⟨_, _, _, -, -, removed⟩
  · exact start
  · rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
    · exact start
    · exact removal roots start
  · refine foldlM_ok_invariant kept (fun _ _ _ holds step => ?_) start removed
    rcases removeFullDescendants_eq step with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
    · exact holds
    · exact removal roots holds

/-- A payload still verified after a removal was verified before, with the same block lookup. -/
theorem isPayloadVerified_of_onInvalidPayload {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork} {gloas : .glamsterdam ≤ fork}
    {root : Root} (invalidated : store.onInvalidPayload block latestValidHash = .ok after)
    (verified : after.isPayloadVerified gloas root = true) :
    store.isPayloadVerified gloas root = true ∧ after.blocks[root]? = store.blocks[root]? := by
  rcases onInvalidPayload_eq invalidated with ⟨-, rfl⟩ | ⟨before, -⟩ | ⟨_, _, _, -, -, removed⟩
  · exact ⟨verified, rfl⟩
  · exact absurd gloas (Nat.not_le_of_lt before)
  -- Trace the verified payload and block back through each filter.
  refine foldlM_ok_invariant (fun s : Store preset fork => s.isPayloadVerified gloas root = true →
      store.isPayloadVerified gloas root = true ∧ s.blocks[root]? = store.blocks[root]?)
    (fun s _ _ prev step => ?_) (fun v => ⟨v, rfl⟩) removed verified
  rcases removeFullDescendants_eq step with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · exact prev
  intro present
  simp only [isPayloadVerified, Std.TreeMap.contains_eq_isSome_getElem?,
    Std.TreeMap.getElem?_filter', removeBlocks_payloads] at present
  have kept := Option.isSome_of_isSome_filter _ _ present
  split at kept
  next => cases kept
  next survives =>
    rw [← Std.TreeMap.contains_eq_isSome_getElem?] at kept
    obtain ⟨valid, same⟩ := prev kept
    exact ⟨valid, (removeBlocks_blocks roots root).trans ((ite_eq_right survives).trans same)⟩

/-- From Gloas, without a hash, the removal starts at each held root whose bid names the payload. -/
theorem onInvalidPayload_of_gloas_none {block : BeaconBlock preset fork} {root : Root}
    (gloas : .glamsterdam ≤ fork) (rooted : SszType.hashTreeRoot block = .ok root) :
    store.onInvalidPayload block none =
      let invalid := (block.body.signedExecutionPayloadBid gloas).message.blockHash
      (payloadRoots gloas store.blocks invalid).foldlM
        (fun acc first => acc.removeFullDescendants gloas first) store := by
  simp only [onInvalidPayload, Except.mapError, rooted, gloas, ↓reduceDIte, invalidPayloadRoots,
    pure_bind]
  rfl

/-- From Gloas, when the hash names the payload of the block itself, no block is invalid. -/
theorem onInvalidPayload_of_gloas_self {hash : Hash32} {block : BeaconBlock preset fork}
    {root : Root} (gloas : .glamsterdam ≤ fork) (rooted : SszType.hashTreeRoot block = .ok root)
    (named : (block.body.signedExecutionPayloadBid gloas).message.blockHash = hash) :
    store.onInvalidPayload block (some hash) = .ok store := by
  simp [onInvalidPayload, invalidPayloadRoots, gloas, rooted, named, bind, Except.bind,
    Except.mapError, pure, Except.pure]

/-- From Gloas, when the hash does not name the payload of the block, the walk from it decides.

The block is its first candidate, and it stays the answer when the walk leaves the store. -/
theorem onInvalidPayload_of_gloas_unnamed
    -- A reply names a hash for a block at this root.
    {hash : Hash32} {block : BeaconBlock preset fork} {root : Root}
    -- The fork is Gloas or later, and the block hashes to this root.
    (gloas : .glamsterdam ≤ fork) (rooted : SszType.hashTreeRoot block = .ok root)
    -- The hash does not name the reported payload.
    (unnamed : (block.body.signedExecutionPayloadBid gloas).message.blockHash ≠ hash) :
    -- The walk selects the first invalid payload.
    store.onInvalidPayload block (some hash) = (do
      let found ← store.firstInvalidPayload gloas hash root block
      -- Remove every occurrence of that payload and the blocks built on each one.
      (store.rootsOfPayload gloas (found.getD root) block).foldlM
        (fun acc first => acc.removeFullDescendants gloas first) store) := by
  simp only [onInvalidPayload, Except.mapError, rooted, gloas, ↓reduceDIte, invalidPayloadRoots,
    unnamed, ↓reduceIte, bind_pure_comp, bind_map_left]
  rfl

/-- From Gloas, the payload at the root is the first invalid one if the block builds on the hash.

That payload is the one of the block the store holds at the root, else of the reported block.

The parent of the block need not be known, so this covers a block on the anchor of the store. -/
theorem onInvalidPayload_of_gloas_parent {hash : Hash32} {block : BeaconBlock preset fork}
    {root : Root} (gloas : .glamsterdam ≤ fork) (rooted : SszType.hashTreeRoot block = .ok root)
    (unnamed : (block.body.signedExecutionPayloadBid gloas).message.blockHash ≠ hash)
    (named : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash) :
    store.onInvalidPayload block (some hash) =
      (store.rootsOfPayload gloas root block).foldlM
        (fun acc first => acc.removeFullDescendants gloas first) store := by
  rw [onInvalidPayload_of_gloas_unnamed gloas rooted unnamed,
    firstInvalidPayload_of_named named]
  rfl

/-- From Gloas, the payload of the parent is the first invalid one when the block builds on it. -/
theorem onInvalidPayload_of_gloas_full_parent
    -- The latest valid hash, the block, its parent and the root of the block.
    {hash : Hash32} {block parent : BeaconBlock preset fork} {root : Root}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot block = .ok root)
    -- The hash does not name the payload of the block itself.
    (unnamed : (block.body.signedExecutionPayloadBid gloas).message.blockHash ≠ hash)
    -- The block does not build on the payload with that hash.
    (notParent : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    -- The parent of the block is known.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the block.
    (parentLower : parent.slot < block.slot)
    -- The block builds on the parent with its payload.
    (full : parentPayloadStatus block parent = .full)
    -- The parent builds on the payload with that hash.
    (named : (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash) :
    -- The store drops every occurrence of the parent's payload and the blocks built on it.
    store.onInvalidPayload block (some hash) =
      let invalid := (parent.body.signedExecutionPayloadBid gloas).message.blockHash
      (payloadRoots gloas store.blocks invalid).foldlM
        (fun acc first => acc.removeFullDescendants gloas first) store := by
  rw [onInvalidPayload_of_gloas_unnamed gloas rooted unnamed,
    firstInvalidPayload_of_full notParent parentFound parentLower full,
    firstInvalidPayload_of_named named]
  simp [rootsOfPayload, parentFound, bind, Except.bind]

/-- Each block that stays after a removal is a block of the store, unchanged. -/
theorem blocks_of_removeBlocks {roots : List Root} {root : Root} {block : BeaconBlock preset fork}
    (found : (store.removeBlocks roots).blocks[root]? = some block) :
    store.blocks[root]? = some block := by
  rw [removeBlocks_blocks] at found
  split at found
  · cases found
  · exact found

/-- A removal keeps each known parent below its child. -/
theorem ParentsBelow.removeBlocks {roots : List Root} (below : store.ParentsBelow) :
    (store.removeBlocks roots).ParentsBelow :=
  below.mono fun _ _ found => blocks_of_removeBlocks found

/-- A removal keeps a store linked when it takes every known child of a removed root. -/
theorem Linked.removeBlocks {orphanParent : Root} {roots : List Root}
    (linked : store.Linked orphanParent)
    (closed : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      block.parentRoot ∈ roots → root ∈ roots) :
    (store.removeBlocks roots).Linked orphanParent := by
  refine ⟨fun r s found => ?_, fun r b found unknown => ?_, fun r b p found parentOf => ?_⟩
  · rw [removeBlocks_blockStates] at found
    rw [removeBlocks_blocks]
    by_cases removed : r ∈ roots
    · simp [removed] at found
    · simp only [List.contains_iff_mem, removed, ↓reduceIte] at found ⊢
      exact linked.stateAfter r s found
  · rw [removeBlocks_blocks] at found unknown
    by_cases removed : r ∈ roots
    · simp [removed] at found
    simp only [List.contains_iff_mem, removed, ↓reduceIte] at found
    by_cases parentRemoved : b.parentRoot ∈ roots
    · exact absurd (closed r b found parentRemoved) removed
    simp only [List.contains_iff_mem, parentRemoved, ↓reduceIte] at unknown
    exact linked.orphan r b found unknown
  · exact linked.parentsBelow.removeBlocks r b p found parentOf

/-- The removal of a block and its descendants keeps a store linked. -/
theorem Linked.removeDescendants {orphanParent : Root} {first : Root} {after : Store preset fork}
    (linked : store.Linked orphanParent) (removed : store.removeDescendants first = .ok after) :
    after.Linked orphanParent := by
  rcases removeDescendants_eq removed with ⟨-, same⟩ | ⟨roots, -, member, rest⟩
  · exact same ▸ linked
  subst rest
  exact linked.removeBlocks fun _ _ found parentRemoved =>
    mem_of_parentRoot_mem linked.parentsBelow member found parentRemoved

/-- From Gloas, the removal of the blocks built on the payload of a block keeps a store linked. -/
theorem Linked.removeFullDescendants {orphanParent : Root} {gloas : .glamsterdam ≤ fork}
    {first : Root} {after : Store preset fork} (linked : store.Linked orphanParent)
    (removed : store.removeFullDescendants gloas first = .ok after) :
    after.Linked orphanParent := by
  rcases removeFullDescendants_eq removed with ⟨-, same⟩ | ⟨roots, -, member, -, rest⟩
  · exact same ▸ linked
  subst rest
  -- The blocks and states are those of a removal, and the dropped payloads play no part.
  exact (linked.removeBlocks fun _ _ found parentRemoved =>
    mem_of_parentRoot_mem linked.parentsBelow member found parentRemoved).of_maps rfl rfl

/-- A removal keeps the hashes that each state names of the bid of its block. -/
theorem StatesKeepBidHashes.removeBlocks {roots : List Root} (hashes : store.StatesKeepBidHashes) :
    (store.removeBlocks roots).StatesKeepBidHashes := by
  -- A state stays exactly when its block does.
  intro root state found
  rw [removeBlocks_blockStates] at found
  rw [removeBlocks_blocks]
  split at found
  · cases found
  · rename_i stays
    simp only [stays]
    exact hashes found

/-- The removal of a block and its descendants keeps the hashes that each state names of its bid. -/
theorem StatesKeepBidHashes.removeDescendants {first : Root} {after : Store preset fork}
    (hashes : store.StatesKeepBidHashes) (removed : store.removeDescendants first = .ok after) :
    after.StatesKeepBidHashes := by
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
  · exact hashes
  · exact hashes.removeBlocks

/-- From Gloas, the removal on a payload keeps the hashes that each state names of its bid. -/
theorem StatesKeepBidHashes.removeFullDescendants {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (hashes : store.StatesKeepBidHashes)
    (removed : store.removeFullDescendants gloas first = .ok after) :
    after.StatesKeepBidHashes := by
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · exact hashes
  -- The blocks and states are those of a removal, and the dropped payloads play no part.
  exact StatesKeepBidHashes.of_maps (hashes.removeBlocks (roots := roots)) rfl rfl

/-- An invalid payload keeps a store linked. -/
theorem Linked.onInvalidPayload {orphanParent : Root} {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork}
    (linked : store.Linked orphanParent)
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    after.Linked orphanParent := by
  rcases onInvalidPayload_eq invalidated with ⟨-, same⟩ | ⟨-, _, removed⟩ | ⟨_, _, _, -, -, removed⟩
  · exact same ▸ linked
  · exact linked.removeDescendants removed
  · exact foldlM_ok_invariant (fun s => s.Linked orphanParent)
      (fun _ _ _ held step => held.removeFullDescendants step) linked removed

/-- A removal keeps linked bids. -/
theorem LinkedBids.removeBlocks {roots : List Root} (linked : store.LinkedBids) :
    (store.removeBlocks roots).LinkedBids :=
  linked.mono fun _ _ found => blocks_of_removeBlocks found

/-- The removal of a block and its descendants keeps linked bids. -/
theorem LinkedBids.removeDescendants {first : Root} {after : Store preset fork}
    (linked : store.LinkedBids) (removed : store.removeDescendants first = .ok after) :
    after.LinkedBids := by
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
  · exact linked
  · exact linked.removeBlocks

/-- From Gloas, the removal of the blocks built on the payload of a block keeps linked bids. -/
theorem LinkedBids.removeFullDescendants {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (linked : store.LinkedBids)
    (removed : store.removeFullDescendants gloas first = .ok after) : after.LinkedBids := by
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · exact linked
  -- The dropped votes and payloads play no part in the links.
  · exact linked.removeBlocks

/-- Each block that stays after a removal of descendants is a block of the store, unchanged. -/
theorem blocks_of_removeDescendants {first : Root} {after : Store preset fork}
    (removed : store.removeDescendants first = .ok after) {root : Root}
    {block : BeaconBlock preset fork} (found : after.blocks[root]? = some block) :
    store.blocks[root]? = some block := by
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
  · exact found
  · exact blocks_of_removeBlocks found

/-- Removing roots closed under descent keeps the known parent of a block that stays above it. -/
private theorem parent_of_removeBlocks
    -- The roots to remove and a node.
    {roots : List Root} {node : ForkChoiceNode}
    -- The roots are the known blocks that descend from the node.
    (members : ∀ root, root ∈ roots ↔ store.blocks.contains root ∧
      store.isAncestor { root } node = .ok true)
    {root : Root} {block parent : BeaconBlock preset fork}
    -- The block stays after the removal.
    (found : (store.removeBlocks roots).blocks[root]? = some block)
    -- The parent of the block is known before the removal.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the block.
    (lower : parent.slot < block.slot) :
    -- The parent stays after the removal.
    (store.removeBlocks roots).blocks[block.parentRoot]? = some parent := by
  have known := blocks_of_removeBlocks found
  rw [removeBlocks_blocks] at found ⊢
  have stays : root ∉ roots := fun member => by
    simp only [List.contains_eq_mem, member, decide_true, ↓reduceIte, reduceCtorEq] at found
  -- A dropped parent would drop the block too, since the block descends from it.
  have parentStays : block.parentRoot ∉ roots := fun member => by
    obtain ⟨-, descends⟩ := (members _).mp member
    refine stays ((members root).mpr ⟨?_, isAncestor_of_parent known parentFound lower descends⟩)
    rw [Std.TreeMap.contains_eq_isSome_getElem?, known]
    rfl
  simp only [List.contains_eq_mem, parentStays, decide_false, Bool.false_eq_true, ↓reduceIte,
    parentFound]

/-- A removal of descendants keeps the known parent of each block that stays.

Each known parent must sit below its child. -/
theorem parent_of_removeDescendants {first : Root} {after : Store preset fork}
    (below : store.ParentsBelow) (removed : store.removeDescendants first = .ok after)
    {root : Root} {block parent : BeaconBlock preset fork}
    (found : after.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent) :
    after.blocks[block.parentRoot]? = some parent := by
  rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, members, rfl⟩
  · exact parentFound
  · exact parent_of_removeBlocks members found parentFound
      (below _ _ _ (blocks_of_removeBlocks found) parentFound)

/-- A removal of descendants keeps each known parent below its child. -/
theorem ParentsBelow.removeDescendants {first : Root} {after : Store preset fork}
    (below : store.ParentsBelow) (removed : store.removeDescendants first = .ok after) :
    after.ParentsBelow :=
  below.mono fun _ _ found => blocks_of_removeDescendants removed found

/-- A known block leaves at a removal of descendants exactly when it is the first root or above it.

Each known parent must sit below its child, and the first root must name a known block. -/
theorem blocks_removeDescendants_eq_none_iff {first root : Root} {after : Store preset fork}
    {firstBlock block : BeaconBlock preset fork}
    -- Each known parent sits below its child.
    (below : store.ParentsBelow)
    -- The removal from the root `first` gives the store `after`.
    (removed : store.removeDescendants first = .ok after)
    -- The store knows the block of `first`.
    (firstFound : store.blocks[first]? = some firstBlock)
    -- The store knows the block at the root `root`.
    (found : store.blocks[root]? = some block) :
    -- The block leaves exactly when `first` is the root or one of its ancestors.
    after.blocks[root]? = none ↔ (blockTree below).Ancestor (some first) (some root) := by
  have known : store.blocks.contains first := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, firstFound]
    rfl
  have contains : store.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl
  -- The removal checked the descent of the root, and that check reads the tree.
  have unfolded := removed
  unfold removeDescendants at unfolded
  simp only [known, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at unfolded
  obtain ⟨_, mapped, -⟩ := unfolded
  obtain ⟨_, checked⟩ := filterMapM_ok_of_mem mapped root
    (Std.TreeMap.mem_keys.mpr (Std.TreeMap.contains_iff_mem.mp contains))
  obtain ⟨descends, computed, -⟩ := bind_ok_iff.mp checked
  have tree := isAncestor_iff (lower := below) firstFound rfl computed
  rcases removeDescendants_eq removed with ⟨absent, -⟩ | ⟨roots, -, members, rfl⟩
  · rw [known] at absent
    cases absent
  rw [removeBlocks_blocks, ← tree]
  by_cases member : root ∈ roots
  · have checks := ((members root).mp member).2
    rw [computed, Except.ok.injEq] at checks
    simp [member, checks]
  · have notDescends : descends = false := by
      cases descends
      · rfl
      · exact absurd ((members root).mpr ⟨contains, computed⟩) member
    simp [member, notDescends, found]

/-- From Gloas, each block that stays after the removal on a payload is a block of the store.

The block itself is unchanged. -/
theorem blocks_of_removeFullDescendants {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (removed : store.removeFullDescendants gloas first = .ok after)
    {root : Root} {block : BeaconBlock preset fork} (found : after.blocks[root]? = some block) :
    store.blocks[root]? = some block := by
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
  · exact found
  · exact blocks_of_removeBlocks found

/-- From Gloas, the removal on a payload keeps the known parent of each block that stays.

Each known parent must sit below its child. -/
theorem parent_of_removeFullDescendants {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (below : store.ParentsBelow)
    (removed : store.removeFullDescendants gloas first = .ok after) {root : Root}
    {block parent : BeaconBlock preset fork} (found : after.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent) :
    after.blocks[block.parentRoot]? = some parent := by
  rcases removeFullDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, members, -, rfl⟩
  · exact parentFound
  -- The removal also drops votes and a payload, which leave the blocks as the removal of roots.
  exact parent_of_removeBlocks members found parentFound
    (below _ _ _ (blocks_of_removeBlocks found) parentFound)

/-- After an invalid payload, a block that stays keeps its known parent at an earlier slot. -/
theorem parent_of_onInvalidPayload {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork}
    -- The removal takes `store` to `after`.
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) {root : Root}
    {child parent : BeaconBlock preset fork}
    -- The store after the removal keeps `child` at `root`.
    (found : after.blocks[root]? = some child)
    -- Before the removal, `parent` is the known block at the parent root of `child`.
    (parentFound : store.blocks[child.parentRoot]? = some parent)
    -- The parent sits at an earlier slot than the child.
    (lower : parent.slot < child.slot) :
    -- Then the store after the removal keeps the parent.
    after.blocks[child.parentRoot]? = some parent := by
  rcases onInvalidPayload_eq invalidated with ⟨-, rfl⟩ | ⟨-, _, removed⟩ | ⟨_, _, _, -, -, removed⟩
  · exact parentFound
  · rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, members, rfl⟩
    · exact parentFound
    · exact parent_of_removeBlocks members found parentFound lower
  · -- In each intermediate store, the child still requires its parent.
    refine foldlM_ok_invariant (fun s : Store preset fork =>
        s.blocks[root]? = some child → s.blocks[child.parentRoot]? = some parent)
      (fun _ _ _ prev step kept => ?_) (fun _ => parentFound) removed found
    have held := prev (blocks_of_removeFullDescendants step kept)
    rcases removeFullDescendants_eq step with ⟨-, rfl⟩ | ⟨roots, -, members, -, rfl⟩
    · exact held
    · exact parent_of_removeBlocks members kept held lower

/-- A surviving child of a full parent keeps the verification of the parent's payload. -/
theorem parentVerified_of_onInvalidPayload {block : BeaconBlock preset fork}
    -- The latest valid hash, the resulting store and the bound on the fork.
    {latestValidHash : Option Hash32} {after : Store preset fork} {gloas : .glamsterdam ≤ fork}
    -- The removal takes the store to `after`.
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after)
    {root : Root} {child parent : BeaconBlock preset fork}
    -- The child stays in the store.
    (found : after.blocks[root]? = some child)
    -- Before the removal the store knows the parent.
    (parentFound : store.blocks[child.parentRoot]? = some parent)
    -- The parent sits at an earlier slot.
    (lower : parent.slot < child.slot)
    -- The child builds on the parent's payload.
    (full : parentPayloadStatus child parent = .full)
    -- The store has verified that payload.
    (verified : store.isPayloadVerified gloas child.parentRoot = true) :
    -- The payload stays verified.
    after.isPayloadVerified gloas child.parentRoot = true := by
  rcases onInvalidPayload_eq invalidated with ⟨-, rfl⟩ | ⟨before, -⟩ | ⟨_, _, _, -, -, removed⟩
  · exact verified
  · exact absurd gloas (Nat.not_le_of_lt before)
  -- Carry the parent block and its verification together as long as the child stays.
  refine (foldlM_ok_invariant (fun s : Store preset fork => s.blocks[root]? = some child →
      s.blocks[child.parentRoot]? = some parent ∧ s.isPayloadVerified gloas child.parentRoot = true)
    (fun s first _ prev step stays => ?_) (fun _ => ⟨parentFound, verified⟩) removed found).2
  have known := blocks_of_removeFullDescendants step stays
  obtain ⟨held, valid⟩ := prev known
  rcases removeFullDescendants_eq step with ⟨-, rfl⟩ | ⟨roots, -, members, -, rfl⟩
  · exact ⟨held, valid⟩
  have kept := parent_of_removeBlocks members stays held lower
  refine ⟨kept, ?_⟩
  -- The removal drops no block at the parent root.
  rw [removeBlocks_blocks] at kept
  have outside : child.parentRoot ∉ roots := fun mem => by simp [mem] at kept
  -- If the parent's own payload were the first invalid one, the child would leave too.
  have other : child.parentRoot ≠ first := by
    rintro rfl
    have dropped : root ∈ roots := by
      refine (members root).mpr ⟨by simp [Std.TreeMap.contains_eq_isSome_getElem?, known],
        (isAncestor_full_iff gloas).mpr ⟨parent, held, ?_⟩⟩
      rw [getAncestor_parent_of_slot_lt known held lower, full]
    change (s.removeBlocks roots).blocks[root]? = some child at stays
    simp [removeBlocks_blocks, dropped] at stays
  simp only [isPayloadVerified, Std.TreeMap.contains_eq_isSome_getElem?] at valid ⊢
  obtain ⟨_, present⟩ := Option.isSome_iff_exists.mp valid
  rw [Std.TreeMap.getElem?_filter', removeBlocks_payloads, ite_eq_right (by simpa using outside),
    present]
  simp [other]

/-- From Gloas, the removal on a payload keeps each known parent below its child. -/
theorem ParentsBelow.removeFullDescendants {gloas : .glamsterdam ≤ fork} {first : Root}
    {after : Store preset fork} (below : store.ParentsBelow)
    (removed : store.removeFullDescendants gloas first = .ok after) : after.ParentsBelow :=
  below.mono fun _ _ found => blocks_of_removeFullDescendants removed found

/-- The store after an invalid payload keeps linked bids. -/
theorem LinkedBids.onInvalidPayload {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork} (linked : store.LinkedBids)
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    after.LinkedBids :=
  -- Each root keeps its block or loses it.
  linked.mono fun root _ found => by
    rcases onInvalidPayload_blocks_blockStates invalidated root with ⟨same, -⟩ | ⟨gone, -⟩
    · exact same ▸ found
    · simp [gone] at found

/-- Before Gloas and without a boost, an invalid payload leaves the head of LMD-GHOST. -/
theorem Linked.getHead_eq_ghost_of_onInvalidPayload
    -- The configuration, the parent root of the orphan blocks, the block and the latest valid hash.
    {config : Config} {orphanParent : Root}
    {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    -- The store after the payload, the justified state, the viable nodes and the head.
    {after : Store preset fork} {state : BeaconState preset fork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The store is linked before the payload.
    (linked : store.Linked orphanParent)
    -- The store after the execution layer finds the payload of the block invalid is `after`.
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store after boosts no block.
    (noBoost : after.proposerBoostRoot = Vector.replicate 32 0)
    -- The justified checkpoint of the store after has the state `state`.
    (justifiedState : after.checkpointState after.justifiedCheckpoint = .ok state)
    -- The nodes from the justified block that lead to a viable leaf are `nodes`.
    (tree : after.getFilteredNodeTree config = .ok nodes)
    -- The head of the store after is `head`.
    (found : after.getHead config = .ok head) :
    -- The voters are the validators that count in the justified state, with their stakes.
    Models.ForkChoice.ghost (voters state) (balanceAt state)
      -- The view holds the viable nodes that stay, and a tie goes to the greater root.
      (view (linked.onInvalidPayload invalidated).parentsBelow nodes) rootValue
      -- The model starts at the justified block and gives the root of the head.
      (some after.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost _ before noBoost justifiedState tree found

/-- Before Gloas, an invalid payload leaves the head of LMD-GHOST with the boost. -/
theorem Linked.getHead_eq_ghost_withBoost_of_onInvalidPayload
    -- The configuration, the parent root of the orphan blocks, the block and the latest valid hash.
    {config : Config}
    {orphanParent : Root} {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    -- The store after the payload, the justified state, the viable nodes and the head.
    {after : Store preset fork} {state : BeaconState preset fork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The store is linked before the payload.
    (linked : store.Linked orphanParent)
    -- The store after the execution layer finds the payload of the block invalid is `after`.
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The justified checkpoint of the store after has the state `state`.
    (justifiedState : after.checkpointState after.justifiedCheckpoint = .ok state)
    -- The nodes from the justified block that lead to a viable leaf are `nodes`.
    (tree : after.getFilteredNodeTree config = .ok nodes)
    -- The head of the store after is `head`.
    (found : after.getHead config = .ok head) :
    -- The voters are the validators that count in the justified state, and one more for the boost.
    Models.ForkChoice.ghost (voters state).insertNone
      -- The stake of a validator is its balance, and the stake of the boost is its score.
      (Models.ForkChoice.boostStake (balanceAt state) (after.boostScore config))
      -- The view holds the viable nodes that stay, and the boost votes for the boosted block.
      ((view (linked.onInvalidPayload invalidated).parentsBelow nodes).withBoost after.boostedRoot)
      -- A tie goes to the greater root, and the model goes from the justified block to the head.
      rootValue (some after.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost_withBoost _ before justifiedState tree found

/-- A known block sits in the chain of a root only when that root is known. -/
theorem known_of_ancestor {first root : Root} {firstBlock : BeaconBlock preset fork}
    (lower : store.ParentsBelow) (firstFound : store.blocks[first]? = some firstBlock)
    (descends : (blockTree lower).Ancestor (some first) (some root)) :
    ∃ block, store.blocks[root]? = some block := by
  cases found : store.blocks[root]? with
  | some block => exact ⟨block, rfl⟩
  | none =>
    -- An unknown root sits at height 1, and a known block at its slot plus 2.
    have height := descends.height_le
    rw [blockTree_height_of firstFound] at height
    simp [blockTree, treeHeight, found] at height

/-- A block in the chain of the parent of a known block is in the chain of that block. -/
theorem ancestor_of_parent {x : Option Root} {root : Root} {block : BeaconBlock preset fork}
    (lower : store.ParentsBelow) (found : store.blocks[root]? = some block)
    (above : (blockTree lower).Ancestor x (some block.parentRoot)) :
    (blockTree lower).Ancestor x (some root) := by
  rw [← blockTree_parent_of (lower := lower) found] at above
  exact above.trans ⟨1, rfl⟩

/-- The walk stops at once when the hash names the block. -/
theorem firstInvalidBlock_of_named {hash : Hash32} {child root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (named : marksLatestValid hash block = true) :
    store.firstInvalidBlock hash child root = .ok (some child) := by
  rw [firstInvalidBlock]
  split
  · simp_all
  · rename_i b same
    rw [found, Option.some.injEq] at same
    subst same
    simp [named, pure, Except.pure]

/-- The walk ends when it reaches an unknown root. -/
theorem firstInvalidBlock_of_unknown {hash : Hash32} {child root : Root}
    (found : store.blocks[root]? = none) :
    store.firstInvalidBlock hash child root = .ok none := by
  rw [firstInvalidBlock]
  split
  · rfl
  · simp_all

/-- The walk ends at a block with an unknown parent that the hash does not name. -/
theorem firstInvalidBlock_of_orphan {hash : Hash32} {child root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (unnamed : marksLatestValid hash block = false)
    (parentFound : store.blocks[block.parentRoot]? = none) :
    store.firstInvalidBlock hash child root = .ok none := by
  rw [firstInvalidBlock]
  split
  · rfl
  · rename_i b same
    rw [found, Option.some.injEq] at same
    subst same
    simp only [unnamed, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · simp_all

/-- The walk moves to a known parent at a lower slot when the hash does not name the block. -/
theorem firstInvalidBlock_of_parent {hash : Hash32} {child root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (unnamed : marksLatestValid hash block = false)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (parentLower : parent.slot < block.slot) :
    store.firstInvalidBlock hash child root =
      store.firstInvalidBlock hash root block.parentRoot := by
  conv => lhs; rw [firstInvalidBlock]
  split
  · simp_all
  · rename_i b same
    rw [found, Option.some.injEq] at same
    subst same
    simp only [unnamed, Bool.false_eq_true, ↓reduceIte]
    split
    · simp_all
    · rename_i p same
      rw [parentFound, Option.some.injEq] at same
      subst same
      simp [parentLower]

/-- The walk fails at a known parent not at a lower slot when the hash does not name the block. -/
theorem firstInvalidBlock_of_not_lower {hash : Hash32} {child root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (unnamed : marksLatestValid hash block = false)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (notLower : ¬ parent.slot < block.slot) :
    store.firstInvalidBlock hash child root = .error (.parentSlotNotLower root) := by
  rw [firstInvalidBlock]
  split
  · simp_all
  · rename_i b same
    rw [found, Option.some.injEq] at same
    subst same
    simp only [unnamed, Bool.false_eq_true, ↓reduceIte]
    split
    · simp_all
    · rename_i p same
      rw [parentFound, Option.some.injEq] at same
      subst same
      simp only [notLower, ↓reduceDIte]
      rfl

/-- The walk leaves the store when the hash names no block of the chain.

That needs each known parent at a lower slot, or the walk can fail. -/
theorem firstInvalidBlock_of_absent {hash : Hash32} {child root : Root}
    (lower : store.ParentsBelow)
    (absent : ∀ x block, store.blocks[x]? = some block →
      (blockTree lower).Ancestor (some x) (some root) → marksLatestValid hash block = false) :
    store.firstInvalidBlock hash child root = .ok none := by
  induction child, root using firstInvalidBlock.induct (store := store)
    (latestValidHash := hash) with
  | case1 child root found => exact firstInvalidBlock_of_unknown found
  | case2 child root block found named =>
    have := absent root block found (.refl _)
    simp_all
  | case3 child root block found unnamed parentFound =>
    exact firstInvalidBlock_of_orphan found (by simpa using unnamed) parentFound
  | case4 child root block found unnamed parent parentFound parentLower ih =>
    rw [firstInvalidBlock_of_parent found (by simpa using unnamed) parentFound parentLower]
    exact ih fun x known stored above =>
      absent x known stored (ancestor_of_parent lower found above)
  | case5 child root block found unnamed parent parentFound notLower =>
    exact absurd (lower root block parent found parentFound) notLower

/-- The walk finds the child on the chain of the nearest block that the hash names. -/
theorem firstInvalidBlock_of_chain
    -- The latest valid hash, the child and the root where the walk starts, and a root `first`.
    {hash : Hash32} {child root first : Root}
    -- The blocks of `first` and of its parent.
    {firstBlock namedBlock : BeaconBlock preset fork}
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow)
    -- The block of `first` is known.
    (firstFound : store.blocks[first]? = some firstBlock)
    -- The parent of that block is known.
    (namedFound : store.blocks[firstBlock.parentRoot]? = some namedBlock)
    -- The hash names the payload of that parent as the latest valid one.
    (names : marksLatestValid hash namedBlock = true)
    -- The root `first` is the root where the walk starts, or one of its ancestors.
    (descends : (blockTree lower).Ancestor (some first) (some root))
    -- The hash names no known block on the chain from `first` up to the root where the walk starts.
    (between : ∀ x block, store.blocks[x]? = some block →
      (blockTree lower).Ancestor (some first) (some x) →
      (blockTree lower).Ancestor (some x) (some root) → marksLatestValid hash block = false) :
    -- The walk finds `first` as the first invalid block.
    store.firstInvalidBlock hash child root = .ok (some first) := by
  induction child, root using firstInvalidBlock.induct (store := store)
    (latestValidHash := hash) with
  | case1 child root rootFound =>
    -- The chain of an unknown root holds no known block.
    obtain ⟨_, known⟩ := known_of_ancestor lower firstFound descends
    simp_all
  | case2 child root block rootFound named =>
    have := between root block rootFound descends (.refl _)
    simp_all
  | case3 child root block rootFound unnamed parentFound =>
    rcases descends.eq_or_parent with same | above
    · -- The first block has a known parent, so it is not this block.
      rw [Option.some.injEq] at same
      subst same
      rw [rootFound, Option.some.injEq] at firstFound
      subst firstFound
      simp_all
    · -- The chain of an unknown parent holds no known block.
      rw [blockTree_parent_of rootFound] at above
      obtain ⟨_, known⟩ := known_of_ancestor lower firstFound above
      simp_all
  | case4 child root block rootFound unnamed parent parentFound parentLower ih =>
    rw [firstInvalidBlock_of_parent rootFound (by simpa using unnamed) parentFound parentLower]
    rcases descends.eq_or_parent with same | above
    · -- The walk has reached the first block, and the next step reaches the named block.
      rw [Option.some.injEq] at same
      subst same
      rw [rootFound, Option.some.injEq] at firstFound
      subst firstFound
      exact firstInvalidBlock_of_named namedFound names
    · rw [blockTree_parent_of rootFound] at above
      exact ih above fun x known stored below onChain =>
        between x known stored below (ancestor_of_parent lower rootFound onChain)
  | case5 child root block rootFound unnamed parent parentFound notLower =>
    exact absurd (lower root block parent rootFound parentFound) notLower

/-- The walk from Gloas finds nothing when no block of its chain builds on the hash.

The chain starts at the block of the walk, which the store holds, and follows its known parents.

That needs each known parent at a lower slot, or the walk can fail. -/
theorem firstInvalidPayload_of_absent {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate root : Root} {child : BeaconBlock preset fork} (lower : store.ParentsBelow)
    (found : store.blocks[root]? = some child)
    (absent : ∀ x block, store.blocks[x]? = some block →
      (blockTree lower).Ancestor (some x) (some root) →
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash) :
    store.firstInvalidPayload gloas hash candidate child = .ok none := by
  induction candidate, child using firstInvalidPayload.induct (store := store) (gloas := gloas)
    (latestValidHash := hash) generalizing root with
  | case1 candidate child named => exact absurd named (absent root child found (.refl _))
  | case2 candidate child unnamed parentFound =>
    exact firstInvalidPayload_of_orphan unnamed parentFound
  | case3 candidate child unnamed parent parentFound parentLower full ih =>
    rw [firstInvalidPayload_of_full unnamed parentFound parentLower full]
    exact ih parentFound fun x block stored above =>
      absent x block stored (ancestor_of_parent lower found above)
  | case4 candidate child unnamed parent parentFound parentLower empty ih =>
    rw [firstInvalidPayload_of_empty unnamed parentFound parentLower empty]
    exact ih parentFound fun x block stored above =>
      absent x block stored (ancestor_of_parent lower found above)
  | case5 candidate child unnamed parent parentFound notLower =>
    exact absurd (lower root child parent found parentFound) notLower

/-- The Gloas walk keeps its candidate when its chain builds on no payload newer than the hash. -/
theorem firstInvalidPayload_of_chain_empty
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate root named : Root} {child namedBlock : BeaconBlock preset fork}
    -- Each known parent must be at a lower slot.
    (lower : store.ParentsBelow)
    -- The walk starts at a block that the store holds.
    (found : store.blocks[root]? = some child)
    -- The store holds the named block at the root `named`.
    (namedFound : store.blocks[named]? = some namedBlock)
    -- The named block builds on the hash.
    (names : (namedBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash)
    -- The start of the walk is the named block or descends from it.
    (descends : (blockTree lower).Ancestor (some named) (some root))
    -- It is the nearest block of the chain that builds on the hash.
    (between : ∀ x block, store.blocks[x]? = some block →
      (blockTree lower).Ancestor (some named) (some x) →
      (blockTree lower).Ancestor (some x) (some root) → x ≠ named →
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    -- No block that descends from the named block, up to the start, builds on its parent's payload.
    (empty : ∀ x block parent, store.blocks[x]? = some block →
      store.blocks[block.parentRoot]? = some parent →
      (blockTree lower).Ancestor (some named) (some block.parentRoot) →
      (blockTree lower).Ancestor (some x) (some root) → parentPayloadStatus block parent ≠ .full) :
    -- The walk returns its candidate.
    store.firstInvalidPayload gloas hash candidate child = .ok (some candidate) := by
  induction candidate, child using firstInvalidPayload.induct (store := store) (gloas := gloas)
    (latestValidHash := hash) generalizing root with
  | case1 candidate child named => exact firstInvalidPayload_of_named named
  | case2 candidate child unnamed parentFound =>
    rcases descends.eq_or_parent with same | above
    · -- The named block builds on the hash, so the walk does not start there.
      rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at namedFound
      subst namedFound
      exact absurd names unnamed
    · -- The chain of an unknown parent holds no known block.
      rw [blockTree_parent_of found] at above
      obtain ⟨_, known⟩ := known_of_ancestor lower namedFound above
      simp_all
  | case3 candidate child unnamed parent parentFound parentLower full ih =>
    rcases descends.eq_or_parent with same | above
    · rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at namedFound
      subst namedFound
      exact absurd names unnamed
    · rw [blockTree_parent_of found] at above
      exact absurd full (empty root child parent found parentFound above (.refl _))
  | case4 candidate child unnamed parent parentFound parentLower notFull ih =>
    rw [firstInvalidPayload_of_empty unnamed parentFound parentLower notFull]
    rcases descends.eq_or_parent with same | above
    · rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at namedFound
      subst namedFound
      exact absurd names unnamed
    · rw [blockTree_parent_of found] at above
      exact ih parentFound above
        (fun x block stored below onChain =>
          between x block stored below (ancestor_of_parent lower found onChain))
        (fun x block grand stored grandFound below onChain =>
          empty x block grand stored grandFound below (ancestor_of_parent lower found onChain))
  | case5 candidate child unnamed parent parentFound notLower =>
    exact absurd (lower root child parent found parentFound) notLower

/-- The Gloas walk finds the chain's block with the earliest payload newer than the hash. -/
theorem firstInvalidPayload_of_chain_full
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {hash : Hash32}
    {candidate root named first link : Root}
    {child namedBlock firstBlock linkBlock : BeaconBlock preset fork}
    -- Each known parent must be at a lower slot.
    (lower : store.ParentsBelow)
    -- The walk starts at a block that the store holds.
    (found : store.blocks[root]? = some child)
    -- The store holds the named block at the root `named`.
    (namedFound : store.blocks[named]? = some namedBlock)
    -- The named block builds on the hash.
    (names : (namedBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash)
    -- It is the nearest block of the chain that builds on the hash.
    (between : ∀ x block, store.blocks[x]? = some block →
      (blockTree lower).Ancestor (some named) (some x) →
      (blockTree lower).Ancestor (some x) (some root) → x ≠ named →
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠ hash)
    -- The store holds the found block at the root `first`.
    (firstFound : store.blocks[first]? = some firstBlock)
    -- The found block is the named block or descends from it.
    (reaches : (blockTree lower).Ancestor (some named) (some first))
    -- The store holds a block at the root `link`.
    (linkFound : store.blocks[link]? = some linkBlock)
    -- The parent of that block is the found block.
    (linked : linkBlock.parentRoot = first)
    -- The start of the walk is that block or descends from it.
    (descends : (blockTree lower).Ancestor (some link) (some root))
    -- The child of the found block on the chain builds on its payload.
    (full : parentPayloadStatus linkBlock firstBlock = .full)
    -- From the named block up to the found block, no descendant builds on its parent's payload.
    (emptyAbove : ∀ x block parent, store.blocks[x]? = some block →
      store.blocks[block.parentRoot]? = some parent →
      (blockTree lower).Ancestor (some named) (some block.parentRoot) →
      (blockTree lower).Ancestor (some x) (some first) → parentPayloadStatus block parent ≠ .full) :
    -- The walk returns the found block, whose payload is the first after the latest valid one.
    store.firstInvalidPayload gloas hash candidate child = .ok (some first) := by
  -- The named block is an ancestor of the parent of the link, so never the link or a descendant.
  have below : ∀ {x : Root}, (blockTree lower).Ancestor (some link) (some x) → x ≠ named := by
    rintro x onChain rfl
    have step : (blockTree lower).IsChild (some link) (some first) :=
      blockTree_isChild_iff.mpr ⟨linkBlock, linkFound, linked⟩
    have := step.height_lt
    have := reaches.height_le
    have := onChain.height_le
    omega
  induction candidate, child using firstInvalidPayload.induct (store := store) (gloas := gloas)
    (latestValidHash := hash) generalizing root with
  | case1 candidate child named =>
    exact absurd named (between root child found
      (reaches.trans ((blockTree_isChild_iff.mpr ⟨linkBlock, linkFound, linked⟩).ancestor.trans
        descends)) (.refl _) (below descends))
  | case2 candidate child unnamed parentFound =>
    rcases descends.eq_or_parent with same | above
    · -- The link has a known parent, so it is not this block.
      rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at linkFound
      subst linkFound
      simp_all
    · -- The chain of an unknown parent holds no known block.
      rw [blockTree_parent_of found] at above
      obtain ⟨_, known⟩ := known_of_ancestor lower linkFound above
      simp_all
  | case3 candidate child unnamed parent parentFound parentLower full ih =>
    rw [firstInvalidPayload_of_full unnamed parentFound parentLower full]
    rcases descends.eq_or_parent with same | above
    · -- The walk is at the link, so the candidate becomes the parent of the link.
      rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at linkFound
      subst linkFound
      subst linked
      rw [firstFound, Option.some.injEq] at parentFound
      subst parentFound
      exact firstInvalidPayload_of_chain_empty lower firstFound namedFound names reaches
        (fun x block stored above onChain =>
          between x block stored above (ancestor_of_parent lower found onChain))
        emptyAbove
    · rw [blockTree_parent_of found] at above
      exact ih parentFound
        (fun x block stored above onChain =>
          between x block stored above (ancestor_of_parent lower found onChain))
        above
  | case4 candidate child unnamed parent parentFound parentLower notFull ih =>
    rw [firstInvalidPayload_of_empty unnamed parentFound parentLower notFull]
    rcases descends.eq_or_parent with same | above
    · -- The link builds on the payload of its parent.
      rw [Option.some.injEq] at same
      subst same
      rw [found, Option.some.injEq] at linkFound
      subst linkFound
      subst linked
      rw [firstFound, Option.some.injEq] at parentFound
      subst parentFound
      exact absurd full notFull
    · rw [blockTree_parent_of found] at above
      exact ih parentFound
        (fun x block stored above onChain =>
          between x block stored above (ancestor_of_parent lower found onChain))
        above
  | case5 candidate child unnamed parent parentFound notLower =>
    exact absurd (lower root child parent found parentFound) notLower

/-- A removal from an unknown root changes nothing. -/
theorem removeDescendants_of_unknown {first : Root} (unknown : store.blocks[first]? = none) :
    store.removeDescendants first = .ok store := by
  have absent : store.blocks.contains first = false := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, unknown]
    rfl
  simp [removeDescendants, absent, pure, Except.pure]

/-- Before Gloas and without a hash, the first invalid block is the block itself. -/
theorem onInvalidPayload_of_none {block : BeaconBlock preset fork} {root : Root}
    (before : fork < .glamsterdam) (rooted : SszType.hashTreeRoot block = .ok root) :
    store.onInvalidPayload block none = store.removeDescendants root := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [onInvalidPayload, later, rooted, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- Before Gloas, when the hash names the block itself, no block is invalid. -/
theorem onInvalidPayload_of_self {hash : Hash32} {block : BeaconBlock preset fork} {root : Root}
    (before : fork < .glamsterdam) (rooted : SszType.hashTreeRoot block = .ok root)
    (named : marksLatestValid hash block = true) :
    store.onInvalidPayload block (some hash) = .ok store := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp [onInvalidPayload, later, rooted, named, bind, Except.bind, Except.mapError, pure,
    Except.pure]

/-- Before Gloas, when the hash does not name the block, the walk from its parent decides. -/
theorem onInvalidPayload_of_unnamed {hash : Hash32} {block : BeaconBlock preset fork} {root : Root}
    (before : fork < .glamsterdam) (rooted : SszType.hashTreeRoot block = .ok root)
    (unnamed : marksLatestValid hash block = false) :
    store.onInvalidPayload block (some hash) = (do
      let found ← store.firstInvalidBlock hash root block.parentRoot
      store.removeDescendants (found.getD root)) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases walk : store.firstInvalidBlock hash root block.parentRoot <;>
    simp [onInvalidPayload, later, rooted, unnamed, walk, bind, Except.bind, Except.mapError, pure,
      Except.pure]

/-- Before Gloas, the block is the first invalid one when the hash names no block of its chain. -/
theorem onInvalidPayload_of_absent
    -- The latest valid hash, the block and its root.
    {hash : Hash32} {block : BeaconBlock preset fork} {root : Root}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Each known parent sits at a lower slot than its child, or the walk can fail.
    (lower : store.ParentsBelow)
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot block = .ok root)
    -- The hash does not name the payload of the block itself.
    (unnamed : marksLatestValid hash block = false)
    -- The hash names no known block among the parent of the block and its ancestors.
    (absent : ∀ x found, store.blocks[x]? = some found →
      (blockTree lower).Ancestor (some x) (some block.parentRoot) →
        marksLatestValid hash found = false) :
    -- The store drops the block and every known block that descends from it.
    store.onInvalidPayload block (some hash) = store.removeDescendants root := by
  rw [onInvalidPayload_of_unnamed before rooted unnamed, firstInvalidBlock_of_absent lower absent]
  rfl

/-- Before Gloas, the block is the first invalid one if the hash names its parent but not it. -/
theorem onInvalidPayload_of_parent {hash : Hash32} {block parent : BeaconBlock preset fork}
    {root : Root} (before : fork < .glamsterdam) (rooted : SszType.hashTreeRoot block = .ok root)
    (unnamed : marksLatestValid hash block = false)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (names : marksLatestValid hash parent = true) :
    store.onInvalidPayload block (some hash) = store.removeDescendants root := by
  rw [onInvalidPayload_of_unnamed before rooted unnamed,
    firstInvalidBlock_of_named parentFound names]
  rfl

/-- Before Gloas, if the hash names an older block, its child on the chain is first invalid. -/
theorem onInvalidPayload_of_chain
    -- The latest valid hash, the block, the block of `first` and its parent.
    {hash : Hash32}
    {block firstBlock namedBlock : BeaconBlock preset fork}
    -- The root of the block and a root `first`.
    {root first : Root}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Each known parent sits at a lower slot than its child.
    (lower : store.ParentsBelow)
    -- The block has the root `root`.
    (rooted : SszType.hashTreeRoot block = .ok root)
    -- The hash does not name the payload of the block itself.
    (unnamed : marksLatestValid hash block = false)
    -- The block of `first` is known.
    (firstFound : store.blocks[first]? = some firstBlock)
    -- The parent of that block is known.
    (namedFound : store.blocks[firstBlock.parentRoot]? = some namedBlock)
    -- The hash names the payload of that parent as the latest valid one.
    (names : marksLatestValid hash namedBlock = true)
    -- The root `first` is the parent of the block, or one of its ancestors.
    (descends : (blockTree lower).Ancestor (some first) (some block.parentRoot))
    -- The hash names no known block on the chain from `first` up to the parent of the block.
    (between : ∀ x found, store.blocks[x]? = some found →
      (blockTree lower).Ancestor (some first) (some x) →
      (blockTree lower).Ancestor (some x) (some block.parentRoot) →
      marksLatestValid hash found = false) :
    -- The store drops the block of `first` and every known block that descends from it.
    store.onInvalidPayload block (some hash) = store.removeDescendants first := by
  rw [onInvalidPayload_of_unnamed before rooted unnamed,
    firstInvalidBlock_of_chain lower firstFound namedFound names descends between]
  rfl

end Store

end EthLib.Consensus
