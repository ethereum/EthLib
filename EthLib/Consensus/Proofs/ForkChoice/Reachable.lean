module

public import EthLib.Consensus.Proofs.ForkChoice.Ghost
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.PayloadGhost
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.Proofs.Transition.BlockRoots
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the stores that the handlers reach

A store is reachable when the handlers build it from an anchor.

In a reachable store, each known parent sits at an earlier slot than its child.

All the states of a reachable store have one genesis time, and each keeps the bid of its block.

From Gloas each block of a reachable store builds on a hash of the bid of its parent.

Its head is the head of LMD-GHOST with the boost, before Gloas and over payload nodes from Gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Models.ForkChoice

variable {preset : Preset} {fork : Fork}

/-- A lookup in a map of roots after an insertion. -/
theorem getElem?_insert_root {α : Type} {m : Std.TreeMap Root α} {k a : Root} {v : α} :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]

namespace Store

/-- The known blocks and their states, as the handlers keep them.

Each state belongs to a known block, at or after the slot of that block.

A known block with an unknown parent has a given parent root, that of the anchor.

Each known parent sits at an earlier slot than its child. -/
structure Linked (store : Store preset fork) (orphanParent : Root) : Prop where
  stateAfter : ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state →
      ∃ block, store.blocks[root]? = some block ∧ block.slot ≤ state.slot
  orphan : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent
  parentsBelow : store.ParentsBelow

variable {store after : Store preset fork} {orphanParent : Root}

theorem Linked.of_maps (linked : store.Linked orphanParent) (blocks : after.blocks = store.blocks)
    (states : after.blockStates = store.blockStates) : after.Linked orphanParent := by
  obtain ⟨stateAfter, orphan, parentsBelow⟩ := linked
  refine ⟨?_, ?_, ?_⟩ <;> unfold ParentsBelow at * <;> rw [blocks] <;> try rw [states]
  all_goals assumption

/-- A new block with its state keeps the links of the known blocks and their states. -/
theorem Linked.insert {root : Root} {block : BeaconBlock preset fork}
    -- The state of the parent and the state of the new block.
    {pre state : BeaconState preset fork}
    -- The store keeps the links, with the given parent root.
    (linked : store.Linked orphanParent)
    -- The store holds no block at the root.
    (new : store.blocks[root]? = none)
    -- The root differs from the given parent root.
    (notOrphanParent : root ≠ orphanParent)
    -- The store holds the state `pre` for the parent root of the block.
    (parentState : store.blockStates[block.parentRoot]? = some pre)
    -- That state sits at an earlier slot than the block.
    (earlier : pre.slot < block.slot)
    -- The state of the block sits at its slot.
    (atSlot : state.slot = block.slot)
    -- The blocks of `after` add the block at the root.
    (blocks : after.blocks = store.blocks.insert root block)
    -- The states of `after` add the state of the block at the root.
    (states : after.blockStates = store.blockStates.insert root state) :
    -- The store `after` keeps the links, with the same parent root.
    after.Linked orphanParent := by
  obtain ⟨parent, parentFound, parentLe⟩ := linked.stateAfter _ _ parentState
  have parentNe : block.parentRoot ≠ root := fun same => by
    rw [same, new] at parentFound
    cases parentFound
  refine ⟨fun r s found => ?_, fun r b found unknown => ?_, fun r b p found parentOf => ?_⟩
  · rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      exact ⟨block, rfl, found ▸ atSlot ▸ UInt64.le_refl _⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact linked.stateAfter r s found
  · rw [blocks, getElem?_insert_root] at found unknown
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp only [Ne.symm parentNe, ↓reduceIte, parentFound] at unknown
      cases unknown
    · simp only [same, ↓reduceIte] at found
      by_cases hits : root = b.parentRoot
      · simp [hits] at unknown
      · simp only [hits, ↓reduceIte] at unknown
        exact linked.orphan r b found unknown
  · rw [blocks, getElem?_insert_root] at found parentOf
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp only [Ne.symm parentNe, ↓reduceIte, parentFound, Option.some.injEq] at parentOf
      subst parentOf
      exact UInt64.lt_of_le_of_lt parentLe earlier
    · simp only [same, ↓reduceIte] at found
      by_cases hits : root = b.parentRoot
      · have orphaned := linked.orphan r b found (hits ▸ new)
        exact absurd (hits.trans orphaned) notOrphanParent
      · simp only [hits, ↓reduceIte] at parentOf
        exact linked.parentsBelow r b p found parentOf

/-- The anchor store is linked, unless the anchor block names its own root as its parent.

That needs the anchor block at or before the slot of the anchor state. -/
theorem linked_getForkchoiceStore {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    store.Linked anchorBlock.parentRoot ∨ store.blocks.contains anchorBlock.parentRoot := by
  obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
  by_cases self : anchorRoot = anchorBlock.parentRoot
  · right
    rw [blocks, ← self]
    simp
  left
  -- The only known block is the anchor, and its parent is unknown.
  have only : ∀ r b, store.blocks[r]? = some b → r = anchorRoot ∧ b = anchorBlock := by
    intro r b found
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      exact ⟨same.symm, found.symm⟩
    · simp [same] at found
  have unknown : store.blocks[anchorBlock.parentRoot]? = none := by
    rw [blocks, getElem?_insert_root]
    simp [self]
  refine ⟨fun r s found => ?_, fun r b found _ => ?_, fun r b p found parentOf => ?_⟩
  · rw [states, getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      refine ⟨anchorBlock, ?_, found ▸ anchorSlot⟩
      rw [blocks, getElem?_insert_root]
      simp [same]
    · simp [same] at found
  · rw [(only r b found).2]
  · rw [(only r b found).2, unknown] at parentOf
    cases parentOf

/-- A block leaves the store as it was, or enters it at its root with the state after it. -/
theorem onBlock_same_or_insert {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- Either the store stays as it was.
    after = store ∨
      -- Or the block has the root `blockRoot`.
      ∃ blockRoot, SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      -- The store held no block at that root.
      store.blocks[blockRoot]? = none ∧
      -- The blocks of `after` add the block at that root.
      after.blocks = store.blocks.insert blockRoot signed.message ∧
      -- The store held a state `pre` for the parent root of the block.
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        -- The transition of the block from `pre`, checking signature and state root, gives `state`.
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        -- The states of `after` add that state at that root.
        after.blockStates = store.blockStates.insert blockRoot state := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, root, known, -, ⟨run⟩⟩
  · exact .inl rfl
  obtain ⟨pre, found, transition⟩ := run.parentState
  exact .inr ⟨blockRoot, root, Std.TreeMap.getElem?_eq_none_of_contains_eq_false
    (Bool.eq_false_iff.mpr known), run.blocks, pre, run.state, found, transition, run.blockStates⟩

/-- A block keeps every block of the store. -/
theorem onBlock_blocks_of_found {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    {block : BeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after)
    (found : store.blocks[root]? = some block) :
    after.blocks[root]? = some block := by
  rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, fresh, blocks, -⟩
  · rw [same]
    exact found
  · rw [blocks, getElem?_insert_root]
    split
    · rename_i same
      subst same
      rw [fresh] at found
      cases found
    · exact found

/-- A successful block handler preserves the state at every known block root. -/
theorem onBlock_blockStates_of_found
    -- The inputs to the handler and a block that the store already holds.
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {root : Root} {block : BeaconBlock preset fork}
    -- The handler accepts the signed block.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The store already held a block at this root.
    (known : store.blocks[root]? = some block) :
    -- Its state stays in place.
    after.blockStates[root]? = store.blockStates[root]? := by
  rcases onBlock_same_or_insert added with rfl | ⟨q, -, fresh, _, _, _, _, _, states⟩
  · rfl
  have different : q ≠ root := by
    rintro rfl
    rw [known] at fresh
    cases fresh
  rw [states, getElem?_insert_root, ite_eq_right different]

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- Each known block of a reachable store has its own root as its key. -/
theorem Reachable.root (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    SszType.hashTreeRoot block = .ok root := by
  refine (ReachableRules.of_maps (P := fun s : Store preset fork => ∀ {root : Root}
    {block : BeaconBlock preset fork}, s.blocks[root]? = some block →
      SszType.hashTreeRoot block = .ok root) ?_ ?_ ?_).reachable reachable found
  · intro _ made root block found
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      rw [← found, ← same, hashed]
    · simp [same] at found
  · intro before _ _ _ signed _ _ holds added root block found
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, -⟩
    · exact holds (same ▸ found)
    rw [blocks, getElem?_insert_root] at found
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      rw [← found, ← same, hashed]
    · simp only [same, ↓reduceIte] at found
      exact holds found
  · exact fun holds blocks _ _ _ found => holds (blocks ▸ found)

/-- A reachable store keeps a state only for a known block. -/
theorem Reachable.known_of_blockState
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    ∃ block, store.blocks[root]? = some block := by
  refine (ReachableRules.of_maps (P := fun s : Store preset fork => ∀ {root : Root}
    {state : BeaconState preset fork}, s.blockStates[root]? = some state →
      ∃ block, s.blocks[root]? = some block) ?_ ?_ ?_).reachable reachable found
  · intro _ made root state found
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte]
      exact ⟨_, rfl⟩
    · simp [same] at found
  · intro _ _ _ _ _ _ _ ih added root state found
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, blocks, -, state', -, -, states⟩
    · subst same
      exact ih found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte]
      exact ⟨_, rfl⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact ih found
  · exact fun ih blocks states _ _ found => blocks ▸ ih (states ▸ found)

/-- In a reachable store, a known block whose parent is unknown has the parent root of the anchor.

Each block that a handler adds has a parent with a state, so a known one.

It is the orphan fact of a linked store, with no condition on the slot of the anchor. -/
theorem Reachable.parentRoot_of_unknown_parent
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (unknown : store.blocks[block.parentRoot]? = none) :
    block.parentRoot = anchorBlock.parentRoot := by
  refine (ReachableRules.of_maps (P := fun s : Store preset fork => ∀ {root : Root}
    {block : BeaconBlock preset fork}, s.blocks[root]? = some block →
      s.blocks[block.parentRoot]? = none → block.parentRoot = anchorBlock.parentRoot) ?_ ?_ ?_
    ).reachable reachable found unknown
  · intro _ made root block found _
    -- The only block is the anchor.
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      rw [found]
    · simp [same] at found
  · intro _ _ _ _ signed _ earlier holds added root block found unknown
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, new, blocks, pre, state, parentState, -, -⟩
    · subst same
      exact holds found unknown
    rw [blocks, getElem?_insert_root] at found unknown
    by_cases isNew : blockRoot = root
    · -- The new block's parent has a state, so the store already knew it.
      simp only [isNew, ↓reduceIte, Option.some.injEq] at found
      subst found
      obtain ⟨parent, parentKnown⟩ := earlier.known_of_blockState parentState
      split at unknown
      · cases unknown
      · rw [parentKnown] at unknown
        cases unknown
    · simp only [isNew, ↓reduceIte] at found
      split at unknown
      · cases unknown
      · exact holds found unknown
  · exact fun holds blocks _ _ _ found unknown => holds (blocks ▸ found) (blocks ▸ unknown)

/-- A reachable store keeps no state at a root without a known block. -/
theorem Reachable.blockState_eq_none
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    (unknown : store.blocks[root]? = none) : store.blockStates[root]? = none := by
  by_contra kept
  obtain ⟨state, found⟩ := Option.ne_none_iff_exists'.mp kept
  obtain ⟨block, known⟩ := reachable.known_of_blockState found
  rw [unknown] at known
  cases known

/-- A reachable store is linked under the parent root of the anchor, unless it knows that root.

That needs the anchor block at or before the slot of the anchor state. -/
theorem Reachable.linked (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    store.Linked anchorBlock.parentRoot ∨ store.blocks.contains anchorBlock.parentRoot := by
  refine (ReachableRules.of_maps (P := fun s : Store preset fork =>
    s.Linked anchorBlock.parentRoot ∨ s.blocks.contains anchorBlock.parentRoot)
    (fun made => linked_getForkchoiceStore made anchorSlot) ?_
    fun holds blocks states => holds.imp (·.of_maps blocks states) (blocks ▸ ·)).reachable reachable
  intro before after _ _ signed _ _ holds added
  rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, new, blocks, inserted⟩
  · exact same ▸ holds
  obtain ⟨pre, state, parentState, transition, states⟩ := inserted
  have contains : ∀ root, before.blocks.contains root → after.blocks.contains root := by
    intro root known
    rw [blocks, Std.TreeMap.contains_insert]
    exact Bool.or_eq_true_iff.mpr (.inr known)
  rcases holds with linked | known
  · by_cases hits : blockRoot = anchorBlock.parentRoot
    · right
      rw [blocks, ← hits]
      simp
    · obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
      exact .inl (linked.insert new hits parentState earlier atSlot blocks states)
  · exact .inr (contains _ known)

/-- A reachable store is linked under the parent root of the anchor, when it knows no such block.

That needs the anchor block at or before the slot of the anchor state. -/
theorem Reachable.linked_of_unknown (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) :
    store.Linked anchorBlock.parentRoot := by
  rcases reachable.linked anchorSlot with linked | known
  · exact linked
  · rw [Std.TreeMap.contains_eq_isSome_getElem?, unknown] at known
    cases known

/-- In a reachable store, each known parent sits at an earlier slot than its child. -/
theorem Reachable.parentsBelow
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block must sit at or before the slot of the anchor state.
    (anchorSlot :
      -- The anchor block is at or before its state's slot, as after any valid block.
      anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor must name no known block.
    (unknown :
      -- No known block is at that root, which would otherwise hash to the anchor's parent root.
      store.blocks[anchorBlock.parentRoot]? = none) :
    -- Then each known parent sits at a lower slot than its child.
    store.ParentsBelow :=
  (reachable.linked_of_unknown anchorSlot unknown).parentsBelow

/-- All the states that the store keeps have one genesis time. -/
def OneGenesisTime (store : Store preset fork) : Prop :=
  ∀ {root other : Root} {state otherState : BeaconState preset fork},
    store.blockStates[root]? = some state → store.blockStates[other]? = some otherState →
      state.genesisTime = otherState.genesisTime

/-- Each state that the store keeps has a block at its root.

From Gloas the latest bid of the state has the block hash of the bid of that block.

Otherwise the latest block hash of the state is the block hash of its latest bid. -/
def StatesKeepBids (store : Store preset fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork}, store.blockStates[root]? = some state →
    ∃ block, store.blocks[root]? = some block ∧ ∀ gloas : .glamsterdam ≤ fork,
      (state.latestExecutionPayloadBid gloas).blockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash

/-- A store with the same states keeps one genesis time. -/
private theorem OneGenesisTime.of_states (one : store.OneGenesisTime)
    (states : after.blockStates = store.blockStates) : after.OneGenesisTime :=
  fun found otherFound => one (states ▸ found) (states ▸ otherFound)

/-- A store with the same blocks and states keeps the bids of its states. -/
private theorem StatesKeepBids.of_maps (bids : store.StatesKeepBids)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    after.StatesKeepBids :=
  fun found => blocks ▸ bids (states ▸ found)

/-- All the states of a reachable store have one genesis time.

The anchor store keeps one state, and the transition of a block keeps the genesis time. -/
theorem Reachable.oneGenesisTime (reachable : Reachable config anchorState anchorBlock store) :
    store.OneGenesisTime := by
  refine (ReachableRules.of_maps (P := OneGenesisTime) ?_ ?_
    fun holds _ states => holds.of_states states).reachable reachable
  · intro st made
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps made
    -- The only state is the anchor state.
    have only : ∀ {r : Root} {s : BeaconState preset fork}, st.blockStates[r]? = some s →
        s = anchorState := by
      intro r s found
      rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found.symm
      · simp [same] at found
    intro _ _ _ _ found otherFound
    rw [only found, only otherFound]
  · intro before after _ _ signed _ _ holds added
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, -, pre, state, parentState, transition, states⟩
    · exact same ▸ holds
    -- Each state after the block has the genesis time of the parent state.
    have sameGenesis : ∀ {r : Root} {kept : BeaconState preset fork},
        after.blockStates[r]? = some kept → kept.genesisTime = pre.genesisTime := by
      intro r kept found
      rw [states, getElem?_insert_root] at found
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found ▸ stateTransition_genesisTime transition
      · simp only [same, ↓reduceIte] at found
        exact holds found parentState
    intro _ _ _ _ found otherFound
    exact (sameGenesis found).trans (sameGenesis otherFound).symm

/-- Each state of a reachable store has a block at its root. -/
theorem Reachable.statesKeepBids
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor state must meet the same condition with the anchor block.
    (anchorBid :
      -- It holds from Gloas; a default genesis block meets the first case if its bid hash is zero.
      ∀ gloas : .glamsterdam ≤ fork,
      -- From Gloas its latest bid has the block hash of the bid of the anchor block.
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      -- Or its latest block hash is that of its latest bid, as from the upgrade, with any anchor.
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash) :
    -- Then each kept state has a block at its root, and meets the same condition with it.
    store.StatesKeepBids := by
  refine (ReachableRules.of_maps (P := StatesKeepBids) ?_ ?_
    fun holds blocks states => holds.of_maps blocks states).reachable reachable
  · intro _ made r s found
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      exact ⟨anchorBlock, rfl, found ▸ anchorBid⟩
    · simp [same] at found
  · intro _ _ _ _ signed _ _ holds added r kept found
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, blocks, pre, state, -, transition, states⟩
    · exact (same ▸ holds) found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : blockRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      obtain ⟨run, rfl⟩ := stateTransition_steps transition
      -- A block leaves its own bid as the latest bid of the state after it.
      exact ⟨_, rfl, fun gloas =>
        .inl (found ▸
          congrArg (·.blockHash)
            (latestExecutionPayloadBid_processBlock gloas run.block.processedOk))⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact holds found

/-- From Gloas, each state that the store keeps names hashes of the bid of the block at its root.

Its latest block hash, and the block hash of its latest bid, are each a hash of that bid.

The two hashes are its block hash and its parent block hash. -/
def StatesKeepBidHashes (store : Store preset fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork}, store.blockStates[root]? = some state →
    ∃ block, store.blocks[root]? = some block ∧ ∀ gloas : .glamsterdam ≤ fork,
      (state.latestBlockHash gloas =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        state.latestBlockHash gloas =
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      ((state.latestExecutionPayloadBid gloas).blockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (state.latestExecutionPayloadBid gloas).blockHash =
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash)

/-- From Gloas, each known block with a known parent builds on a hash of the parent's bid.

Its bid's parent block hash is the block hash of the parent's bid, or that bid's parent block hash.
-/
def LinkedBids (store : Store preset fork) : Prop :=
  ∀ (root : Root) (block parent : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = some parent → ∀ gloas : .glamsterdam ≤ fork,
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash

/-- A store with the same blocks and states keeps the hashes of the bids of its states. -/
theorem StatesKeepBidHashes.of_maps (hashes : store.StatesKeepBidHashes)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    after.StatesKeepBidHashes :=
  fun found => blocks ▸ hashes (states ▸ found)

/-- A store whose known blocks all appear, unchanged, in a store with linked bids has them too.

Linked bids read only known blocks and their known parents. -/
theorem LinkedBids.mono (linked : store.LinkedBids)
    (kept : ∀ (root : Root) (block : BeaconBlock preset fork), after.blocks[root]? = some block →
      store.blocks[root]? = some block) : after.LinkedBids :=
  fun root block parent found parentFound =>
    linked root block parent (kept _ _ found) (kept _ _ parentFound)

/-- A store with the same blocks keeps the links of their bids. -/
theorem LinkedBids.of_blocks (linked : store.LinkedBids)
    (blocks : after.blocks = store.blocks) : after.LinkedBids :=
  linked.mono fun _ _ found => blocks ▸ found

/-- After a block, each state still names hashes of the bid of the block at its root.

The new state leaves the block's own bid as the latest bid, and its parent hash as the latest hash.
-/
theorem StatesKeepBidHashes.onBlock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (hashes : store.StatesKeepBidHashes)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.StatesKeepBidHashes := by
  rcases onBlock_same_or_insert added with
    same | ⟨blockRoot, -, -, blocks, pre, state, -, transition, states⟩
  · exact same ▸ hashes
  intro r kept found
  rw [states, getElem?_insert_root] at found
  rw [blocks, getElem?_insert_root]
  by_cases same : blockRoot = r
  · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
    obtain ⟨run, rfl⟩ := stateTransition_steps transition
    subst found
    refine ⟨_, rfl, fun gloas => ⟨.inr ?_, .inl ?_⟩⟩
    -- The latest hash after a block is the parent hash of its own bid, the latest bid.
    · rw [latestBlockHash_processBlock gloas run.block.processedOk,
        latestExecutionPayloadBid_processBlock gloas run.block.processedOk]
    · rw [latestExecutionPayloadBid_processBlock gloas run.block.processedOk]
  · simp only [same, ↓reduceIte] at found ⊢
    exact hashes found

/-- Each state of a reachable store names hashes of the bid of the block at its root. -/
theorem Reachable.statesKeepBidHashes
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor state must name hashes of the bid of the anchor block in the same way.
    (anchorHashes :
      -- It holds at every fork from Gloas, as in the state after the anchor block with no payload.
      ∀ gloas : .glamsterdam ≤ fork,
      -- From Gloas its latest block hash is the block hash or the parent hash of the anchor bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid's block hash is also the block hash or the parent hash of the anchor bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    -- Then each kept state names hashes of the bid of the block at its root in the same way.
    store.StatesKeepBidHashes := by
  -- A block leaves its own bid as the latest bid, and that bid's parent hash as the latest hash.
  refine (ReachableRules.of_maps (P := StatesKeepBidHashes) ?_
    (fun _ _ holds added => holds.onBlock added)
    fun holds blocks states => holds.of_maps blocks states).reachable reachable
  intro _ made r s found
  obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
  rw [states, getElem?_insert_root] at found
  rw [blocks, getElem?_insert_root]
  by_cases same : anchorRoot = r
  · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
    exact ⟨anchorBlock, rfl, found ▸ anchorHashes⟩
  · simp [same] at found

/-- From Gloas, a block builds on a hash of a bid that the state before it names.

That bid is called the bid of the parent here, as in the state after the parent block. -/
theorem bidParentHash_of_stateTransition
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The checks, the engine, the block, the states before and after it, and the parent block.
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {pre state : BeaconState preset fork}
    {parent : BeaconBlock preset fork}
    -- The state `pre` names hashes of the bid of the parent block.
    (preHashes :
      -- Its latest block hash is the block hash or the parent hash of the parent's bid.
      (pre.latestBlockHash gloas =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        pre.latestBlockHash gloas =
          (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The block hash of its latest bid is also one of those two hashes.
      ((pre.latestExecutionPayloadBid gloas).blockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (pre.latestExecutionPayloadBid gloas).blockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash))
    -- The transition of the block from `pre`, checking signature and state root, gives `state`.
    (transition : stateTransition config checks engine pre signed true = .ok state) :
    -- The parent hash of the block's bid is the block hash of the parent's bid.
    (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      -- Or it is the parent hash of the parent's bid.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  obtain ⟨run, -⟩ := stateTransition_steps transition
  -- The slots keep the latest hash and the latest bid of the parent state.
  have kept := processSlots_latestBid run.advancedOk
  obtain ⟨parented, headed, withdrawn, _, _, parentOk, headedOk, withdrawnOk, biddedOk, -⟩ :=
    processBlock_steps gloas run.block.processedOk
  -- The bid step checks the parent hash against the latest hash after the parent payload step.
  obtain ⟨-, -, -, -, parentHash, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok biddedOk).1
  rw [(payloadInputs_processWithdrawals withdrawnOk).latestBlockHash,
    (payloadInputs_processBlockHeader headedOk).latestBlockHash] at parentHash
  rcases processParentExecutionPayload_ok parentOk with ⟨-, -, rfl⟩ | ⟨full, -⟩
  -- An empty parent leaves the latest hash of the parent state.
  · rw [parentHash, kept.1]
    exact preHashes.1
  -- A full parent is built on by the block hash of the latest bid of the parent state.
  · rw [full, kept.2]
    exact preHashes.2

/-- A block keeps linked bids, when the store keeps the hashes of the bids of its states.

It assumes that each known block with an unknown parent names one orphan parent root.

It assumes that the store after the block does not know that root. -/
theorem LinkedBids.onBlock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (linked : store.LinkedBids) (hashes : store.StatesKeepBidHashes)
    (orphan : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent)
    (unknown : after.blocks[orphanParent]? = none)
    (added : store.onBlock config checks sources signed = .ok after) : after.LinkedBids := by
  rcases onBlock_same_or_insert added with
    same | ⟨blockRoot, -, new, blocks, pre, state, parentState, transition, -⟩
  · exact same ▸ linked
  -- The root of the new block is not the orphan parent, which the store still does not know.
  have notOrphanParent : blockRoot ≠ orphanParent := by
    intro hits
    rw [blocks, getElem?_insert_root] at unknown
    simp [hits] at unknown
  intro r b p found parentFound gloas
  rw [blocks, getElem?_insert_root] at found parentFound
  by_cases isNew : blockRoot = r
  · -- The new block builds on its parent, which ran its transition from the parent state.
    simp only [isNew, ↓reduceIte, Option.some.injEq] at found
    subst found
    by_cases selfParent : blockRoot = signed.message.parentRoot
    · simp only [selfParent, ↓reduceIte, Option.some.injEq] at parentFound
      subst parentFound
      exact .inr rfl
    · simp only [selfParent, ↓reduceIte] at parentFound
      obtain ⟨parent, parentKnown, parentHashes⟩ := hashes parentState
      rw [parentKnown, Option.some.injEq] at parentFound
      subst parentFound
      exact bidParentHash_of_stateTransition gloas (parentHashes gloas) transition
  · simp only [isNew, ↓reduceIte] at found
    by_cases newParent : blockRoot = b.parentRoot
    · -- An old block whose parent is new had an unknown parent, so it names the orphan parent.
      --
      -- So a block that the store takes is never the parent of a block it already holds.
      have orphaned := orphan r b found (by rw [← newParent]; exact new)
      exact absurd (newParent.trans orphaned) notOrphanParent
    · simp only [newParent, ↓reduceIte] at parentFound
      exact linked r b p found parentFound gloas

/-- In a reachable store, each known block with a known parent builds on a hash of its bid. -/
theorem Reachable.linkedBids
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor state must name hashes of the bid of the anchor block.
    (anchorHashes : ∀ gloas : .glamsterdam ≤ fork,
      -- From Gloas its latest block hash is the block hash or the parent hash of the anchor bid.
      (anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        anchorState.latestBlockHash gloas =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
      -- The latest bid's block hash is also the block hash or the parent hash of the anchor bid.
      ((anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash))
    -- The parent root of the anchor must name no known block.
    (unknown :
      -- No known block is there; otherwise a later block of the store could be the anchor's parent.
      store.blocks[anchorBlock.parentRoot]? = none) :
    -- Then from Gloas each known block with a known parent builds on a hash of the parent's bid.
    store.LinkedBids := by
  -- A block checks its bid's parent hash against the latest hash of the state that it runs on.
  refine (ReachableRules.of_maps (P := fun s : Store preset fork =>
    s.blocks[anchorBlock.parentRoot]? = none → s.LinkedBids) ?_ ?_
    fun holds blocks _ unknown => (holds (blocks ▸ unknown)).of_blocks blocks).reachable
      reachable unknown
  · intro st made _
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    -- The only block is the anchor, so a block and its known parent are both the anchor.
    have only : ∀ {r : Root} {b : BeaconBlock preset fork}, st.blocks[r]? = some b →
        b = anchorBlock := by
      intro r b found
      rw [blocks, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found.symm
      · simp [same] at found
    intro _ _ _ found parentFound _
    rw [only found, only parentFound]
    exact .inr rfl
  · intro before after _ _ _ _ earlier holds added unknown
    -- The store before the block does not know the parent root of the anchor either.
    have unknownBefore : before.blocks[anchorBlock.parentRoot]? = none := by
      rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, -, blocks, -⟩
      · exact same ▸ unknown
      rw [blocks, getElem?_insert_root] at unknown
      split at unknown
      · cases unknown
      · exact unknown
    exact (holds unknownBefore).onBlock (earlier.statesKeepBidHashes anchorHashes)
      (fun _ _ found parentUnknown => earlier.parentRoot_of_unknown_parent found parentUnknown)
      unknown added

/-- The facts that keep orphans low in a store that the handlers build.

Each state belongs to a known block, at or after the slot of that block.

A known block with an unknown parent sits at or below every known block. -/
private structure OrphansLow (store : Store preset fork) : Prop where
  stateAfter : ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state →
      ∃ block, store.blocks[root]? = some block ∧ block.slot ≤ state.slot
  orphansLe : ∀ (root other : Root) (block otherBlock : BeaconBlock preset fork),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot

/-- A store with the same blocks and states keeps the facts. -/
private theorem OrphansLow.of_maps {store after : Store preset fork} (low : OrphansLow store)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    OrphansLow after := by
  obtain ⟨stateAfter, orphansLe⟩ := low
  refine ⟨fun r s found => ?_, fun r o b ob found unknown otherFound => ?_⟩
  · rw [states] at found
    rw [blocks]
    exact stateAfter r s found
  · rw [blocks] at found unknown otherFound
    exact orphansLe r o b ob found unknown otherFound

/-- A reachable store keeps the facts.

That needs the anchor block at or before the slot of the anchor state. -/
private theorem Reachable.orphansLow (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) : OrphansLow store := by
  refine (ReachableRules.of_maps (P := OrphansLow) ?_ ?_
    fun holds blocks states => holds.of_maps blocks states).reachable reachable
  · intro st made
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    have only : ∀ (r : Root) (b : BeaconBlock preset fork), st.blocks[r]? = some b →
        b = anchorBlock := by
      intro r b found
      rw [blocks, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found.symm
      · simp [same] at found
    refine ⟨fun r s found => ?_, fun r o b ob found _ otherFound => ?_⟩
    · rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        refine ⟨anchorBlock, ?_, found ▸ anchorSlot⟩
        rw [blocks, getElem?_insert_root]
        simp [same]
      · simp [same] at found
    · rw [only r b found, only o ob otherFound]
      exact UInt64.le_refl _
  · intro before after _ _ signed _ _ holds added
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, new, blocks, inserted⟩
    · exact same ▸ holds
    obtain ⟨pre, state, parentState, transition, states⟩ := inserted
    obtain ⟨parent, parentFound, parentLe⟩ := holds.stateAfter _ _ parentState
    obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
    have parentNe : signed.message.parentRoot ≠ blockRoot := fun same => by
      rw [same, new] at parentFound
      cases parentFound
    have parentBelow := UInt64.lt_of_le_of_lt parentLe earlier
    refine ⟨fun r s found => ?_, fun r o b ob found unknown otherFound => ?_⟩
    · rw [states, getElem?_insert_root] at found
      rw [blocks, getElem?_insert_root]
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
        exact ⟨signed.message, rfl, found ▸ atSlot ▸ UInt64.le_refl _⟩
      · simp only [same, ↓reduceIte] at found ⊢
        exact holds.stateAfter r s found
    · rw [blocks, getElem?_insert_root] at found unknown otherFound
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        subst found
        simp only [Ne.symm parentNe, ↓reduceIte, parentFound] at unknown
        cases unknown
      · simp only [same, ↓reduceIte] at found
        by_cases hits : blockRoot = b.parentRoot
        · simp [hits] at unknown
        · simp only [hits, ↓reduceIte] at unknown
          have base := fun (o' : Root) (ob' : BeaconBlock preset fork) =>
            holds.orphansLe r o' b ob' found unknown
          by_cases same' : blockRoot = o
          · simp only [same', ↓reduceIte, Option.some.injEq] at otherFound
            subst otherFound
            exact UInt64.le_trans (base _ parent parentFound) (UInt64.le_iff_toNat_le.mpr
              (by have := UInt64.lt_iff_toNat_lt.mp parentBelow; omega))
          · simp only [same', ↓reduceIte] at otherFound
            exact base _ _ otherFound

/-- In a reachable store, a known block whose parent is unknown sits at or below every known block.

Each block that a handler adds has a known parent at an earlier slot.

That needs the anchor block at or before the slot of the anchor state. -/
theorem Reachable.orphans_le (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {root other : Root}
    {block otherBlock : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block) (orphan : store.blocks[block.parentRoot]? = none)
    (otherFound : store.blocks[other]? = some otherBlock) : block.slot ≤ otherBlock.slot :=
  (reachable.orphansLow anchorSlot).orphansLe root other block otherBlock found orphan otherFound

/-- The descent check from a known block to a known block can be computed. -/
theorem isAncestor_ok_of_orphans_le
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The target node and its block.
    {node : ForkChoiceNode}
    {block : BeaconBlock preset fork}
    -- The root of the target node names the known block `block`.
    (found : store.blocks[node.root]? = some block)
    -- Each known block whose parent is unknown sits at or before the slot of the target block.
    (orphansLe : ∀ (root : Root) (orphan : BeaconBlock preset fork),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ block.slot)
    -- The starting node and its block.
    {start : ForkChoiceNode} {startBlock : BeaconBlock preset fork}
    -- The root of the starting node names the known block `startBlock`.
    (startFound : store.blocks[start.root]? = some startBlock) :
    -- The check of whether the start descends from the target node gives an answer, not an error.
    ∃ descends, store.isAncestor start node = .ok descends := by
  obtain ⟨ancestor, walk⟩ := getAncestor_ok_of_orphans_le lower orphansLe startFound
  have known : store.block node.root = .ok block := by simp [Store.block, found]; rfl
  unfold isAncestor
  simp only [known, walk, bind, Except.bind]
  split <;> exact ⟨_, rfl⟩

/-- Before Gloas and without a boost, the head of a reachable store is the head of LMD-GHOST. -/
theorem Reachable.getHead_eq_ghost {state : BeaconState preset fork}
    -- The viable nodes and the head.
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- No block is boosted: the boost root is zero.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The justified checkpoint has the state `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The model weighs the validators that count in `state` by their effective balances.
    ghost (voters state) (balanceAt state)
      -- It runs over the view of the viable nodes.
      (view (reachable.parentsBelow anchorSlot unknown) nodes)
      -- It starts at the justified block, and ends at the block of the head.
      rootValue (some store.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost _ before noBoost justifiedState tree found

/-- Before Gloas, the head of a reachable store is the head of LMD-GHOST with the boost. -/
theorem Reachable.getHead_eq_ghost_withBoost {state : BeaconState preset fork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block must sit at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor must name no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The justified checkpoint has the state `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The boost is one more vote, for the boosted block, and its stake is the score of the boost.
    ghost (voters state).insertNone (boostStake (balanceAt state) (store.boostScore config))
      -- The model runs over the view of the viable nodes.
      ((view (reachable.parentsBelow anchorSlot unknown) nodes).withBoost store.boostedRoot)
      -- The model starts at the justified block, and ends at the block of the head.
      rootValue (some store.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost_withBoost _ before justifiedState tree found

/-- From Gloas, the head of a reachable store is the head of LMD-GHOST over nodes with the boost. -/
theorem Reachable.getHead_eq_ghost_withBoost_of_gloas {state : BeaconState preset fork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block must sit at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor must name no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- No viable node may be a payload decision of the previous slot.
    (noDecision :
      -- No viable node is such a decision, so no viable block, even the justified, is there.
      ∀ n ∈ nodes, store.isPreviousSlotPayloadDecision config n = .ok false)
    -- The justified checkpoint has the state `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- Some node must be viable.
    (someViable : nodes ≠ [])
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The voters are the validators that count in `state`, and one more for the boost.
    ghost (voters state).insertNone
      -- The boost is one more vote, and its stake is the score of the boost.
      (boostStake (balanceAt state) (store.boostScoreOfGloas config gloas))
      -- The model runs over the view of the viable nodes.
      ((nodeView (reachable.parentsBelow anchorSlot unknown) nodes).withBoost
        -- The vote of the boost is for the pending node of the boosted block, absent if no boost.
        (store.boostedNode config gloas)) nodeOrder
      -- The model starts at the pending node of the justified block, and ends at the head.
      (some store.justifiedCheckpoint.root, none) = head.toModel :=
  Store.getHead_eq_ghost_withBoost_of_gloas _ gloas noDecision justifiedState tree someViable found

end Store

section OnBlock

variable {config : Config} {checks : SignatureChecks} {store : Store preset fork}
  {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {blockRoot : Root}

/-- A new block that the handler accepts passes the block step, on its advanced parent state. -/
theorem processBlock_of_onBlock {after : Store preset fork}
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The block must be new, since the handler accepts a held block, whatever its body.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block, with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The store holds the state `pre` after the parent block.
    ∃ pre advanced computed, store.blockStates[signed.message.parentRoot]? = some pre ∧
      -- The slots from that state to the slot of the block run, giving `advanced`.
      processSlots config checks pre signed.message.slot = .ok advanced ∧
      -- The advanced state is at the slot of the block.
      advanced.slot = signed.message.slot ∧
      -- The block step on the advanced state succeeds.
      processBlock config checks sources.engine advanced signed.message = .ok computed := by
  obtain ⟨-, -, pre, _, found, transition, -⟩ := Store.onBlock_new root new added
  obtain ⟨run, -⟩ := stateTransition_steps transition
  exact ⟨pre, run.advanced, _, found, run.advancedOk, run.advanced_slot, run.block.processedOk⟩

/-- A new block that the handler accepts comes after its parent block. -/
theorem parentSlot_of_onBlock {after : Store preset fork} {orphanParent : Root}
    -- The store is linked: each kept state is at or after the block of its root.
    (linked : store.Linked orphanParent)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block, with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    {parent : BeaconBlock preset fork}
    -- The store holds the parent block.
    (parentKnown : store.blocks[signed.message.parentRoot]? = some parent) :
    -- The parent comes before the block.
    parent.slot < signed.message.slot := by
  obtain ⟨pre, _, _, stored, slots, -, -⟩ := processBlock_of_onBlock root new added
  obtain ⟨block, blockFound, slotLe⟩ := linked.stateAfter _ _ stored
  -- The store keeps one block for the parent root, and the slots move past the slot of its state.
  obtain rfl : block = parent := Option.some.inj (blockFound.symm.trans parentKnown)
  exact UInt64.lt_of_le_of_lt slotLe (processSlots_slot slots).1

end OnBlock

end EthLib.Consensus
