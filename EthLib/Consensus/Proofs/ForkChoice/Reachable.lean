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

A store is reachable when the handlers build it from an anchor, each at the fork of the anchor.

A store reachable from one anchor holds states of one fork only.

So no result on reachable stores covers a block that crosses an upgrade.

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
structure Linked (store : Store preset) (fork : Fork) (orphanParent : Root) : Prop where
  stateAfter : ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some ⟨fork, state⟩ →
      ∃ block, store.blocks[root]? = some block ∧ block.slot ≤ state.slot
  orphan : ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent
  parentsBelow : store.ParentsBelow

variable {store after : Store preset} {orphanParent : Root}

theorem Linked.of_maps (linked : store.Linked fork orphanParent)
    (blocks : after.blocks = store.blocks)
    (states : after.blockStates = store.blockStates) : after.Linked fork orphanParent := by
  obtain ⟨stateAfter, orphan, parentsBelow⟩ := linked
  refine ⟨?_, ?_, ?_⟩ <;> unfold ParentsBelow at * <;> rw [blocks] <;> try rw [states]
  all_goals assumption

/-- A new block with its state keeps the links of the known blocks and their states. -/
theorem Linked.insert {root : Root} {block : ForkedBeaconBlock preset}
    -- The state of the parent and the state of the new block.
    {pre state : BeaconState preset fork}
    -- The store keeps the links, with the given parent root.
    (linked : store.Linked fork orphanParent)
    -- The store holds no block at the root.
    (new : store.blocks[root]? = none)
    -- The root differs from the given parent root.
    (notOrphanParent : root ≠ orphanParent)
    -- The store holds the state `pre` for the parent root of the block.
    (parentState : store.blockStates[block.parentRoot]? = some ⟨fork, pre⟩)
    -- That state sits at an earlier slot than the block.
    (earlier : pre.slot < block.slot)
    -- The state of the block sits at its slot.
    (atSlot : state.slot = block.slot)
    -- The blocks of `after` add the block at the root.
    (blocks : after.blocks = store.blocks.insert root block)
    -- The states of `after` add the state of the block at the root.
    (states : after.blockStates = store.blockStates.insert root ⟨fork, state⟩) :
    -- The store `after` keeps the links, with the same parent root.
    after.Linked fork orphanParent := by
  obtain ⟨parent, parentFound, parentLe⟩ := linked.stateAfter _ _ parentState
  have parentNe : block.parentRoot ≠ root := fun same => by
    rw [same, new] at parentFound
    cases parentFound
  refine ⟨fun r s found => ?_, fun r b found unknown => ?_, fun r b p found parentOf => ?_⟩
  · rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
        true_and] at found ⊢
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
    store.Linked fork anchorBlock.parentRoot ∨ store.blocks.contains anchorBlock.parentRoot := by
  obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
  by_cases self : anchorRoot = anchorBlock.parentRoot
  · right
    rw [blocks, ← self]
    simp
  left
  -- The only known block is the anchor, and its parent is unknown.
  have only : ∀ r (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
      r = anchorRoot ∧ b = ⟨fork, anchorBlock⟩ := by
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
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
        true_and] at found
      refine ⟨⟨fork, anchorBlock⟩, ?_, found ▸ anchorSlot⟩
      rw [blocks, getElem?_insert_root]
      simp [same]
    · simp [same] at found
  · rw [(only r b found).2]
    rfl
  · rw [(only r b found).2, ForkedBeaconBlock.parentRoot_mk, unknown] at parentOf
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
      after.blocks = store.blocks.insert blockRoot ⟨fork, signed.message⟩ ∧
      -- The store held a state `pre` for the parent root of the block.
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some pre ∧
        stateTransitionAcross config checks sources.engine pre signed true = .ok state ∧
        after.blockStates = store.blockStates.insert blockRoot ⟨fork, state⟩ := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, root, known, -, ⟨run⟩⟩
  · exact .inl rfl
  obtain ⟨pre, found, transition⟩ := run.parentState
  exact .inr ⟨blockRoot, root, Std.TreeMap.getElem?_eq_none_of_contains_eq_false
    (Bool.eq_false_iff.mpr known), run.blocks, pre, run.state, found, transition, run.blockStates⟩

/-- A block keeps every block of the store. -/
theorem onBlock_blocks_of_found {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    {block : ForkedBeaconBlock preset}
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

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- Each known block of a reachable store has its own root as its key. -/
theorem ReachableAt.root (reachable : ReachableAt config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some ⟨fork, block⟩) :
    SszType.hashTreeRoot block = .ok root := by
  induction reachable generalizing root block with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
        at found
      rw [← found, ← same, hashed]
    · simp [same] at found
  | tick _ ticked holds => exact holds ((onTick_frame ticked).2.2.1 ▸ found)
  | attestation _ attested holds => exact holds ((onAttestation_frame attested).2.1 ▸ found)
  | attesterSlashing _ slashed holds => exact holds ((onAttesterSlashing_frame slashed).2.1 ▸ found)
  | payloadAttestation _ voted holds =>
    exact holds ((onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.1 ▸ found)
  | envelope _ accepted holds =>
    exact holds ((onExecutionPayloadEnvelope_frame accepted).2.1 ▸ found)
  | @block before _ checks sources signed _ added holds =>
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, -⟩
    · exact holds (same ▸ found)
    rw [blocks, getElem?_insert_root] at found
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
        at found
      rw [← found, ← same, hashed]
    · simp only [same, ↓reduceIte] at found
      exact holds found

/-- A reachable store keeps a state only for a known block. -/
theorem ReachableAt.known_of_blockState
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {state : ForkedBeaconState preset} (found : store.blockStates[root]? = some state) :
    ∃ block, store.blocks[root]? = some block := by
  induction reachable generalizing root state with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte]
      exact ⟨_, rfl⟩
    · simp [same] at found
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    rw [states] at found
    rw [blocks]
    exact ih found
  | attestation _ attested ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    rw [states] at found
    rw [blocks]
    exact ih found
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    rw [states] at found
    rw [blocks]
    exact ih found
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    rw [states] at found
    rw [blocks]
    exact ih found
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    rw [states] at found
    rw [blocks]
    exact ih found
  | block _ added ih =>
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

/-- Each state after a block of a reachable store is a state of the anchor's fork. -/
theorem ReachableAt.blockState_of_fork
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {state : ForkedBeaconState preset} (found : store.blockStates[root]? = some state) :
    ∃ value : BeaconState preset fork, state = ⟨fork, value⟩ := by
  induction reachable generalizing root state with
  | anchor made =>
    obtain ⟨_, -, -, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    split at found
    · exact ⟨anchorState, (Option.some.inj found).symm⟩
    · simp at found
  | tick _ ticked ih => exact ih ((onTick_frame ticked).2.2.2 ▸ found)
  | attestation _ attested ih => exact ih ((onAttestation_frame attested).2.2.1 ▸ found)
  | attesterSlashing _ slashed ih => exact ih ((onAttesterSlashing_frame slashed).2.2.1 ▸ found)
  | payloadAttestation _ voted ih =>
    exact ih ((onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2 ▸ found)
  | envelope _ accepted ih => exact ih ((onExecutionPayloadEnvelope_frame accepted).2.2 ▸ found)
  | block _ added ih =>
    rcases onBlock_same_or_insert added with same | ⟨_, -, -, -, _, _, -, -, states⟩
    · subst same
      exact ih found
    · rw [states, getElem?_insert_root] at found
      split at found
      · exact ⟨_, (Option.some.inj found).symm⟩
      · exact ih found

/-- Each state after a block of a reachable store has the anchor's fork. -/
theorem ReachableAt.fork_of_blockState
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {state : ForkedBeaconState preset} (found : store.blockStates[root]? = some state) :
    state.fork = fork := by
  obtain ⟨_, rfl⟩ := reachable.blockState_of_fork found
  rfl

/-- In a reachable store, a block that passes the checks ran the transition of the anchor's fork.

The state after its parent is of that fork, so the slots up to the block cross no upgrade. -/
theorem ReachableAt.validateOnBlock_at
    (reachable : ReachableAt config anchorState anchorBlock store) {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} {state : BeaconState preset fork}
    (valid : store.validateOnBlock config checks sources signed blockRoot = .ok state) :
    ∃ pre, store.blockStates[signed.message.parentRoot]? = some ⟨fork, pre⟩ ∧
      store.validateParentPayload signed.message = .ok () ∧
      validateDataAvailability config sources signed.message blockRoot = .ok () ∧
      stateTransition config checks sources.engine pre signed true = .ok state := by
  obtain ⟨pre, found, parent, available, transition⟩ := validateOnBlock_ok valid
  obtain ⟨value, rfl⟩ := reachable.blockState_of_fork found
  exact ⟨value, found, parent, available, stateTransition_of_stateTransitionAcross transition⟩

/-- In a reachable store, a block leaves it as it was, or enters it with the state after it.

That state is the one the transition of the anchor's fork computes from the parent's state. -/
theorem ReachableAt.same_or_insert_of_onBlock
    (reachable : ReachableAt config anchorState anchorBlock store) {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    after = store ∨ ∃ blockRoot, SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      store.blocks[blockRoot]? = none ∧
      after.blocks = store.blocks.insert blockRoot ⟨fork, signed.message⟩ ∧
      ∃ pre state, store.blockStates[signed.message.parentRoot]? = some ⟨fork, pre⟩ ∧
        stateTransition config checks sources.engine pre signed true = .ok state ∧
        after.blockStates = store.blockStates.insert blockRoot ⟨fork, state⟩ := by
  rcases onBlock_same_or_insert added with same | ⟨blockRoot, hashed, fresh, blocks, rest⟩
  · exact .inl same
  obtain ⟨pre, state, found, transition, states⟩ := rest
  -- Every state of the store is of the anchor's fork, so the slots cross no upgrade.
  obtain ⟨value, rfl⟩ := reachable.blockState_of_fork found
  exact .inr ⟨blockRoot, hashed, fresh, blocks, value, state, found,
    stateTransition_of_stateTransitionAcross transition, states⟩

/-- Each block of a reachable store is a block of the anchor's fork. -/
theorem ReachableAt.block_of_fork
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ value : BeaconBlock preset fork, block = ⟨fork, value⟩ := by
  induction reachable generalizing root block with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    split at found
    · exact ⟨anchorBlock, (Option.some.inj found).symm⟩
    · simp at found
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := Store.onTick_frame ticked
    exact ih (blocks ▸ found)
  | @block _ _ _ _ _ _ added ih =>
    rcases Store.onBlock_same_or_insert added with same | ⟨_, -, -, blocks, -⟩
    · subst same
      exact ih found
    · rw [blocks, getElem?_insert_root] at found
      split at found
      · exact ⟨_, (Option.some.inj found).symm⟩
      · exact ih found
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := Store.onAttestation_frame attested
    exact ih (blocks ▸ found)
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := Store.onAttesterSlashing_frame slashed
    exact ih (blocks ▸ found)
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, -⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact ih (blocks ▸ found)
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, -⟩ := Store.onExecutionPayloadEnvelope_frame accepted
    exact ih (blocks ▸ found)

/-- In a reachable store, a known block whose parent is unknown has the parent root of the anchor.

Each block that a handler adds has a parent with a state, so a known one.

It is the orphan fact of a linked store, with no condition on the slot of the anchor. -/
theorem ReachableAt.parentRoot_of_unknown_parent
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block)
    (unknown : store.blocks[block.parentRoot]? = none) :
    block.parentRoot = anchorBlock.parentRoot := by
  induction reachable generalizing root block with
  | anchor made =>
    -- The only block is the anchor.
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      rfl
    · simp [same] at found
  | tick _ ticked holds =>
    have blocks := (onTick_frame ticked).2.2.1
    rw [blocks] at found unknown
    exact holds found unknown
  | attestation _ attested holds =>
    have blocks := (onAttestation_frame attested).2.1
    rw [blocks] at found unknown
    exact holds found unknown
  | attesterSlashing _ slashed holds =>
    have blocks := (onAttesterSlashing_frame slashed).2.1
    rw [blocks] at found unknown
    exact holds found unknown
  | payloadAttestation _ voted holds =>
    have blocks := (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.1
    rw [blocks] at found unknown
    exact holds found unknown
  | envelope _ accepted holds =>
    have blocks := (onExecutionPayloadEnvelope_frame accepted).2.1
    rw [blocks] at found unknown
    exact holds found unknown
  | @block before after checks sources signed earlier added holds =>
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
      · rw [ForkedBeaconBlock.parentRoot_mk, parentKnown] at unknown
        cases unknown
    · simp only [isNew, ↓reduceIte] at found
      split at unknown
      · cases unknown
      · exact holds found unknown

/-- A reachable store keeps no state at a root without a known block. -/
theorem ReachableAt.blockState_eq_none
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    (unknown : store.blocks[root]? = none) : store.blockStates[root]? = none := by
  by_contra kept
  obtain ⟨state, found⟩ := Option.ne_none_iff_exists'.mp kept
  obtain ⟨block, known⟩ := reachable.known_of_blockState found
  rw [unknown] at known
  cases known

/-- A reachable store is linked under the parent root of the anchor, unless it knows that root.

That needs the anchor block at or before the slot of the anchor state. -/
theorem ReachableAt.linked (reachable : ReachableAt config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    store.Linked fork anchorBlock.parentRoot ∨ store.blocks.contains anchorBlock.parentRoot := by
  induction reachable with
  | anchor made => exact linked_getForkchoiceStore made anchorSlot
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact holds.imp (·.of_maps blocks states) (blocks ▸ ·)
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact holds.imp (·.of_maps blocks states) (blocks ▸ ·)
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact holds.imp (·.of_maps blocks states) (blocks ▸ ·)
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact holds.imp (·.of_maps blocks states) (blocks ▸ ·)
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact holds.imp (·.of_maps blocks states) (blocks ▸ ·)
  | @block before after checks sources signed reach added holds =>
    rcases reach.same_or_insert_of_onBlock added with same | ⟨blockRoot, -, new, blocks, inserted⟩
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
        exact .inl (linked.insert (block := ⟨fork, signed.message⟩) new hits parentState earlier
          atSlot blocks states)
    · exact .inr (contains _ known)

/-- A reachable store is linked under the parent root of the anchor, when it knows no such block.

That needs the anchor block at or before the slot of the anchor state. -/
theorem ReachableAt.linked_of_unknown (reachable : ReachableAt config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) :
    store.Linked fork anchorBlock.parentRoot := by
  rcases reachable.linked anchorSlot with linked | known
  · exact linked
  · rw [Std.TreeMap.contains_eq_isSome_getElem?, unknown] at known
    cases known

/-- In a reachable store, each known parent sits at an earlier slot than its child. -/
theorem ReachableAt.parentsBelow (reachable : ReachableAt config anchorState anchorBlock store)
    -- The anchor block must sit at or before the slot of the anchor state.
    --
    -- The state after a valid block sits at the slot of the block, so a genuine anchor meets that.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor must name no known block.
    --
    -- A known block has its own root as its key.
    --
    -- So a block at that root would hash to the parent root of the anchor.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) : store.ParentsBelow :=
  (reachable.linked_of_unknown anchorSlot unknown).parentsBelow

/-- All the states that the store keeps have one genesis time. -/
def OneGenesisTime (store : Store preset) (fork : Fork) : Prop :=
  ∀ {root other : Root} {state otherState : BeaconState preset fork},
    store.blockStates[root]? = some ⟨fork, state⟩ →
      store.blockStates[other]? = some ⟨fork, otherState⟩ →
        state.genesisTime = otherState.genesisTime

/-- Each state that the store keeps has a block at its root.

From Gloas the latest bid of the state has the block hash of the bid of that block.

Or else its latest block hash is the block hash of its latest bid. -/
def StatesKeepBids (store : Store preset) (fork : Fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some ⟨fork, state⟩ →
      ∃ block : BeaconBlock preset fork, store.blocks[root]? = some ⟨fork, block⟩ ∧
        ∀ gloas : .glamsterdam ≤ fork,
          (state.latestExecutionPayloadBid gloas).blockHash =
              (block.body.signedExecutionPayloadBid gloas).message.blockHash ∨
            state.latestBlockHash gloas = (state.latestExecutionPayloadBid gloas).blockHash

/-- Every two states that the store keeps, of any forks, have one genesis time. -/
def OneGenesisTimeAcross (store : Store preset) : Prop :=
  ∀ {root other : Root} {forked otherForked : ForkedBeaconState preset},
    store.blockStates[root]? = some forked → store.blockStates[other]? = some otherForked →
      forked.state.genesisTime = otherForked.state.genesisTime

/-- Take a store whose states are all of one fork.

Its links at that fork hold at every fork, since no state of another fork needs a block. -/
theorem Linked.of_fork (linked : store.Linked fork orphanParent)
    (only : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (other : Fork) : store.Linked other orphanParent := by
  refine ⟨fun root state found => ?_, linked.orphan, linked.parentsBelow⟩
  obtain rfl : other = fork := only found
  exact linked.stateAfter root state found

/-- Take a store whose states are all of one fork.

One genesis time at that fork is one genesis time across the forks. -/
theorem OneGenesisTime.across (one : store.OneGenesisTime fork)
    (only : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork) :
    store.OneGenesisTimeAcross := by
  intro root other forked otherForked found otherFound
  obtain ⟨heldFork, state⟩ := forked
  obtain ⟨otherFork, otherState⟩ := otherForked
  obtain rfl : heldFork = fork := only found
  obtain rfl : otherFork = heldFork := only otherFound
  exact one found otherFound

/-- Take a store whose states are all of one fork.

Its states keep the bids of their blocks at every fork, since no state is of another fork. -/
theorem StatesKeepBids.of_fork (bids : store.StatesKeepBids fork)
    (only : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (other : Fork) : store.StatesKeepBids other := by
  intro root state found
  obtain rfl : other = fork := only found
  exact bids found

/-- A store with the same states keeps one genesis time. -/
private theorem OneGenesisTime.of_states (one : store.OneGenesisTime fork)
    (states : after.blockStates = store.blockStates) : after.OneGenesisTime fork :=
  fun found otherFound => one (states ▸ found) (states ▸ otherFound)

/-- A store with the same blocks and states keeps the bids of its states. -/
private theorem StatesKeepBids.of_maps (bids : store.StatesKeepBids fork)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    after.StatesKeepBids fork :=
  fun found => blocks ▸ bids (states ▸ found)

/-- All the states of a reachable store have one genesis time.

The anchor store keeps one state, and the transition of a block keeps the genesis time. -/
theorem ReachableAt.oneGenesisTime (reachable : ReachableAt config anchorState anchorBlock store) :
    store.OneGenesisTime fork := by
  induction reachable with
  | @anchor st made =>
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps made
    -- The only state is the anchor state.
    have only : ∀ {r : Root} {s : BeaconState preset fork}, st.blockStates[r]? = some ⟨fork, s⟩ →
        s = anchorState := by
      intro r s found
      rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq,
            ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found
        exact found.symm
      · simp [same] at found
    intro _ _ _ _ found otherFound
    rw [only found, only otherFound]
  | tick _ ticked holds => exact holds.of_states (onTick_frame ticked).2.2.2
  | attestation _ attested holds => exact holds.of_states (onAttestation_frame attested).2.2.1
  | attesterSlashing _ slashed holds =>
    exact holds.of_states (onAttesterSlashing_frame slashed).2.2.1
  | payloadAttestation _ voted holds =>
    exact holds.of_states (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2
  | envelope _ accepted holds =>
    exact holds.of_states (onExecutionPayloadEnvelope_frame accepted).2.2
  | @block before after checks sources signed reach added holds =>
    rcases reach.same_or_insert_of_onBlock added with
      same | ⟨blockRoot, -, -, -, pre, state, parentState, transition, states⟩
    · exact same ▸ holds
    -- Each state after the block has the genesis time of the parent state.
    have sameGenesis : ∀ {r : Root} {kept : BeaconState preset fork},
        after.blockStates[r]? = some ⟨fork, kept⟩ → kept.genesisTime = pre.genesisTime := by
      intro r kept found
      rw [states, getElem?_insert_root] at found
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq,
            ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found
        exact found ▸ stateTransition_genesisTime transition
      · simp only [same, ↓reduceIte] at found
        exact holds found parentState
    intro _ _ _ _ found otherFound
    exact (sameGenesis found).trans (sameGenesis otherFound).symm

/-- Each state of a reachable store has a block at its root. -/
theorem ReachableAt.statesKeepBids
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- The anchor state must meet the same condition with the anchor block.
    (anchorBid :
      -- It holds from Gloas; a default genesis block meets the first case if its bid hash is zero.
      ∀ gloas : .glamsterdam ≤ fork,
      -- From Gloas its latest bid has the block hash of the bid of the anchor block.
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      -- Or its latest block hash is that of its latest bid, as from the upgrade, with any anchor.
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash) :
    store.StatesKeepBids fork := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    intro r s found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq,
          ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found ⊢
      exact ⟨anchorBlock, rfl, found ▸ anchorBid⟩
    · simp [same] at found
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact holds.of_maps blocks states
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact holds.of_maps blocks states
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact holds.of_maps blocks states
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact holds.of_maps blocks states
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact holds.of_maps blocks states
  | @block before after checks sources signed reach added holds =>
    rcases reach.same_or_insert_of_onBlock added with
      same | ⟨blockRoot, -, -, blocks, pre, state, -, transition, states⟩
    · exact same ▸ holds
    intro r kept found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : blockRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq,
          ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found ⊢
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
def StatesKeepBidHashes (store : Store preset) (fork : Fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some ⟨fork, state⟩ →
    ∃ block : BeaconBlock preset fork, store.blocks[root]? = some ⟨fork, block⟩ ∧
      ∀ gloas : .glamsterdam ≤ fork,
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
def LinkedBids (store : Store preset) (fork : Fork) : Prop :=
  ∀ (root : Root) (block parent : BeaconBlock preset fork),
    store.blocks[root]? = some ⟨fork, block⟩ →
    store.blocks[block.parentRoot]? = some ⟨fork, parent⟩ → ∀ gloas : .glamsterdam ≤ fork,
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash

/-- A store with the same blocks and states keeps the hashes of the bids of its states. -/
theorem StatesKeepBidHashes.of_maps (hashes : store.StatesKeepBidHashes fork)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    after.StatesKeepBidHashes fork :=
  fun found => blocks ▸ hashes (states ▸ found)

/-- A store whose known blocks all appear, unchanged, in a store with linked bids has them too.

Linked bids read only known blocks and their known parents. -/
theorem LinkedBids.mono (linked : store.LinkedBids fork)
    (kept : ∀ (root : Root) (block : ForkedBeaconBlock preset), after.blocks[root]? = some block →
      store.blocks[root]? = some block) : after.LinkedBids fork :=
  fun root block parent found parentFound =>
    linked root block parent (kept _ _ found) (kept _ _ parentFound)

/-- A store with the same blocks keeps the links of their bids. -/
theorem LinkedBids.of_blocks (linked : store.LinkedBids fork)
    (blocks : after.blocks = store.blocks) : after.LinkedBids fork :=
  linked.mono fun _ _ found => blocks ▸ found

/-- After a block, each state still names hashes of the bid of the block at its root.

The new state leaves the block's own bid as the latest bid, and its parent hash as the latest hash.
-/
theorem StatesKeepBidHashes.onBlock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (hashes : store.StatesKeepBidHashes fork)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.StatesKeepBidHashes fork := by
  rcases onBlock_same_or_insert added with
    same | ⟨blockRoot, -, -, blocks, pre, state, -, transition, states⟩
  · exact same ▸ hashes
  intro r kept found
  rw [states, getElem?_insert_root] at found
  rw [blocks, getElem?_insert_root]
  by_cases same : blockRoot = r
  · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
      true_and] at found ⊢
    -- The parent state may cross an upgrade, but the block itself runs at its own fork.
    obtain ⟨_, -, applied⟩ := stateTransitionAcross_ok transition
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    subst found
    refine ⟨_, rfl, fun gloas => ⟨.inr ?_, .inl ?_⟩⟩
    -- The latest hash after a block is the parent hash of its own bid, the latest bid.
    · rw [latestBlockHash_processBlock gloas run.processedOk,
        latestExecutionPayloadBid_processBlock gloas run.processedOk]
    · rw [latestExecutionPayloadBid_processBlock gloas run.processedOk]
  · simp only [same, ↓reduceIte] at found ⊢
    exact hashes found

/-- Each state of a reachable store names hashes of the bid of the block at its root. -/
theorem ReachableAt.statesKeepBidHashes
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : ReachableAt config anchorState anchorBlock store)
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
    store.StatesKeepBidHashes fork := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    intro r s found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
        true_and] at found ⊢
      exact ⟨anchorBlock, rfl, found ▸ anchorHashes⟩
    · simp [same] at found
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact holds.of_maps blocks states
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact holds.of_maps blocks states
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact holds.of_maps blocks states
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact holds.of_maps blocks states
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact holds.of_maps blocks states
  | block _ added holds => exact holds.onBlock added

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
    (linked : store.LinkedBids fork) (hashes : store.StatesKeepBidHashes fork)
    -- Every state of the store is of that fork, so the parent state of the block is too.
    (only : ∀ {root : Root} {forked : ForkedBeaconState preset},
      store.blockStates[root]? = some forked → forked.fork = fork)
    (orphan : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block →
      store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent)
    (unknown : after.blocks[orphanParent]? = none)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.LinkedBids fork := by
  rcases onBlock_same_or_insert added with
    same | ⟨blockRoot, -, new, blocks, pre, state, parentState, transition, -⟩
  · exact same ▸ linked
  obtain ⟨preFork, pre⟩ := pre
  have sameFork : preFork = fork := only parentState
  subst preFork
  -- The root of the new block is not the orphan parent, which the store still does not know.
  have notOrphanParent : blockRoot ≠ orphanParent := by
    intro hits
    rw [blocks, getElem?_insert_root] at unknown
    simp [hits] at unknown
  intro r b p found parentFound gloas
  rw [blocks, getElem?_insert_root] at found parentFound
  by_cases isNew : blockRoot = r
  · -- The new block builds on its parent, which ran its transition from the parent state.
    simp only [isNew, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
      at found
    subst found
    by_cases selfParent : blockRoot = signed.message.parentRoot
    · simp only [selfParent, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq,
        true_and] at parentFound
      subst parentFound
      exact .inr rfl
    · simp only [selfParent, ↓reduceIte] at parentFound
      obtain ⟨parent, parentKnown, parentHashes⟩ := hashes parentState
      rw [parentKnown, Option.some.injEq, Forked.mk.injEq] at parentFound
      obtain ⟨-, same⟩ := parentFound
      cases same
      exact bidParentHash_of_stateTransition gloas (parentHashes gloas)
        (stateTransition_of_stateTransitionAcross transition)
  · simp only [isNew, ↓reduceIte] at found
    by_cases newParent : blockRoot = b.parentRoot
    · -- An old block whose parent is new had an unknown parent, so it names the orphan parent.
      --
      -- So a block that the store takes is never the parent of a block it already holds.
      have orphaned := orphan r ⟨fork, b⟩ found
        (by rw [ForkedBeaconBlock.parentRoot_mk, ← newParent]; exact new)
      exact absurd (newParent.trans orphaned) notOrphanParent
    · simp only [newParent, ↓reduceIte] at parentFound
      exact linked r b p found parentFound gloas

/-- In a reachable store, each known block with a known parent builds on a hash of its bid. -/
theorem ReachableAt.linkedBids
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : ReachableAt config anchorState anchorBlock store)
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
    store.LinkedBids fork := by
  induction reachable with
  | @anchor st made =>
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    -- The only block is the anchor, so a block and its known parent are both the anchor.
    have only : ∀ {r : Root} {b : BeaconBlock preset fork}, st.blocks[r]? = some ⟨fork, b⟩ →
        b = anchorBlock := by
      intro r b found
      rw [blocks, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
          at found
        exact found.symm
      · simp [same] at found
    intro _ _ _ found parentFound _
    rw [only found, only parentFound]
    exact .inr rfl
  | tick _ ticked holds =>
    have blocks := (onTick_frame ticked).2.2.1
    exact LinkedBids.of_blocks (holds (blocks ▸ unknown)) blocks
  | attestation _ attested holds =>
    have blocks := (onAttestation_frame attested).2.1
    exact LinkedBids.of_blocks (holds (blocks ▸ unknown)) blocks
  | attesterSlashing _ slashed holds =>
    have blocks := (onAttesterSlashing_frame slashed).2.1
    exact LinkedBids.of_blocks (holds (blocks ▸ unknown)) blocks
  | payloadAttestation _ voted holds =>
    have blocks := (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.1
    exact LinkedBids.of_blocks (holds (blocks ▸ unknown)) blocks
  | envelope _ accepted holds =>
    have blocks := (onExecutionPayloadEnvelope_frame accepted).2.1
    exact LinkedBids.of_blocks (holds (blocks ▸ unknown)) blocks
  | @block before after checks sources signed earlier added holds =>
    -- The store before the block does not know the parent root of the anchor either.
    have unknownBefore : before.blocks[anchorBlock.parentRoot]? = none := by
      rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, -, blocks, -⟩
      · exact same ▸ unknown
      rw [blocks, getElem?_insert_root] at unknown
      split at unknown
      · cases unknown
      · exact unknown
    exact (holds unknownBefore).onBlock (earlier.statesKeepBidHashes anchorHashes)
      earlier.fork_of_blockState
      (fun _ _ found parentUnknown => earlier.parentRoot_of_unknown_parent found parentUnknown)
      unknown added

/-- The facts that keep orphans low in a store that the handlers build.

Each state belongs to a known block, at or after the slot of that block.

A known block with an unknown parent sits at or below every known block. -/
private structure OrphansLow (store : Store preset) (fork : Fork) : Prop where
  stateAfter : ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some ⟨fork, state⟩ →
      ∃ block, store.blocks[root]? = some block ∧ block.slot ≤ state.slot
  orphansLe : ∀ (root other : Root) (block otherBlock : ForkedBeaconBlock preset),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
    store.blocks[other]? = some otherBlock → block.slot ≤ otherBlock.slot

/-- A store with the same blocks and states keeps the facts. -/
private theorem OrphansLow.of_maps {store after : Store preset} (low : OrphansLow store fork)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    OrphansLow after fork := by
  obtain ⟨stateAfter, orphansLe⟩ := low
  refine ⟨fun r s found => ?_, fun r o b ob found unknown otherFound => ?_⟩
  · rw [states] at found
    rw [blocks]
    exact stateAfter r s found
  · rw [blocks] at found unknown otherFound
    exact orphansLe r o b ob found unknown otherFound

/-- A reachable store keeps the facts.

That needs the anchor block at or before the slot of the anchor state. -/
private theorem ReachableAt.orphansLow
    (reachable : ReachableAt config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) : OrphansLow store fork := by
  induction reachable with
  | @anchor st made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    have only : ∀ (r : Root) (b : ForkedBeaconBlock preset), st.blocks[r]? = some b →
        b = ⟨fork, anchorBlock⟩ := by
      intro r b found
      rw [blocks, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found.symm
      · simp [same] at found
    refine ⟨fun r s found => ?_, fun r o b ob found _ otherFound => ?_⟩
    · rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq,
            ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found
        refine ⟨⟨fork, anchorBlock⟩, ?_, found ▸ anchorSlot⟩
        rw [blocks, getElem?_insert_root]
        simp [same]
      · simp [same] at found
    · rw [only r b found, only o ob otherFound]
      exact UInt64.le_refl _
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact holds.of_maps blocks states
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact holds.of_maps blocks states
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact holds.of_maps blocks states
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact holds.of_maps blocks states
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact holds.of_maps blocks states
  | @block before after checks sources signed reach added holds =>
    rcases reach.same_or_insert_of_onBlock added with same | ⟨blockRoot, -, new, blocks, inserted⟩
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
      · simp only [same, ↓reduceIte, Option.some.injEq,
            ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at found ⊢
        exact ⟨⟨fork, signed.message⟩, rfl, found ▸ atSlot ▸ UInt64.le_refl _⟩
      · simp only [same, ↓reduceIte] at found ⊢
        exact holds.stateAfter r s found
    · rw [blocks, getElem?_insert_root] at found unknown otherFound
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        subst found
        simp only [ForkedBeaconBlock.parentRoot_mk, Ne.symm parentNe, ↓reduceIte, parentFound]
          at unknown
        cases unknown
      · simp only [same, ↓reduceIte] at found
        by_cases hits : blockRoot = b.parentRoot
        · simp [hits] at unknown
        · simp only [hits, ↓reduceIte] at unknown
          have base := fun (o' : Root) (ob' : ForkedBeaconBlock preset) =>
            holds.orphansLe r o' b ob' found unknown
          by_cases same' : blockRoot = o
          · simp only [same', ↓reduceIte, Option.some.injEq] at otherFound
            subst otherFound
            exact UInt64.le_trans (base _ parent parentFound) (UInt64.le_iff_toNat_le.mpr
              (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp parentBelow)))
          · simp only [same', ↓reduceIte] at otherFound
            exact base _ _ otherFound

/-- In a reachable store, a known block whose parent is unknown sits at or below every known block.

Each block that a handler adds has a known parent at an earlier slot.

That needs the anchor block at or before the slot of the anchor state. -/
theorem ReachableAt.orphans_le (reachable : ReachableAt config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {root other : Root}
    {block otherBlock : ForkedBeaconBlock preset}
    (found : store.blocks[root]? = some block) (orphan : store.blocks[block.parentRoot]? = none)
    (otherFound : store.blocks[other]? = some otherBlock) : block.slot ≤ otherBlock.slot :=
  (reachable.orphansLow anchorSlot).orphansLe root other block otherBlock found orphan otherFound

/-- The descent check from a known block to a known block can be computed. -/
theorem isAncestor_ok_of_orphans_le
    -- Each known block sits at a later slot than its known parent.
    (lower : store.ParentsBelow)
    -- The target node and its block.
    {node : ForkChoiceNode}
    {block : ForkedBeaconBlock preset}
    -- The root of the target node names the known block `block`.
    (found : store.blocks[node.root]? = some block)
    -- Each known block whose parent is unknown sits at or before the slot of the target block.
    (orphansLe : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ block.slot)
    -- The starting node and its block.
    {start : ForkChoiceNode} {startBlock : ForkedBeaconBlock preset}
    -- The root of the starting node names the known block `startBlock`.
    (startFound : store.blocks[start.root]? = some startBlock) :
    -- The check of whether the start descends from the target node gives an answer, not an error.
    ∃ descends, store.isAncestor fork start node = .ok descends := by
  obtain ⟨ancestor, walk⟩ := getAncestor_ok_of_orphans_le (fork := fork) lower orphansLe startFound
  have known : store.block node.root = .ok block := by simp [Store.block, found]; rfl
  unfold isAncestor
  simp only [known, walk, bind, Except.bind]
  split <;> exact ⟨_, rfl⟩

/-- Before Gloas and without a boost, the head of a reachable store is the head of LMD-GHOST.

That needs the anchor block at or before the slot of the anchor state.

It also needs the parent root of the anchor to name no known block.

The model starts at the justified block, over the view of the viable nodes. -/
theorem ReachableAt.getHead_eq_ghost {stateFork : Fork}
    {state : BeaconState preset stateFork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    (reachable : ReachableAt config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (before : fork < .glamsterdam) (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    (found : store.getHead config fork = .ok head) :
    ghost (voters state) (balanceAt state) (view (reachable.parentsBelow anchorSlot unknown) nodes)
      rootValue (some store.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost _ before noBoost justifiedState tree found

/-- Before Gloas, the head of a reachable store is the head of LMD-GHOST with the boost. -/
theorem ReachableAt.getHead_eq_ghost_withBoost {stateFork : Fork}
    {state : BeaconState preset stateFork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- The anchor block must sit at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor must name no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) (before : fork < .glamsterdam)
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    (found : store.getHead config fork = .ok head) :
    -- The boost is one more vote, for the boosted block, and its stake is the score of the boost.
    ghost (voters state).insertNone (boostStake (balanceAt state) (store.boostScore config))
      -- The model runs over the view of the viable nodes.
      ((view (reachable.parentsBelow anchorSlot unknown) nodes).withBoost store.boostedRoot)
      -- The model starts at the justified block.
      rootValue (some store.justifiedCheckpoint.root) = some head.root :=
  Store.getHead_eq_ghost_withBoost _ before justifiedState tree found

/-- From Gloas, the head of a reachable store is the head of LMD-GHOST over nodes with the boost. -/
theorem ReachableAt.getHead_eq_ghost_withBoost_of_gloas {stateFork : Fork}
    {state : BeaconState preset stateFork}
    {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : ReachableAt config anchorState anchorBlock store)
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
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok ⟨stateFork, state⟩)
    -- The viable nodes are `nodes`.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- Some node must be viable.
    (someViable : nodes ≠ [])
    (found : store.getHead config fork = .ok head) :
    -- The voters are the validators that count in `state`, and one more for the boost.
    ghost (voters state).insertNone
      -- The boost is one more vote, and its stake is the score of the boost.
      (boostStake (balanceAt state) (store.boostScoreOfGloas config fork))
      -- The model runs over the view of the viable nodes.
      ((nodeView (reachable.parentsBelow anchorSlot unknown) fork nodes).withBoost
        -- The vote of the boost is for the pending node of the boosted block, absent if no boost.
        (store.boostedNode config fork)) nodeOrder
      -- The model starts at the pending node of the justified block, and ends at the head.
      (some store.justifiedCheckpoint.root, none) = head.toModel :=
  Store.getHead_eq_ghost_withBoost_of_gloas _ gloas noDecision justifiedState tree someViable found

end Store

section OnBlock

variable {config : Config} {checks : SignatureChecks} {store : Store preset}
  {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {blockRoot : Root}

/-- A new block that the handler accepts passes the block step, on its advanced parent state.

The parent state advances to the slot of the block across the upgrades. -/
theorem processBlock_of_onBlock {after : Store preset}
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The block must be new, since the handler accepts a held block, whatever its body.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block, with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after) :
    -- The store holds the state `pre` after the parent block.
    ∃ pre advanced computed, store.blockStates[signed.message.parentRoot]? = some pre ∧
      -- The slots from that state to the slot of the block run, giving `advanced`.
      processSlotsAcross config checks pre signed.message.slot = .ok ⟨fork, advanced⟩ ∧
      -- The advanced state is at the slot of the block.
      advanced.slot = signed.message.slot ∧
      -- The block step on the advanced state succeeds.
      processBlock config checks sources.engine advanced signed.message = .ok computed := by
  obtain ⟨-, -, pre, _, found, transition, -⟩ := Store.onBlock_new root new added
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok transition
  obtain ⟨run, -⟩ := applySignedBlock_steps applied
  refine ⟨pre, advanced, _, found, slotsOk, ?_, run.processedOk⟩
  -- The slots stop at the slot of the block, one slot at a time from that of the parent's state.
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at slotsOk
  obtain ⟨_, later, advancedOk⟩ := slotsOk
  have reached := advanceSlotsAcross_slot _ advancedOk
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  dsimp only at reached
  exact UInt64.toNat_inj.mp (by omega)

/-- A new block that the handler accepts comes after its parent block.

The link of states to blocks must cover the fork of the parent state, which may be earlier. -/
theorem parentSlot_of_onBlock {after : Store preset} {orphanParent : Root}
    {parentState : ForkedBeaconState preset}
    -- The store is linked at the fork of the parent state.
    (linked : store.Linked parentState.fork orphanParent)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The handler accepts the block, with the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    {parent : ForkedBeaconBlock preset}
    -- The store holds the parent block.
    (parentKnown : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the parent state.
    (stored : store.blockStates[signed.message.parentRoot]? = some parentState) :
    -- The parent comes before the block.
    parent.slot < signed.message.slot := by
  obtain ⟨pre, _, _, found, slots, -, -⟩ := processBlock_of_onBlock root new added
  obtain rfl : pre = parentState := Option.some.inj (found.symm.trans stored)
  obtain ⟨block, blockFound, slotLe⟩ := linked.stateAfter _ pre.state stored
  -- The store keeps one block for the parent root, and the slots move past the slot of its state.
  obtain rfl : block = parent := Option.some.inj (blockFound.symm.trans parentKnown)
  exact UInt64.lt_of_le_of_lt slotLe (processSlotsAcross_slot slots).1

end OnBlock

end EthLib.Consensus
