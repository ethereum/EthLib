module

public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the stores that the handlers reach with invalid payload removals

Such a store takes every step of a reachable store, and drops an invalid payload at any point.

A removal may name any block and any hash, so these runs include each run of these handlers.

Such a store keeps a state exactly at the roots where it keeps a block.

Each kept block sits at its own root, and its state has the state root that the block names.

From Gloas the state of each kept block but the anchor block holds the bid of that block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace Store

/-- A store that the handlers build from an anchor, with invalid payloads removed at any point. -/
inductive ReachableWithInvalidPayloads (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ReachableWithInvalidPayloads config anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onTick config timeMs = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after removing an invalid payload and its descendants. -/
  | invalidPayload {store after : Store preset fork} {block : BeaconBlock preset fork}
      {latestValidHash : Option Hash32} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onInvalidPayload block latestValidHash = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after

/-- A store that the handlers build from an anchor, with allowed sources and payload removals.

It has the cases of a store with allowed sources for each data check, and a removal at any point. -/
inductive ReachableWithSourcesAndRemovals (config : Config)
    (allowed : BlockSources preset fork → Prop)
    (anchorState : BeaconState preset fork) (anchorBlock : BeaconBlock preset fork) :
    Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      store.onTick config timeMs = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      -- Before Gloas, the node takes the columns of the block from these sources.
      --
      -- From Gloas the handler of blocks reads no column, so its sources need not be allowed.
      (fork < .glamsterdam → allowed sources) →
      store.onBlock config checks sources signed = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      -- The node takes the columns of the payload from these sources.
      allowed sources →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after
  /-- The store after removing an invalid payload and its descendants. -/
  | invalidPayload {store after : Store preset fork} {block : BeaconBlock preset fork}
      {latestValidHash : Option Hash32} :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store →
      store.onInvalidPayload block latestValidHash = .ok after →
      ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock after

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store after : Store preset fork}

/-- A reachable store is reachable with invalid payload removals, with none removed. -/
theorem Reachable.reachableWithInvalidPayloads
    (reachable : Reachable config anchorState anchorBlock store) :
    ReachableWithInvalidPayloads config anchorState anchorBlock store := by
  induction reachable with
  | anchor made => exact .anchor made
  | tick _ ticked ih => exact .tick ih ticked
  | block _ added ih => exact .block ih added
  | attestation _ attested ih => exact .attestation ih attested
  | attesterSlashing _ slashed ih => exact .attesterSlashing ih slashed
  | payloadAttestation _ voted ih => exact .payloadAttestation ih voted
  | envelope _ accepted ih => exact .envelope ih accepted

variable {allowed : BlockSources preset fork → Prop}

/-- A run with allowed sources and no removals is a run that permits removals. -/
theorem ReachableWithSources.reachableWithSourcesAndRemovals
    (reached : ReachableWithSources config allowed anchorState anchorBlock store) :
    ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ ticked ih => exact ih.tick ticked
  | block _ allow added ih => exact ih.block allow added
  | attestation _ attested ih => exact ih.attestation attested
  | attesterSlashing _ slashed ih => exact ih.attesterSlashing slashed
  | payloadAttestation _ voted ih => exact ih.payloadAttestation voted
  | envelope _ allow accepted ih => exact ih.envelope allow accepted

/-- Forget the restriction on sources and keep every handler step, including removals. -/
theorem ReachableWithSourcesAndRemovals.reachableWithInvalidPayloads
    (reached : ReachableWithSourcesAndRemovals config allowed anchorState anchorBlock store) :
    ReachableWithInvalidPayloads config anchorState anchorBlock store := by
  induction reached with
  | anchor made => exact .anchor made
  | tick _ ticked ih => exact ih.tick ticked
  | block _ _ added ih => exact ih.block added
  | attestation _ attested ih => exact ih.attestation attested
  | attesterSlashing _ slashed ih => exact ih.attesterSlashing slashed
  | payloadAttestation _ voted ih => exact ih.payloadAttestation voted
  | envelope _ _ accepted ih => exact ih.envelope accepted
  | invalidPayload _ removed ih => exact ih.invalidPayload removed

/-- The state of a block sits at its slot, and has its header but for the state root. -/
private def BlockStateAgrees (block : BeaconBlock preset fork)
    (state : BeaconState preset fork) : Prop :=
  state.slot = block.slot ∧ state.latestBlockHeader.slot = block.slot ∧
    state.latestBlockHeader.proposerIndex = block.proposerIndex ∧
    state.latestBlockHeader.parentRoot = block.parentRoot ∧
    SszType.hashTreeRoot block.body = .ok state.latestBlockHeader.bodyRoot

/-- The facts of each root, with the header agreement when the anchor state agrees. -/
private structure RootSound (anchorBlock : BeaconBlock preset fork) (anchored : Prop)
    (store : Store preset fork) : Prop where
  /-- The store keeps a state exactly at the roots where it keeps a block. -/
  keys : ∀ root, store.blockStates.contains root = store.blocks.contains root
  /-- Each kept block sits at its own root, with a state of the state root that it names. -/
  held : ∀ ⦃root : Root⦄ ⦃block : BeaconBlock preset fork⦄,
    store.blocks[root]? = some block →
    ∃ state : BeaconState preset fork, store.blockStates[root]? = some state ∧
      SszType.hashTreeRoot block = .ok root ∧ SszType.hashTreeRoot state = .ok block.stateRoot ∧
      (anchored → BlockStateAgrees block state) ∧
      -- Each block other than the anchor block has its own bid in its state.
      (block ≠ anchorBlock → ∀ gloas : .glamsterdam ≤ fork,
        state.latestExecutionPayloadBid gloas =
          (block.body.signedExecutionPayloadBid gloas).message)

/-- The store built from the anchor keeps the facts of each root. -/
private theorem rootSound_anchor
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    RootSound anchorBlock (BlockStateAgrees anchorBlock anchorState) store := by
  have reachable : Reachable config anchorState anchorBlock store := .anchor made
  refine ⟨fun root => ?_, fun root block found => ?_⟩
  · cases heldState : store.blockStates[root]? with
    | none =>
      cases held : store.blocks[root]? with
      | none => simp [Std.TreeMap.contains_eq_isSome_getElem?, heldState, held]
      | some block =>
        obtain ⟨state, kept, -⟩ := reachable.blockStatesFromParents held
        rw [heldState] at kept
        cases kept
    | some state =>
      obtain ⟨block, held⟩ := reachable.known_of_blockState heldState
      simp [Std.TreeMap.contains_eq_isSome_getElem?, heldState, held]
  · obtain ⟨state, heldState, -⟩ := reachable.blockStatesFromParents found
    refine ⟨state, heldState, reachable.root found,
      reachable.blockState_root found heldState, fun agrees => ?_,
      reachable.blockState_latestBid found heldState⟩
    obtain ⟨anchorSlot, anchorHeader⟩ := agrees
    exact reachable.blockState_latestBlockHeader anchorSlot.symm anchorHeader found heldState

/-- A step that keeps the blocks and their states keeps the facts of each root. -/
private theorem RootSound.of_quiet {anchored : Prop} (sound : RootSound anchorBlock anchored store)
    (quiet : store.QuietStep after) : RootSound anchorBlock anchored after := by
  refine ⟨fun root => ?_, fun root block found => ?_⟩
  · rw [quiet.blocks, quiet.blockStates]
    exact sound.keys root
  · rw [quiet.blocks] at found
    obtain ⟨state, heldState, rest⟩ := sound.held found
    exact ⟨state, quiet.blockStates ▸ heldState, rest⟩

/-- A removal keeps or drops each root with its block and its state, so it keeps the facts. -/
private theorem RootSound.onInvalidPayload {anchored : Prop}
    (sound : RootSound anchorBlock anchored store)
    {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    RootSound anchorBlock anchored after := by
  have each := onInvalidPayload_blocks_blockStates invalidated
  refine ⟨fun root => ?_, fun root block found => ?_⟩
  · have keys := sound.keys root
    rcases each root with ⟨blocks, states⟩ | ⟨blocks, states⟩
    · simp only [Std.TreeMap.contains_eq_isSome_getElem?, blocks, states] at keys ⊢
      exact keys
    · simp [Std.TreeMap.contains_eq_isSome_getElem?, blocks, states]
  · rcases each root with ⟨blocks, states⟩ | ⟨blocks, -⟩
    · rw [blocks] at found
      obtain ⟨state, heldState, rest⟩ := sound.held found
      exact ⟨state, states ▸ heldState, rest⟩
    · rw [blocks] at found
      cases found

/-- A new block enters with the state after it, which has its root, slot and header. -/
private theorem RootSound.onBlock {anchored : Prop} (sound : RootSound anchorBlock anchored store)
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    RootSound anchorBlock anchored after := by
  rcases onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, pre,
    state, -, transition, states⟩
  · subst same
    exact sound
  have slot := (stateTransition_slot transition).2
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have rooted : SszType.hashTreeRoot run.result = .ok signed.message.stateRoot :=
    run.block.rootOk rfl
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  refine ⟨fun root => ?_, fun root block found => ?_⟩
  · rw [blocks, states, Std.TreeMap.contains_insert, Std.TreeMap.contains_insert, sound.keys]
  · rw [blocks, getElem?_insert_root] at found
    rw [states, getElem?_insert_root]
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      subst found same
      refine ⟨run.result, rfl, hashed, rooted, fun _ => ⟨slot, ?_⟩,
        fun _ gloas => latestExecutionPayloadBid_processBlock gloas run.block.processedOk⟩
      simp only [StateTransitionRun.result] at header ⊢
      rw [header]
      exact ⟨rfl, rfl, rfl, bodyRooted⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact sound.held found

/-- Each store reached with invalid payload removals keeps the facts of each root. -/
private theorem ReachableWithInvalidPayloads.rootSound
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store) :
    RootSound anchorBlock (BlockStateAgrees anchorBlock anchorState) store := by
  induction reachable with
  | anchor made => exact rootSound_anchor made
  | tick _ ticked ih => exact ih.of_quiet (.of_onTick ticked)
  | block _ added ih => exact ih.onBlock added
  | attestation _ attested ih => exact ih.of_quiet (.of_onAttestation attested)
  | attesterSlashing _ slashed ih => exact ih.of_quiet (.of_onAttesterSlashing slashed)
  | payloadAttestation _ voted ih => exact ih.of_quiet (.of_onPayloadAttestationMessage voted)
  | envelope _ accepted ih => exact ih.of_quiet (.of_onExecutionPayloadEnvelope accepted)
  | invalidPayload _ invalidated ih => exact ih.onInvalidPayload invalidated

/-- The store keeps a state at a root exactly when it keeps a block there. -/
theorem ReachableWithInvalidPayloads.blockStates_contains
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- Any root.
    (root : Root) :
    -- The state map holds `root` exactly when the block map holds it.
    store.blockStates.contains root = store.blocks.contains root :=
  reachable.rootSound.keys root

/-- The store keeps a block at each root where it keeps a state. -/
theorem ReachableWithInvalidPayloads.known_of_blockState
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- The store knows a block at `root`.
    ∃ block, store.blocks[root]? = some block := by
  have keys := reachable.blockStates_contains root
  rw [Std.TreeMap.contains_eq_isSome_getElem?, held,
    Std.TreeMap.contains_eq_isSome_getElem?] at keys
  exact Option.isSome_iff_exists.mp keys.symm

/-- Each kept block sits at its own root, with a state of the state root that it names. -/
theorem ReachableWithInvalidPayloads.exists_blockState
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block) :
    -- The store holds a state at `root`.
    ∃ state : BeaconState preset fork, store.blockStates[root]? = some state ∧
      -- The block hashes to `root`.
      SszType.hashTreeRoot block = .ok root ∧
      -- The state hashes to the state root that the block names.
      SszType.hashTreeRoot state = .ok block.stateRoot := by
  obtain ⟨state, stored, rooted, stated, -⟩ := reachable.rootSound.held found
  exact ⟨state, stored, rooted, stated⟩

/-- The state kept for a known block sits at its slot, with its header but for the state root. -/
theorem ReachableWithInvalidPayloads.blockState_latestBlockHeader
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest header of the anchor state matches the anchor block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state) :
    -- The state is at the slot of the block.
    state.slot = block.slot ∧
      -- The latest header has the slot of the block.
      state.latestBlockHeader.slot = block.slot ∧
      -- It has the proposer of the block.
      state.latestBlockHeader.proposerIndex = block.proposerIndex ∧
      -- It has the parent root of the block.
      state.latestBlockHeader.parentRoot = block.parentRoot ∧
      -- Its body root is the root of the body of the block.
      SszType.hashTreeRoot block.body = .ok state.latestBlockHeader.bodyRoot := by
  obtain ⟨kept, keptStored, -, -, agrees, -⟩ := reachable.rootSound.held found
  rw [stored, Option.some.injEq] at keptStored
  subst keptStored
  exact agrees ⟨anchorSlot.symm, anchorHeader⟩

/-- From Gloas the state of each kept block but the anchor block holds the bid of that block. -/
theorem ReachableWithInvalidPayloads.blockState_latestBid
    -- The handlers may remove invalid payloads between imports.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows the block at this root.
    (found : store.blocks[root]? = some block)
    -- The store holds the state at the same root.
    (stored : store.blockStates[root]? = some state)
    -- The anchor state need not hold the bid of the anchor block.
    (other : block ≠ anchorBlock)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest bid is the one in the block.
    state.latestExecutionPayloadBid gloas =
      (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨kept, keptStored, -, -, -, bid⟩ := reachable.rootSound.held found
  rw [stored, Option.some.injEq] at keptStored
  subst keptStored
  exact bid other gloas

/-! ## The links of the blocks, with removals -/

/-- A block at or before the slot of every known block. -/
private def LowBlock (store : Store preset fork) (block : BeaconBlock preset fork) : Prop :=
  ∀ (root : Root) (other : BeaconBlock preset fork), store.blocks[root]? = some other →
    block.slot ≤ other.slot

/-- The links of the blocks, where the orphan parent root may name a known block.

A child of that root may then sit lowest instead of above its parent. -/
private structure LowLinked (store : Store preset fork) (orphanParent : Root) : Prop where
  /-- Each state belongs to a known block, at or after the slot of that block. -/
  stateAfter : ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state →
      ∃ block, store.blocks[root]? = some block ∧ block.slot ≤ state.slot
  /-- A known block with an unknown parent names the orphan parent root and sits lowest. -/
  orphan : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent ∧ LowBlock store block
  /-- A known parent sits below its child, or the child names the orphan parent and sits lowest. -/
  parentsBelow : ∀ (root : Root) (block parent : BeaconBlock preset fork),
    store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
      parent.slot < block.slot ∨ (block.parentRoot = orphanParent ∧ LowBlock store block)

/-- A store with the same blocks and states keeps the links. -/
private theorem LowLinked.of_maps {orphanParent : Root} (linked : LowLinked store orphanParent)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    LowLinked after orphanParent := by
  obtain ⟨stateAfter, orphan, parentsBelow⟩ := linked
  refine ⟨?_, ?_, ?_⟩ <;> unfold LowBlock at * <;> rw [blocks] <;> try rw [states]
  all_goals assumption

/-- The store built from the anchor is linked under the parent root of the anchor. -/
private theorem lowLinked_getForkchoiceStore
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    LowLinked store anchorBlock.parentRoot := by
  obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
  -- The only known block is the anchor block.
  have only : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      b = anchorBlock := by
    intro r b found
    rw [blocks, getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      exact found.symm
    · simp [same] at found
  have low : LowBlock store anchorBlock := fun r o found => by
    rw [only r o found]
    exact UInt64.le_refl _
  refine ⟨fun r s found => ?_, fun r b found _ => ?_, fun r b _ found _ => ?_⟩
  · rw [states, getElem?_insert_root] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      refine ⟨anchorBlock, ?_, found ▸ anchorSlot⟩
      rw [blocks, getElem?_insert_root]
      simp [same]
    · simp [same] at found
  · rw [only r b found]
    exact ⟨rfl, low⟩
  · rw [only r b found]
    exact .inr ⟨rfl, low⟩

/-- A new block with its state, on a known state at an earlier slot, keeps the links. -/
private theorem LowLinked.insert {orphanParent : Root} {root : Root}
    {block : BeaconBlock preset fork} {pre state : BeaconState preset fork}
    -- The store before is linked.
    (linked : LowLinked store orphanParent)
    -- The store knows no block at the new root.
    (new : store.blocks[root]? = none)
    -- The store holds the state `pre` at the parent root of the new block.
    (parentState : store.blockStates[block.parentRoot]? = some pre)
    -- That state sits at an earlier slot than the new block.
    (earlier : pre.slot < block.slot)
    -- The new state sits at the slot of the new block.
    (atSlot : state.slot = block.slot)
    -- The store after adds the new block at the new root.
    (blocks : after.blocks = store.blocks.insert root block)
    -- It adds the new state at the same root.
    (states : after.blockStates = store.blockStates.insert root state) :
    -- Then the store after is linked.
    LowLinked after orphanParent := by
  obtain ⟨parent, parentFound, parentLe⟩ := linked.stateAfter _ _ parentState
  have parentNe : block.parentRoot ≠ root := fun same => by
    rw [same, new] at parentFound
    cases parentFound
  have parentBelow := UInt64.lt_of_le_of_lt parentLe earlier
  -- A lowest block stays lowest, since the new block sits above a known parent.
  have stays : ∀ b, LowBlock store b → LowBlock after b := by
    intro b low r o found
    rw [blocks, getElem?_insert_root] at found
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      exact UInt64.le_of_lt (UInt64.lt_of_le_of_lt (low _ _ parentFound) parentBelow)
    · simp only [same, ↓reduceIte] at found
      exact low r o found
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
        exact (linked.orphan r b found unknown).imp_right (stays b)
  · rw [blocks, getElem?_insert_root] at found parentOf
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp only [Ne.symm parentNe, ↓reduceIte, parentFound, Option.some.injEq] at parentOf
      subst parentOf
      exact .inl parentBelow
    · simp only [same, ↓reduceIte] at found
      by_cases hits : root = b.parentRoot
      · obtain ⟨orphaned, low⟩ := linked.orphan r b found (hits ▸ new)
        exact .inr ⟨orphaned, stays b low⟩
      · simp only [hits, ↓reduceIte] at parentOf
        exact (linked.parentsBelow r b p found parentOf).imp_right (·.imp_right (stays b))

/-- A removal of an invalid payload keeps the links. -/
private theorem LowLinked.onInvalidPayload {orphanParent : Root} {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} (linked : LowLinked store orphanParent)
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    LowLinked after orphanParent := by
  have each := onInvalidPayload_blocks_blockStates invalidated
  -- Each kept block was known with the same value.
  have before : ∀ {r : Root} {b : BeaconBlock preset fork}, after.blocks[r]? = some b →
      store.blocks[r]? = some b := by
    intro r b found
    rcases each r with ⟨kept, -⟩ | ⟨dropped, -⟩
    · rw [← kept]
      exact found
    · rw [dropped] at found
      cases found
  have stays : ∀ b, LowBlock store b → LowBlock after b :=
    fun b low r o found => low r o (before found)
  refine ⟨fun r s found => ?_, fun r b found unknown => ?_, fun r b p found parentOf => ?_⟩
  · rcases each r with ⟨keptBlocks, keptStates⟩ | ⟨-, droppedStates⟩
    · rw [keptStates] at found
      rw [keptBlocks]
      exact linked.stateAfter r s found
    · rw [droppedStates] at found
      cases found
  · rcases parentBefore : store.blocks[b.parentRoot]? with _ | p
    · exact (linked.orphan r b (before found) parentBefore).imp_right (stays b)
    · rcases linked.parentsBelow r b p (before found) parentBefore with lower | orphaned
      · rw [parent_of_onInvalidPayload invalidated found parentBefore lower] at unknown
        cases unknown
      · exact orphaned.imp_right (stays b)
  · exact (linked.parentsBelow r b p (before found) (before parentOf)).imp_right
      (·.imp_right (stays b))

/-- A store reached with removals is linked under the parent root of the anchor.

A removal may drop a block at that root, so the links keep the lowest blocks in both cases. -/
private theorem ReachableWithInvalidPayloads.lowLinked
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    LowLinked store anchorBlock.parentRoot := by
  induction reachable with
  | anchor made => exact lowLinked_getForkchoiceStore made anchorSlot
  | tick _ ticked ih =>
    exact ih.of_maps (QuietStep.of_onTick ticked).blocks (QuietStep.of_onTick ticked).blockStates
  | block _ added ih =>
    rcases onBlock_same_or_insert added with same | ⟨_, -, new, blocks, inserted⟩
    · exact same ▸ ih
    obtain ⟨pre, state, parentState, transition, states⟩ := inserted
    obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
    exact ih.insert new parentState earlier atSlot blocks states
  | attestation _ attested ih =>
    exact ih.of_maps (QuietStep.of_onAttestation attested).blocks
      (QuietStep.of_onAttestation attested).blockStates
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (QuietStep.of_onAttesterSlashing slashed).blocks
      (QuietStep.of_onAttesterSlashing slashed).blockStates
  | payloadAttestation _ voted ih =>
    exact ih.of_maps (QuietStep.of_onPayloadAttestationMessage voted).blocks
      (QuietStep.of_onPayloadAttestationMessage voted).blockStates
  | envelope _ accepted ih =>
    exact ih.of_maps (QuietStep.of_onExecutionPayloadEnvelope accepted).blocks
      (QuietStep.of_onExecutionPayloadEnvelope accepted).blockStates
  | invalidPayload _ invalidated ih => exact ih.onInvalidPayload invalidated

/-- With removals, each known parent sits at an earlier slot than its child. -/
theorem ReachableWithInvalidPayloads.parentsBelow
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) :
    -- Then each known parent sits at a lower slot than its child.
    store.ParentsBelow := by
  intro r b p found parentOf
  rcases (reachable.lowLinked anchorSlot).parentsBelow r b p found parentOf with
    lower | orphaned
  · exact lower
  · rw [orphaned.1, unknown] at parentOf
    cases parentOf

/-- With removals, a known block whose parent is unknown sits at or below every known block. -/
theorem ReachableWithInvalidPayloads.orphans_le
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {root other : Root}
    {block otherBlock : BeaconBlock preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store knows no block at the parent root of `block`.
    (orphan : store.blocks[block.parentRoot]? = none)
    -- The store knows `otherBlock` at `other`.
    (otherFound : store.blocks[other]? = some otherBlock) :
    -- Then `block` sits at or before the slot of `otherBlock`.
    block.slot ≤ otherBlock.slot :=
  ((reachable.lowLinked anchorSlot).orphan root block found orphan).2 other otherBlock otherFound

/-- With removals, the store is linked under the anchor's parent root if it knows no block there. -/
theorem ReachableWithInvalidPayloads.linked_of_unknown
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) :
    -- Then the store is linked under that root.
    store.Linked anchorBlock.parentRoot :=
  ⟨(reachable.lowLinked anchorSlot).stateAfter,
    fun r b found orphan => ((reachable.lowLinked anchorSlot).orphan r b found orphan).1,
    reachable.parentsBelow anchorSlot unknown⟩

/-- With removals, the store is linked under the anchor's parent root, unless it knows that root. -/
theorem ReachableWithInvalidPayloads.linked
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    -- Then the store is linked under the parent root of the anchor, or knows a block there.
    store.Linked anchorBlock.parentRoot ∨ store.blocks.contains anchorBlock.parentRoot := by
  rcases known : store.blocks[anchorBlock.parentRoot]? with _ | b
  · exact .inl (reachable.linked_of_unknown anchorSlot known)
  · exact .inr (by simp [Std.TreeMap.contains_eq_isSome_getElem?, known])

/-! ## The chain that survives removals -/

/-- Each surviving block other than the anchor keeps an earlier parent.

From Gloas the parent's payload is verified if the block builds on it. -/
theorem ReachableWithInvalidPayloads.parent_of_ne_anchor
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store knows the block.
    (found : store.blocks[root]? = some block)
    -- The block differs from the anchor block.
    (other : block ≠ anchorBlock) :
    -- The store knows its parent at an earlier slot.
    ∃ parent, store.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot ∧
      -- From Gloas the store has verified the parent's payload if the block builds on it.
      ∀ gloas : .glamsterdam ≤ fork, parentPayloadStatus block parent = .full →
        store.isPayloadVerified gloas block.parentRoot = true := by
  let linked (s : Store preset fork) :=
    ∃ parent, s.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot ∧
      ∀ gloas : .glamsterdam ≤ fork, parentPayloadStatus block parent = .full →
        s.isPayloadVerified gloas block.parentRoot = true
  -- A step that keeps the blocks and the verified payloads preserves the link.
  have quiet {s t : Store preset fork} (step : QuietStep s t)
      (kept : ∀ (g : .glamsterdam ≤ fork) r, s.isPayloadVerified g r = true →
        t.isPayloadVerified g r = true)
      (known : t.blocks[root]? = some block)
      (ih : s.blocks[root]? = some block → linked s) : linked t := by
    rw [step.blocks] at known
    obtain ⟨parent, held, lower, verified⟩ := ih known
    exact ⟨parent, step.blocks ▸ held, lower, fun g full => kept g _ (verified g full)⟩
  change linked store
  induction reachable with
  | anchor made =>
    obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    split at found
    · exact absurd (Option.some.inj found).symm other
    · simp at found
  | tick _ ticked ih =>
    exact quiet (.of_onTick ticked)
      (fun g _ v => by simpa only [isPayloadVerified, onTick_payloads ticked g] using v) found ih
  | attestation _ attested ih =>
    exact quiet (.of_onAttestation attested)
      (fun g _ v => by simpa only [isPayloadVerified, onAttestation_payloads attested g] using v)
      found ih
  | attesterSlashing _ slashed ih =>
    exact quiet (.of_onAttesterSlashing slashed) (fun g _ v => by
      simpa only [isPayloadVerified, onAttesterSlashing_payloads slashed g] using v) found ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | envelope _ accepted ih =>
    exact quiet (.of_onExecutionPayloadEnvelope accepted) (fun _ r v =>
      (onExecutionPayloadEnvelope_isPayloadVerified_iff accepted r).mpr (.inl v)) found ih
  | block prev added ih =>
    rcases onBlock_same_or_insert added with rfl |
      ⟨newRoot, hashed, fresh, blocks, _, _, parentState, transition, -⟩
    · exact ih found
    rw [blocks, getElem?_insert_root] at found
    split at found
    · -- A fresh block passed the parent check and sits above the state of its parent.
      cases found
      obtain ⟨parent, held, le⟩ := (prev.lowLinked anchorSlot).stateAfter _ _ parentState
      refine ⟨parent, onBlock_blocks_of_found added held,
        UInt64.lt_of_le_of_lt le (stateTransition_slot transition).1, fun g full => ?_⟩
      have checked := onBlock_validateParentPayload hashed
        (by simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]) added
      obtain ⟨_, same, verified⟩ := (validateParentPayload_ok_iff g).mp checked
      rw [held, Option.some.injEq] at same
      simpa only [isPayloadVerified, onBlock_payloads added g] using verified (same ▸ full)
    · obtain ⟨parent, held, lower, verified⟩ := ih found
      refine ⟨parent, onBlock_blocks_of_found added held, lower, fun g full => ?_⟩
      simpa only [isPayloadVerified, onBlock_payloads added g] using verified g full
  | invalidPayload _ removed ih =>
    rcases onInvalidPayload_blocks_blockStates removed root with ⟨kept, -⟩ | ⟨dropped, -⟩
    · obtain ⟨parent, held, lower, verified⟩ := ih (kept.symm.trans found)
      exact ⟨parent, parent_of_onInvalidPayload removed found held lower, lower, fun g full =>
        parentVerified_of_onInvalidPayload removed found held lower full (verified g full)⟩
    · rw [dropped] at found
      cases found

/-- Each non-anchor block passed the slashing check and ran from the stored parent state. -/
theorem ReachableWithInvalidPayloads.transition_of_ne_anchor
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block at this root.
    (found : store.blocks[root]? = some block)
    -- It holds the state at the same root.
    (held : store.blockStates[root]? = some state)
    -- The block differs from the anchor, which need not have passed admission.
    (other : block ≠ anchorBlock) :
    -- The block passed the attester slashing check (EIP-8560, §Blocks).
    attesterSlashingsAllowed config block = true ∧
      -- The signed block carries this message.
      ∃ pre checks engine, ∃ signed : SignedBeaconBlock preset fork, signed.message = block ∧
        -- The store still holds the state from which the transition ran.
        store.blockStates[block.parentRoot]? = some pre ∧
        -- The transition checked the state root and gave the stored state.
        stateTransition config checks engine pre signed true = .ok state := by
  revert found held
  induction reachable with
  | anchor made =>
    intro found _
    obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    split at found
    · exact absurd (Option.some.inj found).symm other
    · simp at found
  | tick _ ticked ih =>
    have step := QuietStep.of_onTick ticked
    simpa only [step.blocks, step.blockStates] using ih
  | attestation _ attested ih =>
    have step := QuietStep.of_onAttestation attested
    simpa only [step.blocks, step.blockStates] using ih
  | attesterSlashing _ slashed ih =>
    have step := QuietStep.of_onAttesterSlashing slashed
    simpa only [step.blocks, step.blockStates] using ih
  | payloadAttestation _ voted ih =>
    have step := QuietStep.of_onPayloadAttestationMessage voted
    simpa only [step.blocks, step.blockStates] using ih
  | envelope _ accepted ih =>
    have step := QuietStep.of_onExecutionPayloadEnvelope accepted
    simpa only [step.blocks, step.blockStates] using ih
  | block prev added ih =>
    -- A known root bypasses validation and leaves both maps unchanged.
    rcases onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
    · exact ih
    intro found held
    rw [run.blocks, getElem?_insert_root] at found
    split at found
    · rename_i same
      cases found
      rw [run.blockStates, getElem?_insert_root, ite_eq_left same, Option.some.injEq] at held
      subst state
      obtain ⟨pre, stored, transition⟩ := run.parentState
      obtain ⟨_, parent⟩ := prev.known_of_blockState stored
      exact ⟨validateOnBlock_attesterSlashingsAllowed run.validOk, pre, _, _, _, rfl,
        (onBlock_blockStates_of_found added parent).trans stored, transition⟩
    · -- Inserting a different block keeps both endpoints of the old transition.
      rw [onBlock_blockStates_of_found added found] at held
      obtain ⟨ok, pre, checks, engine, signed, message, stored, transition⟩ := ih found held
      obtain ⟨_, parent⟩ := prev.known_of_blockState stored
      exact ⟨ok, pre, checks, engine, signed, message,
        (onBlock_blockStates_of_found added parent).trans stored, transition⟩
  | invalidPayload prev removed ih =>
    intro found held
    -- A surviving child keeps its parent, and each kept root keeps its state.
    have next := ReachableWithInvalidPayloads.invalidPayload prev removed
    obtain ⟨_, parent, -⟩ := next.parent_of_ne_anchor anchorSlot found other
    obtain ⟨blocks, states⟩ := (onInvalidPayload_blocks_blockStates removed root).resolve_right
      (fun dropped => by simp [found] at dropped)
    obtain ⟨-, kept⟩ := (onInvalidPayload_blocks_blockStates removed block.parentRoot).resolve_right
      (fun dropped => by simp [parent] at dropped)
    rw [kept]
    exact ih (blocks.symm.trans found) (states.symm.trans held)

/-- If any block survives, the anchor block survives at or below it. -/
theorem ReachableWithInvalidPayloads.anchor_of_known
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store knows a block.
    (found : store.blocks[root]? = some block) :
    -- The anchor block sits at or below that block.
    anchorBlock.slot ≤ block.slot ∧
      -- The store still holds the anchor block at its root.
      ∃ r, SszType.hashTreeRoot anchorBlock = .ok r ∧ store.blocks[r]? = some anchorBlock := by
  by_cases same : block = anchorBlock
  · subst block
    obtain ⟨_, -, hashed, -⟩ := reachable.exists_blockState found
    exact ⟨UInt64.le_refl _, root, hashed, found⟩
  -- Follow strictly earlier parents until the walk reaches the anchor.
  obtain ⟨parent, held, lower, -⟩ := reachable.parent_of_ne_anchor anchorSlot found same
  obtain ⟨le, known⟩ := reachable.anchor_of_known anchorSlot held
  exact ⟨UInt64.le_trans le (UInt64.le_of_lt lower), known⟩
termination_by block.slot.toNat
decreasing_by exact UInt64.lt_iff_toNat_lt.mp lower

/-! ## The hashes of the bids, with removals -/

/-- A removal of an invalid payload keeps the hashes of the bids of the states. -/
theorem StatesKeepBidHashes.onInvalidPayload {block : BeaconBlock preset fork}
    {latestValidHash : Option Hash32}
    -- Each state of the store names hashes of the bid of its block.
    (hashes : store.StatesKeepBidHashes)
    -- The removal takes `store` to `after`.
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    -- Then each state of `after` does too.
    after.StatesKeepBidHashes := by
  intro r s found
  rcases onInvalidPayload_blocks_blockStates invalidated r with
    ⟨keptBlocks, keptStates⟩ | ⟨-, droppedStates⟩
  · rw [keptStates] at found
    rw [keptBlocks]
    exact hashes found
  · rw [droppedStates] at found
    cases found

/-- With removals, each state names hashes of the bid of the block at its root. -/
theorem ReachableWithInvalidPayloads.statesKeepBidHashes
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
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
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    -- Then each kept state names hashes of the bid of the block at its root in the same way.
    store.StatesKeepBidHashes := by
  induction reachable with
  | anchor made =>
    intro r s found
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      exact ⟨anchorBlock, rfl, found ▸ anchorHashes⟩
    · simp [same] at found
  | tick _ ticked ih =>
    exact ih.of_maps (QuietStep.of_onTick ticked).blocks (QuietStep.of_onTick ticked).blockStates
  | block _ added ih => exact ih.onBlock added
  | attestation _ attested ih =>
    exact ih.of_maps (QuietStep.of_onAttestation attested).blocks
      (QuietStep.of_onAttestation attested).blockStates
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (QuietStep.of_onAttesterSlashing slashed).blocks
      (QuietStep.of_onAttesterSlashing slashed).blockStates
  | payloadAttestation _ voted ih =>
    exact ih.of_maps (QuietStep.of_onPayloadAttestationMessage voted).blocks
      (QuietStep.of_onPayloadAttestationMessage voted).blockStates
  | envelope _ accepted ih =>
    exact ih.of_maps (QuietStep.of_onExecutionPayloadEnvelope accepted).blocks
      (QuietStep.of_onExecutionPayloadEnvelope accepted).blockStates
  | invalidPayload _ invalidated ih => exact ih.onInvalidPayload invalidated

/-- The links of the bids, for the blocks that do not name the orphan parent root. -/
private def LinkedBidsOff (store : Store preset fork) (orphanParent : Root) : Prop :=
  ∀ (root : Root) (block parent : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = some parent → block.parentRoot ≠ orphanParent →
      ∀ gloas : .glamsterdam ≤ fork,
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∨
          (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash

/-- A store whose known blocks all appear, unchanged, in a linked store is linked too. -/
private theorem LinkedBidsOff.mono {orphanParent : Root}
    (linked : LinkedBidsOff store orphanParent)
    (kept : ∀ (root : Root) (block : BeaconBlock preset fork), after.blocks[root]? = some block →
      store.blocks[root]? = some block) : LinkedBidsOff after orphanParent :=
  fun root block parent found parentFound =>
    linked root block parent (kept _ _ found) (kept _ _ parentFound)

/-- A block keeps the links, when each orphan names the orphan parent root.

The store after the block may know that root. -/
private theorem LinkedBidsOff.onBlock {orphanParent : Root} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (linked : LinkedBidsOff store orphanParent) (hashes : store.StatesKeepBidHashes)
    (orphan : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      store.blocks[block.parentRoot]? = none → block.parentRoot = orphanParent)
    (added : store.onBlock config checks sources signed = .ok after) :
    LinkedBidsOff after orphanParent := by
  rcases onBlock_same_or_insert added with
    same | ⟨blockRoot, -, new, blocks, pre, state, parentState, transition, -⟩
  · exact same ▸ linked
  intro r b p found parentFound notOrphan gloas
  rw [blocks, getElem?_insert_root] at found parentFound
  by_cases isNew : blockRoot = r
  · simp only [isNew, ↓reduceIte, Option.some.injEq] at found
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
      exact absurd (orphan r b found (by rw [← newParent]; exact new)) notOrphan
    · simp only [newParent, ↓reduceIte] at parentFound
      exact linked r b p found parentFound notOrphan gloas

/-- With removals, the bids are linked off the parent root of the anchor. -/
private theorem ReachableWithInvalidPayloads.linkedBidsOff
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state names hashes of the bid of the anchor block.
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
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)) :
    -- Then the bids are linked for each block that does not name the anchor's parent root.
    LinkedBidsOff store anchorBlock.parentRoot := by
  induction reachable with
  | @anchor anchored made =>
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    intro r b p found parentFound _ _
    -- The only known block is the anchor block.
    have only : ∀ {r : Root} {b : BeaconBlock preset fork}, anchored.blocks[r]? = some b →
        b = anchorBlock := by
      intro r b found
      rw [blocks, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        exact found.symm
      · simp [same] at found
    rw [only found, only parentFound]
    exact .inr rfl
  | tick _ ticked ih => exact ih.mono fun _ _ f => (QuietStep.of_onTick ticked).blocks ▸ f
  | block prev added ih =>
    exact ih.onBlock (prev.statesKeepBidHashes anchorHashes)
      (fun r b f u => ((prev.lowLinked anchorSlot).orphan r b f u).1) added
  | attestation _ attested ih =>
    exact ih.mono fun _ _ f => (QuietStep.of_onAttestation attested).blocks ▸ f
  | attesterSlashing _ slashed ih =>
    exact ih.mono fun _ _ f => (QuietStep.of_onAttesterSlashing slashed).blocks ▸ f
  | payloadAttestation _ voted ih =>
    exact ih.mono fun _ _ f => (QuietStep.of_onPayloadAttestationMessage voted).blocks ▸ f
  | envelope _ accepted ih =>
    exact ih.mono fun _ _ f => (QuietStep.of_onExecutionPayloadEnvelope accepted).blocks ▸ f
  | invalidPayload _ invalidated ih =>
    refine ih.mono fun r b found => ?_
    rcases onInvalidPayload_blocks_blockStates invalidated r with ⟨kept, -⟩ | ⟨dropped, -⟩
    · rw [← kept]
      exact found
    · rw [dropped] at found
      cases found

/-- From Gloas, with removals, a block with a known parent builds on a hash of the parent's bid. -/
theorem ReachableWithInvalidPayloads.linkedBids
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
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
    -- The parent root of the anchor names no known block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none) :
    -- Then from Gloas each known block with a known parent builds on a hash of the parent's bid.
    store.LinkedBids := fun r b p found parentFound =>
  reachable.linkedBidsOff anchorSlot anchorHashes r b p found parentFound fun same => by
    rw [same, unknown] at parentFound
    cases parentFound

end Store

end EthLib.Consensus
