module

public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the stores that the handlers reach with invalid payload removals

Such a store takes every step of a reachable store, and drops an invalid payload at any point.

A removal may name any block and any hash, so these runs include each run of these handlers.

Such a store keeps a state exactly at the roots where it keeps a block.

Its blocks and its states are all of the anchor's fork.

Each kept block sits at its own root, and its state has the state root that the block names.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace Store

/-- A store that the handlers build from an anchor, with invalid payloads removed at any point. -/
inductive ReachableWithInvalidPayloads (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Store preset → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ReachableWithInvalidPayloads config anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset} {timeMs : UInt64} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onTick config timeMs = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {source : AttestationSource fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onAttestation config checks attestation source = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork}
      {isFromBlock : Bool} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after
  /-- The store after removing an invalid payload and its descendants. -/
  | invalidPayload {store after : Store preset} {block : BeaconBlock preset fork}
      {latestValidHash : Option Hash32} :
    ReachableWithInvalidPayloads config anchorState anchorBlock store →
      store.onInvalidPayload block latestValidHash = .ok after →
      ReachableWithInvalidPayloads config anchorState anchorBlock after

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store after : Store preset}

/-- A reachable store is reachable with invalid payload removals, with none removed. -/
theorem ReachableAt.reachableWithInvalidPayloads
    (reachable : ReachableAt config anchorState anchorBlock store) :
    ReachableWithInvalidPayloads config anchorState anchorBlock store := by
  induction reachable with
  | anchor made => exact .anchor made
  | tick _ ticked ih => exact .tick ih ticked
  | block _ added ih => exact .block ih added
  | attestation _ attested ih => exact .attestation ih attested
  | attesterSlashing _ slashed ih => exact .attesterSlashing ih slashed
  | payloadAttestation _ voted ih => exact .payloadAttestation ih voted
  | envelope _ accepted ih => exact .envelope ih accepted

/-- The state of a block sits at its slot, and has its header but for the state root. -/
private def BlockStateAgrees (block : BeaconBlock preset fork)
    (state : BeaconState preset fork) : Prop :=
  state.slot = block.slot ∧ state.latestBlockHeader.slot = block.slot ∧
    state.latestBlockHeader.proposerIndex = block.proposerIndex ∧
    state.latestBlockHeader.parentRoot = block.parentRoot ∧
    SszType.hashTreeRoot block.body = .ok state.latestBlockHeader.bodyRoot

/-- The facts of each root, with the header agreement when the anchor state agrees. -/
private structure RootSound (fork : Fork) (anchored : Prop) (store : Store preset) : Prop where
  /-- The store keeps a state exactly at the roots where it keeps a block. -/
  keys : ∀ root, store.blockStates.contains root = store.blocks.contains root
  /-- Each kept state is a state of the anchor's fork. -/
  statesAt : ∀ ⦃root : Root⦄ ⦃state : ForkedBeaconState preset⦄,
    store.blockStates[root]? = some state → ∃ value : BeaconState preset fork, state = ⟨fork, value⟩
  /-- Each kept block is of the anchor's fork, at its own root, with a state of its state root. -/
  held : ∀ ⦃root : Root⦄ ⦃forked : ForkedBeaconBlock preset⦄,
    store.blocks[root]? = some forked →
    ∃ (block : BeaconBlock preset fork) (state : BeaconState preset fork), forked = ⟨fork, block⟩ ∧
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      SszType.hashTreeRoot block = .ok root ∧ SszType.hashTreeRoot state = .ok block.stateRoot ∧
      (anchored → BlockStateAgrees block state)

/-- The store built from the anchor keeps the facts of each root. -/
private theorem rootSound_anchor
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    RootSound fork (BlockStateAgrees anchorBlock anchorState) store := by
  have reachable : ReachableAt config anchorState anchorBlock store := .anchor made
  refine ⟨fun root => ?_, fun root state found => reachable.blockState_of_fork found,
    fun root forked found => ?_⟩
  · cases heldState : store.blockStates[root]? with
    | none =>
      cases held : store.blocks[root]? with
      | none => simp [Std.TreeMap.contains_eq_isSome_getElem?, heldState, held]
      | some forked =>
        obtain ⟨block, rfl⟩ := reachable.block_of_fork held
        obtain ⟨state, kept, -⟩ := reachable.blockStatesFromParents held
        rw [heldState] at kept
        cases kept
    | some state =>
      obtain ⟨block, held⟩ := reachable.known_of_blockState heldState
      simp [Std.TreeMap.contains_eq_isSome_getElem?, heldState, held]
  · obtain ⟨block, rfl⟩ := reachable.block_of_fork found
    obtain ⟨state, heldState, -⟩ := reachable.blockStatesFromParents found
    refine ⟨block, state, rfl, heldState, reachable.root found,
      reachable.blockState_root found heldState, fun agrees => ?_⟩
    obtain ⟨anchorSlot, anchorHeader⟩ := agrees
    exact reachable.blockState_latestBlockHeader anchorSlot.symm anchorHeader found heldState

/-- A step that keeps the blocks and their states keeps the facts of each root. -/
private theorem RootSound.of_quiet {anchored : Prop} (sound : RootSound fork anchored store)
    (quiet : QuietStep store after) : RootSound fork anchored after := by
  refine ⟨fun root => ?_, fun root state found => ?_, fun root forked found => ?_⟩
  · rw [quiet.blocks, quiet.blockStates]
    exact sound.keys root
  · rw [quiet.blockStates] at found
    exact sound.statesAt found
  · rw [quiet.blocks] at found
    obtain ⟨block, state, rfl, heldState, rest⟩ := sound.held found
    exact ⟨block, state, rfl, quiet.blockStates ▸ heldState, rest⟩

/-- A removal keeps or drops each root with its block and its state, so it keeps the facts. -/
private theorem RootSound.onInvalidPayload {anchored : Prop}
    (sound : RootSound fork anchored store)
    {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    RootSound fork anchored after := by
  have each := onInvalidPayload_blocks_blockStates invalidated
  refine ⟨fun root => ?_, fun root state found => ?_, fun root forked found => ?_⟩
  · have keys := sound.keys root
    rcases each root with ⟨blocks, states⟩ | ⟨blocks, states⟩
    · simp only [Std.TreeMap.contains_eq_isSome_getElem?, blocks, states] at keys ⊢
      exact keys
    · simp [Std.TreeMap.contains_eq_isSome_getElem?, blocks, states]
  · rcases each root with ⟨-, states⟩ | ⟨-, states⟩
    · rw [states] at found
      exact sound.statesAt found
    · rw [states] at found
      cases found
  · rcases each root with ⟨blocks, states⟩ | ⟨blocks, -⟩
    · rw [blocks] at found
      obtain ⟨block, state, rfl, heldState, rest⟩ := sound.held found
      exact ⟨block, state, rfl, states ▸ heldState, rest⟩
    · rw [blocks] at found
      cases found

/-- A new block enters with the state after it, which has its root, slot and header. -/
private theorem RootSound.onBlock {anchored : Prop} (sound : RootSound fork anchored store)
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    RootSound fork anchored after := by
  rcases onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, pre,
    state, preFound, across, states⟩
  · subst same
    exact sound
  -- Every state of the store is of the anchor's fork, so the slots cross no upgrade.
  obtain ⟨value, rfl⟩ := sound.statesAt preFound
  have transition := stateTransition_of_stateTransitionAcross across
  have slot := (stateTransition_slot transition).2
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have rooted : SszType.hashTreeRoot run.result = .ok signed.message.stateRoot :=
    run.block.rootOk rfl
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  refine ⟨fun root => ?_, fun root kept found => ?_, fun root forked found => ?_⟩
  · rw [blocks, states, Std.TreeMap.contains_insert, Std.TreeMap.contains_insert, sound.keys]
  · rw [states, getElem?_insert_root] at found
    split at found
    · exact ⟨_, (Option.some.inj found).symm⟩
    · exact sound.statesAt found
  · rw [blocks, getElem?_insert_root] at found
    rw [states, getElem?_insert_root]
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      subst found same
      refine ⟨signed.message, run.result, rfl, rfl, hashed, rooted, fun _ => ⟨slot, ?_⟩⟩
      simp only [StateTransitionRun.result] at header ⊢
      rw [header]
      exact ⟨rfl, rfl, rfl, bodyRooted⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact sound.held found

/-- Each store reached with invalid payload removals keeps the facts of each root. -/
private theorem ReachableWithInvalidPayloads.rootSound
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store) :
    RootSound fork (BlockStateAgrees anchorBlock anchorState) store := by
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

/-- Each kept block is a block of the anchor's fork. -/
theorem ReachableWithInvalidPayloads.block_of_fork
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {forked : ForkedBeaconBlock preset}
    -- The store knows `forked` at `root`.
    (found : store.blocks[root]? = some forked) :
    -- It is a block of the anchor's fork.
    ∃ block : BeaconBlock preset fork, forked = ⟨fork, block⟩ := by
  obtain ⟨block, -, same, -⟩ := reachable.rootSound.held found
  exact ⟨block, same⟩

/-- Each kept state is a state of the anchor's fork. -/
theorem ReachableWithInvalidPayloads.blockState_of_fork
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {state : ForkedBeaconState preset}
    -- The store holds `state` at `root`.
    (found : store.blockStates[root]? = some state) :
    -- It is a state of the anchor's fork.
    ∃ value : BeaconState preset fork, state = ⟨fork, value⟩ :=
  reachable.rootSound.statesAt found

/-- Each kept block sits at its own root, with a state of the state root that it names. -/
theorem ReachableWithInvalidPayloads.exists_blockState
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some ⟨fork, block⟩) :
    -- The store holds a state at `root`.
    ∃ state : BeaconState preset fork, store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The block hashes to `root`.
      SszType.hashTreeRoot block = .ok root ∧
      -- The state hashes to the state root that the block names.
      SszType.hashTreeRoot state = .ok block.stateRoot := by
  obtain ⟨kept, state, same, stored, rooted, stated, -⟩ := reachable.rootSound.held found
  cases same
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
    (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some ⟨fork, state⟩) :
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
  obtain ⟨kept, keptState, same, keptStored, -, -, agrees⟩ := reachable.rootSound.held found
  cases same
  rw [stored, Option.some.injEq, ForkedBeaconState.mk.injEq] at keptStored
  cases eq_of_heq keptStored.2
  exact agrees ⟨anchorSlot.symm, anchorHeader⟩

end Store

end EthLib.Consensus
