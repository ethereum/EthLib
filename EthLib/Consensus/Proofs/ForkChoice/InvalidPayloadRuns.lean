module

public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the stores that the handlers reach with invalid payload removals

Such a store takes every step of a reachable store, and drops an invalid payload at any point.

A removal may name any block and any hash, so these runs include each run of these handlers.

Such a store keeps a state exactly at the roots where it keeps a block.

Each kept block sits at its own root, and its state has the state root that the block names.

From Gloas the state of each kept block but the anchor block holds the bid of that block.

The same facts hold for runs that also restrict the sources of each data check.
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

/-- From Gloas each surviving non-anchor block has its own bid in its state. -/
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

end Store

end EthLib.Consensus
