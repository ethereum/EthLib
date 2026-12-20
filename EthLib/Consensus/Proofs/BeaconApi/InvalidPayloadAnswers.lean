module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
import EthLib.Consensus.Proofs.BeaconApi.LightClientBootstrap
import EthLib.Consensus.Proofs.BeaconApi.StateQueries
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkSchedule
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: Beacon API answers by root stay sound under runs with invalid payloads

A store reached with `onInvalidPayload` at any point keeps a state at every root with a block.

State queries by state root return only states of that root, and miss iff no held block names it.

Served light client bootstraps start a light client, and the served roots are characterized.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace Store

/-- A store built from an anchor by the fork choice handlers and `onInvalidPayload`.

It has every step of a reachable store plus invalid payload removals at any point. -/
inductive ReachableWithInvalid (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Store preset fork → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset fork} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      ReachableWithInvalid config anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset fork} {timeMs : UInt64} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onTick config timeMs = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- The store after a signed block. -/
  | block {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- The store after an attestation, from the wire or from a block. -/
  | attestation {store after : Store preset fork} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {isFromBlock : Bool} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onAttestation config checks attestation isFromBlock = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- The store after an attester slashing. -/
  | attesterSlashing {store after : Store preset fork} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee. -/
  | payloadAttestation {store after : Store preset fork} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope. -/
  | envelope {store after : Store preset fork} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after
  /-- The store after removing an invalid payload and its descendants. -/
  | invalidPayload {store after : Store preset fork} {block : BeaconBlock preset fork}
      {latestValidHash : Option Hash32} :
    ReachableWithInvalid config anchorState anchorBlock store →
      store.onInvalidPayload block latestValidHash = .ok after →
      ReachableWithInvalid config anchorState anchorBlock after

end Store

namespace BeaconApi

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store after : Store preset fork}

/-- The post state of a block sits at its slot and matches its header fields except state root. -/
private def BlockStateAgrees (block : BeaconBlock preset fork)
    (state : BeaconState preset fork) : Prop :=
  state.slot = block.slot ∧ state.latestBlockHeader.slot = block.slot ∧
    state.latestBlockHeader.proposerIndex = block.proposerIndex ∧
    state.latestBlockHeader.parentRoot = block.parentRoot ∧
    SszType.hashTreeRoot block.body = .ok state.latestBlockHeader.bodyRoot

/-- Root-by-root soundness of a store, preserved by both block insertions and removals. -/
private structure RootSound (anchored : Prop) (store : Store preset fork) : Prop where
  keys : ∀ root, store.blockStates.contains root = store.blocks.contains root
  held : ∀ ⦃root : Root⦄ ⦃block : BeaconBlock preset fork⦄, store.blocks[root]? = some block →
    ∃ state : BeaconState preset fork, store.blockStates[root]? = some state ∧
      SszType.hashTreeRoot block = .ok root ∧ SszType.hashTreeRoot state = .ok block.stateRoot ∧
      (anchored → BlockStateAgrees block state)

/-- The anchor store is root-sound, with header agreement whenever the anchor agrees. -/
private theorem rootSound_anchor
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    RootSound (BlockStateAgrees anchorBlock anchorState) store := by
  have reachable : Store.Reachable config anchorState anchorBlock store := .anchor made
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
      stateRoot_blockStates reachable heldState found, fun agrees => ?_⟩
    obtain ⟨anchorSlot, anchorHeader⟩ := agrees
    exact reachable.blockState_latestBlockHeader anchorSlot.symm anchorHeader found heldState

/-- A quiet step that keeps the blocks and states preserves root soundness. -/
private theorem RootSound.of_quiet {anchored : Prop} (sound : RootSound anchored store)
    (quiet : store.QuietStep after) : RootSound anchored after := by
  refine ⟨fun root => ?_, fun root block found => ?_⟩
  · rw [quiet.blocks, quiet.blockStates]
    exact sound.keys root
  · rw [quiet.blocks] at found
    obtain ⟨state, heldState, rest⟩ := sound.held found
    exact ⟨state, quiet.blockStates ▸ heldState, rest⟩

/-- An invalid payload removal keeps or drops each root whole, so it preserves root soundness. -/
private theorem RootSound.onInvalidPayload {anchored : Prop} (sound : RootSound anchored store)
    {block : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    (invalidated : store.onInvalidPayload block latestValidHash = .ok after) :
    RootSound anchored after := by
  have each := Store.onInvalidPayload_blocks_blockStates invalidated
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

/-- A block insertion keeps root soundness via `stateTransition` and `latestBlockHeader`. -/
private theorem RootSound.onBlock {anchored : Prop} (sound : RootSound anchored store)
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    RootSound anchored after := by
  rcases Store.onBlock_same_or_insert added with same | ⟨blockRoot, hashed, -, blocks, pre,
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
      refine ⟨run.result, rfl, hashed, rooted, fun _ => ⟨slot, ?_⟩⟩
      simp only [StateTransitionRun.result] at header ⊢
      rw [header]
      exact ⟨rfl, rfl, rfl, bodyRooted⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact sound.held found

/-- Every store reached with invalid payload removals is root-sound. -/
private theorem rootSound_of_reachableWithInvalid
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store) :
    RootSound (BlockStateAgrees anchorBlock anchorState) store := by
  induction reachable with
  | anchor made => exact rootSound_anchor made
  | tick _ ticked ih => exact ih.of_quiet (.of_onTick ticked)
  | block _ added ih => exact ih.onBlock added
  | attestation _ attested ih => exact ih.of_quiet (.of_onAttestation attested)
  | attesterSlashing _ slashed ih => exact ih.of_quiet (.of_onAttesterSlashing slashed)
  | payloadAttestation _ voted ih => exact ih.of_quiet (.of_onPayloadAttestationMessage voted)
  | envelope _ accepted ih => exact ih.of_quiet (.of_onExecutionPayloadEnvelope accepted)
  | invalidPayload _ invalidated ih => exact ih.onInvalidPayload invalidated

/-- Under invalid payload runs, a store holds a post state at a root iff it holds a block there. -/
theorem blockStates_contains_eq_blocks_contains_of_reachableWithInvalid
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    -- Any block root queried in the store.
    (root : Root) :
    -- The state map holds `root` iff the block map holds `root`.
    store.blockStates.contains root = store.blocks.contains root :=
  (rootSound_of_reachableWithInvalid reachable).keys root

/-- Under invalid payload runs, each held block sits at its root with a state of its state root. -/
theorem block_and_state_of_reachableWithInvalid
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store holds `block` under `root`.
    (held : store.blocks[root]? = some block) :
    -- A post state sits at `root`, `block` hashes to `root`, and the state hashes to `stateRoot`.
    ∃ state : BeaconState preset fork, store.blockStates[root]? = some state ∧
      SszType.hashTreeRoot block = .ok root ∧
      SszType.hashTreeRoot state = .ok block.stateRoot := by
  obtain ⟨state, heldState, rooted, stated, -⟩ :=
    (rootSound_of_reachableWithInvalid reachable).held held
  exact ⟨state, heldState, rooted, stated⟩

/-- Under invalid payload runs, a state resolved by state root matches a held block of that root. -/
theorem stateRoot_resolveStateId_root_of_reachableWithInvalid
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    {root blockRoot : Root} {state : BeaconState preset fork}
    -- The state query by state root `root` resolves to `(blockRoot, state)`.
    (resolved : resolveStateId config store (.root root) = some (blockRoot, state)) :
    -- The resolved state hashes to `root`, and a held block at `blockRoot` names `root`.
    stateRoot state = .ok root ∧
      ∃ block : BeaconBlock preset fork, store.blocks[blockRoot]? = some block ∧
        block.stateRoot = root := by
  have sound := rootSound_of_reachableWithInvalid reachable
  simp only [resolveStateId, blockOfStateRoot, stateAfterBlock, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at resolved
  obtain ⟨found, ⟨⟨key, block⟩, hfind, rfl⟩, stateFound, eq⟩ := resolved
  have mem := List.mem_of_find?_eq_some hfind
  have hroot := List.find?_some hfind
  simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at mem
  obtain ⟨hst, pair⟩ := eq
  simp only [Prod.mk.injEq] at pair
  obtain ⟨rfl, rfl⟩ := pair
  obtain ⟨kept, heldState, -, stated, -⟩ := sound.held mem
  rw [hst, Option.some.injEq] at heldState
  subst heldState
  have hr : block.stateRoot = root := of_decide_eq_true hroot
  exact ⟨by simp [stateRoot, stated, hr], block, mem, hr⟩

/-- Under invalid payload runs, a state root misses iff no held block names that state root. -/
theorem resolveStateId_root_eq_none_iff_of_reachableWithInvalid
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    -- The state root queried at the Beacon API.
    (root : Root) :
    -- The query returns `none` iff no held block in the store names `root`.
    resolveStateId config store (.root root) = none ↔
      ∀ (key : Root) (block : BeaconBlock preset fork), store.blocks[key]? = some block →
        block.stateRoot ≠ root := by
  have sound := rootSound_of_reachableWithInvalid reachable
  simp only [resolveStateId, blockOfStateRoot, stateAfterBlock, Option.bind_eq_none_iff,
    Option.map_eq_some_iff, Option.map_eq_none_iff]
  constructor
  · intro absent key block found named
    cases hfind : List.find? (fun x => decide (x.2.stateRoot = root)) store.blocks.toList with
    | none =>
      have := List.find?_eq_none.mp hfind (key, block)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
      simp [named] at this
    | some pair =>
      have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hfind)
      obtain ⟨state, heldState, -⟩ := sound.held mem
      rw [absent pair.1 ⟨pair, hfind, rfl⟩] at heldState
      cases heldState
  · rintro absent - ⟨⟨key, block⟩, hfind, rfl⟩
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hfind)
    have named := List.find?_some hfind
    simp only [decide_eq_true_eq] at named
    exact (absent key block mem named).elim

/-- Under invalid payload runs, every served light client bootstrap starts a light client. -/
theorem bootstrapFor_valid_of_reachableWithInvalid
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    {root : Root} {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the epochs of the forks from Capella to Gloas in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH)
    -- The store serves the bootstrap for the block of `root`.
    (served : bootstrapFor config store root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient := by
  have sound := rootSound_of_reachableWithInvalid reachable
  cases held : store.blocks[root]? with
  | none =>
    rw [bootstrapFor_of_missing (.inl held)] at served
    cases served
  | some block =>
    obtain ⟨state, heldState, rooted, stated, -⟩ := sound.held held
    exact bootstrapFor_valid held heldState rooted stated ordered served

/-- Under invalid payload runs, exactly which roots get a light client bootstrap. -/
theorem bootstrapFor_ok_iff_of_reachableWithInvalid
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The root queried at the bootstrap endpoint.
    (root : Root) :
    -- The store serves a bootstrap for `root` iff the held block meets the fork conditions below.
    (∃ bootstrap, bootstrapFor config store root = .ok bootstrap) ↔
      -- The store holds the block of the root.
      ∃ block : BeaconBlock preset fork, store.blocks[root]? = some block ∧
        -- The block is from the Altair fork epoch on.
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        -- The fork schedule gives the fork of the store at the slot of the block.
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        -- At Fulu, the block is also from the Electra fork epoch on.
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  have sound := rootSound_of_reachableWithInvalid reachable
  have agreeing : BlockStateAgrees anchorBlock anchorState := ⟨anchorSlot.symm, anchorHeader⟩
  constructor
  · rintro ⟨bootstrap, served⟩
    obtain ⟨block, state, held, heldState, scheduled, created⟩ := bootstrapFor_created served
    obtain ⟨kept, keptState, -, -, agrees⟩ := sound.held held
    rw [heldState, Option.some.injEq] at keptState
    subst keptState
    obtain ⟨atBlock, -⟩ := agrees agreeing
    have fromAltair := createLightClientBootstrap_fromAltair created
    have indexed := createLightClientBootstrap_currentSyncCommitteeGindex created
    rw [atBlock] at fromAltair indexed
    have altair : Fork.altair ≤ fork :=
      scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
    exact ⟨block, held, fromAltair, scheduled,
      (currentSyncCommitteeGindexAtSlot_eq_iff altair scheduled).mp indexed⟩
  · rintro ⟨block, held, fromAltair, scheduled, electraAtFulu⟩
    obtain ⟨state, heldState, -, stated, agrees⟩ := sound.held held
    obtain ⟨atBlock, slotHeld, proposerHeld, parentHeld, bodyHeld⟩ := agrees agreeing
    have altair : Fork.altair ≤ fork :=
      scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
    have layout := (currentSyncCommitteeGindexAtSlot_eq_iff altair scheduled).mpr electraAtFulu
    rw [← atBlock] at layout
    have headed : state.blockHeader =
        .ok { state.latestBlockHeader with stateRoot := block.stateRoot } := by
      simp [BeaconState.blockHeader, stated, LightClientError.liftRoot, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    have sameHeader : { state.latestBlockHeader with stateRoot := block.stateRoot } =
        { slot := block.slot
          proposerIndex := block.proposerIndex
          parentRoot := block.parentRoot
          stateRoot := block.stateRoot
          bodyRoot := state.latestBlockHeader.bodyRoot } := by
      rw [← slotHeld, ← proposerHeld, ← parentHeld]
    obtain ⟨bootstrap, created⟩ := createLightClientBootstrap_exists
      (block := { message := block, signature := Vector.replicate 96 0 }) altair
      (atBlock ▸ fromAltair) (atBlock.trans slotHeld.symm) headed
      (sameHeader ▸ BeaconBlock.hashTreeRoot_header bodyHeld) layout
    refine ⟨bootstrap, ?_⟩
    simp [bootstrapFor, held, heldState, scheduled, created, Except.mapError]

/-- Under invalid payload runs, every root that does not get a bootstrap gets code 404. -/
theorem bootstrapFor_error_iff_of_reachableWithInvalid
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The store reached from the anchor with any invalid payload removals.
    (reachable : Store.ReachableWithInvalid config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The root queried at the bootstrap endpoint.
    (root : Root) :
    -- The store answers with 404 iff no held block at `root` meets the bootstrap conditions.
    bootstrapFor config store root = .error (noBootstrap root) ↔
      ¬∃ block : BeaconBlock preset fork, store.blocks[root]? = some block ∧
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  have okIff :=
    bootstrapFor_ok_iff_of_reachableWithInvalid reachable anchorSlot anchorHeader root
  constructor
  · intro refused served
    obtain ⟨bootstrap, ok⟩ := okIff.mpr served
    rw [ok] at refused
    cases refused
  · intro absent
    cases answer : bootstrapFor config store root with
    | ok bootstrap => exact absurd (okIff.mp ⟨bootstrap, answer⟩) absent
    | error err => rw [bootstrapFor_error answer]

end BeaconApi

end EthLib.Consensus
