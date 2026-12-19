module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
import EthLib.Consensus.Proofs.BeaconApi.LightClientBootstrap
import EthLib.Consensus.Proofs.BeaconApi.StateQueries
import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync
import EthLib.Consensus.Proofs.ForkSchedule

/-!
# Proofs: a light client bootstrap served from a store that the handlers reach

A bootstrap that the node serves from such a store starts a light client that trusts its block.

Such a store also serves the bootstrap of each block of the fork of its slot.

It refuses every other block.

An invalid payload keeps the answer of each root whose block stays in the store.

So a bootstrap served after that step on a reachable store starts a light client too.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A bootstrap served from a reachable store starts a light client that trusts its block. -/
theorem bootstrapFor_valid_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the epochs of the forks from Capella to Gloas in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH)
    -- The store serves the bootstrap for the block of `root`.
    (served : bootstrapFor config store root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient := by
  cases held : store.blocks[root]? with
  | none =>
    rw [bootstrapFor_of_missing (.inl held)] at served
    cases served
  | some block =>
    cases heldState : store.blockStates[root]? with
    | none =>
      rw [bootstrapFor_of_missing (.inr heldState)] at served
      cases served
    | some state =>
      -- The store holds the block under its own root.
      --
      -- It holds the state after the block with the state root that the block names.
      exact bootstrapFor_valid held heldState (reachable.root held)
        (stateRoot_blockStates reachable heldState held) ordered served

/-- A reachable store serves the bootstrap of a root whose block and post state it holds. -/
theorem bootstrapFor_ok_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The fork schedule puts Electra at or before Fulu.
    (electraFulu : config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block of the root.
    (held : store.blocks[root]? = some block)
    -- The store holds the post state of the root.
    (heldState : store.blockStates[root]? = some state)
    -- That state is from the Altair fork epoch on.
    (fromAltair : config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot)
    -- The fork schedule gives the fork of the store at the slot of the block.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork) :
    -- The store serves a bootstrap for the root.
    ∃ bootstrap, bootstrapFor config store root = .ok bootstrap := by
  obtain ⟨atBlock, slotHeld, proposerHeld, parentHeld, bodyHeld⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
  -- The fork schedule gives the fork of the store at an epoch from Altair on, so from Altair.
  have altair : Fork.altair ≤ fork :=
    scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl (atBlock ▸ fromAltair)
  have layout := (stateForkAtSlot_gindices altair (Nat.le_refl _) (atBlock ▸ scheduled)
    electraFulu).2.1
  -- The state gives the header of the block, since its root is the state root of the block.
  have stated : SszType.hashTreeRoot state = .ok block.stateRoot :=
    stateRoot_blockStates reachable heldState held
  have headed : state.blockHeader =
      .ok { state.latestBlockHeader with stateRoot := block.stateRoot } := by
    simp [BeaconState.blockHeader, stated, LightClientError.liftRoot, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  have same : { state.latestBlockHeader with stateRoot := block.stateRoot } =
      BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot block.stateRoot
        state.latestBlockHeader.bodyRoot := by
    rw [← slotHeld, ← proposerHeld, ← parentHeld]
  obtain ⟨bootstrap, created⟩ := createLightClientBootstrap_exists
    (block := ⟨block, Vector.replicate 96 0⟩) altair fromAltair (atBlock.trans slotHeld.symm)
    headed (same ▸ BeaconBlock.hashTreeRoot_header bodyHeld) layout
  refine ⟨bootstrap, ?_⟩
  simp [bootstrapFor, held, heldState, scheduled, created, Except.mapError]

/-- A reachable store answers a held root with code 404 exactly when its block has another fork. -/
theorem bootstrapFor_error_iff_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The fork schedule puts Electra at or before Fulu.
    (electraFulu : config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block of the root.
    (held : store.blocks[root]? = some block)
    -- The store holds the post state of the root.
    (heldState : store.blockStates[root]? = some state)
    -- That state is from the Altair fork epoch on.
    (fromAltair : config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot) :
    -- The store answers the root with the error with code 404 that names it.
    bootstrapFor config store root = .error (noBootstrap root) ↔
      -- That holds exactly when the fork schedule gives the block slot a fork other than `fork`.
      config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) ≠ fork := by
  constructor
  · intro refused scheduled
    obtain ⟨bootstrap, served⟩ := bootstrapFor_ok_of_reachable reachable anchorSlot
      anchorHeader electraFulu held heldState fromAltair scheduled
    rw [served] at refused
    cases refused
  · intro other
    simp [bootstrapFor, held, heldState, other]

/-- At a slot of the fork in the schedule, the layout depth matches except at Fulu before Electra.

No order of the fork epochs is assumed. -/
private theorem currentSyncCommitteeGindexAtSlot_depth_iff {config : Config} {slot : Slot}
    (altair : .altair ≤ fork)
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset slot) = fork) :
    ∃ gindex, currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
        .ok gindex ∧
      (Nat.log2 gindex = Nat.log2 (currentSyncCommitteeGindex fork) ↔
        (fork = .fusaka → config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset slot)) := by
  have h54 : Nat.log2 54 = 5 := by decide +kernel
  have h86 : Nat.log2 86 = 6 := by decide +kernel
  have h2945 : Nat.log2 2945 = 11 := by decide +kernel
  unfold currentSyncCommitteeGindexAtSlot
  simp only [stateForkAtSlot, LightClientError.requireFork, altair, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  unfold Config.consensusForkAtEpoch at scheduled
  generalize computeEpochAtSlot preset slot = epoch at scheduled ⊢
  by_cases gl : config.GLOAS_FORK_EPOCH ≤ epoch <;>
    by_cases el : config.ELECTRA_FORK_EPOCH ≤ epoch <;>
    simp only [gl, el, ↓reduceIte] at scheduled <;>
    (try split_ifs at scheduled) <;> subst scheduled <;>
    first
    | exact absurd altair (by decide)
    | simp +decide [currentSyncCommitteeGindex, Functor.map, Except.map, gl, el, h54, h86, h2945]

/-- Exactly which roots of a reachable store get a bootstrap, under any fork schedule. -/
theorem bootstrapFor_ok_iff_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The root queried at the bootstrap endpoint.
    (root : Root) :
    -- The store serves a bootstrap for the root.
    (∃ bootstrap, bootstrapFor config store root = .ok bootstrap) ↔
      -- The store holds its block and post state, the schedule gives `fork` from Altair on.
      --
      -- At Fulu, the block is also from the Electra fork epoch on.
      ∃ block state, store.blocks[root]? = some block ∧
        store.blockStates[root]? = some state ∧
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  constructor
  · rintro ⟨bootstrap, served⟩
    cases held : store.blocks[root]? with
    | none =>
      rw [bootstrapFor_of_missing (.inl held)] at served
      cases served
    | some block =>
      cases heldState : store.blockStates[root]? with
      | none =>
        rw [bootstrapFor_of_missing (.inr heldState)] at served
        cases served
      | some state =>
        obtain ⟨atBlock, -⟩ :=
          reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
        unfold bootstrapFor at served
        simp only [held, heldState] at served
        by_cases scheduled :
            config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork
        swap
        · simp [scheduled] at served
        simp only [scheduled] at served
        have created : createLightClientBootstrap config state
            ⟨block, Vector.replicate 96 0⟩ = .ok bootstrap := by
          revert served
          cases createLightClientBootstrap config state ⟨block, Vector.replicate 96 0⟩ <;>
            simp [Except.mapError]
        obtain ⟨fromAltair, gindex, indexed, deep⟩ := createLightClientBootstrap_depth created
        rw [atBlock] at fromAltair indexed
        have altair : Fork.altair ≤ fork :=
          scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
        obtain ⟨same, sameOk, depth⟩ :=
          currentSyncCommitteeGindexAtSlot_depth_iff altair scheduled
        rw [indexed, Except.ok.injEq] at sameOk
        subst sameOk
        exact ⟨block, state, rfl, rfl, fromAltair, scheduled, depth.mp deep⟩
  · rintro ⟨block, state, held, heldState, fromAltair, scheduled, ordered⟩
    obtain ⟨atBlock, slotHeld, proposerHeld, parentHeld, bodyHeld⟩ :=
      reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
    have altair : Fork.altair ≤ fork :=
      scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
    obtain ⟨gindex, indexed, depth⟩ :=
      currentSyncCommitteeGindexAtSlot_depth_iff altair scheduled
    have layout : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
        state.slot = .ok (currentSyncCommitteeGindex fork) := by
      have read := indexed
      unfold currentSyncCommitteeGindexAtSlot at read
      cases forked : stateForkAtSlot (preset := preset) (fork := fork) config block.slot with
      | error => simp [forked, Functor.map, Except.map] at read
      | ok layoutFork =>
        simp only [forked, Functor.map, Except.map, Except.ok.injEq] at read
        subst read
        rw [atBlock, indexed, currentSyncCommitteeGindex_eq_of_log2 (depth.mpr ordered)]
    have stated : SszType.hashTreeRoot state = .ok block.stateRoot :=
      stateRoot_blockStates reachable heldState held
    have headed : state.blockHeader =
        .ok { state.latestBlockHeader with stateRoot := block.stateRoot } := by
      simp [BeaconState.blockHeader, stated, LightClientError.liftRoot, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    have same : { state.latestBlockHeader with stateRoot := block.stateRoot } =
        BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot block.stateRoot
          state.latestBlockHeader.bodyRoot := by
      rw [← slotHeld, ← proposerHeld, ← parentHeld]
    obtain ⟨bootstrap, created⟩ := createLightClientBootstrap_exists
      (block := ⟨block, Vector.replicate 96 0⟩) altair (atBlock ▸ fromAltair)
      (atBlock.trans slotHeld.symm) headed (same ▸ BeaconBlock.hashTreeRoot_header bodyHeld) layout
    refine ⟨bootstrap, ?_⟩
    simp [bootstrapFor, held, heldState, scheduled, created, Except.mapError]

/-- After an invalid payload, a root whose block stays keeps its bootstrap answer. -/
theorem bootstrapFor_onInvalidPayload {invalid : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset fork}
    (invalidated : store.onInvalidPayload invalid latestValidHash = .ok after) {root : Root}
    (kept : after.blocks.contains root) :
    bootstrapFor config after root = bootstrapFor config store root := by
  rcases Store.onInvalidPayload_blocks_blockStates invalidated root with ⟨blocks, states⟩ |
    ⟨gone, -⟩
  · unfold bootstrapFor
    rw [blocks, states]
  · simp [Std.TreeMap.contains_eq_isSome_getElem?, gone] at kept

/-- A bootstrap served after an invalid payload on a reachable store starts a light client. -/
theorem bootstrapFor_valid_of_onInvalidPayload
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {invalid : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    {after : Store preset fork}
    -- The handler of an invalid payload turns the store into `after`.
    (invalidated : store.onInvalidPayload invalid latestValidHash = .ok after)
    {root : Root} {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the forks from Capella to Gloas in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH)
    -- The store `after` serves the bootstrap for the block of `root`.
    (served : bootstrapFor config after root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient := by
  -- A served root still has its block, since a root without one gets the error.
  cases kept : after.blocks.contains root
  · have missing := Std.TreeMap.getElem?_eq_none_of_contains_eq_false kept
    rw [bootstrapFor_of_missing (.inl missing)] at served
    cases served
  · exact bootstrapFor_valid_of_reachable reachable ordered
      ((bootstrapFor_onInvalidPayload invalidated kept).symm.trans served)

end EthLib.Consensus.BeaconApi
