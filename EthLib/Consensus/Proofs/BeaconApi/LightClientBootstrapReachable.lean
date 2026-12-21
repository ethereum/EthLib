module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.ForkChoice.Optimistic
public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
import EthLib.Consensus.Proofs.BeaconApi.LightClientBootstrap
import EthLib.Consensus.Proofs.ForkChoice.OptimisticSync
import EthLib.Consensus.Proofs.ForkSchedule

/-!
# Proofs: a light client bootstrap served from a store that the handlers reach

A bootstrap that the node serves from such a store starts a light client that trusts its block.

It serves exactly the blocks from the Altair fork epoch on whose slot has the fork of the store.

A Fulu store also needs the block to be from the Electra fork epoch on.

A Heze store needs it from the Gloas fork epoch on, and a PQ store serves no block.

An invalid payload keeps the answer of each root whose block stays, so the bootstrap still works.

The validity and the served roots also hold for stores reached with invalid payloads removed.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- After invalid payload removals, a served bootstrap starts a light client of its block. -/
theorem bootstrapFor_valid_of_reachableWithInvalidPayloads
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the epochs of the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH ∧
      config.HEZE_FORK_EPOCH ≤ config.PQ_FORK_EPOCH)
    -- The store serves the bootstrap for the block of `root`.
    (served : bootstrapFor config fork store root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient := by
  cases held : store.blocks[root]? with
  | none =>
    rw [bootstrapFor_of_missing (.inl held)] at served
    cases served
  | some forked =>
    -- Each block of the store is of the fork of the store.
    obtain ⟨block, rfl⟩ := reachable.block_of_fork held
    -- The store holds the block at its own root, and a state of the state root it names.
    obtain ⟨state, stored, rooted, stated⟩ := reachable.exists_blockState held
    exact bootstrapFor_valid held stored rooted stated ordered served

/-- A bootstrap served from a reachable store starts a light client that trusts its block. -/
theorem bootstrapFor_valid_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the epochs of the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH ∧
      config.HEZE_FORK_EPOCH ≤ config.PQ_FORK_EPOCH)
    -- The store serves the bootstrap for the block of `root`.
    (served : bootstrapFor config fork store root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient :=
  bootstrapFor_valid_of_reachableWithInvalidPayloads reachable.reachableWithInvalidPayloads
    ordered served

/-- With invalid payloads removed, exactly which roots get a bootstrap, under any fork schedule. -/
theorem bootstrapFor_ok_iff_of_reachableWithInvalidPayloads
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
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
    (∃ bootstrap, bootstrapFor config fork store root = .ok bootstrap) ↔
      -- The store holds the block of the root, at the fork of the store.
      ∃ block : BeaconBlock preset fork, store.blocks[root]? = some ⟨fork, block⟩ ∧
        -- The block is from the Altair fork epoch on.
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        -- The fork schedule gives the fork of the store at the slot of the block.
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        -- The fork is before PQ, which has no sync committee.
        fork < .pq ∧
        -- At Fulu, the block is also from the Electra fork epoch on.
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) ∧
        -- From Heze, the block is also from the Gloas fork epoch on.
        (.hegota ≤ fork →
          config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  constructor
  · rintro ⟨bootstrap, served⟩
    obtain ⟨block, state, held, heldState, scheduled, created⟩ := bootstrapFor_created served
    -- The post state sits at the slot of its block.
    obtain ⟨atBlock, -⟩ :=
      reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
    have fromAltair := createLightClientBootstrap_fromAltair created
    have indexed := createLightClientBootstrap_currentSyncCommitteeGindex created
    -- The node builds a bootstrap only before PQ.
    have early : fork < .pq := by
      have built := created
      unfold createLightClientBootstrap at built
      simp only [bind_ok_iff] at built
      obtain ⟨_, -, ⟨early⟩, -⟩ := built
      exact early
    rw [atBlock] at fromAltair indexed
    have altair : Fork.altair ≤ fork :=
      scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
    obtain ⟨electraAtFulu, gloasFromHeze⟩ :=
      (currentSyncCommitteeGindexAtSlot_eq_iff altair scheduled).mp indexed
    exact ⟨block, held, fromAltair, scheduled, early, electraAtFulu, gloasFromHeze⟩
  · rintro ⟨block, held, fromAltair, scheduled, early, electraAtFulu, gloasFromHeze⟩
    -- The store holds the state of the block, with the state root that the block names.
    obtain ⟨state, heldState, -, stated⟩ := reachable.exists_blockState held
    obtain ⟨atBlock, slotHeld, proposerHeld, parentHeld, bodyHeld⟩ :=
      reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
    -- The fork schedule gives the fork of the store at an epoch from Altair on, so from Altair.
    have altair : Fork.altair ≤ fork :=
      scheduled ▸ Config.le_consensusForkAtEpoch (fork := .altair) rfl fromAltair
    have layout := (currentSyncCommitteeGindexAtSlot_eq_iff altair scheduled).mpr
      ⟨electraAtFulu, gloasFromHeze⟩
    rw [← atBlock] at layout
    -- The state gives the header of the block, since its root is the state root of the block.
    have headed : state.blockHeader =
        .ok { state.latestBlockHeader with stateRoot := block.stateRoot } := by
      simp [BeaconState.blockHeader, stated, LightClientError.liftRoot, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    have sameHeader : { state.latestBlockHeader with stateRoot := block.stateRoot } =
        BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot block.stateRoot
          state.latestBlockHeader.bodyRoot := by
      rw [← slotHeld, ← proposerHeld, ← parentHeld]
    obtain ⟨bootstrap, created⟩ := createLightClientBootstrap_exists
      (block := ⟨block, fun _ => Vector.replicate 96 0, fun _ => Vector.replicate _ 0⟩)
      altair early (atBlock ▸ fromAltair) (atBlock.trans slotHeld.symm) headed
      (sameHeader ▸ BeaconBlock.hashTreeRoot_header bodyHeld) layout
    refine ⟨bootstrap, ?_⟩
    simp [bootstrapFor, held, Store.blockState?_eq_some_iff.mpr heldState, scheduled, created,
      Except.mapError]

/-- With invalid payloads removed, a root gets code 404 iff it misses the bootstrap conditions. -/
theorem bootstrapFor_eq_noBootstrap_iff_of_reachableWithInvalidPayloads
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The root queried at the bootstrap endpoint.
    (root : Root) :
    -- The store answers the root with the error with code 404 that names it.
    bootstrapFor config fork store root = .error (noBootstrap root) ↔
      -- That holds exactly when no block of the root meets the conditions of a bootstrap.
      ¬∃ block : BeaconBlock preset fork, store.blocks[root]? = some ⟨fork, block⟩ ∧
        -- The block is from the Altair fork epoch on.
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        -- The fork schedule gives the fork of the store at the slot of the block.
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        -- The fork is before PQ, which has no sync committee.
        fork < .pq ∧
        -- At Fulu, the block is also from the Electra fork epoch on.
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) ∧
        -- From Heze, the block is also from the Gloas fork epoch on.
        (.hegota ≤ fork →
          config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  rw [← bootstrapFor_ok_iff_of_reachableWithInvalidPayloads reachable anchorSlot anchorHeader
    root]
  constructor
  · rintro refused ⟨bootstrap, served⟩
    rw [served] at refused
    cases refused
  · intro absent
    cases answer : bootstrapFor config fork store root with
    | ok bootstrap => exact absurd ⟨bootstrap, answer⟩ absent
    | error err => rw [bootstrapFor_error answer]

/-- Exactly which roots of a reachable store get a bootstrap, under any fork schedule. -/
theorem bootstrapFor_ok_iff_of_reachable
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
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
    (∃ bootstrap, bootstrapFor config fork store root = .ok bootstrap) ↔
      -- The store holds the block and the post state of the root, at the fork of the store.
      ∃ (block : BeaconBlock preset fork) (state : BeaconState preset fork),
        store.blocks[root]? = some ⟨fork, block⟩ ∧
        store.blockStates[root]? = some ⟨fork, state⟩ ∧
        -- The block is from the Altair fork epoch on.
        config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot ∧
        -- The fork schedule gives the fork of the store at the slot of the block.
        config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
        -- The fork is before PQ, which has no sync committee.
        fork < .pq ∧
        -- At Fulu, the block is also from the Electra fork epoch on.
        (fork = .fusaka →
          config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) ∧
        -- From Heze, the block is also from the Gloas fork epoch on.
        (.hegota ≤ fork →
          config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset block.slot) := by
  have withInvalid := reachable.reachableWithInvalidPayloads
  rw [bootstrapFor_ok_iff_of_reachableWithInvalidPayloads withInvalid anchorSlot anchorHeader]
  constructor
  · rintro ⟨block, held, rest⟩
    -- The store holds the state of each block it knows.
    obtain ⟨state, heldState, -⟩ := withInvalid.exists_blockState held
    exact ⟨block, state, held, heldState, rest⟩
  · rintro ⟨block, -, held, -, rest⟩
    exact ⟨block, held, rest⟩

/-- A reachable store serves the bootstrap of a root whose block and post state it holds. -/
theorem bootstrapFor_ok_of_reachable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The fork schedule puts Electra at or before Fulu.
    (electraFulu : config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    -- It puts Gloas at or before Heze.
    (gloasHeze : config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block of the root.
    (held : store.blocks[root]? = some ⟨fork, block⟩)
    -- The store holds the post state of the root.
    (heldState : store.blockStates[root]? = some ⟨fork, state⟩)
    -- That state is from the Altair fork epoch on.
    (fromAltair : config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot)
    -- The fork schedule gives the fork of the store at the slot of the block.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork)
    -- That fork is before PQ.
    (early : fork < .pq) :
    -- The store serves a bootstrap for the root.
    ∃ bootstrap, bootstrapFor config fork store root = .ok bootstrap := by
  obtain ⟨atBlock, -⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot anchorHeader held heldState
  refine (bootstrapFor_ok_iff_of_reachable reachable anchorSlot anchorHeader root).mpr
    ⟨block, state, held, heldState, atBlock ▸ fromAltair, scheduled, early, fun fulu => ?_,
      fun heze => ?_⟩
  -- At Fulu, the epoch is from the Fulu fork epoch on, so from the Electra fork epoch on.
  · subst fulu
    unfold Config.consensusForkAtEpoch at scheduled
    split_ifs at scheduled with pq heze gloas fulu
    exact UInt64.le_trans electraFulu fulu
  -- From Heze and before PQ, the epoch is from the Heze fork epoch on, so from the Gloas one on.
  · unfold Config.consensusForkAtEpoch at scheduled
    split_ifs at scheduled with pq hezeFrom <;> subst scheduled <;>
      first
        | exact absurd early (by decide)
        | exact absurd heze (by decide)
        | exact UInt64.le_trans gloasHeze hezeFrom

/-- A reachable store answers a held root with code 404 exactly when its block has another fork. -/
theorem bootstrapFor_error_iff_of_reachable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor state sits at the slot of the anchor block.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest block header of the anchor state matches that block but for the state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The fork schedule puts Electra at or before Fulu.
    (electraFulu : config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    -- It puts Gloas at or before Heze.
    (gloasHeze : config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store holds the block of the root.
    (held : store.blocks[root]? = some ⟨fork, block⟩)
    -- The store holds the post state of the root.
    (heldState : store.blockStates[root]? = some ⟨fork, state⟩)
    -- That state is from the Altair fork epoch on.
    (fromAltair : config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot)
    -- The store is of a fork before PQ, which has no sync committee.
    (early : fork < .pq) :
    -- The store answers the root with the error with code 404 that names it.
    bootstrapFor config fork store root = .error (noBootstrap root) ↔
      -- That holds exactly when the fork schedule gives the block slot a fork other than `fork`.
      config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) ≠ fork := by
  constructor
  · intro refused scheduled
    obtain ⟨bootstrap, served⟩ := bootstrapFor_ok_of_reachable reachable anchorSlot
      anchorHeader electraFulu gloasHeze held heldState fromAltair scheduled early
    rw [served] at refused
    cases refused
  · intro other
    simp [bootstrapFor, held, Store.blockState?_eq_some_iff.mpr heldState, other]

/-- After an invalid payload, a root whose block stays keeps its bootstrap answer. -/
theorem bootstrapFor_onInvalidPayload {invalid : BeaconBlock preset fork}
    {latestValidHash : Option Hash32} {after : Store preset}
    (invalidated : store.onInvalidPayload invalid latestValidHash = .ok after) {root : Root}
    (kept : after.blocks.contains root) :
    bootstrapFor config fork after root = bootstrapFor config fork store root := by
  rcases Store.onInvalidPayload_blocks_blockStates invalidated root with ⟨blocks, states⟩ |
    ⟨gone, -⟩
  · unfold bootstrapFor
    rw [blocks]
    simp only [Store.blockState?, Store.blockState, states]
  · simp [Std.TreeMap.contains_eq_isSome_getElem?, gone] at kept

/-- A bootstrap served after an invalid payload on a reachable store starts a light client. -/
theorem bootstrapFor_valid_of_onInvalidPayload [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    -- The sizes of the preset that the block and the state hold are nonzero.
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    {invalid : BeaconBlock preset fork} {latestValidHash : Option Hash32}
    {after : Store preset}
    -- The handler of an invalid payload turns the store into `after`.
    (invalidated : store.onInvalidPayload invalid latestValidHash = .ok after) {root : Root}
    {bootstrap : LightClientBootstrap preset fork}
    -- The fork schedule puts the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH ∧
      config.HEZE_FORK_EPOCH ≤ config.PQ_FORK_EPOCH)
    -- The store `after` serves the bootstrap for the block of `root`.
    (served : bootstrapFor config fork after root = .ok bootstrap) :
    -- A light client that trusts the block of `root` starts from the bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient :=
  bootstrapFor_valid_of_reachableWithInvalidPayloads
    (.invalidPayload reachable.reachableWithInvalidPayloads invalidated) ordered served

end EthLib.Consensus.BeaconApi
