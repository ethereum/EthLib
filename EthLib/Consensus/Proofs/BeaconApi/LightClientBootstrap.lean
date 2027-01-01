module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Containers.State
public import EthLib.Consensus.Proofs.LightClient.Authenticate
public import EthLib.Consensus.Proofs.LightClient.Execution
public import EthLib.Consensus.Proofs.LightClient.FullNode
public import EthLib.Consensus.Proofs.BeaconApi.Responses
public import EthLib.Consensus.Proofs.LightClient.Upgrade
import EthLib.Consensus.Proofs.BeaconApi.Encoding
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: the bootstrap answer of the Beacon API

A bootstrap that the node serves starts a light client that trusts its block.

It refuses a block whose slot is of another fork than the store's, and refuses only with code 404.

On the mainnet and minimal presets, its JSON and SSZ forms add no refusal of their own.

The JSON answer passes each refusal on unchanged.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A fork that the fork schedule gives at an epoch has started by that epoch. -/
theorem consensusForkAtEpoch_started {config : Config} {epoch : Epoch}
    -- The fork schedule gives the fork at the epoch.
    (scheduled : config.consensusForkAtEpoch epoch = fork)
    -- The fork schedule puts the epochs of the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH) :
    -- From Gloas, the epoch is at or after the epoch of Gloas.
    (.glamsterdam ≤ fork → config.GLOAS_FORK_EPOCH ≤ epoch) ∧
      -- From Deneb, the epoch is at or after the epoch of Deneb.
      (.dencun ≤ fork → config.DENEB_FORK_EPOCH ≤ epoch) ∧
      -- From Capella, the epoch is at or after the epoch of Capella.
      (.shapella ≤ fork → config.CAPELLA_FORK_EPOCH ≤ epoch) := by
  unfold Config.consensusForkAtEpoch at scheduled
  have order : ∀ a b : Fork, (a ≤ b) = (a.ctorIdx ≤ b.ctorIdx) := fun _ _ => rfl
  split_ifs at scheduled <;> subst scheduled <;>
    simp only [order, Fork.ctorIdx, UInt64.le_iff_toNat_le, Nat.not_le] at * <;>
    omega

/-- The header of a block is valid for the fork of its slot, when the fork schedule gives it. -/
theorem blockToLightClientHeader_valid
    -- The sizes of the preset that the block holds are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    {config : Config} {block : SignedBeaconBlock preset fork}
    {header : LightClientHeader preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The block gives the header.
    (made : blockToLightClientHeader config block = .ok header)
    -- The fork schedule gives the fork of the block at the epoch of its slot.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.message.slot) = fork)
    -- The fork schedule puts the epochs of the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH) :
    -- The header passes the check of a light client header.
    isValidLightClientHeader config header = .ok true := by
  obtain ⟨gloasStarted, denebStarted, capellaStarted⟩ := consensusForkAtEpoch_started
    scheduled ordered
  unfold blockToLightClientHeader at made
  obtain ⟨bodyRoot, bodyRooted, rest⟩ := bind_ok_iff.mp made
  replace bodyRooted := LightClientError.liftRoot_ok.mp bodyRooted
  clear made
  by_cases gloas : Fork.glamsterdam ≤ fork
  · rw [dite_eq_left gloas] at rest
    obtain ⟨proof, proved, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨branch, fits, rest⟩ := bind_ok_iff.mp rest
    cases rest
    replace proved := LightClientError.liftRoot_ok.mp proved
    obtain ⟨root', proof', rooted', proved', valid⟩ :=
      computeMerkleProof_isValidNormalizedMerkleBranch block.message.body
        (SszType.sized_of_hashTreeRoot bodyRooted) (by decide)
        (BeaconBlockBody.nodeRoot_parentBlockHash gloas block.message.body
          (SszType.sized_of_hashTreeRoot bodyRooted))
    rw [bodyRooted, Except.ok.injEq] at rooted'
    rw [proved, Except.ok.injEq] at proved'
    subst rooted' proved'
    unfold isValidLightClientHeader
    simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, dite_true,
      gloasStarted gloas, branchVector_toList fits, valid, bind, Except.bind,
      LightClientError.liftRoot, Except.mapError]
  · rw [dite_eq_right gloas] at rest
    by_cases capella : Fork.shapella ≤ fork
    · rw [dite_eq_right (not_not.mpr capella)] at rest
      have started := capellaStarted capella
      rw [ite_eq_right (UInt64.not_lt.mpr started)] at rest
      obtain ⟨payloadHeader, made, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨proof, proved, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨branch, fits, rest⟩ := bind_ok_iff.mp rest
      cases rest
      clear rest
      have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
      replace made := LightClientError.liftRoot_ok.mp made
      replace proved := LightClientError.liftRoot_ok.mp proved
      -- Before Deneb the fork is Capella, which has no blob gas fields to clear.
      have same : (if computeEpochAtSlot preset block.message.slot < config.DENEB_FORK_EPOCH then
          { payloadHeader with blobGasUsed := fun _ => 0, excessBlobGas := fun _ => 0 }
        else payloadHeader) = payloadHeader := by
        by_cases deneb : Fork.dencun ≤ fork
        · exact ite_eq_right (UInt64.not_lt.mpr (denebStarted deneb))
        · split
          · congr 1 <;> funext later <;> exact absurd later deneb
          · rfl
      simp only [same]
      obtain ⟨payloadRoot, payloadRooted⟩ := SszType.hashTreeRoot_total
        (ExecutionPayload.sized_of_lt before
          (block.message.body.executionPayload ⟨Nat.le_trans (by decide) capella, before⟩))
      obtain ⟨root', proof', rooted', built, climbs⟩ :=
        SszType.buildProof_isValidMerkleBranch block.message.body
          (SszType.sized_of_hashTreeRoot bodyRooted) (by decide)
          (BeaconBlockBody.nodeRoot_executionPayload capella before block.message.body
            payloadRooted)
      rw [bodyRooted, Except.ok.injEq] at rooted'
      subst rooted'
      have proved' : computeMerkleProof block.message.body EXECUTION_PAYLOAD_GINDEX =
          .ok proof' := by
        simp only [computeMerkleProof, built, bind, Except.bind]
        exact mapM_toChunk_map_toArray proof'
      rw [proved, Except.ok.injEq] at proved'
      subst proved'
      obtain ⟨leaf, leafRooted, executionRoot⟩ := getLcExecutionRoot_execution (config := config)
        (header := ⟨⟨block.message.slot, block.message.proposerIndex, block.message.parentRoot,
          block.message.stateRoot, bodyRoot⟩, fun _ => payloadHeader,
          fun later => absurd later gloas, fun _ => branch⟩) capella before started denebStarted
      have leafEq : leaf = payloadRoot := by
        have := (ExecutionPayload.hashTreeRoot_header before made).symm.trans leafRooted
        rw [payloadRooted, Except.ok.injEq] at this
        exact this.symm
      subst leafEq
      have below : getSubtreeIndex EXECUTION_PAYLOAD_GINDEX =
          .ok (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX) := by
        simp [getSubtreeIndex, gindexDepth, gindexBelow, EXECUTION_PAYLOAD_GINDEX, bind,
          Except.bind, pure, Except.pure]
      unfold isValidLightClientHeader
      rw [executionRoot]
      simp only [LightClientError.requireFork, altair, ↓reduceIte, gloas, capella, dite_false,
        dite_true, UInt64.not_lt.mpr started, below, bind, Except.bind, pure, Except.pure,
        LightClientError.liftRoot, Except.mapError, branchVector_toList fits]
      split_ifs with deneb early
      · exact absurd early.1 (UInt64.not_lt.mpr (denebStarted deneb))
      · simp [climbs]
      · simp [climbs]
    · rw [dite_eq_left capella] at rest
      cases rest
      unfold isValidLightClientHeader
      simp [LightClientError.requireFork, altair, gloas, capella]

/-- The beacon header of the light client header of a block is the header of that block.

Its body root is the root of the body of the block. -/
theorem blockToLightClientHeader_beacon {config : Config} {block : SignedBeaconBlock preset fork}
    {header : LightClientHeader preset fork}
    -- The light client header of the block is `header`.
    (made : blockToLightClientHeader config block = .ok header) :
    -- The body of the block has a root `bodyRoot`.
    ∃ bodyRoot, SszType.hashTreeRoot block.message.body = .ok bodyRoot ∧
      -- The header has the slot, proposer, parent and state roots of the block, and `bodyRoot`.
      header.beacon =
        { slot := block.message.slot
          proposerIndex := block.message.proposerIndex
          parentRoot := block.message.parentRoot
          stateRoot := block.message.stateRoot
          bodyRoot } := by
  unfold blockToLightClientHeader at made
  obtain ⟨bodyRoot, bodyRooted, rest⟩ := bind_ok_iff.mp made
  refine ⟨bodyRoot, LightClientError.liftRoot_ok.mp bodyRooted, ?_⟩
  clear made
  -- Every branch keeps the beacon header that it built first.
  split_ifs at rest <;>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest <;>
    first
    | (obtain rfl := rest; rfl)
    | (obtain ⟨_, -, _, -, rfl⟩ := rest; rfl)
    | (obtain ⟨_, -, _, -, _, -, rfl⟩ := rest; rfl)

/-- A block of any fork has a light client header, under any fork schedule.

It needs the sizes of the preset in the block to be nonzero.

From Gloas the body must be sized, so that it has a root. -/
theorem blockToLightClientHeader_exists [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    {config : Config} (block : SignedBeaconBlock preset fork)
    (sized : .glamsterdam ≤ fork → SszType.Sized block.message.body) :
    ∃ header, blockToLightClientHeader config block = .ok header := by
  -- Before Gloas the preset bounds every count of the body.
  have bodySized : SszType.Sized block.message.body :=
    if before : fork < .glamsterdam then BeaconBlockBody.sized_of_lt before block.message.body
    else sized (Nat.le_of_not_lt before)
  obtain ⟨bodyRoot, bodyRooted⟩ := SszType.hashTreeRoot_total bodySized
  unfold blockToLightClientHeader
  by_cases gloas : Fork.glamsterdam ≤ fork
  · obtain ⟨-, proof, -, proved, -⟩ :=
      computeMerkleProof_isValidNormalizedMerkleBranch block.message.body bodySized (by decide)
        (BeaconBlockBody.nodeRoot_parentBlockHash gloas block.message.body bodySized)
    have long : proof.length = Nat.log2 (executionBranchGindex fork) := by
      rw [computeMerkleProof_length block.message.body (by decide) proved]
      simp [executionBranchGindex, gloas]
    simp [gloas, bodyRooted, proved, branchVector,
      Base.exactArray, Base.exactArray?, long, LightClientError.liftRoot, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  · by_cases capella : Fork.shapella ≤ fork
    · have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
      obtain ⟨payloadHeader, made⟩ := ExecutionPayload.header_total
        (block.message.body.executionPayload ⟨Nat.le_trans (by decide) capella, before⟩)
        (fun gloas => absurd gloas (not_switch_of_lt before))
        (fun gloas => absurd gloas (not_switch_of_lt before))
      obtain ⟨payloadRoot, payloadRooted⟩ := SszType.hashTreeRoot_total
        (ExecutionPayload.sized_of_lt before
          (block.message.body.executionPayload ⟨Nat.le_trans (by decide) capella, before⟩))
      obtain ⟨-, proof, -, proved, -⟩ :=
        computeMerkleProof_isValidNormalizedMerkleBranch block.message.body bodySized (by decide)
          (BeaconBlockBody.nodeRoot_executionPayload capella before block.message.body
            payloadRooted)
      have long : proof.length = Nat.log2 (executionBranchGindex fork) := by
        rw [computeMerkleProof_length block.message.body (by decide) proved]
        simp [executionBranchGindex, gloas]
      simp [gloas, capella, bodyRooted, made, proved,
        branchVector, Base.exactArray, Base.exactArray?, long, LightClientError.liftRoot,
        Except.mapError, bind, Except.bind, pure, Except.pure]
      split <;> simp
    · simp [gloas, capella, bodyRooted,
        LightClientError.liftRoot, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A state gives the bootstrap of a block when it passes the checks of the bootstrap on it. -/
theorem createLightClientBootstrap_exists
    -- It needs the sizes of the preset in the block to be nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- It needs the state type to be lawful.
    [LawfulSszType (BeaconState preset fork)] {config : Config} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {header : BeaconBlockHeader}
    -- It needs the fork to be from Altair.
    (altair : .altair ≤ fork)
    -- It needs the state to be from the Altair fork epoch on.
    (fromAltair : config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot)
    -- It needs the state to sit at the slot of its latest block header.
    (atBlock : state.slot = state.latestBlockHeader.slot)
    -- It needs the latest block header, with the root of the state, to be `header`.
    (headed : state.blockHeader = .ok header)
    -- It needs that header to have the root of the block.
    (ofBlock : SszType.hashTreeRoot header = SszType.hashTreeRoot block.message)
    -- It needs the index of the current sync committee, at the slot of the state, to be the fork's.
    (layout : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
      state.slot = .ok (currentSyncCommitteeGindex fork)) :
    -- The state gives a bootstrap of the block.
    ∃ bootstrap, createLightClientBootstrap config state block = .ok bootstrap := by
  -- A header holds no list, so it has a root, and so does the block with the same root.
  obtain ⟨blockRoot, headerRooted⟩ := SszType.hashTreeRoot_total (SszType.AlwaysSized.sized header)
  have blockRooted : SszType.hashTreeRoot block.message = .ok blockRoot :=
    ofBlock.symm.trans headerRooted
  obtain ⟨lightHeader, madeHeader⟩ :=
    blockToLightClientHeader_exists (config := config) block
      (fun _ => BeaconBlock.sized_body (SszType.sized_of_hashTreeRoot blockRooted))
  -- A committee is a fixed number of keys, so it has a root.
  obtain ⟨node, nodeRooted⟩ := SszType.hashTreeRoot_total
    (SszType.sized_of_countsBounded rfl (state.currentSyncCommittee altair))
  -- The header of the state holds the root of the state, so the state is sized.
  have stateSized : SszType.Sized state := by
    unfold BeaconState.blockHeader at headed
    cases stated : SszType.hashTreeRoot state with
    | error =>
      simp [stated, LightClientError.liftRoot, Except.mapError, bind, Except.bind] at headed
    | ok => exact SszType.sized_of_hashTreeRoot stated
  have named := currentSyncCommitteeGindexAtSlot_named layout
  obtain ⟨-, proof, -, proved, -⟩ :=
    computeMerkleProof_isValidNormalizedMerkleBranch state stateSized named
      (BeaconState.nodeRoot_currentSyncCommittee altair state (fun _ => stateSized) nodeRooted)
  have long := computeMerkleProof_length state named proved
  unfold createLightClientBootstrap
  simp [LightClientError.specifiedFork, altair, Base.ensure, eq_true fromAltair,
    eq_true atBlock, headed, headerRooted, blockRooted, layout, madeHeader, proved, branchVector,
    Base.exactArray, Base.exactArray?, long, LightClientError.liftRoot, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- Two layouts of the state whose current sync committee indices have one depth have one index.

The depth of that index differs between the layouts of the state. -/
theorem currentSyncCommitteeGindex_eq_of_log2 {a b : Fork}
    (same : Nat.log2 (currentSyncCommitteeGindex a) = Nat.log2 (currentSyncCommitteeGindex b)) :
    currentSyncCommitteeGindex a = currentSyncCommitteeGindex b := by
  have altair : Nat.log2 54 = 5 := by decide +kernel
  have electra : Nat.log2 86 = 6 := by decide +kernel
  have gloas : Nat.log2 2945 = 11 := by decide +kernel
  unfold currentSyncCommitteeGindex at *
  split_ifs at * <;> simp_all

/-- A created bootstrap builds its committee branch at the index of its own fork.

The branch has the depth of that index, and no other layout has an index of that depth. -/
theorem createLightClientBootstrap_currentSyncCommitteeGindex {config : Config}
    {state : BeaconState preset fork} {block : SignedBeaconBlock preset fork}
    {bootstrap : LightClientBootstrap preset fork}
    -- The node builds the bootstrap `bootstrap` from the state and the block.
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    -- At the slot of the state, the client reads the committee at the index of the fork.
    currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config state.slot =
      .ok (currentSyncCommitteeGindex fork) := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, ⟨⟩, -, -, -, -, -, -, -, -, -, -, -, gindex, indexed, _, -, _, proved, _, fits,
    -⟩ := created
  replace proved := LightClientError.liftRoot_ok.mp proved
  have long := computeMerkleProof_length state (currentSyncCommitteeGindexAtSlot_named indexed)
    proved
  rw [← branchVector_toList fits, Vector.length_toList] at long
  rw [indexed]
  unfold currentSyncCommitteeGindexAtSlot at indexed
  cases forked : stateForkAtSlot (preset := preset) (fork := fork) config state.slot with
  | error => simp [forked, Functor.map, Except.map] at indexed
  | ok layoutFork =>
    simp only [forked, Functor.map, Except.map, Except.ok.injEq] at indexed
    subst indexed
    rw [currentSyncCommitteeGindex_eq_of_log2 long.symm]

/-- A bootstrap that the node serves for a block starts a light client that trusts that block. -/
theorem bootstrapFor_valid
    -- The sizes of the preset that the block and state hold are nonzero.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.PTC_SIZE.toNat]
    -- The state type is lawful.
    [LawfulSszType (BeaconState preset fork)] {config : Config}
    {store : Store preset fork} {root : Root} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork} {bootstrap : LightClientBootstrap preset fork}
    -- The store holds the block under the root `root`.
    (held : store.blocks[root]? = some block)
    -- The store holds the post state `state` under the same root.
    (heldState : store.blockStates[root]? = some state)
    -- The root of the block is `root`.
    (rooted : SszType.hashTreeRoot block = .ok root)
    -- The block gives the root of that state, as the store checks when it takes the block.
    (stated : SszType.hashTreeRoot state = .ok block.stateRoot)
    -- The fork schedule puts the forks from Capella to Heze in order.
    (ordered : config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
      config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
      config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
      config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
      config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH)
    -- The node serves the bootstrap `bootstrap` for the root.
    (served : bootstrapFor config store root = .ok bootstrap) :
    -- A light client store that trusts the root starts from that bootstrap.
    ∃ lightClient, initializeLightClientStore config root bootstrap = .ok lightClient := by
  unfold bootstrapFor at served
  simp only [held, heldState] at served
  -- The node serves only a block of the fork that the fork schedule gives at its slot.
  have scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork := by
    by_contra other
    simp [other] at served
  rw [ite_eq_right (not_not.mpr scheduled)] at served
  have created : createLightClientBootstrap config state ⟨block, Vector.replicate 96 0⟩ =
      .ok bootstrap := by
    revert served
    cases createLightClientBootstrap config state ⟨block, Vector.replicate 96 0⟩ <;>
      simp [Except.mapError]
  clear served
  have atIndex := createLightClientBootstrap_currentSyncCommitteeGindex created
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff] at created
  obtain ⟨⟨altair⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, gindex, indexed, header, madeHeader,
    proof, proved, branch, fits, built⟩ := created
  cases built
  replace proved := LightClientError.liftRoot_ok.mp proved
  -- The header is valid and has the root of the block.
  have valid := blockToLightClientHeader_valid altair madeHeader scheduled ordered
  obtain ⟨bodyRoot, bodyRooted, beacon⟩ := blockToLightClientHeader_beacon madeHeader
  have trusted : SszType.hashTreeRoot header.beacon = .ok root := by
    rw [beacon]
    exact (BeaconBlock.hashTreeRoot_header bodyRooted).trans rooted
  -- The client reads the committee at the index of the fork of the block.
  have layout : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
      header.beacon.slot = .ok (currentSyncCommitteeGindex fork) := by
    rw [beacon]
    exact (stateForkAtSlot_gindices altair (Nat.le_refl _) scheduled ordered.2.2.1
      fun _ => ordered.2.2.2.2).2.1
  -- The node built the branch at the index of the fork of the store.
  have sameIndex : gindex = currentSyncCommitteeGindex fork := by
    rw [indexed] at atIndex
    exact Except.ok.inj atIndex
  subst sameIndex
  -- A committee is a fixed number of keys, so it has a root.
  obtain ⟨node, nodeRooted⟩ := SszType.hashTreeRoot_total
    (SszType.sized_of_countsBounded rfl (state.currentSyncCommittee altair))
  obtain ⟨stateRoot, proof', stateRooted, proved', climbs⟩ :=
    computeMerkleProof_isValidNormalizedMerkleBranch state (SszType.sized_of_hashTreeRoot stated)
      (currentSyncCommitteeGindexAtSlot_named layout)
      (BeaconState.nodeRoot_currentSyncCommittee altair state
        (fun _ => SszType.sized_of_hashTreeRoot stated) nodeRooted)
  rw [stated, Except.ok.injEq] at stateRooted
  rw [proved, Except.ok.injEq] at proved'
  subst stateRooted proved'
  rw [Rooted.hashTreeRoot_eq_value] at nodeRooted
  have stateRoot : header.beacon.stateRoot = block.stateRoot := by rw [beacon]
  unfold initializeLightClientStore
  simp only [LightClientError.requireFork, altair, ↓reduceIte, valid, trusted, nodeRooted, layout,
    stateRoot, branchVector_toList fits, climbs, LightClientError.liftRoot, Except.mapError,
    Base.ensure, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Each refusal of the bootstrap is the error that names the root. -/
theorem bootstrapFor_error {config : Config} {store : Store preset fork} {root : Root}
    {error : ErrorMessage} (refused : bootstrapFor config store root = .error error) :
    error = noBootstrap root := by
  unfold bootstrapFor at refused
  split at refused
  · split at refused
    -- The answer refuses a block of another fork than the fork of its slot.
    · cases refused
      rfl
    · simp only [Except.mapError] at refused
      split at refused <;> cases refused
      rfl
  · cases refused
    rfl

/-- The bootstrap fails only with code 404. -/
theorem bootstrapFor_error_code {config : Config} {store : Store preset fork} {root : Root}
    {error : ErrorMessage} (refused : bootstrapFor config store root = .error error) :
    error.code = 404 := by
  rw [bootstrapFor_error refused]
  rfl

/-- The JSON answer of the bootstrap passes each refusal on unchanged. -/
theorem bootstrapResponse_of_error {config : Config} {store : Store preset fork} {root : Root}
    {error : ErrorMessage} (refused : bootstrapFor config store root = .error error) :
    bootstrapResponse config store root = .error error :=
  versioned_of_error refused

/-- The JSON answer of the bootstrap refuses exactly when the bootstrap does, with the same error.

So in JSON a bootstrap that the node serves never gets code 500.

It needs a preset with a nonempty logs bloom and sync committee. -/
theorem bootstrapResponse_eq_error_iff [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {config : Config} {store : Store preset fork}
    {root : Root} {error : ErrorMessage} :
    bootstrapResponse config store root = .error error ↔
      bootstrapFor config store root = .error error :=
  versioned_eq_error_iff fun bootstrap _ => toApiJson_total bootstrap

/-- Each refusal of the JSON answer of the bootstrap is the error with code 404 that names the root.

It needs a preset with a nonempty logs bloom and sync committee. -/
theorem bootstrapResponse_error [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {config : Config} {store : Store preset fork}
    {root : Root} {error : ErrorMessage}
    (refused : bootstrapResponse config store root = .error error) : error = noBootstrap root :=
  bootstrapFor_error (bootstrapResponse_eq_error_iff.mp refused)

/-- A root whose block or post state the store lacks gets the error with code 404 that names it. -/
theorem bootstrapFor_of_missing {config : Config} {store : Store preset fork} {root : Root}
    (missing : store.blocks[root]? = none ∨ store.blockStates[root]? = none) :
    bootstrapFor config store root = .error (noBootstrap root) := by
  unfold bootstrapFor
  split
  · simp_all
  · rfl

/-- A root whose post state is before Altair gets the error with code 404 that names it.

It needs the store to hold that state under the root.

It needs the epoch of that state to be before the Altair fork epoch.

It holds for a store of any fork and under any fork schedule. -/
theorem bootstrapFor_of_lt_altair {config : Config} {store : Store preset fork}
    {root : Root} {state : BeaconState preset fork}
    (heldState : store.blockStates[root]? = some state)
    (early : computeEpochAtSlot preset state.slot < config.ALTAIR_FORK_EPOCH) :
    bootstrapFor config store root = .error (noBootstrap root) := by
  cases held : store.blocks[root]? with
  | none => exact bootstrapFor_of_missing (.inl held)
  | some block =>
    have notStarted : ¬config.ALTAIR_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot :=
      UInt64.not_le.mpr early
    by_cases scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork
    · by_cases altair : .altair ≤ fork
      · simp [bootstrapFor, held, heldState, scheduled, createLightClientBootstrap,
          LightClientError.specifiedFork, altair, Base.ensure, notStarted, bind,
          Except.bind, Except.mapError]
      · simp [bootstrapFor, held, heldState, scheduled, createLightClientBootstrap,
          LightClientError.specifiedFork, altair, bind, Except.bind, Except.mapError]
    · simp [bootstrapFor, held, heldState, scheduled]

/-- A served bootstrap is the one built from the block and post state that the store holds. -/
theorem bootstrapFor_created {config : Config} {store : Store preset fork} {root : Root}
    {bootstrap : LightClientBootstrap preset fork}
    -- The node serves the bootstrap `bootstrap` for the root.
    (served : bootstrapFor config store root = .ok bootstrap) :
    -- The store holds a block and a post state under the root.
    ∃ block state, store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      -- The fork schedule gives the fork of the store at the slot of the block.
      config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork ∧
      -- The node built the bootstrap from that state and the block, with a zero signature.
      createLightClientBootstrap config state ⟨block, Vector.replicate 96 0⟩ = .ok bootstrap := by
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
      unfold bootstrapFor at served
      simp only [held, heldState] at served
      by_cases scheduled :
          config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot) = fork
      · simp only [scheduled] at served
        refine ⟨block, state, rfl, rfl, scheduled, ?_⟩
        revert served
        cases createLightClientBootstrap config state ⟨block, Vector.replicate 96 0⟩ <;>
          simp [Except.mapError]
      · simp [scheduled] at served

/-- A store from Electra and before Gloas refuses a root whose post state is before Electra.

It holds under any fork schedule, so also for a Fulu store when Electra comes after Fulu. -/
theorem bootstrapFor_of_lt_electra {config : Config} {store : Store preset fork}
    {root : Root} {state : BeaconState preset fork}
    -- The fork of the store is from Electra and before Gloas.
    (electra : .pectra ≤ fork) (beforeGloas : ¬.glamsterdam ≤ fork)
    -- The store holds the post state `state` under the root.
    (heldState : store.blockStates[root]? = some state)
    -- That state is before the Electra fork epoch.
    (early : computeEpochAtSlot preset state.slot < config.ELECTRA_FORK_EPOCH) :
    -- The store answers the root with the error with code 404 that names it.
    bootstrapFor config store root = .error (noBootstrap root) := by
  cases answer : bootstrapFor config store root with
  | error e => exact congrArg Except.error (bootstrapFor_error answer)
  | ok bootstrap =>
    obtain ⟨block, servedState, -, heldAgain, -, created⟩ := bootstrapFor_created answer
    rw [heldState, Option.some.injEq] at heldAgain
    subst heldAgain
    -- Before the Electra fork epoch, such a client reads the index of Altair, not that of Electra.
    have indexed := createLightClientBootstrap_currentSyncCommitteeGindex created
    have notElectra : ¬config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset state.slot :=
      UInt64.not_le.mpr early
    have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) electra
    unfold currentSyncCommitteeGindexAtSlot at indexed
    simp +decide [stateForkAtSlot, LightClientError.requireFork, altair, beforeGloas,
      notElectra, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
      currentSyncCommitteeGindex, electra] at indexed

/-- A light client header takes at most `B + E + 572` bytes, at any fork of any preset.

Here `B` is `BYTES_PER_LOGS_BLOOM` and `E` is `MAX_EXTRA_DATA_BYTES`. -/
theorem maxSize_lightClientHeader_le (preset : Preset) (fork : Fork) :
    ∃ n, (SszType.desc (LightClientHeader preset fork)).maxSize = some n ∧
      n ≤ preset.BYTES_PER_LOGS_BLOOM.toNat + preset.MAX_EXTRA_DATA_BYTES.toNat + 572 := by
  -- The logs bloom is fixed in size, and the extra data and so the payload header are not.
  have bloom (n : Nat) : (SszType.desc (Vector UInt8 n)).isFixed = true := rfl
  have extra (n : Nat) : (SszType.desc (SszList UInt8 n)).isFixed = false := rfl
  have payload : (SszType.desc (ExecutionPayloadHeader preset fork)).isFixed = false := by
    cases fork <;> rfl
  have offset : bytesPerOffset = 4 := rfl
  have payloadBranch : EXECUTION_PAYLOAD_GINDEX.log2 = 4 := by decide
  have hashBranch : EXECUTION_BLOCK_HASH_GINDEX_GLOAS.log2 = 11 := by decide
  -- At each fork the size unfolds to the two preset sizes and a constant.
  --
  -- Before Capella the header is the beacon block header alone, 112 bytes.
  --
  -- From Capella to Fulu it adds the execution payload header, its offset and a branch of 4.
  --
  -- From Deneb to Fulu that is `B + E + 572` bytes exactly, and in Capella 16 bytes fewer.
  --
  -- From Gloas it adds the parent block hash and a branch of 11 instead, 496 bytes in all.
  cases fork <;> refine ⟨_, rfl, ?_⟩ <;>
    simp +decide [offsetWidth, executionBranchGindex, bloom, extra, payload, offset,
      payloadBranch, hashBranch] <;> omega

/-- From Gloas a light client header takes 496 bytes, with no offset, since it is fixed in size. -/
private theorem lightClientHeader_of_gloas (gloas : .glamsterdam ≤ fork) :
    (SszType.desc (LightClientHeader preset fork)).maxSize = some 496 ∧
      offsetWidth (SszType.desc (LightClientHeader preset fork)) = 0 := by
  cases fork <;> first | exact absurd gloas (by decide) | exact ⟨rfl, rfl⟩

/-- A sync committee takes 48 bytes for each key, and 48 for the aggregate key.

The Phase 0 beacon chain specification makes a key 48 bytes, §Types.

The Altair one gives a committee its keys and their aggregate key, §SyncCommittee. -/
private theorem fixedSize_syncCommittee (preset : Preset) :
    (SszType.desc (SyncCommittee preset)).fixedSize =
      some (48 * preset.SYNC_COMMITTEE_SIZE.toNat + 48) := by
  show some (48 * preset.SYNC_COMMITTEE_SIZE.toNat + (48 + 0)) = _
  rfl

/-- Every encoding of a bootstrap stays below `2^32` bytes, at any fork, when the preset is small.

Here `S` is `SYNC_COMMITTEE_SIZE`, `B` is `BYTES_PER_LOGS_BLOOM` and `E` is `MAX_EXTRA_DATA_BYTES`.

Before Gloas a bootstrap takes at most `48 S + B + E + 816` bytes, and from Gloas `48 S + 896`. -/
theorem lightClientBootstrap_maxSize_lt_of_small
    -- The larger of the two sizes is below `2^32`.
    (small : 48 * preset.SYNC_COMMITTEE_SIZE.toNat +
      max (preset.BYTES_PER_LOGS_BLOOM.toNat + preset.MAX_EXTRA_DATA_BYTES.toNat + 816) 896 <
        2 ^ 32) :
    ∃ bound, (SszType.desc (LightClientBootstrap preset fork)).maxSize = some bound ∧
      bound < 2 ^ 32 := by
  obtain ⟨header, headerSize, headerLe⟩ := maxSize_lightClientHeader_le preset fork
  -- A bootstrap is the header, the committee and its branch.
  have fields : (SszType.desc (LightClientBootstrap preset fork)).maxSize =
      Desc.fieldsMaxSize [SszType.desc (LightClientHeader preset fork),
        SszType.desc (SyncCommittee preset),
        SszType.desc (Vector Bytes32 (Nat.log2 (currentSyncCommitteeGindex fork)))] := rfl
  -- The committee is fixed in size, so it takes that size and no offset.
  have committee := (bounds_of_fixedSize _ (fixedSize_syncCommittee preset)).2
  have committeeFixed := offsetWidth_of_fixedSize (fixedSize_syncCommittee preset)
  have branch :
      (SszType.desc (Vector Bytes32 (Nat.log2 (currentSyncCommitteeGindex fork)))).maxSize =
        some (Nat.log2 (currentSyncCommitteeGindex fork) * 32) := rfl
  have branchFixed : offsetWidth
      (SszType.desc (Vector Bytes32 (Nat.log2 (currentSyncCommitteeGindex fork)))) = 0 := rfl
  rw [fields]
  simp only [Desc.fieldsMaxSize, headerSize, committee, committeeFixed, branch, branchFixed,
    Option.bind_some, bind, pure]
  refine ⟨_, rfl, ?_⟩
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the header has no execution payload header, and the branch has 11 hashes.
    obtain ⟨fixedSize, fixed⟩ := lightClientHeader_of_gloas (preset := preset) gloas
    rw [headerSize, Option.some.injEq] at fixedSize
    have eleven : (currentSyncCommitteeGindex fork).log2 = 11 := by
      simp only [currentSyncCommitteeGindex, gloas, ite_true]
      decide
    rw [fixed, eleven]
    omega
  · -- Before Gloas the branch has at most 6 hashes, and the header offset at most 4 bytes.
    have six : (currentSyncCommitteeGindex fork).log2 ≤ 6 := by
      simp only [currentSyncCommitteeGindex, gloas, ite_false]
      split <;> decide
    have offset : offsetWidth (SszType.desc (LightClientHeader preset fork)) ≤ 4 := by
      unfold offsetWidth
      split <;> decide
    omega

/-- When the preset is small, the SSZ bootstrap refuses exactly when the bootstrap does.

It refuses with the same error.

The bootstrap type is lawful when the logs bloom and the sync committee are not empty. -/
theorem apiSszOr500_bootstrapFor_eq_error_iff_of_small [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The larger bootstrap size is below `2^32`, as in the bound above.
    (small : 48 * preset.SYNC_COMMITTEE_SIZE.toNat +
      max (preset.BYTES_PER_LOGS_BLOOM.toNat + preset.MAX_EXTRA_DATA_BYTES.toNat + 816) 896 <
        2 ^ 32)
    {config : Config} {store : Store preset fork} {root : Root} {error : ErrorMessage} :
    -- The SSZ answer refuses with an error.
    (bootstrapFor config store root >>= apiSszOr500) = .error error ↔
      -- Exactly when the bootstrap refuses with it.
      bootstrapFor config store root = .error error := by
  obtain ⟨bound, largest, fits⟩ := lightClientBootstrap_maxSize_lt_of_small (fork := fork) small
  exact apiSszOr500_bind_eq_error_iff fun bootstrap _ =>
    Serialization.Ssz.SszType.serialize_exists_ok_of_maxSize bootstrap largest fits

/-- On the mainnet and minimal presets, every encoding of a bootstrap stays below `2^32` bytes. -/
theorem lightClientBootstrap_maxSize_lt (presets : preset = .mainnet ∨ preset = .minimal) :
    ∃ bound, (SszType.desc (LightClientBootstrap preset fork)).maxSize = some bound ∧
      bound < 2 ^ 32 := by
  rcases presets with rfl | rfl <;> exact lightClientBootstrap_maxSize_lt_of_small (by decide)

/-- On the mainnet and minimal presets, the SSZ bootstrap refuses exactly when the bootstrap does.

It refuses with the same error. -/
theorem apiSszOr500_bootstrapFor_eq_error_iff (presets : preset = .mainnet ∨ preset = .minimal)
    {config : Config} {store : Store preset fork} {root : Root} {error : ErrorMessage} :
    (bootstrapFor config store root >>= apiSszOr500) = .error error ↔
      bootstrapFor config store root = .error error := by
  rcases presets with rfl | rfl <;> exact apiSszOr500_bootstrapFor_eq_error_iff_of_small (by decide)

/-- A sync committee of 89478485 keys or more, so of `2^32` bytes or more, has no SSZ encoding. -/
private theorem serialize_syncCommittee_ne_ok (large : 89478485 ≤ preset.SYNC_COMMITTEE_SIZE.toNat)
    (committee : SyncCommittee preset) (data : ByteArray) :
    SszType.serialize committee ≠ .ok data := by
  have : NeZero preset.SYNC_COMMITTEE_SIZE.toNat := ⟨by omega⟩
  intro wrote
  -- An encoding has the width of the type, and a container refuses one of `2^32` bytes or more.
  have sized := SszType.serialize_size (fixedSize_syncCommittee preset) wrote
  rw [SszType.serialize_ok_iff] at wrote
  obtain ⟨parts, -, assembled⟩ := checksPassed (step := serializeFields _ _) wrote
  have small := assemble_nameable _ _ _ assembled
  rw [← assemble_size _ _ _ assembled] at small
  have four : 2 ^ (8 * bytesPerOffset) = 2 ^ 32 := rfl
  omega

/-- With a sync committee of 89478485 keys or more, every bootstrap gets code 500 in SSZ.

Its keys and aggregate key then take `2^32` bytes or more, wider than an SSZ container can be.

The bound is not tight: the header and the branch make a slightly smaller committee fail too.

So the SSZ equivalence for small presets cannot drop its size premise, which fails here. -/
theorem apiSszOr500_bootstrap_of_large [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    -- A sync committee holds 89478485 keys or more, of 48 bytes each.
    (large : 89478485 ≤ preset.SYNC_COMMITTEE_SIZE.toNat)
    -- Any bootstrap of the preset, at any fork.
    (bootstrap : LightClientBootstrap preset fork) :
    -- Its SSZ answer is the error with code 500.
    apiSszOr500 bootstrap = .error (internalError "no SSZ of a value") := by
  have : NeZero preset.SYNC_COMMITTEE_SIZE.toNat := ⟨by omega⟩
  cases wrote : SszType.serialize bootstrap with
  | error fault =>
    have encoded : SszType.encode bootstrap = .error fault := wrote
    simp [apiSszOr500, toApiSsz, encoded, Except.mapError]
  | ok data =>
    exfalso
    rw [SszType.serialize_ok_iff] at wrote
    -- The header comes first, then the committee, whose encoding would have to succeed.
    obtain ⟨parts, fields, -⟩ := checksPassed (step := serializeFields _ _) wrote
    obtain ⟨headerBytes, -, rest⟩ := checksPassed fields
    obtain ⟨committeeBytes, committee, -⟩ := checksPassed rest
    exact serialize_syncCommittee_ne_ok large bootstrap.currentSyncCommittee committeeBytes
      (SszType.serialize_ok_iff.mpr committee)

end EthLib.Consensus.BeaconApi
