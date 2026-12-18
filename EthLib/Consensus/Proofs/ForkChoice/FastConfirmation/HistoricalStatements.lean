module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
public import EthLib.Consensus.Proofs.ForkChoice.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Sets
public import EthLib.Consensus.Proofs.Transition.FfgJustification

/-!
# Observations for historical-anchor transport

These predicates state the observations and evidence alternatives of the historical endpoint.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- The state is held by the store or obtained by processing slots toward a held child. -/
def CountedState (store : Store preset) (config : Config)
    (state : BeaconState preset fork) : Prop :=
  ∃ (root : Root) (base : BeaconState preset fork), store.blockStates[root]? = some ⟨fork, base⟩ ∧
    (state = base ∨ ∃ (checks : SignatureChecks) (slot : Slot) (childRoot : Root)
      (child : ForkedBeaconBlock preset), store.blocks[childRoot]? = some child ∧
      child.parentRoot = root ∧ slot ≤ child.slot ∧
      processSlots config checks base slot = .ok state)

/-- The validators active at the state's current epoch. -/
def activeVoters (state : BeaconState preset fork) : Finset ValidatorIndex :=
  (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset

/-- Stake of the source state that may leave the active set soon. -/
def exitReserve (config : Config) (source : BeaconState preset fork) : Nat :=
  -- The reserve counts the active validators whose exit epoch is near.
  --
  -- A near exit epoch is at most two epochs after the current one.
  stake (fun v => balanceAt source v.toNat)
    {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
      validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 2} +
    -- From Electra, it adds the exit and consolidation churn limits.
    --
    -- It also adds the balances left to consume.
    --
    -- A churn limit that fails to read counts as 0.
    if electra : .pectra ≤ fork then
      ((exitChurnLimitAtFork config source).toOption.getD 0).toNat +
        (source.exitBalanceToConsume electra).toNat +
        ((getConsolidationChurnLimit config source).toOption.getD 0).toNat +
        (source.consolidationBalanceToConsume electra).toNat +
        -- From Electra, it also adds a slack of `2 * MAX_EFFECTIVE_BALANCE_ELECTRA`.
        2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    -- Before Electra, it adds the validator churn limit, at least 1, times `MAX_EFFECTIVE_BALANCE`.
    else max 1 ((getValidatorChurnLimit config source).toOption.getD 0).toNat *
      preset.MAX_EFFECTIVE_BALANCE.toNat

/-- Every block held by the store has a nonzero state root. -/
def HeldStateRootsNonzero (store : Store preset) : Prop :=
  ∀ (r : Root) (b : ForkedBeaconBlock preset), store.blocks[r]? = some b →
    b.stateRoot ≠ Vector.replicate 32 0

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock
  assignment genesisTimeMs) J}

/-- Honest duties due by the horizon produce votes that pass their target-state committee check. -/
def ValidatedDutyVotes (last : Nat) : Prop :=
  ∀ v ∈ J, ∀ slot committeeIndex deadline,
    assignment.committee v slot = some committeeIndex →
    IsAttestationDeadline fork config genesisTimeMs slot deadline →
    e.startTime ≤ deadline → deadline ≤ last →
    ∃ n attestation indexed, VoteAt e v slot committeeIndex deadline n attestation indexed ∧
      ∀ withTarget target,
        ((e.world n).state v).storeTargetCheckpointState config checks
          attestation.data.target =
          .ok withTarget →
        withTarget.checkpointState attestation.data.target = .ok target →
        checkAttestationCommittees config target.state attestation = .ok ()

/-- Honest assignment duties agree with the committee windows read from each eligible head. -/
def AssignmentWindowAgreement (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
    ∀ (head : ForkChoiceNode) current first finish participants,
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).getCurrentSlot config = .ok current → finish < current →
    (∀ headState, ((e.world k).state w).blockState fork head.root = .ok headState →
      (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        (computeEpochAtSlot preset first).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) →
    ((e.world k).state w).getCommitteesBetweenSlots config fork head.root first finish =
      .ok participants →
    ∀ v ∈ J, v ∈ participants ↔ ∃ slot committeeIndex, first ≤ slot ∧ slot ≤ finish ∧
      assignment.committee v slot = some committeeIndex

/-- Each later window weight read above a parent also succeeds with the source state's balances.

The receiver's head descends from the parent, and the window starts at the slot after the parent.

The window ends at the slot before the receiver's current slot.

A theorem derives it from a source on the parent's chain, or two honest stores collide. -/
def SourceWindowReadsAbove (parentRoot : Root) (parent : ForkedBeaconBlock preset)
    (call last : Nat) (source : BeaconState preset fork) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) state current first finish maximum,
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ last →
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).isAncestor fork head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentSlot config = .ok current →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok finish →
    ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok ⟨fork, state⟩ →
    ((e.world k).state w).computeCommitteeWeightBetweenSlots config fork head.root
        state first finish =
      .ok maximum →
    ∃ sourceMaximum,
      ((e.world k).state w).computeCommitteeWeightBetweenSlots config fork head.root source first
        finish = .ok sourceMaximum

/-- The source reads above a parent up to a horizon hold up to any earlier horizon. -/
theorem SourceWindowReadsAbove.of_le {parentRoot : Root} {parent : ForkedBeaconBlock preset}
    {call last earlier : Nat} {source : BeaconState preset fork}
    (reads : SourceWindowReadsAbove (e := e) parentRoot parent call last source)
    (le : earlier ≤ last) :
    SourceWindowReadsAbove (e := e) parentRoot parent call earlier source :=
  fun w hw k head state current first finish maximum low high =>
    reads w hw k head state current first finish maximum low (high.trans le)

/-- Honest stores have current epochs within the approved horizon. -/
def HonestStoreEpochsBounded (horizon : Epoch) (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ last →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon

/-- A vote below a known block, with a slot in the window of the store's head after that block.

The head descends from the block, and the store's epoch is at most two epochs after the block's.

The window ends at the slot before the store's current slot.

The vote has an origin, and the members are the committees of the head state in the window. -/
def VoteInHeadWindow (config : Config) (store : Store preset) (parentRoot : Root)
    (parent : ForkedBeaconBlock preset) (members : Std.TreeSet ValidatorIndex)
    (v : ValidatorIndex) (attestation : Attestation preset fork) : Prop :=
  ∃ (head : ForkChoiceNode) (current first finish : Slot) (epoch : Epoch),
    store.getHead config fork = .ok head ∧
    store.blocks[parentRoot]? = some parent ∧
    store.isAncestor fork ⟨head.root, .pending⟩ ⟨parentRoot, .pending⟩ = .ok true ∧
    store.getCurrentSlot config = .ok current ∧
    store.getCurrentStoreEpoch config = .ok epoch ∧
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 ∧
    addChecked parent.slot 1 = .ok first ∧ subChecked current 1 = .ok finish ∧
    store.getCommitteesBetweenSlots config fork head.root first finish = .ok members ∧
    store.VoteOrigin config v attestation ∧
    store.isAncestor fork ⟨attestation.data.beaconBlockRoot, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true ∧
    first ≤ attestation.data.slot ∧ attestation.data.slot ≤ finish

/-- From the first time to the last, each voter below the parent is in each honest head's window. -/
def VotersInHeadWindow (parentRoot : Root) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    ∀ parent members v (attestation : Attestation preset fork),
    VoteInHeadWindow config ((e.world k).state w) parentRoot parent members v attestation →
    v ∈ members

/-- The voters activated at the target of a vote two epochs after the parent are in the window.

Every other voter below the parent lies in the window by a proof. -/
def NewlyActiveVotersInHeadWindow (parentRoot : Root) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    ∀ parent members v (attestation : Attestation preset fork)
      (targetState : BeaconState preset fork) (voter : Validator),
    VoteInHeadWindow config ((e.world k).state w) parentRoot parent members v attestation →
    (computeEpochAtSlot preset parent.slot).toNat + 2 = attestation.data.target.epoch.toNat →
    ((e.world k).state w).checkpointStates[attestation.data.target]? = some ⟨fork, targetState⟩ →
    targetState.validators.data[v.toNat]? = some voter →
    voter.activationEpoch = attestation.data.target.epoch →
    v ∈ members

/-- Honest stores do not hold the parent of the anchor before the deadline. -/
def AnchorParentAbsent (last : Nat) : Prop :=
  ∀ a ∈ J, ∀ i, (e.world i).time ≤ last →
    ((e.world i).state a).blocks[anchorBlock.parentRoot]? = none

/-- The drift bound compares honest source and receiver stakes in the windows after a parent.

It asks only of an up-to-date receiver whose head descends from the parent, which it holds.

The receiver's epoch is at most two epochs after the parent's.

Its justified epoch is at least the source checkpoint's, and its justified block reads it.

The window starts at the slot after the parent and ends at the slot before the receiver's slot. -/
def WindowMarginDriftNear (parentRoot : Root) (parent : ForkedBeaconBlock preset)
    (call last : Nat) (checkpoint : Checkpoint) (source : BeaconState preset fork) (shift : Nat) :
    Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) state score sourceScore current epoch first finish maximum
    sourceMaximum,
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).blocks[parentRoot]? = some parent →
    ((e.world k).state w).isAncestor fork head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentSlot config = .ok current →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    checkpoint.epoch ≤ ((e.world k).state w).justifiedCheckpoint.epoch →
    ((e.world k).state w).getCheckpointBlock fork ((e.world k).state w).justifiedCheckpoint.root
      checkpoint.epoch = .ok checkpoint.root →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok finish →
    ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok ⟨fork, state⟩ →
    computeProposerScore config state = .ok score →
    computeProposerScore config source = .ok sourceScore →
    ((e.world k).state w).computeCommitteeWeightBetweenSlots config fork head.root
        state first finish =
      .ok maximum →
    ((e.world k).state w).computeCommitteeWeightBetweenSlots config fork head.root
        source first finish =
      .ok sourceMaximum →
    ∀ p q : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) → (∀ v ∈ q, v ∈ J) →
    let sourceWeight := fun v => if v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
      then balanceAt source v.toNat else 0
    let receiverWeight := fun v => if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset
      then balanceAt state v.toNat else 0
    2 * stake sourceWeight p + stake sourceWeight q + maximum.toNat + score.toNat ≤
      2 * stake receiverWeight p + stake receiverWeight q + sourceMaximum.toNat +
        sourceScore.toNat + shift

/-- The drift bound above a parent up to a horizon holds up to any earlier horizon. -/
theorem WindowMarginDriftNear.of_le {parentRoot : Root} {parent : ForkedBeaconBlock preset}
    {call last earlier : Nat} {checkpoint : Checkpoint} {source : BeaconState preset fork}
    {shift : Nat}
    (drift : WindowMarginDriftNear (e := e) parentRoot parent call last checkpoint source shift)
    (le : earlier ≤ last) :
    WindowMarginDriftNear (e := e) parentRoot parent call earlier checkpoint source shift :=
  fun w hw k head state score sourceScore current epoch first finish maximum sourceMaximum low
    high => drift w hw k head state score sourceScore current epoch first finish maximum
    sourceMaximum low (high.trans le)

/-- An assumption on the run: a near receiver justified after a call's source reads the source.

The justified epoch is at most the call's target epoch, and the checkpoint is not the target.

It asks it only of the receivers that the drift bound reads.

The read is the source's block at the source's epoch, on the justified block's own chain.

Two honest stores may collide instead. -/
def EarlyJustifiedReadsSource (parentRoot : Root) (parent : ForkedBeaconBlock preset)
    (call last : Nat) (checkpoint target : Checkpoint) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) epoch,
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).blocks[parentRoot]? = some parent →
    ((e.world k).state w).isAncestor fork head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    -- The justified epoch is after the source's and at most the target's.
    checkpoint.epoch < ((e.world k).state w).justifiedCheckpoint.epoch →
    ((e.world k).state w).justifiedCheckpoint.epoch ≤ target.epoch →
    ((e.world k).state w).justifiedCheckpoint ≠ target →
    ((e.world k).state w).getCheckpointBlock fork ((e.world k).state w).justifiedCheckpoint.root
      checkpoint.epoch = .ok checkpoint.root ∨ HonestCollision (e := e) last

/-- A near receiver justified at most at the bound reads the source checkpoint.

Its justified epoch is at least the checkpoint's, and its justified block reads the checkpoint.

It asks it only of the receivers that the drift bound reads.

Two honest stores may collide instead. -/
def NearJustifiedReadsSource (parentRoot : Root) (parent : ForkedBeaconBlock preset)
    (call last : Nat) (checkpoint : Checkpoint) (bound : Epoch) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) epoch,
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).blocks[parentRoot]? = some parent →
    ((e.world k).state w).isAncestor fork head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    ((e.world k).state w).justifiedCheckpoint.epoch ≤ bound →
    (checkpoint.epoch ≤ ((e.world k).state w).justifiedCheckpoint.epoch ∧
      ((e.world k).state w).getCheckpointBlock fork ((e.world k).state w).justifiedCheckpoint.root
        checkpoint.epoch = .ok checkpoint.root) ∨ HonestCollision (e := e) last

/-- With no collision up to a horizon, the reads hold up to any earlier horizon. -/
theorem NearJustifiedReadsSource.of_le {parentRoot : Root} {parent : ForkedBeaconBlock preset}
    {call last earlier : Nat} {checkpoint : Checkpoint} {bound : Epoch}
    (reads : NearJustifiedReadsSource (e := e) parentRoot parent call last checkpoint bound)
    (le : earlier ≤ last) (clear : ¬HonestCollision (e := e) last) :
    NearJustifiedReadsSource (e := e) parentRoot parent call earlier checkpoint bound :=
  fun w hw k head epoch low high upToDate headOk parentOk descends epochOk near boundLe =>
    .inl ((reads w hw k head epoch low (high.trans le) upToDate headOk parentOk descends epochOk
      near boundLe).resolve_right clear)

/-- The active stake of a balance state is bounded by the supplied cap. -/
def ActiveStakeAtMost (cap : Nat) (state : BeaconState preset fork) : Prop :=
  stake (fun v => balanceAt state v.toNat)
    (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ cap

/-- Every honest checkpoint state read before the deadline has active stake at most the cap. -/
def CheckpointStakeCeiling (cap last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k checkpoint state, (e.world k).time ≤ last →
    ((e.world k).state w).checkpointState checkpoint = .ok ⟨fork, state⟩ →
      ActiveStakeAtMost cap state

/-! ## From Gloas: honest registries stay within the limit -/

/-- Honest held block states and justified states have their registries within the limit.

This holds for each honest store at each event up to time `last`. -/
def HonestRegistriesWithinLimit (last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
    HeldRegistriesWithinLimit ((e.world k).state w) fork ∧
    ∀ state : BeaconState preset fork,
      ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
        .ok ⟨fork, state⟩ → state.RegistryWithinLimit

/-- Honest registries stay within the limit at every fork when they do from Gloas.

Before Gloas the type of the registry bounds it. -/
theorem honestRegistries_of_gated {last : ℕ}
    (registries : .glamsterdam ≤ fork → HonestRegistriesWithinLimit (e := e) last) :
    HonestRegistriesWithinLimit (e := e) last := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact registries gloas
  have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
  exact fun _ _ _ _ => ⟨fun _ state _ => BeaconState.registryWithinLimit_of_lt before state,
    fun state _ => BeaconState.registryWithinLimit_of_lt before state⟩

/-- From Gloas, honest registries stay within the limit while the stores' epochs stay bounded. -/
theorem Execution.honestRegistries_of_room
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest validator starts from the anchor's store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- An epoch horizon and a last time.
    {horizon : Epoch} {last : ℕ}
    -- Up to time `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The anchor's registry leaves room under the limit for deposits up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon) :
    -- Up to time `last`, honest held and justified states have registries within the limit.
    HonestRegistriesWithinLimit (e := e) last := by
  intro w member k time
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored) k w member
  obtain ⟨current, currentOk, _, _⟩ :=
    forward.slots_le_current slots anchorSlot
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  exact forward.registriesWithinLimit_of_room gloas sound anchorSlot epochOk
    (bounded w member k _ time epochOk) room

variable [DecidablePred (· ∈ J)]

/-- Each nonempty window of the head between the two slots has little Byzantine stake.

An assumption on the run: the rule does not check the Byzantine stake of later windows.

It buys each later window's margin over its adversary.

The reserve is the charge for exits.

At the near exit reserve a theorem bounds those exits, so they are not assumed.

On minimal at the near exit reserve, it fails at full churn of exits, even with no adversary. -/
def SourceWindowReserveWith (store : Store preset) (head : Root)
    (source : BeaconState preset fork) (first last : Slot) (reserve : ℕ) : Prop :=
  ∀ low high participants, first ≤ low → low ≤ high → high ≤ last →
    store.getCommitteesBetweenSlots config fork head low high = .ok participants →
    -- Each window's Byzantine stake plus half the reserve is within its threshold share.
    --
    -- That share is of the window's active stake.
    --
    -- Stakes are the source state's balances of the window's members active at the source.
    100 * stake (fun v => balanceAt source v.toNat)
        {v ∈ Store.activeMembers source participants | v ∉ J} +
      50 * reserve ≤ config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat *
        stake (fun v => balanceAt source v.toNat) (Store.activeMembers source participants)

/-- Each nonempty window of the head between the two slots has little Byzantine stake.

Its Byzantine stake plus half the exit reserve is within the threshold share of its active stake.

Stakes are the source state's balances of the window's members active at the source. -/
def SourceWindowReserve (store : Store preset) (head : Root)
    (source : BeaconState preset fork) (first last : Slot) : Prop :=
  SourceWindowReserveWith (J := J) (config := config) store head source first last
    (exitReserve config source)

/-- Each full epoch in the window omits at most the reserve of active source stake. -/
def WindowExitBoundWith (config : Config) (store : Store preset)
  (source : BeaconState preset fork)
    (head : Root) (first last : Slot) (reserve : ℕ) : Prop :=
  ∀ epoch epochStart next epochEnd epochMembers,
    computeStartSlotAtEpoch preset epoch = .ok epochStart →
    addChecked epochStart preset.SLOTS_PER_EPOCH = .ok next →
    subChecked next 1 = .ok epochEnd → first ≤ epochStart → epochEnd ≤ last →
    store.getCommitteesBetweenSlots config fork head epochStart epochEnd = .ok epochMembers →
    stake (fun v => balanceAt source v.toNat)
      {v ∈ activeVoters source | v ∉ epochMembers} ≤ reserve

/-- Each full epoch in the window omits at most the exit reserve of active source stake. -/
def WindowExitBound (store : Store preset) (source : BeaconState preset fork)
    (head : Root) (first last : Slot) : Prop :=
  WindowExitBoundWith config store source head first last (exitReserve config source)

/-- All honest stores hold only blocks with nonzero state roots through the horizon. -/
def HeldBlockStateRootsNonzero (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last → HeldStateRootsNonzero ((e.world k).state w)

omit [DecidablePred (· ∈ J)] in
/-- An honest held copy of the anchor block has a nonzero state root. -/
theorem Execution.anchor_stateRoot_nonzero {anchor : Store preset}
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchored : ∀ w ∈ J, e.start w = anchor) {last : Nat}
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    {u : ValidatorIndex} (honest : u ∈ J) {n : Nat} (inTime : (e.world n).time ≤ last) :
    anchorBlock.stateRoot ≠ Vector.replicate 32 0 := by
  obtain ⟨root, _, anchorFound⟩ := (e.forwardReachableWith
    (fun w hw => (anchored w hw) ▸ Store.ForwardReachableWith.anchor anchorStore) n u
      honest).reachable.anchor_known
  exact roots u honest n inTime root ⟨fork, anchorBlock⟩ anchorFound

omit [DecidablePred (· ∈ J)] in
open Serialization.Ssz SszType in
/-- The anchor state does not hash to the zero root, as no honest store holds a zero state root.

It assumes honest stores start at the store initialized from the anchor state and block.

Held blocks have nonzero state roots through `last`; an honest validator has an event by then. -/
theorem anchorState_hash_nonzero {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) {last : ℕ}
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    {u : ValidatorIndex} (honest : u ∈ J) {n : ℕ} (inTime : (e.world n).time ≤ last) :
    hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
  intro zero
  have reached := e.reachable (fun x hx => (start x hx).symm ▸ Store.ReachableAt.anchor anchored)
    n u honest
  rw [reached.anchorState_root, Except.ok.injEq] at zero
  exact e.anchor_stateRoot_nonzero anchored start nonzero honest inTime zero

/-- No honest validator has a true slashed flag in a counted state through the horizon. -/
def HonestCountedStatesUnslashed (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (state : BeaconState preset fork), (e.world k).time ≤ last →
    CountedState ((e.world k).state w) config state →
    ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false

/-- Every up-to-date honest head descends from the root throughout the half-open time interval. -/
def HonestHeadsCover (root : Root) (first last : Nat) : Prop :=
  ∀ earlier, first ≤ earlier → earlier < last → ∀ a ∈ J, ∀ i hd,
    (e.world i).time = earlier →
    UpToDate config checks sources (e.world i).time ((e.world i).view a) ((e.world i).state a) →
    ((e.world i).state a).getHead config fork = .ok hd →
    ((e.world i).state a).isAncestor fork hd ⟨root, .pending⟩ = .ok true

omit [DecidablePred (· ∈ J)] in
/-- Coverage over an interval covers every subinterval. -/
theorem honestHeadsCover_mono {root : Root} {first first' last last' : ℕ}
    (cover : HonestHeadsCover (e := e) root first last) (lower : first ≤ first')
    (upper : last' ≤ last) : HonestHeadsCover (e := e) root first' last' :=
  fun earlier low high => cover earlier (lower.trans low) (Nat.lt_of_lt_of_le high upper)

/-- Every up-to-date honest store holds the root at every time of the interval. -/
def HonestHoldsFrom (root : Root) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ∃ block : ForkedBeaconBlock preset, ((e.world k).state w).blocks[root]? = some block

/-- The root is viable at one time in every up-to-date honest store at that time.

It is below the store's justified block, or in the store's filtered tree.

In the second case the store's justified epoch is at most the bound.

Only stores whose head read succeeds are covered. -/
def RootViableAt (root : Root) (T : Nat) (bound : Epoch) : Prop :=
  ∀ w ∈ J, ∀ k (nodes : List ForkChoiceNode) (hd : ForkChoiceNode), (e.world k).time = T →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config fork = .ok hd →
    ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes →
    ((e.world k).state w).isAncestor fork
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      ((⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes ∧
        ((e.world k).state w).justifiedCheckpoint.epoch ≤ bound)

/-- Each up-to-date honest store has the root in its filtered tree or below its justified block.

The filtered tree grows from the justified block, so either way the root does not conflict with it.

It says that no honest justified checkpoint conflicts with the root over the interval.

The checked-call headline derives it, and a few lower steps still take it as a premise. -/
def RootViable (root : Root) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (nodes : List ForkChoiceNode), first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes →
    ((e.world k).state w).isAncestor fork
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes

/-- Each up-to-date honest store with an early justified checkpoint has it comparable with the root.

This is the checkpoint-consistency half of the root's viability, for early checkpoints only.

While no later checkpoint is justified, every honest store's checkpoint is early.

So over such a stretch this still assumes the whole consistency.

Realized justification at the call's head would discharge it more directly, by a rule change. -/
def EarlyJustifiedConsistent (root : Root) (epoch : Epoch) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    -- An early checkpoint has an epoch at most the given one.
    ((e.world k).state w).justifiedCheckpoint.epoch ≤ epoch →
    -- The justified block descends from the root, or the root descends from the justified block.
    ((e.world k).state w).isAncestor fork
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true ∨
      ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true

/-- Each up-to-date honest store keeps a root that strictly descends from its justified block.

This says that the root keeps a viable leaf, the other half of the root's viability.

Voting sources refreshed after empty epochs would make it more direct, by a rule change. -/
def RootKeepsViableLeaf (root : Root) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (nodes : List ForkChoiceNode), first ≤ (e.world k).time →
    (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes →
    ((e.world k).state w).isAncestor fork ⟨root, .pending⟩
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ = .ok true →
    root ≠ ((e.world k).state w).justifiedCheckpoint.root →
    -- The root stays in the store's filtered tree.
    --
    -- The filtered tree keeps such a block when a viable leaf descends from it.
    (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes

/-- Each up-to-date honest store whose justified checkpoint is after an epoch has an honest signer.

Byzantine stake below two thirds in each state that counts the votes gives such a signer.

It follows from that bound and the stake floors.

It also needs a positive inclusion delay and two conditions on the anchor. -/
def JustifiedHonestlySigned (epoch : Epoch) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (slot : Slot), first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getCurrentSlot config = .ok slot →
    epoch < ((e.world k).state w).justifiedCheckpoint.epoch →
    -- An honest validator signed a vote with that checkpoint as its target.
    --
    -- The vote is of a slot before the store's current slot, in a message sent by the store's time.
    ∃ v ∈ J, ∃ i, (e.world i).time ≤ (e.world k).time ∧ ∃ m ∈ (e.world i).sent, ∃ data,
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧
      data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < slot

/-- Byzantine stake is below two thirds of the total in each state that counts later votes. -/
def ByzantineCountedStake (epoch : Epoch) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (state : BeaconState preset fork) (total : Gwei),
    first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    -- The states are those where an up-to-date honest store over the interval counts votes.
    --
    -- Their epoch is after the given one.
    CountedState ((e.world k).state w) config state → epoch < getCurrentEpoch state →
    -- The total is the active balance of the state's epoch, at least one increment.
    getTotalActiveBalance state = .ok total →
    -- The Byzantine stake is that of the quorum voters outside the honest set.
    --
    -- The quorum voters are the unslashed validators active in the state's epoch or the one before.
    3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | v ∉ J} <
      2 * total.toNat

/-- Each near honest head of the interval omits at most the reserve per full window epoch.

A receiver is near when its store epoch is at most two epochs after `parentEpoch`.

The window starts at the given slot and ends at the slot before the store's current slot.

Later receivers are covered by the duty-epoch step, which does not read it. -/
def ReceiverWindowExitsNearWith (parentEpoch : Epoch) (source : BeaconState preset fork)
    (firstSlot : Slot) (first last : Nat) (reserve : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) (current finish : Slot) (receiverEpoch : Epoch),
    first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config fork = .ok head →
    ((e.world k).state w).getCurrentSlot config = .ok current → subChecked current 1 = .ok finish →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok receiverEpoch →
    receiverEpoch.toNat ≤ parentEpoch.toNat + 2 →
    WindowExitBoundWith config ((e.world k).state w) source head.root firstSlot finish reserve

/-- Each near honest head of the interval omits at most the exit reserve per full window epoch.

A receiver is near when its store epoch is at most two epochs after `parentEpoch`.

The window starts at the given slot and ends at the slot before the store's current slot.

Later receivers are covered by the duty-epoch step, which does not read it. -/
def ReceiverWindowExitsNear (parentEpoch : Epoch) (source : BeaconState preset fork)
    (firstSlot : Slot) (first last : Nat) : Prop :=
  ReceiverWindowExitsNearWith (e := e) parentEpoch source firstSlot first last
    (exitReserve config source)

omit [DecidablePred (· ∈ J)] in
open Classical in
/-- The honest duties of one complete epoch outweigh the rest of the stake and the boost.

The epoch starts at the first time or later and ends by the given time.

The stakes are the balances of the state's unslashed active validators. -/
def LateMargin (preset : Preset) (config : Config) (genesisTimeMs : UInt64)
    (assignment : Assignment preset) (J : Set ValidatorIndex) [DecidablePred (· ∈ J)]
    (first time : ℕ) (state : BeaconState preset fork) (boost : ℕ) : Prop :=
  ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
    computeStartSlotAtEpoch preset epoch = .ok begin ∧
    addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
    computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
    computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
    first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
    stake (fun v => balanceAt state v.toNat)
        ((unslashedActiveBalances state).map (·.1)).toFinset + boost <
      2 * stake (fun v => balanceAt state v.toNat)
        {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ J ∧
          ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
            assignment.committee v slot = some committeeIndex}

/-- Honest stores more than two epochs past the parent's epoch have the late majority.

The majority reads the stakes of the store's justified state and its boost. -/
def LateDutyMajority (parentEpoch : Epoch) (first last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k (epoch : Epoch) (state : BeaconState preset fork),
    first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    parentEpoch.toNat + 2 < epoch.toNat →
    ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok ⟨fork, state⟩ →
    LateMargin preset config genesisTimeMs assignment J first (e.world k).time state
      (((e.world k).state w).boostScore config)

/-- The receiver can relate the root to each earlier finalized checkpoint in its current store. -/
def ReceiverFinalityCovers (w : ValidatorIndex) (k : Nat) (root : Root)
    (block : BeaconBlock preset fork) : Prop :=
  ∀ k' ≤ k,
    UpToDate config checks sources (e.world k').time ((e.world k').view w)
      ((e.world k').state w) →
    (∃ boundary,
      computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
        .ok boundary ∧ boundary ≤ block.slot ∧
      ((e.world k).state w).getCheckpointBlock fork root
        ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
    ((e.world k).state w).isAncestor fork
      ⟨((e.world k').state w).finalizedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true

/-- Every held honest state remains before the next configured fork through the horizon. -/
def HeldStatesBeforeUpgrade (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last → ∀ next ∈ config.nextConsensusFork fork,
    ∀ (root : Root) (state : BeaconState preset fork),
    ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩ →
    state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat

/-- A slot of an epoch within the horizon is before the next fork. -/
theorem beforeFork_of_epoch {horizon : Epoch}
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {slot : Slot}
    (inside : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat) :
    (∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := fun next member =>
  (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_of_le_of_lt inside (window next member))

/-- A store whose epoch is within the horizon holds states before the next fork.

Its current slot is at or after each held state, and in an epoch within the horizon. -/
theorem held_beforeFork {store : Store preset} {horizon : Epoch}
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (bounded : ∀ epoch, store.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon) :
    (∀ epoch, store.getCurrentStoreEpoch config = .ok epoch →
      ∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ epoch.toNat →
        (∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
    ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        (∀ next ∈ config.nextConsensusFork fork,
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  obtain ⟨current, currentOk, -, statesLe⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have within := UInt64.le_iff_toNat_le.mp (bounded _ epochOk)
  have currentNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  refine ⟨fun epoch ok slot inside => ?_, fun root state stored => ?_⟩
  · have := UInt64.le_iff_toNat_le.mp (bounded epoch ok)
    exact beforeFork_of_epoch window positive (by omega)
  · have low := UInt64.le_iff_toNat_le.mp (statesLe root state stored)
    exact beforeFork_of_epoch window positive
      (Nat.le_trans (Nat.div_le_div_right low) (currentNat ▸ within))

omit [DecidablePred (· ∈ J)] in
/-- Honest stores whose epochs stay within a horizon before the next fork hold states before it.

It discharges the premise that every held honest state is before the next fork. -/
theorem Execution.heldStatesBeforeUpgrade_of_bounded {anchor : Store preset}
    {horizon : Epoch} {limit : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit) :
    HeldStatesBeforeUpgrade (e := e) limit := by
  intro w honest k time next member root state stored
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  exact (held_beforeFork forkWindow positive slots anchorSlot forward.forwardReachable
    (fun epoch ok => bounded w honest k epoch time ok)).2 root state stored next member

/-- Every run to a held state meets direct safety's stake floor at the selected epoch horizon. -/
def HeldRunStakeFloor {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (horizon : Epoch) (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last → ∀ (root : Root) (state : BeaconState preset fork),
    ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩ →
    ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
    DirectSafety.EnoughStake (pre.append tail) horizon.toNat

/-- Eligible held terminal states have more than three halves of one balance increment in stake. -/
def HeldTerminalStakeFloor (horizon : Epoch) (last : Nat) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last → ∀ (root : Root) (state : BeaconState preset fork),
    ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩ →
    (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
    GENESIS_EPOCH + 1 < getCurrentEpoch state →
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)

/-- An honest store has two runs from the anchor to held states that give direct-safety evidence.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def HistoricalDirectSafetyEvidence {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : Nat) : Prop :=
  ∃ w ∈ J, ∃ i k, i ≤ k ∧ (e.world k).time ≤ time ∧
    -- The earlier finalized epoch is at most the later justified epoch.
    ((e.world i).state w).finalizedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch ∧
    -- The later justified root does not read the earlier finalized root at that epoch.
    ((e.world k).state w).getCheckpointBlock fork ((e.world k).state w).justifiedCheckpoint.root
      ((e.world i).state w).finalizedCheckpoint.epoch ≠
        .ok ((e.world i).state w).finalizedCheckpoint.root ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView config ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView config ⟨fork, stateB⟩),
      (∃ r : Root, ((e.world i).state w).blockStates[r]? = some ⟨fork, stateA⟩) ∧
      (∃ r : Root, ((e.world k).state w).blockStates[r]? = some ⟨fork, stateB⟩) ∧
      -- A terminal view of the first state has the store's earlier finalized checkpoint.
      va.state.finalizedCheckpoint = ((e.world i).state w).finalizedCheckpoint ∧
      -- A terminal view of the second state has the store's later justified checkpoint.
      vb.state.currentJustifiedCheckpoint = ((e.world k).state w).justifiedCheckpoint ∧
      -- The evidence is the direct-safety stake inequality, or hash evidence on the two runs.
      --
      -- It is relative to the anchor, and its drift counts from the anchor.
      DirectSafety.AccountableOrHashEvidence pre left right
        ((e.world k).state w).justifiedCheckpoint.epoch.toNat

/-- The justified and unrealized justified checkpoints of honest stores agree at each epoch.

The stores are at events by the time, and the epoch is at most the horizon. -/
def SelectedCheckpointsAgree (horizon : Epoch) (last : Nat) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
    ∀ first second : Checkpoint,
    (first = ((e.world i).state a).justifiedCheckpoint ∨
      first = ((e.world i).state a).unrealizedJustifiedCheckpoint) →
    (second = ((e.world j).state b).justifiedCheckpoint ∨
      second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
    first.epoch = second.epoch → first.epoch ≤ horizon → first = second

/-- Two honest stores hold different justified checkpoints of one epoch, with evidence.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def CrossStoreJustifiedEvidence {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : Nat) : Prop :=
  -- The stores are at events by the time.
  ∃ a ∈ J, ∃ b ∈ J, ∃ i j, (e.world i).time ≤ time ∧ (e.world j).time ≤ time ∧
    ∃ first second : Checkpoint,
      -- Each checkpoint is the justified or unrealized justified checkpoint of its store.
      (first = ((e.world i).state a).justifiedCheckpoint ∨
        first = ((e.world i).state a).unrealizedJustifiedCheckpoint) ∧
      (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) ∧
      first.epoch = second.epoch ∧ first ≠ second ∧
    -- The runs go from the anchor to the two held states.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView config ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView config ⟨fork, stateB⟩),
      (∃ r : Root, ((e.world i).state a).blockStates[r]? = some ⟨fork, stateA⟩) ∧
      (∃ r : Root, ((e.world j).state b).blockStates[r]? = some ⟨fork, stateB⟩) ∧
      -- For each store, a terminal view of a held state has that store's checkpoint.
      --
      -- The checkpoint is the current justified field of the view.
      va.state.currentJustifiedCheckpoint = first ∧
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The evidence is the direct-safety stake inequality on those runs, or hash evidence on them.
      --
      -- Its drift counts from the anchor, up to one epoch past the common epoch.
      DirectSafety.AccountableOrHashEvidence pre left right first.epoch.toNat

/-- An honest finality conflicts with a held state's justification, with evidence from two runs. -/
def HeldStateFinalityEvidence {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : Nat) : Prop :=
  -- The finalized checkpoint is that of an honest store, at an event by the time.
  --
  -- The held state is held by an honest store, the same one or another, at an event by the time.
  ∃ a ∈ J, ∃ b ∈ J, ∃ i j, (e.world i).time ≤ time ∧ (e.world j).time ≤ time ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView config ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView config ⟨fork, stateB⟩),
      (∃ r : Root, ((e.world i).state a).blockStates[r]? = some ⟨fork, stateA⟩) ∧
      (∃ r : Root, ((e.world j).state b).blockStates[r]? = some ⟨fork, stateB⟩) ∧
      -- A terminal view of the first state has the finalized checkpoint.
      va.state.finalizedCheckpoint = ((e.world i).state a).finalizedCheckpoint ∧
      -- The second state is the view, with the same current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
      -- The held state's realized justified checkpoint is at the finalized epoch or later.
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ stateB.currentJustifiedCheckpoint.epoch ∧
      -- The second state's justified root does not read the finalized root at the finalized epoch.
      ((e.world j).state b).getCheckpointBlock fork stateB.currentJustifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state a).finalizedCheckpoint.root ∧
      -- The evidence is the direct-safety stake inequality on those runs, or hash evidence on them.
      --
      -- Its drift counts from the anchor, up to one epoch past the held justified epoch.
      DirectSafety.AccountableOrHashEvidence pre left right
        stateB.currentJustifiedCheckpoint.epoch.toNat

/-- Two honest stores have two runs from the anchor to held states that give direct-safety evidence.

The second store's checkpoint is its justified or its unrealized justified checkpoint.

The drift then counts up to one epoch past that checkpoint's epoch.

With enough churn since the anchor, the stake inequality holds with no accountable key. -/
def CrossStoreDirectSafetyEvidence {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (time : Nat) : Prop :=
  -- The two stores may be the same or different, at any events by the time.
  ∃ a ∈ J, ∃ b ∈ J, ∃ i j, (e.world i).time ≤ time ∧ (e.world j).time ≤ time ∧
    -- The second checkpoint is the second store's justified or unrealized justified checkpoint.
    ∃ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
      second = ((e.world j).state b).unrealizedJustifiedCheckpoint) ∧
    -- The first store's finalized epoch is at most the second checkpoint's epoch.
    ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch ∧
    -- The second root does not read the first store's finalized root.
    --
    -- The read is at the first store's finalized epoch.
    ((e.world j).state b).getCheckpointBlock fork second.root
      ((e.world i).state a).finalizedCheckpoint.epoch ≠
        .ok ((e.world i).state a).finalizedCheckpoint.root ∧
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView config ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView config ⟨fork, stateB⟩),
      (∃ r : Root, ((e.world i).state a).blockStates[r]? = some ⟨fork, stateA⟩) ∧
      (∃ r : Root, ((e.world j).state b).blockStates[r]? = some ⟨fork, stateB⟩) ∧
      -- A terminal view of the first state has the first store's finalized checkpoint.
      va.state.finalizedCheckpoint = ((e.world i).state a).finalizedCheckpoint ∧
      -- A terminal view of the second state has the second checkpoint.
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The evidence is the direct-safety stake inequality, or hash evidence on the two runs.
      --
      -- It is relative to the anchor, and its drift counts from the anchor.
      DirectSafety.AccountableOrHashEvidence pre left right second.epoch.toNat

end EthLib.Consensus.Models.Network
