module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.DirectSafety.Provenance

/-!
# Honest signers of later justified checkpoints

A store's justified checkpoint after the anchor was set by one count of votes.

The count passed only if two thirds of the active stake voted for it.

When Byzantine stake is below two thirds there, an honest validator was among the voters.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A state where a store counts votes has active stake above one and a half increments.

It assumes that no two different keys of the run to the anchor derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 36 bytes. -/
private theorem counted_stake_large {anchor : Store preset} {g : ForkedBeaconState preset}
    {horizon : Epoch} {last : Nat}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩) (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- Through `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Through `last`, every run to a held honest state meets the stake floor of direct safety.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, eligible held states have more than 3/2 of one increment in active stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ}
    -- The time of event `k` is at most `last`.
    (bound : (e.world k).time ≤ last)
    {root : Root} {base counted : BeaconState preset fork}
    -- At event `k`, the store of `w` holds the state `base` for `root`.
    (held : ((e.world k).state w).blockStates[root]? = some ⟨fork, base⟩)
    -- The counted state is `base`, or a state counted on the way to a held child of `root`.
    (shape : counted = base ∨
      ∃ (state : BeaconState preset fork) (childRoot : Root) (child : ForkedBeaconBlock preset),
        -- The store holds a child of `root`, at a slot after the slot of `state`.
        ((e.world k).state w).blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        state.slot < child.slot ∧
        -- The state `state` is `base`, or `base` advanced through slots.
        (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        -- The slot of `state` is the last of its epoch, and caching its roots gives `counted`.
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        processSlot state = .ok counted)
    -- The count is after the first two epochs.
    (later : GENESIS_EPOCH + 1 < getCurrentEpoch counted)
    -- The epoch of `counted` is at most one after the horizon.
    (upper : (getCurrentEpoch counted).toNat ≤ horizon.toNat + 1) :
    -- Three times `EFFECTIVE_BALANCE_INCREMENT` is less than twice the active stake of `counted`.
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt counted index.toNat)
        (getActiveValidatorIndices counted (getCurrentEpoch counted)).toFinset := by
  have reached := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  have early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
    ⦃state : BeaconState preset fork⦄,
      ((e.world k).state w).blockStates[root]? = some ⟨fork, state⟩ →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    fun next scheduled root state found =>
      heldEarly w honest k bound next scheduled root state found
  rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, boundary,
    countedOk⟩
  -- A pull-up counts in a held state, where the terminal floor bounds the stake of the keys.
  --
  -- Distinct keys make the stake of the keys that of the indices.
  · -- A pull-up: the terminal floor, with distinct keys.
    have floor := terminal w honest k bound root counted held upper later
    rw [stake_activeKeys_eq (reached.pubkeysDistinct_of_blockState (UInt64.le_of_eq anchorSlot)
      (absent w honest k bound) early pre genesis
        keys held)] at floor
    exact floor
  -- An epoch step on the way to a held child counts in an epoch call of the run to that child.
  --
  -- There the run floor bounds it.
  · -- An epoch step: the run floor at the epoch call.
    exact reached.countedRun_enoughStake (UInt64.le_of_eq anchorSlot) (absent w honest k bound)
      early pre keys
        (enough w honest k bound) genesis held childFound parent before path boundary
      countedOk later upper

/-- A store's justified checkpoint after an epoch has a signer from a set the count can't miss.

It assumes that no two different keys of the run to the anchor derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 36 bytes. -/
theorem Execution.justifiedSigned_at [DecidablePred (· ∈ J)] {anchor : Store preset}
    {g : ForkedBeaconState preset} {epoch horizon : Epoch} {last : Nat}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state's latest header has the slot, proposer, parent and body of the anchor block.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of that header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩) (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Through `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Through `last`, every run to a held honest state meets the stake floor of direct safety.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, eligible held states have more than 3/2 of one increment in active stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- The epoch `epoch` is at or after the anchor state's epoch.
    (afterAnchor : getCurrentEpoch anchorState ≤ epoch)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ} {slot : Slot}
    -- The time of event `k` is at most `last`.
    (high : (e.world k).time ≤ last)
    -- The current slot of the store of `w` at event `k` is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The store's justified epoch is after `epoch`.
    (later : epoch < ((e.world k).state w).justifiedCheckpoint.epoch)
    -- Take a decidable set `p` of validators.
    (p : ValidatorIndex → Prop) [DecidablePred p]
    -- In each state the store may count in, the quorum voters outside `p` hold under two thirds.
    (fewCounted : ∀ (root : Root) (base state : BeaconState preset fork) (total : Gwei),
      -- The store holds the state `base` for `root`.
      ((e.world k).state w).blockStates[root]? = some ⟨fork, base⟩ →
      -- The state is `base`, or `base` advanced to a slot at most that of a held child of `root`.
      (state = base ∨ ∃ (slot : Slot) (childRoot : Root) (child : ForkedBeaconBlock preset),
        ((e.world k).state w).blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        slot ≤ child.slot ∧ processSlots config checks base slot = .ok state) →
      -- The checkpoint block of `root` at the justified epoch is the justified root.
      ((e.world k).state w).getCheckpointBlock fork root
        ((e.world k).state w).justifiedCheckpoint.epoch =
          .ok ((e.world k).state w).justifiedCheckpoint.root →
      -- The epoch of the state is after `epoch`.
      epoch < getCurrentEpoch state →
      -- The epoch of the state is the justified epoch or the epoch after it.
      ((e.world k).state w).justifiedCheckpoint.epoch ≤ getCurrentEpoch state →
      (getCurrentEpoch state).toNat ≤
        ((e.world k).state w).justifiedCheckpoint.epoch.toNat + 1 →
      -- The epoch of the state is at most the horizon.
      (getCurrentEpoch state).toNat ≤ horizon.toNat →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- Three times the stake of the quorum voters outside `p` is less than twice `total`.
      3 * stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | ¬p v} <
        2 * total.toNat) :
    -- Some event `i` is no later than event `k`.
    ∃ v, p v ∧ ∃ i, (e.world i).time ≤ (e.world k).time ∧ ∃ m ∈ (e.world i).sent, ∃ data,
      -- The message `m` signs the vote `data` of `v`.
      (v, data) ∈ statements config checks anchorState anchorBlock m ∧
      -- The target of the vote is the store's justified checkpoint.
      data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < slot := by
  have reached := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  obtain ⟨sound, anchorEarly, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots; omega
  have apart := parameters.lookahead
  -- The checkpoint is after the anchor's epoch, so one count set it.
  have afterNat := UInt64.lt_iff_toNat_lt.mp later
  have anchorNat := UInt64.le_iff_toNat_le.mp afterAnchor
  obtain ⟨root, base, counted, pulled, held, shape, pulledOk, pulledC, changed⟩ :=
    reached.justified_counted sound (UInt64.lt_iff_toNat_lt.mpr (by omega))
  -- The count moved the checkpoint, to the counting state's current or previous epoch.
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledC)
  obtain ⟨⟨countedLater, countedEpoch⟩, rootRead⟩ : (GENESIS_EPOCH + 1 < getCurrentEpoch counted ∧
      (getCurrentEpoch counted).toNat ≤
        ((e.world k).state w).justifiedCheckpoint.epoch.toNat + 1 ∧
      ((e.world k).state w).justifiedCheckpoint.epoch.toNat ≤
        (getCurrentEpoch counted).toNat) ∧
      getBlockRoot counted ((e.world k).state w).justifiedCheckpoint.epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨late, _, _, _, _, _, _, _, _, _, _, weighed⟩
    · exact (moved (same ▸ rfl)).elim
    rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, -, -, -, -, -, epochEq, rootOk⟩
    · exact (moved same).elim
    have rootRead : getBlockRoot counted ((e.world k).state w).justifiedCheckpoint.epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root := by
      rw [← pulledC]
      exact rootOk
    refine ⟨?_, rootRead⟩
    rw [← pulledC, epochEq]
    refine ⟨late, ?_⟩
    cases current
    · simp only [Bool.false_eq_true, ↓reduceIte, getPreviousEpoch_toNat]
      have := UInt64.lt_iff_toNat_lt.mp late
      simp only [GENESIS_EPOCH] at this
      omega
    · simp
  -- The store's epoch bounds the checkpoint, and the horizon bounds the store's epoch.
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have checkpointBound := (reached.forwardReachable.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk).1
  have horizonBound := bounded w honest k _ high epochOk
  have upper : (getCurrentEpoch counted).toNat ≤ horizon.toNat + 1 := by
    have := UInt64.le_iff_toNat_le.mp checkpointBound
    have := UInt64.le_iff_toNat_le.mp horizonBound
    omega
  -- The participation of the counting state is backed by early or held votes.
  obtain ⟨anchorPending, anchorFlags⟩ :=
    DirectSafety.inherited_participation pre Run.nil parameters genesis
  obtain ⟨baseFlags, basePending, baseEarly⟩ := reached.held_participation
    (UInt64.le_of_eq anchorSlot) positive window apart anchorFlags anchorPending anchorEarly held
  -- The counting state is the held state, or one cached slot of a state on its way to a child.
  have shapeCopy := shape
  obtain ⟨state, path, cached, sameSlot⟩ : ∃ state,
      (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state) ∧
        (counted = base ∨ processSlot state = .ok counted) ∧ state.slot = counted.slot := by
    rcases shapeCopy with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨counted, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨state, path, .inr countedOk, (processSlot_slot countedOk).symm⟩
  -- The slots and the cached slot keep the backing.
  have backed : TargetFlagsVoted ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        ((e.world k).state w).votesBelow fork config checks root) counted ∧
      PendingVoted config ({vote | vote.2.target.epoch ≤ getCurrentEpoch anchorState} ∪
        ((e.world k).state w).votesBelow fork config checks root) counted := by
    rcases shape with rfl | ⟨state, -, -, -, -, -, path, -, countedOk⟩
    · exact ⟨baseFlags, basePending⟩
    · obtain ⟨stateFlags, statePending, -⟩ : TargetFlagsVoted _ state ∧
      PendingVoted config _ state ∧
          JustifiedEarly state := by
        rcases path with rfl | ⟨_, slotsOk⟩
        · exact ⟨baseFlags, basePending, baseEarly⟩
        · exact votedParticipation_processSlots positive window apart baseFlags basePending
            baseEarly slotsOk
      exact ⟨stateFlags.of_processSlot positive window countedOk,
        statePending.of_processSlot countedOk⟩
  -- Byzantine stake is below two thirds where the count ran.
  have epochLt : epoch < getCurrentEpoch counted := by
    have := countedEpoch.2
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have justifiedLe : ((e.world k).state w).justifiedCheckpoint.epoch ≤ getCurrentEpoch counted :=
    UInt64.le_iff_toNat_le.mpr countedEpoch.2
  have justifiedAfter : getCurrentEpoch anchorState <
      ((e.world k).state w).justifiedCheckpoint.epoch :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The store walks from the counting root to the justified checkpoint, less than a buffer back.
  obtain ⟨reachedSlot, path'⟩ : ∃ reachedSlot,
      state = base ∨ processSlots config checks base reachedSlot = .ok state := by
    rcases path with same | ⟨reachedSlot, slotsOk⟩
    · exact ⟨0, .inl same⟩
    · exact ⟨reachedSlot, .inr slotsOk⟩
  have walk : ((e.world k).state w).getCheckpointBlock fork root
      ((e.world k).state w).justifiedCheckpoint.epoch =
        .ok ((e.world k).state w).justifiedCheckpoint.root :=
    (reached.counted_history anchorSlot anchorHeader anchorZero
      (roots w honest k high) held path' cached
      (fun _ start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLe := countedEpoch.1
        rw [getCurrentEpoch_toNat] at epochLe
        have slotLt := Nat.lt_div_mul_add (a := counted.slot.toNat) positive
        have spread := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat epochLe
        rw [Nat.add_mul, Nat.one_mul] at spread
        rw [startNat, sameSlot]
        omega)
      rootRead
      (fun start startOk => by
        have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
        have epochLt := UInt64.lt_iff_toNat_lt.mp justifiedAfter
        rw [getCurrentEpoch_toNat] at epochLt
        have slotLt := Nat.lt_div_mul_add (a := anchorState.slot.toNat) positive
        have spread :=
          Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
        rw [Nat.succ_mul] at spread
        exact UInt64.le_iff_toNat_le.mpr (by rw [startNat]; omega))).2
  -- No state of the count is after the horizon, since the store's epoch is not.
  have stateBound := reached.forwardReachable.blockState_epoch_le_current slots
    (UInt64.le_of_eq anchorSlot) epochOk
  have insideHeld : ∀ {r : Root} {s : BeaconState preset fork},
      ((e.world k).state w).blockStates[r]? = some ⟨fork, s⟩ →
        (getCurrentEpoch s).toNat ≤ horizon.toNat :=
    fun found => Nat.le_trans (UInt64.le_iff_toNat_le.mp (stateBound _ _ found))
      (UInt64.le_iff_toNat_le.mp horizonBound)
  have few : ∀ total, getTotalActiveBalance counted = .ok total →
      3 * stake (fun index => balanceAt counted index.toNat)
        {v ∈ quorumVoters counted | ¬p v} < 2 * total.toNat := by
    intro total totalOk
    rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, -,
      countedOk⟩
    · exact fewCounted root counted counted total held (.inl rfl) walk epochLt justifiedLe
        countedEpoch.1 (insideHeld held) totalOk
    · -- Caching a slot keeps the registry, the balances and the slot that the count reads.
      obtain ⟨_, rfl⟩ := processSlot_ok countedOk
      obtain ⟨value, atFork⟩ := reached.reachable.block_of_fork childFound
      obtain ⟨childState, childStored, -⟩ :=
        reached.reachable.blockStatesFromParents (atFork ▸ childFound)
      have childSlot := reached.reachable.blockState_slot_eq anchorSlot childFound childStored
      rcases path with rfl | ⟨reachedSlot, slotsOk⟩
      · exact fewCounted root state state total held (.inl rfl) walk epochLt justifiedLe
          countedEpoch.1 (insideHeld held) totalOk
      · have slotLe : reachedSlot ≤ child.slot := by
          rw [← (processSlots_slot slotsOk).2]
          exact UInt64.le_of_lt before
        refine fewCounted root base state total held
          (.inr ⟨reachedSlot, childRoot, child, childFound, parent, slotLe, slotsOk⟩) walk
          epochLt justifiedLe countedEpoch.1 ?_ totalOk
        have epochLe : getCurrentEpoch state ≤ getCurrentEpoch childState := by
          -- The slot of the vote is before the store's current slot.
          have : state.slot ≤ childState.slot := by
            rw [childSlot, (processSlots_slot slotsOk).2]
            exact slotLe
          rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
          exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp this)
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp epochLe) (insideHeld childStored)
  -- The count reads the active stake above the floor of one increment, from the stake floors.
  -- The count's active stake is above one and a half increments.
  have large := counted_stake_large anchored start anchorSlot genesis pre keys absent
    heldEarly enough
    terminal honest high held shape countedLater upper
  -- The count passed, so a validator among the quorum voters of that set voted for the checkpoint.
  -- So an honest quorum voter voted for the checkpoint.
  obtain ⟨current, vote, member, voter, link, target⟩ :=
    processJustificationAndFinalization_exists_voter p backed.1 backed.2 large few pulledOk
      moved
  rw [pulledC] at target
  have voteEpoch : getCurrentEpoch anchorState < vote.2.target.epoch := by
    rw [target]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  rcases member with earlier | below
  · exact absurd earlier (UInt64.not_le.mpr voteEpoch)
  have voteWalk : ((e.world k).state w).getCheckpointBlock fork root vote.2.target.epoch =
      .ok vote.2.target.root := by
    rw [target]
    exact walk
  -- The vote was cast in a block that the store holds, below the counting state.
  -- The store reads it with a valid signature, and the block was sent.
  -- So the vote is a statement of a sent message, which the network model ties to its signer.
  -- The vote is a statement of a message sent by now, of a slot before the store's slot.
  obtain ⟨m, sent, signed, before⟩ := e.exists_sent_of_votesBelow anchored start anchorSlot slots
    positive apart delay honest (absent w honest k high) (heldEarly w honest k high) below
    voteWalk slotOk
  exact ⟨vote.1, voter, k, le_rfl, m, sent, vote.2, signed, target, before⟩

/-- Each up-to-date honest store's justified checkpoint after an epoch has an honest signer.

It assumes that no two different keys of the run to the anchor derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 36 bytes. -/
theorem Execution.justifiedHonestlySigned [DecidablePred (· ∈ J)] {anchor : Store preset}
    {g : ForkedBeaconState preset} {epoch horizon : Epoch} {first last : Nat}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state's latest header has the slot, proposer, parent and body of the anchor block.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      -- That header has a zero state root, as at genesis and after the processing of a block.
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The anchor store checks neither header fact; without both, a justified root may go unheld.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩) (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Through `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Through `last`, every run to a held honest state meets the stake floor of direct safety.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, eligible held states have more than 3/2 of one increment in active stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- The epoch is at or after the anchor's.
    (afterAnchor : getCurrentEpoch anchorState ≤ epoch)
    -- Byzantine stake is below two thirds wherever an honest store counts votes for a later target.
    (byzantine : ByzantineCountedStake (e := e) epoch first last) :
    -- In the window, an up-to-date honest store's later justified checkpoint has an honest signer.
    JustifiedHonestlySigned (e := e) epoch first last := by
  intro w honest k slot low high upToDate slotOk later
  -- The checkpoint was set by one count of votes.
  -- The count ran in a state the store holds, or on the way from one.
  -- The count passed, so an honest validator among the quorum voters voted for the checkpoint.
  -- Its vote was cast in a block the store holds, below the counting state.
  -- The store reads that block's attestation with a valid signature, and the block was sent.
  exact Execution.justifiedSigned_at anchored start anchorSlot anchorHeader anchorZero slots
    parameters delay genesis pre keys roots absent heldEarly bounded enough terminal
    afterAnchor honest
    high slotOk later (· ∈ J)
    fun root base state total held shape _ epochLt _ _ _ totalOk =>
      byzantine w honest k state total low high upToDate
        ⟨root, base, held, shape.imp id fun ⟨slot, childRoot, child, found, parent, le, ok⟩ =>
          ⟨checks, slot, childRoot, child, found, parent, le, ok⟩⟩ epochLt totalOk

end EthLib.Consensus.Models.Network
