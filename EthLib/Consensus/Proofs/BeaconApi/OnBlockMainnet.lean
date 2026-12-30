module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorCanVote
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.HonestProposer
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.TargetVotes
import EthLib.Consensus.Proofs.Transition.Totality.Justification

/-!
# Proofs: block admission on mainnet before Gloas

On mainnet at Electra or Fulu, a reachable store finishes every new block whose checks pass.

It also has a head, and a block computed by its proposer on that head passes `validateOnBlock`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

section Tip

variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork} {config : Config}

private theorem bind_exists_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, x = .ok a → ∃ b, g a = .ok b) :
    ∃ b, x >>= g = .ok b := by
  obtain ⟨a, rfl⟩ := first
  exact rest a rfl

private theorem liftMul_exists_ok {a b : UInt64} (fits : a.toNat * b.toNat < 2 ^ 64) :
    ∃ c, liftAccessor (liftArith (mulChecked a b)) = .ok c :=
  ⟨a * b, by rw [mulChecked_of_lt fits]; rfl⟩

private theorem toNat_of_liftMul {a b c : UInt64}
    (computed : liftAccessor (liftArith (mulChecked a b)) = .ok c) :
    c.toNat = a.toNat * b.toNat := by
  simp only [liftAccessor, liftArith, mapError_ok_iff] at computed
  exact (mulChecked_ok_iff.mp computed).2

private theorem justifyCheckpoint_exists_ok {epoch : Epoch} {justified : Bool}
    (rooted : justified = true → ∃ root, getBlockRoot state epoch = .ok root)
    (checkpoint : Checkpoint) :
    ∃ result, justifyCheckpoint state justified epoch checkpoint = .ok result := by
  unfold justifyCheckpoint
  cases justified
  · exact ⟨checkpoint, rfl⟩
  · obtain ⟨root, read⟩ := rooted rfl
    exact ⟨⟨epoch, root⟩, by simp [read, liftAccessor, Except.mapError, bind, Except.bind,
      pure, Except.pure]⟩

private theorem finalizes_exists_ok {source gap : Epoch}
    (fits : source.toNat + gap.toNat < 2 ^ 64) (justified : Bool) (currentEpoch : Epoch) :
    ∃ result, finalizes justified source gap currentEpoch = .ok result := by
  unfold finalizes
  cases justified
  · exact ⟨false, rfl⟩
  · exact ⟨source + gap == currentEpoch, by simp [addChecked_of_lt fits, liftArith, liftAccessor,
      Except.mapError, bind, Except.bind, pure, Except.pure]⟩

/-- Weighing succeeds when the root of the current epoch is read only once its votes pass. -/
private theorem weigh_exists_ok {total previous current : Gwei}
    -- The previous epoch block root can be read.
    (previousRoot : ∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root)
    -- The current epoch block root can be read whenever current votes reach two thirds.
    (currentRoot : 2 * total.toNat ≤ 3 * current.toNat →
      ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root)
    -- Products and checkpoint epoch additions fit in 64 bits.
    (totalFits : total.toNat * 2 < 2 ^ 64) (previousFits : previous.toNat * 3 < 2 ^ 64)
    -- Three times the current balance fits in 64 bits.
    (currentFits : current.toNat * 3 < 2 ^ 64)
    -- Adding 3 to the previous justified epoch fits in 64 bits.
    (oldPrevious : state.previousJustifiedCheckpoint.epoch.toNat + 3 < 2 ^ 64)
    -- Adding 2 to the current justified epoch fits in 64 bits.
    (oldCurrent : state.currentJustifiedCheckpoint.epoch.toNat + 2 < 2 ^ 64) :
    -- Weighing justification and finalization succeeds.
    ∃ after, weighJustificationAndFinalization state total previous current = .ok after := by
  unfold weighJustificationAndFinalization
  dsimp only
  refine bind_exists_ok (liftMul_exists_ok previousFits) fun _ _ => ?_
  refine bind_exists_ok (liftMul_exists_ok totalFits) fun threshold thresholdOk => ?_
  refine bind_exists_ok (justifyCheckpoint_exists_ok (fun _ => previousRoot) _) fun _ _ => ?_
  refine bind_exists_ok (liftMul_exists_ok currentFits) fun weight weightOk => ?_
  refine bind_exists_ok (justifyCheckpoint_exists_ok (fun passed => currentRoot ?_) _)
    fun _ _ => ?_
  · have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true passed)
    have one := toNat_of_liftMul thresholdOk
    have two := toNat_of_liftMul weightOk
    have three : (3 : UInt64).toNat = 3 := rfl
    have double : (2 : UInt64).toNat = 2 := rfl
    rw [three] at two
    rw [double] at one
    omega
  refine bind_exists_ok (finalizes_exists_ok oldPrevious _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok (by simp; omega) _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok oldCurrent _ _) fun _ _ => ?_
  refine bind_exists_ok (finalizes_exists_ok (by simp; omega) _ _) fun _ _ => ?_
  exact ⟨_, rfl⟩

/-- Justification and finalization succeed at every slot of an epoch, the first one included. -/
private theorem pulled_exists_ok
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- Historical roots span at least two epochs.
    (reach : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Each epoch has at least two slots.
    (epochSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Adding the historical root window to the slot fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The validator registry fits within the fork limit and checkpoints are ordered and settled.
    (within : state.RegistryWithinLimit) (ordered : CheckpointsOrdered state)
    -- Justified checkpoints are settled relative to the current epoch.
    (settled : JustifiedSettled state)
    -- Three times the increment plus total effective balance fits in 64 bits.
    (summed : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Participation arrays match the validator registry length.
    (sized : ParticipationMatches state)
    -- Each target flag of the state comes from some vote for the link of its epoch.
    (voted : TargetFlagsVoted Set.univ state)
    -- The active stake is more than one and a half increments.
    (large : ∀ total, getTotalActiveBalance state = .ok total →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    -- Processing justification and finalization succeeds.
    ∃ after, processJustificationAndFinalization config state = .ok after := by
  by_cases early : getCurrentEpoch state ≤ GENESIS_EPOCH + 1
  · exact ⟨state, processJustificationAndFinalization_early_altair altair early⟩
  have currentNat := getCurrentEpoch_toNat state
  have previousNat := getPreviousEpoch_toNat state
  have late : 1 < (getCurrentEpoch state).toNat := by
    have : ¬ (getCurrentEpoch state).toNat ≤ 1 := fun le =>
      early (UInt64.le_iff_toNat_le.mpr (by simpa [GENESIS_EPOCH] using le))
    omega
  have split := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have rest := Nat.mod_lt state.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
  rw [← currentNat, Nat.mul_comm] at split
  have start : (getPreviousEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [previousNat, ← Nat.succ_mul]
    congr 1
    omega
  have previousRoot : ∃ root, getBlockRoot state (getPreviousEpoch state) = .ok root :=
    getBlockRoot_exists (by omega) (by omega) (by omega)
  have fitsSum : effectiveBalanceSum state < 2 ^ 64 := by omega
  have capped : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  obtain ⟨total, totalOk, -, totalHigh⟩ := getTotalActiveBalance_exists_ok within fitsSum
  have totalLe : total.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      effectiveBalanceSum state := by
    rcases totalHigh with rfl | le <;> omega
  have epochs : state.previousJustifiedCheckpoint.epoch.toNat + 3 < 2 ^ 64 ∧
      state.currentJustifiedCheckpoint.epoch.toNat + 2 < 2 ^ 64 := by
    have half := Nat.div_le_div_left (a := state.slot.toNat) epochSlots (by decide)
    have slotLt := state.slot.toNat_lt_size
    have previous := getPreviousEpoch_le state
    have orderedNat := ordered.2
    simp only [JustifiedSettled, UInt64.le_iff_toNat_le, UInt64.size] at *
    omega
  unfold processJustificationAndFinalization
  simp only [altair, ↓reduceDIte]
  unfold processJustificationAndFinalizationAltair
  simp only [early, ↓reduceIte]
  obtain ⟨previous, previousOk, previousIn⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair TIMELY_TARGET_FLAG_INDEX (by decide) (.inl rfl) sized
  obtain ⟨current, currentOk, currentIn⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair TIMELY_TARGET_FLAG_INDEX (by decide) (.inr rfl) sized
  obtain ⟨previousBalance, previousBalanceOk, previousLe⟩ :=
    getTotalBalance_exists_ok previousIn fitsSum
  obtain ⟨currentBalance, currentBalanceOk, currentLe⟩ :=
    getTotalBalance_exists_ok currentIn fitsSum
  have currentRoot : 2 * total.toNat ≤ 3 * currentBalance.toNat →
      ∃ root, getBlockRoot state (getCurrentEpoch state) = .ok root := by
    intro passed
    cases current with
    | nil =>
      have value := (getTotalBalance_ok_iff_stake.mp currentBalanceOk).2.2
      have := large total totalOk
      simp [EthLib.Consensus.Models.stake] at value
      omega
    | cons index others =>
      obtain ⟨-, -, flags, read, set⟩ :=
        mem_getUnslashedParticipatingIndices currentOk index List.mem_cons_self
      obtain ⟨vote, -, -, epoch, -, root⟩ := voted altair true index.toNat
        ⟨flags, by simpa [recentParticipation] using read, set⟩
      simp only [↓reduceIte] at epoch
      rw [epoch] at root
      exact ⟨_, root⟩
  obtain ⟨after, weighOk⟩ := weigh_exists_ok previousRoot currentRoot (by omega)
    (previous := previousBalance) (by omega) (by omega) epochs.1 epochs.2
  exact ⟨after, bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr previousOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr currentOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr totalOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr previousBalanceOk,
    bind_ok_iff.mpr ⟨_, liftAccessor_ok.mpr currentBalanceOk, weighOk⟩⟩⟩⟩⟩⟩

end Tip

section Steps

variable {preset : Preset} {fork : Fork} {config : Config}

/-- After the checks of a block, the rest of its handler needs only a head and these reads. -/
private theorem addBlock_of_head {checks : SignatureChecks} {sources : BlockSources preset fork}
    {store : Store preset}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {signed : SignedBeaconBlock preset fork} {root : Root} {state pulled : BeaconState preset fork}
    -- The block passes validation with post-state `state`.
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    {current start dependent : Slot} {due : UInt64}
    -- The store reads its current slot.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The start time of the current slot fits in 64 bits.
    (startOk : computeTimeAtSlotMs config store.genesisTimeMs current = .ok start)
    -- The attestation deadline offset is defined at this fork.
    (dueOk : getAttestationDueMs config fork = .ok due)
    {head : ForkChoiceNode}
    -- The store has a head at the current epoch's consensus fork.
    (headOk : store.getHead config
      (config.consensusForkAtEpoch (computeEpochAtSlot preset current)) = .ok head)
    -- The shuffling dependent slot for the current epoch is `dependent`.
    (dependentOk : computeShufflingDependentSlot preset (computeEpochAtSlot preset current) =
      .ok dependent)
    -- Every held block after inserting `root` walks back to `dependent`.
    (walks : ∀ s : Store preset, s.blocks = store.blocks.insert root ⟨fork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor fork ⟨r, .pending⟩ dependent = .ok a)
    -- Computing the pulled-up justification and finalization succeeds on `state`.
    (pulledOk : processJustificationAndFinalization config state = .ok pulled) :
    -- Adding the block to the store succeeds.
    ∃ after, store.addBlock config checks sources signed root = .ok after := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  let added : Store preset := { store with
    blocks := store.blocks.insert root ⟨fork, signed.message⟩
    blockStates := store.blockStates.insert root ⟨fork, state⟩ }
  have votes : added.recordBlockPtcVotes config checks signed root state = .ok added := by
    simp [Store.recordBlockPtcVotes, notGloas, pure, Except.pure]
  have recordOk : ∃ timely, added.recordBlockTimeliness config fork root =
      .ok { added with blockTimeliness := added.blockTimeliness.insert root timely } := by
    have cur : added.getCurrentSlot config = .ok current := currentOk
    have own : added.block root = .ok ⟨fork, signed.message⟩ := by
      simp [Store.block, added, pure, Except.pure]
    have st : computeTimeAtSlotMs config added.genesisTimeMs current = .ok start := startOk
    simp only [Store.recordBlockTimeliness, Store.getTimeIntoSlotMs, own, cur, st, dueOk, notGloas,
      bind, Except.bind, pure, Except.pure, Except.mapError, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨timely, recordOk⟩ := recordOk
  let recorded : Store preset :=
    { added with blockTimeliness := added.blockTimeliness.insert root timely }
  have boostOk : ∃ boost, recorded.updateProposerBoostRoot config fork head.root root =
      .ok { recorded with proposerBoostRoot := boost } := by
    have ep : recorded.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) :=
      epochOk
    have time : recorded.blockTimeliness[root]? = some timely := by simp [recorded]
    obtain ⟨hb, headHeld⟩ := Store.getHead_known headOk
    have headIn : ∃ b, recorded.blocks[head.root]? = some b := by
      change ∃ b, (store.blocks.insert root ⟨fork, signed.message⟩)[head.root]? = some b
      rw [getElem?_insert_root]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨hb, headHeld⟩
    have ownIn : recorded.blocks[root]? = some ⟨fork, signed.message⟩ := by
      simp [recorded, added]
    obtain ⟨b, headIn⟩ := headIn
    obtain ⟨a, aOk⟩ := walks recorded rfl _ _ headIn
    obtain ⟨c, cOk⟩ := walks recorded rfl _ _ ownIn
    have one : recorded.getShufflingDependentRoot fork head.root
        (computeEpochAtSlot preset current) = .ok a.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, aOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    have two : recorded.getShufflingDependentRoot fork root
        (computeEpochAtSlot preset current) = .ok c.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, cOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    unfold Store.updateProposerBoostRoot
    simp only [time, ep, one, two, bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨root, rfl⟩
    · exact ⟨recorded.proposerBoostRoot, rfl⟩
  obtain ⟨boost, boostOk⟩ := boostOk
  let boosted : Store preset := { recorded with proposerBoostRoot := boost }
  have tipOk : ∃ after, (boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint).computePulledUpTip config fork root = .ok after := by
    let moved := boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint
    have held : moved.blockState fork root = .ok state := by
      apply Store.blockState_ok_iff.mpr
      change (boosted.updateCheckpoints _ _).blockStates[root]? = _
      rw [Store.updateCheckpoints_blockStates]
      simp [boosted, recorded, added]
    have known : moved.blocks[root]? = some ⟨fork, signed.message⟩ := by
      change (boosted.updateCheckpoints _ _).blocks[root]? = _
      rw [Store.updateCheckpoints_blocks]
      simp [boosted, recorded, added]
    have clock : moved.genesisTimeMs = store.genesisTimeMs ∧ moved.timeMs = store.timeMs :=
      ⟨Store.updateCheckpoints_genesisTimeMs .., Store.updateCheckpoints_timeMs ..⟩
    change ∃ after, moved.computePulledUpTip config fork root = .ok after
    unfold Store.computePulledUpTip
    simp only [held, pulledOk, bind, Except.bind, Except.mapError]
    generalize up : Store.updateUnrealizedCheckpoints _ _ _ = s
    have upBlocks : s.blocks[root]? = some ⟨fork, signed.message⟩ := by
      rw [← up, Store.updateUnrealizedCheckpoints_eq]; exact known
    have upEpoch : s.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
      have same : s.genesisTimeMs = store.genesisTimeMs ∧ s.timeMs = store.timeMs := by
        rw [← up, Store.updateUnrealizedCheckpoints_eq]; exact clock
      rw [← epochOk]
      simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot, same]
    simp only [Store.block, upBlocks, upEpoch, pure, Except.pure]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨after, tipOk⟩ := tipOk
  refine ⟨after, ?_⟩
  exact bind_ok_iff.mpr ⟨state, valid, bind_ok_iff.mpr ⟨_, epochOk, bind_ok_iff.mpr ⟨head, headOk,
    bind_ok_iff.mpr ⟨added, votes, bind_ok_iff.mpr ⟨recorded, recordOk,
      bind_ok_iff.mpr ⟨boosted, boostOk, tipOk⟩⟩⟩⟩⟩⟩

/-- The start of the current slot fits in 64 bits. -/
private theorem slotStart_exists {genesis time : UInt64} {slot : Slot}
    (read : computeSlotAtTimeMs config genesis time = .ok slot) :
    ∃ start, computeTimeAtSlotMs config genesis slot = .ok start := by
  have low := (computeSlotAtTimeMs_ok_iff.mp read).1
  have := time.toNat_lt
  have fits : slot.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  refine ⟨genesis + slot * config.SLOT_DURATION_MS, ?_⟩
  have product : (slot * config.SLOT_DURATION_MS).toNat =
      slot.toNat * config.SLOT_DURATION_MS.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]
  unfold computeTimeAtSlotMs
  refine bind_ok_iff.mpr ⟨_, mulChecked_ok_iff.mpr ⟨fits, product⟩, ?_⟩
  exact addChecked_of_lt (by rw [product]; omega)

end Steps

section Public

/-- A block that its proposer computes on the head passes the checks of its own store. -/
theorem Store.ForwardReachableWith.validateOnBlock_of_computeNewStateRoot
    {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The fork is Electra or Fulu (a consensus fork from Electra and before Gloas).
    (electra : .pectra ≤ fork) (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The store is forward-reachable from the anchor with BLS signature checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The anchor state satisfies the checkpoint invariant.
    (sound : Invariant anchorState)
    -- Slots have positive duration and epochs have positive length.
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {current : Slot}
    -- The store reads its current slot `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next scheduled consensus fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The current slot is strictly after the anchor block slot.
    (anchorLt : anchorBlock.slot < current)
    {head : ForkChoiceNode}
    -- The store has head `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The filtered node tree is nonempty.
    (viable : store.getFilteredNodeTree config fork ≠ .ok [])
    -- The finalized checkpoint is after genesis.
    (past : store.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH)
    {pre : BeaconState preset fork}
    -- The store holds state `pre` at `head.root`.
    (preFound : store.blockState fork head.root = .ok pre)
    {sources : BlockSources preset fork} {block : BeaconBlock preset fork}
    -- The proposed block builds on `head.root` at the current slot.
    (onHead : block.parentRoot = head.root) (inSlot : block.slot = current)
    {stateRoot : Root}
    -- Computing the new state root succeeds with `stateRoot`.
    (computed : computeNewStateRoot config .bls sources.engine pre block = .ok stateRoot)
    {signature : Until .pq fork Cryptography.Bls.BLSSignature}
    {xmssSignature : Since .pq fork Cryptography.Xmss.XMSSSignature}
    -- The proposer's signature verifies on the slotted pre-state.
    (signed : ∀ slotted, processSlots config .bls pre block.slot = .ok slotted →
      verifyBlockSignature config .bls slotted
        { message := { block with stateRoot }, signature, xmssSignature } = .ok true)
    {root : Root}
    -- Data availability checks pass for the proposed block.
    (available : validateDataAvailability config sources { block with stateRoot } root = .ok ())
    -- The block satisfies the attester-slashing pause check.
    (allowed : attesterSlashingsAllowed config { block with stateRoot } = true) :
    -- The store's block validation accepts the proposed block.
    ∃ state, store.validateOnBlock config .bls sources
      { message := { block with stateRoot }, signature, xmssSignature } root = .ok state := by
  obtain ⟨state, transitioned, -⟩ := stateTransition_of_computeNewStateRoot computed signed
  refine ⟨state, ?_⟩
  have forward := reached.forwardReachable
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have finalizedLe := forward.finalized_epoch_le_previous sound slots
    (UInt64.le_of_eq anchorSlot) epochOk
  have anchorNat := UInt64.lt_iff_toNat_lt.mp anchorLt
  have down := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
  have anchorDown := Nat.div_mul_le_self anchorState.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have startLt : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      current.toNat := by
    have some : 0 < store.finalizedCheckpoint.epoch.toNat := by
      refine Nat.pos_of_ne_zero fun zero => past (UInt64.toNat_inj.mp ?_)
      rw [zero]
      rfl
    rw [anchorSlot] at anchorNat
    rw [getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div] at finalizedLe
    rcases Nat.le_total (current.toNat / preset.SLOTS_PER_EPOCH.toNat - 1)
      (anchorState.slot.toNat / preset.SLOTS_PER_EPOCH.toNat) with le | le
    · rw [Nat.max_eq_left le] at finalizedLe
      have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat finalizedLe
      omega
    · rw [Nat.max_eq_right le] at finalizedLe
      have lt : store.finalizedCheckpoint.epoch.toNat + 1 ≤
          current.toNat / preset.SLOTS_PER_EPOCH.toNat := by omega
      have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat lt
      rw [Nat.add_mul] at this
      omega
  obtain ⟨start, startNat⟩ := exists_toNat_eq
    (n := store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (by have := current.toNat_lt; omega)
  have startOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok start :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨by have := current.toNat_lt; omega, startNat⟩
  have checkpoint := (Store.getHead_finalized headOk viable).resolve_left past
  have held := Store.blockState_ok_iff.mp preFound
  have forked : store.forkedBlockState head.root = .ok ⟨fork, pre⟩ :=
    Store.forkedBlockState_ok_iff.mpr held
  have late : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have payload : store.validateParentPayload { block with stateRoot } = .ok () := by
    unfold Store.validateParentPayload
    rw [ite_eq_right late]
    rfl
  have across : stateTransitionAcross config .bls sources.engine ⟨fork, pre⟩
      { message := { block with stateRoot }, signature, xmssSignature } true = .ok state := by
    rw [stateTransitionAcross_of_before consensus fun next scheduled => by
      dsimp only
      rw [inSlot]
      exact early next scheduled]
    exact transitioned
  have notBellatrix : fork ≠ .bellatrix := by
    rintro rfl
    exact absurd electra (by decide)
  have notFuture : ¬ current < block.slot := by
    rw [inSlot]
    exact UInt64.lt_irrefl _
  have notOld : ¬ block.slot ≤ start := by
    rw [inSlot, UInt64.le_iff_toNat_le, startNat]
    omega
  have parentEq : ({ block with stateRoot } : BeaconBlock preset fork).parentRoot = head.root :=
    onHead
  have slotEq : ({ block with stateRoot } : BeaconBlock preset fork).slot = block.slot := rfl
  generalize ({ block with stateRoot } : BeaconBlock preset fork) = message at *
  unfold Store.validateOnBlock
  simp only [parentEq, slotEq, forked, payload, currentOk, notFuture, startOk, notOld, checkpoint,
    available, allowed, across, notBellatrix,
    bind, Except.bind, pure, Except.pure, Except.mapError, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte]

/-- On mainnet at Electra or Fulu, a reachable store finishes every new block whose checks pass. -/
theorem Store.ForwardReachableWith.onBlock_exists_mainnet
    {fork : Fork} {store : Store Preset.mainnet}
    {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}
    -- The fork is Electra or Fulu (a consensus fork from Electra and before Gloas).
    (electra : .pectra ≤ fork) (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The store is forward-reachable from the anchor with BLS signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is not after its state and starts an epoch.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {startEpoch blocks : Nat}
    -- The first epoch of the chain is at most 2^40.
    (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain under the mainnet bounds.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- Every target participation flag in the anchor state comes from a vote.
    (flags : TargetFlagsVoted Set.univ anchorState)
    {current : Slot}
    -- The store reads its current slot `current`.
    (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current epoch's consensus fork is `fork`.
    (atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) =
      fork)
    -- The current slot is before the next scheduled consensus fork.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    {dependent : Slot}
    -- The shuffling dependent slot for the current epoch is `dependent`.
    (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block slot is at most `dependent`.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each held block after the anchor fits within the mainnet block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- Chains from the anchor to held states spend at most the mainnet allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- On empty slots after a held state, signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- On those empty slots, random draws of epoch transitions terminate.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {justified : BeaconState Preset.mainnet fork}
    -- The store holds the justified checkpoint state at `fork`.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    {sources : BlockSources Preset.mainnet fork}
    {signed : SignedBeaconBlock Preset.mainnet fork} {root : Root}
    -- The block hashes to `root`.
    (hash : SszType.hashTreeRoot signed.message = .ok root)
    {state : BeaconState Preset.mainnet fork}
    -- The block passes validation with post-state `state`.
    (valid : store.validateOnBlock Config.mainnet .bls sources signed root = .ok state)
    -- The new block body fits within the mainnet block limits.
    (small : BlockBounded BlockLimits.mainnet signed.message.body)
    -- Extending the chain to `state` stays within the mainnet allowance.
    (spends : ∀ count spent,
      ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
        ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- Active stake in `state` exceeds 1.5 increments.
    (large : ∀ total, getTotalActiveBalance state = .ok total →
      3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    -- The store's `onBlock` handler accepts and adds the block.
    ∃ after, store.onBlock Config.mainnet .bls sources signed = .ok after := by
  have forward := reached.forwardReachable
  have reachable := reached.reachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  by_cases held : store.blocks.contains root = true
  · exact ⟨store, by rw [ite_eq_left held]; rfl⟩
  rw [ite_eq_right held]
  have fresh : store.blocks[root]? = none := by
    cases found : store.blocks[root]? with
    | none => rfl
    | some block =>
      refine absurd ?_ held
      rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?, found]
      rfl
  have sized : ∀ (r : Root) (s : BeaconState Preset.mainnet fork),
      store.blockStates[r]? = some ⟨fork, s⟩ →
        StatesSized Config.mainnet .bls ⟨fork, s⟩ (current.toNat - s.slot.toNat) :=
    fun _ _ _ steps below _ nextOk gloas => absurd gloas (by
      rw [advanceSlotsAcross_fork_of_before early steps (by omega) nextOk]
      exact Nat.not_le_of_lt before)
  obtain ⟨-, light, -, -⟩ :=
    reached.heldStates_fit_and_advance_mainnet consensus anchorSlot started holds currentOk early
      within bounded allowance signers draws sized justifiedHeld
  obtain ⟨base, start, baseHeld, -, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := forward.getFilteredNodeTree_exists holds.invariant (by decide)
    anchorSlot boundary unknown (by decide) (forward.reachable.known_of_blockState baseHeld)
  obtain ⟨head, headOk⟩ := Store.getHead_exists before forward anchorSlot unknown (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le store light _
      fun _ member => .inl member).trans (by decide))
  obtain ⟨⟨preFork, pre⟩, preFound, -, -, across⟩ := Store.validateOnBlock_ok valid
  obtain rfl : preFork = fork := reachable.fork_of_blockState preFound
  have notFuture : signed.message.slot ≤ current := by
    obtain ⟨⟨now, nowOk, le⟩, -, -⟩ := Store.validateOnBlock_checks valid
    rw [currentOk, Except.ok.injEq] at nowOk
    exact nowOk ▸ le
  have slotLe := UInt64.le_iff_toNat_le.mp notFuture
  have transitioned : stateTransition Config.mainnet .bls sources.engine pre signed true =
      .ok state := by
    rwa [stateTransitionAcross_of_before consensus fun next scheduled =>
      slotLe.trans_lt (early next scheduled)] at across
  obtain ⟨later, atSlot⟩ := stateTransition_slot transitioned
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨count, spent, prior⟩ :=
    reached.chain_of_held slots anchorSlot consensus currentOk early bounded signers preFound
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have reaches : ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨preFork, anchorState⟩
      (count + 1) (spent + blockSpend signed.message.body) ⟨preFork, state⟩ := by
    refine .block (engine := sources.engine) (validateResult := true) prior small ?_
      (.of_lt_pq ?_) across
    · intro steps below
      exact signers _ _ preFound steps (by dsimp only at below ⊢; omega)
    · dsimp only
      rw [Nat.add_sub_cancel' ahead.le, far]
      have down := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
        slotLe).trans within
      omega
  have spentLe := spends _ _ reaches
  have stateWithin : state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + 6500 := by
    rw [atSlot]
    exact (Nat.div_le_div_right slotLe).trans within
  have kept := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe stateWithin
  have lightState : effectiveBalanceSum state ≤ 2 ^ 57 :=
    ChainHolds.effectiveBalanceSum_le ((chainConditions_mainnet started).spend spentLe) kept
      stateWithin
  have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have ring : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have voted : TargetFlagsVoted Set.univ state := by
    obtain ⟨parentFlags, parentPending, parentEarly⟩ := reached.held_participation
      (votes := Set.univ) anchorSlot (by decide) (by decide) (by decide) flags holds.voted
      holds.early preFound
    obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
    obtain ⟨slotFlags, slotPending, -⟩ := votedParticipation_processSlots (votes := Set.univ)
      (by decide) (by decide) (by decide) (parentFlags.mono (Set.subset_univ _))
      (parentPending.mono (Set.subset_univ _)) parentEarly run.advancedOk
    exact (votedParticipation_processBlock (by decide) slotFlags slotPending
      (Set.subset_univ _) run.block.processedOk).1
  obtain ⟨pulled, pulledOk⟩ := pulled_exists_ok (config := Config.mainnet)
    (Nat.le_trans (by decide) electra) (by decide) (by decide)
    (by
      rw [atSlot, ring]
      rw [length] at within
      omega)
    (BeaconState.registryWithinLimit_of_lt before state) kept.invariant.ordered
    kept.invariant.settled
    (by
      have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
      rw [increment]
      omega)
    kept.shaped.participationMatches voted large
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have walksOld : ∀ (r : Root) b, store.blocks[r]? = some b →
      ∃ a, store.getAncestor preFork ⟨r, .pending⟩ dependent = .ok a := fun r b found =>
    Store.getAncestor_ok_of_orphans_le (reachable.parentsBelow anchorSlot unknown)
      (fun _ _ found orphan => UInt64.le_trans
        (reachable.orphans_le anchorSlot found orphan anchorFound) anchorLe) found
  have walks : ∀ s : Store Preset.mainnet,
      s.blocks = store.blocks.insert root ⟨preFork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor preFork ⟨r, .pending⟩ dependent = .ok a := by
    intro s blocks r b found
    have keeps : ∀ {c : Root} {x : ForkedBeaconBlock Preset.mainnet},
        store.blocks[c]? = some x → s.blocks[c]? = some x := by
      intro c x old
      rw [blocks, getElem?_insert_root]
      split
      · rename_i eq
        rw [← eq, fresh] at old
        cases old
      · exact old
    by_cases own : root = r
    · subst own
      have self : s.blocks[root]? = some ⟨preFork, signed.message⟩ := by
        rw [blocks]
        simp
      by_cases le : signed.message.slot ≤ dependent
      · exact ⟨_, Store.getAncestor_of_le self le⟩
      · obtain ⟨parent, parentFound⟩ := reachable.known_of_blockState preFound
        obtain ⟨a, walk⟩ := walksOld _ _ parentFound
        have lower : parent.slot < signed.message.slot :=
          UInt64.lt_of_le_of_lt
            (reachable.slot_le_of_blockState anchorSlot parentFound preFound) later
        refine ⟨a, (Store.getAncestor_step (node := ⟨root, .pending⟩) self le
          (keeps parentFound) lower).trans ?_⟩
        rw [Store.parentPayloadStatus_of_lt before]
        exact Store.getAncestor_of_blocks keeps walk
    · rw [blocks, getElem?_insert_root, ite_eq_right own] at found
      obtain ⟨a, walk⟩ := walksOld _ _ found
      exact ⟨a, Store.getAncestor_of_blocks keeps walk⟩
  have dueOk : ∃ due, getAttestationDueMs Config.mainnet preFork = .ok due := by
    have late : ¬ .glamsterdam ≤ preFork := Nat.not_le_of_lt before
    unfold getAttestationDueMs
    simp only [late, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨due, dueOk⟩ := dueOk
  obtain ⟨start, startOk⟩ := slotStart_exists (show computeSlotAtTimeMs Config.mainnet
    store.genesisTimeMs store.timeMs = .ok current by
      unfold Store.getCurrentSlot at currentOk
      exact mapError_ok_iff.mp currentOk)
  exact addBlock_of_head before valid currentOk startOk dueOk (by rw [atFork]; exact headOk)
    dependentOk walks pulledOk

end Public

end EthLib.Consensus
