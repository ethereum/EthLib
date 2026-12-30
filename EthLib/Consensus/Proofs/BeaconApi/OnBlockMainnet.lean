module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorCanVote
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
import EthLib.Consensus.Proofs.BeaconApi.GloasVoteData
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.PtcKept

/-!
# Proofs: block admission on mainnet from Electra through Gloas

On mainnet at Electra, Fulu or Gloas, a reachable store's block handler finishes each checked block.

At Gloas, the handler's step that records the block's payload committee votes also succeeds.

From Electra on, on any preset, a proposer's block computed on the head passes those checks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

section Tip

variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork} {config : Config}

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
    -- The registry is within its limit, and the checkpoint epochs are in order.
    (within : state.RegistryWithinLimit) (ordered : CheckpointsOrdered state)
    -- The current justified epoch is at most the previous epoch.
    (settled : JustifiedSettled state)
    -- Three times the sum of the increment and the effective balances is below `2^64`.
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
  obtain ⟨after, weighOk⟩ := weighJustificationAndFinalization_exists_ok previousRoot currentRoot
    (by omega) (previous := previousBalance) (by omega) (by omega) epochs.1 epochs.2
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
        ∃ a, s.getAncestor fork { root := r, payloadStatus := .pending } dependent = .ok a)
    -- Computing the pulled-up justification and finalization succeeds on `state`.
    (pulledOk : processJustificationAndFinalization config state = .ok pulled)
    -- Computing when a payload attestation is due in a slot succeeds.
    (ptcDue : ∃ d, getPayloadAttestationDueMs config = .ok d)
    {timelinessVotes availabilityVotes : Std.TreeMap Root (Array (Option Bool))}
    -- Recording the block's payload committee votes changes only the two committee vote maps.
    (votes : ({ store with
      blocks := store.blocks.insert root ⟨fork, signed.message⟩
      blockStates := store.blockStates.insert root ⟨fork, state⟩ } : Store preset
      ).recordBlockPtcVotes config checks signed root state = .ok { store with
        blocks := store.blocks.insert root ⟨fork, signed.message⟩
        blockStates := store.blockStates.insert root ⟨fork, state⟩
        payloadTimelinessVote := timelinessVotes
        payloadDataAvailabilityVote := availabilityVotes }) :
    -- Adding the block to the store succeeds.
    ∃ after, store.addBlock config checks sources signed root = .ok after := by
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  let added : Store preset := { store with
    blocks := store.blocks.insert root ⟨fork, signed.message⟩
    blockStates := store.blockStates.insert root ⟨fork, state⟩
    payloadTimelinessVote := timelinessVotes
    payloadDataAvailabilityVote := availabilityVotes }
  have recordOk : ∃ timely pt, added.recordBlockTimeliness config fork root =
      .ok { added with
        blockTimeliness := added.blockTimeliness.insert root timely, ptcTimeliness := pt } := by
    have cur : added.getCurrentSlot config = .ok current := currentOk
    have own : added.block root = .ok ⟨fork, signed.message⟩ := by
      simp [Store.block, added, pure, Except.pure]
    have st : computeTimeAtSlotMs config added.genesisTimeMs current = .ok start := startOk
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨d, ptcOk⟩ := ptcDue
      simp only [Store.recordBlockTimeliness, Store.getTimeIntoSlotMs, own, cur, st, dueOk, gloas,
        ptcOk, bind, Except.bind, pure, Except.pure, Except.mapError, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    · simp only [Store.recordBlockTimeliness, Store.getTimeIntoSlotMs, own, cur, st, dueOk, gloas,
        bind, Except.bind, pure, Except.pure, Except.mapError, ↓reduceIte]
      exact ⟨_, _, rfl⟩
  obtain ⟨timely, pt, recordOk⟩ := recordOk
  let recorded : Store preset :=
    { added with
      blockTimeliness := added.blockTimeliness.insert root timely, ptcTimeliness := pt }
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

/-- Each payload vote of an accepted block is on its parent and indexed in the post-state. -/
private theorem payloadVotes_parent_indexed {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is from Gloas onward.
    (gloas : .glamsterdam ≤ fork)
    -- Processing the block succeeds with post-state `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Every payload vote targets the parent block and indexes cleanly in `after`.
    ∀ vote ∈ block.body.payloadVotes.toList, vote.data.beaconBlockRoot = block.parentRoot ∧
      ∃ indexed, getIndexedPayloadAttestation config after gloas vote = .ok indexed := by
  intro vote mem
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The sync aggregate after the operations keeps the header, the slot and the committee window.
  have headerKept : run.result.latestBlockHeader = run.operated.latestBlockHeader :=
    run.syncedStep_of (fun s t => t.latestBlockHeader = s.latestBlockHeader) (fun _ => rfl)
      fun _ ok => (payloadInputsLaws.processSyncAggregate ok).latestBlockHeader
  have slotKept : run.result.slot = run.operated.slot :=
    run.syncedStep_of (fun s t => t.slot = s.slot) (fun _ => rfl)
      fun _ ok => (frame_processSyncAggregate ok).slot
  have windowKept : run.result.ptcWindow = run.operated.ptcWindow :=
    run.syncedStep_of (fun s t => t.ptcWindow = s.ptcWindow) (fun _ => rfl) fun _ ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      rfl
  obtain ⟨operations, ended⟩ := processOperations_steps_of_gloas gloas run.operatedOk
  obtain ⟨_, _, checked, _, _, earlier, checkedOk⟩ :=
    foldlM_ok_of_mem mem operations.payloadAttestedOk
  -- A payload vote leaves the state unchanged, so each vote is checked on the operated state.
  have keep {xs : List (PayloadAttestation preset)} {s t : BeaconState preset fork}
      (ok : xs.foldlM (processPayloadAttestation config checks · gloas ·) s = .ok t) : t = s :=
    foldlM_ok_rel (fun s t => t = s) (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => processPayloadAttestation_eq ok) ok
  have same : checked = run.operated := by
    rw [ended]
    exact (keep earlier).trans (keep operations.payloadAttestedOk).symm
  simp only [processPayloadAttestation, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at checkedOk
  obtain ⟨_, root, _, -, indexed, indexedOk, -⟩ := checkedOk
  rw [same] at root indexedOk
  refine ⟨by rw [root, ← headerKept, header], ?_⟩
  obtain ⟨committee, read, -⟩ := getIndexedPayloadAttestation_spec indexedOk
  have moved : getPtc config run.result gloas vote.data.slot = .ok committee :=
    getPtc_ok_of_window (by simp only [getCurrentEpoch, slotKept])
      (congrFun windowKept.symm gloas) read
  unfold getIndexedPayloadAttestation
  rw [moved]
  exact ⟨_, rfl⟩

/-- The store takes every payload vote of a block that passed the state transition.

It needs the parent state and both sized vote arrays of the voted root. -/
private theorem notifyPtcMessages_exists_ok_of_parent {checks : SignatureChecks}
    -- The fork is from Gloas onward.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is before PQ.
    (early : fork < .pq) {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {state parent : BeaconState preset fork}
    -- The signed block transitions from `parent` to `state`.
    (step : stateTransitionAcross config checks engine ⟨fork, parent⟩ signed true = .ok state)
    -- Adding the seed lookahead to the post-state epoch fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The committee window size in slots fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {root : Root} {votes : List (PayloadAttestation preset)}
    -- Each payload vote targets `root` and indexes in `state`.
    (reads : ∀ vote ∈ votes, vote.data.beaconBlockRoot = root ∧
      ∃ indexed, getIndexedPayloadAttestation config state gloas vote = .ok indexed) :
    -- Notifying all committee messages succeeds when the store holds `parent` and sized votes.
    ∀ {store : Store preset}, store.blockStates[root]? = some ⟨fork, parent⟩ →
      (∃ timeliness, store.payloadTimelinessVote[root]? = some timeliness ∧
        timeliness.size = (ptcSize preset fork).toNat) →
      (∃ availability, store.payloadDataAvailabilityVote[root]? = some availability ∧
        availability.size = (ptcSize preset fork).toNat) →
      ∃ after, store.notifyPtcMessages config checks gloas state votes = .ok after := by
  -- Each vote keeps the parent state and both sized vote arrays of `root`.
  let Ready : Store preset → Prop := fun store =>
    store.blockStates[root]? = some ⟨fork, parent⟩ ∧
    (∃ timeliness, store.payloadTimelinessVote[root]? = some timeliness ∧
      timeliness.size = (ptcSize preset fork).toNat) ∧
    ∃ availability, store.payloadDataAvailabilityVote[root]? = some availability ∧
      availability.size = (ptcSize preset fork).toNat
  have fold : ∀ {β : Type} (handle : Store preset → β → Except ForkChoiceError (Store preset))
      (items : List β), (∀ item ∈ items, ∀ store, Ready store →
        ∃ after, handle store item = .ok after ∧ Ready after) →
      ∀ store, Ready store → ∃ after, items.foldlM handle store = .ok after ∧ Ready after := by
    intro β handle items
    induction items with
    | nil => exact fun _ store ready => ⟨store, rfl, ready⟩
    | cons item items ih =>
      intro steps store ready
      obtain ⟨middle, first, middleReady⟩ := steps item List.mem_cons_self store ready
      obtain ⟨after, rest, afterReady⟩ :=
        ih (fun other mem => steps other (.tail _ mem)) middle middleReady
      exact ⟨after, by rw [List.foldlM_cons]; exact bind_ok_iff.mpr ⟨middle, first, rest⟩,
        afterReady⟩
  have chain := stateTransitionAcross_chainSteps step
  intro store parentHeld timely available
  unfold Store.notifyPtcMessages
  refine (fold _ votes ?_ store ⟨parentHeld, timely, available⟩).imp fun _ done => done.1
  intro vote mem store ready
  obtain ⟨onRoot, indexed, indexedOk⟩ := reads vote mem
  obtain ⟨committee, committeeOk, indices, -⟩ := getIndexedPayloadAttestation_spec indexedOk
  refine (fold _ indexed.attestingIndices.data.toList ?_ store ready).imp fun _ done =>
    ⟨bind_ok_iff.mpr ⟨indexed, mapError_ok_iff.mpr indexedOk, done.1⟩, done.2⟩
  intro index listed store ⟨held, ⟨timeliness, timelyFound, timelySize⟩,
    ⟨availability, availableFound, availableSize⟩⟩
  have heldAtVote : store.blockStates[vote.data.beaconBlockRoot]? = some ⟨fork, parent⟩ :=
    onRoot ▸ held
  -- A vote for a slot other than the parent's changes nothing.
  by_cases slot : vote.data.slot = parent.slot
  swap
  · exact ⟨store, Store.onPayloadAttestationMessage_of_other_slot heldAtVote slot, held,
      ⟨timeliness, timelyFound, timelySize⟩, ⟨availability, availableFound, availableSize⟩⟩
  -- The parent state gives the committee of the vote's slot, in which the signer sits.
  obtain ⟨ptc, ptcOk, sameList⟩ := map_ok_iff.mp (getPtc_ok_of_chainSteps chain (.refl _) gloas
    (slot := vote.data.slot) (by rw [slot]; exact Nat.le_add_right _ _) fits windowFits
    committeeOk)
  dsimp only at ptcOk
  have seated : index ∈ ptc.toList :=
    sameList ▸ mem_of_ptcAttesters (List.mem_mergeSort.mp (indices ▸ listed))
  obtain ⟨seat, seatLt, seatAt⟩ := List.mem_iff_getElem.mp seated
  have seatMem : (⟨seat, by simpa using seatLt⟩ : Fin (ptcSize preset fork).toNat) ∈
      ptcPositions ptc index :=
    mem_ptcPositions.mpr (by simpa using seatAt)
  cases firstOk : (ptcPositions ptc index).head? with
  | none => rw [List.head?_eq_none_iff.mp firstOk] at seatMem; cases seatMem
  | some first =>
  obtain ⟨after, recorded⟩ := Store.recordPtcVotes_exists_ok_of_sized vote.data
    (ptcPositions ptc index) (by rw [onRoot]; exact timelyFound) timelySize
    (by rw [onRoot]; exact availableFound) availableSize
  refine ⟨after, ?_, ?_⟩
  · simp only [Store.onPayloadAttestationMessage, Store.forkedBlockState_ok_iff.mpr heldAtVote,
      bind, Except.bind, gloas, early, slot, and_self, ne_eq, not_true_eq_false, ↓reduceIte,
      ↓reduceDIte]
    rw [← slot, ptcOk]
    simp only [Except.mapError, firstOk, Option.elim, pure, Except.pure]
    exact recorded
  -- Recording keeps the parent state and the size of both vote arrays.
  · obtain ⟨_, _, timelyAfter, availableAfter, timelyRead, availableRead, timelySet, availableSet,
      rfl⟩ := Store.recordPtcVotes_ok recorded
    rw [onRoot] at timelyRead availableRead
    cases timelyFound.symm.trans timelyRead
    cases availableFound.symm.trans availableRead
    exact ⟨held, ⟨timelyAfter, by simp [onRoot], (setPtcVotes_ok timelySet).1.trans timelySize⟩,
      ⟨availableAfter, by simp [onRoot], (setPtcVotes_ok availableSet).1.trans availableSize⟩⟩

end Steps

section Public

/-- A slot in the epochs of a fork is before the first slot of the next scheduled fork. -/
theorem Config.lt_nextConsensusFork_of_consensusForkAtEpoch {preset : Preset} {config : Config}
    {fork : Fork} {current : Slot}
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The epoch of the slot is in the fork.
    (atFork : config.consensusForkAtEpoch (computeEpochAtSlot preset current) = fork) :
    -- The slot is before the first slot of the next consensus fork, if one is scheduled.
    ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  rintro ⟨next, first⟩ scheduled
  obtain ⟨later, starts⟩ := Config.nextConsensusFork_activationEpoch scheduled
  refine Nat.lt_of_not_le fun reached => absurd later (Nat.not_lt_of_le ?_)
  rw [← atFork]
  refine Config.le_consensusForkAtEpoch starts (UInt64.le_iff_toNat_le.mpr ?_)
  rw [computeEpochAtSlot, UInt64.toNat_div]
  exact (Nat.le_div_iff_mul_le positive).mpr reached

/-- From Electra, a block on a held state passes the checks of the store that it reads. -/
theorem Store.validateOnBlock_of_checks {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {store : Store preset}
    -- The fork is a consensus fork from Electra.
    (electra : .pectra ≤ fork) (consensus : fork.consensus = fork)
    {parent : Root} {pre after : BeaconState preset fork}
    -- The store holds the state `pre` of the parent block.
    (held : store.blockStates[parent]? = some ⟨fork, pre⟩)
    {current : Slot}
    -- The store reads its current slot `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next scheduled consensus fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {finalSlot : Slot}
    -- The finalized epoch starts at `finalSlot`.
    (finalOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalSlot)
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    -- The block names the parent block.
    (onParent : signed.message.parentRoot = parent)
    -- The block is not from the future, and it is after the start of the finalized epoch.
    (notFuture : signed.message.slot ≤ current) (notOld : finalSlot < signed.message.slot)
    -- The chain of the parent goes through the finalized checkpoint.
    (finalRead : store.getCheckpointBlock fork parent store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root)
    -- The block passes the parent payload check, which reads the parent only from Gloas.
    (payload : store.validateParentPayload signed.message = .ok ())
    -- The block passes the data availability check.
    (available : validateDataAvailability config sources signed.message root = .ok ())
    -- The block passes the attester slashing check.
    (allowed : attesterSlashingsAllowed config signed.message = true)
    -- The state transition accepts the block on the parent state, giving `after`.
    (accepted : stateTransition config checks sources.engine pre signed true = .ok after) :
    -- The store's block validation accepts the block, with the state `after`.
    store.validateOnBlock config checks sources signed root = .ok after := by
  have forked : store.forkedBlockState parent = .ok ⟨fork, pre⟩ :=
    Store.forkedBlockState_ok_iff.mpr held
  have across : stateTransitionAcross config checks sources.engine ⟨fork, pre⟩ signed true =
      .ok after := by
    rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      (UInt64.le_iff_toNat_le.mp notFuture).trans_lt (early next scheduled)]
    exact accepted
  have notBellatrix : fork ≠ .bellatrix := by
    rintro rfl
    exact absurd electra (by decide)
  have notLater : ¬ current < signed.message.slot := UInt64.not_lt.mpr notFuture
  have notBefore : ¬ signed.message.slot ≤ finalSlot := UInt64.not_le.mpr notOld
  unfold Store.validateOnBlock
  simp only [onParent, forked, payload, currentOk, notLater, finalOk, notBefore, finalRead,
    available, allowed, across, notBellatrix, bind, Except.bind, pure, Except.pure,
    Except.mapError, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]

/-- A block that its proposer computes on the head passes the checks of its own store. -/
theorem Store.ForwardReachableWith.validateOnBlock_of_computeNewStateRoot
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {store : Store preset}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The fork is a consensus fork from Electra.
    (electra : .pectra ≤ fork) (consensus : fork.consensus = fork)
    -- The store is forward-reachable from the anchor with the signature checks `checks`.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- Slots have positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {current : Slot}
    -- The store reads its current slot `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next scheduled consensus fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The current slot is after the slot of the anchor state.
    (anchorLt : anchorState.slot < current)
    {head : ForkChoiceNode}
    -- The store has head `head`.
    (headOk : store.getHead config fork = .ok head)
    -- The filtered node tree is not empty.
    (viable : store.getFilteredNodeTree config fork ≠ .ok [])
    -- The finalized epoch is not genesis, where the head filter skips the finalized block.
    (past : store.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH)
    {pre : BeaconState preset fork}
    -- The store holds state `pre` at `head.root`.
    (preFound : store.blockState fork head.root = .ok pre)
    {sources : BlockSources preset fork} {block : BeaconBlock preset fork}
    -- The proposed block builds on `head.root` at the current slot.
    (onHead : block.parentRoot = head.root) (inSlot : block.slot = current)
    {stateRoot : Root}
    -- Computing the new state root succeeds with `stateRoot`.
    (computed : computeNewStateRoot config checks sources.engine pre block = .ok stateRoot)
    {signature : Until .pq fork Cryptography.Bls.BLSSignature}
    {xmssSignature : Since .pq fork Cryptography.Xmss.XMSSSignature}
    -- The proposer's signature verifies on the slotted pre-state.
    (signed : ∀ slotted, processSlots config checks pre block.slot = .ok slotted →
      verifyBlockSignature config checks slotted
        { message := { block with stateRoot }, signature, xmssSignature } = .ok true)
    -- From Gloas, a block that builds on the full payload of its parent finds it verified.
    (parentVerified : .glamsterdam ≤ fork → ∀ parent, store.blocks[head.root]? = some parent →
      Store.parentPayloadStatus fork ⟨fork, { block with stateRoot }⟩ parent = .full →
        store.isPayloadVerified head.root = true)
    {root : Root}
    -- Data availability checks pass for the proposed block.
    (available : validateDataAvailability config sources { block with stateRoot } root = .ok ())
    -- The block satisfies the attester-slashing pause check.
    (allowed : attesterSlashingsAllowed config { block with stateRoot } = true) :
    -- The store's block validation accepts the proposed block.
    ∃ state, store.validateOnBlock config checks sources
      { message := { block with stateRoot }, signature, xmssSignature } root = .ok state := by
  obtain ⟨state, transitioned, -⟩ := stateTransition_of_computeNewStateRoot computed signed
  refine ⟨state, ?_⟩
  have forward := reached.forwardReachable
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have finalizedLe := forward.finalized_epoch_le_previous sound slots anchorSlot epochOk
  have anchorNat := UInt64.lt_iff_toNat_lt.mp anchorLt
  have down := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
  have anchorDown := Nat.div_mul_le_self anchorState.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have startLt : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      current.toNat := by
    have some : 0 < store.finalizedCheckpoint.epoch.toNat := by
      refine Nat.pos_of_ne_zero fun zero => past (UInt64.toNat_inj.mp ?_)
      rw [zero]
      rfl
    rw [getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div] at finalizedLe
    rcases Nat.le_total (current.toNat / preset.SLOTS_PER_EPOCH.toNat - 1)
      (anchorState.slot.toNat / preset.SLOTS_PER_EPOCH.toNat) with le | le
    · rw [Nat.max_eq_left le] at finalizedLe
      have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat finalizedLe
      omega
    · rw [Nat.max_eq_right le] at finalizedLe
      -- A finalized epoch past genesis leaves epochs of at least one slot.
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := Nat.pos_of_ne_zero fun zero => by
        rw [zero, Nat.div_zero] at finalizedLe
        omega
      have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat finalizedLe
      rw [Nat.sub_one_mul] at this
      omega
  obtain ⟨start, startNat⟩ := exists_toNat_eq
    (n := store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (by have := current.toNat_lt; omega)
  have startOk : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok start :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨by have := current.toNat_lt; omega, startNat⟩
  have checkpoint := (Store.getHead_finalized headOk viable).resolve_left past
  have held := Store.blockState_ok_iff.mp preFound
  -- From Gloas the check reads the parent, which is the head.
  have payloadOk : store.validateParentPayload { block with stateRoot } = .ok () := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨parent, parentFound⟩ := reached.reachable.known_of_blockState held
      have parentIsHead :
          ({ block with stateRoot } : BeaconBlock preset fork).parentRoot = head.root := onHead
      refine (Store.validateParentPayload_ok_iff gloas).mpr
        ⟨parent, parentIsHead ▸ parentFound, fun full => ?_⟩
      rw [parentIsHead]
      exact parentVerified gloas parent parentFound full
    · exact Store.validateParentPayload_of_lt (Nat.lt_of_not_le gloas)
  refine Store.validateOnBlock_of_checks electra consensus held currentOk early startOk onHead
    (UInt64.le_of_eq inSlot) (UInt64.lt_iff_toNat_lt.mpr ?_) checkpoint payloadOk available
    allowed transitioned
  dsimp only
  rw [inSlot, startNat]
  omega

/-- On mainnet from Electra to Gloas, a reachable store's block handler finishes a checked block.

At Gloas this includes the step that records the payload committee votes of the block. -/
theorem Store.ForwardReachableWith.onBlock_exists_mainnet
    {fork : Fork} {store : Store Preset.mainnet}
    {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}
    -- The fork is from Electra onward.
    (electra : .pectra ≤ fork)
    -- The store is forward-reachable from the anchor with BLS signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is not after its state.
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
    -- The fork of the current epoch is `fork`.
    (atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) =
      fork)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    {dependent : Slot}
    -- The shuffling dependent slot for the current epoch is `dependent`.
    (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block is at or before it: at slot 0, or two epochs or more before the current one.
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
    -- At Gloas, on those empty slots, each state is sized so it has a root.
    (sized : .glamsterdam ≤ fork → ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        StatesSized Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {justified : BeaconState Preset.mainnet fork}
    -- The store holds the justified checkpoint state at `fork`.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- At Gloas, every active equivocator in the store is registered in the justified state.
    (registered : .glamsterdam ≤ fork → ActiveEquivocatorsRegistered store justified)
    {sources : BlockSources Preset.mainnet fork}
    {signed : SignedBeaconBlock Preset.mainnet fork} {root : Root}
    -- The block hashes to `root`.
    (hash : SszType.hashTreeRoot signed.message = .ok root)
    {state : BeaconState Preset.mainnet fork}
    -- The block passes validation with post-state `state`.
    (valid : store.validateOnBlock Config.mainnet .bls sources signed root = .ok state)
    -- The new block body fits within the mainnet block limits.
    (small : BlockBounded BlockLimits.mainnet signed.message.body)
    -- A chain to the parent state, extended by the block to `state`, stays within the allowance.
    (spends : ∀ (pre : BeaconState Preset.mainnet fork) count spent,
      store.blockStates[signed.message.parentRoot]? = some ⟨fork, pre⟩ →
      ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
        ⟨fork, pre⟩ →
      ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, state⟩ →
      spent + blockSpend signed.message.body ≤ BlockStep.mainnet.allowance)
    -- The active stake of `state` is more than one and a half increments.
    (large : ∀ total, getTotalActiveBalance state = .ok total →
      3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    -- The block handler of the store succeeds.
    ∃ after, store.onBlock Config.mainnet .bls sources signed = .ok after := by
  have consensus : fork.consensus = fork := atFork ▸ Config.consensusForkAtEpoch_consensus _
  -- Mainnet starts Heze and PQ at the far-future epoch, which the current epoch stays below.
  have before : fork ≤ .glamsterdam := by
    have below : ¬ FAR_FUTURE_EPOCH ≤ computeEpochAtSlot Preset.mainnet current := by
      rw [UInt64.le_iff_toNat_le, computeEpochAtSlot, UInt64.toNat_div]
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    rw [← atFork]
    unfold Config.consensusForkAtEpoch
    simp only [show Config.mainnet.PQ_FORK_EPOCH = FAR_FUTURE_EPOCH from rfl,
      show Config.mainnet.HEZE_FORK_EPOCH = FAR_FUTURE_EPOCH from rfl, below, ite_false]
    repeat' split
    all_goals decide
  have early := Config.lt_nextConsensusFork_of_consensusForkAtEpoch (by decide) atFork
  have forward := reached.forwardReachable
  have reachable := reached.reachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  by_cases held : store.blocks.contains root = true
  · exact ⟨store, by rw [ite_eq_left held]; rfl⟩
  rw [ite_eq_right held]
  have fresh : store.blocks[root]? = none :=
    Std.TreeMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.mpr held)
  -- Before Gloas no state on the empty slots is from Gloas, so each is sized.
  have sizedAll : ∀ (r : Root) (s : BeaconState Preset.mainnet fork),
      store.blockStates[r]? = some ⟨fork, s⟩ →
        StatesSized Config.mainnet .bls ⟨fork, s⟩ (current.toNat - s.slot.toNat) := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact sized gloas
    · exact fun _ _ _ steps below _ nextOk late => absurd late (by
        rw [advanceSlotsAcross_fork_of_before early steps (by omega) nextOk]
        exact gloas)
  obtain ⟨-, light, -, -⟩ :=
    reached.heldStates_fit_and_advance_mainnet consensus anchorSlot started holds currentOk early
      within bounded allowance signers draws sizedAll justifiedHeld
  obtain ⟨base, -, baseHeld, -, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := forward.getFilteredNodeTree_exists holds.invariant (by decide)
    anchorSlot boundary unknown (by decide) (forward.reachable.known_of_blockState baseHeld)
  have headOk : ∃ head, store.getHead Config.mainnet fork = .ok head := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain rfl : fork = .glamsterdam := Fork.ctorIdx_injective (Nat.le_antisymm before gloas)
      exact (reached.gloas_vote_data_mainnet anchorSlot boundary unknown started holds currentOk
        within bounded allowance signers draws (sized gloas) justifiedHeld (registered gloas)).2.1
    · exact Store.getHead_exists (Nat.lt_of_not_le gloas) forward anchorSlot unknown (by decide)
        Config.proposerScoreFits_mainnet tree justifiedHeld
        ((Store.headWeightAtMost_of_effectiveBalanceSum_le store light _
          fun _ member => .inl member).trans (by decide))
  obtain ⟨head, headOk⟩ := headOk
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
  have spentLe := spends _ _ _ preFound prior reaches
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
  obtain ⟨pulled, pulledOk⟩ := pulled_exists_ok (config := Config.mainnet) (state := state)
    (Nat.le_trans (by decide) electra) (by decide) (by decide)
    (by
      rw [atSlot, ring]
      rw [length] at within
      omega)
    (kept.bounded.size_le.trans
      (kept.run ((chainConditions_mainnet started).spend spentLe)
        (by rwa [getCurrentEpoch_toNat])).load.1)
    kept.invariant.ordered kept.invariant.settled
    (by
      have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
      rw [increment]
      omega)
    kept.shaped.participationMatches voted large
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have walksOld : ∀ (r : Root) b, store.blocks[r]? = some b →
      ∃ a, store.getAncestor preFork { root := r, payloadStatus := .pending } dependent = .ok a :=
    fun r b found => Store.getAncestor_ok_of_orphans_le (reachable.parentsBelow anchorSlot unknown)
      (fun _ _ found orphan => UInt64.le_trans
        (reachable.orphans_le anchorSlot found orphan anchorFound) anchorLe) found
  obtain ⟨parent, parentFound⟩ := reachable.known_of_blockState preFound
  have walks : ∀ s : Store Preset.mainnet,
      s.blocks = store.blocks.insert root ⟨preFork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor preFork { root := r, payloadStatus := .pending } dependent = .ok a := by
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
      · obtain ⟨a, walk⟩ := walksOld _ _ parentFound
        have lower : parent.slot < signed.message.slot :=
          UInt64.lt_of_le_of_lt
            (reachable.slot_le_of_blockState anchorSlot parentFound preFound) later
        -- The walk from the parent ends at the same root whatever payload status it starts with.
        have rooted := Store.getAncestor_root (store := s) (fork := preFork)
          { root := signed.message.parentRoot, payloadStatus := .pending }
          (Store.parentPayloadStatus preFork ⟨preFork, signed.message⟩ parent) dependent
        rw [Store.getAncestor_of_blocks keeps walk] at rooted
        obtain ⟨c, other, -⟩ := map_ok_iff.mp rooted.symm
        exact ⟨c, (Store.getAncestor_step (node := { root := root, payloadStatus := .pending })
          self le (keeps parentFound) lower).trans other⟩
    · rw [blocks, getElem?_insert_root, ite_eq_right own] at found
      obtain ⟨a, walk⟩ := walksOld _ _ found
      exact ⟨a, Store.getAncestor_of_blocks keeps walk⟩
  have dueOk : ∃ due, getAttestationDueMs Config.mainnet preFork = .ok due := by
    unfold getAttestationDueMs
    split <;> exact ⟨_, rfl⟩
  obtain ⟨due, dueOk⟩ := dueOk
  obtain ⟨start, startOk, -⟩ := slotStart_le_of_slotAtTime (show computeSlotAtTimeMs Config.mainnet
    store.genesisTimeMs store.timeMs = .ok current from mapError_ok_iff.mp currentOk)
    (UInt64.le_refl _)
  -- Recording the votes of the payload committee that the block carries changes only those votes.
  have votes : ∃ timelinessVotes availabilityVotes, ({ store with
      blocks := store.blocks.insert root ⟨preFork, signed.message⟩
      blockStates := store.blockStates.insert root ⟨preFork, state⟩ } : Store Preset.mainnet
      ).recordBlockPtcVotes Config.mainnet .bls signed root state = .ok { store with
        blocks := store.blocks.insert root ⟨preFork, signed.message⟩
        blockStates := store.blockStates.insert root ⟨preFork, state⟩
        payloadTimelinessVote := timelinessVotes
        payloadDataAvailabilityVote := availabilityVotes } := by
    by_cases gloas : .glamsterdam ≤ preFork
    swap
    · exact ⟨store.payloadTimelinessVote, store.payloadDataAvailabilityVote,
        by simp [Store.recordBlockPtcVotes, gloas, pure, Except.pure]⟩
    -- The votes name the parent, which the store holds with sized vote arrays.
    have differ : root ≠ signed.message.parentRoot := by
      intro eq
      rw [← eq, fresh] at parentFound
      cases parentFound
    have contained : store.blocks.contains signed.message.parentRoot := by
      rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?, parentFound]
      rfl
    obtain ⟨t, tFound⟩ := Option.isSome_iff_exists.mp
      (reachable.payloadTimelinessVote_isSome contained gloas)
    obtain ⟨u, uFound⟩ := Option.isSome_iff_exists.mp
      (reachable.payloadDataAvailabilityVote_isSome contained gloas)
    obtain ⟨run, runEq⟩ := stateTransition_steps transitioned
    have reads := payloadVotes_parent_indexed gloas run.block.processedOk
    have lookahead : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
    obtain ⟨c, recorded⟩ : ∃ c, ({ store with
        blocks := store.blocks.insert root ⟨preFork, signed.message⟩
        blockStates := store.blockStates.insert root ⟨preFork, state⟩ } : Store Preset.mainnet
        ).recordBlockPtcVotes Config.mainnet .bls signed root state = .ok c := by
      unfold Store.recordBlockPtcVotes
      simp only [gloas, ↓reduceDIte]
      refine notifyPtcMessages_exists_ok_of_parent (root := signed.message.parentRoot)
        (Nat.lt_of_le_of_lt before (by decide)) across ?_ (by decide) (fun x mem => ?_) ?_
        ⟨t, ?_, reachable.votesSized gloas _ t (.inl tFound)⟩
        ⟨u, ?_, reachable.votesSized gloas _ u (.inr uFound)⟩
      · rw [getCurrentEpoch_toNat, lookahead]
        omega
      · obtain ⟨one, two⟩ := reads x mem
        exact ⟨one, by rw [runEq]; exact two⟩
      all_goals
        simp only [getElem?_insert_root]
        rwa [ite_eq_right differ]
    obtain ⟨timelinessVotes, availabilityVotes, onlyVotes⟩ :=
      Store.recordBlockPtcVotes_onlyPtcVotes recorded
    exact ⟨timelinessVotes, availabilityVotes, by rw [recorded, onlyVotes]⟩
  obtain ⟨timelinessVotes, availabilityVotes, votes⟩ := votes
  exact addBlock_of_head valid currentOk startOk dueOk (by rw [atFork]; exact headOk)
    dependentOk walks pulledOk ⟨_, rfl⟩ votes

end Public

end EthLib.Consensus
