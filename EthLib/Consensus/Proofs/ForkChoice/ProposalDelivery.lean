module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: an honest proposer's block is never lost

Before Gloas, under synchrony, honest stores have heads and admit delayed valid blocks.

Hence every up-to-date honest store holds an honest proposer's block one delay later, for good.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A walk that ends reaches a held block at or before the slot. -/
private theorem walk_end {store : Store preset fork} {node ancestor : ForkChoiceNode} {slot : Slot}
    (walk : store.getAncestor node slot = .ok ancestor) :
    ∃ b, store.blocks[ancestor.root]? = some b ∧ b.slot ≤ slot := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found le => exact ⟨block, found, le⟩
  | step _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The dependent slot does not fall as the epoch grows. -/
private theorem dependentSlot_mono {a b : Epoch} {x y : Slot} (le : a ≤ b)
    (xOk : computeShufflingDependentSlot preset a = .ok x)
    (yOk : computeShufflingDependentSlot preset b = .ok y) : x ≤ y := by
  unfold computeShufflingDependentSlot computeShufflingLookaheadStartSlot at xOk yOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at xOk yOk
  obtain ⟨p, pOk, rfl⟩ := xOk
  obtain ⟨q, qOk, rfl⟩ := yOk
  have pv := (computeStartSlotAtEpoch_ok_iff.mp pOk).2
  have qv := (computeStartSlotAtEpoch_ok_iff.mp qOk).2
  rw [UInt64.le_iff_toNat_le] at le ⊢
  simp only [toNat_saturatingSub] at pv qv ⊢
  have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
    (Nat.sub_le_sub_right le preset.MIN_SEED_LOOKAHEAD.toNat)
  omega

/-- The dependent slot of the epoch of a slot fits in 64 bits. -/
private theorem dependentSlot_exists (slot : Slot) :
    ∃ x, computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok x := by
  have fits : (saturatingSub (computeEpochAtSlot preset slot) preset.MIN_SEED_LOOKAHEAD).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [toNat_saturatingSub, computeEpochAtSlot, UInt64.toNat_div]
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (Nat.sub_le (slot.toNat / preset.SLOTS_PER_EPOCH.toNat) preset.MIN_SEED_LOOKAHEAD.toNat)
    have := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have := slot.toNat_lt
    omega
  refine ⟨saturatingSub (.ofNat ((saturatingSub (computeEpochAtSlot preset slot)
    preset.MIN_SEED_LOOKAHEAD).toNat * preset.SLOTS_PER_EPOCH.toNat)) 1, ?_⟩
  unfold computeShufflingDependentSlot computeShufflingLookaheadStartSlot
  rw [computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, UInt64.toNat_ofNat_of_lt' fits⟩]
  rfl

/-- After the checks of a block, the rest of its handler needs only a head and these reads. -/
private theorem addBlock_of_head {checks : SignatureChecks} {sources : BlockSources preset fork}
    {store : Store preset fork} {signed : SignedBeaconBlock preset fork} {root : Root}
    {state pulled : BeaconState preset fork}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The block passes validation with post-state `state`.
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    {current start dependent : Slot} {due : UInt64}
    -- The store reads its current slot.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The start time of the current slot is computed.
    (startOk : computeTimeAtSlotMs config store.genesisTimeMs current = .ok start)
    -- The attestation due offset is computed.
    (dueOk : getAttestationDueMs config fork = .ok due)
    {head : ForkChoiceNode}
    -- The store has a head.
    (headOk : store.getHead config = .ok head)
    -- The shuffling dependent slot of the current epoch is computed.
    (dependentOk : computeShufflingDependentSlot preset (computeEpochAtSlot preset current) =
      .ok dependent)
    -- After inserting the block, every held block walks back to `dependent`.
    (walks : ∀ s : Store preset fork, s.blocks = store.blocks.insert root signed.message →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor { root := r } dependent = .ok a)
    -- Justification and finalization succeed on `state`.
    (pulledOk : processJustificationAndFinalization state = .ok pulled) :
    -- Then `addBlock` succeeds on the store.
    ∃ after, store.addBlock config checks sources signed root = .ok after := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  let added : Store preset fork := { store with
    blocks := store.blocks.insert root signed.message
    blockStates := store.blockStates.insert root state }
  have votes : added.recordBlockPtcVotes config checks signed root state = .ok added := by
    simp [Store.recordBlockPtcVotes, notGloas, pure, Except.pure]
  have recordOk : ∃ timely, added.recordBlockTimeliness config root =
      .ok { added with blockTimeliness := added.blockTimeliness.insert root timely } := by
    have cur : added.getCurrentSlot config = .ok current := currentOk
    have own : added.block root = .ok signed.message := by
      simp [Store.block, added, pure, Except.pure]
    have st : computeTimeAtSlotMs config added.genesisTimeMs current = .ok start := startOk
    simp only [Store.recordBlockTimeliness, Store.getTimeIntoSlotMs, own, cur, st, dueOk, notGloas,
      bind, Except.bind, pure, Except.pure, Except.mapError, ↓reduceDIte]
    exact ⟨_, rfl⟩
  obtain ⟨timely, recordOk⟩ := recordOk
  let recorded : Store preset fork :=
    { added with blockTimeliness := added.blockTimeliness.insert root timely }
  have boostOk : ∃ boost, recorded.updateProposerBoostRoot config head.root root =
      .ok { recorded with proposerBoostRoot := boost } := by
    have ep : recorded.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) :=
      epochOk
    have time : recorded.blockTimeliness[root]? = some timely := by simp [recorded]
    obtain ⟨hb, headHeld⟩ := Store.getHead_known headOk
    have headIn : ∃ b, recorded.blocks[head.root]? = some b := by
      change ∃ b, (store.blocks.insert root signed.message)[head.root]? = some b
      rw [getElem?_insert_root]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨hb, headHeld⟩
    have ownIn : recorded.blocks[root]? = some signed.message := by
      simp [recorded, added]
    obtain ⟨b, headIn⟩ := headIn
    obtain ⟨a, aOk⟩ := walks recorded rfl _ _ headIn
    obtain ⟨c, cOk⟩ := walks recorded rfl _ _ ownIn
    have one : recorded.getShufflingDependentRoot head.root
        (computeEpochAtSlot preset current) = .ok a.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, aOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    have two : recorded.getShufflingDependentRoot root
        (computeEpochAtSlot preset current) = .ok c.root := by
      simp [Store.getShufflingDependentRoot, dependentOk, cOk, bind, Except.bind, pure,
        Except.pure, Except.mapError]
    unfold Store.updateProposerBoostRoot
    simp only [time, ep, one, two, bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨root, rfl⟩
    · exact ⟨recorded.proposerBoostRoot, rfl⟩
  obtain ⟨boost, boostOk⟩ := boostOk
  let boosted : Store preset fork := { recorded with proposerBoostRoot := boost }
  have tipOk : ∃ after, (boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint).computePulledUpTip config root = .ok after := by
    let moved := boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint
    have held : moved.blockState root = .ok state := by
      apply Store.blockState_ok_iff.mpr
      change (boosted.updateCheckpoints _ _).blockStates[root]? = _
      rw [Store.updateCheckpoints_blockStates]
      simp [boosted, recorded, added]
    have known : moved.blocks[root]? = some signed.message := by
      change (boosted.updateCheckpoints _ _).blocks[root]? = _
      rw [Store.updateCheckpoints_blocks]
      simp [boosted, recorded, added]
    have clock : moved.genesisTimeMs = store.genesisTimeMs ∧ moved.timeMs = store.timeMs :=
      ⟨Store.updateCheckpoints_genesisTimeMs .., Store.updateCheckpoints_timeMs ..⟩
    change ∃ after, moved.computePulledUpTip config root = .ok after
    unfold Store.computePulledUpTip
    simp only [held, pulledOk, bind, Except.bind, Except.mapError]
    generalize up : Store.updateUnrealizedCheckpoints _ _ _ = s
    have upBlocks : s.blocks[root]? = some signed.message := by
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
  exact bind_ok_iff.mpr ⟨state, valid, bind_ok_iff.mpr ⟨head, headOk,
    bind_ok_iff.mpr ⟨added, votes, bind_ok_iff.mpr ⟨recorded, recordOk,
      bind_ok_iff.mpr ⟨boosted, boostOk, tipOk⟩⟩⟩⟩⟩

/-- A held block was held at the start, or a run of the block handler added it. -/
private theorem exists_run {checks : SignatureChecks} {sources : BlockSources preset fork}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
    -- The network execution.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    {v : ValidatorIndex} {n : ℕ} {r : Root} {b : BeaconBlock preset fork}
    -- The store of `v` holds block `b` at root `r` at event `n`.
    (found : ((e.world n).state v).blocks[r]? = some b) :
    -- Either `v` started with `b`,
    (e.start v).blocks[r]? = some b ∨
      -- or an earlier block-handler step added it.
      ∃ i, i < n ∧ ∃ sb : SignedBeaconBlock preset fork, sb.message = b ∧
        Nonempty (Store.AddBlockRun config checks sources sb r ((e.world i).state v)
          ((e.world (i + 1)).state v)) := by
  induction n with
  | zero => exact .inl found
  | succ n ih =>
    by_cases held : ((e.world n).state v).blocks[r]? = some b
    · rcases ih held with old | ⟨i, lt, rest⟩
      · exact .inl old
      · exact .inr ⟨i, Nat.lt_trans lt (Nat.lt_succ_self n), rest⟩
    have frames {s t : Store preset fork} (h : t.blocks = s.blocks)
        (old : s = (e.world n).state v) (new : t = (e.world (n + 1)).state v) : False := by
      subst s
      subst t
      exact held (h ▸ found)
    rcases e.state_succ n v with same | ⟨_, moved⟩
    · exact False.elim (held (same ▸ found))
    generalize next : (e.world (n + 1)).state v = after at moved found
    cases moved with
    | tick _ _ h => exact False.elim (frames (Store.onTick_frame h).2.2.1 rfl next.symm)
    | blockAttestation _ _ _ _ h =>
      exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl next.symm)
    | blockAttesterSlashing _ _ _ _ h =>
      exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl next.symm)
    | attestation _ h => exact False.elim (frames (Store.onAttestation_frame h).2.1 rfl next.symm)
    | attesterSlashing _ h =>
      exact False.elim (frames (Store.onAttesterSlashing_frame h).2.1 rfl next.symm)
    | payloadAttestation _ h =>
      exact False.elim
        (frames (Store.onPayloadAttestationMessage_onlyPtcVotes h).frame.2.1 rfl next.symm)
    | envelope _ h =>
      exact False.elim (frames (Store.onExecutionPayloadEnvelope_frame h).2.1 rfl next.symm)
    | @block sb mem blockOk =>
      have bf := found
      rcases Store.onBlock_cases blockOk with same | ⟨q, hash, -, -, ⟨run⟩⟩
      · exact False.elim (held (same ▸ bf))
      rw [run.blocks, getElem?_insert_root] at bf
      by_cases eq : q = r
      · subst q
        simp only [↓reduceIte, Option.some.injEq] at bf
        exact .inr ⟨n, Nat.lt_succ_self n, sb, bf, ⟨next ▸ run⟩⟩
      · simp only [eq, ↓reduceIte] at bf
        exact False.elim (held bf)

/-- One message gives one state after it, whatever its two signed forms. -/
private theorem transition_eq {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {pre left right : BeaconState preset fork} {a b : SignedBeaconBlock preset fork}
    (same : a.message = b.message)
    (lt : stateTransition config checks engine pre a true = .ok left)
    (rt : stateTransition config checks engine pre b true = .ok right) : left = right := by
  obtain ⟨leftRun, rfl⟩ := stateTransition_steps lt
  obtain ⟨rightRun, rfl⟩ := stateTransition_steps rt
  have lslots := leftRun.advancedOk
  have rslots := rightRun.advancedOk
  have lprocess := leftRun.block.processedOk
  have rprocess := rightRun.block.processedOk
  rw [same] at lslots
  have advanced := Except.ok.inj (lslots.symm.trans rslots)
  conv at lprocess => lhs; rw [advanced, same]
  exact Except.ok.inj (lprocess.symm.trans rprocess)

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

/-- Before Gloas, delayed blocks are admitted exactly when their receivers have a head. -/
private theorem admitted_iff {checks : SignatureChecks} {sources : BlockSources preset fork}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {GST Δ last : ℕ}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- Honest stores do not hold the parent of the anchor block up to `last`.
    (absent : AnchorParentAbsent (e := e) last) :
    -- Either `BlocksAdmitted` is equivalent to having a head at each fresh validated arrival,
    (BlocksAdmitted e GST Δ last ↔
      ∀ v ∈ J, ∀ u ∈ J, ∀ n k, (e.world k).time ≤ last → ∀ signedBlock blockRoot state,
        .block signedBlock ∈ (e.world n).view v →
        ((e.world n).state v).blocks[blockRoot]? = some signedBlock.message →
        max (e.world n).time GST + Δ ≤ (e.world k).time →
        UpToDate config checks sources (e.world k).time ((e.world k).view u)
          ((e.world k).state u) →
        SszType.hashTreeRoot signedBlock.message = .ok blockRoot →
        ((e.world k).state u).validateOnBlock config checks sources signedBlock blockRoot =
          .ok state →
        ((e.world k).state u).blocks[blockRoot]? = none →
        ∃ head, ((e.world k).state u).getHead config = .ok head) ∨
      -- or two honest stores collide on a block root by `last`.
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  refine .inl ⟨fun admitted v hv u hu n k le sb root state mem found late up hash valid fresh => ?_,
    fun heads v hv u hu n k le sb root state mem found late up hash valid => ?_⟩
  · obtain ⟨after, ok⟩ := admitted v hv u hu n k le sb root state mem found late up hash valid
    have new : ¬ ((e.world k).state u).blocks.contains root := by
      simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    obtain ⟨run⟩ := Store.addBlock_run (Store.onBlock_addBlock hash new ok)
    exact ⟨_, run.headOk⟩
  cases held : ((e.world k).state u).blocks[root]? with
  | some b =>
    refine ⟨(e.world k).state u, ?_⟩
    simp [Store.onBlock, hash, Std.TreeMap.contains_eq_isSome_getElem?, held, bind, Except.bind,
      Except.mapError, pure, Except.pure]
  | none =>
  obtain ⟨head, headOk⟩ :=
    heads v hv u hu n k le sb root state mem found late up hash valid held
  rcases exists_run e found with old | ⟨i, lt, sb', message, ⟨run⟩⟩
  · rw [start v hv, ← start u hu] at old
    have kept := e.blocks_of_le (Nat.zero_le k) (u := u) (show ((e.world 0).state u).blocks[root]? =
      _ from old)
    rw [kept] at held
    cases held
  have same : sb'.message = sb.message := message
  have timeLe : (e.world n).time ≤ (e.world k).time := by omega
  have timeI : (e.world i).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_lt lt)
  have agreeIK := agree v hv u hu i k (by omega) le
  have reachV := fun j => e.reachable_of_start (start v hv ▸ Store.Reachable.anchor anchored) j
  have reachU := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  obtain ⟨pre, preFound, -, -, preStep⟩ := Store.validateOnBlock_ok valid
  obtain ⟨own, ownFound, ownStep⟩ := run.parentState
  have parentStates : own = pre := e.blockStates_eq anchored (start v hv) (start u hu) agreeIK
    (same ▸ ownFound) preFound
  subst own
  have states : run.state = state := transition_eq same
    (ownStep)
    (preStep)
  have ci := e.clock_bounds v i
  have ck := e.clock_bounds u k
  rw [start v hv] at ci
  rw [start u hu] at ck
  have clock : ((e.world i).state v).timeMs ≤ ((e.world k).state u).timeMs := by
    rw [UInt64.le_iff_toNat_le]
    have := UInt64.le_iff_toNat_le.mp ck.2.1
    have := ci.2.2
    have := up.1
    omega
  obtain ⟨⟨current, currentOk, -⟩, -, -⟩ := Store.validateOnBlock_checks valid
  obtain ⟨⟨earlier, earlierOk, -⟩, -, -⟩ := Store.validateOnBlock_checks run.validOk
  have currentRead := mapError_ok_iff.mp currentOk
  have earlierRead := mapError_ok_iff.mp earlierOk
  rw [ck.1] at currentRead
  rw [ci.1] at earlierRead
  have slotLe := computeSlotAtTimeMs_mono clock earlierRead currentRead

  have epochLe : computeEpochAtSlot preset earlier ≤ computeEpochAtSlot preset current := by
    rw [UInt64.le_iff_toNat_le] at slotLe ⊢
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right slotLe
  obtain ⟨slotStart, slotStartOk⟩ := slotStart_exists currentRead
  obtain ⟨due, dueOk⟩ : ∃ due, getAttestationDueMs config fork = .ok due := by
    have recorded := run.recordedOk
    unfold Store.recordBlockTimeliness at recorded
    simp only [bind_ok_iff] at recorded
    obtain ⟨_, _, _, _, due, dueOk, _⟩ := recorded
    exact ⟨due, mapError_ok_iff.mp dueOk⟩
  obtain ⟨dependent, dependentOk⟩ := dependentSlot_exists (preset := preset) current
  have anchorLe : anchorBlock.slot ≤ dependent := by
    have boosted := run.boostedOk
    unfold Store.updateProposerBoostRoot at boosted
    obtain ⟨ep, epOk, _, read⟩ : ∃ ep, run.recorded.getCurrentStoreEpoch config = .ok ep ∧
        ∃ x, run.recorded.getShufflingDependentRoot root ep = .ok x := by
      cases timely : run.recorded.blockTimeliness[root]? with
      | some flag =>
        rw [timely] at boosted
        simp only [bind_ok_iff] at boosted
        obtain ⟨_, _, ep, epOk, _, _, x, read, _⟩ := boosted
        exact ⟨ep, epOk, x, read⟩
      | none =>
        rw [timely] at boosted
        exact absurd boosted (by intro bad; cases bad)
    have recordedFrame := Store.recordBlockTimeliness_frame run.recordedOk
    have epEq : ep = computeEpochAtSlot preset earlier := by
      have clocks : Store.SameClock ((e.world i).state v) run.recorded := by
        have moved := recordedFrame.2.2.2
        rw [run.votedEq] at moved
        exact moved.1
      have : run.recorded.getCurrentStoreEpoch config =
          .ok (computeEpochAtSlot preset earlier) := by
        have slotEq : run.recorded.getCurrentSlot config = .ok earlier := by
          simpa [Store.getCurrentSlot, clocks.1, clocks.2] using earlierOk
        simp only [Store.getCurrentStoreEpoch, slotEq, bind, Except.bind, pure, Except.pure]
      rw [this] at epOk
      exact (Except.ok.inj epOk).symm
    unfold Store.getShufflingDependentRoot at read
    simp only [bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨x, xOk, a, walk, -⟩ := read
    rw [epEq] at xOk
    obtain ⟨b, bFound, bLe⟩ := walk_end walk
    have bHeld : ((e.world (i + 1)).state v).blocks[a.root]? = some b := by
      have recordedBlocks := recordedFrame.2.1
      rw [recordedBlocks, run.votedEq] at bFound
      rw [run.blocks]
      exact bFound
    exact UInt64.le_trans ((reachV (i + 1)).anchorSlot_le anchorSlot bHeld)
      (UInt64.le_trans bLe (dependentSlot_mono epochLe xOk dependentOk))
  obtain ⟨anchorRoot, -, anchorBlocks, -⟩ := getForkchoiceStore_maps anchored
  have anchorIn {w : ValidatorIndex} (hw : w ∈ J) (j : ℕ) :
      ((e.world j).state w).blocks[anchorRoot]? = some anchorBlock := by
    refine e.blocks_of_le (Nat.zero_le j) (show (e.start w).blocks[anchorRoot]? = _ from ?_)
    rw [start w hw, anchorBlocks]
    simp
  have lowerU := reachU.parentsBelow anchorSlot (absent u hu k le)
  have lowerV := (reachV (i + 1)).parentsBelow anchorSlot (absent v hv (i + 1) (by
    have : (e.world (i + 1)).time ≤ (e.world n).time := e.monotone_time lt
    omega))
  have parentKnown : ∃ p, ((e.world k).state u).blocks[sb.message.parentRoot]? = some p :=
    reachU.known_of_blockState preFound
  have notParent : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world k).state u).blocks[r]? = some b → b.parentRoot ≠ root := by
    intro r b bFound eq
    obtain ⟨_, -, -, notAnchor⟩ := reachU.blockStatesFromParents bFound
    by_cases isAnchor : b = anchorBlock
    · subst b
      have none := absent v hv n (by omega)
      rw [show anchorBlock.parentRoot = root from eq, found] at none
      cases none
    · obtain ⟨_, _, _, _, -, -, parentFound, -⟩ := notAnchor isAnchor
      obtain ⟨p, pFound⟩ := reachU.known_of_blockState parentFound
      rw [show b.parentRoot = root from eq, held] at pFound
      cases pFound
  have walks : ∀ s : Store preset fork,
      s.blocks = ((e.world k).state u).blocks.insert root sb.message →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor { root := r } dependent = .ok a := by
    intro s blocks r b bFound
    refine Store.getAncestor_ok_of_orphans_le (block := b) ?_ ?_ bFound
    · intro c x p xFound pFound
      rw [blocks, getElem?_insert_root] at xFound pFound
      by_cases own : root = c
      · simp only [own, ↓reduceIte, Option.some.injEq] at xFound
        subst x
        obtain ⟨q, qFound⟩ := parentKnown
        have differ : root ≠ sb.message.parentRoot := by
          intro eq
          rw [← eq, held] at qFound
          cases qFound
        have pHeld : ((e.world k).state u).blocks[sb.message.parentRoot]? = some p := by
          rwa [ite_eq_right (show ¬ root = sb.message.parentRoot
            from differ)] at pFound
        obtain ⟨w, wFound⟩ := (reachV i).known_of_blockState ownFound
        rw [same] at wFound
        have wp : w = p := agreeIK _ _ _ wFound pHeld
        subst w
        refine lowerV root _ p ?_ (e.blocks_of_le (Nat.le_succ i) wFound)
        rw [run.blocks, same]
        simp
      · rw [ite_eq_right own] at xFound
        rw [ite_eq_right (Ne.symm (notParent c x xFound))] at pFound
        exact lowerU c x p xFound pFound
    · intro c x xFound orphan
      rw [blocks, getElem?_insert_root] at xFound orphan
      split at orphan
      · cases orphan
      by_cases own : root = c
      · simp only [own, ↓reduceIte, Option.some.injEq] at xFound
        subst x
        obtain ⟨q, qFound⟩ := parentKnown
        have none : ((e.world k).state u).blocks[sb.message.parentRoot]? = none := orphan
        rw [qFound] at none
        cases none
      · rw [ite_eq_right own] at xFound
        exact UInt64.le_trans (reachU.orphans_le anchorSlot xFound orphan (anchorIn hu k)) anchorLe
  obtain ⟨pulled, pulledOk⟩ :
      ∃ pulled, processJustificationAndFinalization state = .ok pulled := by
    have tip := run.pulledOk
    unfold Store.computePulledUpTip at tip
    simp only [bind_ok_iff, mapError_ok_iff] at tip
    obtain ⟨own, ownOk, pulled, pulledOk, -⟩ := tip
    have stored := Store.blockState_ok_iff.mp ownOk
    rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates] at stored
    simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at stored
    rw [← states]
    exact ⟨pulled, (by simpa using stored) ▸ pulledOk⟩
  obtain ⟨after, added⟩ := addBlock_of_head before valid currentOk
    (ck.1 ▸ slotStartOk) dueOk headOk dependentOk walks pulledOk
  refine ⟨after, ?_⟩
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  rw [ite_eq_right (by simp [Std.TreeMap.contains_eq_isSome_getElem?, held])]
  exact added

section Heads

variable {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

/-- A collision by an earlier time is one by a later time. -/
private theorem collision_mono {a b : ℕ} (le : a ≤ b) (collision : HonestCollision (e := e) a) :
    HonestCollision (e := e) b := by
  obtain ⟨x, hx, y, hy, i, j, first, second, found⟩ := collision
  exact ⟨x, hx, y, hy, i, j, first.trans le, second.trans le, found⟩

/-- Before Gloas, honest stores have heads and accept delayed blocks, with no premise on either. -/
theorem Execution.honestHeads_and_blocksAdmitted_or_evidence {Δ last : ℕ}
    -- The fork is before Gloas, and it is the scheduled fork at each honest epoch up to `last`.
    (before : fork < .glamsterdam)
    -- Messages arrive within `Δ`, a slot lasts a positive time, and votes arrive in their slot.
    (sync : e.Synchronous Δ)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset fork}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- Up to `last`, up-to-date honest justified checkpoints after the anchor's have honest signers.
    (signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 last)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- A run reaches the anchor state from a genesis state `g` built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Up to `last`, honest checkpoint states have active stake at most `2 * 10^17` Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) last)
    -- The proposer score of such a stake and the epochs of 64-bit times fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epochs of 64-bit times plus the history of mixes fit in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) :
    -- Up to `last`, up-to-date honest stores have heads, and validated delayed blocks are admitted.
    (HonestHeadsExist (e := e) 0 last ∧ BlocksAdmitted e 0 Δ last) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  rcases e.justifiedState_or_evidence_of_prior sync slots fits prompt votes anchorCtx
      signed roots absent bounded parameters genesis pre heldEarly
      enough terminal with states | alternative
  swap
  · exact .inr alternative
  by_cases collision : HonestCollision (e := e) last
  · exact .inr (.inl collision)
  left
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    have := parameters.lookahead
    omega
  -- Heads up to a time give the admission of blocks up to that time.
  have admitTo : ∀ t ≤ last, (∀ w ∈ J, ∀ k, (e.world k).time ≤ t →
      UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
      ∃ hd, ((e.world k).state w).getHead config = .ok hd) → BlocksAdmitted e 0 Δ t := by
    intro t le heads
    rcases admitted_iff (e := e) (GST := 0) (Δ := Δ) before anchored (UInt64.le_of_eq anchorSlot)
      start (last := t) (fun w hw k inTime => absent w hw k (inTime.trans le)) with same | bad
    swap
    · exact absurd (collision_mono le bad) collision
    refine same.mpr fun v _ u hu n k inTime signedBlock blockRoot state _ _ _ upToDate _ valid
        _ => ?_
    obtain ⟨hd, hdOk⟩ := heads u hu k inTime upToDate
    exact ⟨hd, hdOk⟩
  -- By induction on time, each up-to-date store has a head.
  have heads : ∀ t ≤ last, ∀ w ∈ J, ∀ k, (e.world k).time = t →
      UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
      ∃ hd, ((e.world k).state w).getHead config = .ok hd := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro le w hw k atTime upToDate
    have inTime : (e.world k).time ≤ last := atTime ▸ le
    obtain ⟨state, stateOk⟩ := states w hw k inTime (fun s less => admitTo s (by omega)
      fun w' hw' k' inside => ih _ (by omega) (by omega) w' hw' k' rfl) upToDate
    obtain ⟨forward, nodes, tree⟩ := e.filteredTree_of_justifiedState anchored start sound
      slots (UInt64.le_of_eq anchorSlot) anchorBoundary seeds history hw k (absent w hw k inTime)
      stateOk
    exact Store.getHead_exists before forward (UInt64.le_of_eq anchorSlot) (absent w hw k inTime)
      parameters.slots scoreFits tree stateOk (ceiling w hw k _ state inTime stateOk)
  exact ⟨fun w hw k _ inTime upToDate => heads _ inTime w hw k rfl upToDate,
    admitTo last (Nat.le_refl _) fun w hw k inTime => heads _ inTime w hw k rfl⟩

end Heads

section Proposal

variable {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A proposal imported by its proposer and validated at a receiver with a head passes `onBlock`. -/
private theorem admit_proposal
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Every honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor) {last : ℕ}
    -- Honest stores do not hold the parent of the anchor block up to `last`.
    (absent : AnchorParentAbsent (e := e) last)
    -- Honest stores agree on every shared block root up to `last`.
    (agree : ∀ v ∈ J, ∀ u ∈ J, ∀ n k, (e.world n).time ≤ last → (e.world k).time ≤ last →
      ∀ (r : Root) (x y : BeaconBlock preset fork), ((e.world n).state v).blocks[r]? = some x →
        ((e.world k).state u).blocks[r]? = some y → x = y)
    {v u : ValidatorIndex}
    -- The proposer is honest.
    (hv : v ∈ J)
    -- The receiver is honest.
    (hu : u ∈ J) {n k : ℕ}
    -- Event `k` is at or after event `n`.
    (timeLe : (e.world n).time ≤ (e.world k).time)
    -- Event `k` falls at or before `last`.
    (le : (e.world k).time ≤ last)
    {sb : SignedBeaconBlock preset fork} {root : Root} {state : BeaconState preset fork}
    {after : Store preset fork}
    -- The proposer's store imports the block at event `n`.
    (step : ((e.world n).state v).onBlock config checks sources sb = .ok after)
    -- The proposer's import follows an `AddBlockRun`.
    (run : Store.AddBlockRun config checks sources sb root ((e.world n).state v) after)
    -- The receiver is up to date at event `k`.
    (up : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- `root` is the hash tree root of the block.
    (hash : SszType.hashTreeRoot sb.message = .ok root)
    -- The block passes validation at the receiver with post-state `state`.
    (valid : ((e.world k).state u).validateOnBlock config checks sources sb root = .ok state)
    -- The receiver does not yet hold `root`.
    (held : ((e.world k).state u).blocks[root]? = none)
    -- The block is not the parent of the anchor block.
    (notAnchorParent : root ≠ anchorBlock.parentRoot)
    {head : ForkChoiceNode}
    -- The receiver has a head.
    (headOk : ((e.world k).state u).getHead config = .ok head) :
    -- Then the receiver's block handler accepts the proposal.
    ∃ next, ((e.world k).state u).onBlock config checks sources sb = .ok next := by
  have reachAfter : Store.Reachable config anchorState anchorBlock after :=
    (e.reachable_of_start (start v hv ▸ Store.Reachable.anchor anchored) n).block step
  have unheld : after.blocks[anchorBlock.parentRoot]? = none := by
    rw [run.blocks, getElem?_insert_root, ite_eq_right notAnchorParent]
    exact absent v hv n (timeLe.trans le)
  have same : sb.message = sb.message := rfl
  have agreeIK := agree v hv u hu n k (by omega) le
  have reachV := fun j => e.reachable_of_start (start v hv ▸ Store.Reachable.anchor anchored) j
  have reachU := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  obtain ⟨pre, preFound, -, -, preStep⟩ := Store.validateOnBlock_ok valid
  obtain ⟨own, ownFound, ownStep⟩ := run.parentState
  have parentStates : own = pre := e.blockStates_eq anchored (start v hv) (start u hu) agreeIK
    (same ▸ ownFound) preFound
  subst own
  have states : run.state = state := transition_eq same
    (ownStep)
    (preStep)
  have ci := e.clock_bounds v n
  have ck := e.clock_bounds u k
  rw [start v hv] at ci
  rw [start u hu] at ck
  have clock : ((e.world n).state v).timeMs ≤ ((e.world k).state u).timeMs := by
    rw [UInt64.le_iff_toNat_le]
    have := UInt64.le_iff_toNat_le.mp ck.2.1
    have := ci.2.2
    have := up.1
    omega
  obtain ⟨⟨current, currentOk, -⟩, -, -⟩ := Store.validateOnBlock_checks valid
  obtain ⟨⟨earlier, earlierOk, -⟩, -, -⟩ := Store.validateOnBlock_checks run.validOk
  have currentRead := mapError_ok_iff.mp currentOk
  have earlierRead := mapError_ok_iff.mp earlierOk
  rw [ck.1] at currentRead
  rw [ci.1] at earlierRead
  have slotLe := computeSlotAtTimeMs_mono clock earlierRead currentRead

  have epochLe : computeEpochAtSlot preset earlier ≤ computeEpochAtSlot preset current := by
    rw [UInt64.le_iff_toNat_le] at slotLe ⊢
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right slotLe
  obtain ⟨slotStart, slotStartOk⟩ := slotStart_exists currentRead
  obtain ⟨due, dueOk⟩ : ∃ due, getAttestationDueMs config fork = .ok due := by
    have recorded := run.recordedOk
    unfold Store.recordBlockTimeliness at recorded
    simp only [bind_ok_iff] at recorded
    obtain ⟨_, _, _, _, due, dueOk, _⟩ := recorded
    exact ⟨due, mapError_ok_iff.mp dueOk⟩
  obtain ⟨dependent, dependentOk⟩ := dependentSlot_exists (preset := preset) current
  have anchorLe : anchorBlock.slot ≤ dependent := by
    have boosted := run.boostedOk
    unfold Store.updateProposerBoostRoot at boosted
    obtain ⟨ep, epOk, _, read⟩ : ∃ ep, run.recorded.getCurrentStoreEpoch config = .ok ep ∧
        ∃ x, run.recorded.getShufflingDependentRoot root ep = .ok x := by
      cases timely : run.recorded.blockTimeliness[root]? with
      | some flag =>
        rw [timely] at boosted
        simp only [bind_ok_iff] at boosted
        obtain ⟨_, _, ep, epOk, _, _, x, read, _⟩ := boosted
        exact ⟨ep, epOk, x, read⟩
      | none =>
        rw [timely] at boosted
        exact absurd boosted (by intro bad; cases bad)
    have recordedFrame := Store.recordBlockTimeliness_frame run.recordedOk
    have epEq : ep = computeEpochAtSlot preset earlier := by
      have clocks : Store.SameClock ((e.world n).state v) run.recorded := by
        have moved := recordedFrame.2.2.2
        rw [run.votedEq] at moved
        exact moved.1
      have : run.recorded.getCurrentStoreEpoch config =
          .ok (computeEpochAtSlot preset earlier) := by
        have slotEq : run.recorded.getCurrentSlot config = .ok earlier := by
          simpa [Store.getCurrentSlot, clocks.1, clocks.2] using earlierOk
        simp only [Store.getCurrentStoreEpoch, slotEq, bind, Except.bind, pure, Except.pure]
      rw [this] at epOk
      exact (Except.ok.inj epOk).symm
    unfold Store.getShufflingDependentRoot at read
    simp only [bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨x, xOk, a, walk, -⟩ := read
    rw [epEq] at xOk
    obtain ⟨b, bFound, bLe⟩ := walk_end walk
    have bHeld : after.blocks[a.root]? = some b := by
      have recordedBlocks := recordedFrame.2.1
      rw [recordedBlocks, run.votedEq] at bFound
      rw [run.blocks]
      exact bFound
    exact UInt64.le_trans (reachAfter.anchorSlot_le anchorSlot bHeld)
      (UInt64.le_trans bLe (dependentSlot_mono epochLe xOk dependentOk))
  obtain ⟨anchorRoot, -, anchorBlocks, -⟩ := getForkchoiceStore_maps anchored
  have anchorIn {w : ValidatorIndex} (hw : w ∈ J) (j : ℕ) :
      ((e.world j).state w).blocks[anchorRoot]? = some anchorBlock := by
    refine e.blocks_of_le (Nat.zero_le j) (show (e.start w).blocks[anchorRoot]? = _ from ?_)
    rw [start w hw, anchorBlocks]
    simp
  have lowerU := reachU.parentsBelow anchorSlot (absent u hu k le)
  have lowerV := reachAfter.parentsBelow anchorSlot unheld
  have parentKnown : ∃ p, ((e.world k).state u).blocks[sb.message.parentRoot]? = some p :=
    reachU.known_of_blockState preFound
  have notParent : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world k).state u).blocks[r]? = some b → b.parentRoot ≠ root := by
    intro r b bFound eq
    obtain ⟨_, -, -, notAnchor⟩ := reachU.blockStatesFromParents bFound
    by_cases isAnchor : b = anchorBlock
    · subst b
      exact notAnchorParent eq.symm
    · obtain ⟨_, _, _, _, -, -, parentFound, -⟩ := notAnchor isAnchor
      obtain ⟨p, pFound⟩ := reachU.known_of_blockState parentFound
      rw [show b.parentRoot = root from eq, held] at pFound
      cases pFound
  have walks : ∀ s : Store preset fork,
      s.blocks = ((e.world k).state u).blocks.insert root sb.message →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor { root := r } dependent = .ok a := by
    intro s blocks r b bFound
    refine Store.getAncestor_ok_of_orphans_le (block := b) ?_ ?_ bFound
    · intro c x p xFound pFound
      rw [blocks, getElem?_insert_root] at xFound pFound
      by_cases own : root = c
      · simp only [own, ↓reduceIte, Option.some.injEq] at xFound
        subst x
        obtain ⟨q, qFound⟩ := parentKnown
        have differ : root ≠ sb.message.parentRoot := by
          intro eq
          rw [← eq, held] at qFound
          cases qFound
        have pHeld : ((e.world k).state u).blocks[sb.message.parentRoot]? = some p := by
          rwa [ite_eq_right (show ¬ root = sb.message.parentRoot
            from differ)] at pFound
        obtain ⟨w, wFound⟩ := (reachV n).known_of_blockState ownFound
        rw [same] at wFound
        have wp : w = p := agreeIK _ _ _ wFound pHeld
        subst w
        refine lowerV root sb.message p (by rw [run.blocks]; simp) ?_
        show after.blocks[sb.message.parentRoot]? = some p
        rw [run.blocks, getElem?_insert_root, ite_eq_right differ]
        exact wFound
      · rw [ite_eq_right own] at xFound
        rw [ite_eq_right (Ne.symm (notParent c x xFound))] at pFound
        exact lowerU c x p xFound pFound
    · intro c x xFound orphan
      rw [blocks, getElem?_insert_root] at xFound orphan
      split at orphan
      · cases orphan
      by_cases own : root = c
      · simp only [own, ↓reduceIte, Option.some.injEq] at xFound
        subst x
        obtain ⟨q, qFound⟩ := parentKnown
        have none : ((e.world k).state u).blocks[sb.message.parentRoot]? = none := orphan
        rw [qFound] at none
        cases none
      · rw [ite_eq_right own] at xFound
        exact UInt64.le_trans (reachU.orphans_le anchorSlot xFound orphan (anchorIn hu k)) anchorLe
  obtain ⟨pulled, pulledOk⟩ :
      ∃ pulled, processJustificationAndFinalization state = .ok pulled := by
    have tip := run.pulledOk
    unfold Store.computePulledUpTip at tip
    simp only [bind_ok_iff, mapError_ok_iff] at tip
    obtain ⟨own, ownOk, pulled, pulledOk, -⟩ := tip
    have stored := Store.blockState_ok_iff.mp ownOk
    rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates] at stored
    simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at stored
    rw [← states]
    exact ⟨pulled, (by simpa using stored) ▸ pulledOk⟩
  obtain ⟨last', added⟩ := addBlock_of_head before valid currentOk
    (ck.1 ▸ slotStartOk) dueOk headOk dependentOk walks pulledOk
  refine ⟨last', ?_⟩
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  rw [ite_eq_right (by simp [Std.TreeMap.contains_eq_isSome_getElem?, held])]
  exact added

/-- The block of an honest proposer is never lost.

One delay after an honest proposal, each up-to-date honest store holds the block for good.

No premise assumes block admission, head existence, or that the store holds its finalized block. -/
theorem Execution.proposal_held_of_synchronous {Δ last : ℕ}
    -- The fork is before Gloas, and it is the scheduled fork at each honest epoch up to `last`.
    (before : fork < .glamsterdam)
    -- Messages arrive within `Δ`, a slot lasts a positive time, and votes arrive in their slot.
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset fork}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- Up to `last`, up-to-date honest justified checkpoints after the anchor's have honest signers.
    (signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 last)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- A run reaches the anchor state from a genesis state `g` built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Up to `last`, honest checkpoint states have active stake at most `2 * 10^17` Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) last)
    -- The proposer score of such a stake and the epochs of 64-bit times fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epochs of 64-bit times plus the history of mixes fit in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- An honest validator proposes a block at the start of its slot, not the parent of the anchor.
    {v : ValidatorIndex}
    -- The proposing validator is honest.
    (honest : v ∈ J) {slot : Slot} {time n : ℕ}
    {block : SignedBeaconBlock preset fork}
    -- The validator proposes `block` at the start of `slot`.
    (proposal : ProposalAt e v slot time n block)
    {root : Root}
    -- `root` is the hash tree root of the proposed block.
    (rooted : SszType.hashTreeRoot block.message = .ok root)
    -- The block is not the parent of the anchor block.
    (notAnchorParent : root ≠ anchorBlock.parentRoot)
    {u : ValidatorIndex}
    -- The receiving validator is honest.
    (receiver : u ∈ J) {k : ℕ}
    -- Event `k` is at least one delay after the proposal.
    (arrived : time + Δ ≤ (e.world k).time)
    -- Event `k` falls at or before `last`.
    (inTime : (e.world k).time ≤ last)
    -- The receiver is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- Its finalized checkpoint is the proposer's, or one on the chain that the block extends.
    (finality : ((e.world k).state u).finalizedCheckpoint =
        ((e.world n).state v).finalizedCheckpoint ∨
      ((e.world n).state v).FinalizedOnChain block.message.parentRoot
        ((e.world k).state u).finalizedCheckpoint slot) :
    -- The receiver holds the block then and at each later time.
    (∀ later, k ≤ later →
      ((e.world later).state u).blocks[root]? = some block.message) ∨
    -- Or the receiver holds another block with the root of this one.
    (∃ other, ((e.world k).state u).blocks[root]? = some other ∧
      other ≠ block.message ∧ SszType.hashTreeRoot other = .ok root) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have both := Execution.honestHeads_and_blocksAdmitted_or_evidence (e := e) before sync slots
    fits prompt votes anchorCtx
      signed roots absent
      bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits seeds
  rcases both with (⟨heads, admitted⟩ | collision | evidence)
  · obtain ⟨anchored, anchorSlot, -, start⟩ := anchorCtx
    rcases e.blocksAgree_or_collision last with agree | collision
    swap
    · exact .inr (.inr (.inl collision))
    have onChain : ((e.world n).state v).FinalizedOnChain block.message.parentRoot
        ((e.world k).state u).finalizedCheckpoint slot := by
      rcases finality with same | chain
      · rw [same]; exact proposal.finalizedOnChain
      · exact chain
    have atTime := proposal.atTime
    have timeLe : (e.world n).time ≤ (e.world k).time := by omega
    have admittedTo : BlocksAdmitted e 0 Δ (e.world k).time :=
      fun a ha b hb i j le => admitted a ha b hb i j (le.trans inTime)
    obtain ⟨finalSlot, finalOk, below, read⟩ := onChain
    have finalizedKnown : ∃ finalizedBlock,
        ((e.world k).state u).blocks[((e.world k).state u).finalizedCheckpoint.root]? =
          some finalizedBlock :=
      (e.reachable (fun x hx => (start x hx).symm ▸ Store.Reachable.anchor anchored)
        k u receiver).finalized_known
        (DirectSafety.run_justified_separated pre genesis).1 (UInt64.le_of_eq anchorSlot)
        parameters.slots (by have := parameters.roots; omega)
        (e.anchor_stateRoot_nonzero anchored start roots receiver inTime)
    have sent := proposal.accepted
    obtain ⟨after, step⟩ := sent
    obtain ⟨run⟩ := Store.addBlock_run
      (Store.onBlock_addBlock rooted (by simp [proposal.fresh root rooted]) step)
    have accepted : ∃ next, ((e.world k).state u).onBlock config checks sources block =
        .ok next := by
      rcases proposal.validateOnBlock_ok_of_synchronous anchored start sync honest receiver rooted
          arrived upToDate finalizedKnown admittedTo with (known | ⟨state, valid⟩) | off | bad
      · exact ⟨_, Store.onBlock_known rooted known⟩
      · cases held : ((e.world k).state u).blocks[root]? with
        | some b =>
          exact ⟨_, Store.onBlock_known rooted
            (by simp [Std.TreeMap.contains_eq_isSome_getElem?, held])⟩
        | none =>
          obtain ⟨head, headOk⟩ := heads u receiver k (Nat.zero_le _) inTime upToDate
          exact admit_proposal before anchored (UInt64.le_of_eq anchorSlot) start absent agree
            honest receiver timeLe inTime step run upToDate rooted valid held notAnchorParent
            headOk
      · exact absurd ⟨finalSlot, finalOk, below, read⟩ off
      · exact absurd (collision_mono inTime bad) (e.not_honestCollision_of_agree agree)
    rcases proposal.held_of_synchronous anchored start sync honest receiver rooted arrived upToDate
        accepted with held | other
    · exact .inl fun later le => e.blocks_of_le le held
    · exact .inr (.inl other)
  · exact .inr (.inr (.inl collision))
  · exact .inr (.inr (.inr evidence))

end Proposal

end EthLib.Consensus
