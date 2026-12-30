module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import Batteries.Data.UInt

/-!
# Proofs: from Gloas through PQ, one slot of agreement fixes the epoch

From Gloas through PQ, honest head agreement at the first slot deadline fixes the epoch.

Honest heads stay on that chain, and every honest finality vote shares source and target.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Execution



open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

section Part1

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A walk that ends reaches a held block at or before the slot. -/
private theorem walk_end {store : Store preset} {node ancestor : ForkChoiceNode} {slot : Slot}
    (walk : store.getAncestor fork node slot = .ok ancestor) :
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

/-- A fold that succeeds from one start succeeds from a related start. -/
private theorem foldlM_transfer {σ β ε : Type} (R : σ → σ → Prop) (f : σ → β → Except ε σ) :
    ∀ (xs : List β) (_ : ∀ x ∈ xs, ∀ a b a', R a b → f a x = .ok a' →
      ∃ b', f b x = .ok b' ∧ R a' b') {a b a' : σ}, R a b → xs.foldlM f a = .ok a' →
      ∃ b', xs.foldlM f b = .ok b' ∧ R a' b'
  | [], _, a, b, a', rel, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok ⊢
    subst ok
    exact ⟨b, rfl, rel⟩
  | x :: xs, each, a, b, a', rel, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨m, one, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨n, two, next⟩ := each x List.mem_cons_self a b m rel one
    obtain ⟨b', last, final⟩ := foldlM_transfer R f xs
      (fun y mem => each y (List.mem_cons_of_mem x mem)) next rest
    exact ⟨b', by rw [List.foldlM_cons]; exact bind_ok_iff.mpr ⟨n, two, last⟩, final⟩

/-- Each payload vote that a block carries is on the parent of the block. -/
private theorem votes_parent {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork)
    (computed : processBlock config checks engine state block = .ok after) :
    ∀ x ∈ block.body.payloadVotes.toList, x.data.beaconBlockRoot = block.parentRoot := by
  intro x mem
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have syncedKept : run.result.latestBlockHeader = run.operated.latestBlockHeader :=
    run.syncedStep_of (fun s t => t.latestBlockHeader = s.latestBlockHeader) (fun _ => rfl)
      fun _ ok => (payloadInputsLaws.processSyncAggregate ok).latestBlockHeader
  obtain ⟨operations, ended⟩ := processOperations_steps_of_gloas gloas run.operatedOk
  obtain ⟨before, rest, checked, next, split, earlier, checkedOk⟩ :=
    foldlM_ok_of_mem mem operations.payloadAttestedOk
  -- A payload vote keeps the state.
  have keep : ∀ (xs : List (PayloadAttestation preset)) {s t : BeaconState preset fork},
      xs.foldlM (processPayloadAttestation config checks · gloas ·) s = .ok t → t = s := by
    intro xs
    induction xs with
    | nil =>
      intro s t ok
      simpa [pure, Except.pure] using ok.symm
    | cons y ys ih =>
      intro s t ok
      rw [List.foldlM_cons] at ok
      obtain ⟨m, one, tail⟩ := bind_ok_iff.mp ok
      exact (ih tail).trans (processPayloadAttestation_eq one)
  have same : checked = run.operated := by
    rw [ended]
    exact (keep _ earlier).trans (keep _ operations.payloadAttestedOk).symm
  simp only [processPayloadAttestation, bind_ok_iff, ensure_ok_iff] at checkedOk
  obtain ⟨_, root, -⟩ := checkedOk
  rw [root, same, ← syncedKept, header]

/-- The payload votes of a block pass at each store that holds the state of the voted block. -/
private theorem votes_transfer {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    -- Premise.
    (early : fork < .pq) {state parent : BeaconState preset fork} {root : Root}
    {votes : List (PayloadAttestation preset)}
    -- Premise.
    (roots : ∀ x ∈ votes, x.data.beaconBlockRoot = root) {a b a' : Store preset}
    -- Premise.
    (left : a.blockStates[root]? = some ⟨fork, parent⟩)
    -- Premise.
    (right : b.blockStates[root]? = some ⟨fork, parent⟩)
    -- Premise.
    (timely : ∃ t, b.payloadTimelinessVote[root]? = some t ∧
      t.size = (ptcSize preset fork).toNat)
    -- Premise.
    (available : ∃ t, b.payloadDataAvailabilityVote[root]? = some t ∧
      t.size = (ptcSize preset fork).toNat)
    -- Premise.
    (ok : a.notifyPtcMessages config checks gloas state votes = .ok a') :
    -- Conclusion.
    ∃ b', b.notifyPtcMessages config checks gloas state votes = .ok b' := by
  let R : Store preset → Store preset → Prop := fun a b =>
    a.blockStates[root]? = some ⟨fork, parent⟩ ∧ b.blockStates[root]? = some ⟨fork, parent⟩ ∧
      (∃ t, b.payloadTimelinessVote[root]? = some t ∧ t.size = (ptcSize preset fork).toNat) ∧
      ∃ t, b.payloadDataAvailabilityVote[root]? = some t ∧ t.size = (ptcSize preset fork).toNat
  unfold Store.notifyPtcMessages at ok ⊢
  refine (foldlM_transfer R _ votes ?_
    (show R a b from ⟨left, right, timely, available⟩) ok).imp fun b' h => h.1
  intro x mem a b a' rel step
  obtain ⟨indexed, indexedOk, step⟩ := bind_ok_iff.mp step
  refine (foldlM_transfer R _ _ ?_ rel step).imp fun b' h =>
    ⟨bind_ok_iff.mpr ⟨indexed, indexedOk, h.1⟩, h.2⟩
  intro index _ a b a' ⟨la, lb, ⟨t, tFound, tSize⟩, ⟨s, sFound, sSize⟩⟩ one
  have ra := roots x mem
  have readA : a.forkedBlockState x.data.beaconBlockRoot = .ok ⟨fork, parent⟩ :=
    Store.forkedBlockState_ok_iff.mpr (ra ▸ la)
  have readB : b.forkedBlockState x.data.beaconBlockRoot = .ok ⟨fork, parent⟩ :=
    Store.forkedBlockState_ok_iff.mpr (ra ▸ lb)
  simp only [Store.onPayloadAttestationMessage, readA, readB, bind, Except.bind, gloas, early,
    and_self, ↓reduceIte, ↓reduceDIte] at one ⊢
  by_cases slot : x.data.slot = parent.slot
  swap
  · simp only [slot, ne_eq, not_false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at one ⊢
    subst one
    exact ⟨b, rfl, la, lb, ⟨t, tFound, tSize⟩, ⟨s, sFound, sSize⟩⟩
  simp only [slot, ne_eq, not_true_eq_false, ↓reduceIte] at one ⊢
  cases ptcOk : (getPtc config parent gloas parent.slot).mapError ForkChoiceError.accessor with
  | error _ => simp [ptcOk] at one
  | ok ptc =>
  simp only [ptcOk] at one ⊢
  cases firstOk : (ptcPositions ptc index).head? with
  | none => simp [firstOk, throw, throwThe, MonadExceptOf.throw] at one
  | some first =>
  simp only [firstOk, Option.elim, pure, Except.pure] at one ⊢
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Store.recordPtcVotes_ok one
  have fits : ∀ p ∈ (ptcPositions ptc index).map (·.val), p < (ptcSize preset fork).toNat := by
    intro p pm
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp pm
    exact q.isLt
  obtain ⟨t', tSet⟩ := (setPtcVotes_exists_ok_iff (root := root)
    (votes := t) (value := x.data.payloadPresent)).mpr (by rw [tSize]; exact fits)
  obtain ⟨s', sSet⟩ := (setPtcVotes_exists_ok_iff (root := root)
    (votes := s) (value := x.data.blobDataAvailable)).mpr (by rw [sSize]; exact fits)
  have recorded : ∃ b', b.recordPtcVotes x.data (ptcPositions ptc index) = .ok b' := by
    unfold Store.recordPtcVotes Store.ptcVotes
    simp only [ra, tFound, sFound, bind, Except.bind, pure, Except.pure]
    exact ⟨_, by rw [tSet, sSet]⟩
  obtain ⟨b', recorded⟩ := recorded
  refine ⟨b', recorded, la, ?_⟩
  obtain ⟨t0, s0, t1, s1, tf, sf, tk, sk, rfl⟩ := Store.recordPtcVotes_ok recorded
  rw [ra] at tf sf
  cases tFound.symm.trans tf
  cases sFound.symm.trans sf
  refine ⟨lb, ⟨t1, by simp [ra], (setPtcVotes_ok tk).1.trans tSize⟩,
    ⟨s1, by simp [ra], (setPtcVotes_ok sk).1.trans sSize⟩⟩

/-- The payload votes that one honest store recorded with a block pass at another store too. -/
private theorem recorded_votes {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    -- Premise.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {a b voted : Store preset} {sent signed : SignedBeaconBlock preset fork} {root : Root}
    {own state parent : BeaconState preset fork}
    -- Premise.
    (same : sent.message = signed.message) (states : own = state)
    -- Premise.
    (differ : root ≠ signed.message.parentRoot)
    -- Premise.
    (step : stateTransition config checks engine parent signed true = .ok state)
    -- Premise.
    (left : a.blockStates[signed.message.parentRoot]? = some ⟨fork, parent⟩)
    -- Premise.
    (right : b.blockStates[signed.message.parentRoot]? = some ⟨fork, parent⟩)
    (reach : Store.ReachableAt config anchorState anchorBlock b)
    (ok : ({ a with
      blocks := a.blocks.insert root ⟨fork, sent.message⟩
      blockStates := a.blockStates.insert root ⟨fork, own⟩ } : Store preset
      ).recordBlockPtcVotes config checks sent root own = .ok voted) :
    -- Conclusion.
    ∃ tv av, ({ b with
      blocks := b.blocks.insert root ⟨fork, signed.message⟩
      blockStates := b.blockStates.insert root ⟨fork, state⟩ } : Store preset
      ).recordBlockPtcVotes config checks signed root state = .ok { b with
        blocks := b.blocks.insert root ⟨fork, signed.message⟩
        blockStates := b.blockStates.insert root ⟨fork, state⟩
        payloadTimelinessVote := tv, payloadDataAvailabilityVote := av } := by
  subst states
  suffices ∃ c, ({ b with
      blocks := b.blocks.insert root ⟨fork, signed.message⟩
      blockStates := b.blockStates.insert root ⟨fork, own⟩ } : Store preset
      ).recordBlockPtcVotes config checks signed root own = .ok c by
    obtain ⟨c, found⟩ := this
    obtain ⟨tv, av, eq⟩ := Store.recordBlockPtcVotes_onlyPtcVotes found
    exact ⟨tv, av, by rw [found, eq]⟩
  unfold Store.recordBlockPtcVotes at ok ⊢
  by_cases gloas : .glamsterdam ≤ fork
  swap
  · simp only [gloas, ↓reduceDIte]
    exact ⟨_, rfl⟩
  simp only [gloas, ↓reduceDIte] at ok ⊢
  rw [same] at ok
  by_cases early : fork < .pq
  swap
  · have none : signed.message.body.payloadVotes = #[] := by
      simp [BeaconBlockBody.payloadVotes, early]
    rw [none]
    exact ⟨_, rfl⟩
  obtain ⟨run, rfl⟩ := stateTransition_steps step
  have roots := votes_parent gloas run.block.processedOk
  obtain ⟨p, known⟩ := reach.known_of_blockState right
  have contained : b.blocks.contains signed.message.parentRoot := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, known]
  obtain ⟨t, tFound⟩ := Option.isSome_iff_exists.mp
    (reach.payloadTimelinessVote_isSome contained gloas)
  obtain ⟨s, sFound⟩ := Option.isSome_iff_exists.mp
    (reach.payloadDataAvailabilityVote_isSome contained gloas)
  have sized := reach.votesSized gloas
  refine votes_transfer early (parent := parent) roots ?_ ?_ ⟨t, ?_, sized _ t (.inl tFound)⟩
    ⟨s, ?_, sized _ s (.inr sFound)⟩ ok
  all_goals
    simp only [getElem?_insert_root]
    rwa [ite_eq_right differ]

/-- After the checks of a block, the rest of its handler needs only a head and these reads. -/
private theorem addBlock_of_head {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- Premise.
    {store : Store preset}
    {signed : SignedBeaconBlock preset fork} {root : Root} {state pulled : BeaconState preset fork}
    -- Premise.
    (valid : store.validateOnBlock config checks sources signed root = .ok state)
    {current start dependent : Slot} {due : UInt64}
    -- Premise.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise.
    (startOk : computeTimeAtSlotMs config store.genesisTimeMs current = .ok start)
    -- Premise.
    (dueOk : getAttestationDueMs config fork = .ok due)
    {head : ForkChoiceNode}
    -- Premise.
    (headOk : store.getHead config
      (config.consensusForkAtEpoch (computeEpochAtSlot preset current)) = .ok head)
    -- Premise.
    (dependentOk : computeShufflingDependentSlot preset (computeEpochAtSlot preset current) =
      .ok dependent)
    -- Premise.
    (walks : ∀ s : Store preset, s.blocks = store.blocks.insert root ⟨fork, signed.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor fork ⟨r, .pending⟩ dependent = .ok a)
    -- Premise.
    (pulledOk : processJustificationAndFinalization config state = .ok pulled)
    -- Premise.
    (ptcDue : .glamsterdam ≤ fork → ∃ d, getPayloadAttestationDueMs config = .ok d)
    {tv av : Std.TreeMap Root (Array (Option Bool))}
    (votes : ({ store with
      blocks := store.blocks.insert root ⟨fork, signed.message⟩
      blockStates := store.blockStates.insert root ⟨fork, state⟩ } : Store preset
      ).recordBlockPtcVotes config checks signed root state = .ok { store with
        blocks := store.blocks.insert root ⟨fork, signed.message⟩
        blockStates := store.blockStates.insert root ⟨fork, state⟩
        payloadTimelinessVote := tv, payloadDataAvailabilityVote := av }) :
    -- Conclusion.
    ∃ after, store.addBlock config checks sources signed root = .ok after := by
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  let added : Store preset := { store with
    blocks := store.blocks.insert root ⟨fork, signed.message⟩
    blockStates := store.blockStates.insert root ⟨fork, state⟩
    payloadTimelinessVote := tv, payloadDataAvailabilityVote := av }
  have recordOk : ∃ timely pt, added.recordBlockTimeliness config fork root =
      .ok { added with
        blockTimeliness := added.blockTimeliness.insert root timely, ptcTimeliness := pt } := by
    have cur : added.getCurrentSlot config = .ok current := currentOk
    have own : added.block root = .ok ⟨fork, signed.message⟩ := by
      simp [Store.block, added, pure, Except.pure]
    have st : computeTimeAtSlotMs config added.genesisTimeMs current = .ok start := startOk
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨d, ptcOk⟩ := ptcDue gloas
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

/-- A held block was held at the start, or a run of the block handler added it. -/
private theorem exists_run {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- Premise.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    {v : ValidatorIndex} {n : ℕ} {r : Root} {b : ForkedBeaconBlock preset}
    -- Premise.
    (found : ((e.world n).state v).blocks[r]? = some b) :
    -- Conclusion.
    (e.start v).blocks[r]? = some b ∨
      -- Conclusion.
      ∃ i, i < n ∧ ∃ sb : SignedBeaconBlock preset fork, ⟨fork, sb.message⟩ = b ∧
        -- Conclusion.
        Nonempty (Store.AddBlockRun config checks sources sb r ((e.world i).state v)
          ((e.world (i + 1)).state v)) := by
  induction n with
  | zero => exact .inl found
  | succ n ih =>
    by_cases held : ((e.world n).state v).blocks[r]? = some b
    · rcases ih held with old | ⟨i, lt, rest⟩
      · exact .inl old
      · exact .inr ⟨i, Nat.lt_trans lt (Nat.lt_succ_self n), rest⟩
    have frames {s t : Store preset} (h : t.blocks = s.blocks)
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
    -- Premise.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {anchor : Store preset}
    -- Premise.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise.
    (start : ∀ w ∈ J, e.start w = anchor) {GST Δ last : ℕ}
    (absent : AnchorParentAbsent (e := e) last) :
    -- Conclusion.
    (BlocksAdmitted e GST Δ last ↔
      ∀ v ∈ J, ∀ u ∈ J, ∀ n k, (e.world k).time ≤ last → ∀ signedBlock blockRoot state,
        .block signedBlock ∈ (e.world n).view v →
        ((e.world n).state v).blocks[blockRoot]? = some ⟨fork, signedBlock.message⟩ →
        max (e.world n).time GST + Δ ≤ (e.world k).time →
        UpToDate config checks sources (e.world k).time ((e.world k).view u)
          ((e.world k).state u) →
        SszType.hashTreeRoot signedBlock.message = .ok blockRoot →
        ((e.world k).state u).validateOnBlock config checks sources signedBlock blockRoot =
          .ok state →
        ((e.world k).state u).blocks[blockRoot]? = none →
        ∃ epoch head, ((e.world k).state u).getCurrentStoreEpoch config = .ok epoch ∧
          ((e.world k).state u).getHead config (config.consensusForkAtEpoch epoch) = .ok head) ∨
      -- Conclusion.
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
    exact ⟨_, _, run.epochOk, run.headOk⟩
  cases held : ((e.world k).state u).blocks[root]? with
  | some b =>
    refine ⟨(e.world k).state u, ?_⟩
    simp [Store.onBlock, hash, Std.TreeMap.contains_eq_isSome_getElem?, held, bind, Except.bind,
      Except.mapError, pure, Except.pure]
  | none =>
  obtain ⟨epoch, head, epochOk, headOk⟩ :=
    heads v hv u hu n k le sb root state mem found late up hash valid held
  rcases exists_run e found with old | ⟨i, lt, sb', message, ⟨run⟩⟩
  · rw [start v hv, ← start u hu] at old
    have kept := e.blocks_of_le (Nat.zero_le k) (u := u) (show ((e.world 0).state u).blocks[root]? =
      _ from old)
    rw [kept] at held
    cases held
  have same : sb'.message = sb.message := by injection message
  have timeLe : (e.world n).time ≤ (e.world k).time := by omega
  have timeI : (e.world i).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_lt lt)
  have agreeIK := agree v hv u hu i k (by omega) le
  have reachV := fun j => e.reachable_of_start (start v hv ▸ Store.ReachableAt.anchor anchored) j
  have reachU := e.reachable_of_start (start u hu ▸ Store.ReachableAt.anchor anchored) k
  obtain ⟨⟨pf, pre⟩, preFound, -, -, preStep⟩ := Store.validateOnBlock_ok valid
  obtain ⟨⟨qf, own⟩, ownFound, ownStep⟩ := run.parentState
  obtain rfl : fork = pf := (reachU.fork_of_blockState preFound).symm
  obtain rfl : fork = qf := ((reachV i).fork_of_blockState ownFound).symm
  have parentStates : own = pre := e.blockStates_eq anchored (start v hv) (start u hu) agreeIK
    (same ▸ ownFound) preFound
  subst own
  have states : run.state = state := transition_eq same
    (stateTransition_of_stateTransitionAcross ownStep)
    (stateTransition_of_stateTransitionAcross preStep)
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
  have epochEq : epoch = computeEpochAtSlot preset current := by
    simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure] using
      epochOk.symm
  have runEpoch : run.epoch = computeEpochAtSlot preset earlier := by
    simpa [Store.getCurrentStoreEpoch, earlierOk, bind, Except.bind, pure, Except.pure] using
      run.epochOk.symm
  subst epochEq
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
        ∃ x, run.recorded.getShufflingDependentRoot fork root ep = .ok x := by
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
    have epEq : ep = run.epoch := by
      have clocks : Store.SameClock ((e.world i).state v) run.recorded := by
        have moved := recordedFrame.2.2.2
        rw [run.votedEq] at moved
        exact moved.1
      have : run.recorded.getCurrentStoreEpoch config =
          ((e.world i).state v).getCurrentStoreEpoch config := by
        simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot, clocks.1, clocks.2]
      rw [this, run.epochOk] at epOk
      exact (Except.ok.inj epOk).symm
    unfold Store.getShufflingDependentRoot at read
    simp only [bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨x, xOk, a, walk, -⟩ := read
    rw [epEq, runEpoch] at xOk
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
      ((e.world j).state w).blocks[anchorRoot]? = some ⟨fork, anchorBlock⟩ := by
    refine e.blocks_of_le (Nat.zero_le j) (show (e.start w).blocks[anchorRoot]? = _ from ?_)
    rw [start w hw, anchorBlocks]
    simp
  have lowerU := reachU.parentsBelow anchorSlot (absent u hu k le)
  have lowerV := (reachV (i + 1)).parentsBelow anchorSlot (absent v hv (i + 1) (by
    have : (e.world (i + 1)).time ≤ (e.world n).time := e.monotone_time lt
    omega))
  have parentKnown : ∃ p, ((e.world k).state u).blocks[sb.message.parentRoot]? = some p :=
    reachU.known_of_blockState preFound
  have notParent : ∀ (r : Root) (b : ForkedBeaconBlock preset),
      ((e.world k).state u).blocks[r]? = some b → b.parentRoot ≠ root := by
    intro r b bFound eq
    obtain ⟨b, rfl⟩ := reachU.block_of_fork bFound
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
  have walks : ∀ s : Store preset,
      s.blocks = ((e.world k).state u).blocks.insert root ⟨fork, sb.message⟩ →
      ∀ (r : Root) b, s.blocks[r]? = some b →
        ∃ a, s.getAncestor fork ⟨r, .pending⟩ dependent = .ok a := by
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
          rwa [ite_eq_right (show ¬ root = ForkedBeaconBlock.parentRoot ⟨fork, sb.message⟩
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
      ∃ pulled, processJustificationAndFinalization config state = .ok pulled := by
    have tip := run.pulledOk
    unfold Store.computePulledUpTip at tip
    simp only [bind_ok_iff, mapError_ok_iff] at tip
    obtain ⟨own, ownOk, pulled, pulledOk, -⟩ := tip
    have stored := Store.blockState_ok_iff.mp ownOk
    rw [Store.updateCheckpoints_blockStates, run.boosted_blockStates] at stored
    simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at stored
    rw [← states]
    exact ⟨pulled, (by simpa using stored) ▸ pulledOk⟩
  have ptcDue : .glamsterdam ≤ fork → ∃ d, getPayloadAttestationDueMs config = .ok d := by
    intro gloas
    have recorded := run.recordedOk
    unfold Store.recordBlockTimeliness at recorded
    simp only [gloas, ↓reduceIte, bind_ok_iff] at recorded
    obtain ⟨_, _, _, _, _, _, _, _, d, dOk, _⟩ := recorded
    exact ⟨d, mapError_ok_iff.mp dOk⟩
  have differ : root ≠ sb.message.parentRoot := by
    intro eq
    obtain ⟨q, qFound⟩ := parentKnown
    rw [← eq, held] at qFound
    cases qFound
  obtain ⟨tv, av, votes⟩ := recorded_votes same states differ
    (stateTransition_of_stateTransitionAcross preStep) (same ▸ ownFound) preFound reachU
    run.votedOk
  obtain ⟨after, added⟩ := addBlock_of_head valid currentOk
    (ck.1 ▸ slotStartOk) dueOk headOk dependentOk walks pulledOk ptcDue votes
  refine ⟨after, ?_⟩
  simp only [Store.onBlock, hash, bind, Except.bind, Except.mapError]
  rw [ite_eq_right (by simp [Std.TreeMap.contains_eq_isSome_getElem?, held])]
  exact added

section Heads

variable {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- An up-to-date store that accepts an attestation of its view holds the state of its target. -/
private theorem checkpointState_of_accepted {time : ℕ}
    -- Premise.
    {view : Set (Message preset fork)} {store after : Store preset}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (upToDate : UpToDate config checks sources time view store)
    -- Premise.
    (seen : .attestation attestation ∈ view)
    -- Premise.
    (accepted : store.onAttestation config checks attestation .wire = .ok after)
    (reads : ReadsAttestation config checks store attestation indexed) :
    -- Conclusion.
    ∃ state, store.checkpointState attestation.data.target = .ok state := by
  have fixed : after = store := upToDate.2 after (.attestation seen accepted)
  obtain ⟨withTarget, stored, result⟩ := Store.onAttestation_eq_of_reads accepted reads
  obtain ⟨withTarget', targetState, stored', found, -⟩ := reads
  rw [stored, Except.ok.injEq] at stored'
  subst stored'
  have same : store.checkpointStates = withTarget.checkpointStates := by
    rw [← fixed, result]
    rfl
  exact ⟨targetState, by simpa [Store.checkpointState, same] using found⟩

/- ## The viable nodes can be computed -/

/-- A monadic flat map succeeds when it succeeds on each element. -/
private theorem flatMapM_exists_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      flatMapM_exists_ok (xs := xs) fun y member => each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

section ViableNodes

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- Before Gloas, the voting source of a held block reads, at most the store's current epoch. -/
private theorem getVotingSource_le
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold fork := (reachable.ordered sound).2
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some ⟨fork, state⟩ →
        processJustificationAndFinalization config state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := Store.block_ok_iff.mpr found
  unfold Store.getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨same, anchorHeld⟩ |
      ⟨state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨_, atFork⟩ := reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents (atFork ▸ found)
    simp only [Store.forkedBlockState_ok_iff.mpr stateFound, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

/-- Before Gloas, the viability of a held leaf can be computed. -/
private theorem isViableLeaf_exists
    -- Premise.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- Premise.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- Premise.
    (room : epoch.toNat + 2 < 2 ^ 64) {node : ForkChoiceNode}
    -- Premise.
    {block : ForkedBeaconBlock preset} (found : store.blocks[node.root]? = some block)
    -- Premise.
    (finalOk : ∃ checkpoint,
      store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch = .ok checkpoint) :
    -- Conclusion.
    ∃ viable, store.isViableLeaf config fork node = .ok viable := by
  obtain ⟨source, sourceOk, sourceLe⟩ :=
    getVotingSource_le forward sound slots anchorSlot epochOk found
  obtain ⟨checkpoint, checkpointOk⟩ := finalOk
  have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
    have := UInt64.le_iff_toNat_le.mp sourceLe
    simp only [UInt64.reduceToNat]
    omega)
  unfold Store.isViableLeaf
  simp only [epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
  split <;> exact ⟨_, rfl⟩

/-- The viable nodes of a forward-reachable store can be computed. -/
private theorem getFilteredNodeTree_exists
    -- Premise.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Premise.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Premise.
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Premise.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- Conclusion.
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  have reachable := forward.reachable
  have lower := reachable.parentsBelow anchorSlot unknown
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have room : (computeEpochAtSlot preset current).toNat + 2 < 2 ^ 64 := by
    have := seeds
    omega
  have finalLe : store.finalizedCheckpoint.epoch ≤ computeEpochAtSlot preset current :=
    UInt64.le_trans (reachable.finalized_le_justified sound)
      (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1
  have anchorLe : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
    rcases UInt64.le_total store.finalizedCheckpoint.epoch (getCurrentEpoch anchorState) with
      le | le
    · exact UInt64.le_of_eq (reachable.finalized_eq_anchor_of_epoch_le le).1.symm
    · exact le
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have fits : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      have le := UInt64.le_iff_toNat_le.mp finalLe
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      have := current.toNat_lt
      calc _ ≤ (computeEpochAtSlot preset current).toNat * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ le
        _ < 2 ^ 64 := by rw [epochNat]; omega
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt fits⟩
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp anchorLe)
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have orphansLe : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ boundary := fun _ _ found orphan =>
    UInt64.le_trans (reachable.orphans_le anchorSlot found orphan anchorFound)
      aboveAnchor
  suffices held : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config fork node = .ok nodes by
    obtain ⟨block, found⟩ := justifiedHeld
    exact held _ block found
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ := Store.getNodeChildren_held lower found
  rw [Store.filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le (fork := fork) lower orphansLe
      (node := ⟨node.root, .pending⟩) found
    obtain ⟨viable, viableOk⟩ := isViableLeaf_exists forward sound slots
      anchorSlot epochOk room found ⟨ancestor.root, by
        simp [Store.getCheckpointBlock, boundaryOk, walk, Except.mapError, bind, Except.bind,
          pure, Except.pure]⟩
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held, above its parent, so it ranks lower and recurses.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config fork child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

end ViableNodes

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

/-- A collision by an earlier time is one by a later time. -/
private theorem collision_mono {a b : ℕ} (le : a ≤ b) (collision : HonestCollision (e := e) a) :
    HonestCollision (e := e) b := by
  obtain ⟨x, hx, y, hy, i, j, first, second, found⟩ := collision
  exact ⟨x, hx, y, hy, i, j, first.trans le, second.trans le, found⟩

/-- A store keeps the state of each checkpoint at every later event. -/
private theorem checkpointStates_of_le (w : ValidatorIndex) {n k : ℕ} (later : n ≤ k)
    {checkpoint : Checkpoint} {state : ForkedBeaconState preset}
    (found : ((e.world n).state w).checkpointStates[checkpoint]? = some state) :
    ((e.world k).state w).checkpointStates[checkpoint]? = some state := by
  induction k, later using Nat.le_induction with
  | base => exact found
  | succ k _ ih =>
    rcases e.state_succ k w with same | ⟨_, moved⟩
    · exact same ▸ ih
    · exact moved.checkpointStates_of_found ih

/-- A justified checkpoint no later than the anchor's is the anchor's, whose state stays held. -/
private theorem justifiedState_of_anchor {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) {w : ValidatorIndex} (honest : w ∈ J) (k : ℕ)
    (early : ((e.world k).state w).justifiedCheckpoint.epoch ≤ anchor.justifiedCheckpoint.epoch) :
    ∃ state, ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
      .ok ⟨fork, state⟩ := by
  have initial : (e.world 0).state w = anchor := by
    rw [e.world_zero]
    exact start w honest
  have same : ((e.world k).state w).justifiedCheckpoint = anchor.justifiedCheckpoint := by
    have advances := (e.checkpointsAdvance_of_le w (Nat.zero_le k)).1
    rw [initial] at advances
    rcases advances with same | later
    · exact same
    · exact absurd early (UInt64.not_le.mpr later)
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  obtain ⟨anchorRoot, hashed, states⟩ := getForkchoiceStore_checkpointStates anchored
  have held : anchor.checkpointStates[anchor.justifiedCheckpoint]? = some ⟨fork, anchorState⟩ := by
    rw [states, anchorRun.justifiedCheckpointOk, anchorRun.anchorRoot_eq hashed]
    simp
  refine ⟨anchorState, ?_⟩
  have kept := checkpointStates_of_le (e := e) w (Nat.zero_le k)
    (checkpoint := anchor.justifiedCheckpoint) (by rw [initial]; exact held)
  rw [same]
  simp [Store.checkpointState, kept, pure, Except.pure]

/-- An up-to-date honest store holds the state of its justified checkpoint, or evidence holds. -/
private theorem justifiedState_or_evidence {Δ : ℕ}
    -- Premise.
    {last : ℕ}
    -- Premise.
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (prompt : Prompt e last)
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
    (anchorCtx : AnchorCtx (e := e) anchor)
    (signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 last)
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    (absent : AnchorParentAbsent (e := e) last)
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Premise.
    (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last) :
    -- Conclusion.
    (∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
      (∀ t < (e.world k).time, BlocksAdmitted e 0 Δ t) →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∃ state, ((e.world k).state w).checkpointState
          ((e.world k).state w).justifiedCheckpoint =
        .ok ⟨fork, state⟩) ∨
    -- Conclusion.
    HonestCollision (e := e) last ∨
    -- Conclusion.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  classical
  by_cases some : ∃ u ∈ J, ∃ n, (e.world n).time ≤ last
  swap
  · push Not at some
    exact .inl fun w honest k inTime => absurd inTime (Nat.not_le.mpr (some w honest k))
  obtain ⟨u, uHonest, n₀, n₀Time⟩ := some
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases e.finalizedFamily_or_historical_evidence
      (keys := keys) anchored start sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal uHonest
      n₀Time with chain | evidence
  swap
  · exact .inr (.inr evidence)
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  have noCollision := e.not_honestCollision_of_agree agree
  have forward := fun w (hw : w ∈ J) j => e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j w hw
  have startLe : ∀ j, e.startTime ≤ (e.world j).time := fun j => by
    simpa [e.world_zero, World.initial] using e.monotone_time (Nat.zero_le j)
  left
  intro w hw k hk admitted upToDate
  by_cases early :
      ((e.world k).state w).justifiedCheckpoint.epoch ≤ anchor.justifiedCheckpoint.epoch
  · exact justifiedState_of_anchor (e := e) anchored start hw k early
  have later := UInt64.not_le.mp early
  obtain ⟨current, currentOk, -, -⟩ := (forward w hw k).slots_le_current slots
    (UInt64.le_of_eq anchorSlot)
  obtain ⟨v, hv, i, iLe, m, sent, data, member, target, before⟩ :=
    signed w hw k current (Nat.zero_le _) hk upToDate currentOk later
  obtain ⟨k', k'Lt, duty⟩ := e.exists_maySign_of_signed sent member hv
  obtain ⟨committeeIndex, assigned, deadline, -, -, honestData, -⟩ := duty
  have k'Le : (e.world k').time ≤ (e.world k).time :=
    (e.monotone_time (Nat.le_of_lt k'Lt)).trans iLe
  obtain ⟨n, attestation, indexed, vote, committees⟩ :=
    votes v hv data.slot committeeIndex _ assigned deadline (startLe k') (k'Le.trans hk)
  have genesisOf := e.genesisTimeMs_eq_of_honest start hv vote.genesis hw
  have deadlineCopy := deadline
  obtain ⟨slotTime, due, slotTimeOk, dueOk, -⟩ := deadlineCopy
  obtain ⟨nextOk, followingTime, followingTimeOk, followingLe⟩ :=
    Store.nextSlotStart_le_clock (genesisOf k) currentOk before
  rw [upToDate.1] at followingLe
  have dueLt := fits.due_lt_slot nextOk slotTimeOk followingTimeOk dueOk
  have beforeBoundary := fits.before_boundary nextOk slotTimeOk followingTimeOk deadline
  obtain ⟨dataSlot, dataEpoch, head, headBlock, -, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head anchored (UInt64.le_of_eq anchorSlot) start hv deadline dueOk dueLt
  have signedEpoch : data.target.epoch = computeEpochAtSlot preset data.slot := by
    obtain ⟨_, _, _, _, _, _, _, _, made⟩ := honestData
    exact target_epoch_eq_of_getAttestationData made
  obtain ⟨voteSent, voteSigned⟩ := vote.signed_sent anchored start hv
  have sameData : attestation.data = data :=
    e.data_eq_of_signed_of_target_epoch slots voteSent sent voteSigned member hv
      (dataEpoch.trans signedEpoch.symm)
  have targetEq : attestation.data.target = ((e.world k).state w).justifiedCheckpoint :=
    sameData ▸ target
  obtain ⟨⟨early, earlyTime, earlyLate, earlyCurrent⟩, boundary, boundaryTime, boundaryCurrent⟩ :=
    e.exists_duty_boundaries fits (prompt.of_le (followingLe.trans hk)) hw nextOk slotTimeOk
      followingTimeOk deadline (startLe k')
  obtain ⟨arrival, arrivalLe, arrivalTime, arrivalCurrent⟩ : ∃ arrival, arrival ≤ k ∧
      (e.world arrival).time = followingTime.toNat ∧
      UpToDate config checks sources (e.world arrival).time ((e.world arrival).view w)
        ((e.world arrival).state w) := by
    by_cases same : followingTime.toNat = (e.world k).time
    · exact ⟨k, le_refl _, same.symm, upToDate⟩
    · refine ⟨boundary, ?_, boundaryTime, boundaryCurrent⟩
      by_contra h
      have bad := e.monotone_time (Nat.le_of_lt (Nat.lt_of_not_ge h))
      dsimp at bad
      omega
  have arrivalBound : (e.world arrival).time ≤ last := by omega
  have nTime : (e.world n).time = (e.world k').time := vote.atTime
  have nBound : (e.world n).time ≤ last := by omega
  have late : (e.world n).time + Δ ≤ (e.world arrival).time := by
    obtain ⟨_, _, startOk', dueOk', timeEq⟩ := deadline
    rw [slotTimeOk, Except.ok.injEq] at startOk'
    rw [dueOk, Except.ok.injEq] at dueOk'
    subst startOk' dueOk'
    omega
  have arrivalSlot : ((e.world arrival).state w).getCurrentSlot config = .ok (data.slot + 1) :=
    e.getCurrentSlot_of_slot_start slots (genesisOf arrival) followingTimeOk arrivalTime
      arrivalCurrent
  have earlyLe : early ≤ arrival := by
    by_contra h
    have bad := e.monotone_time (Nat.le_of_lt (Nat.lt_of_not_ge h))
    dsimp at bad
    omega
  have earlyBound : (e.world early).time ≤ last := by omega
  have targetRead := vote.data_target anchored anchorSlot anchorBoundary start hv
    (roots v hv n nBound)
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, targetLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have reads : ∀ j ≤ k, ((e.world j).state w).finalizedCheckpoint.epoch ≤
      attestation.data.target.epoch ∧
      ((e.world n).state v).getCheckpointBlock fork attestation.data.beaconBlockRoot
        ((e.world j).state w).finalizedCheckpoint.epoch =
          .ok ((e.world j).state w).finalizedCheckpoint.root := by
    intro j jLe
    have chainRead := chain w hw j k jLe hk
    rw [← targetEq] at chainRead
    obtain ⟨finalBoundary, finalBlock, finalBoundaryOk, finalKnown, finalLe, -⟩ :=
      Store.isAncestor_of_getCheckpointBlock chainRead
    have aboveAnchor : anchorBlock.slot ≤ finalBoundary := UInt64.le_trans
      ((forward w hw k).reachable.anchorSlot_le (UInt64.le_of_eq anchorSlot) finalKnown) finalLe
    have voterRead := Store.getCheckpointBlock_of_same_blocks (forward v hv n).reachable
      (agree w hw v hv k n hk nBound) finalBoundaryOk aboveAnchor ⟨targetBlock, targetKnown⟩
      chainRead
    have finalLeTarget : ((e.world j).state w).finalizedCheckpoint.epoch ≤
        attestation.data.target.epoch := by
      rw [targetEq]
      exact UInt64.le_trans (e.checkpointsAdvance_of_le w jLe).2.epoch_le
        ((forward w hw k).reachable.finalized_le_justified sound)
    exact ⟨finalLeTarget, by rw [Store.getCheckpointBlock_trans targetRead finalLeTarget]
                             exact voterRead⟩
  obtain ⟨_, finalized, _, finalizedKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock
    (chain w hw early early (le_refl _) earlyBound)
  obtain ⟨earlyLeTarget, earlyRead⟩ := reads early (earlyLe.trans arrivalLe)
  have admittedEarly : BlocksAdmitted e 0 Δ (e.world early).time := admitted _ (by omega)
  rcases e.blocks_of_partiallySynchronous sync admittedEarly anchored hv hw (start v hv)
      (start w hw) (by simp only [Nat.max_zero]; omega) (Nat.le_refl _) earlyCurrent
      ⟨finalized, finalizedKnown⟩ (dataRoot ▸ headKnown) earlyRead with
    ⟨votedEarly, transport⟩ | collision
  swap
  · exact absurd (collision_mono earlyBound collision) noCollision
  have votedKnown := e.blocks_of_le earlyLe votedEarly
  have finalLeTarget := (reads arrival arrivalLe).1
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (forward w hw arrival).reachable
    (agree v hv w hw n arrival nBound arrivalBound) targetBoundaryOk
    (UInt64.le_trans ((forward v hv n).reachable.anchorSlot_le (UInt64.le_of_eq anchorSlot)
      targetKnown) targetLe) ⟨_, votedKnown⟩ targetRead
  have payload : ∀ gloas : .glamsterdam ≤ fork,
      ((e.world arrival).state w).validatePayloadVote attestation headBlock = .ok () := by
    intro gloas
    rcases vote.validatePayloadVote_or_collision sync gloas anchored
        hv hw (start v hv) (start w hw) (by rw [← nTime]; exact late) arrivalBound
        (fun _ _ mem accepted => arrivalCurrent.2 _ (.envelope mem accepted) ▸
          Store.onExecutionPayloadEnvelope_verified accepted) votedKnown with checked | collision
    · exact checked
    · exact absurd collision noCollision
  rcases vote.accepted_at_next_slot_of_payloadVote anchored start hv hw committees dataSlot
      nextOk arrivalSlot arrivalBound nBound votedKnown notFuture payload
      receiverRead with
    ⟨⟨after, accepted⟩, reads⟩ | collision
  swap
  · exact absurd collision noCollision
  have seen := e.mem_view_of_send sync vote.sends hv hw (k := arrival) (by simpa using late)
  obtain ⟨state, stateOk⟩ := checkpointState_of_accepted arrivalCurrent seen accepted reads
  have kept := checkpointStates_of_le (e := e) w arrivalLe
    (EthLib.Consensus.Store.checkpointState_ok_iff.mp stateOk)
  rw [targetEq] at kept
  obtain ⟨state, rfl⟩ := (forward w hw k).reachable.checkpointState_of_fork
    (fun next scheduled => ((forward w hw k).justified_epoch_lt_of_held sound
      fun root held found => heldEarly w hw k hk next scheduled root held found).1) kept
  exact ⟨state, EthLib.Consensus.Store.checkpointState_ok_iff.mpr kept⟩

/-- An honest store that holds its justified state computes its viable nodes. -/
private theorem filteredTree_of_justifiedState {anchor : Store preset}
    -- Premise.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Premise.
    (start : ∀ w ∈ J, e.start w = anchor)
    (sound : Invariant anchorState)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Premise.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Premise.
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Premise.
    {w : ValidatorIndex} (hw : w ∈ J) (k : ℕ)
    -- Premise.
    (unknown : ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    {state : BeaconState preset fork}
    -- Premise.
    (stateOk : ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint =
      .ok ⟨fork, state⟩) :
    -- Conclusion.
    Store.ForwardReachable config anchorState anchorBlock ((e.world k).state w) ∧
      -- Conclusion.
      ∃ nodes, ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes := by
  have reached := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) k w hw
  have forward := reached.forwardReachable
  obtain ⟨base, -, baseFound, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
  exact ⟨forward, getFilteredNodeTree_exists forward sound slots anchorSlot anchorBoundary unknown
    seeds history (forward.reachable.known_of_blockState baseFound)⟩

/-- A held block reads the store's finalized checkpoint when it comes from the block's state. -/
private theorem finalized_read_of_held {store : Store preset}
    -- The handlers build the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The root of the anchor state is not zero.
    (nonzero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- A root and a state.
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` as the state of the block at `root`.
    (held : store.blockStates[root]? = some ⟨fork, state⟩)
    -- After the anchor's epoch, the store's finalized checkpoint is that of `state`.
    (own : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch →
      store.finalizedCheckpoint = state.finalizedCheckpoint ∨
        -- Or it is the one of `state` after the justification and finalization step.
        ∃ pulled, processJustificationAndFinalization config state = .ok pulled ∧
          store.finalizedCheckpoint = pulled.finalizedCheckpoint) :
    -- The chain of `root` holds the store's finalized checkpoint.
    store.getCheckpointBlock fork root store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root := by
  by_cases later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch
  · have member : store.finalizedCheckpoint ∈ [state.currentJustifiedCheckpoint,
          state.previousJustifiedCheckpoint, state.finalizedCheckpoint] ∨
        ∃ pulled, processJustificationAndFinalization config state = .ok pulled ∧
          store.finalizedCheckpoint ∈ [pulled.currentJustifiedCheckpoint,
            pulled.previousJustifiedCheckpoint, pulled.finalizedCheckpoint] := by
      rcases own later with same | ⟨pulled, ok, same⟩
      · exact .inl (by simp [same])
      · exact .inr ⟨pulled, ok, by simp [same]⟩
    rcases reachable.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
      window held member later with ⟨read, -⟩ | zero
    · exact read
    · exact absurd zero nonzero
  · obtain ⟨epochEq, hashed⟩ := reachable.finalized_eq_anchor_of_epoch_le (UInt64.not_lt.mp later)
    obtain ⟨block, found⟩ := reachable.known_of_blockState held
    rw [epochEq]
    exact reachable.getCheckpointBlock_anchor anchorSlot boundary unknown found hashed

/-- Each held block reads, on its own chain, a finalized checkpoint its store held earlier. -/
private theorem heldFinalized_read {anchor : Store preset}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of block roots covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The root of the anchor state is not zero.
    (nonzero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The store of `w` starts at the anchor store.
    {w : ValidatorIndex} (start : e.start w = anchor)
    -- At each event, the handlers build that store from the anchor.
    (reachable : ∀ i, Store.ReachableAt config anchorState anchorBlock
      ((e.world i).state w)) (n : ℕ)
    -- Up to event `n`, the store does not hold the parent of the anchor block.
    (unknown : ∀ k ≤ n, ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- A root and a state.
    {root : Root} {state : BeaconState preset fork}
    -- At event `n`, the store holds `state` as the state of the block at `root`.
    (held : ((e.world n).state w).blockStates[root]? = some ⟨fork, state⟩) :
    -- At some event `i` up to `n`, the chain of `root` holds the store's finalized checkpoint.
    ∃ i ≤ n, ((e.world i).state w).getCheckpointBlock fork root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root ∧
      -- That checkpoint is at the finalized epoch of `state` or later.
      state.finalizedCheckpoint.epoch ≤ ((e.world i).state w).finalizedCheckpoint.epoch := by
  induction n generalizing root state with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_, ((reachable 0).ordered_finalized sound).2 held⟩
    -- The anchor store's finalized checkpoint is at the anchor's epoch.
    refine finalized_read_of_held (reachable 0) sound anchorSlot boundary (unknown 0 le_rfl)
      positive window nonzero held fun later => absurd later ?_
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    rw [e.world_zero]
    change ¬ getCurrentEpoch anchorState < (e.start w).finalizedCheckpoint.epoch
    rw [start, anchorRun.finalizedCheckpointOk]
    exact UInt64.lt_irrefl _
  | succ n ih =>
    by_cases old : ((e.world n).state w).blockStates[root]? = some ⟨fork, state⟩
    · obtain ⟨i, le, rest⟩ := ih (fun k le => unknown k (Nat.le_succ_of_le le)) old
      exact ⟨i, Nat.le_succ_of_le le, rest⟩
    refine ⟨n + 1, Nat.le_refl _, ?_, ((reachable (n + 1)).ordered_finalized sound).2 held⟩
    have reached := reachable (n + 1)
    have keep {s t : Store preset} (states : t.blockStates = s.blockStates)
        (before : s = (e.world n).state w) (after : t = (e.world (n + 1)).state w) : False := by
      subst s t
      exact old (states ▸ held)
    rcases e.state_succ n w with same | ⟨_, moved⟩
    · exact absurd (same ▸ held) old
    cases moved with
    | tick _ _ a => exact (keep (Store.onTick_frame a).2.2.2 rfl rfl).elim
    | blockAttestation _ _ _ _ a => exact (keep (Store.onAttestation_frame a).2.2.1 rfl rfl).elim
    | blockAttesterSlashing _ _ _ _ a =>
      exact (keep (Store.onAttesterSlashing_frame a).2.2.1 rfl rfl).elim
    | attestation _ a => exact (keep (Store.onAttestation_frame a).2.2.1 rfl rfl).elim
    | attesterSlashing _ a => exact (keep (Store.onAttesterSlashing_frame a).2.2.1 rfl rfl).elim
    | payloadAttestation _ a =>
      exact (keep (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame.2.2 rfl rfl).elim
    | envelope _ a => exact (keep (Store.onExecutionPayloadEnvelope_frame a).2.2 rfl rfl).elim
    | @block signed _ added =>
      have original := added
      rcases Store.onBlock_pulledUp added with same | ⟨blockRoot, inserted, pulled, base, now,
          hashed, fresh, blocks, states, run, -, -, baseFinalized, -, moved⟩
      · exact absurd (same ▸ held) old
      have heldAt := held
      rw [states, Std.TreeMap.getElem?_insert] at heldAt
      split at heldAt
      · rename_i same
        cases heldAt
        obtain rfl : blockRoot = root := Std.LawfulEqCmp.eq_of_compare same
        -- The new finalized checkpoint is the old one, the state's, or its pull-up's.
        have adopted : ((e.world (n + 1)).state w).finalizedCheckpoint = base.finalizedCheckpoint ∨
            ((e.world (n + 1)).state w).finalizedCheckpoint = pulled.finalizedCheckpoint := by
          rcases moved with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq]
          · exact (Store.updateCheckpoints_finalizedCheckpoint _ _ _).imp_left
              (·.trans (by simp))
          · exact .inl (by simp)
        have own := finalized_read_of_held reached sound anchorSlot boundary
          (unknown (n + 1) le_rfl) positive window nonzero held
        rcases adopted with eq | eq
        · rcases baseFinalized with kept | eq'
          · rw [eq, kept]
            obtain ⟨-, ⟨finalizedSlot, startOk, lt⟩, parentRead⟩ :=
              Store.onBlock_checks hashed fresh original
            rcases Store.onBlock_same_or_insert original with same | ⟨-, -, -, -, pre, -, preFound,
                -, -⟩
            · exact absurd (same ▸ held) old
            obtain ⟨parent, parentKnown⟩ := (reachable n).known_of_blockState preFound
            have grows := fun {r : Root} {b : ForkedBeaconBlock preset}
                (f : ((e.world n).state w).blocks[r]? = some b) =>
              Store.onBlock_blocks_of_found added f
            have found :
                ((e.world (n + 1)).state w).blocks[blockRoot]? = some ⟨fork, signed.message⟩ := by
              rw [blocks]
              simp
            have parentFound := grows parentKnown
            have parentLower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
              (unknown (n + 1) le_rfl) _ _ _ found parentFound
            have unfoldRead : ∀ r, ((e.world (n + 1)).state w).getCheckpointBlock fork r
                ((e.world n).state w).finalizedCheckpoint.epoch =
                  (·.root) <$> ((e.world (n + 1)).state w).getAncestor fork ⟨r, .pending⟩
                    finalizedSlot := by
              intro r
              simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
              rfl
            rw [unfoldRead, Store.getAncestor_step found (UInt64.not_le.mpr lt) parentFound
              parentLower, Store.getAncestor_root _ .pending, ← unfoldRead]
            exact Store.getCheckpointBlock_of_blocks grows parentRead
          · exact own fun _ => .inl (eq.trans eq')
        · exact own fun _ => .inr ⟨pulled, run, eq⟩
      · exact absurd heldAt old

/-- Each honest store's justified state registers the active equivocators of its held blocks. -/
private def HonestActiveEquivocatorsRegistered (last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k (state : BeaconState preset fork), (e.world k).time ≤ last →
    ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok ⟨fork, state⟩ →
    ActiveEquivocatorsRegistered ((e.world k).state w) state

/-- Honest justified states register the equivocators active in held blocks, or evidence holds. -/
private theorem activeEquivocatorsRegistered_or_evidence {anchor : Store preset}
    -- Honest stores start at the anchor, whose block is at the state's slot, the first of an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Up to `last`, honest stores have current epochs within the horizon.
    {horizon : Epoch} {last : ℕ} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run reaches the anchor state from `g`.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Premise.
    (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- Up to `last`, each held honest state is before the next configured fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Each run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Eligible held terminal states have more than three halves of an increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last) :
    -- Up to `last`, honest justified states register the active equivocators of held blocks.
    HonestActiveEquivocatorsRegistered (e := e) last ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  -- With no honest event in time, every store claim is vacuous.
  by_cases some : ∃ u ∈ J, ∃ n, (e.world n).time ≤ last
  swap
  · push Not at some
    exact .inl fun w honest k _ inTime => absurd inTime (Nat.not_le.mpr (some w honest k))
  obtain ⟨u, uHonest, n₀, n₀Time⟩ := some
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  -- Each justified checkpoint reads every earlier finalized checkpoint of its store.
  rcases e.finalizedFamily_or_historical_evidence
      (keys := keys) anchored start sound anchorSlot anchorBoundary
      slots bounded roots absent parameters genesis pre heldEarly enough terminal uHonest
      n₀Time with chain | evidence
  swap
  · exact .inr evidence
  left
  intro w hw k state time stateOk root block held blockFound heldFound index _ validator
    registered active
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := parameters.slots
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have forward := e.forwardReachableWith
    (fun v hv => (start v hv) ▸ Store.ForwardReachableWith.anchor anchored) k w hw
  have nonzero : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠
      .ok (Vector.replicate 32 0) := by
    rw [forward.reachable.anchorState_root]
    exact fun same => e.anchor_stateRoot_nonzero anchored start roots uHonest n₀Time
      (Except.ok.inj same)
  -- The held block reads a finalized checkpoint of an earlier store, at or past its finality.
  obtain ⟨j, jLe, read, finalLe⟩ := heldFinalized_read (e := e) anchored sound anchorSlot
    anchorBoundary positive window nonzero (start w hw)
    (fun i => e.reachable (fun v hv => (start v hv) ▸ Store.ReachableAt.anchor anchored) i w hw) k
    (fun j le => absent w hw j ((e.monotone_time le).trans time)) heldFound
  have sourceWalk := Store.getCheckpointBlock_of_blocks
    (fun found => e.blocks_of_le jLe found) read
  -- The justified checkpoint reads the same checkpoint.
  have walk := chain w hw j k jLe time
  obtain ⟨base, target, baseFound, targetOk, advanced⟩ := e.checkpointStates_fixedChecks anchored
    start hw (Store.checkpointState_ok_iff.mp stateOk)
  obtain ⟨justifiedBlock, justifiedFound⟩ := forward.reachable.known_of_blockState baseFound
  obtain ⟨startSlot, -, startOk, -, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  have epochLe : ((e.world j).state w).finalizedCheckpoint.epoch ≤
      ((e.world k).state w).justifiedCheckpoint.epoch :=
    UInt64.le_trans (e.checkpointsAdvance_of_le w jLe).2.epoch_le
      (forward.reachable.finalized_le_justified sound)
  have bound : startSlot ≤ max justifiedBlock.slot target := by
    have one := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp targetOk).2
    have le := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (UInt64.le_iff_toNat_le.mp epochLe)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    omega
  exact forward.registered_of_shared_checkpoint (UInt64.le_of_eq anchorSlot) sound
    (UInt64.lt_iff_toNat_lt.mpr positive) walk justifiedFound startOk bound baseFound advanced
    sourceWalk blockFound heldFound finalLe registered active

/-- From Gloas on, honest stores have heads and accept delayed blocks, with neither as a premise. -/
private theorem heads_exist {Δ last : ℕ}
    -- The fork is Gloas or later, and it is the scheduled fork at each honest epoch up to `last`.
    (gloas : .glamsterdam ≤ fork)
    -- Premise.
    (current : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ last →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
        config.consensusForkAtEpoch epoch = fork)
    -- Messages arrive within `Δ`, and a vote sent at its deadline arrives in its slot.
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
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
    -- From PQ, no two keys that the run to the anchor deposited collide.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Fork-choice scores, reorg thresholds and committee windows fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    (fit : config.CommitteeWindowsFit preset)
    -- The registry of the anchor leaves room for the deposits up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Up to `last`, sets of validators in honest justified states weigh at most `2 * 10^17` Gwei.
    (supply : CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) last) :
    -- Up to `last`, up-to-date honest stores have heads, and validated delayed blocks are admitted.
    (HonestHeadsExist (e := e) 0 last ∧ BlocksAdmitted e 0 Δ last) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  have noKeys : ¬ LegacyKeyCollision pre.legacyKeys := by
    by_cases pq : .pq ≤ fork
    · exact keys pq
    · exact pre.not_legacyKeyCollision_of_lt_pq (Nat.lt_of_not_le pq)
  rcases activeEquivocatorsRegistered_or_evidence (e := e) (keys := noKeys) anchorCtx slots
      bounded roots absent parameters genesis pre heldEarly enough terminal with
    registered | evidence
  swap
  · exact .inr (.inr evidence)
  rcases justifiedState_or_evidence (e := e) (keys := noKeys) sync slots fits prompt votes anchorCtx
      signed roots absent bounded parameters genesis pre heldEarly
      enough terminal with states | alternative
  swap
  · exact .inr alternative
  by_cases collision : HonestCollision (e := e) last
  · exact .inr (.inl collision)
  left
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have registries := e.honestRegistries_of_room slots gloas anchored start
    (UInt64.le_of_eq anchorSlot) sound bounded room
  have history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    have := parameters.lookahead
    omega
  -- Heads up to a time give the admission of blocks up to that time.
  have admitTo : ∀ t ≤ last, (∀ w ∈ J, ∀ k, (e.world k).time ≤ t →
      UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
      ∃ hd, ((e.world k).state w).getHead config fork = .ok hd) → BlocksAdmitted e 0 Δ t := by
    intro t le heads
    rcases admitted_iff (e := e) (GST := 0) (Δ := Δ) anchored (UInt64.le_of_eq anchorSlot)
      start (last := t) (fun w hw k inTime => absent w hw k (inTime.trans le)) with same | bad
    swap
    · exact absurd (collision_mono le bad) collision
    refine same.mpr fun v _ u hu n k inTime sb root st _ _ _ upToDate _ valid _ => ?_
    obtain ⟨hd, hdOk⟩ := heads u hu k inTime upToDate
    obtain ⟨⟨slot, slotOk, -⟩, -, -⟩ := Store.validateOnBlock_checks valid
    have epochOk : ((e.world k).state u).getCurrentStoreEpoch config =
        .ok (computeEpochAtSlot preset slot) := by
      simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, hd, epochOk, by rw [current u hu k _ (inTime.trans le) epochOk]; exact hdOk⟩
  -- By induction on time, each up-to-date store has a head.
  have heads : ∀ t ≤ last, ∀ w ∈ J, ∀ k, (e.world k).time = t →
      UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
      ∃ hd, ((e.world k).state w).getHead config fork = .ok hd := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro le w hw k atTime upToDate
    have inTime : (e.world k).time ≤ last := atTime ▸ le
    obtain ⟨state, stateOk⟩ := states w hw k inTime (fun s less => admitTo s (by omega)
      fun w' hw' k' inside => ih _ (by omega) (by omega) w' hw' k' rfl) upToDate
    obtain ⟨forward, nodes, tree⟩ := filteredTree_of_justifiedState (e := e) anchored start sound
      slots (UInt64.le_of_eq anchorSlot) anchorBoundary fit.seeds history hw k
      (absent w hw k inTime)
      stateOk
    obtain ⟨heldRoom, within⟩ := registries w hw k inTime
    exact Store.getHead_exists_of_gloas gloas forward (UInt64.le_of_eq anchorSlot)
      (absent w hw k inTime) fit scoreFits weights tree stateOk (within state stateOk) heldRoom
      (supply w hw k state inTime stateOk) (registered w hw k state inTime stateOk)
  exact ⟨fun w hw k _ inTime upToDate => heads _ inTime w hw k rfl upToDate,
    admitTo last (Nat.le_refl _) fun w hw k inTime => heads _ inTime w hw k rfl⟩


end Heads

end Part1

section Part2

section Weights

open EthLib.Consensus.Models EthLib.Consensus.Models.ForkChoice

variable {ν β : Type*} [DecidableEq ν] [DecidableEq β] {T : BlockTree β}

omit [DecidableEq ν] [DecidableEq β] in
/-- Votes for a block that outweigh the opposing votes and any boost beat every sibling. -/
private theorem sibling_lt_of_support {V : Finset ν} {w : ν → ℕ} {G : View ν β T}
    {p b c d : β} (boosted : Option β) {score : ℕ}
    (cChild : T.IsChild c p) (dChild : T.IsChild d p) (toward : T.Ancestor c b) (other : d ≠ c)
    (light : Models.stake w (conflicting T V G.latest b) + score < weight V w G b) :
    weight V.insertNone (boostStake w score) (G.withBoost boosted) d <
        weight V.insertNone (boostStake w score) (G.withBoost boosted) c ∧
      0 < weight V.insertNone (boostStake w score) (G.withBoost boosted) c := by
  rw [weight_withBoost, weight_withBoost]
  have towards : weight V w G b ≤ weight V w G c := weight_mono toward
  have sibling : weight V w G d ≤ Models.stake w (conflicting T V G.latest b) := by
    classical
    refine stake_mono fun v hv => ?_
    simp only [supporters, conflicting, Finset.mem_filter] at hv ⊢
    obtain ⟨hv, m, hm, hm'⟩ := hv
    exact ⟨hv, m, hm, fun hmb => cChild.disjoint dChild other.symm toward (hm'.trans hmb),
      fun hbm => cChild.disjoint dChild other.symm (toward.trans hbm) hm'⟩
  constructor <;> split_ifs <;> omega

end Weights

variable {preset : Preset} {fork : Fork} {config : Config}

/-- From Gloas, counted votes that outweigh the opposing votes and the boost keep the head. -/
private theorem isAncestor_getHead_of_support {store : Store preset} (lower : store.ParentsBelow)
    -- Premise.
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- Premise.
    {root : Root} (gloas : .glamsterdam ≤ fork) (indexable : state.RegistryIndexable)
    -- Premise.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- Premise.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- Premise.
    (viable : (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes)
    -- Premise.
    {block : ForkedBeaconBlock preset} (known : store.blocks[root]? = some block)
    -- Premise.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise.
    (early : block.slot < current) (S : Finset ValidatorIndex)
    -- Premise.
    (counted : ∀ v ∈ S, v ∈ store.supportersOf fork state ⟨root, .pending⟩)
    -- Premise.
    (light : store.stakeAgainstNode fork lower state root + store.boostScoreOfGloas config fork <
      Models.stake (fun v => balanceAt state v.toNat) S)
    -- Premise.
    (found : store.getHead config fork = .ok head) :
    -- Conclusion.
    store.isAncestor fork head ⟨root, .pending⟩ = .ok true := by
  classical
  have support : Models.stake (fun v => balanceAt state v.toNat) S ≤
      Models.ForkChoice.weight (Store.voters state) (balanceAt state)
        (Store.nodeView lower fork nodes) (⟨root, .pending⟩ : ForkChoiceNode).toModel := by
    have image : Models.stake (fun v => balanceAt state v.toNat) S =
        Models.stake (balanceAt state) (S.image UInt64.toNat) := by
      unfold Models.stake
      rw [Finset.sum_image fun a _ b _ eq => UInt64.toNat_inj.mp eq]
    rw [image]
    refine Models.stake_mono fun i member => ?_
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    have supports := counted v inS
    obtain ⟨message, supportedNode, latest, honest, supportedOk, descends⟩ :=
      store.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf supports)
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at supports
    obtain ⟨entry, ⟨inside, -⟩, same⟩ := supports
    obtain ⟨validator, foundV, active, slashed⟩ :=
      (mem_unslashedActiveBalances_iff indexable).mp
        (List.mem_map.mpr ⟨entry, inside, same⟩)
    refine Finset.mem_filter.mpr ⟨?_, supportedNode.toModel, ?_,
      (Store.isAncestor_iff_of_gloas (lower := lower) gloas known descends).mp rfl⟩
    · simp only [Store.voters, Finset.mem_filter, Finset.mem_range]
      exact ⟨(Array.getElem?_eq_some_iff.mp foundV).1, by
        simp [Store.counts, foundV, active, slashed]⟩
    · have same : v.toNat.toUInt64 = v := UInt64.ofNat_toNat
      show store.latestNode fork v.toNat.toUInt64 = _
      rw [same]
      simpa [Store.latestNode, latest, supportedOk, Except.toOption] using honest
  have closed := Store.filterNodeTree_closed (T := Store.nodeTree lower fork) (·.toModel) tree
    fun _ _ _ ok _ mem => Store.isChild_of_mem_getNodeChildren gloas ok mem
  have noDecision : ∀ n ∈ nodes, (Store.nodeTree lower fork).Ancestor n.toModel
      (⟨root, .pending⟩ : ForkChoiceNode).toModel →
      store.isPreviousSlotPayloadDecision config n = .ok false := by
    intro n nIn above
    obtain ⟨-, ⟨nBlock, nFound⟩, -⟩ := Store.filterNodeTree_mem tree n nIn
    have heights := above.height_le
    rw [Store.nodeTree_height, Store.nodeTree_height] at heights
    simp only [Store.blockTree_height_of nFound, Store.blockTree_height_of known,
      ↓reduceIte] at heights
    have slotLt := UInt64.lt_iff_toNat_lt.mp early
    have bound := current.toNat_lt
    have fits : nBlock.slot.toNat + 1 < 2 ^ 64 := by split at heights <;> omega
    obtain ⟨next, add⟩ : ∃ next, addChecked nBlock.slot 1 = .ok next :=
      ⟨_, addChecked_of_lt (by simpa using fits)⟩
    have nextEq := (addChecked_ok_iff.mp add).2
    by_cases pending : n.payloadStatus = .pending
    · simp [Store.isPreviousSlotPayloadDecision, Store.block_ok_iff.mpr nFound, add, pending,
        currentOk, bind, Except.bind, pure, Except.pure, Except.mapError]
    · simp only [pending, ↓reduceIte] at heights
      have notCurrent : next ≠ current := by
        intro eq
        subst eq
        simp only [UInt64.toNat_one] at nextEq
        omega
      simp [Store.isPreviousSlotPayloadDecision, Store.block_ok_iff.mpr nFound, add, currentOk,
        notCurrent, bind, Except.bind, pure, Except.pure, Except.mapError]
  have notEmpty : ¬ (.glamsterdam ≤ fork ∧ nodes.isEmpty = true) :=
    fun ⟨_, empty⟩ => List.ne_nil_of_mem viable (List.isEmpty_iff.mp empty)
  have headFrom := found
  simp only [Store.getHead, tree, notEmpty, ↓reduceIte, bind, Except.bind] at headFrom
  exact Store.isAncestor_getHeadFrom_of_sibling_bound
    (start := ⟨store.justifiedCheckpoint.root, .pending⟩) lower gloas tree stateOk viable
    (.refl _) (closed _ viable).1 (fun n nIn _ above => noDecision n nIn above)
    (fun _ _ _ _ _ _ _ cChild dChild toward other =>
      (sibling_lt_of_support (V := Store.voters state) (w := balanceAt state)
        (G := Store.nodeView lower fork nodes) (store.boostedNode config fork) cChild dChild
        toward other (Nat.lt_of_lt_of_le light support)).imp_left fun beats _ => beats)
    headFrom

end Part2

section Part3

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The latest vote of an honest validator counts for a block that its heads descend from.

Only the heads at the attestation deadlines of its own votes are read. -/
private theorem counted_of_latest {anchor : Store preset}
    -- Premise.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Premise.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ} {v w : ValidatorIndex} (honest : v ∈ J)
    -- Premise.
    (receiver : w ∈ J) {k : ℕ} {message : LatestMessage fork}
    -- Premise.
    (latest : ((e.world k).state w).latestMessages[v]? = some ⟨fork, message⟩)
    -- Premise.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Premise.
    (bounded : (e.world k).time ≤ last) {due : UInt64}
    -- Premise.
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    {slot : Slot}
    -- Premise.
    (fresh : ∀ (attestation : Attestation preset fork) (signedIn : Message preset fork),
      message = LatestMessage.ofAttestation attestation → signedIn ∈ (e.world k).view w →
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock signedIn →
      slot ≤ attestation.data.slot) {root : Root}
    -- Premise.
    (safe : ∀ s, slot ≤ s → ∀ n head,
      IsAttestationDeadline fork config genesisTimeMs s (e.world n).time →
      (e.world n).time < (e.world k).time →
      UpToDate config checks sources (e.world n).time ((e.world n).view v)
        ((e.world n).state v) →
      ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head ⟨root, .pending⟩ = .ok true)
    {rootBlock : ForkedBeaconBlock preset}
    -- Premise.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- Premise.
    (aboveAnchor : anchorBlock.slot ≤ rootBlock.slot) {state : BeaconState preset fork}
    -- Premise.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- Premise.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right) :
    -- Conclusion.
    v ∈ ((e.world k).state w).supportersOf fork state ⟨root, .pending⟩ := by
  obtain ⟨attestation, m, seen, originEq, signed, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver latest
  obtain rfl : message = LatestMessage.ofAttestation attestation :=
    eq_of_heq (Forked.mk.inj originEq).2
  obtain ⟨n, earlier, duty⟩ :=
    e.exists_maySign_of_signed (e.view_subset_sent k w seen) signed honest
  obtain ⟨committee, _, deadline, genesis, current, honestData, _⟩ := duty
  obtain ⟨startTime, due', startOk, dueOk', timeEq⟩ := deadline
  have dueEq := Except.ok.inj (dueOk'.symm.trans dueOk)
  subst due'
  obtain ⟨head, block, headState, headState', headOk, _, _, _, made⟩ := honestData
  have before : (e.world n).time < (e.world k).time := by
    apply lt_of_le_of_ne (e.monotone_time earlier.le)
    intro sameTime
    have genesisEq := e.genesisTimeMs_eq_of_honest start honest genesis receiver k
    have sameClock : ((e.world k).state w).timeMs = ((e.world n).state v).timeMs :=
      UInt64.toNat_inj.mp (upToDate.1.trans (sameTime.symm.trans current.1.symm))
    have slotOk : ((e.world k).state w).getCurrentSlot config =
        .ok attestation.data.slot := by
      unfold Store.getCurrentSlot
      rw [genesisEq, sameClock]
      exact mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
        (current.1.trans timeEq) inSlot)
    obtain ⟨slot, slotOk', past⟩ := origin.past
    have eq := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst slot
    exact UInt64.lt_irrefl _ past
  obtain ⟨_, _, _, dataRoot, _, _⟩ := getAttestationData_eq_ok_iff.mp made
  -- The honest signer then chose its head inside the safe interval.
  have supported := safe _ (fresh attestation m rfl seen signed) n head
    ⟨startTime, due, startOk, dueOk, timeEq⟩ before current headOk
  obtain ⟨sourceBlock, sourceKnown⟩ :
      ∃ b, ((e.world n).state v).blocks[root]? = some b := by
    unfold Store.isAncestor at supported
    simp only [bind_ok_iff] at supported
    obtain ⟨b, found, _⟩ := supported
    exact ⟨b, Store.block_ok_iff.mp found⟩
  have sameBlock := agree v honest w receiver n k
    ((e.monotone_time earlier.le).trans bounded) bounded root sourceBlock rootBlock sourceKnown
    known
  subst sourceBlock
  have reached := e.reachable
    (fun u hu => (start u hu) ▸ Store.ReachableAt.anchor anchored) k w receiver
  obtain ⟨tip, tipKnown, _⟩ := origin.voted
  have descends := Store.isAncestor_of_same_blocks reached
    (agree v honest w receiver n k ((e.monotone_time earlier.le).trans bounded) bounded)
    sourceKnown aboveAnchor ⟨tip, dataRoot ▸ tipKnown⟩ supported
  -- The voter's head is the voted block; from Gloas only its root counts toward a pending node.
  have votedDescends : ((e.world k).state w).isAncestor fork
      ⟨attestation.data.beaconBlockRoot, .pending⟩ ⟨root, .pending⟩ = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · rw [Store.isAncestor_head_pending gloas] at descends
      simpa [dataRoot] using descends
    · have pending := Store.getHead_pending (Nat.lt_of_not_le gloas) headOk
      have headEq : head = ⟨attestation.data.beaconBlockRoot, .pending⟩ := by
        cases head
        simp_all
      rwa [headEq] at descends
  obtain ⟨supported, supportedOk⟩ := Store.getSupportedNode_exists (fork := fork)
    (message := ⟨fork, LatestMessage.ofAttestation attestation⟩) tipKnown
  have check : ((e.world k).state w).voteCountsFor fork ⟨root, .pending⟩ v = true := by
    apply Store.voteCountsFor_of_check _ latest (by simpa using counted)
    simp only [supportedOk, bind, Except.bind]
    rw [Store.isAncestor_getSupportedNode supportedOk]
    exact votedDescends
  simp only [List.mem_toFinset, List.mem_map] at active
  obtain ⟨entry, member, eq⟩ := active
  simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨entry, ⟨member, eq ▸ check⟩, eq⟩

/-- From one agreed deadline to the end of a period, each honest head is on the block. -/
private theorem heads_stay_gloas {Δ last : ℕ}
    -- The fork is Gloas or later, and it is the scheduled fork at each honest epoch up to `last`.
    (gloas : .glamsterdam ≤ fork)
    -- Premise.
    (current : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ last →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
        config.consensusForkAtEpoch epoch = fork)
    -- Messages arrive within `Δ`, and votes arrive in their slot.
    (sync : e.Synchronous Δ) 
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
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
    -- From PQ, no two keys that the run to the anchor deposited collide.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Fork-choice scores, reorg thresholds and committee windows fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    (fit : config.CommitteeWindowsFit preset)
    -- The registry of the anchor leaves room for the deposits up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Up to `last`, sets of validators in honest justified states weigh at most `2 * 10^17` Gwei.
    (supply : CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) last)
    -- The execution runs at the attestation deadline of a slot, and a period ends at `final`.
    {slot next : Slot} {voteTime : ℕ} {nextStart : UInt64} (started : e.startTime ≤ voteTime)
    -- Premise.
    {final : ℕ} (inside : final ≤ last)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- Premise.
    (nextOk : addChecked slot 1 = .ok next)
    -- Premise.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- At that one deadline, each head that an honest validator votes for is `root` or above it.
    {root : Root} (voted : ∀ v ∈ J, ∀ n head, (e.world n).time = voteTime →
      UpToDate config checks sources (e.world n).time ((e.world n).view v)
        ((e.world n).state v) →
      ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head ⟨root, .pending⟩ = .ok true)
    -- From the next slot to `final`, the block is viable, or the justified block is on it.
    (viable : ∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ nodes, ((e.world k).state w).getFilteredNodeTree config fork = .ok nodes →
        ((e.world k).state w).isAncestor fork
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ =
            .ok true ∨ (⟨root, .pending⟩ : ForkChoiceNode) ∈ nodes)
    -- Opposing votes and proposer boost weigh less than recent honest duties since `slot`.
    (light : ∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ state : BeaconState preset fork,
        ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
          .ok ⟨fork, state⟩ →
        ∀ lower, ∃ voters : Finset ValidatorIndex,
          (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
            ∃ duty after committee afterStart, slot ≤ duty ∧
              assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
              computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
              afterStart.toNat ≤ (e.world k).time) ∧
          ((e.world k).state w).stakeAgainstNode fork lower state root +
              ((e.world k).state w).boostScoreOfGloas config fork <
            Models.stake (fun v => balanceAt state v.toNat) voters) :
    -- Conclusion.
    (∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ head, ((e.world k).state w).getHead config fork = .ok head →
        ((e.world k).state w).isAncestor fork head ⟨root, .pending⟩ = .ok true) ∨
    -- Conclusion.
    HonestCollision (e := e) last ∨ HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorEq, anchorBoundary, start⟩ := anchorCtx
  have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  have noKeys : ¬ LegacyKeyCollision pre.legacyKeys := by
    by_cases pq : .pq ≤ fork
    · exact keys pq
    · exact pre.not_legacyKeyCollision_of_lt_pq (Nat.lt_of_not_le pq)
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases heads_exist (e := e) gloas current sync fits prompt votes anchorCtx signed roots absent
      bounded parameters genesis pre keys heldEarly enough terminal scoreFits weights fit room
      supply with ⟨-, admitted⟩ | rest
  swap
  · exact .inr rest
  rcases justifiedState_or_evidence (e := e) (keys := noKeys) sync slots fits prompt votes anchorCtx
      signed roots absent bounded parameters genesis pre heldEarly
      enough terminal with states | rest
  swap
  · exact .inr rest
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  by_cases clash : HonestCollision (e := e) last
  · exact .inr (.inl clash)
  by_cases evidence : HistoricalDirectSafetyEvidence (e := e) pre last
  · exact .inr (.inr evidence)
  have dutyCtx : ∀ t ≤ last, DutyCtx (e := e) Δ t := fun t le =>
    ⟨sync, slots, fun a ha b hb i j lt => admitted a ha b hb i j (lt.trans le), fits,
      fun w hw s st ok from' to' => prompt w hw s st ok from' (to'.trans le)⟩
  obtain ⟨slotStart, due, slotStartOk, dueOk, voteEq⟩ := deadline
  have dueLt : due < config.SLOT_DURATION_MS :=
    fits.due_lt_slot nextOk slotStartOk nextStartOk dueOk
  have nextVal : next.toNat = slot.toNat + 1 := by simpa using (addChecked_ok_iff.mp nextOk).2
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have main : ∀ t, ∀ w ∈ J, ∀ k, (e.world k).time = t → nextStart.toNat ≤ (e.world k).time →
      (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ head, ((e.world k).state w).getHead config fork = .ok head →
        ((e.world k).state w).isAncestor fork head ⟨root, .pending⟩ = .ok true := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro w receiver k atTime from' finalK ready head headOk
    have lastK := finalK.trans inside
    have ⟨justified, justifiedOk⟩ := states w receiver k lastK
      (fun t lt a ha b hb i j le => admitted a ha b hb i j (by omega)) ready
    have unknown := absent w receiver k lastK
    have fw := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
    have reach := fw.reachable
    have lower := reach.parentsBelow anchorSlot unknown
    obtain ⟨-, nodes, tree⟩ := filteredTree_of_justifiedState (e := e) anchored start sound slots
      anchorSlot anchorBoundary fit.seeds (by have := parameters.lookahead; omega) receiver k
      unknown
      justifiedOk
    have coverage := viable w receiver k from' finalK ready nodes tree
    by_cases covered : ((e.world k).state w).isAncestor fork
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
    · have read := covered
      unfold Store.isAncestor at read
      simp only [bind_ok_iff] at read
      obtain ⟨b, held, -⟩ := read
      have held := Store.block_ok_iff.mp held
      obtain ⟨_, justifiedHeld, _⟩ := Store.slot_le_of_isAncestor held covered
      exact Store.isAncestor_trans justifiedHeld held (Store.isAncestor_getHead headOk) covered
    have inTree := coverage.resolve_left covered
    obtain ⟨-, ⟨rootBlock, known⟩, -⟩ := Store.filterNodeTree_mem tree _ inTree
    have chain := (e.finalizedFamily_or_historical_evidence anchored start sound anchorEq
      anchorBoundary slots bounded roots absent parameters genesis pre noKeys heldEarly enough
      terminal receiver lastK).resolve_right evidence
    have rootFinal := (rootFinal_or_justified_covers anchored start anchorEq
      chain receiver lastK lower known tree coverage).resolve_left covered
    have indexable := ((e.honestRegistries_of_room slots gloas anchored start anchorSlot sound
      bounded room) w receiver k lastK).2 justified justifiedOk |>.indexable
    obtain ⟨S, duties, weigh⟩ := light w receiver k from' finalK ready justified justifiedOk lower
    -- An honest head at a deadline since `slot` and before this event is on the block.
    have safe : ∀ v ∈ J, ∀ s, slot ≤ s → ∀ n head,
        IsAttestationDeadline fork config genesisTimeMs s (e.world n).time →
        (e.world n).time < (e.world k).time →
        UpToDate config checks sources (e.world n).time ((e.world n).view v)
          ((e.world n).state v) →
        ((e.world n).state v).getHead config fork = .ok head →
        ((e.world n).state v).isAncestor fork head ⟨root, .pending⟩ = .ok true := by
      intro v honest s le n head ⟨st, d, stOk, dOk, eq⟩ lt readyN headN
      cases dueOk.symm.trans dOk
      by_cases same : s = slot
      · subst same
        cases slotStartOk.symm.trans stOk
        exact voted v honest n head (by omega) readyN headN
      · have above : next ≤ s := by
          rw [UInt64.le_iff_toNat_le] at le ⊢
          have : s.toNat ≠ slot.toNat := fun h => same (UInt64.toNat_inj.mp h)
          omega
        obtain ⟨st', stOk', -, stLe⟩ := exists_timeAtSlotMs_of_le above stOk
        cases nextStartOk.symm.trans stOk'
        have := UInt64.le_iff_toNat_le.mp stLe
        exact ih _ (by omega) v honest n rfl (by omega) (by omega) readyN head headN
    obtain ⟨now, nowOk, early⟩ : ∃ now, ((e.world k).state w).getCurrentSlot config = .ok now ∧
        rootBlock.slot < now := by
      obtain ⟨v, inS⟩ : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with empty | some
        · subst empty
          simp [Models.stake] at weigh
        · exact some
      obtain ⟨honest, -, duty, after, committee, afterStart, dutyLe, assigned, afterOk,
        afterStartOk, ended⟩ := duties v inS
      have dutyLt : duty.toNat + 1 = after.toNat := by
        simpa using (addChecked_ok_iff.mp afterOk).2.symm
      obtain ⟨dutyStart, dutyStartOk, -, -⟩ := exists_timeAtSlotMs_of_le
        (UInt64.le_iff_toNat_le.mpr (by omega : duty.toNat ≤ after.toNat)) afterStartOk
      obtain ⟨slotStart', slotStartOk', -, startLe⟩ :=
        exists_timeAtSlotMs_of_le dutyLe dutyStartOk
      cases slotStartOk.symm.trans slotStartOk'
      have startLe := UInt64.le_iff_toNat_le.mp startLe
      have arrives := fits.2 duty after dutyStart due afterStart afterOk dutyStartOk dueOk
        afterStartOk
      have dutyDeadline : IsAttestationDeadline fork config genesisTimeMs duty
          (dutyStart.toNat + due.toNat) := ⟨dutyStart, due, dutyStartOk, dueOk, rfl⟩
      obtain ⟨n, attestation, indexed, vote, -⟩ := votes v honest duty committee _ assigned
        dutyDeadline (by omega) (by omega)
      have voteTimeEq := vote.atTime
      obtain ⟨-, -, head', block', headOk', blockHeld, -, blockLe⟩ :=
        vote.data_head anchored anchorSlot start honest dutyDeadline dueOk dueLt
      have onRoot := safe v honest duty dutyLe n head' (voteTimeEq ▸ dutyDeadline) (by omega)
        (voteTimeEq.symm ▸ vote.upToDate) headOk'
      obtain ⟨sourceBlock, sourceKnown⟩ :
          ∃ b, ((e.world n).state v).blocks[root]? = some b := by
        unfold Store.isAncestor at onRoot
        simp only [bind_ok_iff] at onRoot
        obtain ⟨b, held, _⟩ := onRoot
        exact ⟨b, Store.block_ok_iff.mp held⟩
      cases agree v honest w receiver n k (by omega) lastK root sourceBlock rootBlock sourceKnown
        known
      obtain ⟨headBlock, headHeld, rootLe⟩ := Store.slot_le_of_isAncestor sourceKnown onRoot
      cases blockHeld.symm.trans headHeld
      obtain ⟨now, nowOk, afterLe⟩ : ∃ now, ((e.world k).state w).getCurrentSlot config =
          .ok now ∧ after ≤ now := by
        have afterSlot : computeSlotAtTimeMs config genesisTimeMs afterStart = .ok after :=
          computeSlotAtTimeMs_computeTimeAtSlotMs slots afterStartOk
        have clock : afterStart ≤ ((e.world k).state w).timeMs := by
          rw [UInt64.le_iff_toNat_le, ready.1]
          exact ended
        obtain ⟨now, nowOk, le⟩ := exists_computeSlotAtTimeMs_of_le clock afterSlot
        refine ⟨now, ?_, le⟩
        unfold Store.getCurrentSlot
        rw [e.genesisTimeMs_eq_of_honest start honest vote.genesis receiver k]
        exact mapError_ok_iff.mpr nowOk
      refine ⟨now, nowOk, UInt64.lt_iff_toNat_lt.mpr ?_⟩
      have := UInt64.le_iff_toNat_le.mp rootLe
      have := UInt64.le_iff_toNat_le.mp blockLe
      have := UInt64.le_iff_toNat_le.mp afterLe
      omega
    refine isAncestor_getHead_of_support lower gloas indexable justifiedOk tree inTree known
      nowOk early S (fun v inS => ?_) weigh headOk
    obtain ⟨honest, active, duty, after, committee, afterStart, dutyLe, assigned, afterOk,
      afterStartOk, ended⟩ := duties v inS
    have dutyBelow : duty ≤ after := by
      rw [UInt64.le_iff_toNat_le]
      have := (addChecked_ok_iff.mp afterOk).2
      simp only [UInt64.toNat_one] at this
      omega
    obtain ⟨dutyStart, dutyStartOk, -, -⟩ := exists_timeAtSlotMs_of_le dutyBelow afterStartOk
    obtain ⟨slotStart', slotStartOk', -, startLe⟩ :=
      exists_timeAtSlotMs_of_le dutyLe dutyStartOk
    cases slotStartOk.symm.trans slotStartOk'
    have startLe := UInt64.le_iff_toNat_le.mp startLe
    have arrives := fits.2 duty after dutyStart due afterStart afterOk dutyStartOk dueOk
      afterStartOk
    have dutyDeadline : IsAttestationDeadline fork config genesisTimeMs duty
        (dutyStart.toNat + due.toNat) := ⟨dutyStart, due, dutyStartOk, dueOk, rfl⟩
    obtain ⟨n, attestation, indexed, vote, committees⟩ := votes v honest duty committee _ assigned
      dutyDeadline (by omega) (by omega)
    have voteTimeEq := vote.atTime
    obtain ⟨dataSlot, dataEpoch, -⟩ :=
      vote.data_head anchored anchorSlot start honest dutyDeadline dueOk dueLt
    rcases e.latest_rank_of_voteAt (dutyCtx _ lastK) anchorCtx
        (fun a ha i j le lt => (e.finalizedFamily_or_historical_evidence anchored start sound
          anchorEq anchorBoundary slots bounded roots absent parameters genesis pre noKeys heldEarly
          enough terminal ha (n := k) lastK).resolve_right evidence a ha i j le (lt.trans lastK))
        (fun a ha j lt => roots a ha j (lt.trans lastK)) honest receiver vote committees
        afterOk dutyStartOk afterStartOk dutyDeadline (by omega) ended rfl ready known
        (fun head headN => safe v honest duty dutyLe n head (voteTimeEq ▸ dutyDeadline) (by omega)
          (voteTimeEq.symm ▸ vote.upToDate) headN)
        (fun k' le _ _ => .inl (.inl (rootFinal k' le))) with
      (⟨latest, latestOk, rank⟩ | ⟨onIt, -⟩) | ⟨a, ha, b, hb, i, j, hi, hj, found⟩
    · refine counted_of_latest anchored start honest receiver latestOk (fun member =>
        e.equivocatingIndices_honest slots
          (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv) k receiver v member honest)
        ready lastK dueOk dueLt (fun other signedIn eq seen signedOther => UInt64.le_trans dutyLe
          (vote.slot_le_of_latest_rank slots anchored start honest receiver dataSlot dataEpoch
            latestOk rank seen signedOther eq)) (safe v honest) known
        (reach.anchorSlot_le anchorSlot known) (List.mem_toFinset.mpr active) agree
    · exact absurd onIt covered
    · exact absurd ⟨a, ha, b, hb, i, j, hi.trans lastK, hj.trans lastK, found⟩ clash
  exact .inl fun w receiver k from' finalK ready head headOk =>
    main _ w receiver k rfl from' finalK ready head headOk

end Part3

section Part4

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- From Gloas to PQ, one agreed deadline fixes the chain and the honest votes of an epoch. -/
theorem gloas_epoch_agreement {Δ last : ℕ}
    -- The fork is Gloas or later, and it is the scheduled fork at each honest epoch up to `last`.
    (gloas : .glamsterdam ≤ fork)
    -- Premise.
    (current : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ last →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
        config.consensusForkAtEpoch epoch = fork)
    -- Messages arrive within `Δ`, and votes arrive in their slot.
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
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
    -- From PQ, no two keys that the run to the anchor deposited collide.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Fork-choice scores, reorg thresholds and committee windows fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    (fit : config.CommitteeWindowsFit preset)
    -- The registry of the anchor leaves room for the deposits up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Up to `last`, sets of validators in honest justified states weigh at most `2 * 10^17` Gwei.
    (supply : CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) last)
    -- The slot `slot` is the first of `epoch`, after the anchor, and the execution then runs.
    {epoch : Epoch} {slot next : Slot} {voteTime : ℕ} {nextStart : UInt64}
    -- Premise.
    (started : e.startTime ≤ voteTime)
    -- Premise.
    {final : ℕ} (inside : final ≤ last)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- Premise.
    (nextOk : addChecked slot 1 = .ok next)
    -- Premise.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- At that one deadline, each up-to-date honest head is `root` or above it.
    {root : Root} (voted : HonestHeadsCover (e := e) root voteTime (voteTime + 1))
    -- From the next slot to `final`, the block stays viable in each up-to-date honest store.
    (viable : RootViable (e := e) root nextStart.toNat final)
    -- Opposing votes and proposer boost weigh less than recent honest duties since `slot`.
    (light : ∀ w ∈ J, ∀ k store time, (e.world k).state w = store → (e.world k).time = time →
      nextStart.toNat ≤ time → time ≤ final →
      UpToDate config checks sources time ((e.world k).view w) store →
      ∀ (state : BeaconState preset fork) lower,
        store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩ →
        ∃ voters : Finset ValidatorIndex,
          (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
            ∃ duty after committee afterStart, slot ≤ duty ∧
              assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
              computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
              afterStart.toNat ≤ time) ∧
          store.stakeAgainstNode fork lower state root + store.boostScoreOfGloas config fork <
            Models.stake (fun v => balanceAt state v.toNat) voters)
    -- Premise.
    (firstSlot : computeStartSlotAtEpoch preset epoch = .ok slot)
    -- Premise.
    (afterAnchor : anchorBlock.slot < slot) (newer : anchor.justifiedCheckpoint.epoch < epoch)
    -- The block that honest stores hold at `root` is of that slot.
    (atFirst : ∀ v ∈ J, ∀ k block, (e.world k).time ≤ last →
      ((e.world k).state v).blocks[root]? = some ⟨fork, block⟩ → block.slot = slot)
    -- The period holds the attestation deadline of each slot of the epoch.
    (whole : ∀ s time, computeEpochAtSlot preset s = epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final) :
    -- From the next slot to `final`, each up-to-date honest head is `root` or above it.
    (HonestHeadsCover (e := e) root nextStart.toNat (final + 1) ∧
    -- Every honest finality vote for the epoch shares one source and targets the block.
      (∃ source, ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
      (v, data) ∈ statements config checks anchorState anchorBlock message →
      computeEpochAtSlot preset data.slot = epoch →
      data.source = source ∧ data.target = { epoch := epoch, root := root }) ∧
      -- And by `last` no up-to-date honest store has justified another checkpoint of the epoch.
      ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
        UpToDate config checks sources (e.world k).time ((e.world k).view w)
          ((e.world k).state w) →
        ∀ checkpoint, ((e.world k).state w).justifiedCheckpoint = checkpoint →
          checkpoint.epoch = epoch → checkpoint = { epoch := epoch, root := root }) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  rcases heads_stay_gloas (e := e) gloas current sync fits prompt votes anchorCtx signed roots
      absent bounded parameters genesis pre keys heldEarly enough terminal scoreFits weights fit
      room supply started inside deadline nextOk nextStartOk
      (fun v honest n head at' ready headOk =>
        voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) v honest n head at' ready headOk)
      (fun w member k low high ready nodes tree => viable w member k nodes low high ready tree)
      (fun w member k low high ready state found lower =>
        light w member k _ _ rfl rfl low high ready state lower found) with stay | rest
  swap
  · exact .inr rest
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  have ⟨anchored, anchorEq, anchorBoundary, start⟩ := anchorCtx
  have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
  have nextVal : next.toNat = slot.toNat + 1 := by simpa using (addChecked_ok_iff.mp nextOk).2
  -- Each honest vote of the epoch is cast from a head above the block.
  have linked : ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
      (v, data) ∈ statements config checks anchorState anchorBlock message →
      computeEpochAtSlot preset data.slot = epoch →
      data.target = ⟨epoch, root⟩ ∧ ∃ k rootState, (e.world k).time ≤ last ∧
        ((e.world k).state v).blockStates[root]? = some ⟨fork, rootState⟩ ∧
        data.source = rootState.currentJustifiedCheckpoint := by
    intro v honest i inTime message sent data signs inEpoch
    obtain ⟨k, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
    have bound : (e.world k).time ≤ last := (e.monotone_time earlier.le).trans inTime
    obtain ⟨-, -, due, -⟩ := id duty
    have cover : HonestHeadsCover (e := e) root (e.world k).time ((e.world k).time + 1) := by
      intro time low high a member j head atTime ready headOk
      have same : (e.world j).time = (e.world k).time := by omega
      by_cases first : data.slot = slot
      · obtain ⟨s, d, sOk, dOk, eq⟩ := deadline
        obtain ⟨s', d', sOk', dOk', eq'⟩ := due
        rw [first] at sOk'
        cases sOk.symm.trans sOk'
        cases dOk.symm.trans dOk'
        exact voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) a member j head (by omega) ready
          headOk
      · have above : next ≤ data.slot := by
          have low := (computeStartSlotAtEpoch_ok_iff.mp firstSlot).2
          have ne : data.slot.toNat ≠ slot.toNat := fun h => first (UInt64.toNat_inj.mp h)
          rw [← inEpoch] at low
          simp only [computeEpochAtSlot, UInt64.toNat_div] at low
          have := Nat.div_mul_le_self data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          rw [UInt64.le_iff_toNat_le]
          omega
        obtain ⟨s', d', sOk', dOk', eq'⟩ := id due
        obtain ⟨st, stOk, -, stLe⟩ := exists_timeAtSlotMs_of_le above sOk'
        cases nextStartOk.symm.trans stOk
        have := UInt64.le_iff_toNat_le.mp stLe
        exact stay a member j (by omega) (same ▸ whole _ _ inEpoch due) ready head headOk
    obtain ⟨target, rootState, stored, source⟩ := link_of_anchored_duty anchored start anchorEq
      roots cover honest duty (Nat.le_refl _) (Nat.lt_succ_self _) bound inEpoch firstSlot
      afterAnchor (fun block => atFirst v honest k block bound)
    exact ⟨target, k, rootState, bound, stored, source⟩
  refine .inl ⟨fun time low high w receiver k head at' ready headOk =>
    stay w receiver k (by omega) (by omega) ready head headOk, ?_,
    fun w receiver k lastK ready checkpoint isIt sameEpoch => ?_⟩
  · by_cases some : ∃ u ∈ J, ∃ k rootState, (e.world k).time ≤ last ∧
        ((e.world k).state u).blockStates[root]? = some ⟨fork, rootState⟩
    · obtain ⟨u, member, k, rootState, bound, stored⟩ := some
      refine ⟨rootState.currentJustifiedCheckpoint, fun v honest i inTime message sent data signs
        inEpoch => ?_⟩
      obtain ⟨target, k', other, bound', stored', source⟩ :=
        linked v honest i inTime message sent data signs inEpoch
      have same := e.blockStates_eq anchored (start v honest) (start u member)
        (fun r => agree v honest u member k' k bound' bound r) stored' stored
      exact ⟨same ▸ source, target⟩
    · refine ⟨⟨epoch, root⟩, fun v honest i inTime message sent data signs inEpoch => ?_⟩
      obtain ⟨-, k', other, bound', stored', -⟩ :=
        linked v honest i inTime message sent data signs inEpoch
      exact absurd ⟨v, honest, k', other, bound', stored'⟩ some
  · subst isIt
    have fw := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
    obtain ⟨now, nowOk, -⟩ := fw.slots_le_current slots anchorSlot
    obtain ⟨v, honest, i, le, message, sent, data, signs, target, -⟩ :=
      signed w receiver k now (Nat.zero_le _) lastK ready nowOk (sameEpoch ▸ newer)
    obtain ⟨j, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
    obtain ⟨_, -, -, -, -, honestData, -⟩ := duty
    obtain ⟨head, block, headState, state, -, -, -, -, made⟩ := honestData
    obtain ⟨-, -, dataSlot, -, -, targetEpoch⟩ := getAttestationData_eq_ok_iff.mp made
    have inEpoch : computeEpochAtSlot preset data.slot = epoch := by
      rw [← sameEpoch, ← target, targetEpoch, dataSlot]
      rfl
    rw [← target]
    exact (linked v honest i (le.trans lastK) message sent data signs inEpoch).1

end Part4

end EthLib.Consensus.Models.Network.Execution
