module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustified
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Committees
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedWalk
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.RealizedJustification
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# The confirmed roots of the calls of one validator

After consecutive calls of the rule by one honest validator, its last confirmed root covers heads.

It is on every up-to-date honest head from the slot after the last call to a horizon.

Otherwise two honest stores collide, or accountable-safety evidence holds.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz SszType ConfirmedCalls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The observed start of a call -/

/-- At an epoch's first slot, a call after the first one starts from the earlier call's view. -/
private theorem observedStart {Δ : ℕ} {anchor : Store preset} {limit : ℕ}
    {horizon : Epoch} {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest justified checkpoints, realized or not, agree through `horizon`.
    (agreement : SelectedCheckpointsAgree (e := e) horizon limit ∨
      -- Or cross-store justified evidence holds.
      CrossStoreJustifiedEvidence (e := e) pre limit)
    -- Up to the limit, take an honest finalized checkpoint and an honest store `b`.
    (finality : (∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      -- Take the justified or unrealized justified checkpoint `second` of `b`.
      ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
      -- Suppose the epoch of `second` is no earlier than the finalized epoch.
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
      -- Then `b` reads the finalized root as the block of that epoch in the chain of `second`.
      ((e.world j).state b).getCheckpointBlock fork second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root) ∨
      -- Or cross-store direct-safety evidence holds.
      CrossStoreDirectSafetyEvidence (e := e) pre limit)
    {j n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `j + 1` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) (j + 1) n
      fcr after)
    -- That event is by the limit.
    (callBound : (e.world n).time ≤ limit)
    -- Take a head, a base and a slot.
    {head base : Root} {slot : Slot}
    -- The caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The call replaces its base by the observed checkpoint, so its slot starts an epoch.
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    -- A call event `m` of the run is more than `Δ` before the call.
    ∃ m, m ∈ events ∧ (e.world m).time + Δ < (e.world n).time ∧
      -- The observed checkpoint is the caller's unrealized justified checkpoint at the call before.
      after.currentEpochObservedJustifiedCheckpoint =
        ((e.world m).state u).unrealizedJustifiedCheckpoint ∧
      -- That checkpoint is of the epoch before the call's, and within the horizon.
      ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch.toNat + 1 =
        (computeEpochAtSlot preset slot).toNat ∧
      ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch ≤ horizon ∧
      -- Unless two honest stores collide or cross-store evidence holds, the call has justified it.
      ((((e.world n).state u).justifiedCheckpoint =
          ((e.world m).state u).unrealizedJustifiedCheckpoint ∧
        -- Each up-to-date honest store from the call through the limit then justified its epoch.
        ∀ w ∈ J, ∀ k, (e.world n).time ≤ (e.world k).time → (e.world k).time ≤ limit →
          UpToDate config checks sources (e.world k).time ((e.world k).view w)
            ((e.world k).state w) →
          ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch ≤
            ((e.world k).state w).justifiedCheckpoint.epoch) ∨
        -- Or two honest stores collide by the limit, or cross-store justified evidence holds.
        HonestCollision (e := e) limit ∨ CrossStoreJustifiedEvidence (e := e) pre limit ∨
        CrossStoreDirectSafetyEvidence (e := e) pre limit) := by
  obtain ⟨⟨anchored, anchorSlot, anchorBoundary, start⟩, sound, slots, positive, long,
    window, nonzero, -, caller, anchorBefore, atSlots⟩ := id ctx
  have forward (v : ValidatorIndex) (honest : v ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i v honest
  have aligned : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorSlot
  obtain ⟨m, fcrM, previous, before, -, slotN', slotNOk', -, observed⟩ := call_succ ctx calls
  have order : m ≤ n := Nat.le_of_lt before
  have mMem : m ∈ events := List.mem_of_getElem? previous.1
  obtain ⟨slotM, beginM, slotMOk, indexM, beginMOk, atM⟩ := atSlots j m previous.1
  obtain ⟨slotN, beginN, slotNOk, indexN, beginNOk, atN⟩ := atSlots (j + 1) n calls.1
  have slotEq : slotN = slot := Except.ok.inj (slotNOk.symm.trans slotOk)
  subst slotEq
  have slotEq' : slotN = slotN' := Except.ok.inj (slotNOk.symm.trans slotNOk')
  subst slotEq'
  -- Consecutive calls are a delay apart.
  have sumN : slotN.toNat = slotM.toNat + 1 := by omega
  have nextOk : addChecked slotM 1 = .ok slotN := addChecked_ok_iff.mpr
    ⟨by have := slotN.toNat_lt; simpa only [UInt64.toNat_one, ← sumN] using this,
      by simpa using sumN⟩
  obtain ⟨due, dueOk⟩ := fits.1
  have fitsStep := fits.2 slotM slotN beginM due beginN nextOk beginMOk dueOk beginNOk
  have late : (e.world m).time + Δ < (e.world n).time := by omega
  have mBound : (e.world m).time ≤ limit := by omega
  -- The call's slot starts its epoch, so the previous call is in the epoch before.
  have modN : slotN.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    have boundary := replaces.1
    rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq] at boundary
    exact boundary
  have epochStep : (computeEpochAtSlot preset slotM).toNat + 1 =
      (computeEpochAtSlot preset slotN).toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [sumN]
    exact (Nat.succ_div_of_dvd (by rw [← sumN]; exact Nat.dvd_of_mod_eq_zero modN)).symm
  have epochMOk : ((e.world m).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slotM) := by
    simp [Store.getCurrentStoreEpoch, slotMOk, bind, Except.bind, pure, Except.pure]
  have epochNOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slotN) := by
    simp [Store.getCurrentStoreEpoch, slotNOk, bind, Except.bind, pure, Except.pure]
  -- This call observes the previous call's unrealized justified checkpoint.
  have observedEq : after.currentEpochObservedJustifiedCheckpoint =
      ((e.world m).state u).unrealizedJustifiedCheckpoint := by
    rcases observed with ⟨-, eq⟩ | ⟨notStart, -⟩
    · exact eq
    · rw [replaces.1] at notStart
      cases notStart
  have reachedM := (forward u caller m).reachable
  have reachedN := (forward u caller n).reachable
  have notZero := anchorState_hash_nonzero anchored start nonzero caller mBound
  -- The observed checkpoint is of the epoch before the call's.
  obtain ⟨observedBlock, epochN, foundN, epochNOk', ageOk⟩ := replaces.2.1
  cases Except.ok.inj (epochNOk'.symm.trans epochNOk)
  rw [observedEq] at foundN
  have age := (addChecked_ok_iff.mp ageOk).2
  simp only [UInt64.toNat_one] at age
  have observedLe : (computeEpochAtSlot preset observedBlock.slot).toNat ≤
      ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch.toNat := by
    rcases reachedM.checkpoints_known sound aligned positive window
        (checkpoint := ((e.world m).state u).unrealizedJustifiedCheckpoint) (by simp) with
      ⟨epochEq, hashed, -⟩ | ⟨later, -⟩ | zero
    · obtain ⟨anchorRoot, anchorHashed, held⟩ := reachedN.anchor_known
      have rootEq := Except.ok.inj (hashed.symm.trans anchorHashed)
      have blockEq : observedBlock = ⟨fork, anchorBlock⟩ := by
        have found := Store.block_ok_iff.mp foundN
        rw [rootEq, held, Option.some.injEq] at found
        exact found.symm
      rw [blockEq, ForkedBeaconBlock.slot_mk, epochEq, anchorSlot]
      exact Nat.le_refl _
    · have fromRead {root : Root}
          (read : ((e.world m).state u).getCheckpointBlock fork root
            ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch =
              .ok ((e.world m).state u).unrealizedJustifiedCheckpoint.root) :
          (computeEpochAtSlot preset observedBlock.slot).toNat ≤
            ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch.toNat := by
        obtain ⟨block, held, le, -⟩ := Store.getCheckpointBlock_self positive read
        obtain rfl : block = observedBlock := Option.some.inj
          ((e.blocks_of_le order held).symm.trans (Store.block_ok_iff.mp foundN))
        exact le
      rcases reachedM.justified_origins _ (.inr rfl) with
        ⟨_, _, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
      · rw [same] at later
        exact (UInt64.lt_irrefl _ later).elim
      · exact fromRead ((reachedM.getCheckpointBlock_of_blockState sound aligned positive window
          stored (.inl (by simp [same])) later).resolve_right notZero).1
      · exact fromRead ((reachedM.getCheckpointBlock_of_blockState sound aligned positive window
          stored (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero).1
    · exact (notZero zero).elim
  have upper := UInt64.le_iff_toNat_le.mp
    ((forward u caller m).justified_epoch_le_current sound slots aligned epochMOk).2
  have epochEq : ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch.toNat + 1 =
      (computeEpochAtSlot preset slotN).toNat := by omega
  have uHorizon : ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch ≤ horizon :=
    UInt64.le_trans (UInt64.le_iff_toNat_le.mpr upper)
      (bounded u caller m _ mBound epochMOk)
  refine ⟨m, mMem, late, observedEq, epochEq, uHorizon, ?_⟩
  -- The caller's justified checkpoint and the receivers, unless some evidence holds.
  rcases agreement with selected | evidence
  swap
  · exact .inr (.inr (.inl evidence))
  rcases finality with crossFinal | evidence
  swap
  · exact .inr (.inr (.inr evidence))
  rcases e.blocksAgree_or_collision limit with agree | collision
  swap
  · exact .inr (.inl collision)
  left
  -- The call's justified checkpoint is of the observed epoch, so it is the observed checkpoint.
  have firstLe : (computeEpochAtSlot preset firstSlot).toNat ≤
      (computeEpochAtSlot preset slotN).toNat :=
    epoch_le_of_slot_le _ _ (by omega)
  have anchorLt := UInt64.lt_iff_toNat_lt.mp anchorBefore
  have justifiedUpper : ((e.world n).state u).justifiedCheckpoint.epoch.toNat + 1 ≤
      (computeEpochAtSlot preset slotN).toNat := by
    rcases (forward u caller n).justified_before_current sound positive slots anchorSlot
        slotNOk (by omega) with eq | lt
    · rw [eq]
      omega
    · exact UInt64.lt_iff_toNat_lt.mp lt
  have heldAtN {root : Root} {state : BeaconState preset fork}
      (stored : ((e.world m).state u).blockStates[root]? = some ⟨fork, state⟩) :
      ∃ block, ((e.world m).state u).blocks[root]? = some block ∧
        ((e.world n).state u).blocks[root]? = some block ∧
        ((e.world n).state u).blockStates[root]? = some ⟨fork, state⟩ := by
    obtain ⟨block, known⟩ := reachedM.known_of_blockState stored
    have knownN := e.blocks_of_le order known
    obtain ⟨_, atFork⟩ := reachedN.block_of_fork knownN
    obtain ⟨post, storedN, -, -⟩ := reachedN.blockStatesFromParents (atFork ▸ knownN)
    have same := e.blockStates_eq anchored (start u caller) (start u caller)
      (agree u caller u caller m n mBound callBound) stored storedN
    subst post
    exact ⟨block, known, knownN, storedN⟩
  have justifiedLower : ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch ≤
      ((e.world n).state u).justifiedCheckpoint.epoch := by
    rcases reachedM.justified_origins _ (.inr rfl) with
      ⟨_, _, same⟩ | ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, run, same⟩
    · rw [same]
      exact UInt64.le_trans reachedN.anchor_le_finalized (reachedN.finalized_le_justified sound)
    · obtain ⟨-, -, -, storedN⟩ := heldAtN stored
      rw [same]
      exact reachedN.justified_le_of_blockState sound storedN
    · obtain ⟨block, known, knownN, storedN⟩ := heldAtN stored
      have blockLe := (forward u caller m).block_epoch_le_current slots aligned slotMOk known
      rw [same]
      exact (forward u caller n).justified_le_of_pulledUp sound positive slots slotNOk knownN
        storedN run (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have epochsEq : ((e.world n).state u).justifiedCheckpoint.epoch =
      ((e.world m).state u).unrealizedJustifiedCheckpoint.epoch := by
    apply UInt64.toNat_inj.mp
    have := UInt64.le_iff_toNat_le.mp justifiedLower
    omega
  have realized := selected u caller u caller n m callBound mBound _ _ (.inl rfl) (.inr rfl)
    epochsEq (epochsEq ▸ uHorizon)
  refine ⟨realized, ?_⟩
  -- Each receiver from the call on has justified the observed epoch.
  intro w receiver k afterCall kBound current
  rw [← observedEq]
  refine observed_epoch_le_justified ctx sync admitted fits agree calls receiver afterCall kBound
    current ?_
  -- The call's justified checkpoint is the observed one, which reads each receiver's finality.
  intro below
  have crossRead := crossFinal w receiver u caller k n kBound callBound _ (.inl rfl)
    (by rw [realized, ← observedEq]; exact UInt64.le_of_lt below)
  rwa [realized, ← observedEq] at crossRead

/-! ## The anchor facts and the carried facts of a call -/

/-- A block with an epoch descends from itself. -/
private theorem isAncestor_self_of_blockEpoch {store : Store preset} {root : Root}
    {epoch : Epoch} (read : store.getBlockEpoch root = .ok epoch) :
    store.isAncestor fork ⟨root, .pending⟩ ⟨root, .pending⟩ = .ok true := by
  obtain ⟨block, found, -⟩ := found_of_blockEpoch read
  exact Store.isAncestor_self (node := ⟨root, .pending⟩) found

/-- Every up-to-date honest head by the limit descends from the anchor's finalized root. -/
private theorem anchor_cover {anchor : Store preset} {limit : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    (absent : AnchorParentAbsent (e := e) limit) :
    HonestHeadsCover (e := e) anchor.finalizedCheckpoint.root 0 (limit + 1) := by
  intro time _ lt a ha i hd _ _ headOk
  have bound : (e.world i).time ≤ limit := by omega
  have reached := e.reachable
    (fun w hw => (start w hw).symm ▸ Store.ReachableAt.anchor anchored) i a ha
  have toJustified := Store.isAncestor_getHead headOk
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.held_of_isAncestor toJustified
  obtain ⟨headBlock, headFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound toJustified
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  have read := reached.getCheckpointBlock_anchor anchorSlot anchorBoundary
    (absent a ha i bound) headFound anchorRun.anchorRootOk
  obtain ⟨-, -, -, -, -, descends⟩ := Store.isAncestor_of_getCheckpointBlock read
  rw [Store.isAncestor_getHead_root headOk, anchorRun.finalizedCheckpointOk]
  exact descends

/-- The anchor's finalized root satisfies the call invariant at every call by the limit. -/
private theorem anchor_facts {Δ : ℕ} {anchor : Store preset} {limit : ℕ}
    -- The horizon, the anchor epoch, a run `pre` to the anchor state, the caller and its events.
    {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot) :
    -- Take any call event `n` by the limit.
    ∀ n ∈ events, (e.world n).time ≤ limit →
      -- The anchor's finalized root satisfies the call invariant at `n`.
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root ∧
      -- Every up-to-date honest head descends from it, from the call through the limit.
      HonestHeadsCover (e := e) anchor.finalizedCheckpoint.root (e.world n).time (limit + 1) := by
  intro n member _
  have from_ (t : ℕ) : HonestHeadsCover (e := e) anchor.finalizedCheckpoint.root t (limit + 1) :=
    honestHeadsCover_mono
      (anchor_cover ctx.anchored ctx.start ctx.anchorSlot ctx.anchorBoundary ctx.absent)
      (Nat.zero_le t) le_rfl
  refine ⟨⟨fun _ _ following _ _ _ => from_ following.toNat, ?_, ?_⟩, from_ _⟩
  · intro epoch rootEpoch epochOk rootOk recent
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨slot, begin, slotOk, -, beginOk, -⟩ := ctx.atSlots index n found
    have boundary := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
    have le :=
      (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr ctx.positive) boundary).1
    obtain ⟨time, timeOk, -⟩ :=
      exists_timeAtSlotMs_of_le (UInt64.le_iff_toNat_le.mpr le) beginOk
    obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
    exact ⟨_, rootEpoch, _, time, isAncestor_self_of_blockEpoch rootOk, rootOk, recent,
      boundary, timeOk, from_ _⟩
  · intro epoch _ rootOk
    exact ⟨n, le_rfl, anchor.finalizedCheckpoint.root, rootOk, rootOk,
      isAncestor_self_of_blockEpoch rootOk, Or.inl rfl, from_ _⟩

/-- The root that a call reads satisfies the call invariant at the call. -/
private theorem carried_facts {Δ : ℕ} {anchor : Store preset} {limit : ℕ}
    -- The horizon, the anchor epoch, a run `pre` to the anchor state, the caller and its events.
    {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The root that each earlier call stores satisfies the call invariant at that call.
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n' after'.confirmedRoot) :
    -- The root that the call reads satisfies the call invariant at the call.
    CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n fcr.confirmedRoot ∧
      -- Every up-to-date honest head descends from it, from the call through the limit.
      HonestHeadsCover (e := e) fcr.confirmedRoot (e.world n).time (limit + 1) := by
  cases i with
  | zero =>
    -- The first call reads the anchor's finalized root.
    obtain ⟨rfl, -⟩ := call_zero ctx.long calls
    exact anchor_facts ctx n (List.mem_of_getElem? calls.1) nBound
  | succ j =>
    -- A later call reads the root of the call before it, whose invariant carries over.
    obtain ⟨m, before, previous⟩ := callAt_previous calls
    obtain ⟨slot, begin, slotOk, index, beginOk, atSlot⟩ := ctx.atSlots (j + 1) n calls.1
    obtain ⟨oldSlot, -, oldSlotOk, oldIndex, -, -⟩ := ctx.atSlots j m previous.1
    obtain ⟨eventLt, -⟩ := call_order ctx.toCallsCtx previous.1 calls.1 (Nat.lt_succ_self j)
    have nextOk : addChecked oldSlot 1 = .ok slot := addChecked_ok_iff.mpr ⟨by
      have := slot.toNat_lt
      simp only [UInt64.toNat_one]
      omega, by simp only [UInt64.toNat_one]; omega⟩
    have inv := earlier j (Nat.lt_succ_self j) m before fcr previous
    have cover : HonestHeadsCover (e := e) fcr.confirmedRoot (e.world n).time (limit + 1) := by
      rw [atSlot]
      exact inv.1 oldSlot slot begin oldSlotOk nextOk beginOk
    have mBound : (e.world m).time ≤ limit := (e.monotone_time eventLt.le).trans nBound
    obtain ⟨rootEpoch, oldRootOk⟩ := root_known (ctx.toCallsCtx.forward m).reachable ctx.sound
      ctx.anchorSlot ctx.positive ctx.window
      (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller mBound)
      previous.2.2
    have first : ∀ readSlot next following,
        ((e.world n).state u).getCurrentSlot config = .ok readSlot →
        addChecked readSlot 1 = .ok next →
        computeTimeAtSlotMs config genesisTimeMs next = .ok following →
        HonestHeadsCover (e := e) fcr.confirmedRoot following.toNat (limit + 1) := by
      intro readSlot next following readSlotOk readNextOk followingOk
      obtain rfl : readSlot = slot := Except.ok.inj (readSlotOk.symm.trans slotOk)
      obtain ⟨due, dueOk⟩ := ctx.fits.1
      have late := ctx.fits.2 readSlot next begin due following readNextOk beginOk dueOk
        followingOk
      exact honestHeadsCover_mono cover (by omega) le_rfl
    have nowRootOk := e.getBlockEpoch_of_le eventLt.le oldRootOk
    have readBefore {epoch : Epoch}
        (read : ((e.world n).state u).getBlockEpoch fcr.confirmedRoot = .ok epoch) :
        ((e.world m).state u).getBlockEpoch fcr.confirmedRoot = .ok epoch := by
      obtain rfl : rootEpoch = epoch := Except.ok.inj (nowRootOk.symm.trans read)
      exact oldRootOk
    refine ⟨⟨first, ?_⟩, cover⟩
    by_cases boundary : isStartSlotAtEpoch preset slot = .ok true
    · -- At an epoch start, the kept root is its own historical root, of an earlier epoch.
      have boundaryOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive boundary
      have old : rootEpoch ≠ computeEpochAtSlot preset slot := by
        intro same
        obtain ⟨block, found, blockEpoch⟩ := found_of_blockEpoch oldRootOk
        have le := (ctx.toCallsCtx.forward m).block_epoch_le_current ctx.slots
          (UInt64.le_of_eq ctx.anchorSlot) oldSlotOk found
        have zero : computeSlotsSinceEpochStart preset slot = .ok 0 := by
          unfold isStartSlotAtEpoch at boundary
          cases offset : computeSlotsSinceEpochStart preset slot with
          | error fault => simp [offset, Except.mapError, bind, Except.bind] at boundary
          | ok offset' =>
            simp [offset, Except.mapError, bind, Except.bind, pure, Except.pure] at boundary
            rw [boundary]
        have lt := UInt64.lt_iff_toNat_lt.mp
          (epoch_lt_of_offset_zero (old := oldSlot) (UInt64.lt_iff_toNat_lt.mpr (by omega)) zero)
        rw [blockEpoch, same] at le
        omega
      constructor
      · intro epoch rootEpoch' epochOk rootOk recent
        obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
        refine ⟨fcr.confirmedRoot, rootEpoch', slot, begin, isAncestor_self_of_blockEpoch rootOk,
          rootOk, recent, boundaryOk, beginOk, ?_⟩
        rw [← atSlot]
        exact cover
      · intro epoch epochOk rootOk
        obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
        exact absurd (Except.ok.inj (nowRootOk.symm.trans rootOk)) old
    · -- Inside an epoch, the previous call's historical root and target origin carry over.
      have notMod : ¬ slot % preset.SLOTS_PER_EPOCH = 0 := by
        intro modZero
        apply boundary
        rw [isStartSlotAtEpoch_eq, Except.ok.injEq, decide_eq_true_eq]
        simpa [UInt64.toNat_mod] using congrArg UInt64.toNat modZero
      have sameEpoch : computeEpochAtSlot preset slot = computeEpochAtSlot preset oldSlot := by
        apply UInt64.toNat_inj.mp
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact nextSlot_epoch_of_inside (by omega) notMod
      have epochBefore {epoch : Epoch}
          (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch) :
          ((e.world m).state u).getCurrentStoreEpoch config = .ok epoch := by
        have epochEq := Store.getCurrentStoreEpoch_eq slotOk epochOk
        simp [Store.getCurrentStoreEpoch, oldSlotOk, epochEq, sameEpoch, bind, Except.bind,
          pure, Except.pure]
      constructor
      · intro epoch rootEpoch' epochOk rootOk recent
        obtain ⟨historical, historicalEpoch, epochStart, time, below, historicalOk,
          age, startOk, timeOk, historicalCover⟩ :=
          inv.2.1 epoch rootEpoch' (epochBefore epochOk) (readBefore rootOk) recent
        exact ⟨historical, historicalEpoch, epochStart, time,
          e.isAncestor_of_le eventLt.le below, e.getBlockEpoch_of_le eventLt.le historicalOk,
          age, startOk, timeOk, historicalCover⟩
      · intro epoch epochOk rootOk
        obtain ⟨k, kLe, origin, -, originOk, below, checked, originCover⟩ :=
          inv.2.2 epoch (epochBefore epochOk) (readBefore rootOk)
        exact ⟨k, kLe.trans eventLt.le, origin, rootOk,
          e.getBlockEpoch_of_le eventLt.le originOk, e.isAncestor_of_le eventLt.le below,
          checked, originCover⟩

/-! ## The finalized reset of the confirmed root -/

/-- A caller's finalized checkpoint other than the anchor's is old. -/
private theorem finalized_old {Δ : ℕ} {anchor : Store preset} {limit : ℕ}
    -- The horizon, the anchor epoch, a run `pre` to the anchor state, the caller and its events.
    {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- An event `n` by the limit.
    {n : ℕ} (nBound : (e.world n).time ≤ limit)
    -- There the caller's finalized checkpoint is not that of the anchor store.
    (other : ((e.world n).state u).finalizedCheckpoint ≠ anchor.finalizedCheckpoint) :
    -- Take the current epoch of the caller's store.
    ∀ epoch, ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
      -- The block of the caller's finalized root has an epoch `rootEpoch`.
      ∃ rootEpoch, ((e.world n).state u).getBlockEpoch
          ((e.world n).state u).finalizedCheckpoint.root = .ok rootEpoch ∧
        -- That epoch is at most the finalized epoch.
        rootEpoch.toNat ≤ ((e.world n).state u).finalizedCheckpoint.epoch.toNat ∧
        -- The finalized epoch is at least two epochs before the current one.
        ((e.world n).state u).finalizedCheckpoint.epoch.toNat + 2 ≤ epoch.toNat := by
  intro epoch epochOk
  exact (ctx.forward n).finalized_epoch_add_two_le ctx.anchored ctx.sound
    (UInt64.le_of_eq ctx.anchorSlot) ctx.slots ctx.positive ctx.window
    (anchorState_hash_nonzero ctx.anchored ctx.start ctx.roots ctx.caller nBound) other epochOk

/-- The caller's finalized root satisfies the call invariant. -/
private theorem finalized_invariant {Δ : ℕ} {anchor : Store preset}
    -- The limit, the horizon, the anchor epoch, a run `pre`, the caller `u` and its call events.
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    -- At each call by the limit, the anchor's finalized root has the invariant and covers heads.
    (anchorFacts : ∀ n ∈ events, (e.world n).time ≤ limit →
      -- The caller's finalized root at `n` satisfies the call invariant at `n`.
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root ∧
      HonestHeadsCover (e := e) anchor.finalizedCheckpoint.root (e.world n).time (limit + 1))
    -- The event `n` is one of the caller's call events.
    {n : ℕ} (member : n ∈ events)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit) :
    CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n
      ((e.world n).state u).finalizedCheckpoint.root := by
  -- The anchor's finalized root satisfies it by the anchor's facts.
  by_cases same : ((e.world n).state u).finalizedCheckpoint = anchor.finalizedCheckpoint
  · rw [same]
    exact (anchorFacts n member nBound).1
  -- Any other finalized root is old, so only its coverage of the next slot remains.
  have old := finalized_old ctx nBound same
  refine ⟨?_, ?_, ?_⟩
  · intro slot next following slotOk nextOk followingOk earlier afterNext beforeEnd a honest i
      hd timeEq upToDate headOk
    -- The call is at its slot start, so the finalized fallback covers the receiver's head.
    obtain ⟨index, indexOk⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨slot', begin, slotOk', -, beginOk, atSlot⟩ := ctx.atSlots index n indexOk
    have sameSlot : slot' = slot := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst sameSlot
    -- A delay later, each up-to-date honest store has justified its epoch, read below its head.
    exact e.finalized_ancestor_of_heads ctx.sync ctx.slots ctx.positive ctx.window ctx.admitted
      ctx.fits ctx.anchored ctx.sound ctx.anchorSlot ctx.start ctx.roots good.blocks
      (fun a ha b hb i j ti tj => good.finality a ha b hb i j ti tj _ (.inl rfl))
      ctx.caller honest beginOk atSlot nextOk followingOk (by omega) (by omega) upToDate headOk
  · intro epoch rootEpoch epochOk rootOk recent
    obtain ⟨other, otherOk, low, lagged⟩ := old epoch epochOk
    rw [rootOk, Except.ok.injEq] at otherOk
    subst otherOk
    omega
  · intro epoch epochOk rootOk
    obtain ⟨other, otherOk, low, lagged⟩ := old epoch epochOk
    rw [rootOk, Except.ok.injEq] at otherOk
    subst otherOk
    omega

/-- A checked walk from the caller's finalized root makes it the anchor's finalized checkpoint. -/
private theorem finalized_start_anchor {Δ : ℕ}
    -- The anchor store, the limit, the horizon, the anchor epoch, `pre`, the caller and its events.
    {anchor : Store preset} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- An event `n` by the limit.
    {n : ℕ} (nBound : (e.world n).time ≤ limit)
    -- The tracked variables, a head and a root.
    {fcr' : FastConfirmationStore} {head root : Root}
    -- From the caller's finalized root as start, `root` passes the checkpoint tests.
    (checked : ((e.world n).state u).FastConfirmationChecked fork config fcr' head
      ((e.world n).state u).finalizedCheckpoint.root root) :
    -- The caller's finalized checkpoint is that of the anchor store.
    ((e.world n).state u).finalizedCheckpoint = anchor.finalizedCheckpoint := by
  -- Any other finalized root is at least two epochs old.
  by_contra other
  obtain ⟨epoch, -, -, startEpoch, epochOk, -, -, startOk, recent, -⟩ := checked
  obtain ⟨blockEpoch, blockOk, low, lagged⟩ := finalized_old ctx nBound other epoch epochOk
  rw [startOk, Except.ok.injEq] at blockOk
  subst blockOk
  omega

/-- A store whose call replaces its base holds the observed block, of the epoch before the slot. -/
private theorem replaces_facts {store : Store preset} {after : FastConfirmationStore}
    -- A head, a base and a slot.
    {head base : Root} {slot : Slot}
    -- The store reads the current slot `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- At that slot, the call with the variables `after` replaces its base.
    (replaces : store.ReplacesBase config after head base slot) :
    -- The store holds a block at the current observed justified root.
    ∃ observedBlock : ForkedBeaconBlock preset,
      store.blocks[after.currentEpochObservedJustifiedCheckpoint.root]? = some observedBlock ∧
      -- The epoch of that block is the one before the epoch of `slot`.
      (computeEpochAtSlot preset observedBlock.slot).toNat + 1 =
        (computeEpochAtSlot preset slot).toNat ∧
      -- The slot of that block is at most `slot`.
      observedBlock.slot ≤ slot := by
  obtain ⟨-, ⟨observedBlock, epoch, foundBlock, epochOk, epochAdd⟩, -, -⟩ := replaces
  obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk
  have observedNat := (addChecked_ok_iff.mp epochAdd).2
  simp only [UInt64.toNat_one] at observedNat
  have slotEpochNat : (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have blockEpochNat : (computeEpochAtSlot preset observedBlock.slot).toNat =
      observedBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  refine ⟨observedBlock, Store.block_ok_iff.mp foundBlock, observedNat.symm, ?_⟩
  -- The observed block is of the epoch before the call's, so before the call slot.
  apply UInt64.le_iff_toNat_le.mpr
  have lt : observedBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by omega
  exact Nat.le_of_lt (Nat.lt_of_div_lt_div lt)

/-- At a call that replaces its base, the observed root covers honest heads, barring evidence. -/
private theorem observedRestart_core {Δ limit : ℕ} {anchor : Store preset}
    -- A horizon of epochs and a genesis state `g`.
    {horizon : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The caller `u`, its call events, and the slot of its first call.
    {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the run of calls hold.
    (ctx : CallsCtx (e := e) anchor u events firstSlot limit)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, an up-to-date honest store justified after the anchor has an honest signer.
    (signedAll : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- Up to the limit, honest justified checkpoints, realized or not, agree through `horizon`.
    (agreement : SelectedCheckpointsAgree (e := e) horizon limit ∨
      -- Or cross-store justified evidence holds.
      CrossStoreJustifiedEvidence (e := e) pre limit)
    -- Up to the limit, take an honest finalized checkpoint and an honest store `b`.
    (finality : (∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      -- Take the justified or unrealized justified checkpoint `second` of `b`.
      ∀ second : Checkpoint, (second = ((e.world j).state b).justifiedCheckpoint ∨
        second = ((e.world j).state b).unrealizedJustifiedCheckpoint) →
      -- Suppose the epoch of `second` is no earlier than the finalized epoch.
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch →
      -- Then `b` reads the finalized root as the block of that epoch in the chain of `second`.
      ((e.world j).state b).getCheckpointBlock fork second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root) ∨
      -- Or cross-store direct-safety evidence holds.
      CrossStoreDirectSafetyEvidence (e := e) pre limit)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- A head, a base and a slot.
    {head base : Root} {slot : Slot}
    -- The caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- At that slot, the call with the variables `after` replaces its base.
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    -- Either up-to-date honest heads from the call through the limit extend the observed root.
    HonestHeadsCover (e := e) after.currentEpochObservedJustifiedCheckpoint.root (e.world n).time
      (limit + 1) ∨
    HonestCollision (e := e) limit ∨ CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
    CrossStoreJustifiedEvidence (e := e) pre limit := by
  classical
  obtain ⟨⟨anchored, anchorSlot, anchorBoundary, start⟩, -, slots, positive, long, -, roots, absent,
    caller, anchorBefore, atSlots⟩ := id ctx
  cases i with
  | zero =>
    -- The first call observes the anchor's finalized checkpoint.
    left
    rw [(call_zero long calls).2]
    exact honestHeadsCover_mono (anchor_cover anchored start anchorSlot anchorBoundary absent)
      (Nat.zero_le _) le_rfl
  | succ j =>
    rcases agreement with agree | justified
    swap
    · exact .inr (.inr (.inr justified))
    rcases finality with crossFinal | direct
    swap
    · exact .inr (.inr (.inl direct))
    -- A later call observes an earlier call's unrealized justified checkpoint, of the epoch before.
    obtain ⟨m, -, mBefore, observed, epochSucc, horizonLe, rest⟩ := observedStart pre
      ctx sync admitted fits bounded (.inl agree) (.inl crossFinal) calls nBound slotOk replaces
    rcases rest with ⟨-, later⟩ | collision | justified | direct
    rotate_left
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inr justified))
    · exact .inr (.inr (.inl direct))
    -- Or two honest stores collide by the limit.
    by_cases collision : HonestCollision (e := e) limit
    · exact .inr (.inl collision)
    left
    rw [← observed] at epochSucc horizonLe later
    have mTime : (e.world m).time ≤ limit := by omega
    obtain ⟨slot', begin, slotOk', slotEq, beginOk, timeEq⟩ := atSlots (j + 1) n calls.1
    rw [slotOk, Except.ok.injEq] at slotOk'
    subst slot'
    obtain ⟨observedBlock, callerHeld, observedNat, blockLe⟩ := replaces_facts slotOk replaces
    have callSlotOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch positive replaces.1
    -- The anchor's justified epoch is before the call's.
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    have anchorNat : anchor.justifiedCheckpoint.epoch.toNat <
        (computeEpochAtSlot preset slot).toNat := by
      have before := UInt64.lt_iff_toNat_lt.mp anchorBefore
      rw [anchorRun.justifiedCheckpointOk]
      simp only [computeEpochAtSlot, UInt64.toNat_div] at before ⊢
      have : firstSlot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          slot.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
      omega
    have forward := e.forwardReachable
      (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored)
    -- Coverage, by induction on the time.
    have cover : ∀ T, T ≤ limit + 1 → HonestHeadsCover (e := e)
        after.currentEpochObservedJustifiedCheckpoint.root (e.world n).time T := by
      intro T
      induction T with
      | zero => intro _ earlier _ high; omega
      | succ T ih =>
        intro bound earlier low high w receiver k hd atTime upToDate headOk
        by_cases before : earlier < T
        · exact ih (by omega) earlier low before w receiver k hd atTime upToDate headOk
        have same : earlier = T := by omega
        subst same
        have covers := ih (by omega)
        have kLow : (e.world n).time ≤ (e.world k).time := by omega
        have kHigh : (e.world k).time ≤ limit := by omega
        have headAbove := Store.isAncestor_getHead headOk
        have lower := later w receiver k kLow kHigh upToDate
        by_cases sameEpoch : after.currentEpochObservedJustifiedCheckpoint.epoch =
            ((e.world k).state w).justifiedCheckpoint.epoch
        · -- The same epoch: a receiver's justified checkpoint of that epoch is the observed one.
          have eq := agree u caller w receiver m k mTime kHigh _ _ (.inr observed)
            (.inl rfl) sameEpoch horizonLe
          rw [eq]
          exact headAbove
        -- A later epoch: the justified block descends from the observed one, by its signer.
        --
        -- A later justified checkpoint has an honest signer, putting it above the observed block.
        have laterEpoch : (computeEpochAtSlot preset slot).toNat ≤
            ((e.world k).state w).justifiedCheckpoint.epoch.toNat := by
          have le := UInt64.le_iff_toNat_le.mp lower
          have ne : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat ≠
              ((e.world k).state w).justifiedCheckpoint.epoch.toNat :=
            fun h => sameEpoch (UInt64.toNat_inj.mp h)
          omega
        have early : slot.toNat ≤
            ((e.world k).state w).justifiedCheckpoint.epoch.toNat *
              preset.SLOTS_PER_EPOCH.toNat := by
          have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat laterEpoch
          have := (computeStartSlotAtEpoch_ok_iff.mp callSlotOk).2
          omega
        obtain ⟨current, currentOk, _, _⟩ :=
          (forward k w receiver).slots_le_current slots (UInt64.le_of_eq anchorSlot)
        obtain ⟨v, honest, _, -, msg, sent, data, member, target, before⟩ := signedAll w
          receiver k current (Nat.zero_le _) kHigh upToDate currentOk
          (UInt64.lt_iff_toNat_lt.mpr (by omega))
        obtain ⟨k', -, duty⟩ := e.exists_maySign_of_signed sent member honest
        -- The signer's duty is in the justified epoch, so at or after the call's slot.
        have dutyCopy := duty
        obtain ⟨_, -, -, -, -, made, -⟩ := dutyCopy
        obtain ⟨_, _, _, _, -, -, -, -, dataOk⟩ := made
        have slotLe : slot ≤ data.slot := by
          rw [← target, target_epoch_eq_of_getAttestationData dataOk] at early
          simp only [computeEpochAtSlot, UInt64.toNat_div] at early
          have := Nat.div_mul_le_self data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          exact UInt64.le_iff_toNat_le.mpr (by omega)
        obtain ⟨low', high'⟩ := duty_window_of_slot_le start fits beginOk receiver
          upToDate currentOk honest duty slotLe before
        obtain ⟨justifiedBlock, justifiedKnown⟩ := Store.held_of_isAncestor headAbove
        have descends := (justified_descends_of_duty anchored start anchorSlot
          anchorBoundary roots caller callerHeld nBound covers
          (by omega) receiver atTime ⟨justifiedBlock, justifiedKnown⟩
          ((UInt64.le_iff_toNat_le.mp blockLe).trans early) honest duty target (by omega)
          high').resolve_right collision
        obtain ⟨rootBlock, rootKnown⟩ := Store.held_of_isAncestor descends
        exact Store.isAncestor_trans justifiedKnown rootKnown headAbove
          descends
    exact cover (limit + 1) le_rfl

/-- From the restart through the limit, up-to-date honest heads descend from the observed root. -/
theorem Execution.observedRestart_covers_or_evidence
    -- The delay, the limit, the anchor store, a horizon of epochs and a genesis state `g`.
    {Δ limit : ℕ} {anchor : Store preset} {horizon : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- No two keys of the run derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision pre.legacyKeys)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) limit)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, every held honest state is before the next configured fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) limit)
    -- Up to the limit, each run to a held state meets direct safety's stake floor at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Up to the limit, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Up to the limit, an up-to-date honest store justified after the anchor has an honest signer.
    (signedAll : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- The epoch of the anchor state is before the epoch of the first call's slot.
    (anchorBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- Call `i` is at event `n`, at the start of the caller's slot `firstSlot + i`.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ (e.world n).time = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- A head, a base and a slot.
    {head base : Root} {slot : Slot}
    -- The caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- At that slot, the call with the variables `after` replaces its base.
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    -- Either up-to-date honest heads from the call through the limit extend the observed root.
    HonestHeadsCover (e := e) after.currentEpochObservedJustifiedCheckpoint.root (e.world n).time
      (limit + 1) ∨
    -- Or two honest stores collide by the limit.
    HonestCollision (e := e) limit ∨
    -- Or cross-store direct-safety evidence holds.
    CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
    -- Or cross-store justified evidence holds.
    CrossStoreJustifiedEvidence (e := e) pre limit := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have ctx : CallsCtx (e := e) anchor u events firstSlot limit :=
    ⟨⟨anchored, anchorSlot, anchorBoundary, start⟩, (DirectSafety.run_justified_separated pre
      genesis).1, slots, positive, long, window, roots, absent, caller, anchorBefore, atSlots⟩
  -- Justified checkpoints agree, and finality reads across stores, unless evidence holds.
  exact observedRestart_core pre ctx sync admitted fits bounded signedAll
    (e.selectedCheckpointsAgree_or_evidence
      (keys := keys) anchored start anchorSlot roots absent parameters
      genesis pre heldEarly enough terminal)
    (e.crossStoreFinality_or_evidence
      (keys := keys) anchored start anchorSlot anchorBoundary slots bounded roots
      absent parameters genesis pre heldEarly enough terminal) calls nBound slotOk replaces

/-- At a call replacing its base, the observed root has the call invariant, or evidence holds. -/
private theorem observed_facts [DecidablePred (· ∈ J)] {Δ : ℕ} {anchor : Store preset}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    {pre : Run config checks g ⟨fork, anchorState⟩} {u : ValidatorIndex} {events : List ℕ}
    {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    -- The first call observes the anchor's finalized checkpoint, whose invariant is given.
    (anchorInvariant : ∀ n ∈ events, (e.world n).time ≤ limit →
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n
        anchor.finalizedCheckpoint.root)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- Take a head, a base and a slot.
    {head base : Root} {slot : Slot}
    -- The caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- At that slot, the call with the variables `after` replaces its base.
    (replaces : ((e.world n).state u).ReplacesBase config after head base slot) :
    -- Either the observed root satisfies the call invariant at the call.
    (CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n
        after.currentEpochObservedJustifiedCheckpoint.root ∧
      -- Its block is on every up-to-date honest head from the call through the limit.
      HonestHeadsCover (e := e) after.currentEpochObservedJustifiedCheckpoint.root
        (e.world n).time (limit + 1)) ∨
    -- Or an honest-store collision or one of four kinds of accountable-safety evidence holds.
    Bad (e := e) pre limit := by
  rcases observedRestart_core pre ctx.toCallsCtx ctx.sync ctx.admitted ctx.fits ctx.bounded
      (ctx.anchorEpochOk ▸ ctx.signedAll) (.inl good.agree) (.inl good.finality) calls nBound
      slotOk replaces with coverAll | collision | direct | justified
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inl direct)))
  · exact .inr (.inr (.inr (.inr (.inl justified))))
  refine .inl ⟨?_, coverAll⟩
  cases i with
  | zero =>
    -- The first call observes the anchor's finalized checkpoint.
    rw [(call_zero ctx.long calls).2]
    exact anchorInvariant n (List.mem_of_getElem? calls.1) nBound
  | succ j =>
    obtain ⟨slot', begin, slotOk', -, beginOk, timeEq⟩ := ctx.atSlots (j + 1) n calls.1
    rw [slotOk, Except.ok.injEq] at slotOk'
    subst slot'
    obtain ⟨observedBlock, callerHeld, observedNat, -⟩ := replaces_facts slotOk replaces
    have callSlotOk := computeStartSlotAtEpoch_of_isStartSlotAtEpoch ctx.positive replaces.1
    refine ⟨?_, ?_, ?_⟩
    · -- From the next slot.
      intro slot2 next following slotOk2 nextOk followingOk
      rw [slotOk, Except.ok.injEq] at slotOk2
      subst slot2
      have nextNat := (addChecked_ok_iff.mp nextOk).2
      simp only [UInt64.toNat_one] at nextNat
      obtain ⟨start', startOk', -, startLe⟩ := exists_timeAtSlotMs_of_le
        (UInt64.le_iff_toNat_le.mpr (by omega) : slot ≤ next) followingOk
      rw [beginOk, Except.ok.injEq] at startOk'
      subst start'
      have := UInt64.le_iff_toNat_le.mp startLe
      intro earlier low high
      exact coverAll earlier (by omega) high
    · -- The observed block is its own recent historical root, covered from the epoch start.
      intro epoch rootEpoch epochOk2 rootEpochOk near
      obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk2
      refine ⟨_, rootEpoch, slot, begin,
        Store.isAncestor_self (node := ⟨after.currentEpochObservedJustifiedCheckpoint.root,
          .pending⟩) callerHeld, rootEpochOk, near, callSlotOk, beginOk, ?_⟩
      rw [← timeEq]
      exact coverAll
    · -- The observed block is not of the current epoch.
      intro epoch epochOk2 rootEpochOk
      exfalso
      obtain rfl := Store.getCurrentStoreEpoch_eq slotOk epochOk2
      obtain ⟨found, foundHeld, rootEq⟩ := found_of_blockEpoch rootEpochOk
      rw [callerHeld, Option.some.injEq] at foundHeld
      subst foundHeld
      have := congrArg UInt64.toNat rootEq
      omega

/-! ## The call step

A call keeps the call invariant, given the invariant at every earlier call.
-/

/-- One call of one honest validator keeps the call invariant, given it at every earlier call. -/
private theorem Execution.callInvariant_step [DecidablePred (· ∈ J)] {Δ : ℕ}
    -- The anchor store, the limit, the horizon, the anchor epoch, `pre`, the caller and its events.
    {anchor : Store preset} {limit : ℕ} {horizon anchorEpoch : Epoch}
    {g : ForkedBeaconState preset} {pre : Run config checks g ⟨fork, anchorState⟩}
    {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- The premises of the call step that do not depend on the call hold.
    (ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot)
    -- The facts that the walk reads hold up to the limit.
    (good : Good (e := e) horizon limit)
    -- The fork is before PQ: the walk reads the keys of the run before PQ.
    (early : fork < .pq)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (nBound : (e.world n).time ≤ limit)
    -- The call meets the obligations that the rule does not check.
    (obligations : CallObligations (e := e) 0 limit u optimistic n fcr after)
    -- The root that each earlier call stores satisfies the call invariant at that call.
    (earlier : ∀ i' < i, ∀ n' fcr' after',
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i' n' fcr' after' →
      CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n'
        after'.confirmedRoot) :
    -- Either the root that the call stores satisfies the call invariant at the call.
    CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot ∨
      -- Or an honest-store collision or one of four kinds of accountable-safety evidence holds.
      Bad (e := e) pre limit := by
  have keys := pre.not_legacyKeyCollision_of_lt_pq early
  have anchorFacts := anchor_facts ctx
  have member : n ∈ events := List.mem_of_getElem? calls.1
  obtain ⟨head, slot, start0, headOk, slotOk, selects, result⟩ :=
    Store.onFastConfirmation_checked calls.2.2
  -- The start is the previous call's stored root, the finalized root or the observed justified one.
  --
  -- Each start keeps the invariant, and the walk from the head to the start then keeps it too.
  --
  -- The selected start keeps the invariant and, for a walk, covers from the call on.
  have startFacts : (CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start0 ∧
      HonestHeadsCover (e := e) start0 (e.world n).time (limit + 1)) ∨
      Bad (e := e) pre limit ∨
      (start0 = ((e.world n).state u).finalizedCheckpoint.root ∧
        CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start0 ∧
        (((e.world n).state u).finalizedCheckpoint = anchor.finalizedCheckpoint →
          HonestHeadsCover (e := e) start0 (e.world n).time (limit + 1))) := by
    obtain ⟨base, baseCase, startCase⟩ := selects
    rcases startCase with ⟨rfl, _⟩ | ⟨rfl, replaces⟩
    · rcases baseCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl (carried_facts ctx calls nBound earlier)
      · refine .inr (.inr ⟨rfl, finalized_invariant ctx good anchorFacts member nBound,
          fun same => ?_⟩)
        rw [same]
        exact (anchorFacts n member nBound).2
    · rcases observed_facts ctx good (fun n member bound => (anchorFacts n member bound).1) calls
          nBound slotOk replaces with facts | bad
      · exact .inl facts
      · exact .inr (.inl bad)
  -- The call's stored root is its start, or a root on the walk from its head to that start.
  rcases result with same | ⟨-, checked, source, chain, later, sourceOk, walked,
    confirmedAll⟩
  · -- No walk: the stored root is the selected start.
    rw [same]
    rcases startFacts with facts | bad | ⟨_, inv, _⟩
    · exact .inl facts.1
    · exact .inr bad
    · exact .inl inv
  -- The source checkpoint is at most the current epoch, which is within the horizon.
  have forward := ctx.toCallsCtx.forward n
  have anchorLe : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq ctx.anchorSlot
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have nowLe := UInt64.le_iff_toNat_le.mp (ctx.bounded u ctx.caller n _ nBound epochOk)
  have sourceLe : after.currentEpochObservedJustifiedCheckpoint.epoch.toNat ≤
      (computeEpochAtSlot preset slot).toNat := by
    rcases call_observed_origin ctx.toCallsCtx calls with anchorCase | ⟨-, m, -, -,
        earlier, current, -, -, earlierOk, currentOk, -, epochLt, same⟩
    · -- The anchor's finalized epoch is at most the store's justified epoch, so its current one.
      obtain ⟨anchorRun⟩ := getForkchoiceStore_ok ctx.anchored
      rw [anchorCase, anchorRun.finalizedCheckpointOk]
      exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans forward.reachable.anchor_le_finalized
        (UInt64.le_trans (forward.reachable.finalized_le_justified ctx.sound)
          (forward.justified_epoch_le_current ctx.sound ctx.slots anchorLe epochOk).1))
    · -- An earlier call's unrealized justified epoch is at most its own, earlier, epoch.
      rw [same]
      obtain rfl : current = slot := Except.ok.inj (currentOk.symm.trans slotOk)
      have earlierEpochOk : ((e.world m).state u).getCurrentStoreEpoch config =
          .ok (computeEpochAtSlot preset earlier) := by
        simp [Store.getCurrentStoreEpoch, earlierOk, bind, Except.bind, pure, Except.pure]
      have := UInt64.le_iff_toNat_le.mp ((ctx.toCallsCtx.forward m).justified_epoch_le_current
        ctx.sound ctx.slots anchorLe earlierEpochOk).2
      have := UInt64.lt_iff_toNat_lt.mp epochLt
      omega
  -- So the source of balances is a state of the anchor's fork.
  obtain ⟨source, rfl⟩ := forward.reachable.checkpointState_of_fork
    (fun next scheduled => by have := forkWindow next scheduled; omega)
    (Store.checkpointState_ok_iff.mp sourceOk)
  -- A walk: the start's facts, then the walk's inputs, holding, coverage and invariant.
  have startBoth : (CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n start0 ∧
      HonestHeadsCover (e := e) start0 (e.world n).time (limit + 1)) ∨
      Bad (e := e) pre limit := by
    rcases startFacts with facts | bad | ⟨rfl, inv, covers⟩
    · exact .inl facts
    · exact .inr bad
    · exact .inl ⟨inv, covers (finalized_start_anchor ctx nBound checked)⟩
  rcases startBoth with ⟨startInv, startCovers⟩ | bad
  swap
  · exact .inr bad
  have inputs := walk_inputs ctx calls nBound headOk slotOk selects checked sourceOk walked
    confirmedAll obligations startInv forkWindow
  rcases walk_holds
      (keys := keys) ctx calls nBound headOk slotOk selects checked sourceOk walked
      confirmedAll obligations forkWindow with holds | bad
  swap
  · exact .inr bad
  have onChainAll := sourceOnParentChain_of_walk ctx.toAnchorCtx ctx.sound
    ctx.slots ctx.positive ctx.long ctx.window ctx.roots ctx.absent
    ctx.caller ctx.anchorEpochBefore ctx.atSlots calls nBound headOk slotOk selects checked walked
  -- Each walked member is covered from the call to the horizon, from the coverage of its parent.
  rcases walkMembers_cover
      (keys := keys) ctx good forkWindow calls nBound headOk slotOk selects checked sourceOk
      walked confirmedAll obligations startInv startCovers inputs holds onChainAll with covers | bad
  swap
  · exact .inr bad
  exact .inl (walk_invariant ctx calls headOk slotOk checked walked confirmedAll startInv inputs
    (covers after.confirmedRoot (by simp)))

/-- Every event of a run of calls starts no later than the slot after the last event. -/
private theorem time_le_following {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    -- Call `i` is at event `n`, at the start of the caller's slot `firstSlot + i`.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    -- The last event `n`, its slot, the next slot and the start time of that next slot.
    {n : ℕ} {slot next : Slot} {following : UInt64}
    -- The event `n` is the last of the run.
    (lastEvent : events.getLast? = some n)
    -- At that event, the caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The slot `next` is the one after `slot`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- Any event `m` of the run, at index `i`.
    {i m : ℕ} (event : events[i]? = some m) :
    -- That event is at or before `following`.
    (e.world m).time ≤ following.toNat := by
  have lastAt : events[events.length - 1]? = some n := by
    rw [← List.getLast?_eq_getElem?]; exact lastEvent
  obtain ⟨slotL, -, slotOkL, slotEqL, -, -⟩ := atSlots _ _ lastAt
  rw [slotOk] at slotOkL
  cases slotOkL
  obtain ⟨slotI, beginI, -, slotEqI, beginOkI, timeEqI⟩ := atSlots _ _ event
  have iLt : i < events.length := (List.getElem?_eq_some_iff.mp event).1
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  have le : slotI ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
  rw [beginOkI] at startOk
  cases startOk
  rw [timeEqI]
  exact UInt64.le_iff_toNat_le.mp startLe

/-- The run's premises give the call step's premises and the walk's facts, or evidence holds. -/
private theorem Execution.stepCtx_good_of_run [DecidablePred (· ∈ J)] {Δ : ℕ}
    {anchor : Store preset}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (bls : checks = .bls)
    -- The genesis time of the anchor state, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three epochs.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas only, an assumption on the anchor: its registry leaves room for the deposits.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        -- The room covers a full deposit pass in each epoch through the one after the horizon.
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states by the limit bound each weak-head weight by 2·10^17 Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Twice `CONFIRMATION_BYZANTINE_THRESHOLD` is at most 100 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e limit)
    -- Up to the limit, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- `EFFECTIVE_BALANCE_INCREMENT` is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no honest validator is slashed in a state that an honest store counts.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Up to the limit, each honest checkpoint state has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- Up to the limit, each run to a held state meets direct safety's stake floor at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Up to the limit, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Up to the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the run before Altair: each call's justification is pinned.
    (pinned : ¬ .altair ≤ fork →
      JustifiedPinned (e := e) anchorEpoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and preset facts.
    (pinOrGuard : .altair ≤ fork →
      -- Each call's justification is pinned.
      JustifiedPinned (e := e) anchorEpoch 0 0 limit ∨
        -- Or the guard holds, which gives the pin with the preset facts and the other premises.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption the anchor store does not check: the latest header has the block's slot.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      -- The header also has the anchor block's proposer, parent root and body root.
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Another assumption the anchor store does not check: the header's state root is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- Up to the limit, Byzantine stake is under two thirds in counted states after `anchorEpoch`.
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 limit)
    -- The fork is before PQ: the quorum drift bound reads the pending deposits before PQ.
    (early : fork < .pq)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE`.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, a call's target with an honest quorum is included by the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- Up to the limit, for a head with an old block, the rule's committees hold each target voter.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ referenceSlot finish : Slot, limit ≤ (e.world m).time ∧
      UpToDate config checks sources (e.world m).time ((e.world m).view x)
        ((e.world m).state x) ∧
      ((e.world m).state x).getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is also after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- At each call event, the caller's store is up to date.
    (upToDate : ∀ n ∈ events, UpToDate config checks sources (e.world n).time
      ((e.world n).view u) ((e.world n).state u))
    -- The calls are at consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat) :
    -- Either the premises of the call step that do not depend on the call hold.
    (StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot ∧
      -- And the facts that the walk reads hold up to the limit.
      Good (e := e) horizon limit) ∨ Bad (e := e) pre limit := by
  -- Honest stores hold only states before the next fork, from the horizon.
  have heldEarly := e.heldStatesBeforeUpgrade_of_bounded anchored start anchorSlot slots
    fit.positive forkWindow bounded
  -- Honest validators sign each justified checkpoint after the anchor's epoch.
  have afterAnchor : getCurrentEpoch anchorState ≤ anchorEpoch := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    rw [← anchorEpochOk, anchorRun.justifiedCheckpointOk]
    exact UInt64.le_refl _
  have keys := pre.not_legacyKeyCollision_of_lt_pq early
  -- The Byzantine bound buys the honest signer of each later justification.
  have signedAll := Execution.justifiedHonestlySigned anchored start anchorSlot anchorHeader
    anchorZero slots parameters delay genesis pre keys roots absent heldEarly bounded enough
    terminal afterAnchor byzantine
  -- Or an honest-store collision or one of four kinds of accountable-safety evidence holds.
  by_cases bad : Bad (e := e) pre limit
  · exact .inr bad
  -- From Gloas the room through the epoch after the horizon covers the horizon.
  have roomHorizon : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon :=
    fun gloas => by
      have wide := room gloas
      unfold AnchorRegistryRoom
      have := Nat.mul_le_mul_left preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
        (show horizon.toNat - (getCurrentEpoch anchorState).toNat ≤
          horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat by omega)
      omega
  -- From Altair, the voters of each call pin its justification.
  have pinnedRun : JustifiedPinned (e := e) anchorEpoch 0 0 limit := by
    by_cases window : .altair ≤ fork
    · rcases pinOrGuard window with held | ⟨guarded, facts⟩
      · exact held
      -- Without evidence, each honest finalized checkpoint is on each honest justified chain.
      have finality := (e.crossStoreFinality_or_evidence (keys := keys)
        anchored start anchorSlot anchorBoundary slots bounded roots absent parameters genesis pre
        heldEarly enough terminal).resolve_right
        fun evidence => bad (.inr (.inr (.inl evidence)))
      exact justifiedPinned_of_setting bls anchored start anchorSlot anchorEpochOk anchorHeader
        anchorZero parameters delay genesis pre roots absent bounded enough terminal unslashed
        (fun a ha b hb i j ti tj => finality a ha b hb i j ti tj _ (.inl rfl)) guarded window early
        room forkWindow band caps exitWindow maxAligned long facts
    · exact pinned window
  have positive := fit.positive
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have incrementPositive := band.1
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have ctx : StepCtx (e := e) pre Δ anchor limit horizon anchorEpoch u events firstSlot :=
    { bls, anchorGenesis, sync, slots, positive, minLookahead, exitWindow, ring,
      room := roomHorizon, weights,
      supply,
      admitted, half, long, window, maxAligned, incrementPositive, votes, fits, prompt,
      windows, fit, anchored, sound, anchorSlot, anchorBoundary, start,
      anchorEpochOk, increment, bounded, roots, unslashed, ceiling, scoreFits, parameters,
      genesis, enough, terminal, absent, pinned := pinnedRun, signedAll,
      included, stale, reference, caller,
      confirmationEpoch, anchorEpochBefore, upToDate, atSlots }
  -- Honest justified checkpoints agree, or the cross-store justified evidence holds.
  rcases e.selectedCheckpointsAgree_or_evidence
      (keys := keys) anchored start anchorSlot roots absent parameters
      genesis pre heldEarly enough terminal with agree | evidence
  swap
  · exact .inr (.inr (.inr (.inr (.inl evidence))))
  -- Each store's finalized checkpoint is on the chain of each justified one, or evidence holds.
  rcases e.crossStoreFinality_or_evidence
      (keys := keys) anchored start anchorSlot anchorBoundary slots bounded
      roots absent parameters genesis pre heldEarly enough terminal with finality | evidence
  swap
  · exact .inr (.inr (.inr (.inl evidence)))
  -- Honest stores agree on blocks, or two collide.
  rcases e.blocksAgree_or_collision limit with blocks | collision
  swap
  · exact .inr (.inl collision)
  -- The stake of each call's voters drifts by at most the call's reserve.
  have quorum : QuorumDriftWithin (e := e) horizon limit := by
    subst bls
    have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
      have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow
      omega
    exact e.quorumDriftWithin anchored start anchorSlot slots positive genesis pre roomHorizon
      early delay forkWindow bounded maxLookahead band withdrawDelay caps activation
  exact .inl ⟨ctx, agree, finality, blocks, quorum⟩

/-- Each call of an honest validator by the limit keeps the call invariant, or evidence holds. -/
theorem Execution.callInvariant_of_run [DecidablePred (· ∈ J)] {Δ : ℕ} {anchor : Store preset}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (bls : checks = .bls)
    -- The genesis time of the anchor state, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three epochs.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas only, an assumption on the anchor: its registry leaves room for the deposits.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        -- The room covers a full deposit pass in each epoch through the one after the horizon.
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states by the limit bound each weak-head weight by 2·10^17 Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Twice `CONFIRMATION_BYZANTINE_THRESHOLD` is at most 100 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e limit)
    -- Up to the limit, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- `EFFECTIVE_BALANCE_INCREMENT` is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no honest validator is slashed in a state that an honest store counts.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Up to the limit, each honest checkpoint state has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- Up to the limit, each run to a held state meets direct safety's stake floor at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Up to the limit, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Up to the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the run before Altair: each call's justification is pinned.
    (pinned : ¬ .altair ≤ fork →
      JustifiedPinned (e := e) anchorEpoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and preset facts.
    (pinOrGuard : .altair ≤ fork →
      -- Each call's justification is pinned.
      JustifiedPinned (e := e) anchorEpoch 0 0 limit ∨
        -- Or the guard holds, which gives the pin with the preset facts and the other premises.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption the anchor store does not check: the latest header has the block's slot.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      -- The header also has the anchor block's proposer, parent root and body root.
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Another assumption the anchor store does not check: the header's state root is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- Up to the limit, Byzantine stake is under two thirds in counted states after `anchorEpoch`.
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 limit)
    -- The fork is before PQ: the quorum drift bound reads the pending deposits before PQ.
    (early : fork < .pq)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE`.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, a call's target with an honest quorum is included by the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- Up to the limit, for a head with an old block, the rule's committees hold each target voter.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ referenceSlot finish : Slot, limit ≤ (e.world m).time ∧
      UpToDate config checks sources (e.world m).time ((e.world m).view x)
        ((e.world m).state x) ∧
      ((e.world m).state x).getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is also after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- At each call event, the caller's store is up to date.
    (upToDate : ∀ n ∈ events, UpToDate config checks sources (e.world n).time
      ((e.world n).view u) ((e.world n).state u))
    -- The calls are at consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    -- Each call meets its obligations; only calls up to this one are read, so the run may end here.
    (obligations : ∀ i n fcr after,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      CallObligations (e := e) 0 limit u optimistic n fcr after)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (bound : (e.world n).time ≤ limit) :
    -- Either the root that the call stores satisfies the call invariant at the call.
    CallInvariant (e := e) 0 limit anchor.finalizedCheckpoint.root u n after.confirmedRoot ∨
      -- Or an honest-store collision or one of four kinds of accountable-safety evidence holds.
      Bad (e := e) pre limit := by
  rcases e.stepCtx_good_of_run pre bls anchorGenesis sync slots minLookahead exitWindow ring
      room weights supply admitted half long maxAligned votes fits prompt windows fit anchored
      anchorSlot anchorBoundary start anchorEpochOk increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent pinned pinOrGuard anchorHeader
      anchorZero delay byzantine early band withdrawDelay caps activation forkWindow
      included stale reference caller confirmationEpoch anchorEpochBefore upToDate atSlots with
    ⟨ctx, good⟩ | bad
  swap
  · exact .inr bad
  by_cases bad : Bad (e := e) pre limit
  · exact .inr bad
  refine .inl ?_
  -- The call invariant holds at every call by the limit, by strong induction on the index.
  induction i using Nat.strong_induction_on generalizing n fcr after with
  | _ i earlier =>
    rcases e.callInvariant_step ctx good early forkWindow calls bound
      (obligations i n fcr after calls)
      -- The run's calls are ordered in time, so an earlier call is also by the limit.
      (fun i' lt n' fcr' after' prev => earlier i' lt prev
        (Nat.le_trans (Nat.le_of_lt (call_order ctx.toCallsCtx prev.1 calls.1 lt).2) bound)) with
      holds | evidence
    · exact holds
    · exact absurd evidence bad

/-- Each member of a one-confirmed segment of a call's head chain is covered, or evidence holds. -/
theorem Execution.segmentMembers_cover_of_run [DecidablePred (· ∈ J)] {Δ : ℕ}
    {anchor : Store preset}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (bls : checks = .bls)
    -- The genesis time of the anchor state, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three epochs.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas only, an assumption on the anchor: its registry leaves room for the deposits.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        -- The room covers a full deposit pass in each epoch through the one after the horizon.
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states by the limit bound each weak-head weight by 2·10^17 Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Twice `CONFIRMATION_BYZANTINE_THRESHOLD` is at most 100 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e limit)
    -- Up to the limit, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- `EFFECTIVE_BALANCE_INCREMENT` is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no honest validator is slashed in a state that an honest store counts.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Up to the limit, each honest checkpoint state has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- Up to the limit, each run to a held state meets direct safety's stake floor at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Up to the limit, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Up to the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the run before Altair: each call's justification is pinned.
    (pinned : ¬ .altair ≤ fork →
      JustifiedPinned (e := e) anchorEpoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and preset facts.
    (pinOrGuard : .altair ≤ fork →
      -- Each call's justification is pinned.
      JustifiedPinned (e := e) anchorEpoch 0 0 limit ∨
        -- Or the guard holds, which gives the pin with the preset facts and the other premises.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption the anchor store does not check: the latest header has the block's slot.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      -- The header also has the anchor block's proposer, parent root and body root.
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Another assumption the anchor store does not check: the header's state root is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- Up to the limit, Byzantine stake is under two thirds in counted states after `anchorEpoch`.
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 limit)
    -- The fork is before PQ: the quorum drift bound reads the pending deposits before PQ.
    (early : fork < .pq)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE`.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, a call's target with an honest quorum is included by the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- Up to the limit, for a head with an old block, the rule's committees hold each target voter.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ referenceSlot finish : Slot, limit ≤ (e.world m).time ∧
      UpToDate config checks sources (e.world m).time ((e.world m).view x)
        ((e.world m).state x) ∧
      ((e.world m).state x).getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is also after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- At each call event, the caller's store is up to date.
    (upToDate : ∀ n ∈ events, UpToDate config checks sources (e.world n).time
      ((e.world n).view u) ((e.world n).state u))
    -- The calls are at consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call of index `i` at event `n` takes the rule's store from `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- That event is by the limit.
    (bound : (e.world n).time ≤ limit)
    -- Take the call's head and slot, the base, the balance source and the walk's two parts.
    {head : ForkChoiceNode} {slot : Slot} {base : Root} {source : BeaconState preset fork}
    {members later : List Root}
    -- The caller's head at the call is `head`.
    (headOk : ((e.world n).state u).getHead config fork = .ok head)
    -- The caller reads the current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The balance source is the state of the call's observed justified checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState
      after.currentEpochObservedJustifiedCheckpoint = .ok ⟨fork, source⟩)
    -- The members lie on the head's chain, from just above a recent base, oldest first.
    (walked : ((e.world n).state u).getAncestorRoots head.root base = .ok (members ++ later))
    -- Each member passes the call's one-confirmation test, read with the balance source.
    (confirmedAll : ∀ member ∈ members,
      ((e.world n).state u).isOneConfirmed config (optimistic n) head.root source
        (((e.world n).state u).tallyVotes fork source) member = .ok true)
    -- An assumption on the run: the obligations of each member, as for a walked member.
    (obligations : ∀ member ∈ members,
      MemberObligations (e := e) u n head.root after.currentEpochObservedJustifiedCheckpoint source
        slot member limit)
    -- The observed checkpoint is on each member's parent chain, at most two epochs before it.
    (onChainAll : ∀ member ∈ members,
      ∀ (block : BeaconBlock preset fork) (parent : ForkedBeaconBlock preset),
      ((e.world n).state u).block member = .ok ⟨fork, block⟩ →
      ((e.world n).state u).block block.parentRoot = .ok parent →
      SourceOnParentChain ((e.world n).state u) fork after.currentEpochObservedJustifiedCheckpoint
        block.parentRoot parent)
    -- Take a historical block, two epochs, and the first slot and time of the call's epoch.
    {historical : Root} {epoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    -- The historical block is at or below the base.
    (historicalBelow : ((e.world n).state u).isAncestor fork ⟨base, .pending⟩
      ⟨historical, .pending⟩ = .ok true)
    -- The caller's current epoch is `epoch`.
    (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch)
    -- The historical block's epoch is `historicalEpoch`.
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    -- The historical block, and so the base, is of the epoch before the call's or a later one.
    (near : epoch.toNat ≤ historicalEpoch.toNat + 1)
    -- The call's epoch starts at slot `epochStart`.
    (epochStartOk : computeStartSlotAtEpoch preset epoch = .ok epochStart)
    -- That slot starts at time `epochStartTime`.
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    -- The historical block covers honest heads from the start of the call's epoch to the call.
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    -- The base covers honest heads from the call through the limit.
    (baseCovers : HonestHeadsCover (e := e) base (e.world n).time (limit + 1))
    -- Each member is viable at each time `T` from the call to the limit, once all are covered.
    (viable : ∀ T, (e.world n).time ≤ T → T ≤ limit →
      -- Every member covers honest heads from the call to before time `T`.
      (∀ member ∈ members, HonestHeadsCover (e := e) member (e.world n).time T) →
      -- Each member is then viable at `T`, with a justified epoch at most `epoch` in the tree case.
      ∀ member ∈ members, RootViableAt (e := e) member T epoch) :
    -- Either every member covers honest heads from the call through the limit.
    (∀ member ∈ members, HonestHeadsCover (e := e) member (e.world n).time (limit + 1)) ∨
      -- Or an honest-store collision or one of four kinds of accountable-safety evidence holds.
      Bad (e := e) pre limit := by
  rcases e.stepCtx_good_of_run pre bls anchorGenesis sync slots minLookahead exitWindow ring
      room weights supply admitted half long maxAligned votes fits prompt windows fit anchored
      anchorSlot anchorBoundary start anchorEpochOk increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent pinned pinOrGuard anchorHeader
      anchorZero delay byzantine early band withdrawDelay caps activation forkWindow
      included stale reference caller confirmationEpoch anchorEpochBefore upToDate atSlots with
    ⟨ctx, good⟩ | bad
  · exact segmentMembers_cover (keys := pre.not_legacyKeyCollision_of_lt_pq early)
      ctx good forkWindow calls bound headOk slotOk sourceOk walked
      confirmedAll obligations onChainAll historicalBelow epochOk historicalEpochOk near
      epochStartOk epochStartTimeOk historyCovers baseCovers viable
  · exact .inr bad

/-- An honest caller's last confirmed root covers honest heads, or collision or evidence holds. -/
theorem Execution.confirmedRoot_covers [DecidablePred (· ∈ J)] {Δ : ℕ} {anchor : Store preset}
    {limit : ℕ} {horizon anchorEpoch : Epoch} {g : ForkedBeaconState preset}
    -- A run `pre` leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The execution verifies signatures with BLS, as the pulled-up head state of the rule does.
    (bls : checks = .bls)
    -- The genesis time of the anchor state, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The execution is synchronous with delay `Δ`.
    (sync : e.Synchronous Δ)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- `MIN_SEED_LOOKAHEAD` is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three epochs.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- There are more than `MIN_SEED_LOOKAHEAD + 3` epochs of RANDAO mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas only, an assumption on the anchor: its registry leaves room for the deposits.
    (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
        -- The room covers a full deposit pass in each epoch through the one after the horizon.
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, a configuration fact.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, honest justified states by the limit bound each weak-head weight by 2·10^17 Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- Up to the limit, validated delayed blocks pass the receiver's remaining block checks.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Twice `CONFIRMATION_BYZANTINE_THRESHOLD` is at most 100 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The maximum effective balances of the preset are aligned, as they are on mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to the limit, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e limit)
    -- Up to the limit, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The slot of the anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each honest store starts from that store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- `EFFECTIVE_BALANCE_INCREMENT` is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no honest validator is slashed in a state that an honest store counts.
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    -- Up to the limit, each honest checkpoint state has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- Up to the limit, each run to a held state meets direct safety's stake floor at `horizon`.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Up to the limit, eligible held terminal states have stake above three halves of an increment.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- Up to the limit, no honest store holds the anchor's parent.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the run before Altair: each call's justification is pinned.
    (pinned : ¬ .altair ≤ fork →
      JustifiedPinned (e := e) anchorEpoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and preset facts.
    (pinOrGuard : .altair ≤ fork →
      -- Each call's justification is pinned.
      JustifiedPinned (e := e) anchorEpoch 0 0 limit ∨
        -- Or the guard holds, which gives the pin with the preset facts and the other premises.
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption the anchor store does not check: the latest header has the block's slot.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      -- The header also has the anchor block's proposer, parent root and body root.
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Another assumption the anchor store does not check: the header's state root is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The inclusion delay is positive on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- Up to the limit, Byzantine stake is under two thirds in counted states after `anchorEpoch`.
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 limit)
    -- The fork is before PQ: the quorum drift bound reads the pending deposits before PQ.
    (early : fork < .pq)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- `MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE`.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, a call's target with an honest quorum is included by the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- Up to the limit, for a head with an old block, the rule's committees hold each target voter.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ referenceSlot finish : Slot, limit ≤ (e.world m).time ∧
      UpToDate config checks sources (e.world m).time ((e.world m).view x)
        ((e.world m).state x) ∧
      ((e.world m).state x).getCurrentSlot config = .ok referenceSlot ∧
      subChecked referenceSlot 1 = .ok finish)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is also after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- At each call event, the caller's store is up to date.
    (upToDate : ∀ n ∈ events, UpToDate config checks sources (e.world n).time
      ((e.world n).view u) ((e.world n).state u))
    -- The calls are at consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {last : FastConfirmationStore}
    -- The calls at all the events, from the rule's first store, end with the store `last`.
    (folded : (events.map fun n => ((e.world n).state u, optimistic n)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr)
        (getFastConfirmationStore anchor) =
        .ok last)
    -- Each call assumes its obligations.
    (obligations : ∀ i n fcr after,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after →
      CallObligations (e := e) 0 limit u optimistic n fcr after)
    {n : ℕ} {slot next : Slot} {following : UInt64}
    -- The last call is at event `n`.
    (lastEvent : events.getLast? = some n)
    -- The caller reads the current slot `slot` there.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    -- The slot after it is `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The slot `next` starts at time `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following)
    -- That time is at most the limit.
    (followingLe : following.toNat ≤ limit) :
    -- Either honest heads descend from the last confirmed root from `following` through the limit.
    HonestHeadsCover (e := e) last.confirmedRoot following.toNat (limit + 1) ∨
      -- Or two honest stores collide by the limit, or historical direct-safety evidence holds.
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      -- Or cross-store direct-safety evidence holds.
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      -- Or cross-store justified evidence holds.
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        -- Or held-state finality evidence holds.
        HeldStateFinalityEvidence (e := e) pre limit := by
  have timeLe : ∀ i m, events[i]? = some m → (e.world m).time ≤ limit := fun i m event =>
    Nat.le_trans (time_le_following atSlots lastEvent slotOk nextOk followingOk event)
      followingLe
  -- The last call is the last step of the run of calls.
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp lastEvent
  rw [List.map_append, List.foldlM_append] at folded
  cases prefixOk : (ys.map fun n => ((e.world n).state u, optimistic n)).foldlM
      (fun fcr call => call.1.onFastConfirmation config call.2 fcr)
        (getFastConfirmationStore anchor) with
  | error fault => simp [prefixOk, bind, Except.bind] at folded
  | ok fcr =>
    simp only [prefixOk, bind, Except.bind, List.map_cons, List.map_nil, List.foldlM_cons,
      List.foldlM_nil] at folded
    have callOk :
        ((e.world n).state u).onFastConfirmation config (optimistic n) fcr = .ok last := by
      cases called : ((e.world n).state u).onFastConfirmation config (optimistic n) fcr with
      | error fault => simp [called] at folded
      | ok after => simpa [called, pure, Except.pure] using folded
    have calls : CallAt (e := e) u optimistic (ys ++ [n]) (getFastConfirmationStore anchor)
        ys.length n fcr last := ⟨by simp, by simpa using prefixOk, callOk⟩
    -- The cover of the last root is the first clause of the call invariant at the last call.
    rcases e.callInvariant_of_run pre bls anchorGenesis sync slots minLookahead exitWindow ring
      room weights supply admitted half long maxAligned votes fits prompt windows fit anchored
      anchorSlot anchorBoundary start anchorEpochOk increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent pinned pinOrGuard anchorHeader
      anchorZero delay byzantine early band withdrawDelay caps activation forkWindow
      included stale reference caller confirmationEpoch anchorEpochBefore upToDate atSlots
      obligations calls (timeLe _ _ calls.1) with
      holds | bad
    · exact .inl (holds.1 slot next following slotOk nextOk followingOk)
    · exact .inr bad

end EthLib.Consensus.Models.Network
