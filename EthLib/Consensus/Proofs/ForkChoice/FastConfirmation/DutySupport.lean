module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Contexts
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Honest duty votes support a previously safe prefix

Signed-message provenance constrains the latest accepted vote, not just the delivered duty vote.

The safe interval follows the head-chain condition of [arXiv 2405.00549v4, Lemma 2][fcr].

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A latest honest vote supports a block that the voter's heads at its deadlines descend from.

It assumes that honest stores agree on the blocks they both hold. -/
theorem Execution.mem_supportersOf_of_latest_of_agree {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor, and `last` bounds the times read.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- The voter `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ}
    -- A latest message.
    {message : LatestMessage fork}
    -- At event `k`, the receiver's store holds that message as the latest one of `v`.
    (latest : ((e.world k).state w).latestMessages[v]? = some message)
    -- The receiver's store does not count `v` as an equivocator.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The fork's attestation deadline is `due`, into the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline falls before the end of the slot.
    (inSlot : due < config.SLOT_DURATION_MS) {root : Root}
    -- At each signed origin's deadline before `k`, the voter's up-to-date head is on `root`.
    (safe : ∀ (attestation : Attestation preset fork) (signedIn : Message preset fork) n head,
      message = LatestMessage.ofAttestation attestation → signedIn ∈ (e.world k).view w →
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock signedIn →
      IsAttestationDeadline fork config genesisTimeMs attestation.data.slot (e.world n).time →
      (e.world n).time < (e.world k).time →
      UpToDate config checks sources (e.world n).time ((e.world n).view v)
        ((e.world n).state v) →
      ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true)
    -- The block of `root`.
    {rootBlock : BeaconBlock preset fork}
    -- The receiver's store holds that block at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The block is at or after the slot of the anchor block.
    (aboveAnchor : anchorBlock.slot ≤ rootBlock.slot) {state : BeaconState preset fork}
    -- The voter is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- Honest stores up to `last` hold the same block at each root they both hold.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    v ∈ ((e.world k).state w).supportersOf state { root } := by
  obtain ⟨attestation, m, seen, rfl, signed, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver latest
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
  have supported := safe attestation m n head rfl seen signed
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
    (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) k w receiver
  obtain ⟨tip, tipKnown, _⟩ := origin.voted
  have descends := Store.isAncestor_of_same_blocks reached
    (agree v honest w receiver n k ((e.monotone_time earlier.le).trans bounded) bounded)
    sourceKnown aboveAnchor ⟨tip, dataRoot ▸ tipKnown⟩ supported
  -- The voter's head is the voted block; from Gloas only its root counts toward a pending node.
  have votedDescends : ((e.world k).state w).isAncestor
      ⟨attestation.data.beaconBlockRoot, .pending⟩ ⟨root, .pending⟩ = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · rw [Store.isAncestor_head_pending gloas] at descends
      simpa [dataRoot] using descends
    · have pending := Store.getHead_pending (Nat.lt_of_not_le gloas) headOk
      have headEq : head = ⟨attestation.data.beaconBlockRoot, .pending⟩ := by
        cases head
        simp_all
      rwa [headEq] at descends
  obtain ⟨supported, supportedOk⟩ := Store.getSupportedNode_exists
    (message := LatestMessage.ofAttestation attestation) tipKnown
  have check : ((e.world k).state w).voteCountsFor ⟨root, .pending⟩ v = true := by
    apply Store.voteCountsFor_of_check _ latest (by simpa using counted)
    simp only [supportedOk, bind, Except.bind]
    rw [Store.isAncestor_getSupportedNode supportedOk]
    exact votedDescends
  simp only [List.mem_toFinset, List.mem_map] at active
  obtain ⟨entry, member, eq⟩ := active
  simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨entry, ⟨member, eq ▸ check⟩, eq⟩

/-- A latest honest vote supports the safe prefix, or bounded honest stores name a collision. -/
theorem Execution.mem_supportersOf_of_latest_signed {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor, and `last` bounds the times read.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- The voter `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {k : ℕ}
    -- A latest message.
    {message : LatestMessage fork}
    -- At event `k`, the receiver's store holds that message as the latest one of `v`.
    (latest : ((e.world k).state w).latestMessages[v]? = some message)
    -- The receiver's store does not count `v` as an equivocator.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The time of event `k` is at most `last`.
    (bounded : (e.world k).time ≤ last)
    -- The fork's attestation deadline is `due`, into the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline falls before the end of the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The start `first` of the safe interval, in milliseconds.
    {first : ℕ}
    -- Each signed origin of the latest message has a slot that starts at or after `first`.
    (fresh : ∀ (attestation : Attestation preset fork) (signedIn : Message preset fork)
      (startTime : UInt64), message = LatestMessage.ofAttestation attestation →
      signedIn ∈ (e.world k).view w →
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock signedIn →
      computeTimeAtSlotMs config genesisTimeMs attestation.data.slot = .ok startTime →
      first ≤ startTime.toNat) {root : Root}
    -- From `first` until before event `k`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < (e.world k).time →
      ∀ u ∈ J, ∀ n head, (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    -- The block of `root`.
    {rootBlock : BeaconBlock preset fork}
    -- The receiver's store holds that block at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The block is at or after the slot of the anchor block.
    (aboveAnchor : anchorBlock.slot ≤ rootBlock.slot) {state : BeaconState preset fork}
    -- The voter is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    v ∈ ((e.world k).state w).supportersOf state { root } ∨
    -- Or two honest stores, by time `last`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ last ∧ (e.world m).time ≤ last ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  rcases Store.blocks_agree_or_collision
      (fun i : ValidatorIndex × ℕ => (e.world i.2).state i.1)
      (fun i => i.1 ∈ J ∧ (e.world i.2).time ≤ last) with agree | collision
  swap
  · obtain ⟨⟨u, n⟩, ⟨hu, hn⟩, ⟨v, m⟩, ⟨hv, hm⟩, root, collision, found⟩ := collision
    exact .inr ⟨u, hu, v, hv, n, m, hn, hm, root, collision, found⟩
  left
  refine e.mem_supportersOf_of_latest_of_agree anchored start honest receiver latest counted
    upToDate bounded dueOk inSlot (fun attestation signedIn n head same seen signed deadline
      before current headOk => ?_) known aboveAnchor active
    fun a ha b hb i j hi hj => agree (a, i) ⟨ha, hi⟩ (b, j) ⟨hb, hj⟩
  obtain ⟨startTime, due', startOk, -, timeEq⟩ := deadline
  have bound := fresh attestation signedIn startTime same seen signed startOk
  exact safe _ (by omega) before v honest n head rfl current headOk

/-- Finality compatibility admits the head, covers the prefix, or names a store collision. -/
private theorem blocks_or_justified_covers {Δ : ℕ}
    -- A message in an honest view reaches every honest view within `Δ`.
    (sync : e.Synchronous Δ) {last : ℕ}
    -- An assumption: by `last`, a block held `Δ` before that passes validation passes the handler.
    (admitted : BlocksAdmitted e 0 Δ last) {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- By `last`, each honest justified chain holds the block finalized at each event no later.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ last →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- The voter `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    -- The arrival event is no later than the endpoint event.
    {n arrival endpoint : ℕ} (later : arrival ≤ endpoint)
    -- The time of the endpoint is at most `last`.
    (bounded : (e.world endpoint).time ≤ last)
    -- The arrival is at least the delay after event `n`.
    (late : (e.world n).time + Δ ≤ (e.world arrival).time)
    -- The receiver's store is up to date at the arrival.
    (upToDate : UpToDate config checks sources (e.world arrival).time
      ((e.world arrival).view w) ((e.world arrival).state w))
    -- The voter's head node, a root, and their blocks.
    {head : ForkChoiceNode} {root : Root} {headBlock rootBlock : BeaconBlock preset fork}
    -- At event `n`, the voter's store holds the block of its head.
    (headKnown : ((e.world n).state v).blocks[head.root]? = some headBlock)
    -- At event `n`, the voter's store holds `rootBlock` at `root`.
    (sourceKnown : ((e.world n).state v).blocks[root]? = some rootBlock)
    -- At the endpoint, the receiver's store holds the same block at `root`.
    (known : ((e.world endpoint).state w).blocks[root]? = some rootBlock)
    -- At event `n`, the voter's head descends from `root`.
    (supports : ((e.world n).state v).isAncestor head { root } = .ok true)
    -- The finalized epoch read at the arrival starts by the slot of `root`, whose chain holds it.
    (compatible : ((∃ boundary,
      computeStartSlotAtEpoch preset ((e.world arrival).state w).finalizedCheckpoint.epoch =
        .ok boundary ∧ boundary ≤ rootBlock.slot ∧
      ((e.world endpoint).state w).getCheckpointBlock root
        ((e.world arrival).state w).finalizedCheckpoint.epoch =
          .ok ((e.world arrival).state w).finalizedCheckpoint.root) ∨
      -- Or the chain of the voter's head holds that finalized checkpoint.
      ((e.world n).state v).getCheckpointBlock head.root
        ((e.world arrival).state w).finalizedCheckpoint.epoch =
          .ok ((e.world arrival).state w).finalizedCheckpoint.root) ∨
      -- Or, at the endpoint, that finalized checkpoint descends from `root`.
      ((e.world endpoint).state w).isAncestor
        { root := ((e.world arrival).state w).finalizedCheckpoint.root }
        { root } = .ok true) :
    -- The receiver holds the block of the voter's head at the arrival.
    (((e.world arrival).state w).blocks[head.root]? = some headBlock ∨
      -- Or, at the endpoint, the receiver's justified checkpoint descends from `root`.
      ((e.world endpoint).state w).isAncestor
        { root := ((e.world endpoint).state w).justifiedCheckpoint.root }
        { root } = .ok true ∧
      -- And then neither of the first two cases of compatibility holds.
      ¬ ((∃ boundary,
        computeStartSlotAtEpoch preset ((e.world arrival).state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world endpoint).state w).getCheckpointBlock root
          ((e.world arrival).state w).finalizedCheckpoint.epoch =
            .ok ((e.world arrival).state w).finalizedCheckpoint.root) ∨
        ((e.world n).state v).getCheckpointBlock head.root
          ((e.world arrival).state w).finalizedCheckpoint.epoch =
            .ok ((e.world arrival).state w).finalizedCheckpoint.root)) ∨
    -- Or two honest stores, by time `last`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ last ∧ (e.world m).time ≤ last ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  rcases Store.blocks_agree_or_collision
      (fun i : ValidatorIndex × ℕ => (e.world i.2).state i.1)
      (fun i => i.1 ∈ J ∧ (e.world i.2).time ≤ last) with agree | collision
  swap
  · obtain ⟨⟨u, n⟩, ⟨hu, hn⟩, ⟨v, m⟩, ⟨hv, hm⟩, root, collision, found⟩ := collision
    exact .inr ⟨u, hu, v, hv, n, m, hn, hm, root, collision, found⟩
  have oneBlock (v : ValidatorIndex) (hv : v ∈ J) (u : ValidatorIndex) (hu : u ∈ J)
      (n k : ℕ) (hn : (e.world n).time ≤ last) (hk : (e.world k).time ≤ last) :=
    agree (v, n) ⟨hv, hn⟩ (u, k) ⟨hu, hk⟩
  have arrivalBound := (e.monotone_time later).trans bounded
  have finalRead := chain w receiver arrival arrival (le_refl _) arrivalBound
  obtain ⟨_, finalized, _, finalizedKnown, _, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock finalRead
  -- The voter's head fits the finalized checkpoint, or the checkpoint descends from the root.
  by_cases fits : (∃ boundary,
        computeStartSlotAtEpoch preset ((e.world arrival).state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world endpoint).state w).getCheckpointBlock root
          ((e.world arrival).state w).finalizedCheckpoint.epoch =
            .ok ((e.world arrival).state w).finalizedCheckpoint.root) ∨
      ((e.world n).state v).getCheckpointBlock head.root
        ((e.world arrival).state w).finalizedCheckpoint.epoch =
          .ok ((e.world arrival).state w).finalizedCheckpoint.root
  · -- A root that fits at a boundary below it passes the fit to the head that descends from it.
    have headCheckpoint : ((e.world n).state v).getCheckpointBlock head.root
          ((e.world arrival).state w).finalizedCheckpoint.epoch =
            .ok ((e.world arrival).state w).finalizedCheckpoint.root := by
      rcases fits with ⟨boundary, boundaryOk, belowRoot, checkpoint⟩ | headFits
      swap
      · exact headFits
      have aboveAnchor : anchorBlock.slot ≤ boundary := by
        obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
        have epochs := (e.checkpointsAdvance_of_le w (Nat.zero_le arrival)).2.epoch_le
        simp only [Execution.world_zero, World.initial, start w receiver,
          anchorRun.finalizedCheckpointOk] at epochs
        have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
        refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
          (UInt64.le_of_eq anchorSlot) floor) ?_
        rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
          (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
        exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp epochs)
      have sourceReached := e.reachable
        (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) n v honest
      have sourceCheckpoint := Store.getCheckpointBlock_of_same_blocks sourceReached
        (oneBlock w receiver v honest endpoint n bounded (by
          have clock := e.monotone_time later
          dsimp at clock
          omega)) boundaryOk aboveAnchor
        ⟨rootBlock, sourceKnown⟩ checkpoint
      exact Store.getCheckpointBlock_of_isAncestor sourceKnown
        supports boundaryOk belowRoot sourceCheckpoint
    rcases e.blocks_of_partiallySynchronous sync admitted anchored honest receiver (start v honest)
      (start w receiver) (by simpa using late) arrivalBound upToDate ⟨finalized, finalizedKnown⟩
      headKnown headCheckpoint with delivered | collision
    · exact .inl (.inl delivered.1)
    · exact .inr collision
  · have covered := compatible.resolve_left fits
    refine .inl (.inr ⟨?_, fits⟩)
    have checkpoint := chain w receiver arrival endpoint later bounded
    obtain ⟨_, finalized, _, held, _, descends⟩ :=
      Store.isAncestor_of_getCheckpointBlock checkpoint
    exact Store.isAncestor_trans held known descends covered

/-- An up-to-date receiver records an honest vote that supports a root, or a fallback holds. -/
theorem Execution.latest_rank_of_voteAt {Δ time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- By `time`, each honest justified chain holds the node's finalized block at each event so far.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    -- The voter `v` is honest.
    {v w : ValidatorIndex} (honest : v ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    {slot followingSlot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- At event `n` and time `deadline`, `v` sends `attestation`, the vote of its duty in `slot`.
    (vote : VoteAt e v slot committee deadline n attestation indexed)
    -- Each state the voter's store gives for the vote's target passes the committee check.
    (committees : ∀ withTarget targetState,
      ((e.world n).state v).storeTargetCheckpointState config checks attestation.data.target =
        .ok withTarget →
      withTarget.checkpointState attestation.data.target = .ok targetState →
      checkAttestationCommittees targetState attestation = .ok ())
    {slotTime followingTime : UInt64}
    -- The slot `followingSlot` comes right after `slot`.
    (nextSlotOk : addChecked slot 1 = .ok followingSlot)
    -- The slot `slot` starts at `slotTime`, in milliseconds.
    (slotTimeOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok slotTime)
    -- The slot `followingSlot` starts at `followingTime`, in milliseconds.
    (followingTimeOk : computeTimeAtSlotMs config genesisTimeMs followingSlot = .ok followingTime)
    -- The time `deadline` is the attestation deadline of `slot`.
    (deadlineOk : IsAttestationDeadline fork config genesisTimeMs slot deadline)
    -- The execution starts no later than `deadline`.
    (started : e.startTime ≤ deadline)
    -- The receiver is observed at an endpoint at or after the boundary of the next slot.
    {k : ℕ} (boundaryLe : followingTime.toNat ≤ (e.world k).time)
    -- Event `k` happens at `time`.
    (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) {root : Root} {rootBlock : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `rootBlock` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- At event `n`, each head of the voter's store descends from `root`.
    (supports : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true)
    -- The root must fit each finalized checkpoint that the receiver holds from the deadline on.
    (rootFinal : ∀ k' ≤ k, deadline ≤ (e.world k').time →
      UpToDate config checks sources (e.world k').time ((e.world k').view w)
        ((e.world k').state w) →
      -- Either its epoch starts by the slot of `root`, and the chain of `root` at `k` holds it.
      ((∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
        -- Otherwise the voter's head must fit it in the voter's store.
        ∀ head, ((e.world n).state v).getHead config = .ok head →
          ((e.world n).state v).getCheckpointBlock head.root
            ((e.world k').state w).finalizedCheckpoint.epoch =
              .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
      -- Or, at event `k`, that finalized checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k').state w).finalizedCheckpoint.root }
        { root } = .ok true) :
    -- The receiver then holds a latest vote that ranks at least as high as the vote.
    ((∃ message, ((e.world k).state w).latestMessages[v]? = some message ∧
      (LatestMessage.ofAttestation attestation).rank ≤ message.rank) ∨
      -- Or, at event `k`, the receiver's justified checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root }
        { root } = .ok true ∧
      -- And some event `k'`, no later than `k`, is at or after the deadline.
      ∃ k' ≤ k, deadline ≤ (e.world k').time ∧
        -- The receiver's store is up to date at event `k'`.
        UpToDate config checks sources (e.world k').time ((e.world k').view w)
          ((e.world k').state w) ∧
        -- At `k'`, neither the chain of `root` nor the voter's head fits the finalized checkpoint.
        ¬ ((∃ boundary,
          computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok boundary ∧ boundary ≤ rootBlock.slot ∧
          ((e.world k).state w).getCheckpointBlock root
            ((e.world k').state w).finalizedCheckpoint.epoch =
              .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
          ∀ head, ((e.world n).state v).getHead config = .ok head →
            ((e.world n).state v).getCheckpointBlock head.root
              ((e.world k').state w).finalizedCheckpoint.epoch =
                .ok ((e.world k').state w).finalizedCheckpoint.root)) ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  rcases Store.blocks_agree_or_collision
      (fun i : ValidatorIndex × ℕ => (e.world i.2).state i.1)
      (fun i => i.1 ∈ J ∧ (e.world i.2).time ≤ time) with agree | collision
  swap
  · obtain ⟨⟨u, n⟩, ⟨hu, hn⟩, ⟨v, m⟩, ⟨hv, hm⟩, root, collision, found⟩ := collision
    exact .inr ⟨u, hu, v, hv, n, m, hn, hm, root, collision, found⟩
  have oneBlock (v : ValidatorIndex) (hv : v ∈ J) (u : ValidatorIndex) (hu : u ∈ J)
      (n k : ℕ) (hn : (e.world n).time ≤ time) (hk : (e.world k).time ≤ time) :=
    agree (v, n) ⟨hv, hn⟩ (u, k) ⟨hu, hk⟩
  have forward := fun u hu j => e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u hu
  obtain ⟨due, dueOk⟩ := fits.1
  have dueLt := fits.due_lt_slot nextSlotOk slotTimeOk followingTimeOk dueOk
  have beforeBoundary := fits.before_boundary nextSlotOk slotTimeOk followingTimeOk deadlineOk
  obtain ⟨dataSlot, -, head, headBlock, headOk, headKnown, dataRoot, notFuture⟩ :=
    vote.data_head anchored (UInt64.le_of_eq anchorSlot) start honest deadlineOk dueOk dueLt
  have supports := supports head headOk
  have sourceKnown : ((e.world n).state v).blocks[root]? = some rootBlock := by
    have test := supports
    unfold Store.isAncestor at test
    simp only [bind_ok_iff] at test
    obtain ⟨block, held, _⟩ := test
    have held := Store.block_ok_iff.mp held
    have eq := oneBlock v honest w receiver n k (by rw [vote.atTime]; omega) (by omega)
      root block rootBlock held known
    exact eq ▸ held
  have genesis := e.genesisTimeMs_eq_of_honest start honest vote.genesis receiver
  obtain ⟨⟨pre, preTime, preLate, preCurrent⟩, ⟨boundary, boundaryTime, boundaryCurrent⟩⟩ :=
    e.exists_duty_boundaries fits (prompt.of_le (atTime ▸ boundaryLe)) receiver nextSlotOk
      slotTimeOk followingTimeOk deadlineOk started
  have preLe : pre ≤ k := by
    by_contra h
    have bad := e.monotone_time (Nat.le_of_lt (Nat.lt_of_not_ge h))
    dsimp at bad
    omega
  rcases blocks_or_justified_covers sync admitted anchored start
      anchorSlot anchorBoundary chain honest receiver preLe (by omega)
      (by simpa [vote.atTime] using preLate) preCurrent headKnown sourceKnown known supports
      ((rootFinal pre preLe (by omega) preCurrent).imp_left
        (Or.imp_right (· head headOk))) with delivered | collision
  swap
  · exact .inr collision
  rcases delivered with admittedHead | ⟨covered, unfit⟩
  swap
  · exact .inl (.inr ⟨covered, pre, preLe, by omega, preCurrent,
      fun fits => unfit (fits.imp_right (· head headOk))⟩)
  have arrivalExists : ∃ arrival, pre ≤ arrival ∧ arrival ≤ k ∧
      (e.world arrival).time = followingTime.toNat ∧
      UpToDate config checks sources (e.world arrival).time ((e.world arrival).view w)
        ((e.world arrival).state w) := by
    by_cases same : followingTime.toNat = time
    · exact ⟨k, preLe, le_refl _, by omega, upToDate⟩
    · have boundaryBefore : boundary ≤ k := by
        by_contra h
        have bad := e.monotone_time (Nat.le_of_lt (Nat.lt_of_not_ge h))
        dsimp at bad
        omega
      have preBefore : pre ≤ boundary := by
        by_contra h
        have bad := e.monotone_time (Nat.le_of_lt (Nat.lt_of_not_ge h))
        dsimp at bad
        omega
      exact ⟨boundary, preBefore, boundaryBefore, boundaryTime, boundaryCurrent⟩
  obtain ⟨arrival, preArrival, arrivalLe, arrivalTime, arrivalCurrent⟩ := arrivalExists
  have currentOk : ((e.world arrival).state w).getCurrentSlot config = .ok followingSlot :=
    e.getCurrentSlot_of_slot_start slots (genesis arrival) followingTimeOk arrivalTime
      arrivalCurrent
  have votedKnown : ((e.world arrival).state w).blocks[attestation.data.beaconBlockRoot]? =
      some headBlock := dataRoot ▸ e.blocks_of_le preArrival admittedHead
  have targetRead := vote.data_target anchored anchorSlot anchorBoundary start honest
    (nonzero v honest n (by rw [vote.atTime]; omega))
  obtain ⟨targetBoundary, targetBlock, targetBoundaryOk, targetKnown, targetLe, _⟩ :=
    Store.isAncestor_of_getCheckpointBlock targetRead
  have targetAbove := (forward v honest n).reachable.anchorSlot_le
    (UInt64.le_of_eq anchorSlot) targetKnown
  have receiverRead := Store.getCheckpointBlock_of_same_blocks
    (forward w receiver arrival).reachable (oneBlock v honest w receiver n arrival
      (by rw [vote.atTime]; omega) (by omega))
    targetBoundaryOk (UInt64.le_trans targetAbove targetLe) ⟨headBlock, votedKnown⟩ targetRead
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted := fun j member => e.equivocatingIndices_honest slots
    (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv)
    j receiver v member honest
  rcases vote.recorded_at_next_slot (last := time) sync anchored start honest receiver committees
      dataSlot nextSlotOk currentOk (by omega) arrivalCurrent (counted arrival) arrivalLe (by omega)
      votedKnown notFuture receiverRead with
    ⟨latest, latestOk, rank⟩ | collision
  swap
  · exact .inr collision
  exact .inl (.inl ⟨latest, latestOk, rank⟩)

/-- An interval of honest votes gives support, justification coverage, or a store collision. -/
theorem Execution.mem_supportersOf_of_duty_interval_core {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    -- By `time`, each honest justified chain holds the node's finalized block at each event so far.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    {begin next : Slot} {beginTime endTime : UInt64}
    -- Honest duties from `begin` to before `next`, due once running, get committee-checked votes.
    (votes : VotesInSlots e begin next)
    -- The slot `begin` starts at `beginTime`, in milliseconds.
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    -- The slot `next` starts at `endTime`, in milliseconds.
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    -- The slot `begin` starts at or after `first`.
    (fresh : first ≤ beginTime.toNat)
    -- The slot `next` starts no later than `time`.
    (complete : endTime.toNat ≤ time) {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) {rootBlock : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `rootBlock` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' ≤ k, first ≤ (e.world k').time →
      UpToDate config checks sources (e.world k').time ((e.world k').view w)
        ((e.world k').state w) →
      -- Either its epoch starts by the slot of `root`, and the chain of `root` at `k` holds it.
      (∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
      -- Or, at event `k`, that finalized checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k').state w).finalizedCheckpoint.root }
        { root } = .ok true)
    -- The voter `v` is honest.
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter `v` is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter `v` has a committee duty in a slot from `begin` to before `next`.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    (v ∈ ((e.world k).state w).supportersOf state { root } ∨
      -- Or, at event `k`, the receiver's justified checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root }
        { root } = .ok true) ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  -- A compatible finalized checkpoint passes the finality check, and `admitted` the rest.
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have forward := fun u hu j => e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u hu
  have rootAbove := (forward w receiver k).reachable.anchorSlot_le
    (UInt64.le_of_eq anchorSlot) known
  obtain ⟨slot, committee, beginLe, slotLt, assigned⟩ := duty
  obtain ⟨followingSlot, slotTime, followingTime, deadline, n, attestation, indexed,
      nextSlotOk, slotTimeOk, followingTimeOk, deadlineOk, firstLe, beforeBoundary,
      boundaryLe, vote, committees⟩ := e.exists_voteAt_of_duty_interval votes fits
    beginTimeOk endTimeOk started fresh complete honest beginLe slotLt assigned
  obtain ⟨due, dueOk⟩ := fits.1
  have dueLt := fits.due_lt_slot nextSlotOk slotTimeOk followingTimeOk dueOk
  obtain ⟨dataSlot, dataEpoch, -⟩ :=
    vote.data_head anchored (UInt64.le_of_eq anchorSlot) start honest deadlineOk dueOk dueLt
  rcases e.latest_rank_of_voteAt dutyCtx anchorCtx chain nonzero honest receiver vote committees
      nextSlotOk slotTimeOk
      followingTimeOk deadlineOk (started.trans firstLe) (by omega) atTime upToDate known
      (fun head headOk => safe deadline firstLe (by omega) v honest n head vote.atTime
        (vote.atTime.symm ▸ vote.upToDate) headOk)
      (fun k' le after current =>
        (rootFinal k' le (firstLe.trans after) current).imp_left .inl) with
    (⟨latest, latestOk, rank⟩ | ⟨covered, -⟩) | collision
  rotate_left
  · exact .inl (.inr covered)
  · exact .inr collision
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted := fun j member => e.equivocatingIndices_honest slots
    (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv)
    j receiver v member honest
  -- Each signed origin of the latest vote is at or after the duty slot, a lower bound on its start.
  refine (Execution.mem_supportersOf_of_latest_signed anchored start honest receiver
    latestOk (counted k) upToDate (by omega) dueOk dueLt ?_
    (fun earlier hfirst htime => safe earlier hfirst (by omega)) known rootAbove active).imp
      Or.inl id
  intro other signedIn otherTime latestEq seen signedOther otherTimeOk
  have floor : slot ≤ other.data.slot := vote.slot_le_of_latest_rank slots anchored start honest
    receiver dataSlot dataEpoch latestOk rank seen signedOther latestEq
  obtain ⟨beginTime', beginOk', _, timeLe⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_trans beginLe floor) otherTimeOk
  have same := Except.ok.inj (beginOk'.symm.trans beginTimeOk)
  subst beginTime'
  have timeLe := UInt64.le_iff_toNat_le.mp timeLe
  omega

/-- An epoch of honest votes gives support, justification coverage, or a store collision. -/
private theorem Execution.mem_supportersOf_of_duty_epoch_core {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    -- By `time`, each honest justified chain holds the node's finalized block at each event so far.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- Honest duties from `begin` to before `next`, due once running, get committee-checked votes.
    (votes : VotesInSlots e begin next)
    -- The slot `begin` is the first slot of `epoch`.
    (_beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
    (_nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    -- The slot `begin` starts at `beginTime`, in milliseconds.
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    -- The slot `next` starts at `endTime`, in milliseconds.
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    -- The slot `begin` starts at or after `first`.
    (fresh : first ≤ beginTime.toNat)
    -- The slot `next` starts no later than `time`.
    (complete : endTime.toNat ≤ time) {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) {rootBlock : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `rootBlock` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' ≤ k, first ≤ (e.world k').time →
      UpToDate config checks sources (e.world k').time ((e.world k').view w)
        ((e.world k').state w) →
      -- Either its epoch starts by the slot of `root`, and the chain of `root` at `k` holds it.
      (∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
      -- Or, at event `k`, that finalized checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k').state w).finalizedCheckpoint.root }
        { root } = .ok true)
    -- The voter `v` is honest.
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter `v` is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter `v` has a committee duty in a slot from `begin` to before `next`.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    (v ∈ ((e.world k).state w).supportersOf state { root } ∨
      -- Or, at event `k`, the receiver's justified checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root }
        { root } = .ok true) ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision :=
  -- A compatible finalized checkpoint passes the finality check, and `admitted` the rest.
  e.mem_supportersOf_of_duty_interval_core dutyCtx anchorCtx started chain nonzero votes beginTimeOk
    endTimeOk fresh
    complete safe receiver atTime upToDate known rootFinal honest active duty

/-- An honest store within the bound reads a current epoch, at most the horizon. -/
private theorem current_epoch_in_horizon {anchor : Store preset fork} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, each current epoch that an honest store reads is at most the horizon.
    (inHorizon : ∀ u ∈ J, ∀ j epoch, (e.world j).time ≤ time →
      ((e.world j).state u).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- The validator `u` is honest.
    {u : ValidatorIndex} (honest : u ∈ J)
    -- The time of event `j` is at most `time`.
    {j : ℕ} (before : (e.world j).time ≤ time) :
    -- The store of `u` at event `j` reads a current epoch, at most the horizon.
    ∃ epoch, ((e.world j).state u).getCurrentStoreEpoch config = .ok epoch ∧ epoch ≤ horizon := by
  have forward := e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u honest
  obtain ⟨current, currentOk, _, _⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : ((e.world j).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  exact ⟨_, epochOk, inHorizon u honest j _ before epochOk⟩

private theorem justified_epoch_in_horizon {anchor : Store preset fork} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, each current epoch that an honest store reads is at most the horizon.
    (inHorizon : ∀ u ∈ J, ∀ j epoch, (e.world j).time ≤ time →
      ((e.world j).state u).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- The validator `u` is honest.
    {u : ValidatorIndex} (honest : u ∈ J)
    -- The time of event `j` is at most `time`.
    {j : ℕ} (before : (e.world j).time ≤ time) :
    -- The justified epoch of the store of `u` at event `j` is at most the horizon.
    ((e.world j).state u).justifiedCheckpoint.epoch ≤ horizon := by
  have forward := e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u honest
  obtain ⟨epoch, epochOk, inside⟩ :=
    current_epoch_in_horizon anchored start slots anchorSlot inHorizon honest before
  exact UInt64.le_trans (forward.justified_epoch_le_current sound slots
    (UInt64.le_of_eq anchorSlot) epochOk).1 inside

/-- The justified state of an honest store within the horizon has its registry within the limit. -/
private theorem justified_registry_within_limit {anchor : Store preset fork} {time : ℕ}
    {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, each current epoch that an honest store reads is at most the horizon.
    (inHorizon : ∀ u ∈ J, ∀ j epoch, (e.world j).time ≤ time →
      ((e.world j).state u).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- From Gloas, the anchor's registry has room for each epoch's pending deposits to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- The validator `u` is honest.
    {u : ValidatorIndex} (honest : u ∈ J)
    -- The time of event `j` is at most `time`.
    {j : ℕ} (before : (e.world j).time ≤ time)
    {state : BeaconState preset fork}
    -- The checkpoint state of the store's justified checkpoint is `state`.
    (stateOk : ((e.world j).state u).checkpointState ((e.world j).state u).justifiedCheckpoint =
      .ok state) :
    -- The registry of `state` is within its limit.
    state.RegistryWithinLimit := by
  by_cases gloas : .glamsterdam ≤ fork
  · have forward := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u honest
    obtain ⟨epoch, epochOk, inside⟩ :=
      current_epoch_in_horizon anchored start slots anchorSlot inHorizon honest before
    exact (forward.registriesWithinLimit_of_room gloas sound (UInt64.le_of_eq anchorSlot) epochOk
      inside (room gloas)).2 state stateOk
  · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) state

/-- Restrict finalized-prefix compatibility to ordered events of one honest validator. -/
private theorem finalized_prefix_of_chain {anchor : Store preset fork} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, realized or unrealized honest justified chains hold lower finalized blocks.
    (chain : ∀ u ∈ J, ∀ w ∈ J, ∀ n k, (e.world n).time ≤ time → (e.world k).time ≤ time →
      ∀ checkpoint : Checkpoint,
      (checkpoint = ((e.world k).state w).justifiedCheckpoint ∨
        checkpoint = ((e.world k).state w).unrealizedJustifiedCheckpoint) →
      ((e.world n).state u).finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      -- This holds for the checkpoints whose epoch is at most the horizon.
      checkpoint.epoch ≤ horizon →
      ((e.world k).state w).getCheckpointBlock checkpoint.root
        ((e.world n).state u).finalizedCheckpoint.epoch =
          .ok ((e.world n).state u).finalizedCheckpoint.root)
    -- Up to `time`, each current epoch that an honest store reads is at most the horizon.
    (inHorizon : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ time →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon) :
    -- Up to `time`, each honest justified chain holds the block finalized at each event no later.
    ∀ u ∈ J, ∀ i j, i ≤ j → (e.world j).time ≤ time →
      ((e.world j).state u).getCheckpointBlock ((e.world j).state u).justifiedCheckpoint.root
        ((e.world i).state u).finalizedCheckpoint.epoch =
          .ok ((e.world i).state u).finalizedCheckpoint.root := by
  intro u hu i j le bounded
  have forward := e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u hu
  exact chain u hu u hu i j ((e.monotone_time le).trans bounded) bounded _ (.inl rfl)
    (UInt64.le_trans (e.checkpointsAdvance_of_le u le).2.epoch_le
      (forward.reachable.finalized_le_justified sound))
    (justified_epoch_in_horizon anchored start sound slots anchorSlot inHorizon hu bounded)

/-- An epoch of honest votes gives support, justification coverage, or a store collision. -/
theorem Execution.mem_supportersOf_of_duty_epoch {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    {horizon : Epoch}
    -- Up to `time`, honest justified chains hold each honest finalized block of no later epoch.
    (chain : ∀ u ∈ J, ∀ w ∈ J, ∀ n k, (e.world n).time ≤ time → (e.world k).time ≤ time →
      ∀ checkpoint : Checkpoint,
      -- The chain is that of the justified or the unrealized justified checkpoint at `k`.
      (checkpoint = ((e.world k).state w).justifiedCheckpoint ∨
        checkpoint = ((e.world k).state w).unrealizedJustifiedCheckpoint) →
      -- This holds when the finalized epoch is at most the checkpoint's, itself at most `horizon`.
      ((e.world n).state u).finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      checkpoint.epoch ≤ horizon →
      ((e.world k).state w).getCheckpointBlock checkpoint.root
        ((e.world n).state u).finalizedCheckpoint.epoch =
          .ok ((e.world n).state u).finalizedCheckpoint.root)
    -- Up to `time`, each current epoch that an honest store reads is at most `horizon`.
    (inHorizon : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ time →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- Honest duties from `begin` to before `next`, due once running, get committee-checked votes.
    (votes : VotesInSlots e begin next)
    -- The slot `begin` is the first slot of `epoch`.
    (beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    -- The slot `begin` starts at `beginTime`, in milliseconds.
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    -- The slot `next` starts at `endTime`, in milliseconds.
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    -- The slot `begin` starts at or after `first`.
    (fresh : first ≤ beginTime.toNat)
    -- The slot `next` starts no later than `time`.
    (complete : endTime.toNat ≤ time) {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) {rootBlock : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `rootBlock` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' ≤ k, first ≤ (e.world k').time →
      UpToDate config checks sources (e.world k').time ((e.world k').view w)
        ((e.world k').state w) →
      -- Either its epoch starts by the slot of `root`, and the chain of `root` at `k` holds it.
      (∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
      -- Or, at event `k`, that finalized checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k').state w).finalizedCheckpoint.root }
        { root } = .ok true)
    -- The voter `v` is honest.
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter `v` is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter `v` has a committee duty in a slot from `begin` to before `next`.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    (v ∈ ((e.world k).state w).supportersOf state { root } ∨
      -- Or, at event `k`, the receiver's justified checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root }
        { root } = .ok true) ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  -- A compatible finalized checkpoint passes the finality check, and `admitted` the rest.
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  exact e.mem_supportersOf_of_duty_epoch_core dutyCtx anchorCtx started
    (finalized_prefix_of_chain anchored sound start slots anchorSlot chain inHorizon)
    nonzero votes beginOk nextOk beginTimeOk endTimeOk fresh complete safe receiver atTime
    upToDate known rootFinal honest active duty

end EthLib.Consensus.Models.Network

namespace EthLib.Consensus.Models.Network

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Viability places earlier finalized checkpoints below the root unless justification covers it. -/
theorem rootFinal_or_justified_covers {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot) {last : ℕ}
    -- By `last`, each honest justified chain holds the block finalized at each event no later.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ last →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- The time of event `k` is at most `last`.
    {k : ℕ} (bounded : (e.world k).time ≤ last)
    -- In the receiver's store at event `k`, each block sits at a later slot than its parent.
    (lower : ((e.world k).state w).ParentsBelow)
    -- A root and its block.
    {root : Root} {rootBlock : BeaconBlock preset fork}
    -- The receiver's store holds that block at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The nodes of the filtered tree.
    {nodes : List ForkChoiceNode}
    -- The receiver's filtered tree, from its justified block to the viable leaves, is `nodes`.
    (treeOk : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`.
    (covered : ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the pending node of `root` is in the filtered tree.
      ({ root } : ForkChoiceNode) ∈ nodes) :
    -- The receiver's justified checkpoint descends from `root`.
    ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or each finalized epoch of the receiver up to event `k` starts by the slot of `root`.
      ∀ k' ≤ k, ∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        -- And the chain of `root` holds that finalized checkpoint.
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root := by
  rcases covered with covers | inTree
  · exact .inl covers
  have reached := e.reachable
    (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) k w receiver
  have split {r c : Root} {ep : Epoch}
      (read : ((e.world k).state w).getCheckpointBlock r ep = .ok c) :
      ∃ boundary anc, computeStartSlotAtEpoch preset ep = .ok boundary ∧
        ((e.world k).state w).getAncestor ⟨r, .pending⟩ boundary = .ok anc ∧ anc.root = c := by
    unfold Store.getCheckpointBlock at read
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨boundary, boundaryOk, anc, walk, eq⟩ := read
    exact ⟨boundary, anc, mapError_ok_iff.mp boundaryOk, walk, eq⟩
  have walkTo {tip node : Root} {tipBlock nodeBlock : BeaconBlock preset fork}
      (tipFound : ((e.world k).state w).blocks[tip]? = some tipBlock)
      (nodeFound : ((e.world k).state w).blocks[node]? = some nodeBlock)
      (above : (Store.blockTree lower).Ancestor (some node) (some tip)) :
      ∃ status, ((e.world k).state w).getAncestor ⟨tip, .pending⟩ nodeBlock.slot =
        .ok ⟨node, status⟩ := by
    obtain ⟨anc, walk⟩ := Store.getAncestor_ok_of_orphans_le lower (slot := nodeBlock.slot)
      (node := ⟨tip, .pending⟩)
      (fun r b found orphan => reached.orphans_le (UInt64.le_of_eq anchorSlot) found orphan
        nodeFound) tipFound
    have ancRoot := Store.getAncestor_root_eq (lower := lower) (node := ⟨node, .pending⟩)
      nodeFound walk above
    obtain ⟨r, status⟩ := anc
    simp only at ancRoot
    subst ancRoot
    exact ⟨status, walk⟩
  set justified := ((e.world k).state w).justifiedCheckpoint
  have treeWalk : ((e.world k).state w).filterNodeTree config ⟨justified.root, .pending⟩ =
      .ok nodes := treeOk
  obtain ⟨justifiedIn, -, -⟩ := Store.filterNodeTree_mem treeWalk _ inTree
  obtain ⟨-, ⟨justifiedBlock, justifiedFound⟩, -⟩ :=
    Store.filterNodeTree_mem treeWalk _ justifiedIn
  have below := Store.filterNodeTree_root_ancestor lower treeWalk _ inTree
  by_cases same : root = justified.root
  · left
    subst same
    exact Store.isAncestor_self (node := ⟨justified.root, .pending⟩) known
  right
  obtain ⟨rootStatus, rootWalk⟩ := walkTo known justifiedFound below
  have descends : ((e.world k).state w).isAncestor ⟨root, .pending⟩
      ⟨justified.root, .pending⟩ = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · simp [Store.isAncestor_pending gloas, Store.block_ok_iff.mpr justifiedFound, rootWalk, bind,
        Except.bind, pure, Except.pure]
    · have pending := Store.getAncestor_pending_of_lt (Nat.lt_of_not_le gloas) rfl rootWalk
      simp only at pending
      subst pending
      simp [Store.isAncestor, Store.block_ok_iff.mpr justifiedFound, rootWalk, gloas, bind,
        Except.bind, pure, Except.pure]
  obtain ⟨rootBlock', rootFound', justifiedLe⟩ :=
    Store.slot_le_of_isAncestor justifiedFound descends
  rw [known, Option.some.injEq] at rootFound'
  subst rootBlock'
  intro k' earlier
  have finalLe := (e.checkpointsAdvance_of_le w earlier).2.epoch_le
  have read := chain w receiver k' k earlier bounded
  obtain ⟨boundary, anc, boundaryOk, walk, ancRoot⟩ := split read
  refine ⟨boundary, boundaryOk, ?_⟩
  by_cases early : boundary ≤ justifiedBlock.slot
  · exact ⟨UInt64.le_trans early justifiedLe,
      Store.getCheckpointBlock_of_isAncestor justifiedFound descends boundaryOk early read⟩
  have late : justifiedBlock.slot ≤ boundary := UInt64.le_of_lt (UInt64.not_le.mp early)
  rw [Store.getAncestor_of_le justifiedFound late, Except.ok.injEq] at walk
  subst walk
  have finalRoot : ((e.world k').state w).finalizedCheckpoint.root = justified.root := ancRoot.symm
  have readNow := chain w receiver k k (le_refl _) bounded
  obtain ⟨boundaryNow, ancNow, boundaryNowOk, walkNow, ancNowRoot⟩ := split readNow
  have boundaryLe : boundary ≤ boundaryNow := by
    have h1 := computeStartSlotAtEpoch_ok_iff.mp boundaryOk
    have h2 := computeStartSlotAtEpoch_ok_iff.mp boundaryNowOk
    have h3 := UInt64.le_iff_toNat_le.mp finalLe
    apply UInt64.le_iff_toNat_le.mpr
    rw [h1.2, h2.2]
    exact Nat.mul_le_mul_right _ h3
  have lateNow : justifiedBlock.slot ≤ boundaryNow := UInt64.le_trans late boundaryLe
  rw [Store.getAncestor_of_le justifiedFound lateNow, Except.ok.injEq] at walkNow
  subst walkNow
  have notGenesis : ((e.world k).state w).finalizedCheckpoint.epoch ≠ GENESIS_EPOCH := by
    intro genesis
    have h := (computeStartSlotAtEpoch_ok_iff.mp boundaryNowOk).2
    rw [genesis] at h
    have zero : boundaryNow.toNat = 0 := by simpa [GENESIS_EPOCH] using h
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp early)
    have := UInt64.le_iff_toNat_le.mp boundaryLe
    omega
  obtain ⟨leaf, leafIn, viable, -, leafAbove⟩ :=
    Store.viable_leaf_below lower treeWalk _ inTree
  obtain ⟨-, ⟨leafBlock, leafFound⟩, -⟩ := Store.filterNodeTree_mem treeWalk _ leafIn
  have leafRead := (Store.isViableLeaf_finalized viable).resolve_left notGenesis
  obtain ⟨boundaryLeaf, ancLeaf, boundaryLeafOk, leafWalk, ancLeafRoot⟩ := split leafRead
  rw [boundaryNowOk, Except.ok.injEq] at boundaryLeafOk
  subst boundaryLeafOk
  obtain ⟨leafStatus, ancLeafEq⟩ : ∃ status, ancLeaf = ⟨justified.root, status⟩ := by
    obtain ⟨r, s⟩ := ancLeaf
    have nowRoot : ((e.world k).state w).finalizedCheckpoint.root = justified.root :=
      ancNowRoot.symm
    simp only at ancLeafRoot
    exact ⟨s, by rw [ancLeafRoot, nowRoot]⟩
  rw [ancLeafEq] at leafWalk
  obtain ⟨leafRootStatus, leafToRoot⟩ := walkTo leafFound known leafAbove
  have rootLate : boundaryNow < rootBlock.slot := by
    by_contra notLate
    have le := UInt64.not_lt.mp notLate
    have through := Store.getAncestor_trans le leafWalk
    rw [leafToRoot, Store.getAncestor_of_le (node := ⟨justified.root, leafStatus⟩) justifiedFound
      justifiedLe, Except.ok.injEq] at through
    exact same (congrArg ForkChoiceNode.root through)
  refine ⟨UInt64.le_trans boundaryLe (UInt64.le_of_lt rootLate), ?_⟩
  have viaRoot := Store.getAncestor_trans
    (UInt64.le_trans boundaryLe (UInt64.le_of_lt rootLate)) leafToRoot
  have viaJustified := Store.getAncestor_trans boundaryLe leafWalk
  rw [Store.getAncestor_of_le (node := ⟨justified.root, leafStatus⟩) justifiedFound late]
    at viaJustified
  rw [viaJustified] at viaRoot
  -- The checkpoint read walks from the pending node of the root, which reaches the same root.
  have rootRoots := Store.getAncestor_root (store := (e.world k).state w)
    ⟨root, leafRootStatus⟩ .pending boundary
  rw [← viaRoot] at rootRoots
  simp only [Store.getCheckpointBlock, boundaryOk, Except.mapError, bind, Except.bind]
  change (·.root) <$> ((e.world k).state w).getAncestor ⟨root, .pending⟩ boundary = _
  rw [← rootRoots]
  simp [finalRoot, Functor.map, Except.map]

open scoped Classical in
/-- An honest duty majority preserves the safe head chain, or bounded stores name a collision. -/
private theorem Execution.isAncestor_getHead_of_duty_epoch_core {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    -- By `time`, each honest justified chain holds the node's finalized block at each event so far.
    (chain : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    -- By `time`, no honest store holds a block at the parent root of the anchor block.
    (anchorParent : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    {block : BeaconBlock preset fork}
    -- At `time`, each up-to-date honest head descends from the parent of `block`.
    (parentSafe : ∀ u ∈ J, ∀ n head, (e.world n).time = time →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root := block.parentRoot } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- At event `k`, the receiver's store holds `block` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The checkpoint state of the receiver's justified checkpoint is `state`.
    (stateOk : ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
      .ok state)
    -- Each position of the registry of `state` fits a 64-bit index.
    (indexable : state.RegistryIndexable)
    -- The receiver's filtered block tree has the nodes `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`, or `root` is in `nodes`.
    (coverage : ((e.world k).state w).isAncestor
      { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      ({ root } : ForkChoiceNode) ∈ nodes)
    [DecidablePred (· ∈ J)]
    -- Some epoch has honest duty votes that outweigh the rest of the stake and the boost.
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      -- The slot `begin` is the first slot of `epoch`.
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      -- The slots `begin` and `next` start at `beginTime` and `endTime`, in milliseconds.
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      -- The slot `begin` starts at or after `first`, and `next` starts no later than `time`.
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      -- Each honest duty of the epoch, due once the execution runs, gets a committee-checked vote.
      VotesInSlots e begin next ∧
      -- In `state`, unslashed active stake plus the boost is below twice the honest duty stake.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          ((e.world k).state w).boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ J ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex})
    -- The receiver's head is `head`.
    (headOk : ((e.world k).state w).getHead config = .ok head) :
    -- The receiver's head descends from `root`.
    ((e.world k).state w).isAncestor head { root } = .ok true ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  -- A compatible finalized checkpoint passes the finality check, and `admitted` the rest.
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  classical
  by_cases collision : ∃ u ∈ J, ∃ v ∈ J, ∃ n m,
      (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision
  · exact .inr collision
  left
  by_cases covered : ((e.world k).state w).isAncestor
      ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
  · obtain ⟨justified, held, _⟩ := Store.slot_le_of_isAncestor known covered
    exact Store.isAncestor_trans held known (Store.isAncestor_getHead headOk) covered
  have reached := e.reachable
    (fun u hu => (start u hu) ▸ Store.Reachable.anchor anchored) k w receiver
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot)
    (anchorParent w receiver k (by omega))
  have rootFinal := (rootFinal_or_justified_covers anchored start anchorSlot
    chain receiver (by omega) lower known tree coverage).resolve_left covered
  have parentAbove := parentSafe w receiver k head atTime upToDate headOk
  have parentRead := parentAbove
  unfold Store.isAncestor at parentRead
  simp only [bind_ok_iff] at parentRead
  obtain ⟨parent, parentOk, _⟩ := parentRead
  obtain ⟨epoch, begin, next, beginTime, endTime, beginOk, nextOk, beginTimeOk, endTimeOk,
    fresh, complete, votes, majority⟩ := margin
  have supported : ∀ v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset, v ∈ J →
      (∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
        assignment.committee v slot = some committeeIndex) →
      v ∈ ((e.world k).state w).supportersOf state ⟨root, .pending⟩ := by
    intro v active honest duty
    rcases e.mem_supportersOf_of_duty_epoch_core dutyCtx anchorCtx started
      chain nonzero votes beginOk nextOk
      beginTimeOk endTimeOk fresh complete safe receiver atTime upToDate known
      (fun j le _ _ => Or.inl (rootFinal j le)) honest active duty with support | found
    · exact support.resolve_right covered
    · exact False.elim (collision found)
  apply Store.isAncestor_getHead_of_duty_support
    (fun v => ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex)
    indexable lower stateOk tree (coverage.resolve_left covered) known ?_
    (Store.block_ok_iff.mp parentOk) parentAbove supported majority headOk
  -- A duty voter with stake supports the block, so its counted vote dates the block.
  intro _
  have forward := e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
  obtain ⟨current, currentOk, _, _⟩ := forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  obtain ⟨v, member⟩ : Finset.Nonempty {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset |
      v ∈ J ∧ ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
        assignment.committee v slot = some committeeIndex} := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro empty
    rw [empty] at majority
    simp [Models.stake] at majority
  obtain ⟨active, honest, duty⟩ := Finset.mem_filter.mp member
  exact ⟨current, currentOk, forward.votesHaveOrigins.slot_lt_of_voteCountsFor currentOk known
    (Store.voteCountsFor_of_mem_supportersOf (supported v active honest duty))⟩

open scoped Classical in
/-- An honest duty majority preserves the safe head chain, or bounded stores name a collision. -/
theorem Execution.isAncestor_getHead_of_duty_epoch {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    {horizon : Epoch}
    -- Up to `time`, honest justified chains hold each honest finalized block of no later epoch.
    (chain : ∀ u ∈ J, ∀ w ∈ J, ∀ n k, (e.world n).time ≤ time → (e.world k).time ≤ time →
      ∀ checkpoint : Checkpoint,
      -- The chain is that of the justified or the unrealized justified checkpoint at `k`.
      (checkpoint = ((e.world k).state w).justifiedCheckpoint ∨
        checkpoint = ((e.world k).state w).unrealizedJustifiedCheckpoint) →
      -- This holds when the finalized epoch is at most the checkpoint's, itself at most `horizon`.
      ((e.world n).state u).finalizedCheckpoint.epoch ≤ checkpoint.epoch →
      checkpoint.epoch ≤ horizon →
      ((e.world k).state w).getCheckpointBlock checkpoint.root
        ((e.world n).state u).finalizedCheckpoint.epoch =
          .ok ((e.world n).state u).finalizedCheckpoint.root)
    -- Up to `time`, each current epoch that an honest store reads is at most `horizon`.
    (inHorizon : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ time →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- From Gloas, the anchor's registry has room for each epoch's pending deposits to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    -- By `time`, no honest store holds a block at the parent root of the anchor block.
    (anchorParent : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    {block : BeaconBlock preset fork}
    -- At `time`, each up-to-date honest head descends from the parent of `block`.
    (parentSafe : ∀ u ∈ J, ∀ n head, (e.world n).time = time →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root := block.parentRoot } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- At event `k`, the receiver's store holds `block` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The checkpoint state of the receiver's justified checkpoint is `state`.
    (stateOk : ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
      .ok state)
    -- The receiver's filtered block tree has the nodes `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`, or `root` is in `nodes`.
    (coverage : ((e.world k).state w).isAncestor
      { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      ({ root } : ForkChoiceNode) ∈ nodes)
    [DecidablePred (· ∈ J)]
    -- Some epoch has honest duty votes that outweigh the rest of the stake and the boost.
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      -- The slot `begin` is the first slot of `epoch`.
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      -- The slots `begin` and `next` start at `beginTime` and `endTime`, in milliseconds.
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      -- The slot `begin` starts at or after `first`, and `next` starts no later than `time`.
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      -- Each honest duty of the epoch, due once the execution runs, gets a committee-checked vote.
      VotesInSlots e begin next ∧
      -- In `state`, unslashed active stake plus the boost is below twice the honest duty stake.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          ((e.world k).state w).boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ J ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex})
    -- The receiver's head is `head`.
    (headOk : ((e.world k).state w).getHead config = .ok head) :
    -- The receiver's head descends from `root`.
    ((e.world k).state w).isAncestor head { root } = .ok true ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision := by
  -- A compatible finalized checkpoint passes the finality check, and `admitted` the rest.
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  classical
  exact e.isAncestor_getHead_of_duty_epoch_core dutyCtx anchorCtx started
    (finalized_prefix_of_chain anchored sound start slots anchorSlot chain inHorizon)
    nonzero anchorParent safe parentSafe receiver atTime upToDate known stateOk
    (BeaconState.RegistryWithinLimit.indexable <|
      justified_registry_within_limit anchored start sound slots anchorSlot inHorizon room
        receiver (by omega) stateOk)
    tree coverage margin headOk

private theorem duty_prefix_bounds {anchor : Store preset fork} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to `time`, each current epoch that an honest store reads is at most the horizon.
    (inHorizon : ∀ u ∈ J, ∀ j epoch, (e.world j).time ≤ time →
      ((e.world j).state u).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- Up to `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ u ∈ J, ∀ j, (e.world j).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world j).state u).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` is at `time`.
    {k : ℕ} (atTime : (e.world k).time = time) :
    -- The anchor block has a nonzero state root.
    anchorBlock.stateRoot ≠ Vector.replicate 32 0 ∧
    -- Up to `time`, each honest justified epoch is at most the horizon.
    ∀ u ∈ J, ∀ j, (e.world j).time ≤ time →
      ((e.world j).state u).justifiedCheckpoint.epoch ≤ horizon := by
  have forward := fun u hu j => e.forwardReachable
    (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) j u hu
  obtain ⟨anchorRoot, _, anchorKnown⟩ := (forward w receiver k).reachable.anchor_known
  refine ⟨nonzero w receiver k (by omega) anchorRoot anchorBlock anchorKnown, ?_⟩
  intro u hu j before
  exact justified_epoch_in_horizon anchored start sound slots anchorSlot inHorizon hu before

/-- Honest duties give support or coverage, a store collision, or accountable safety evidence. -/
theorem Execution.mem_supportersOf_of_duty_epoch_or_accountable {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    {horizon : Epoch}
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- A run of state transitions leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- By `time`, each block state of an honest store is before the first slot of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- By `time`, each run from `g` to a block state of an honest store has enough stake.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      -- Its epoch calls up to one past `horizon` have active stake above 1.5 increments.
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- By `time`, each block state of an honest store has active stake above 1.5 increments.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      -- This holds when its epoch is after epoch 1 and at most one past `horizon`.
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- By `time`, no honest store holds a block at the parent root of the anchor block.
    (anchorParent : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Up to `time`, each current epoch that an honest store reads is at most `horizon`.
    (inHorizon : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ time →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    {epoch : Epoch} {begin next : Slot} {beginTime endTime : UInt64}
    -- Honest duties from `begin` to before `next`, due once running, get committee-checked votes.
    (votes : VotesInSlots e begin next)
    -- The slot `begin` is the first slot of `epoch`.
    (beginOk : computeStartSlotAtEpoch preset epoch = .ok begin)
    -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
    (nextOk : addChecked begin preset.SLOTS_PER_EPOCH = .ok next)
    -- The slot `begin` starts at `beginTime`, in milliseconds.
    (beginTimeOk : computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime)
    -- The slot `next` starts at `endTime`, in milliseconds.
    (endTimeOk : computeTimeAtSlotMs config genesisTimeMs next = .ok endTime)
    -- The slot `begin` starts at or after `first`.
    (fresh : first ≤ beginTime.toNat)
    -- The slot `next` starts no later than `time`.
    (complete : endTime.toNat ≤ time) {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w)) {rootBlock : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `rootBlock` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- The root is assumed to fit each finalized checkpoint seen since the safe interval starts.
    (rootFinal : ∀ k' ≤ k, first ≤ (e.world k').time →
      UpToDate config checks sources (e.world k').time ((e.world k').view w)
        ((e.world k').state w) →
      -- Either its epoch starts by the slot of `root`, and the chain of `root` at `k` holds it.
      (∃ boundary,
        computeStartSlotAtEpoch preset ((e.world k').state w).finalizedCheckpoint.epoch =
          .ok boundary ∧ boundary ≤ rootBlock.slot ∧
        ((e.world k).state w).getCheckpointBlock root
          ((e.world k').state w).finalizedCheckpoint.epoch =
            .ok ((e.world k').state w).finalizedCheckpoint.root) ∨
      -- Or, at event `k`, that finalized checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k').state w).finalizedCheckpoint.root }
        { root } = .ok true)
    -- The voter `v` is honest.
    {state : BeaconState preset fork} {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter `v` is unslashed and active in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- The voter `v` has a committee duty in a slot from `begin` to before `next`.
    (duty : ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
      assignment.committee v slot = some committeeIndex) :
    -- The receiver's store counts `v` among the supporters of `root`, read from `state`.
    ((v ∈ ((e.world k).state w).supportersOf state { root } ∨
      -- Or, at event `k`, the receiver's justified checkpoint descends from `root`.
      ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root }
        { root } = .ok true) ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision) ∨
    -- Or an honest `w` has events `i` no later than `k`, and the time of `k` is at most `time`.
    ∃ w ∈ J, ∃ i k, i ≤ k ∧ (e.world k).time ≤ time ∧
      -- The finalized epoch of `w` at `i` is at most its justified epoch at `k`.
      ((e.world i).state w).finalizedCheckpoint.epoch ≤
        ((e.world k).state w).justifiedCheckpoint.epoch ∧
      -- Yet the justified chain of `w` at `k` does not hold its finalized checkpoint of `i`.
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state w).finalizedCheckpoint.root ∧
      -- Two runs from the anchor state reach `stateA` and `stateB`, read through views `va`, `vb`.
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        -- At `i`, the store of `w` holds `stateA` as a block state.
        (∃ rootA : Root, ((e.world i).state w).blockStates[rootA]? = some stateA) ∧
        -- At `k`, the store of `w` holds `stateB` as a block state.
        (∃ rootB : Root, ((e.world k).state w).blockStates[rootB]? = some stateB) ∧
        -- The view `va` has the finalized checkpoint of `w` at `i`.
        va.state.finalizedCheckpoint = ((e.world i).state w).finalizedCheckpoint ∧
        -- The view `vb` has, as current justified checkpoint, the justified checkpoint at `k`.
        vb.state.currentJustifiedCheckpoint = ((e.world k).state w).justifiedCheckpoint ∧
        -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
        DirectSafety.AccountableOrHashEvidence pre left right
          -- Drift runs from the anchor to one past `k`'s justified epoch, so churn may need no key.
          ((e.world k).state w).justifiedCheckpoint.epoch.toNat := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  obtain ⟨anchorNonzero, bounded⟩ := duty_prefix_bounds anchored start sound slots anchorSlot
    inHorizon nonzero receiver atTime
  rcases e.finalized_prefix_or_accountable anchored start parameters genesis pre anchorSlot
      anchorBoundary anchorNonzero anchorParent bounded early enough heldEnough with
    chain | evidence
  · exact .inl (e.mem_supportersOf_of_duty_epoch_core dutyCtx anchorCtx started
      chain nonzero votes beginOk nextOk
      beginTimeOk endTimeOk fresh complete safe receiver atTime upToDate known rootFinal
      honest active duty)
  · exact .inr evidence

open scoped Classical in
/-- An honest-duty margin gives head ancestry, a store collision, or accountable safety evidence. -/
theorem Execution.isAncestor_getHead_of_duty_epoch_or_accountable {Δ first time : ℕ}
    -- Messages arrive within `Δ`, slots are positive, and blocks, vote delays and stores keep up.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Honest stores start at the anchor store, whose block is at the state's slot, an epoch start.
    {anchor : Store preset fork} (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The execution starts no later than `first`.
    (started : e.startTime ≤ first)
    {horizon : Epoch}
    -- The preset meets the conditions of the direct safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- A run of state transitions leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- By `time`, each block state of an honest store is before the first slot of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- By `time`, each run from `g` to a block state of an honest store has enough stake.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      -- Its epoch calls up to one past `horizon` have active stake above 1.5 increments.
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- By `time`, each block state of an honest store has active stake above 1.5 increments.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      -- This holds when its epoch is after epoch 1 and at most one past `horizon`.
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- Up to `time`, each current epoch that an honest store reads is at most `horizon`.
    (inHorizon : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ time →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon)
    -- From Gloas, the anchor's registry has room for each epoch's pending deposits to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- By `time`, no block that an honest store holds has a zero state root.
    (nonzero : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (r : Root) (b : BeaconBlock preset fork),
        ((e.world k).state w).blocks[r]? = some b → b.stateRoot ≠ Vector.replicate 32 0)
    -- By `time`, no honest store holds a block at the parent root of the anchor block.
    (anchorParent : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    {root : Root}
    -- From `first` until before `time`, each up-to-date honest head descends from `root`.
    (safe : ∀ earlier, first ≤ earlier → earlier < time → ∀ u ∈ J, ∀ n head,
      (e.world n).time = earlier →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root } = .ok true)
    {block : BeaconBlock preset fork}
    -- At `time`, each up-to-date honest head descends from the parent of `block`.
    (parentSafe : ∀ u ∈ J, ∀ n head, (e.world n).time = time →
      UpToDate config checks sources (e.world n).time ((e.world n).view u)
        ((e.world n).state u) →
      ((e.world n).state u).getHead config = .ok head →
      ((e.world n).state u).isAncestor head { root := block.parentRoot } = .ok true)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` happens at `time`.
    {k : ℕ} (atTime : (e.world k).time = time)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- At event `k`, the receiver's store holds `block` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The checkpoint state of the receiver's justified checkpoint is `state`.
    (stateOk : ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
      .ok state)
    -- The receiver's filtered block tree has the nodes `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`, or `root` is in `nodes`.
    (coverage : ((e.world k).state w).isAncestor
      { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      ({ root } : ForkChoiceNode) ∈ nodes)
    [DecidablePred (· ∈ J)]
    -- Some epoch has honest duty votes that outweigh the rest of the stake and the boost.
    (margin : ∃ (epoch : Epoch) (begin next : Slot) (beginTime endTime : UInt64),
      -- The slot `begin` is the first slot of `epoch`.
      computeStartSlotAtEpoch preset epoch = .ok begin ∧
      -- The slot `next` comes `SLOTS_PER_EPOCH` slots after `begin`.
      addChecked begin preset.SLOTS_PER_EPOCH = .ok next ∧
      -- The slots `begin` and `next` start at `beginTime` and `endTime`, in milliseconds.
      computeTimeAtSlotMs config genesisTimeMs begin = .ok beginTime ∧
      computeTimeAtSlotMs config genesisTimeMs next = .ok endTime ∧
      -- The slot `begin` starts at or after `first`, and `next` starts no later than `time`.
      first ≤ beginTime.toNat ∧ endTime.toNat ≤ time ∧
      -- Each honest duty of the epoch, due once the execution runs, gets a committee-checked vote.
      VotesInSlots e begin next ∧
      -- In `state`, unslashed active stake plus the boost is below twice the honest duty stake.
      Models.stake (fun v => balanceAt state v.toNat)
          ((unslashedActiveBalances state).map (·.1)).toFinset +
          ((e.world k).state w).boostScore config <
        2 * Models.stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset | v ∈ J ∧
            ∃ slot committeeIndex, begin ≤ slot ∧ slot < next ∧
              assignment.committee v slot = some committeeIndex})
    -- The receiver's head is `head`.
    (headOk : ((e.world k).state w).getHead config = .ok head) :
    -- The receiver's head descends from `root`.
    (((e.world k).state w).isAncestor head { root } = .ok true ∨
    -- Or two honest stores, by `time`, hold different blocks at one root.
    ∃ u ∈ J, ∃ v ∈ J, ∃ n m, (e.world n).time ≤ time ∧ (e.world m).time ≤ time ∧
      ∃ root collision, Store.findBlockCollision ((e.world n).state u)
        ((e.world m).state v) [root] = some collision) ∨
    -- Or an honest `w` has events `i` no later than `k`, and the time of `k` is at most `time`.
    ∃ w ∈ J, ∃ i k, i ≤ k ∧ (e.world k).time ≤ time ∧
      -- The finalized epoch of `w` at `i` is at most its justified epoch at `k`.
      ((e.world i).state w).finalizedCheckpoint.epoch ≤
        ((e.world k).state w).justifiedCheckpoint.epoch ∧
      -- Yet the justified chain of `w` at `k` does not hold its finalized checkpoint of `i`.
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state w).finalizedCheckpoint.root ∧
      -- Two runs from the anchor state reach `stateA` and `stateB`, read through views `va`, `vb`.
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        -- At `i`, the store of `w` holds `stateA` as a block state.
        (∃ rootA : Root, ((e.world i).state w).blockStates[rootA]? = some stateA) ∧
        -- At `k`, the store of `w` holds `stateB` as a block state.
        (∃ rootB : Root, ((e.world k).state w).blockStates[rootB]? = some stateB) ∧
        -- The view `va` has the finalized checkpoint of `w` at `i`.
        va.state.finalizedCheckpoint = ((e.world i).state w).finalizedCheckpoint ∧
        -- The view `vb` has, as current justified checkpoint, the justified checkpoint at `k`.
        vb.state.currentJustifiedCheckpoint = ((e.world k).state w).justifiedCheckpoint ∧
        -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
        DirectSafety.AccountableOrHashEvidence pre left right
          -- Drift runs from the anchor to one past `k`'s justified epoch, so churn may need no key.
          ((e.world k).state w).justifiedCheckpoint.epoch.toNat := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  classical
  obtain ⟨anchorNonzero, bounded⟩ := duty_prefix_bounds anchored start sound slots anchorSlot
    inHorizon nonzero receiver atTime
  rcases e.finalized_prefix_or_accountable anchored start parameters genesis pre anchorSlot
      anchorBoundary anchorNonzero anchorParent bounded early enough heldEnough with
    chain | evidence
  · exact .inl (e.isAncestor_getHead_of_duty_epoch_core dutyCtx anchorCtx started
      chain nonzero anchorParent safe parentSafe
      receiver atTime upToDate known stateOk
      (BeaconState.RegistryWithinLimit.indexable <|
        justified_registry_within_limit anchored start sound slots anchorSlot inHorizon room
          receiver (by omega) stateOk)
      tree coverage margin headOk)
  · exact .inr evidence

end EthLib.Consensus.Models.Network
