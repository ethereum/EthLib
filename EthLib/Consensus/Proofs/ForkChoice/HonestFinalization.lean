module

public import EthLib.Consensus.Proofs.ForkChoice.HonestBlockPersistence
public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: two consecutive agreed epoch-start slots finalize the first checkpoint

Before Gloas, take honest heads that agree on a block at the deadline of an epoch's first slot.

While the block stays viable and honest votes outweigh the others, it fixes the epoch's votes.

When two consecutive epochs agree and a chain includes honest quorums, it finalizes the first.

That is the two-epoch case of [Gasper, §8.5][finality], on the chain only, not in honest stores.

[finality]: https://arxiv.org/pdf/2003.03052v3#page=28
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Execution

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Before Gloas, one agreed block at an epoch's first slot fixes the honest votes of that epoch.

While it stays viable and honest votes outweigh the others, each vote targets it.

No up-to-date honest store then justifies another checkpoint of that epoch.

Otherwise honest stores collide, or a store gives direct-safety evidence. -/
theorem honestVotes_and_justified_of_agreed_first_slot_or_evidence {Δ last : ℕ}
    -- The fork is before Gloas.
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
    -- The proposer score of such a stake fits in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epoch of the latest 64-bit time plus the history of mixes fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The slot `slot` is the first slot of `epoch`.
    {epoch : Epoch} {slot : Slot} (firstSlot : computeStartSlotAtEpoch preset epoch = .ok slot)
    -- That slot is after the anchor block.
    (afterAnchor : anchorBlock.slot < slot)
    -- The epoch is after the anchor's justified epoch.
    (newer : anchor.justifiedCheckpoint.epoch < epoch)
    -- The execution has started by `voteTime`.
    {voteTime : ℕ} (started : e.startTime ≤ voteTime)
    -- The time `voteTime` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- The slot `next` follows `slot`.
    {next : Slot} {nextStart : UInt64} (nextOk : addChecked slot 1 = .ok next)
    -- The slot `next` starts at `nextStart`.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- The window ends at `final`, by `last`.
    {final : ℕ} (inside : final ≤ last)
    -- Each attestation deadline of the epoch is by `final`.
    (whole : ∀ s time, computeEpochAtSlot preset s = epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final)
    -- At that one deadline, each up-to-date honest head descends from `root`.
    {root : Root} (voted : HonestHeadsCover (e := e) root voteTime (voteTime + 1))
    -- By `last`, an honest store holds the block at `root`, and that block is of `slot`.
    (atFirst : ∃ u ∈ J, ∃ j block, (e.world j).time ≤ last ∧
      ((e.world j).state u).blocks[root]? = some block ∧ block.slot = slot)
    -- From the next slot to `final`, the justified block is on `root`, or `root` is viable.
    (viable : RootViable (e := e) root nextStart.toNat final)
    -- Up to `final`, honest voters with ended duties since `slot` outweigh others' conflicts.
    (honestHeavier : HonestVotersOutweigh (e := e) root slot nextStart.toNat final) :
    -- Each honest vote of the epoch sent by `last` targets `root` at `epoch`.
    ((∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
        (v, data) ∈ statements config checks anchorState anchorBlock message →
        computeEpochAtSlot preset data.slot = epoch →
        data.target = { epoch, root } ∧
        -- The signer holds the state of the block by `last`.
        (∃ j rootState, (e.world j).time ≤ last ∧
          ((e.world j).state v).blockStates[root]? = some rootState) ∧
        -- Each honest copy of that state has the vote's source as its justified checkpoint.
        ∀ u ∈ J, ∀ j rootState, (e.world j).time ≤ last →
          ((e.world j).state u).blockStates[root]? = some rootState →
          data.source = rootState.currentJustifiedCheckpoint) ∧
      -- By `last`, no up-to-date honest justified checkpoint is another one of the epoch.
      ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
        UpToDate config checks sources (e.world k).time ((e.world k).view w)
          ((e.world k).state w) →
        ((e.world k).state w).justifiedCheckpoint.epoch = epoch →
        ((e.world k).state w).justifiedCheckpoint = { epoch, root }) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have persist := honestHeadsCover_of_agreed_or_evidence (e := e) (last := final)
    before sync slots fits (prompt.of_le inside)
    (fun v member slot' committee deadline' assigned due low high =>
      votes v member slot' committee deadline' assigned due low (high.trans inside))
    anchorCtx
    (fun w member k now low high ready nowOk gt =>
      signed w member k now low (high.trans inside) ready nowOk gt)
    (fun w member k inTime => roots w member k (inTime.trans inside))
    (fun w member k inTime => absent w member k (inTime.trans inside))
    (fun w member k epoch' inTime epochOk =>
      bounded w member k epoch' (inTime.trans inside) epochOk)
    parameters genesis pre
    (fun w member k inTime => heldEarly w member k (inTime.trans inside))
    (fun w member k inTime => enough w member k (inTime.trans inside))
    (fun w member k inTime => terminal w member k (inTime.trans inside))
    (fun w member k checkpoint state inTime =>
      ceiling w member k checkpoint state (inTime.trans inside))
    scoreFits seeds started deadline nextOk nextStartOk voted viable honestHeavier
  rcases persist with ⟨stay, -⟩ | collision | evidence
  · rcases e.blocksAgree_or_collision last with agree | collision
    · obtain ⟨anchored, anchorEq, -, start⟩ := anchorCtx
      have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
      obtain ⟨u, holder, j, held, heldBound, heldFound, heldSlot⟩ := atFirst
      -- Each honest vote of the epoch is cast from a head descending from the block.
      have linked : ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
          (v, data) ∈ statements config checks anchorState anchorBlock message →
          computeEpochAtSlot preset data.slot = epoch →
          data.target = { epoch, root } ∧ ∃ k rootState, (e.world k).time ≤ last ∧
            ((e.world k).state v).blockStates[root]? = some rootState ∧
            data.source = rootState.currentJustifiedCheckpoint := by
        intro v honest i inTime message sent data signs inEpoch
        obtain ⟨k, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
        have bound : (e.world k).time ≤ last := (e.monotone_time earlier.le).trans inTime
        obtain ⟨-, -, due, -⟩ := id duty
        have cover : HonestHeadsCover (e := e) root (e.world k).time ((e.world k).time + 1) := by
          intro time low high a member n head atTime ready headOk
          have same : (e.world n).time = (e.world k).time := by omega
          by_cases first : data.slot = slot
          · obtain ⟨s, d, sOk, dOk, eq⟩ := deadline
            obtain ⟨s', d', sOk', dOk', eq'⟩ := due
            rw [first] at sOk'
            cases sOk.symm.trans sOk'
            cases dOk.symm.trans dOk'
            exact voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) a member n head (by omega)
              ready headOk
          · have above : next ≤ data.slot := by
              have nextVal : next.toNat = slot.toNat + 1 := by
                simpa using (addChecked_ok_iff.mp nextOk).2
              have low : slot ≤ data.slot :=
                computeStartSlotAtEpoch_le_of_epoch_le firstSlot (inEpoch ▸ Nat.le_refl _)
              have ne : data.slot.toNat ≠ slot.toNat := fun h => first (UInt64.toNat_inj.mp h)
              rw [UInt64.le_iff_toNat_le] at low ⊢
              omega
            obtain ⟨s', d', sOk', dOk', eq'⟩ := id due
            obtain ⟨st, stOk, -, stLe⟩ := exists_timeAtSlotMs_of_le above sOk'
            cases nextStartOk.symm.trans stOk
            have := UInt64.le_iff_toNat_le.mp stLe
            have leFinal := whole _ _ inEpoch due
            exact stay (e.world n).time (by omega) (by omega) a member n head rfl ready headOk
        -- The voter's block at the root is the block that the holder keeps, so it is of `slot`.
        have atBoundary (block : BeaconBlock preset fork)
            (found : ((e.world k).state v).blocks[root]? = some block) : block.slot = slot := by
          rw [agree v honest u holder k j bound heldBound root block held found heldFound]
          exact heldSlot
        obtain ⟨target, rootState, stored, source⟩ := link_of_anchored_duty anchored start anchorEq
          roots cover honest duty (Nat.le_refl _) (Nat.lt_succ_self _) bound inEpoch firstSlot
          afterAnchor atBoundary
        exact ⟨target, k, rootState, bound, stored, source⟩
      refine .inl ⟨fun v honest i inTime message sent data signs inEpoch => ?_,
        fun w receiver k lastK ready sameEpoch => ?_⟩
      · obtain ⟨target, k, rootState, bound, stored, source⟩ :=
          linked v honest i inTime message sent data signs inEpoch
        refine ⟨target, ⟨k, rootState, bound, stored⟩, fun u' member n other bound' stored' => ?_⟩
        -- Honest stores agree on blocks, so they agree on the state at the root.
        have same := e.blockStates_eq anchored (start v honest) (start u' member)
          (fun r => agree v honest u' member k n bound bound' r) stored stored'
        rw [← same]
        exact source
      · have fw := e.forwardReachable
          (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) k w receiver
        obtain ⟨now, nowOk, -⟩ := fw.slots_le_current slots anchorSlot
        obtain ⟨v, honest, i, le, message, sent, data, signs, target, -⟩ :=
          signed w receiver k now (Nat.zero_le _) lastK ready nowOk (sameEpoch ▸ newer)
        obtain ⟨n, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
        obtain ⟨_, -, -, -, -, honestData, -⟩ := duty
        obtain ⟨head, block, headState, state, -, -, -, -, made⟩ := honestData
        obtain ⟨-, -, dataSlot, -, -, targetEpoch⟩ := getAttestationData_eq_ok_iff.mp made
        have inEpoch : computeEpochAtSlot preset data.slot = epoch := by
          rw [← sameEpoch, ← target, targetEpoch, dataSlot]
          rfl
        rw [← target]
        exact (linked v honest i (le.trans lastK) message sent data signs inEpoch).1
    · exact .inr (.inl collision)
  · exact .inr (.inl (collision.mono inside))
  · obtain ⟨w, member, i, k, ik, inTime, ev⟩ := evidence
    exact .inr (.inr ⟨w, member, i, k, ik, inTime.trans inside, ev⟩)

/-- Before Gloas, two consecutive agreed epoch starts with included honest quorums finalize.

A chain from Altair includes, for each epoch, unslashed honest votes with two thirds of its stake.

Then the chain's step out of the second epoch finalizes the first checkpoint.

Otherwise honest stores collide, or a store gives direct-safety evidence. -/
theorem finalized_of_two_agreed_first_slots_or_evidence {Δ last : ℕ}
    -- The fork is before Gloas.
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
    -- The proposer score of such a stake fits in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epoch of the latest 64-bit time plus the history of mixes fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    {checkpoint : Checkpoint} {slot : Slot}
    -- The slot `slot` is the first slot of the first checkpoint's epoch.
    (firstSlot : computeStartSlotAtEpoch preset checkpoint.epoch = .ok slot)
    -- That slot is after the anchor block.
    (afterAnchor : anchorBlock.slot < slot)
    -- The checkpoint's epoch is after the anchor's justified epoch.
    (newer : anchor.justifiedCheckpoint.epoch < checkpoint.epoch)
    -- The execution has started by `voteTime`.
    {voteTime : ℕ} (started : e.startTime ≤ voteTime)
    -- The time `voteTime` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- The slot `slotAfter` follows `slot`.
    {slotAfter : Slot} {slotAfterStart : UInt64} (slotAfterOk : addChecked slot 1 = .ok slotAfter)
    -- The slot `slotAfter` starts at `slotAfterStart`.
    (slotAfterStartOk : computeTimeAtSlotMs config genesisTimeMs slotAfter = .ok slotAfterStart)
    -- The window of the first epoch ends at `final`, by `last`.
    {final : ℕ} (inside : final ≤ last)
    -- Each attestation deadline of the first epoch is by `final`.
    (whole : ∀ s time, computeEpochAtSlot preset s = checkpoint.epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final)
    -- At the deadline of `slot`, each up-to-date honest head descends from the first root.
    (voted : HonestHeadsCover (e := e) checkpoint.root voteTime (voteTime + 1))
    -- By `last`, an honest store holds the block at the first root, and it is of `slot`.
    (atFirst : ∃ u ∈ J, ∃ j block, (e.world j).time ≤ last ∧
      ((e.world j).state u).blocks[checkpoint.root]? = some block ∧ block.slot = slot)
    -- From `slotAfter` to `final`, the justified block is on the first root, or it is viable.
    (viable : RootViable (e := e) checkpoint.root slotAfterStart.toNat final)
    -- Up to `final`, honest voters with ended duties since `slot` outweigh others' conflicts.
    (honestHeavier :
      HonestVotersOutweigh (e := e) checkpoint.root slot slotAfterStart.toNat final)
    {nextCheckpoint : Checkpoint} {nextSlot : Slot}
    -- The slot `nextSlot` is the first slot of the second checkpoint's epoch.
    (nextFirstSlot : computeStartSlotAtEpoch preset nextCheckpoint.epoch = .ok nextSlot)
    -- The execution has started by `nextVoteTime`.
    {nextVoteTime : ℕ} (nextStarted : e.startTime ≤ nextVoteTime)
    -- The time `nextVoteTime` is the attestation deadline of `nextSlot`.
    (nextDeadline : IsAttestationDeadline fork config genesisTimeMs nextSlot nextVoteTime)
    {nextSlotAfter : Slot} {nextSlotAfterStart : UInt64}
    -- The slot `nextSlotAfter` follows `nextSlot`.
    (nextSlotAfterOk : addChecked nextSlot 1 = .ok nextSlotAfter)
    -- The slot `nextSlotAfter` starts at `nextSlotAfterStart`.
    (nextSlotAfterStartOk :
      computeTimeAtSlotMs config genesisTimeMs nextSlotAfter = .ok nextSlotAfterStart)
    -- The window of the second epoch ends at `nextFinal`, by `last`.
    {nextFinal : ℕ} (nextInside : nextFinal ≤ last)
    -- Each attestation deadline of the second epoch is by `nextFinal`.
    (nextWhole : ∀ s time, computeEpochAtSlot preset s = nextCheckpoint.epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ nextFinal)
    -- At the deadline of `nextSlot`, each up-to-date honest head descends from the second root.
    (nextVoted : HonestHeadsCover (e := e) nextCheckpoint.root nextVoteTime (nextVoteTime + 1))
    -- By `last`, an honest store holds the block at the second root, and it is of `nextSlot`.
    (nextAtFirst : ∃ u ∈ J, ∃ j block, (e.world j).time ≤ last ∧
      ((e.world j).state u).blocks[nextCheckpoint.root]? = some block ∧ block.slot = nextSlot)
    -- After `nextSlot`, to `nextFinal`, the justified block is on the second root, or it is viable.
    (nextViable : RootViable (e := e) nextCheckpoint.root nextSlotAfterStart.toNat nextFinal)
    -- Up to `nextFinal`, honest voters with duties since `nextSlot` outweigh others' conflicts.
    (nextHonestHeavier : HonestVotersOutweigh (e := e) nextCheckpoint.root nextSlot
      nextSlotAfterStart.toNat nextFinal)
    -- A run of the chain goes from `opening` to `closing`.
    {opening closing : ForkedBeaconState preset} (run : Run config checks opening closing)
    -- It ends at Altair or later.
    (altair : .altair ≤ closing.fork)
    -- It starts in the first checkpoint's epoch.
    (openingEpoch : getCurrentEpoch opening.state = checkpoint.epoch)
    -- It ends in that epoch.
    (closingEpoch : getCurrentEpoch closing.state = checkpoint.epoch)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < checkpoint.epoch)
    -- It ends at the last slot of that epoch.
    (closingSlot : (closing.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It reads the first root as the block root of that epoch.
    (rootOk : getBlockRoot closing.state checkpoint.epoch = .ok checkpoint.root)
    {voters : Finset ValidatorIndex}
    -- Each voter is honest, signed a vote in the epoch by `last`, and the run includes it.
    (included : ∀ v ∈ voters, v ∈ J ∧ ∃ data : AttestationData,
      computeEpochAtSlot preset data.slot = checkpoint.epoch ∧
      (∃ k, (e.world k).time ≤ last ∧ ∃ message ∈ (e.world k).sent,
        (v, data) ∈ statements config checks anchorState anchorBlock message) ∧
      run.IncludesTargetVote data.target v)
    -- No voter is slashed at the end of the run.
    (unslashed : ∀ v ∈ voters,
      (closing.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- The voters hold at least two thirds of the active stake of the epoch.
    (quorum : 2 * Models.stake (fun v => balanceAt closing.state v.toNat)
        (getActiveValidatorIndices closing.state checkpoint.epoch).toFinset ≤
      3 * Models.stake (fun v => balanceAt closing.state v.toNat) voters)
    {nextOpening nextClosing after : ForkedBeaconState preset}
    -- The slot step at the end of the run starts the next epoch at `nextOpening`.
    (advanced : advanceSlotAcross config checks closing = .ok nextOpening)
    -- A second run goes from `nextOpening` to `nextClosing`.
    (nextRun : Run config checks nextOpening nextClosing)
    -- It starts in the second checkpoint's epoch.
    (nextOpeningEpoch : getCurrentEpoch nextOpening.state = nextCheckpoint.epoch)
    -- It ends in that epoch.
    (nextClosingEpoch : getCurrentEpoch nextClosing.state = nextCheckpoint.epoch)
    -- It ends at the last slot of that epoch.
    (nextClosingSlot : (nextClosing.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It reads the second root as the block root of that epoch.
    (nextRootOk : getBlockRoot nextClosing.state nextCheckpoint.epoch = .ok nextCheckpoint.root)
    {nextVoters : Finset ValidatorIndex}
    -- Each next voter is honest, signed a vote in that epoch by `last`, and the run includes it.
    (nextIncluded : ∀ v ∈ nextVoters, v ∈ J ∧ ∃ data : AttestationData,
      computeEpochAtSlot preset data.slot = nextCheckpoint.epoch ∧
      (∃ k, (e.world k).time ≤ last ∧ ∃ message ∈ (e.world k).sent,
        (v, data) ∈ statements config checks anchorState anchorBlock message) ∧
      nextRun.IncludesTargetVote data.target v)
    -- No next voter is slashed at the end of the second run.
    (nextUnslashed : ∀ v ∈ nextVoters,
      (nextClosing.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- The next voters hold at least two thirds of the active stake of the second epoch.
    (nextQuorum : 2 * Models.stake (fun v => balanceAt nextClosing.state v.toNat)
        (getActiveValidatorIndices nextClosing.state nextCheckpoint.epoch).toFinset ≤
      3 * Models.stake (fun v => balanceAt nextClosing.state v.toNat) nextVoters)
    -- The slot step at the end of the second run leads to `after`.
    (left : advanceSlotAcross config checks nextClosing = .ok after) :
    -- The step out of the second epoch finalizes the first checkpoint.
    after.state.finalizedCheckpoint = checkpoint ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  by_cases rest : HonestCollision (e := e) last ∨ HistoricalDirectSafetyEvidence (e := e) pre last
  · exact .inr rest
  refine .inl ?_
  -- The second epoch follows the first, so it is also after the anchor.
  have step := advanceSlotAcross_epoch_of_lastSlot advanced closingSlot
  rw [nextOpeningEpoch, closingEpoch] at step
  have nextNewer : anchor.justifiedCheckpoint.epoch < nextCheckpoint.epoch := by
    have := UInt64.lt_iff_toNat_lt.mp newer
    rw [UInt64.lt_iff_toNat_lt]
    omega
  have nextAfterAnchor : anchorBlock.slot < nextSlot := by
    have low := (computeStartSlotAtEpoch_ok_iff.mp firstSlot).2
    have high := (computeStartSlotAtEpoch_ok_iff.mp nextFirstSlot).2
    rw [step, Nat.succ_mul] at high
    have := UInt64.lt_iff_toNat_lt.mp afterAnchor
    rw [UInt64.lt_iff_toNat_lt]
    omega
  -- In each epoch, every honest vote targets the agreed checkpoint.
  have agreed := (honestVotes_and_justified_of_agreed_first_slot_or_evidence (e := e) before sync
    slots fits prompt votes anchorCtx signed roots absent bounded parameters genesis pre heldEarly
    enough terminal ceiling scoreFits seeds firstSlot afterAnchor newer started deadline
    slotAfterOk slotAfterStartOk inside whole voted atFirst viable honestHeavier).resolve_right rest
  have nextAgreed := (honestVotes_and_justified_of_agreed_first_slot_or_evidence (e := e) before
    sync slots fits prompt votes anchorCtx signed roots absent bounded parameters genesis pre
    heldEarly enough terminal ceiling scoreFits seeds nextFirstSlot nextAfterAnchor nextNewer
    nextStarted nextDeadline nextSlotAfterOk nextSlotAfterStartOk nextInside nextWhole nextVoted
    nextAtFirst nextViable nextHonestHeavier).resolve_right rest
  -- So the included honest votes are votes for the two checkpoints.
  have targets : ∀ v ∈ voters,
      run.IncludesTargetVote
        { epoch := getCurrentEpoch closing.state, root := checkpoint.root } v := by
    intro v member
    obtain ⟨honest, data, inEpoch, ⟨k, inTime, message, sent, signs⟩, inRun⟩ := included v member
    rw [(agreed.1 v honest k inTime message sent data signs inEpoch).1] at inRun
    rwa [closingEpoch]
  have nextTargets : ∀ v ∈ nextVoters, nextRun.IncludesTargetVote
      { epoch := getCurrentEpoch nextClosing.state, root := nextCheckpoint.root } v := by
    intro v member
    obtain ⟨honest, data, inEpoch, ⟨k, inTime, message, sent, signs⟩, inRun⟩ :=
      nextIncluded v member
    rw [(nextAgreed.1 v honest k inTime message sent data signs inEpoch).1] at inRun
    rwa [nextClosingEpoch]
  have finalized := Run.finalized_of_included parameters.lookahead run altair
    (openingEpoch.trans closingEpoch.symm) closingSlot (by rwa [closingEpoch])
    (by rwa [closingEpoch]) targets unslashed (by rwa [closingEpoch]) advanced nextRun
    (nextOpeningEpoch.trans nextClosingEpoch.symm) nextClosingSlot (by rwa [nextClosingEpoch])
    nextTargets nextUnslashed (by rwa [nextClosingEpoch]) left
  rw [finalized, closingEpoch]

end EthLib.Consensus.Models.Network.Execution
