module

public import EthLib.Consensus.Proofs.ForkChoice.HonestBlockPersistence
public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: two consecutive agreed epoch-start slots finalize the first epoch

Before Gloas, agreement at the first slot of an epoch fixes every honest vote of that epoch.

When two consecutive epochs agree and a chain includes honest quorums, the first finalizes.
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

/-- One agreed block at the start of an epoch fixes every honest vote of that epoch.

No up-to-date honest store justifies another checkpoint of that epoch up to the time bound.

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
    {epoch : Epoch} {slot next : Slot} {voteTime final : ℕ} {nextStart : UInt64}
    -- The slot `slot` is the first of `epoch`, and `voteTime` is no earlier than the start.
    (started : e.startTime ≤ voteTime) (inside : final ≤ last)
    -- The time `voteTime` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- The slot `next` follows `slot`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The slot `next` starts at `nextStart`.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- At that one deadline, each up-to-date honest head descends from `root`.
    {root : Root} (voted : HonestHeadsCover (e := e) root voteTime (voteTime + 1))
    -- From the next slot to `final`, the justified block is on `root`, or `root` is viable.
    (viable : RootViable (e := e) root nextStart.toNat final)
    -- Up to `final`, honest voters with ended duties since `slot` outweigh others' conflicts.
    (honestHeavier : ∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ state : BeaconState preset fork,
        ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
          .ok state →
        ∀ lower : ((e.world k).state w).ParentsBelow, ∃ voters : Finset ValidatorIndex,
          (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
            ∃ duty after committee afterStart, slot ≤ duty ∧
              assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
              computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
              afterStart.toNat ≤ (e.world k).time) ∧
          Models.stake (balanceAt state)
              ((Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
                (fun i => ((e.world k).state w).latestVote i.toUInt64) (some root)).filter
                  (· ∉ voters.image UInt64.toNat)) +
              ((e.world k).state w).boostScore config <
            Models.stake (fun v => balanceAt state v.toNat) voters)
    -- The slot is the first of its epoch.
    (firstSlot : computeStartSlotAtEpoch preset epoch = .ok slot)
    -- The slot is after the anchor, and the epoch is after the anchor's justified epoch.
    (afterAnchor : anchorBlock.slot < slot) (newer : anchor.justifiedCheckpoint.epoch < epoch)
    -- The block that honest stores hold at `root` is of that slot.
    (atFirst : ∀ v ∈ J, ∀ k block, (e.world k).time ≤ last →
      ((e.world k).state v).blocks[root]? = some block → block.slot = slot)
    -- The window up to `final` contains the attestation deadline of each slot of the epoch.
    (whole : ∀ s time, computeEpochAtSlot preset s = epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final) :
    -- One source serves every honest vote of the epoch sent by `last`, targeting `root` at `epoch`.
    ((∃ source, ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
      (v, data) ∈ statements config checks anchorState anchorBlock message →
      computeEpochAtSlot preset data.slot = epoch →
      data.source = source ∧ data.target = ⟨epoch, root⟩) ∧
      -- No up-to-date honest store justifies another checkpoint of that epoch by `last`.
      ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
        UpToDate config checks sources (e.world k).time ((e.world k).view w)
          ((e.world k).state w) →
        ∀ checkpoint, ((e.world k).state w).justifiedCheckpoint = checkpoint →
          checkpoint.epoch = epoch → checkpoint = ⟨epoch, root⟩) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have persist := honestHeadsCover_of_agreed_or_evidence (e := e) (last := final)
    before sync slots fits
    (fun w member slot' slotStart sOk low high =>
      prompt w member slot' slotStart sOk low (high.trans inside))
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
  rcases persist with ⟨stay, _⟩ | collision | evidence
  · rcases e.blocksAgree_or_collision last with agree | collision
    · obtain ⟨anchored, anchorEq, -, start⟩ := anchorCtx
      have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
      -- Each honest vote of the epoch is cast from a head descending from the block.
      have linked : ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
          (v, data) ∈ statements config checks anchorState anchorBlock message →
          computeEpochAtSlot preset data.slot = epoch →
          data.target = ⟨epoch, root⟩ ∧ ∃ k rootState, (e.world k).time ≤ last ∧
            ((e.world k).state v).blockStates[root]? = some rootState ∧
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
            exact voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) a member j head (by omega)
              ready headOk
          · have above : next ≤ data.slot := by
              have nextVal : next.toNat = slot.toNat + 1 := by
                simpa using (addChecked_ok_iff.mp nextOk).2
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
            have leFinal := whole _ _ inEpoch due
            exact stay (e.world j).time (by omega) (by omega) a member j head rfl ready headOk
        obtain ⟨target, rootState, stored, source⟩ := link_of_anchored_duty anchored start anchorEq
          roots cover honest duty (Nat.le_refl _) (Nat.lt_succ_self _) bound inEpoch firstSlot
          afterAnchor (fun block => atFirst v honest k block bound)
        exact ⟨target, k, rootState, bound, stored, source⟩
      refine .inl ⟨?_, fun w receiver k lastK ready checkpoint isIt sameEpoch => ?_⟩
      · by_cases some : ∃ u ∈ J, ∃ k rootState, (e.world k).time ≤ last ∧
            ((e.world k).state u).blockStates[root]? = some rootState
        · obtain ⟨u, member, k, rootState, bound, stored⟩ := some
          refine ⟨rootState.currentJustifiedCheckpoint, fun v honest i inTime message sent data
            signs inEpoch => ?_⟩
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
    · exact .inr (.inl collision)
  · obtain ⟨a, ha, b, hb, i, j, hi, hj, found⟩ := collision
    exact .inr (.inl ⟨a, ha, b, hb, i, j, hi.trans inside, hj.trans inside, found⟩)
  · obtain ⟨w, member, i, k, ik, inTime, ev⟩ := evidence
    exact .inr (.inr ⟨w, member, i, k, ik, inTime.trans inside, ev⟩)

/-- Two consecutive agreed epoch-start slots with included honest quorums finalize the first.

No up-to-date honest store justifies a rival of either checkpoint up to the time bound.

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
    {cp : Bool → Checkpoint} {slot next : Bool → Slot} {voteTime final : Bool → ℕ}
    {nextStart : Bool → UInt64}
    -- For each of two epochs, `voteTime i` is no earlier than the start.
    (started : ∀ i, e.startTime ≤ voteTime i)
    -- Each epoch window ends by `last`.
    (inside : ∀ i, final i ≤ last)
    -- Each `voteTime i` is the attestation deadline of `slot i`.
    (deadline : ∀ i, IsAttestationDeadline fork config genesisTimeMs (slot i) (voteTime i))
    -- Each `next i` follows `slot i`.
    (nextOk : ∀ i, addChecked (slot i) 1 = .ok (next i))
    -- Each `next i` starts at `nextStart i`.
    (nextStartOk : ∀ i, computeTimeAtSlotMs config genesisTimeMs (next i) = .ok (nextStart i))
    -- At the deadline of that one slot, each up-to-date honest head descends from `cp i`.
    (voted : ∀ i, HonestHeadsCover (e := e) (cp i).root (voteTime i) (voteTime i + 1))
    -- From the next slot to `final i`, the justified block is on `cp i`, or `cp i` is viable.
    (viable : ∀ i, RootViable (e := e) (cp i).root (nextStart i).toNat (final i))
    -- Up to `final i`, honest voters with ended duties since `slot i` outweigh others' conflicts.
    (honestHeavier : ∀ i, ∀ w ∈ J, ∀ k, (nextStart i).toNat ≤ (e.world k).time →
      (e.world k).time ≤ final i →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ state : BeaconState preset fork,
        ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
          .ok state →
        ∀ lower : ((e.world k).state w).ParentsBelow, ∃ voters : Finset ValidatorIndex,
          (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
            ∃ duty after committee afterStart, slot i ≤ duty ∧
              assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
              computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
              afterStart.toNat ≤ (e.world k).time) ∧
          Models.stake (balanceAt state)
              ((Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
                (fun j => ((e.world k).state w).latestVote j.toUInt64) (some (cp i).root)).filter
                  (· ∉ voters.image UInt64.toNat)) +
              ((e.world k).state w).boostScore config <
            Models.stake (fun v => balanceAt state v.toNat) voters)
    -- Each slot is the first of its epoch.
    (firstSlot : ∀ i, computeStartSlotAtEpoch preset (cp i).epoch = .ok (slot i))
    -- Each first slot is after the anchor block.
    (afterAnchor : ∀ i, anchorBlock.slot < slot i)
    -- Each epoch is after the anchor's justified epoch.
    (newer : ∀ i, anchor.justifiedCheckpoint.epoch < (cp i).epoch)
    -- The block that honest stores hold at the root is of that slot.
    (atFirst : ∀ i, ∀ v ∈ J, ∀ k block, (e.world k).time ≤ last →
      ((e.world k).state v).blocks[(cp i).root]? = some block → block.slot = slot i)
    -- The window up to `final i` contains the attestation deadline of each slot of the epoch.
    (whole : ∀ i s time, computeEpochAtSlot preset s = (cp i).epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final i)
    -- A chain runs through both epochs.
    {first stop : Bool → ForkedBeaconState preset} {after : ForkedBeaconState preset}
    (run : ∀ i, Run config checks (first i) (stop i))
    -- A slot step leads from the first epoch's end to the second epoch's start.
    (advanced : advanceSlotAcross config checks (stop false) = .ok (first true))
    -- A slot step leads out of the second epoch to `after`.
    (left : advanceSlotAcross config checks (stop true) = .ok after)
    -- The first epoch ends at Altair or later.
    (altair : .altair ≤ (stop false).fork)
    -- The first epoch is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < (cp false).epoch)
    -- Each run starts in its epoch.
    (firstEpoch : ∀ i, getCurrentEpoch (first i).state = (cp i).epoch)
    -- Each run ends in its epoch.
    (stopEpoch : ∀ i, getCurrentEpoch (stop i).state = (cp i).epoch)
    -- Each run ends at the last slot of its epoch.
    (lastSlot : ∀ i, ((stop i).state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The state at the end of each epoch reads `cp i` as the block root of its epoch.
    (rootOk : ∀ i, getBlockRoot (stop i).state (cp i).epoch = .ok (cp i).root)
    {voters : Bool → Finset ValidatorIndex}
    -- Each voter is honest, signed a vote in the epoch by `last`, and the chain includes its vote.
    (included : ∀ i, ∀ v ∈ voters i, v ∈ J ∧ ∃ data : AttestationData,
      computeEpochAtSlot preset data.slot = (cp i).epoch ∧
      (∃ k, (e.world k).time ≤ last ∧ ∃ message ∈ (e.world k).sent,
        (v, data) ∈ statements config checks anchorState anchorBlock message) ∧
      (run i).IncludesTargetVote data.target v)
    -- Every voter in each quorum is unslashed at the end of its epoch.
    (unslashed : ∀ i, ∀ v ∈ voters i,
      ((stop i).state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- Each voter set holds two thirds of the active stake of its epoch.
    (quorum : ∀ i, 2 * Models.stake (fun v => balanceAt (stop i).state v.toNat)
        (getActiveValidatorIndices (stop i).state (cp i).epoch).toFinset ≤
      3 * Models.stake (fun v => balanceAt (stop i).state v.toNat) (voters i)) :
    -- The chain finalizes the first of the two checkpoints when the second epoch ends.
    (after.state.finalizedCheckpoint = cp false ∧
      -- No up-to-date honest store justifies a rival of either checkpoint by `last`.
      ∀ i, ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
        UpToDate config checks sources (e.world k).time ((e.world k).view w)
          ((e.world k).state w) →
        ∀ checkpoint, ((e.world k).state w).justifiedCheckpoint = checkpoint →
          checkpoint.epoch = (cp i).epoch → checkpoint = cp i) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  by_cases rest : HonestCollision (e := e) last ∨ HistoricalDirectSafetyEvidence (e := e) pre last
  · exact .inr rest
  have link := fun i => (honestVotes_and_justified_of_agreed_first_slot_or_evidence (e := e)
    before sync slots fits prompt votes anchorCtx signed roots absent bounded parameters genesis
    pre heldEarly enough terminal ceiling scoreFits seeds (started i) (inside i) (deadline i)
    (nextOk i) (nextStartOk i) (voted i) (viable i) (honestHeavier i) (firstSlot i)
    (afterAnchor i) (newer i) (atFirst i) (whole i)).resolve_right rest
  have targets : ∀ i, ∀ v ∈ voters i, (run i).IncludesTargetVote (cp i) v := by
    intro i v member
    obtain ⟨honest, data, inEpoch, ⟨k, inTime, message, sent, signs⟩, inRun⟩ :=
      included i v member
    obtain ⟨⟨source, same⟩, -⟩ := link i
    have target := (same v honest k inTime message sent data signs inEpoch).2
    rwa [target] at inRun
  have shape : ∀ i, cp i = { epoch := getCurrentEpoch (stop i).state, root := (cp i).root } := by
    intro i
    rw [stopEpoch i]
  refine .inl ⟨?_, fun i w member k low ready => (link i).2 w member k low ready⟩
  rw [shape false]
  exact Run.finalized_of_included parameters.lookahead (run false) altair
    ((firstEpoch _).trans (stopEpoch _).symm)
    (lastSlot _) (by rw [stopEpoch]; exact late) (by rw [stopEpoch]; exact rootOk _)
    (fun v member => shape false ▸ targets false v member) (unslashed _)
    (by rw [stopEpoch]; exact quorum _) advanced (run true)
    ((firstEpoch _).trans (stopEpoch _).symm) (lastSlot _) (by rw [stopEpoch]; exact rootOk _)
    (fun v member => shape true ▸ targets true v member) (unslashed _)
    (by rw [stopEpoch]; exact quorum _) left

end EthLib.Consensus.Models.Network.Execution
