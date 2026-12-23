module

public import EthLib.Consensus.Proofs.LivenessPq
public import EthLib.Consensus.Proofs.LivenessRecentVotes
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochParticipation
import EthLib.Consensus.Proofs.Transition.FfgTwoEpochs
import EthLib.Consensus.Proofs.Transition.ParticipationFrames
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: from PQ an honest epoch gathers the late votes of the epoch before

From PQ a block carries a vote at least `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot.

So the votes of the last slots of an epoch reach blocks only in the next epoch.

There they set the target flags of the previous epoch, which the next epoch step reads.

The flags of the other slots of the epoch move there at the epoch step.

So at the end of the next epoch, every slot of the epoch has its honest votes gathered.

Three ends of epochs in a row that justify the previous epoch then finalize.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss
  Cryptography.Vrf

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {signing : XmssSigning}

/-! ## No fork after PQ -/

/-- From PQ no upgrade is ever due, since no fork follows. -/
theorem upgradeDue_of_pq {forked : ForkedBeaconState preset} (pq : .pq ≤ forked.fork) :
    upgradeDue config forked = false := by
  obtain ⟨fork, state⟩ := forked
  have atLeast : Fork.pq ≤ fork := pq
  cases fork <;> first
    | exact absurd atLeast (by decide)
    | simp [upgradeDue, Config.nextConsensusFork]

/-- From PQ a step of a chain stays in its fork. -/
theorem ChainStep.fork_eq_of_pq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (pq : .pq ≤ forked.fork) :
    after.fork = forked.fork := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, _, upgraded⟩ := bind_ok_iff.mp computed
    rw [processUpgrades_of_not_due (upgradeDue_of_pq (forked := ⟨forked.fork, advanced⟩) pq)]
      at upgraded
    cases upgraded
    rfl
  | block => rfl

/-- From PQ, steps of a chain stay in the fork of their first state. -/
theorem fork_eq_of_chainSteps_of_pq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (pq : .pq ≤ first.fork) : last.fork = first.fork := by
  induction steps with
  | refl => rfl
  | tail _ step same => exact (step.fork_eq_of_pq (same ▸ pq)).trans same

/-! ## The rotation of the flags -/

/-- A step that keeps each flag below the earlier size of the registry, and does not shrink it. -/
private def FlagsForward {fork : Fork} (state after : BeaconState preset fork) : Prop :=
  state.validators.data.size ≤ after.validators.data.size ∧ ParticipationKeptBelow state after

/-- A step that keeps both lists of flags and the registry keeps each flag. -/
private theorem FlagsForward.of_kept {fork : Fork} {state after : BeaconState preset fork}
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (kept : ParticipationKept state after) : FlagsForward state after :=
  ⟨grows, kept.below⟩

/-- The steps of an epoch that the epoch frame laws name keep each flag of an existing validator. -/
private theorem flagsForwardLaws {fork : Fork} : EpochFrameLaws (@FlagsForward preset fork) where
  refl state := ⟨Nat.le_refl _, ParticipationKeptBelow.refl state⟩
  trans one two := ⟨Nat.le_trans one.1 two.1, one.2.trans two.2 one.1⟩
  setValidatorAt set _ _ _ _ _ := by
    have size := Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact FlagsForward.of_kept size ⟨rfl, rfl⟩
  increaseBalance ok := .of_kept (frame_increaseBalance ok).registryGrows (flags_increase ok)
  decreaseBalance ok := .of_kept (frame_decreaseBalance ok).registryGrows (flags_decrease ok)
  initiateValidatorExit ok :=
    .of_kept (frame_initiateValidatorExit ok).registryGrows (flags_exit ok)
  addValidatorToRegistry ok fresh :=
    ⟨(frame_addValidatorToRegistry ok fresh).registryGrows, flagsBelow_add ok⟩
  eth1DataVotes _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  inactivityScores _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  slashings _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  randaoMixes _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  historicalRoots _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  historicalSummaries _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  participationRecords _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  pendingDeposits _ _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  pendingConsolidations _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  syncCommittees _ _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  proposerLookahead _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  ptcWindow _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩
  aggregationWindow _ _ := .of_kept (Nat.le_refl _) ⟨rfl, rfl⟩

/-- From PQ, the slot step out of the last slot of an epoch stays in the fork.

It does not shrink the registry.

Each target flag of the current epoch inside the registry becomes one of the previous epoch. -/
theorem advanceSlotAcross_rotatesTargetFlags {fork : Fork} {z : BeaconState preset fork}
    {next : ForkedBeaconState preset} (pq : .pq ≤ fork)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok next)
    (last : (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    ∃ after : BeaconState preset fork, next = ⟨fork, after⟩ ∧
      z.validators.data.size ≤ after.validators.data.size ∧
      ∀ (altair : .altair ≤ fork) (position : Nat), position < z.validators.data.size →
        TargetFlagAt (z.currentEpochParticipation altair) position →
          TargetFlagAt (after.previousEpochParticipation altair) position := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_of_not_due (upgradeDue_of_pq (forked := ⟨fork, advanced⟩) pq)] at upgraded
  cases upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_mod, run.next_toNat] using last
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  rw [processEpochIfLastSlot_of_boundary boundary, cachedEq, processEpoch_of_altair altair]
    at epochedOk
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    flagsForwardLaws.processEpochAltair_rotationSplit (fun _ paid => by
      rw [processBuilderPendingPayments_eq paid]
      exact FlagsForward.of_kept (Nat.le_refl _) ⟨rfl, rfl⟩) epochedOk
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  -- Caching the roots and justification keep the registry and the flags.
  have justifiedSize : justified.validators.data.size = z.validators.data.size := by
    rw [keeps.2.2.2.2.2.1]
  refine ⟨_, rfl, ?_, fun altair position inside ⟨flags, found, set⟩ => ⟨flags, ?_, set⟩⟩
  · rw [← justifiedSize]
    exact Nat.le_trans head.1 tail.1
  have justifiedFound : (justified.currentEpochParticipation altair).data[position]? =
      some flags := by
    rw [keeps.2.2.2.2.2.2.2.2.2]
    exact found
  -- The steps up to the rotation keep the flag, which then moves to the previous epoch.
  have rootedFound :=
    ((head.2 altair position (justifiedSize ▸ inside)).2).trans justifiedFound
  have rotatedFound : ((processParticipationFlagUpdates rooted altair).previousEpochParticipation
      altair).data[position]? = some flags := by
    rw [processParticipationFlagUpdates_previous]
    exact rootedFound
  exact ((tail.2 altair position
    (Nat.lt_of_lt_of_le (justifiedSize ▸ inside) head.1)).1).trans rotatedFound

/-! ## The votes of a whole epoch -/

/-- The flags of every slot of the previous epoch, at a state.

Each honest member of each committee of such a slot holds the target flag of the previous epoch.

The justification test of the previous epoch reads these flags at the last slot of the epoch. -/
def PreviousVotesGathered (config : Config) (honest : Finset ValidatorIndex) {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (slot : Slot),
    computeEpochAtSlot preset slot = getPreviousEpoch state →
    ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
      index < getCommitteeCountPerSlot config state (getPreviousEpoch state) →
      getBeaconCommittee config state slot index = .ok members →
      ∀ member ∈ members, member ∈ honest →
        TargetFlagAt (state.previousEpochParticipation altair) member.toNat

/-- From PQ, at a state of an epoch, the votes of every slot of the epoch before are gathered.

The epoch before ended at a state with its early votes gathered, all but the last few slots.

The slot step out of it moved those flags to the previous epoch.

Steps through the epoch then kept them, and gathered the late votes of the other slots.

Each such late slot is one that `late` takes, with a proposal of the next epoch in reach. -/
theorem previousVotesGathered_of_rotation {fork : Fork} {z : BeaconState preset fork}
    {next : ForkedBeaconState preset} {v : BeaconState preset next.fork}
    {honest : Finset ValidatorIndex} {late : Slot → Prop} {proposals : Set Slot} {delay gap : Nat}
    (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok next)
    (last : (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (gathered : VotesGatheredWith config honest delay z)
    (steps : Relation.ReflTransGen (ChainStep config checks) next ⟨next.fork, v⟩)
    (same : getCurrentEpoch v = getCurrentEpoch next.state)
    (kept : ∀ (altair : .altair ≤ next.fork) (position : Nat),
      position < next.state.validators.data.size →
        TargetFlagAt (next.state.previousEpochParticipation altair) position →
          TargetFlagAt (v.previousEpochParticipation altair) position)
    (lateGathered : ∀ (altair : .altair ≤ next.fork) (slot : Slot),
      computeEpochAtSlot preset slot = getPreviousEpoch v →
      computeEpochAtSlot preset slot ≠ getCurrentEpoch v → late slot →
      (∃ proposal ∈ proposals, slot < proposal ∧ slot.toNat + delay ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = getCurrentEpoch v ∧
        proposal.toNat ≤ slot.toNat + gap) →
      ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
        index < getCommitteeCountPerSlot config v (getPreviousEpoch v) →
        getBeaconCommittee config v slot index = .ok members →
        ∀ member ∈ members, member ∈ honest →
          TargetFlagAt (v.previousEpochParticipation altair) member.toNat)
    -- Each slot among the last few of the epoch before is one that `late` takes.
    --
    -- It has a proposal of the next epoch at least the delay after it, within the gap.
    (coveredLate : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch z →
      preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat % preset.SLOTS_PER_EPOCH.toNat + delay →
      late slot ∧ ∃ proposal ∈ proposals, slot < proposal ∧ slot.toNat + delay ≤ proposal.toNat ∧
        (computeEpochAtSlot preset proposal).toNat = (computeEpochAtSlot preset slot).toNat + 1 ∧
        proposal.toNat ≤ slot.toNat + gap) :
    PreviousVotesGathered config honest v := by
  obtain ⟨after, rfl, grows, rotated⟩ := advanceSlotAcross_rotatesTargetFlags pq ok last
  obtain ⟨-, moved⟩ := headerSlot_of_advanceSlotAcross ok
  dsimp only at *
  -- The state reached is in the next epoch, whose previous epoch is the epoch of `z`.
  have nextEpoch : (getCurrentEpoch v).toNat = (getCurrentEpoch z).toNat + 1 := by
    rw [same, getCurrentEpoch_toNat, moved, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last),
      ← getCurrentEpoch_toNat]
  have previousEq := getPreviousEpoch_eq_of_next nextEpoch
  obtain ⟨committees, count, -⟩ := committeesKept_of_chainSteps apart
    (Relation.ReflTransGen.head (ChainStep.slot ok) steps) nextEpoch
  intro altair slot epoch index members inside committee member listed honestMember
  have epochZ : computeEpochAtSlot preset slot = getCurrentEpoch z := epoch.trans previousEq
  by_cases early : slot.toNat % preset.SLOTS_PER_EPOCH.toNat + delay <
      preset.SLOTS_PER_EPOCH.toNat
  · -- An early slot: its flag was set in its epoch, then rotated, then kept.
    rw [previousEq, count] at inside
    rw [committees slot index epochZ] at committee
    have position := lt_size_of_mem_getActiveValidatorIndices
      (mem_getActiveValidatorIndices_of_getBeaconCommittee committee listed)
    exact kept altair _ (Nat.lt_of_lt_of_le position grows) (rotated altair _ position
      (gathered altair slot epochZ early index members inside committee member listed
        honestMember))
  · -- A late slot: a block of the epoch gathered its vote.
    obtain ⟨lateSlot, proposal, proposed, after', delayed, proposalEpoch, within⟩ :=
      coveredLate slot epochZ (by omega)
    refine lateGathered altair slot epoch (fun equal => ?_) lateSlot ⟨proposal, proposed, after',
      delayed, UInt64.toNat_inj.mp ?_, within⟩ index members inside committee member listed
      honestMember
    · have := congrArg UInt64.toNat (equal.symm.trans epochZ)
      omega
    · rw [proposalEpoch, epochZ, nextEpoch]

/-! ## The conditions of a continuation with late votes -/

/-- The conditions on a state of the continuation at PQ, when blocks carry late votes.

A selector `late` takes the slots of the previous epoch whose votes the blocks may carry.

The room of the registry and the committees serve the justification tests.

The honest validators sign with leanXMSS at the leaves that their signers draw for their duties.
-/
structure PqLateContinuationConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (signing : XmssSigning)
    (late : Slot → Prop) (proposals : Set Slot) (gap : Nat) (w : ForkedBeaconState preset) :
    Prop where
  /-- The state is at PQ or later. -/
  pq : .pq ≤ w.fork
  /-- Assume that the registry has at most `2^40` keys.

  Then no index carries the flag of a builder index. -/
  room : w.state.validators.data.size ≤ 2 ^ 40
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config checks w = .ok next
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).length *
    ((getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64
  /-- The committees of each slot of the current epoch have values. -/
  committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch w.state →
    ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat).mapM
      (fun position => getBeaconCommittee config w.state slot position.toUInt64) = .ok committees
  /-- Each committee of the current epoch has at most the largest size of a committee.

  It serves the next epoch, which reads it for the previous epoch. -/
  committeeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch w.state →
    index < getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state) →
    getBeaconCommittee config w.state slot index = .ok committee →
      committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget.

  It also meets the PQ conditions, for a window with the late slots of the previous epoch.

  The payload votes of those late slots meet the clause of the conditions, as at their own slot.

  That is a choice of the model, as the payload votes are: the theorems hold for each such choice.
  -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config checks honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer ∧
        PqProposalConditions config checks honest key vrfSeed signing late gap w.state
          proposer ∧
        ∀ slot : Slot, IncludableSlot late gap w.state slot →
          computeEpochAtSlot preset slot = getPreviousEpoch w.state →
            payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
              getBlockRootAtSlot w.state slot = .ok data.beaconBlockRoot →
              isAttestationSameSlot w.state data = .ok true → payloadVote slot = 0

/-- Along a PQ chain within four epochs, the active list of the last epoch matches the first. -/
private theorem getActiveValidatorIndices_of_chainSteps_of_pq {x w : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x w) (pq : .pq ≤ x.fork)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (within : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4) :
    getActiveValidatorIndices w.state (getCurrentEpoch w.state) =
      getActiveValidatorIndices x.state (getCurrentEpoch w.state) := by
  have fixed : getCurrentEpoch w.state ≤ activityFixedEpoch x.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have fits := (getCurrentEpoch w.state).toNat_lt
    omega
  exact (activeKept_of_chainSteps steps (.inr pq)).getActiveValidatorIndices_eq fixed

/-- Along a PQ chain within four epochs, the committee count of the last epoch matches the first. -/
private theorem getCommitteeCountPerSlot_of_chainSteps_of_pq {x w : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x w) (pq : .pq ≤ x.fork)
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (within : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4) :
    getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state) =
      getCommitteeCountPerSlot config x.state (getCurrentEpoch w.state) := by
  have sameFork := fork_eq_of_chainSteps_of_pq steps pq
  have active := getActiveValidatorIndices_of_chainSteps_of_pq steps pq lookahead within
  unfold getCommitteeCountPerSlot
  rw [active]
  exact congrArg (fun fork => committeeCountOf config preset fork (getCurrentEpoch w.state)
    (getActiveValidatorIndices x.state (getCurrentEpoch w.state)).length.toUInt64) sameFork

/-- Along a PQ chain within four epochs, the first state's active-count product bound transfers. -/
theorem shuffleRoom_of_chainSteps_of_pq {x w : ForkedBeaconState preset}
    -- Chain steps lead from `x` to `w`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x w)
    -- The first state is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The seed lookahead reaches four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The last state stays within four epochs of the first.
    (within : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4)
    -- At the first state, active validators times epoch committees fit in 64 bits.
    (room : (getActiveValidatorIndices x.state (getCurrentEpoch w.state)).length *
      ((getCommitteeCountPerSlot config x.state (getCurrentEpoch w.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64) :
    -- The same 64-bit product bound holds at `w`.
    (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).length *
      ((getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
  rw [getActiveValidatorIndices_of_chainSteps_of_pq steps pq lookahead within,
    getCommitteeCountPerSlot_of_chainSteps_of_pq steps pq lookahead within]
  exact room

/-- Along a PQ chain within four epochs, the first state's capacity bounds each committee size. -/
theorem committeeSize_le_of_chainSteps_of_pq {x w : ForkedBeaconState preset}
    -- Chain steps lead from `x` to `w`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x w)
    -- The first state is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The seed lookahead reaches four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The last state stays within four epochs of the first.
    (within : (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 4)
    -- At the first state, the epoch committees hold all active validators of that epoch.
    (capacity : (getActiveValidatorIndices x.state (getCurrentEpoch w.state)).length ≤
      (getCommitteeCountPerSlot config x.state (getCurrentEpoch w.state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat * preset.MAX_VALIDATORS_PER_COMMITTEE.toNat)
    {slot : Slot} {index : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The slot lies in the current epoch of `w`.
    (slotEpoch : computeEpochAtSlot preset slot = getCurrentEpoch w.state)
    -- The committee at that slot and index computes to `committee`.
    (found : getBeaconCommittee config w.state slot index = .ok committee) :
    -- That committee has at most the largest committee size of the preset.
    committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  apply size_le_of_getBeaconCommittee found
  rw [slotEpoch, getActiveValidatorIndices_of_chainSteps_of_pq steps pq lookahead within,
    getCommitteeCountPerSlot_of_chainSteps_of_pq steps pq lookahead within]
  exact capacity

/-! ## The continuation through one epoch with late votes -/

/-- From PQ, an honest continuation through an epoch gathers its early votes and the late ones.

The late votes are those of the previous epoch at the slots that `late` takes.

It leaves out the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots of the epoch itself. -/
theorem exists_epochContinuationPqLate
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    -- The committee counts are valid.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the bounds of the honest block.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {s : ForkedBeaconState preset} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {proposals : Set Slot} {gap : Nat}
    -- The continuation starts at the first slot of the epoch, at PQ.
    --
    -- Its first state has a slot after its latest block header.
    (pq : .pq ≤ s.fork)
    (first : s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    (fresh : s.state.latestBlockHeader.slot < s.state.slot)
    -- Each slot of the epoch but the last few has a proposal at least the delay after it.
    --
    -- That proposal is in the epoch and within the gap.
    (covered : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch s.state →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = getCurrentEpoch s.state ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- When `late` takes a slot of the previous epoch, past genesis, it fits the shuffle in 64 bits.
    (previousShuffleRoom : (∃ slot : Slot, late slot ∧
        computeEpochAtSlot preset slot = getPreviousEpoch s.state ∧
        computeEpochAtSlot preset slot ≠ getCurrentEpoch s.state) →
      (getActiveValidatorIndices s.state (getPreviousEpoch s.state)).length *
        ((getCommitteeCountPerSlot config s.state (getPreviousEpoch s.state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- Each committee of such a late slot has at most the largest size of a committee.
    (previousCommitteeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee, late slot →
      computeEpochAtSlot preset slot = getPreviousEpoch s.state →
      computeEpochAtSlot preset slot ≠ getCurrentEpoch s.state →
      index < getCommitteeCountPerSlot config s.state (getPreviousEpoch s.state) →
      getBeaconCommittee config s.state slot index = .ok committee →
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat)
    -- Each state that an honest run from the first state reaches in the epoch meets the conditions.
    --
    -- Those runs apply blocks only at the slots of the proposals.
    --
    -- The validators sign with one key, counter and list of duties each, for all states.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks s w),
      run.HonestRecent config honest payloadVote late key vrfSeed signing → run.BlocksAt proposals →
      getCurrentEpoch w.state = getCurrentEpoch s.state →
        PqLateContinuationConditions config checks honest payloadVote key vrfSeed signing
          late proposals gap w)
    -- The signer of each honest validator has room for its duties, from its counter at the start.
    (signersRoom : signing.Room honest) :
    -- Then a run reaches the last slot of the epoch, in the same fork, with the early votes.
    --
    -- Its latest block header is at that slot or before.
    --
    -- It keeps the current justified checkpoint and the bits of justification.
    ∃ (v : BeaconState preset s.fork) (run : Run config checks s ⟨s.fork, v⟩),
      run.HonestRecent config honest payloadVote late key vrfSeed signing ∧ run.BlocksAt proposals ∧
      getCurrentEpoch v = getCurrentEpoch s.state ∧
      (v.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      v.latestBlockHeader.slot ≤ v.slot ∧
      v.currentJustifiedCheckpoint = s.state.currentJustifiedCheckpoint ∧
      v.justificationBits = s.state.justificationBits ∧
      VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat v ∧
      -- It keeps each flag of the previous epoch that the first state holds.
      (∀ (altair : .altair ≤ s.fork) (position : Nat), position < s.state.validators.data.size →
        TargetFlagAt (s.state.previousEpochParticipation altair) position →
          TargetFlagAt (v.previousEpochParticipation altair) position) ∧
      -- It holds the previous flags of each late slot with a proposal of the epoch in reach.
      ∀ (altair : .altair ≤ s.fork) (slot : Slot),
        computeEpochAtSlot preset slot = getPreviousEpoch v →
        computeEpochAtSlot preset slot ≠ getCurrentEpoch v → late slot →
        (∃ proposal ∈ proposals, slot < proposal ∧
          slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
          computeEpochAtSlot preset proposal = getCurrentEpoch v ∧
          proposal.toNat ≤ slot.toNat + gap) →
        ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
          index < getCommitteeCountPerSlot config v (getPreviousEpoch v) →
          getBeaconCommittee config v slot index = .ok members →
          ∀ member ∈ members, member ∈ honest →
            TargetFlagAt (v.previousEpochParticipation altair) member.toNat := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have altair : .altair ≤ s.fork := Nat.le_trans (by decide) pq
  refine (exists_epochContinuationLate (good := fun step =>
        step.HonestRecent config honest payloadVote late key vrfSeed signing)
      positive apart altair first fresh (fun _ => by simp only [Step.HonestRecent])
      (fun w run honestRun blocksRun same => (continuation w run honestRun blocksRun same).slot)
      covered ?_).elim fun v ⟨run, honestRun, blocksRun, same, last, behind, justified, bits,
        gathered, kept, lateGathered⟩ => ⟨v, run, honestRun, blocksRun, same, last, behind,
          justified, bits, gathered, fun _ => kept, fun _ => lateGathered⟩
  -- At a slot of a proposal the honest proposer builds its block, with no upgrade due.
  intro fork w run honestRun blocksRun same proposed fresh'
  -- The run stays in the fork of its first state, which keeps the committees of the epoch before.
  obtain ⟨sFork, start⟩ := s
  have forkEq : fork = sFork := fork_eq_of_chainSteps_of_pq (first := ⟨sFork, start⟩)
    (last := ⟨fork, w⟩) run.chainSteps pq
  subst forkEq
  have runKept := runKept_of_chainSteps run.chainSteps
  have previousEq : getPreviousEpoch w = getPreviousEpoch start :=
    UInt64.toNat_inj.mp (by rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat, same])
  obtain ⟨committeesKept, countKept⟩ := previousCommittees_of_runKept apart runKept same
  have activeKept := runKept.active.getActiveValidatorIndices_eq
    (UInt64.le_trans (getPreviousEpoch_le start) (getCurrentEpoch_le_activityFixedEpoch start))
  have conditions := continuation ⟨fork, w⟩ run honestRun blocksRun same
  obtain ⟨budget, scoreBound, proposer, proposerOk, honestProposer, proposal, pqProposal,
    previousPayload⟩ := conditions.propose proposed fresh'
  obtain ⟨voters, ⟨proposalListed, -⟩, proves, merges, aggregated, merged⟩ :=
    pqProposal.provers
  obtain ⟨after, engine, signed, due, ok, recentStep, gathers⟩ :=
    exists_honestBlock_gathersIncludedVotes valid pqProposal.pq apart periodFits roots
      gloasRoots increment scaled incrementLe committeesPositive proposerOk honestProposer fresh'
      (run.notDue_of_fresh (upgradeDue_of_pq pq) fresh') proposal pqProposal.committed
      pqProposal.inTree (pqProposal.voters_verify signersRoom)
      (pqProposal.proposer_verify signersRoom honestProposer) proposalListed
      (fun slot includable committeeIndex committee below read index member honestMember =>
        (voters slot includable committeeIndex committee below read index member honestMember).1)
      proves merges aggregated merged previousPayload
      (fun ⟨slot, includable, epoch⟩ => by
        rcases includable.1 with current | ⟨-, lateSlot⟩
        · -- At the genesis epoch the previous epoch is the current one.
          rw [epoch.symm.trans current]
          exact conditions.shuffleRoom
        · by_cases genesisCase : computeEpochAtSlot preset slot = getCurrentEpoch w
          · -- At the genesis epoch the late slot is in the current epoch.
            rw [epoch.symm.trans genesisCase]
            exact conditions.shuffleRoom
          · rw [previousEq] at epoch
            rw [previousEq, countKept, activeKept]
            exact previousShuffleRoom ⟨slot, lateSlot, epoch,
              fun equal => genesisCase (equal.trans same.symm)⟩)
      (fun slot index committee includable epoch below read => by
        rcases includable.1 with current | ⟨-, lateSlot⟩
        · rw [epoch.symm.trans current] at below
          exact conditions.committeeSizes slot index committee current below read
        · by_cases genesisCase : computeEpochAtSlot preset slot = getCurrentEpoch w
          · rw [epoch.symm.trans genesisCase] at below
            exact conditions.committeeSizes slot index committee genesisCase below read
          · rw [previousEq] at epoch below
            rw [countKept] at below
            rw [committeesKept slot index epoch] at read
            exact previousCommitteeSizes slot index committee lateSlot epoch
              (fun equal => genesisCase (equal.trans same.symm)) below read)
  refine ⟨after, engine, signed, due, ok, recentStep, ?_, ?_⟩
  · have current := gathers.current
    rw [minAttestationInclusionDelay_of_pq_le pq] at current
    exact current
  · have previous := gathers.previous
    rw [minAttestationInclusionDelay_of_pq_le pq] at previous
    exact previous

/-! ## The target test of the previous epoch -/

/-- From Altair, an active validator with the target flag of the previous epoch is counted.

The previous epoch is not the current one, and the validator is not slashed. -/
private theorem mem_previousTarget {fork : Fork} {state : BeaconState preset fork}
    (altair : .altair ≤ fork) (started : getPreviousEpoch state ≠ getCurrentEpoch state)
    {indices : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch state) = .ok indices)
    {index : ValidatorIndex}
    (active : index ∈ getActiveValidatorIndices state (getPreviousEpoch state))
    (unslashed : (state.validators.data[index.toNat]?).map (·.slashed) = some false)
    (flagged : TargetFlagAt (state.previousEpochParticipation altair) index.toNat) :
    index ∈ indices := by
  obtain ⟨validator, found, clean⟩ := Option.map_eq_some_iff.mp unslashed
  obtain ⟨flags, read, set⟩ := flagged
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  rw [ite_eq_left (Or.inl rfl), ite_eq_right started] at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨activeIndices, checked, entries, entriesOk, rfl⟩ := computed
  have member : index ∈ activeIndices :=
    (getActiveValidatorIndicesChecked_ok checked).symm ▸ active
  obtain ⟨entry, listed, step⟩ := exists_mem_of_mapM_ok entriesOk member
  simp only [read] at step
  -- The read succeeds, so the flag index is below 8.
  split at step
  · cases step
  simp only [getValidator_eq_ok_iff.mpr found, bind, Except.bind, Except.ok.injEq] at step
  subst step
  simp only [List.mem_map, List.mem_filter]
  exact ⟨_, ⟨listed, by simp [set, clean]⟩, rfl⟩

/-- From Altair, the target test of the previous epoch counts every honest validator.

The state is at the last slot of its epoch, past the genesis epoch.

The votes of every slot of the previous epoch are gathered.

Each honest validator is active in the previous epoch and not slashed.

The active validators of the previous epoch times its committees fit in 64 bits.

The committees of one slot of the previous epoch have values at the state.

That slot is the last of its epoch, so its last committee is nonempty and reads the shuffle.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem targetIndices_previous_of_gathered (valid : config.CommitteeCountsValid preset)
    {fork : Fork} {state : BeaconState preset fork} (altair : .altair ≤ fork)
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (started : getPreviousEpoch state ≠ getCurrentEpoch state)
    (previousShuffleRoom : (getActiveValidatorIndices state (getPreviousEpoch state)).length *
      ((getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {honest : Finset ValidatorIndex} (gathered : PreviousVotesGathered config honest state)
    (active : ∀ i ∈ honest, i ∈ getActiveValidatorIndices state (getPreviousEpoch state))
    (unslashed : ∀ i ∈ honest,
      (state.validators.data[i.toNat]?).map (·.slashed) = some false)
    {slot : Slot} (slotEpoch : computeEpochAtSlot preset slot = getPreviousEpoch state)
    -- The slot is the last of its epoch.
    (lastSlot : (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    {committees : List (Array ValidatorIndex)}
    (committeesOk : (List.range
        (getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) =
        .ok committees) :
    ∀ indices, targetIndices config state (getPreviousEpoch state) = .ok indices →
      honest ⊆ indices.toFinset := by
  -- The last slot ends an epoch, so an epoch has a slot.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mod_zero] at last
      omega
    · exact positive
  intro indices computed index isHonest
  have participating : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch state) = .ok indices := by
    unfold targetIndices at computed
    rw [dite_eq_left altair] at computed
    exact liftAccessor_ok.mp computed
  have epochActive := active index isHonest
  -- The checked read of the active indices succeeds, since the read of the flags does.
  have indicesFit : getActiveValidatorIndicesChecked state (getPreviousEpoch state) =
      .ok (getActiveValidatorIndices state (getPreviousEpoch state)) := by
    have read := participating
    unfold getUnslashedParticipatingIndices at read
    dsimp only at read
    rw [ite_eq_left (Or.inl rfl)] at read
    simp only [bind_ok_iff] at read
    obtain ⟨activeIndices, checked, -⟩ := read
    rw [← getActiveValidatorIndicesChecked_ok checked]
    exact checked
  -- The first committee of the slot has a value, so the seed and the shuffle have one.
  obtain ⟨length, each⟩ := mapM_eq_ok_iff.mp committeesOk
  have countPos : 0 < (getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot valid state _)
  have lastOk := each ((getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat - 1)
    (by simpa using countPos)
  simp only [List.getElem_range] at lastOk
  have lastIndex : ((getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat -
      1).toUInt64 = getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) - 1 := by
    rw [slotEpoch]
    have one := one_le_getCommitteeCountPerSlot valid state (getPreviousEpoch state)
    have oneNat := UInt64.le_iff_toNat_le.mp one
    have below := UInt64.toNat_lt (getCommitteeCountPerSlot config state (getPreviousEpoch state))
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ one]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', UInt64.toNat_one] at oneNat ⊢
    exact Nat.mod_eq_of_lt (by omega)
  rw [lastIndex] at lastOk
  obtain ⟨seed, _, _, seedOk, _, _, -⟩ := getBeaconCommittee_ok lastOk
  rw [slotEpoch] at seedOk
  -- The last committee of the last slot is nonempty, so its shuffle has a value.
  have nonempty := size_pos_of_getBeaconCommittee_last valid lastOk lastSlot
    (by rw [slotEpoch]; exact List.length_pos_of_mem epochActive)
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee lastOk nonempty
  rw [slotEpoch] at shuffleOk
  have small := length_getActiveValidatorIndices_le_of_attesterShuffle shuffleOk
  have rounds := shuffleRoundCount_le_of_attesterShuffle shuffleOk
  -- The epoch of the state ends at its slot, so the slots of the previous epoch fit in 64 bits.
  have slotsFit : ((getPreviousEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤
      2 ^ 64 := by
    have currentFits :
        ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
      have split := Nat.div_add_mod (state.slot.toNat + 1) preset.SLOTS_PER_EPOCH.toNat
      rw [last, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last)] at split
      have bound := state.slot.toNat_lt
      rw [getCurrentEpoch_toNat, Nat.mul_comm]
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ
      (UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le state)))) currentFits
  -- The committees of an epoch hold each of its active validators once.
  obtain ⟨slot', position, committee, slotEpoch', positionLt, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee valid indicesFit seedOk
      (fun zero => by rw [zero] at positive; exact absurd positive (by decide)) slotsFit small
      rounds previousShuffleRoom epochActive
  exact List.mem_toFinset.mpr (mem_previousTarget altair started participating epochActive
    (unslashed index isHonest) (gathered altair slot' slotEpoch' position committee positionLt
      committeeOk index inCommittee isHonest))

/-- A test of the previous epoch that passes sets the second bit of justification.

The current justified checkpoint is then that of the previous or of the current epoch. -/
theorem weighJustificationAndFinalization_previousPassed {fork : Fork}
    {state after : BeaconState preset fork} {total previous current : Gwei}
    (computed : weighJustificationAndFinalization state total previous current = .ok after)
    (quorum : 2 * total.toNat ≤ 3 * previous.toNat) :
    after.justificationBits.bits[1] = true ∧
      (after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := computed
  have thresholdEq := (Uint64.mulChecked_ok_iff.mp thresholdOk).2
  have previousEq := (Uint64.mulChecked_ok_iff.mp previousOk).2
  have passed : threshold ≤ previousWeight := by
    simp only [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_ofNat] at thresholdEq previousEq
    omega
  have firstEpoch := (justifyCheckpoint_ok firstOk).resolve_right
    (by simp [decide_eq_true passed])
  refine ⟨by simp [passed], ?_⟩
  rcases justifyCheckpoint_ok secondOk with ⟨-, epoch, -⟩ | ⟨-, rfl⟩
  · exact .inr epoch
  · exact .inl firstEpoch.2.1

/-- Honest validators with two thirds of the active stake justify the previous epoch.

The second bit of justification is then set.

The current justified checkpoint is that of the previous or of the current epoch.

The active stake is that of the current epoch, with effective balances.

Justification must run, after the first two epochs.

Every target index that justification counts for the previous epoch must include the honest set.
-/
theorem processJustificationAndFinalization_justifiesPrevious {fork : Fork}
    {state after : BeaconState preset fork}
    (computed : processJustificationAndFinalization config state = .ok after)
    (pastGenesis : GENESIS_EPOCH + 1 < getCurrentEpoch state)
    {honest : Finset ValidatorIndex}
    (counted : ∀ indices, targetIndices config state (getPreviousEpoch state) = .ok indices →
      honest ⊆ indices.toFinset)
    (quorum : 2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
      3 * stake (fun index => balanceAt state index.toNat) honest) :
    after.justificationBits.bits[1] = true ∧
      (after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) := by
  rcases processJustificationAndFinalization_reads computed with ⟨early, -⟩ | ⟨-, indices, _,
    total, previousBalance, currentBalance, previousOk, -, totalOk, balanceOk, -, weighed⟩
  · exact absurd early (UInt64.not_le.mpr pastGenesis)
  refine weighJustificationAndFinalization_previousPassed weighed ?_
  -- The honest stake bounds the target stake, and each balance is a stake raised to one increment.
  have more := stake_mono (w := fun index => balanceAt state index.toNat)
    (counted indices previousOk)
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp balanceOk
  rw [totalEq, balanceEq]
  omega

/-! ## Finalization after three tests of the previous epoch -/

/-- From PQ, the slot step out of the last slot of an epoch runs justification inside it.

Justification runs on the state with the roots of the slot cached.

That state has the epoch, the stake, the target votes, the justified checkpoints and the bits.

The state after the step keeps the checkpoints and the bits that justification left. -/
theorem advanceSlotAcross_justificationPq {fork : Fork} {z after : BeaconState preset fork}
    (pq : .pq ≤ fork) (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok ⟨fork, after⟩)
    (last : (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    ∃ cached justified : BeaconState preset fork,
      processJustificationAndFinalization config cached = .ok justified ∧
      getCurrentEpoch cached = getCurrentEpoch z ∧
      getActiveValidatorIndices cached = getActiveValidatorIndices z ∧
      balanceAt cached = balanceAt z ∧
      targetIndices config cached = targetIndices config z ∧
      cached.previousJustifiedCheckpoint = z.previousJustifiedCheckpoint ∧
      cached.currentJustifiedCheckpoint = z.currentJustifiedCheckpoint ∧
      cached.justificationBits = z.justificationBits ∧
      after.previousJustifiedCheckpoint = justified.previousJustifiedCheckpoint ∧
      after.currentJustifiedCheckpoint = justified.currentJustifiedCheckpoint ∧
      after.justificationBits = justified.justificationBits ∧
      after.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_of_not_due (upgradeDue_of_pq (forked := ⟨fork, advanced⟩) pq)] at upgraded
  cases upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_mod, run.next_toNat] using last
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [processEpochIfLastSlot_of_boundary boundary, cachedEq] at epochedOk
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
  -- From Altair the target votes are flags, which caching the roots keeps.
  have targets : targetIndices config (writes.apply z) = targetIndices config z := by
    funext epoch
    unfold targetIndices
    simp only [altair, ↓reduceDIte]
    rfl
  exact ⟨_, justified, justifiedOk, rfl, rfl, rfl, targets, rfl, rfl, rfl,
    frame.previousJustified, frame.currentJustified, frame.justificationBits, frame.finalized⟩

/-- A rule of finalization whose epochs are justified and whose gap matches applies. -/
private theorem finalizes_true {source gap currentEpoch : Epoch}
    (sum : source.toNat + gap.toNat = currentEpoch.toNat) :
    finalizes true source gap currentEpoch = .ok true := by
  have sumOk : Uint64.addChecked source gap = .ok currentEpoch :=
    Uint64.addChecked_ok_iff.mpr ⟨by have := currentEpoch.toNat_lt; omega, sum.symm⟩
  simp [finalizes, liftArith, liftAccessor, sumOk, pure, Except.pure, bind, Except.bind,
    Except.mapError]

/-- Weighing moves the current justified checkpoint to the previous one, and the bits back. -/
theorem weighJustificationAndFinalization_shifts {fork : Fork}
    {state after : BeaconState preset fork} {total previous current : Gwei}
    (computed : weighJustificationAndFinalization state total previous current = .ok after) :
    after.previousJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      after.justificationBits.bits[2] = state.justificationBits.bits[1] ∧
      after.justificationBits.bits[3] = state.justificationBits.bits[2] := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
  simp [shiftJustificationBits]

/-- A rule of the old previous justified checkpoint that applies finalizes a justified one.

The new finalized checkpoint is then the old previous or the old current justified checkpoint. -/
theorem weighJustificationAndFinalization_finalizesPrevious {fork : Fork}
    {state after : BeaconState preset fork} {total previous current : Gwei}
    (computed : weighJustificationAndFinalization state total previous current = .ok after)
    (bit1 : after.justificationBits.bits[1] = true)
    (bit2 : after.justificationBits.bits[2] = true)
    (rule : state.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat ∨
      (after.justificationBits.bits[3] = true ∧
        state.previousJustifiedCheckpoint.epoch.toNat + 3 = (getCurrentEpoch state).toNat)) :
    after.finalizedCheckpoint = state.previousJustifiedCheckpoint ∨
      after.finalizedCheckpoint = state.currentJustifiedCheckpoint := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, b₃, h₃, b₂, h₂, _, _, _, _, rfl⟩ := computed
  dsimp only at bit1 bit2 rule ⊢
  split
  · exact .inr rfl
  split
  · exact .inl rfl
  rename_i notPrevious
  rcases rule with two | ⟨bit3, three⟩
  · rw [bit1, bit2, Bool.and_true, finalizes_true (by simpa using two)] at h₂
    cases h₂
    simp at notPrevious
  · rw [bit1, bit2, bit3, Bool.and_true, Bool.and_true, finalizes_true (by simpa using three)]
      at h₃
    cases h₃
    simp at notPrevious

/-- One end of an epoch where honest validators with two thirds justify the previous epoch.

Bit 1 is set, and the current justified checkpoint is that of one of the two epochs.

The old current justified checkpoint becomes the previous one, and the bits move back.

When bit 1 was set before and a rule of the old previous checkpoint matches, it finalizes.

The finalized checkpoint is then the old previous or the old current justified checkpoint. -/
private theorem processJustificationAndFinalization_previousRound {fork : Fork}
    {state after : BeaconState preset fork}
    (computed : processJustificationAndFinalization config state = .ok after)
    (pastGenesis : GENESIS_EPOCH + 1 < getCurrentEpoch state)
    {honest : Finset ValidatorIndex}
    (counted : ∀ indices, targetIndices config state (getPreviousEpoch state) = .ok indices →
      honest ⊆ indices.toFinset)
    (quorum : 2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
      3 * stake (fun index => balanceAt state index.toNat) honest) :
    after.justificationBits.bits[1] = true ∧
      (after.currentJustifiedCheckpoint.epoch = getPreviousEpoch state ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) ∧
      after.previousJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      after.justificationBits.bits[2] = state.justificationBits.bits[1] ∧
      (state.justificationBits.bits[1] = true →
        (state.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat ∨
          (state.justificationBits.bits[2] = true ∧
            state.previousJustifiedCheckpoint.epoch.toNat + 3 =
              (getCurrentEpoch state).toNat)) →
        after.finalizedCheckpoint = state.previousJustifiedCheckpoint ∨
          after.finalizedCheckpoint = state.currentJustifiedCheckpoint) := by
  obtain ⟨bit1, justified⟩ :=
    processJustificationAndFinalization_justifiesPrevious computed pastGenesis counted quorum
  rcases processJustificationAndFinalization_reads computed with ⟨early, -⟩ | ⟨-, _, _, _, _, _,
    -, -, -, -, -, weighed⟩
  · exact absurd early (UInt64.not_le.mpr pastGenesis)
  obtain ⟨previousEq, bit2, bit3⟩ := weighJustificationAndFinalization_shifts weighed
  refine ⟨bit1, justified, previousEq, bit2, fun set rule => ?_⟩
  refine weighJustificationAndFinalization_finalizesPrevious weighed bit1 (bit2.trans set) ?_
  rcases rule with two | ⟨set2, three⟩
  · exact .inl two
  · exact .inr ⟨bit3.trans set2, three⟩

/-- From PQ, three ends of epochs in a row that justify the previous epoch finalize.

At the end of each of three epochs in a row, honest validators justify the previous epoch.

They hold two thirds of the active stake and count for the target of that epoch.

Between two such ends, the current justified checkpoint and the bits stay.

Between the last two ends, the previous justified checkpoint stays too.

The first epoch is past the first two, so that justification runs.

The finalized checkpoint after the third end is then at least the epoch before the first one.

It is the current justified checkpoint after the first end, or the one after the second end. -/
theorem advanceSlotAcross_finalizesPreviousPq {fork : Fork} (pq : .pq ≤ fork)
    {z₂ n₂ z₃ n₃ z₄ n₄ : BeaconState preset fork} {honest₂ honest₃ honest₄ : Finset ValidatorIndex}
    (ok₂ : advanceSlotAcross config checks ⟨fork, z₂⟩ = .ok ⟨fork, n₂⟩)
    (last₂ : (z₂.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (pastGenesis : GENESIS_EPOCH + 1 < getCurrentEpoch z₂)
    (counted₂ : ∀ indices, targetIndices config z₂ (getPreviousEpoch z₂) = .ok indices →
      honest₂ ⊆ indices.toFinset)
    (quorum₂ : 2 * stake (fun index => balanceAt z₂ index.toNat)
        (getActiveValidatorIndices z₂ (getCurrentEpoch z₂)).toFinset ≤
      3 * stake (fun index => balanceAt z₂ index.toNat) honest₂)
    (justified₃ : z₃.currentJustifiedCheckpoint = n₂.currentJustifiedCheckpoint)
    (bits₃ : z₃.justificationBits = n₂.justificationBits)
    (next₃ : (getCurrentEpoch z₃).toNat = (getCurrentEpoch z₂).toNat + 1)
    (ok₃ : advanceSlotAcross config checks ⟨fork, z₃⟩ = .ok ⟨fork, n₃⟩)
    (last₃ : (z₃.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (counted₃ : ∀ indices, targetIndices config z₃ (getPreviousEpoch z₃) = .ok indices →
      honest₃ ⊆ indices.toFinset)
    (quorum₃ : 2 * stake (fun index => balanceAt z₃ index.toNat)
        (getActiveValidatorIndices z₃ (getCurrentEpoch z₃)).toFinset ≤
      3 * stake (fun index => balanceAt z₃ index.toNat) honest₃)
    (justified₄ : z₄.currentJustifiedCheckpoint = n₃.currentJustifiedCheckpoint)
    (previous₄ : z₄.previousJustifiedCheckpoint = n₃.previousJustifiedCheckpoint)
    (bits₄ : z₄.justificationBits = n₃.justificationBits)
    (next₄ : (getCurrentEpoch z₄).toNat = (getCurrentEpoch z₃).toNat + 1)
    (ok₄ : advanceSlotAcross config checks ⟨fork, z₄⟩ = .ok ⟨fork, n₄⟩)
    (last₄ : (z₄.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (counted₄ : ∀ indices, targetIndices config z₄ (getPreviousEpoch z₄) = .ok indices →
      honest₄ ⊆ indices.toFinset)
    (quorum₄ : 2 * stake (fun index => balanceAt z₄ index.toNat)
        (getActiveValidatorIndices z₄ (getCurrentEpoch z₄)).toFinset ≤
      3 * stake (fun index => balanceAt z₄ index.toNat) honest₄) :
    (getCurrentEpoch z₂).toNat ≤ n₄.finalizedCheckpoint.epoch.toNat + 1 ∧
      (n₄.finalizedCheckpoint = n₂.currentJustifiedCheckpoint ∨
        n₄.finalizedCheckpoint = n₃.currentJustifiedCheckpoint) := by
  -- Each end runs justification on a state with the epoch, stake and votes of the state before.
  have round : ∀ {z n : BeaconState preset fork} {honest : Finset ValidatorIndex},
      advanceSlotAcross config checks ⟨fork, z⟩ = .ok ⟨fork, n⟩ →
      (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      GENESIS_EPOCH + 1 < getCurrentEpoch z →
      (∀ indices, targetIndices config z (getPreviousEpoch z) = .ok indices →
        honest ⊆ indices.toFinset) →
      2 * stake (fun index => balanceAt z index.toNat)
          (getActiveValidatorIndices z (getCurrentEpoch z)).toFinset ≤
        3 * stake (fun index => balanceAt z index.toNat) honest →
      n.justificationBits.bits[1] = true ∧
        (n.currentJustifiedCheckpoint.epoch = getPreviousEpoch z ∨
          n.currentJustifiedCheckpoint.epoch = getCurrentEpoch z) ∧
        n.previousJustifiedCheckpoint = z.currentJustifiedCheckpoint ∧
        n.justificationBits.bits[2] = z.justificationBits.bits[1] ∧
        (z.justificationBits.bits[1] = true →
          (z.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch z).toNat ∨
            (z.justificationBits.bits[2] = true ∧
              z.previousJustifiedCheckpoint.epoch.toNat + 3 = (getCurrentEpoch z).toNat)) →
          n.finalizedCheckpoint = z.previousJustifiedCheckpoint ∨
            n.finalizedCheckpoint = z.currentJustifiedCheckpoint) := by
    intro z n honest ok last pastGenesis counted quorum
    obtain ⟨cached, justified, justifiedOk, epoch, active, balances, targets, cachedPrevious,
      current, bits, afterPrevious, afterCurrent, afterBits, afterFinalized⟩ :=
      advanceSlotAcross_justificationPq pq ok last
    have previousEq : getPreviousEpoch cached = getPreviousEpoch z :=
      UInt64.toNat_inj.mp (by rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat, epoch])
    obtain ⟨bit1, justifiedEpoch, previous, bit2, finalizes⟩ :=
      processJustificationAndFinalization_previousRound justifiedOk
        (by rw [epoch]; exact pastGenesis) (by rw [previousEq, targets]; exact counted)
        (by rw [epoch, active, balances]; exact quorum)
    rw [previousEq, epoch] at justifiedEpoch
    refine ⟨afterBits ▸ bit1, afterCurrent ▸ justifiedEpoch, afterPrevious ▸ previous.trans current,
      by rw [afterBits, bit2, bits], fun set rule => ?_⟩
    rw [afterFinalized, ← cachedPrevious, ← current]
    refine finalizes (by rw [bits]; exact set) ?_
    rw [cachedPrevious, epoch, bits]
    exact rule
  obtain ⟨set₂, -, -, -, -⟩ := round ok₂ last₂ pastGenesis counted₂ quorum₂
  have epochNat := UInt64.lt_iff_toNat_lt.mp pastGenesis
  have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
  have pastGenesis₃ : GENESIS_EPOCH + 1 < getCurrentEpoch z₃ := by
    rw [UInt64.lt_iff_toNat_lt, next₃]
    omega
  obtain ⟨set₃, justifiedEpoch₃, previous₃, shifted₃, -⟩ :=
    round ok₃ last₃ pastGenesis₃ counted₃ quorum₃
  have pastGenesis₄ : GENESIS_EPOCH + 1 < getCurrentEpoch z₄ := by
    rw [UInt64.lt_iff_toNat_lt, next₄, next₃]
    omega
  obtain ⟨-, -, -, -, finalizes₄⟩ := round ok₄ last₄ pastGenesis₄ counted₄ quorum₄
  -- At the third end, the old previous justified checkpoint is the one that the first end left.
  have bit1 : z₄.justificationBits.bits[1] = true := by rw [bits₄]; exact set₃
  have bit2 : z₄.justificationBits.bits[2] = true := by rw [bits₄, shifted₃, bits₃]; exact set₂
  have previousEq : z₄.previousJustifiedCheckpoint = n₂.currentJustifiedCheckpoint := by
    rw [previous₄, previous₃, justified₃]
  obtain ⟨-, justifiedEpoch₂, -, -, -⟩ := round ok₂ last₂ pastGenesis counted₂ quorum₂
  have previousNat₂ := getPreviousEpoch_toNat z₂
  have previousNat₃ := getPreviousEpoch_toNat z₃
  have source : n₂.currentJustifiedCheckpoint.epoch.toNat = (getCurrentEpoch z₂).toNat - 1 ∨
      n₂.currentJustifiedCheckpoint.epoch.toNat = (getCurrentEpoch z₂).toNat := by
    rcases justifiedEpoch₂ with equal | equal
    · exact .inl (by rw [equal, previousNat₂])
    · exact .inr (by rw [equal])
  have rule : z₄.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch z₄).toNat ∨
      (z₄.justificationBits.bits[2] = true ∧
        z₄.previousJustifiedCheckpoint.epoch.toNat + 3 = (getCurrentEpoch z₄).toNat) := by
    rw [previousEq, next₄, next₃]
    rcases source with equal | equal
    · exact .inr ⟨bit2, by omega⟩
    · exact .inl (by omega)
  -- The checkpoint finalized is the old previous one, or the old current one, from later.
  rcases finalizes₄ bit1 rule with finalized | finalized
  · rw [finalized, previousEq]
    exact ⟨by omega, .inl rfl⟩
  · rw [finalized, justified₄]
    refine ⟨?_, .inr rfl⟩
    rcases justifiedEpoch₃ with equal | equal
    · rw [equal, previousNat₃, next₃]
      omega
    · rw [equal, next₃]
      omega

end EthLib.Consensus
