module

public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun

import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: builder withhold safety

A block withheld from up-to-date honest stores at its deadline gets no honest vote of its slot.

So along a run that holds it, only dishonest committee members of the slot weigh its payment.

[EIP-7732] states builder withhold safety under "Fork choice"; this is its half about the votes.

The duties of honest validators follow §2 of the fast confirmation paper, [arXiv 2405.00549v4][fcr].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption: each vote of an honest validator for a root at a slot in a run was sent.

A signature of an honest validator is not forged, and it signs only by sending a message.

The index that the run reads is the validator, and a store reachable from the anchor reads the vote.

Such a vote cast before the start of the execution breaks it. -/
def HonestVotesSent {x y : ForkedBeaconState preset} (e : Execution (honestForkChoice config checks
    sources anchorState anchorBlock assignment genesisTimeMs) J) (run : Run config checks x y)
    (slot : Slot) (root : Root) : Prop :=
  ∀ u w, ∀ step : Step config checks u w, run.Contains step →
    ∀ v ∈ J, ∀ data, (v, data) ∈ step.votes → data.slot = slot → data.beaconBlockRoot = root →
      ∃ n, ∃ m ∈ (e.world n).sent, (v, data) ∈ statements config checks anchorState anchorBlock m

/-- The payment of a withheld block grows along a run only by its dishonest committee members. -/
theorem Execution.slotPaymentWeight_le_of_withheld {x y : ForkedBeaconState preset}
    -- A run of states, with the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root) :
    -- Some voters, each weighed by a balance.
    ∃ (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat),
      -- Each voter is not honest.
      (∀ i ∈ voters, i ∉ J ∧
        -- It has a vote in a block of the run.
        ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
        ∃ data validator, (i, data) ∈ step.votes ∧
          -- The vote is of the slot, same-slot on the state before that block, for the block.
          data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true ∧
          data.beaconBlockRoot = root ∧
          -- It is a member of a committee of the slot, read on the state before that block.
          (∃ index committee, getBeaconCommittee u.state slot index = .ok committee ∧
            i ∈ committee) ∧
          -- Its balance is its effective balance on that state.
          u.state.validators.data[i.toNat]? = some validator ∧
          balance i = validator.effectiveBalance.toNat) ∧
      -- The weight of the payment grows by at most the stake of the voters.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot + Models.stake balance voters := by
  -- The voters and balances of the run weigh the payment.
  obtain ⟨voters, balance, sources, below⟩ := run.slotPaymentWeight_le slot apart
  refine ⟨voters, balance, fun i member => ?_, below⟩
  obtain ⟨u, w, step, contains, data, validator, votes, atData, same, found, weighs⟩ :=
    sources i member
  have sameSlot := same
  -- A same-slot vote at a later slot names the root that its state reads at the slot.
  have named : data.beaconBlockRoot = root := by
    unfold isAttestationSameSlot at same
    rw [atData] at same
    simp only [nonzero, ↓reduceIte] at same
    cases read : getBlockRootAtSlot u.state slot with
    | error _ => simp [read, bind, Except.bind] at same
    | ok slotRoot =>
      cases previous : getBlockRootAtSlot u.state (slot - 1) with
      | error _ => simp [read, previous, bind, Except.bind] at same
      | ok _ =>
        simp only [read, previous, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Bool.and_eq_true, beq_iff_eq] at same
        rw [same.1, atSlot _ ⟨u, Run.mem_states_of_contains contains, read⟩]
  -- The vote comes from an attestation of the block, whose signers sit in committees of its slot.
  have seated : ∃ index committee, getBeaconCommittee u.state slot index = .ok committee ∧
      i ∈ committee := by
    cases step with
    | slot _ => simp [Step.votes] at votes
    | block _ signed _ _ =>
      obtain ⟨attestation, -, dataEq, indices, computed, mem⟩ := votes
      obtain ⟨index, committee, -, read, member⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
      have slotEq : attestation.data.slot = slot :=
        (show data = attestation.data from dataEq) ▸ atData
      exact ⟨index, committee, slotEq ▸ read, member⟩
  refine ⟨fun honest => ?_, u, w, step, contains, data, validator, votes, atData, sameSlot, named,
    seated, found, weighs⟩
  -- An honest voter signed the vote at the deadline of the slot, from the head of its store.
  obtain ⟨n, m, sent, signed⟩ := signedVotes u w step contains i honest data votes atData named
  obtain ⟨k, -, index, sits, deadline, -, upToDate, ⟨head, block, _, _, -, held, -, -, made⟩, -⟩ :=
    e.exists_maySign_of_signed sent signed honest
  -- That head is the block, which no up-to-date honest store holds at the deadline.
  have missing := withheld i honest index (atData ▸ sits) k (atData ▸ deadline) upToDate
  rw [← named, (getAttestationData_eq_ok_iff.mp made).2.2.2.1, held] at missing
  exact Option.some_ne_none block missing


/-! ## Fixed-committee withhold bound and epoch-boundary forfeiture -/

section FixedCommittee

variable {x y : ForkedBeaconState preset} {slot : Slot}

-- Neither of the two Electra queues writes the RANDAO mixes carried from Deneb.
private theorem randaoMixes_queuePreActivation {f : Fork} {electra : .pectra ≤ f}
    {state next : BeaconState preset f} {index : ValidatorIndex}
    (ok : queuePreActivation state electra index = .ok next) :
    next.randaoMixes = state.randaoMixes := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, _, -, _, balance, _, validator, rfl⟩ := ok
  exact (payloadInputs_setValidator validator).randaoMixes.trans
    (payloadInputs_setBalance balance).randaoMixes

private theorem randaoMixes_queueCompoundingExcess {f : Fork} {electra : .pectra ≤ f}
    {state next : BeaconState preset f} {index : Nat}
    (ok : queueCompoundingExcess state electra index = .ok next) :
    next.randaoMixes = state.randaoMixes := by
  rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queued⟩
  · rfl
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
    rfl

private theorem randaoMixes_upgradeToElectra {before : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (ok : upgradeToElectra config before = .ok after) :
    after.randaoMixes = before.randaoMixes := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨_, -, _, -, _, -, _, -, middle, waiting, excess⟩ := ok
  let carried := fun s : BeaconState preset .pectra => s.randaoMixes = before.randaoMixes
  have first : carried middle := foldlM_ok_invariant carried
    (fun _ _ _ same step => (randaoMixes_queuePreActivation step).trans same) rfl waiting
  exact foldlM_ok_invariant carried
    (fun _ _ _ same step => (randaoMixes_queueCompoundingExcess step).trans same) first excess

-- A fork upgrade never writes any RANDAO mix.
private theorem randaoMixes_upgradeNext {pre : ForkedBeaconState preset}
    {post : {s : ForkedBeaconState preset // pre.fork < s.fork}}
    (ok : upgradeNext config checks pre = .ok post) :
    post.val.state.randaoMixes = pre.state.randaoMixes := by
  obtain ⟨f, before⟩ := pre
  cases f <;> simp only [upgradeNext] at ok
  all_goals try solve | cases ok; rfl | cases ok
  all_goals
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨after, upgraded, rfl⟩ := ok
  case phase0 =>
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨_, rfl, -⟩ := foldlM_translateAttestation folded
    rfl
  case dencun => exact randaoMixes_upgradeToElectra upgraded
  case pectra =>
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    rfl
  case fusaka =>
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl

-- In either kind of step, the only possible RANDAO mix write is at the destination epoch.
private theorem mixesKeptBut_step (step : Step config checks x y) :
    MixesKeptBut (getCurrentEpoch y.state) x.state y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, moved, upgraded⟩ := bind_ok_iff.mp ok
    have kept : y.state.randaoMixes = advanced.randaoMixes :=
      processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
        (property := fun s => s.state.randaoMixes = advanced.randaoMixes)
        (fun same up => (randaoMixes_upgradeNext up).trans same) rfl upgraded
    have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
      unfold getCurrentEpoch
      rw [processUpgrades_slot upgraded]
    rw [epoch]
    intro read apart
    rw [kept]
    exact mixesKeptBut_advanceSlot moved read apart
  | @block f before after engine signed _ ok =>
    obtain ⟨block, rfl⟩ := applySignedBlock_steps ok
    have epoch : getCurrentEpoch block.result = getCurrentEpoch before := by
      simp only [getCurrentEpoch, (frame_processBlock block.processedOk).slot]
    change MixesKeptBut (getCurrentEpoch block.result) before block.result
    rw [epoch]
    exact mixesKeptBut_processBlock block.processedOk

-- A RANDAO mix position outside the epoch span of a run stays unchanged across the run.
private theorem readCircular_randaoMixes_run (run : Run config checks x y) (read : Epoch)
    (apart : ∀ epoch : Epoch, getCurrentEpoch x.state ≤ epoch → epoch ≤ getCurrentEpoch y.state →
      read % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ epoch % preset.EPOCHS_PER_HISTORICAL_VECTOR) :
    readCircular y.state.randaoMixes.elements read =
      readCircular x.state.randaoMixes.elements read := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have last := step.chainStep.currentEpoch_le
    have first := currentEpoch_le_of_chainSteps pre.chainSteps
    exact (mixesKeptBut_step step read
      (apart _ (UInt64.le_trans first last) (UInt64.le_refl _))).trans
      (ih fun epoch low high => apart epoch low (UInt64.le_trans high last))

-- The attester seed of an epoch stays unchanged across a run before the ring wraps around it.
private theorem getSeed_attester_run (run : Run config checks x y) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (inRing : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    getSeed y.state epoch DOMAIN_BEACON_ATTESTER =
      getSeed x.state epoch DOMAIN_BEACON_ATTESTER := by
  refine getSeed_eq_of_mix _ fun shifted reads => readCircular_randaoMixes_run run shifted ?_
  intro written low high same
  have lower := UInt64.le_iff_toNat_le.mp low
  have upper := UInt64.le_iff_toNat_le.mp high
  have congruent := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at congruent
  exact Nat.mod_ne_of_sub_lt (low := written.toNat) (high := shifted.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) congruent

-- Committee agreement for a slot between two forked states.
private def SlotCommitteeAgreement (slot : Slot) (x y : ForkedBeaconState preset) : Prop :=
  let epoch := computeEpochAtSlot preset slot
  CommitteesKept epoch x.state y.state ∧
    getCommitteeCountPerSlot x.state epoch = getCommitteeCountPerSlot y.state epoch

private theorem slotCommitteeAgreement_run (run : Run config checks x y)
    -- The seed of the slot's epoch is already fixed at `x`.
    (final : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The active set of the slot's epoch is already fixed at `x`.
    (fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch x.state)
    -- The RANDAO ring has not wrapped around the seed read by `y`.
    (inRing : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The committees and committee count of `slot` agree at `x` and `y`.
    SlotCommitteeAgreement slot x y := by
  have active := activeKept_of_chainSteps run.chainSteps
  have checked := active.getActiveValidatorIndicesChecked_eq fixed
  have seed := getSeed_attester_run run final inRing
  have count : getCommitteeCountPerSlot x.state (computeEpochAtSlot preset slot) =
      getCommitteeCountPerSlot y.state (computeEpochAtSlot preset slot) := by
    simp only [getCommitteeCountPerSlot, active.getActiveValidatorIndices_eq fixed]
  exact ⟨CommitteesKept.of_seed checked seed, count⟩

-- Splitting at any contained step gives committee agreement from before that step to the end.
private theorem slotCommitteeAgreement_contains (run : Run config checks x y)
    -- The seed of the slot's epoch is already fixed at `x`.
    (final : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The active set of the slot's epoch is already fixed at `x`.
    (fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch x.state)
    -- The RANDAO ring has not wrapped around the seed read by `y`.
    (inRing : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Committee agreement holds from `x` and from the pre-state of every contained step.
    SlotCommitteeAgreement slot x y ∧
      ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        run.Contains step → SlotCommitteeAgreement slot u y := by
  refine ⟨slotCommitteeAgreement_run run final fixed inRing, ?_⟩
  intro u w step member
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  have suffix := (Run.snoc .nil step).append post
  have later := currentEpoch_le_of_chainSteps pre.chainSteps
  exact slotCommitteeAgreement_run suffix
    (Nat.le_trans final (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp later) _))
    (UInt64.le_trans fixed (activityFixedEpoch_mono later)) inRing

-- A successful attestation check certifies that its committee index is below the slot count.
private theorem committeeIndex_lt_of_processAttestation {f : Fork}
    {state next : BeaconState preset f} {parent : Slot} {attestation : Attestation preset f}
    {index : CommitteeIndex}
    -- The attestation check succeeds.
    (ok : processAttestation config checks state parent attestation = .ok next)
    -- The index is named by the attestation.
    (named : if electra : .pectra ≤ f then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      else index = attestation.data.index) :
    -- The index is below the committee count per slot.
    index < getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot) := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, -⟩ := processAttestationAltair_steps ok
    rw [← run.slotEpochOk]
    exact lt_getCommitteeCountPerSlot_of_checkAttestationCommittees run.committeesOk named
  · have early := Nat.lt_of_not_le altair
    have before : ¬ .pectra ≤ f := Nat.not_le_of_lt (Nat.lt_trans early (by decide))
    simp only [before, ↓reduceDIte] at named
    obtain ⟨-, epoch, -, -, below, -⟩ := processAttestation_checks early ok
    rw [named, ← epoch]
    exact below

-- The committee count at the input of `processBlock` matches the intermediate attestation state.
private theorem committeeIndex_lt_of_processBlock {f : Fork}
    {engine : ExecutionEngine preset f} {state next : BeaconState preset f}
    {block : BeaconBlock preset f} {attestation : Attestation preset f} {index : CommitteeIndex}
    -- The block succeeds.
    (processed : processBlock config checks engine state block = .ok next)
    -- The attestation is listed in the block body.
    (listed : attestation ∈ block.body.attestations.data)
    -- The index is named by the attestation.
    (named : if electra : .pectra ≤ f then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      else index = attestation.data.index) :
    -- The index is below the committee count per slot on the input state.
    index < getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot) := by
  obtain ⟨_, _, _, _, started, proposers, slashings, attested, -⟩ := processBlock_folds processed
  obtain ⟨earlier, later, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr listed)
  rw [split, List.foldlM_append] at attested
  obtain ⟨mid, earlierOk, rest⟩ := bind_ok_iff.mp attested
  rw [List.foldlM_cons] at rest
  obtain ⟨_, applied, -⟩ := bind_ok_iff.mp rest
  obtain ⟨frame, active, -⟩ := kept_attestationsPrefix started proposers slashings earlierOk
  have recent : computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch mid := by
    rcases processAttestation_slotEpoch applied with previous | current
    · exact UInt64.le_trans (UInt64.le_of_eq previous) (getPreviousEpoch_le mid)
    · exact UInt64.le_of_eq current
  have fixed := UInt64.le_trans recent (getCurrentEpoch_le_activityFixedEpoch mid)
  rw [activityFixedEpoch_eq_of_slot frame.slot] at fixed
  rw [← active.getCommitteeCountPerSlot_eq fixed]
  exact committeeIndex_lt_of_processAttestation applied named

-- Whether validator `i` sits in a committee of `slot` on state `s`.
private def SeatedAt (s : ForkedBeaconState preset) (slot : Slot) (i : ValidatorIndex) : Prop :=
  ∃ index committee,
    index < getCommitteeCountPerSlot s.state (computeEpochAtSlot preset slot) ∧
    getBeaconCommittee s.state slot index = .ok committee ∧ i ∈ committee

private theorem seatedAt_of_vote {i : ValidatorIndex} {data : AttestationData}
    (step : Step config checks x y) (vote : (i, data) ∈ step.votes) (atSlot : data.slot = slot) :
    SeatedAt x slot i := by
  cases step with
  | slot _ => simp [Step.votes] at vote
  | block engine signed _ ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨attestation, listed, dataEq, _, signers, member⟩ := vote
    obtain ⟨index, committee, named, read, inside⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices signers member
    have slotEq : attestation.data.slot = slot :=
      (show data = attestation.data from dataEq) ▸ atSlot
    rw [← slotEq]
    exact ⟨index, committee, committeeIndex_lt_of_processBlock run.processedOk listed named,
      read, inside⟩

private theorem seatedAt_of_agreement {i : ValidatorIndex}
    (agreement : SlotCommitteeAgreement slot x y) (seat : SeatedAt x slot i) :
    SeatedAt y slot i := by
  obtain ⟨index, committee, below, read, member⟩ := seat
  obtain ⟨committees, count⟩ := agreement
  exact ⟨index, committee, count ▸ below, (committees slot index rfl).trans read, member⟩

private theorem lt_size_of_seatedAt {i : ValidatorIndex}
    (agreement : SlotCommitteeAgreement slot x y) (seat : SeatedAt y slot i) :
    i.toNat < x.state.validators.data.size := by
  obtain ⟨index, _, -, read, member⟩ := seat
  rw [agreement.1 slot index rfl] at read
  exact lt_size_of_mem_getActiveValidatorIndices
    (mem_getActiveValidatorIndices_of_getBeaconCommittee read member)

-- Every intermediate step epoch in a 1-epoch run is either the start epoch or the end epoch.
private theorem effectiveBalance_le_endpoint_drift {u : ForkedBeaconState preset}
    -- Prefix and suffix runs splitting at `u`.
    (pre : Run config checks x u) (rest : Run config checks u y)
    -- The run spans at most one epoch transition.
    (near : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1)
    -- The validator already existed at `x`.
    {i : ValidatorIndex} (initial : i.toNat < x.state.validators.data.size)
    -- The validator record at `u`.
    {validator : Validator} (found : u.state.validators.data[i.toNat]? = some validator) :
    -- The effective balance at `u` is bounded by the end balance plus any drop from `x`.
    validator.effectiveBalance.toNat ≤
      effectiveAt y i.toNat +
        (effectiveAt x i.toNat - effectiveAt y i.toNat) := by
  have value : effectiveAt u i.toNat = validator.effectiveBalance.toNat := by
    simp only [effectiveAt, found, Option.map_some, Option.getD_some]
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have high := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  rw [← value]
  by_cases same : getCurrentEpoch u.state = getCurrentEpoch x.state
  · have atStart : effectiveAt u i.toNat = effectiveAt x i.toNat :=
      pre.effectiveKept_of_same_epoch same i.toNat initial
    rw [atStart]
    omega
  · have different := mt UInt64.toNat_inj.mp same
    have last : getCurrentEpoch y.state = getCurrentEpoch u.state :=
      UInt64.toNat_inj.mp (by omega)
    obtain ⟨present, -⟩ := Array.getElem?_eq_some_iff.mp found
    have atEnd : effectiveAt y i.toNat = effectiveAt u i.toNat :=
      rest.effectiveKept_of_same_epoch last i.toNat present
    rw [← atEnd]
    exact Nat.le_add_right _ _

/-- A withheld block gains payment weight only from dishonest committee members on the end state.

Each voter's balance is bounded by its end-state balance plus any drop from the start state. -/
theorem Execution.slotPaymentWeight_le_of_withheld_fixed {x y : ForkedBeaconState preset}
    -- The execution of the honest stores.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A run of slots and blocks, the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- The run starts in the epoch of `slot`.
    (startEpoch : getCurrentEpoch x.state = computeEpochAtSlot preset slot)
    -- The run ends at most one epoch after the epoch of `slot`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root) :
    -- Some voters outside the honest set, all seated in committees of `slot` on `y`.
    ∃ voters : Finset ValidatorIndex,
      (∀ i ∈ voters, i ∉ J ∧
        ∃ index committee,
          index < getCommitteeCountPerSlot y.state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee y.state slot index = .ok committee ∧ i ∈ committee) ∧
      -- The payment weight grows by at most their end-state stake plus effective-balance drop.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot +
        Models.stake (fun i => effectiveAt y i.toNat) voters +
        Models.stake (fun i => effectiveAt x i.toNat -
          effectiveAt y i.toNat) voters := by
  have near : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1 := by
    rwa [startEpoch]
  have agreement := slotCommitteeAgreement_contains (slot := slot) run
    (startEpoch ▸ Nat.le_add_right _ _)
    (startEpoch ▸ getCurrentEpoch_le_activityFixedEpoch x.state) (by omega)
  obtain ⟨voters, balance, origin, growth⟩ :=
    e.slotPaymentWeight_le_of_withheld run apart nonzero atSlot withheld signedVotes
  have pointwise : ∀ i ∈ voters, (i ∉ J ∧ SeatedAt y slot i) ∧
      balance i ≤ effectiveAt y i.toNat +
        (effectiveAt x i.toNat - effectiveAt y i.toNat) := by
    intro i member
    obtain ⟨dishonest, u, w, step, included, data, validator, vote, atData, -, -, -, found,
      weight⟩ := origin i member
    have seat := seatedAt_of_agreement (agreement.2 step included)
      (seatedAt_of_vote step vote atData)
    have initial := lt_size_of_seatedAt agreement.1 seat
    obtain ⟨pre, post, -⟩ := run.contains_split step included
    have rest := (Run.snoc .nil step).append post
    exact ⟨⟨dishonest, seat⟩,
      weight.symm ▸ effectiveBalance_le_endpoint_drift pre rest near initial found⟩
  have sumLe : Models.stake balance voters ≤
      Models.stake (fun i => effectiveAt y i.toNat) voters +
      Models.stake (fun i => effectiveAt x i.toNat -
        effectiveAt y i.toNat) voters := by
    unfold Models.stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i member => (pointwise i member).2
  refine ⟨voters, fun i member => (pointwise i member).1, ?_⟩
  omega

/-- A withheld block with dishonest committee stake plus drop below quorum forfeits its payment.

The epoch-boundary shift does not release the slot and removes it from the payment window. -/
theorem Execution.builderPayment_forfeited_of_withheld {x y : ForkedBeaconState preset}
    -- The execution of the honest stores.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A run of slots and blocks, the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- The run starts in the epoch of `slot`.
    (startEpoch : getCurrentEpoch x.state = computeEpochAtSlot preset slot)
    -- The run ends in the epoch following `slot`.
    (endEpoch : (getCurrentEpoch y.state).toNat = (computeEpochAtSlot preset slot).toNat + 1)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root)
    -- The end state is at Gloas or later.
    (gloas : .glamsterdam ≤ y.fork)
    -- The payment weight starts at 0.
    (zeroStart : x.slotPaymentWeight slot = 0)
    -- The preset has positive quorum parameters.
    (positive : preset.PaymentQuorumPositive)
    -- The payment invariants hold at the end state.
    (facts : PaymentFacts y.state gloas)
    -- The epoch-boundary slot transition from `y.state` succeeds.
    {next : BeaconState preset y.fork}
    -- The slot step succeeds.
    (computed : advanceSlot config checks y.state = .ok next)
    -- The slot step lands on an epoch boundary.
    (boundary : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- A finset of dishonest validators.
    (dishonest : Finset ValidatorIndex)
    -- The finset covers every dishonest committee member of `slot` on `y`.
    (covers : ∀ i,
      (∃ index committee,
        index < getCommitteeCountPerSlot y.state (computeEpochAtSlot preset slot) ∧
        getBeaconCommittee y.state slot index = .ok committee ∧ i ∈ committee) →
      i ∉ J → i ∈ dishonest)
    -- Their end-state stake plus balance drop stays strictly below quorum.
    (belowQuorum : ∀ quorum, getBuilderPaymentQuorumThreshold y.state = .ok quorum →
      Models.stake (fun i => effectiveAt y i.toNat) dishonest +
      Models.stake (fun i => effectiveAt x i.toNat -
        effectiveAt y i.toNat) dishonest < quorum.toNat) :
    -- The boundary step reads the quorum, misses it, does not release the slot, and drops it.
    ∃ quorum released,
      getBuilderPaymentQuorumThreshold y.state = .ok quorum ∧
      y.slotPaymentWeight slot < quorum.toNat ∧
      PaymentRelease y.state next gloas released ∧
      ¬ ReachesQuorum config checks y.state gloas slot ∧
      slot ∉ released ∧
      slotPaymentPosition next slot = none ∧
      ¬ PaymentInWindow next gloas slot ∧
      (⟨y.fork, next⟩ : ForkedBeaconState preset).slotPaymentWeight slot = 0 := by
  obtain ⟨voters, memVoters, bound⟩ := e.slotPaymentWeight_le_of_withheld_fixed run apart nonzero
    startEpoch (Nat.le_of_eq endEpoch) atSlot withheld signedVotes
  obtain ⟨quorum, released, read, release, reaches, listed, -⟩ :=
    advanceSlot_paymentRelease_iff gloas positive facts computed boundary endEpoch
  have subset : voters ⊆ dishonest := fun i member =>
    covers i (memVoters i member).2 (memVoters i member).1
  have mono1 := Models.stake_mono (w := fun i => effectiveAt y i.toNat) subset
  have mono2 := Models.stake_mono
    (w := fun i => effectiveAt x i.toNat - effectiveAt y i.toNat)
    subset
  have short : y.slotPaymentWeight slot < quorum.toNat := by
    have := belowQuorum quorum read
    omega
  have misses := Nat.not_le_of_lt short
  exact ⟨quorum, released, read, short, release, mt reaches.mp misses, mt listed.mp misses,
    advanceSlot_paymentWindow_exit gloas computed boundary endEpoch⟩

end FixedCommittee

end EthLib.Consensus.Models.Network
