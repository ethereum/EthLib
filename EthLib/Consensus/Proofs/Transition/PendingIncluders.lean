module

public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Proofs: the includers and the signers of the pending attestations

Before Altair, a state keeps the attestations of two epochs as pending attestations.

Each one names the proposer that included it, and its signers are members of a committee.

The signers of each list are active in the epoch of that list.

Two pending attestations included at one slot name one proposer.

So the includers of a list number at most the slots of two epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## The signers -/

/-- Each signer of a pending attestation is active at the epoch of its slot, in the same state.

The signers are members of the attestation's committee, drawn from the active validators. -/
private theorem isActiveAt_of_pendingSigner {attestation : PendingAttestation preset}
    {attesters : List ValidatorIndex}
    (computed : getPendingAttestingIndices config state attestation = .ok attesters)
    {attester : ValidatorIndex} (signer : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  simp only [getPendingAttestingIndices, bind_ok_iff] at computed
  obtain ⟨_, committeeOk, listedOk⟩ := computed
  have member := mem_of_committeeAttesters listedOk signer
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  simp only [attesterShuffle, bind_ok_iff] at shuffleOk
  obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleOk
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk member
  rw [← getActiveValidatorIndicesChecked_ok indicesOk] at listed
  exact isActiveAt_eq_true_iff.mpr
    ((mem_iff_of_getActiveValidatorIndicesChecked_ok indicesOk).mp listed)

/-- Before Altair, each signer of a recent pending attestation is active in the epoch of its list.

The list of the current epoch is read at the current epoch, the other at the previous epoch. -/
theorem PendingWellFormed.signer_active (wellFormed : PendingWellFormed state)
    (before : fork < .altair) {current : Bool} {attestation : PendingAttestation preset}
    (member : attestation ∈ recentPending state before current)
    {attesters : List ValidatorIndex}
    (computed : getPendingAttestingIndices config state attestation = .ok attesters)
    {attester : ValidatorIndex} (signer : attester ∈ attesters) :
    isActiveAt state (if current then getCurrentEpoch state else getPreviousEpoch state)
      attester.toNat = true := by
  have active := isActiveAt_of_pendingSigner computed signer
  obtain ⟨previous, recent⟩ := wellFormed before
  cases current
  · rw [← (previous attestation member).1]
    exact active
  · rw [← (recent attestation member).1]
    exact active

/-! ## The includers -/

/-- The slot at which a block included a pending attestation: its slot plus its delay. -/
def PendingAttestation.inclusionSlot (attestation : PendingAttestation preset) : ℕ :=
  attestation.data.slot.toNat + attestation.inclusionDelay.toNat

/-- Before Altair, each recent pending attestation was included at or before the latest header.

Its inclusion slot is at most the slot of the latest block header.

Its delay is at most one epoch.

Two recent pending attestations included at the same slot name the same proposer. -/
def PendingIncluded (state : BeaconState preset fork) : Prop :=
  ∀ (before : fork < .altair) (current : Bool), ∀ attestation ∈ recentPending state before current,
    attestation.inclusionSlot ≤ state.latestBlockHeader.slot.toNat ∧
      attestation.inclusionDelay.toNat ≤ preset.SLOTS_PER_EPOCH.toNat ∧
      ∀ (other : Bool), ∀ second ∈ recentPending state before other,
        second.inclusionSlot = attestation.inclusionSlot →
          second.proposerIndex = attestation.proposerIndex

/-- From Altair, no pending attestation is kept, so every state has the property. -/
theorem PendingIncluded.of_altair (altair : .altair ≤ fork) (state : BeaconState preset fork) :
    PendingIncluded state :=
  fun before => absurd before (Nat.not_lt_of_le altair)

/-- A step that keeps the header's slot and keeps only old pending attestations keeps the property.
-/
private theorem PendingIncluded.of_sub (holds : PendingIncluded state)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (sub : ∀ (before : fork < .altair) (current : Bool),
      ∀ attestation ∈ recentPending after before current,
        ∃ old, attestation ∈ recentPending state before old) :
    PendingIncluded after := by
  intro before current attestation member
  obtain ⟨old, oldMember⟩ := sub before current attestation member
  obtain ⟨slotLe, delayLe, same⟩ := holds before old attestation oldMember
  refine ⟨by rw [header]; exact slotLe, delayLe, fun other second secondMember equal => ?_⟩
  obtain ⟨secondOld, secondMemberOld⟩ := sub before other second secondMember
  exact same secondOld second secondMemberOld equal

/-- One slot keeps the property: it keeps the header's slot, and moves or empties the lists. -/
theorem PendingIncluded.of_advanceSlot (holds : PendingIncluded state)
    (computed : advanceSlot config checks state = .ok after) : PendingIncluded after := by
  obtain ⟨_, -, header⟩ := advanceSlot_latestBlockHeader computed
  refine holds.of_sub (by rw [header]; split <;> rfl) fun before current attestation member => ?_
  rcases recentPending_advanceSlot before computed with
    ⟨-, -, rotated, emptied⟩ | ⟨-, -, -, -, kept⟩
  · cases current
    · rw [rotated] at member
      exact ⟨true, member⟩
    · rw [emptied] at member
      simp at member
  · rw [kept] at member
    exact ⟨current, member⟩

/-- The upgrades due at a slot keep the property, since each upgrade reaches Altair or later. -/
theorem PendingIncluded.of_processUpgrades {forked upgraded : ForkedBeaconState preset}
    (holds : PendingIncluded forked.state)
    (computed : processUpgrades config checks forked = .ok upgraded) :
    PendingIncluded upgraded.state :=
  processUpgrades_induction (property := fun state => PendingIncluded state.state)
    (fun _ stepOk => PendingIncluded.of_altair (upgradeNext_altair stepOk).1 _) holds computed

/-- Before Altair, an attestation keeps the proposer read and the slot.

Each pending attestation after it was there before, or is new.

A new one is included at the slot of the state, within one epoch, by the proposer of the slot. -/
private theorem processAttestation_included (before : fork < .altair) {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state ∧ after.slot = state.slot ∧
      ∀ (current : Bool), ∀ pending ∈ recentPending after before current,
        pending ∈ recentPending state before current ∨
          (pending.inclusionSlot = state.slot.toNat ∧
            pending.inclusionDelay.toNat ≤ preset.SLOTS_PER_EPOCH.toNat ∧
            getBeaconProposerIndex state = .ok pending.proposerIndex) := by
  have frame := frame_processAttestation computed
  have registry := processAttestation_registry computed
  obtain ⟨-, -, low, high, -⟩ := processAttestation_checks before computed
  obtain ⟨pending, -, dataEq, delayEq, proposerOk, recorded, -⟩ :=
    processAttestation_records before computed
  have lists := recordPendingAttestation_lists recorded
  refine ⟨?_, frame.slot, fun current other member => ?_⟩
  · -- The attestation writes neither the slot, nor the mixes, nor the registry.
    refine getBeaconProposerIndex_congr frame.slot registry.2
      (fun fulu => absurd fulu (Nat.not_le_of_lt (Nat.lt_trans before (by decide)))) ?_
      (fun _ _ => by rw [registry.1])
    simp only [getActiveValidatorIndicesChecked, registry.1]
  -- The new pending attestation is pushed to the list of its target.
  generalize (attestation.data.target.epoch == getCurrentEpoch state) = chosen at lists
  obtain ⟨pushed, kept⟩ := lists
  by_cases same : current = chosen
  · subst same
    rw [pushed] at member
    rcases Array.mem_push.mp member with old | rfl
    · exact .inl old
    · -- Its delay is the slot of the state less its slot.
      have le : attestation.data.slot ≤ state.slot := UInt64.le_iff_toNat_le.mpr (by omega)
      have difference := UInt64.toNat_sub_of_le _ _ le
      refine .inr ⟨?_, ?_, proposerOk⟩
      · simp only [PendingAttestation.inclusionSlot, dataEq, delayEq, difference]
        omega
      · rw [delayEq, difference]
        omega
  · have other : current = !chosen := by
      cases current <;> cases chosen <;> simp_all
    subst other
    rw [kept] at member
    exact .inl member

/-- Before Altair, a block keeps the property.

Its header raises the header's slot to the slot of the state, past every old inclusion.

Its attestations are included at that slot, all by the proposer that the state reads there. -/
theorem PendingIncluded.of_processBlock {block : BeaconBlock preset fork}
    (holds : PendingIncluded state)
    (computed : processBlock config checks engine state block = .ok after) :
    PendingIncluded after := by
  by_cases before : fork < .altair
  swap
  · exact PendingIncluded.of_altair (Nat.le_of_not_lt before) after
  obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot computed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
  have newHeader : after.latestBlockHeader.slot = state.slot := by
    rw [header, atSlot]
  have newerNat : state.latestBlockHeader.slot.toNat < state.slot.toNat := by
    rw [← atSlot]
    exact UInt64.lt_iff_toNat_lt.mp newer
  obtain ⟨first, last, head, attested, tail⟩ := processBlock_pendingSplit before computed
  -- Along the attestations, the proposer read and the slot stay those of the first state.
  --
  -- Each pending attestation is old, or new at the slot of the state.
  obtain ⟨-, -, lastLists⟩ := foldlM_ok_invariant (fun x : BeaconState preset fork =>
      getBeaconProposerIndex x = getBeaconProposerIndex first ∧ x.slot = state.slot ∧
        ∀ (current : Bool), ∀ pending ∈ recentPending x before current,
          pending ∈ recentPending state before current ∨
            (pending.inclusionSlot = state.slot.toNat ∧
              pending.inclusionDelay.toNat ≤ preset.SLOTS_PER_EPOCH.toNat ∧
              getBeaconProposerIndex first = .ok pending.proposerIndex))
    (fun x _ y ⟨proposer, slot, prior⟩ ok => by
      obtain ⟨proposer', slot', fresh⟩ := processAttestation_included before ok
      refine ⟨proposer'.trans proposer, slot'.trans slot, fun current pending member => ?_⟩
      rcases fresh current pending member with old | ⟨included, delay, read⟩
      · exact prior current pending old
      · exact .inr ⟨by rw [included, slot], delay, proposer.symm.trans read⟩)
    ⟨rfl, head.slot, fun current pending member => .inl (by
      rwa [recentPending_pendingFrame head] at member)⟩ attested
  have sorted : ∀ (current : Bool), ∀ pending ∈ recentPending after before current,
      pending ∈ recentPending state before current ∨
        (pending.inclusionSlot = state.slot.toNat ∧
          pending.inclusionDelay.toNat ≤ preset.SLOTS_PER_EPOCH.toNat ∧
          getBeaconProposerIndex first = .ok pending.proposerIndex) :=
    fun current pending member =>
      lastLists current pending (by rwa [recentPending_pendingFrame tail] at member)
  intro _ current attestation member
  rw [newHeader]
  rcases sorted current attestation member with old | ⟨included, delay, read⟩
  · obtain ⟨slotLe, delay, same⟩ := holds before current attestation old
    refine ⟨by omega, delay, fun other second secondMember equal => ?_⟩
    rcases sorted other second secondMember with secondOld | ⟨secondIncluded, -, -⟩
    · exact same other second secondOld equal
    · omega
  · refine ⟨by omega, delay, fun other second secondMember equal => ?_⟩
    rcases sorted other second secondMember with secondOld | ⟨-, -, secondRead⟩
    · have secondLe := (holds before other second secondOld).1
      omega
    · exact Except.ok.inj (secondRead.symm.trans read)

/-- A step of a chain keeps the property. -/
theorem PendingIncluded.of_chainStep {first last : ForkedBeaconState preset}
    (holds : PendingIncluded first.state) (step : ChainStep config checks first last) :
    PendingIncluded last.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    exact (holds.of_advanceSlot advancedOk).of_processUpgrades upgraded
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.of_processBlock blockRun.processedOk

/-- A genesis state built from deposits keeps no pending attestation. -/
theorem Genesis.recentPending_eq {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (before : g.fork < .altair) (current : Bool) :
    recentPending g.state before current = #[] := by
  obtain ⟨_, _, _, phase0, initialized⟩ := genesis
  obtain ⟨_, _, deposited, activated, _, depositedOk, activatedOk, stateEq⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  -- The deposits and the activations keep both lists of the empty state.
  have deposits := foldlM_ok_invariant (fun s => ∀ current, recentPending s before current = #[])
    (fun _ _ _ empty ok => by
      simp only [genesisDeposit, bind_ok_iff] at ok
      obtain ⟨_, _, ok⟩ := ok
      intro current
      rw [recentPending_pendingFrame (pendingFrame_processDeposit before ok)]
      cases current
      · simpa [recentPending] using empty false
      · simpa [recentPending] using empty true)
    (fun current => by cases current <;> rfl) depositedOk
  have activations := foldlM_ok_invariant
    (fun s => ∀ current, recentPending s before current = #[])
    (fun _ _ _ empty ok => by
      simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, set⟩ := ok
      obtain ⟨_, rfl⟩ := setValidatorAt_ok set
      exact empty)
    deposits activatedOk
  rw [stateEq]
  exact activations current

/-- A genesis state built from deposits has the property. -/
theorem Genesis.pendingIncluded {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : PendingIncluded g.state := by
  intro before current attestation member
  rw [genesis.recentPending_eq before current] at member
  simp at member

/-- A genesis state built from deposits keeps its pending attestations well formed. -/
theorem Genesis.pendingWellFormed {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : PendingWellFormed g.state := by
  intro before
  have previous := genesis.recentPending_eq before false
  have current := genesis.recentPending_eq before true
  simp only [recentPending, Bool.false_eq_true, ↓reduceIte] at previous current
  refine ⟨fun attestation member => ?_, fun attestation member => ?_⟩
  · rw [previous] at member
    simp at member
  · rw [current] at member
    simp at member

/-- A run of steps of a chain keeps the property. -/
theorem pendingIncluded_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (holds : PendingIncluded first.state) : PendingIncluded last.state := by
  induction steps with
  | refl => exact holds
  | tail _ step held => exact held.of_chainStep step

/-- Every state of a run from a genesis state built from deposits has the property. -/
theorem Run.pendingIncluded {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) : PendingIncluded x.state :=
  pendingIncluded_of_chainSteps run.chainSteps genesis.pendingIncluded

/-! ## The count of the includers -/

/-- Before Altair, the includers of a list of pending attestations number at most 2 epochs of slots.

The list's attestations have their slots in one epoch, and are included within one epoch after.

Two of them included at one slot name one proposer. -/
theorem PendingIncluded.includers_card_le (included : PendingIncluded state)
    (wellFormed : PendingWellFormed state) (before : fork < .altair) (current : Bool) :
    ((recentPending state before current).toList.map (·.proposerIndex)).toFinset.card ≤
      2 * preset.SLOTS_PER_EPOCH.toNat := by
  classical
  -- The slots of the list are in the epoch of the list.
  have epochs : ∀ attestation ∈ recentPending state before current,
      attestation.data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        (if current then getCurrentEpoch state else getPreviousEpoch state).toNat ∧
        attestation.inclusionDelay ≠ 0 := by
    intro attestation member
    obtain ⟨previous, recent⟩ := wellFormed before
    have slotEpoch : ∀ epoch : Epoch, computeEpochAtSlot preset attestation.data.slot = epoch →
        attestation.data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = epoch.toNat := by
      intro epoch atEpoch
      rw [← atEpoch]
      simp only [computeEpochAtSlot, UInt64.toNat_div]
    cases current
    · obtain ⟨atEpoch, nonzero, -⟩ := previous attestation member
      exact ⟨slotEpoch _ atEpoch, nonzero⟩
    · obtain ⟨atEpoch, nonzero, -⟩ := recent attestation member
      exact ⟨slotEpoch _ atEpoch, nonzero⟩
  set k := preset.SLOTS_PER_EPOCH.toNat with kEq
  set low := (if current then getCurrentEpoch state else getPreviousEpoch state).toNat * k
  -- Each inclusion slot is within two epochs of slots from the start of the list's epoch.
  have window : ∀ attestation ∈ recentPending state before current,
      attestation.inclusionSlot ∈ Finset.Ico low (low + 2 * k) := by
    intro attestation member
    obtain ⟨atEpoch, nonzero⟩ := epochs attestation member
    have delay := (included before current attestation member).2.1
    have positive : 0 < attestation.inclusionDelay.toNat := by
      rcases Nat.eq_zero_or_pos attestation.inclusionDelay.toNat with zero | positive
      · exact absurd (UInt64.toNat_inj.mp (zero.trans UInt64.toNat_zero.symm)) nonzero
      · exact positive
    have kPositive : 0 < k := by omega
    have lowLe := Nat.div_mul_le_self attestation.data.slot.toNat k
    have below := Nat.lt_div_mul_add (a := attestation.data.slot.toNat) kPositive
    rw [atEpoch] at lowLe below
    simp only [Finset.mem_Ico, PendingAttestation.inclusionSlot]
    omega
  -- Pick, for each includer, the inclusion slot of one of its attestations.
  let pick : ValidatorIndex → ℕ := fun proposer =>
    if found : ∃ attestation ∈ recentPending state before current,
        attestation.proposerIndex = proposer then
      (Classical.choose found).inclusionSlot
    else 0
  have picked : ∀ proposer ∈
      ((recentPending state before current).toList.map (·.proposerIndex)).toFinset,
      ∃ attestation ∈ recentPending state before current,
        attestation.proposerIndex = proposer ∧ pick proposer = attestation.inclusionSlot := by
    intro proposer member
    simp only [List.mem_toFinset, List.mem_map, Array.mem_toList_iff] at member
    have found : ∃ attestation ∈ recentPending state before current,
        attestation.proposerIndex = proposer := member
    obtain ⟨chosenMember, chosenProposer⟩ := Classical.choose_spec found
    exact ⟨Classical.choose found, chosenMember, chosenProposer, by simp only [pick, found,
      ↓reduceDIte]⟩
  calc ((recentPending state before current).toList.map (·.proposerIndex)).toFinset.card
      ≤ (Finset.Ico low (low + 2 * k)).card := by
        refine Finset.card_le_card_of_injOn pick (fun proposer member => ?_)
          (fun proposer member other otherMember equal => ?_)
        · obtain ⟨attestation, inList, -, pickEq⟩ := picked proposer member
          rw [pickEq]
          exact window attestation inList
        · obtain ⟨attestation, inList, rfl, pickEq⟩ := picked proposer member
          obtain ⟨second, secondIn, rfl, secondPick⟩ := picked other otherMember
          rw [pickEq, secondPick] at equal
          exact ((included before current attestation inList).2.2 current second secondIn
            equal.symm).symm
    _ = 2 * k := by simp

/-! ## Along a run -/

/-- Along a run from a genesis state built from deposits, the signers of each list are active.

They are active in the epoch of the list: the current epoch or the previous one.

The least inclusion delay must be positive, as on mainnet and minimal. -/
theorem Run.pending_signer_active {g x : ForkedBeaconState preset}
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (before : x.fork < .altair) {current : Bool} {attestation : PendingAttestation preset}
    (member : attestation ∈ recentPending x.state before current)
    {attesters : List ValidatorIndex}
    (computed : getPendingAttestingIndices config x.state attestation = .ok attesters)
    {attester : ValidatorIndex} (signer : attester ∈ attesters) :
    isActiveAt x.state
      (if current then getCurrentEpoch x.state else getPreviousEpoch x.state)
      attester.toNat = true :=
  (pendingWellFormed_of_chainSteps delay run.chainSteps genesis.pendingWellFormed).signer_active
    before member computed signer

/-- Along a run from a genesis state built from deposits, each list has few includers.

The includers of each list of pending attestations number at most two epochs of slots.

The least inclusion delay must be positive, as on mainnet and minimal. -/
theorem Run.includers_card_le {g x : ForkedBeaconState preset}
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (before : x.fork < .altair) (current : Bool) :
    ((recentPending x.state before current).toList.map (·.proposerIndex)).toFinset.card ≤
      2 * preset.SLOTS_PER_EPOCH.toNat :=
  (run.pendingIncluded genesis).includers_card_le
    (pendingWellFormed_of_chainSteps delay run.chainSteps genesis.pendingWellFormed) before
    current

end EthLib.Consensus
