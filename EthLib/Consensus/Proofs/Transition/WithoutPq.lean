module

public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.CommitteeReads

/-!
# Proofs: the state transition before PQ does not read the PQ fork epoch

The configuration without PQ schedules the upgrade to PQ at the far future epoch.

The processing of a slot, the blocks before PQ and every upgrade run as with the configuration.

From Heze, with at least two slots per epoch, no upgrade to PQ is ever due without PQ.

So a run that stays before PQ is a run without PQ.

The slot that enters PQ is, without PQ, a slot that ends at the Heze state that the upgrade reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The steps of an epoch -/

/-- The pass of the pending deposits does not read the PQ fork epoch. -/
theorem passPendingDeposits_withoutPq {fork : Fork} (stop : PendingDeposit → Bool)
    (nextEpoch : Epoch) (available : Gwei) (deposits : List PendingDeposit) :
    ∀ (state : BeaconState preset fork) (processed : Gwei) (count : Nat)
      (postponed : Array PendingDeposit),
      passPendingDeposits config.withoutPq checks stop nextEpoch available state processed count
          postponed deposits =
        passPendingDeposits config checks stop nextEpoch available state processed count
          postponed deposits := by
  induction deposits with
  | nil => intros; rfl
  | cons deposit rest more =>
    intro state processed count postponed
    simp only [passPendingDeposits, more]
    rfl

/-- The pending deposits of an epoch do not read the PQ fork epoch. -/
theorem processPendingDeposits_withoutPq {fork : Fork} (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) :
    processPendingDeposits config.withoutPq checks state electra =
      processPendingDeposits config checks state electra := by
  simp only [processPendingDeposits, passPendingDeposits_withoutPq]
  rfl

/-- The epoch transition does not read the PQ fork epoch. -/
theorem processEpoch_withoutPq {fork : Fork} (state : BeaconState preset fork) :
    processEpoch config.withoutPq checks state = processEpoch config checks state := by
  have pending : ∀ {fork : Fork} (state : BeaconState preset fork),
      processPendingBalances config.withoutPq checks state =
        processPendingBalances config checks state := by
    intro fork state
    simp only [processPendingBalances, processPendingDeposits_withoutPq]
  have justification : ∀ {fork : Fork},
      processJustificationAndFinalization (preset := preset) (fork := fork) config.withoutPq =
        processJustificationAndFinalization config := fun {_} => rfl
  have inactivity : ∀ {fork : Fork},
      processInactivityUpdates (preset := preset) (fork := fork) config.withoutPq =
        processInactivityUpdates config := fun {_} => rfl
  have rewards : ∀ {fork : Fork},
      processRewardsAndPenalties (preset := preset) (fork := fork) config.withoutPq =
        processRewardsAndPenalties config := fun {_} => rfl
  have registry : ∀ {fork : Fork},
      processRegistryUpdates (preset := preset) (fork := fork) config.withoutPq =
        processRegistryUpdates config := fun {_} => rfl
  have ptc : ∀ {fork : Fork},
      processPtcWindow (preset := preset) (fork := fork) config.withoutPq =
        processPtcWindow config := fun {_} => rfl
  have aggregation : ∀ {fork : Fork},
      processAggregationCommitteeWindow (preset := preset) (fork := fork) config.withoutPq =
        processAggregationCommitteeWindow config := fun {_} => rfl
  simp only [processEpoch, processEpochAltair, pending, justification, inactivity, rewards,
    registry, ptc, aggregation]

/-- The processing of one slot, before its upgrades, does not read the PQ fork epoch. -/
theorem advanceSlot_withoutPq {fork : Fork} (state : BeaconState preset fork) :
    advanceSlot config.withoutPq checks state = advanceSlot config checks state := by
  simp only [advanceSlot, processEpochIfLastSlot, processEpoch_withoutPq]

/-! ## Blocks and upgrades before PQ -/

/-- Before PQ, the count of committees checked does not read the PQ fork epoch. -/
theorem getCommitteeCountPerSlotChecked_withoutPq {fork rulesFork : Fork} (before : rulesFork < .pq)
    (state : BeaconState preset fork) (epoch : Epoch) :
    getCommitteeCountPerSlotChecked config.withoutPq state epoch rulesFork =
      getCommitteeCountPerSlotChecked config state epoch rulesFork := by
  simp only [getCommitteeCountPerSlotChecked, committeeCountOf_of_lt_pq before]

/-- Before PQ, a beacon committee does not read the PQ fork epoch. -/
theorem getBeaconCommittee_withoutPq {fork rulesFork : Fork} (before : rulesFork < .pq)
    (state : BeaconState preset fork) (slot : Slot) (index : CommitteeIndex) :
    getBeaconCommittee config.withoutPq state slot index rulesFork =
      getBeaconCommittee config state slot index rulesFork := by
  simp only [getBeaconCommittee, committeeCountOf_of_lt_pq before]

/-- Before PQ, the size of some committees does not read the PQ fork epoch. -/
theorem attestationCommitteesSize_withoutPq {fork rulesFork : Fork} (before : rulesFork < .pq)
    (state : BeaconState preset fork) (data : AttestationData) (bits : Array Bool) :
    ∀ (indices : List CommitteeIndex) (offset : Nat),
      attestationCommitteesSize config.withoutPq state data bits rulesFork indices offset =
        attestationCommitteesSize config state data bits rulesFork indices offset := by
  intro indices
  induction indices with
  | nil => intro offset; rfl
  | cons index rest ih =>
    intro offset
    simp only [attestationCommitteesSize, getCommitteeCountPerSlotChecked_withoutPq before,
      getCommitteeCountPerSlot_of_lt_pq before, getBeaconCommittee_withoutPq before, ih]

/-- Before PQ, the check of the committees of an attestation does not read the PQ fork epoch. -/
theorem checkAttestationCommittees_withoutPq {fork : Fork} (before : fork < .pq)
    {stateFork : Fork} (state : BeaconState preset stateFork)
    (attestation : Attestation preset fork) :
    checkAttestationCommittees config.withoutPq state attestation =
      checkAttestationCommittees config state attestation := by
  simp only [checkAttestationCommittees, attestationCommitteesSize_withoutPq before,
    getCommitteeCountPerSlotChecked_withoutPq before, getBeaconCommittee_withoutPq before]

/-- Before PQ, the attesters of some committees do not read the PQ fork epoch. -/
theorem committeesAttesters_withoutPq {fork rulesFork : Fork} (before : rulesFork < .pq)
    (state : BeaconState preset fork) (slot : Slot) (bits : Array Bool) :
    ∀ (indices : List CommitteeIndex) (offset : Nat),
      committeesAttesters config.withoutPq state rulesFork slot bits indices offset =
        committeesAttesters config state rulesFork slot bits indices offset := by
  intro indices
  induction indices with
  | nil => intro offset; rfl
  | cons index rest ih =>
    intro offset
    simp only [committeesAttesters, getBeaconCommittee_withoutPq before, ih]

/-- Before PQ, the attesters of an attestation do not read the PQ fork epoch. -/
theorem getAttestingIndices_withoutPq {fork : Fork} (before : fork < .pq)
    {stateFork : Fork} (state : BeaconState preset stateFork)
    (attestation : Attestation preset fork) :
    getAttestingIndices config.withoutPq state attestation =
      getAttestingIndices config state attestation := by
  simp only [getAttestingIndices, getCommitteeCountPerSlot_of_lt_pq before,
    committeesAttesters_withoutPq before, getBeaconCommittee_withoutPq before]

/-- Before PQ, the indexed form of an attestation does not read the PQ fork epoch. -/
theorem getIndexedAttestation_withoutPq {fork : Fork} (before : fork < .pq)
    {stateFork : Fork} (state : BeaconState preset stateFork)
    (attestation : Attestation preset fork)
    (proof : Since .pq fork (AttestationProof preset)) :
    getIndexedAttestation config.withoutPq state attestation proof =
      getIndexedAttestation config state attestation proof := by
  unfold getIndexedAttestation
  simp only [getAttestingIndices_withoutPq before]

/-- Before PQ, the check of an indexed attestation does not read the PQ fork epoch. -/
theorem isValidIndexedAttestation_withoutPq {fork : Fork} (state : BeaconState preset fork)
    (attestation : IndexedAttestation preset fork) :
    isValidIndexedAttestation config.withoutPq checks state attestation =
      isValidIndexedAttestation config checks state attestation := by
  cases fork <;> rfl

/-- Before PQ, the processing of an attestation does not read the PQ fork epoch. -/
theorem processAttestation_withoutPq {fork : Fork} (before : fork < .pq)
    (state : BeaconState preset fork) (parentSlot : Slot) (attestation : Attestation preset fork) :
    processAttestation config.withoutPq checks state parentSlot attestation =
      processAttestation config checks state parentSlot attestation := by
  unfold processAttestation processAttestationAltair
  simp only [checkAttestationCommittees_withoutPq before, getIndexedAttestation_withoutPq before,
    getAttestingIndices_withoutPq before, getCommitteeCountPerSlotChecked_withoutPq before,
    getBeaconCommittee_withoutPq before, isValidIndexedAttestation_withoutPq]

/-- Before PQ, the operations of a block do not read the PQ fork epoch. -/
theorem processOperations_withoutPq {fork : Fork} (before : fork < .pq)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork) (parentSlot : Slot) :
    processOperations config.withoutPq checks state body parentSlot =
      processOperations config checks state body parentSlot := by
  unfold processOperations processOperationsGloas
  simp only [processAttestation_withoutPq before]
  cases fork <;> first | exact absurd before (by decide) | rfl

/-- Before PQ, the steps before the operations do not read the PQ fork epoch. -/
theorem stateBeforeOperations_withoutPq {fork : Fork} (before : fork < .pq)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    stateBeforeOperations config.withoutPq checks engine state block =
      stateBeforeOperations config checks engine state block := by
  cases fork <;> first | exact absurd before (by decide) | rfl

/-- A block before PQ does not read the PQ fork epoch. -/
theorem applySignedBlock_withoutPq {fork : Fork} (before : fork < .pq)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (signed : SignedBeaconBlock preset fork) (validate : Bool) :
    applySignedBlock config.withoutPq checks engine state signed validate =
      applySignedBlock config checks engine state signed validate := by
  have signature : checkBlockSignature validate config.withoutPq checks state signed =
      checkBlockSignature validate config checks state signed := by
    cases fork <;> first | exact absurd before (by decide) | rfl
  unfold applySignedBlock processBlock processBlockAltair
  simp only [signature, stateBeforeOperations_withoutPq before, processOperations_withoutPq before]
  split
  · next altair =>
    have sync : ∀ s, processSyncAggregate config.withoutPq checks s altair
        (signed.message.body.syncAggregate altair) =
        processSyncAggregate config checks s altair (signed.message.body.syncAggregate altair) := by
      intro s
      cases fork <;>
        first | exact absurd before (by decide) | exact absurd altair.1 (by decide) | rfl
    simp only [sync]
  · rfl

/-- An upgrade does not read the PQ fork epoch. -/
theorem upgradeNext_withoutPq (forked : ForkedBeaconState preset) :
    upgradeNext config.withoutPq checks forked = upgradeNext config checks forked := by
  obtain ⟨fork, state⟩ := forked
  cases fork <;> rfl

/-- A fork before Heze is not Heze. -/
private theorem ne_hegota_of_lt {fork : Fork} (below : fork < .hegota) : fork ≠ .hegota :=
  fun same => Nat.ne_of_lt below (congrArg Fork.ctorIdx same)

/-- Away from Heze, an upgrade is due without PQ exactly when it is due with the configuration. -/
theorem upgradeDue_withoutPq {forked : ForkedBeaconState preset}
    (other : forked.fork ≠ .hegota) :
    upgradeDue config.withoutPq forked = upgradeDue config forked := by
  obtain ⟨fork, state⟩ := forked
  dsimp only at other
  cases fork <;> first | rfl | exact absurd rfl other

/-- From Heze, with at least two slots per epoch, no upgrade is due without PQ. -/
theorem upgradeDue_withoutPq_eq_false {forked : ForkedBeaconState preset}
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (late : .hegota ≤ forked.fork) :
    upgradeDue config.withoutPq forked = false := by
  obtain ⟨fork, state⟩ := forked
  -- The epoch of a slot is at most half of `2^64`, below the far future epoch.
  have below : (computeEpochAtSlot preset state.slot).toNat < FAR_FUTURE_EPOCH.toNat := by
    have bound := state.slot.toNat_lt
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have half := Nat.div_le_div_left twoSlots (Nat.zero_lt_two) (a := state.slot.toNat)
    rw [far]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    omega
  dsimp only at late
  cases fork <;> first
    | exact absurd late (by decide)
    | (simp only [upgradeDue, Config.nextConsensusFork, Option.any_none, Bool.and_false]; done)
    | (simp only [upgradeDue, Config.nextConsensusFork, Config.withoutPq, Option.any_some,
        Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
       exact .inr fun same => by rw [same] at below; exact Nat.lt_irrefl _ below)

/-- Before Heze, an upgrade reaches a fork before PQ. -/
private theorem upgradeNext_lt_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (before : pre.fork < .hegota) :
    post.val.fork < .pq := by
  have next := upgradeNext_fork computed
  obtain ⟨fork, state⟩ := pre
  dsimp only at before next
  cases fork <;> first
    | exact absurd before (by decide)
    | (simp only [Config.nextConsensusFork, Option.map_none, reduceCtorEq] at next; done)
    | (simp only [Config.nextConsensusFork, Option.map_some, Option.some.injEq] at next
       rw [← next]
       decide)

/-! ## Upgrades and slots -/

/-- With at least two slots per epoch, upgrades that end before PQ run the same without PQ. -/
theorem processUpgrades_withoutPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (early : after.fork < .pq) :
    processUpgrades config.withoutPq checks forked = .ok after := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    -- The state is before Heze, since one upgrade from Heze reaches PQ.
    have below : forked.fork < .hegota := by
      have one : forked.fork.ctorIdx < next.val.fork.ctorIdx := next.property
      have two : next.val.fork.ctorIdx ≤ after.fork.ctorIdx := processUpgrades_fork_le rest
      have three : after.fork.ctorIdx < Fork.pq.ctorIdx := early
      have adjacent : Fork.hegota.ctorIdx + 1 = Fork.pq.ctorIdx := by decide
      show forked.fork.ctorIdx < Fork.hegota.ctorIdx
      omega
    rw [processUpgrades, upgradeDue_withoutPq (ne_hegota_of_lt below)]
    simp only [due, ↓reduceIte, upgradeNext_withoutPq, nextOk]
    exact more next rest early
  | case2 forked notDue =>
    cases computed
    by_cases below : forked.fork < .hegota
    · exact processUpgrades_of_not_due
        (by rw [upgradeDue_withoutPq (ne_hegota_of_lt below)]; simpa using notDue)
    · exact processUpgrades_of_not_due
        (upgradeDue_withoutPq_eq_false twoSlots (Nat.le_of_not_lt below))

/-- With at least two slots per epoch, upgrades from before PQ that reach PQ stop at Heze.

They stop there without PQ, and the upgrade to PQ of that Heze state is the end state. -/
theorem processUpgrades_withoutPq_of_pq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (early : forked.fork < .pq)
    (entered : .pq ≤ after.fork) :
    ∃ pre : BeaconState preset .hegota,
      processUpgrades config.withoutPq checks forked = .ok ⟨.hegota, pre⟩ ∧
        ∃ post, upgradeToPq config pre = .ok post ∧ after = ⟨.pq, post⟩ := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    by_cases below : forked.fork < .hegota
    · -- Before Heze the upgrade runs the same, and the rest reaches PQ from a fork before it.
      obtain ⟨pre, without, post, upgraded, rfl⟩ :=
        more next rest (upgradeNext_lt_pq nextOk below) entered
      refine ⟨pre, ?_, post, upgraded, rfl⟩
      rw [processUpgrades, upgradeDue_withoutPq (ne_hegota_of_lt below)]
      simp only [due, ↓reduceIte, upgradeNext_withoutPq, nextOk]
      exact without
    · -- At Heze the upgrade is to PQ, after which none is due; without PQ none is due at Heze.
      obtain ⟨fork, pre⟩ := forked
      have atHeze : fork = .hegota := by
        have low : Fork.hegota.ctorIdx ≤ fork.ctorIdx := Nat.le_of_not_lt below
        have high : fork.ctorIdx < Fork.pq.ctorIdx := early
        have adjacent : Fork.hegota.ctorIdx + 1 = Fork.pq.ctorIdx := by decide
        cases fork <;> first | rfl | (exfalso; revert low high; decide)
      subst atHeze
      obtain ⟨post, upgraded, same⟩ := bind_ok_iff.mp nextOk
      cases same
      refine ⟨pre, processUpgrades_of_not_due
        (upgradeDue_withoutPq_eq_false twoSlots (Nat.le_refl _)), post, upgraded, ?_⟩
      exact processUpgrades_eq_of_pq_le rest (Nat.le_refl _)
  | case2 forked notDue =>
    cases computed
    exact absurd entered (Nat.not_le_of_lt early)

/-- With at least two slots per epoch, one slot that ends before PQ runs the same without PQ. -/
theorem advanceSlotAcross_withoutPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) (early : after.fork < .pq) :
    advanceSlotAcross config.withoutPq checks forked = .ok after := by
  obtain ⟨advanced, slotted, upgrades⟩ := bind_ok_iff.mp computed
  exact bind_ok_iff.mpr ⟨advanced, by rw [advanceSlot_withoutPq]; exact slotted,
    processUpgrades_withoutPq twoSlots upgrades early⟩

/-- The slot that enters PQ ends, without PQ, at the Heze state that the upgrade to PQ reads.

It assumes at least two slots per epoch. -/
theorem advanceSlotAcross_withoutPq_of_pq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) (early : forked.fork < .pq)
    (entered : .pq ≤ after.fork) :
    ∃ pre : BeaconState preset .hegota,
      advanceSlotAcross config.withoutPq checks forked = .ok ⟨.hegota, pre⟩ ∧
        ∃ post, upgradeToPq config pre = .ok post ∧ after = ⟨.pq, post⟩ := by
  obtain ⟨advanced, slotted, upgrades⟩ := bind_ok_iff.mp computed
  obtain ⟨pre, without, rest⟩ := processUpgrades_withoutPq_of_pq twoSlots upgrades early entered
  exact ⟨pre, bind_ok_iff.mpr ⟨advanced, by rw [advanceSlot_withoutPq]; exact slotted, without⟩,
    rest⟩

/-! ## Runs before PQ -/

/-- With at least two slots per epoch, a step that ends before PQ is a step without PQ. -/
def Step.withoutPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {before after : ForkedBeaconState preset} (step : Step config checks before after)
    (early : after.fork < .pq) : Step config.withoutPq checks before after :=
  match before, after, step with
  | _, _, .slot ok => .slot (advanceSlotAcross_withoutPq twoSlots ok early)
  | ⟨fork, _⟩, ⟨_, _⟩, .block engine signed due ok =>
    .block engine signed
      (if below : fork < .hegota then by
          rw [upgradeDue_withoutPq (ne_hegota_of_lt below)]; exact due
        else upgradeDue_withoutPq_eq_false twoSlots (Nat.le_of_not_lt below))
      (by rw [applySignedBlock_withoutPq early]; exact ok)

/-- With at least two slots per epoch, a run that ends before PQ is a run without PQ. -/
def Run.withoutPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → last.fork < .pq →
      Run config.withoutPq checks first last
  | _, .nil, _ => .nil
  | _, .snoc pre step, early =>
    .snoc (pre.withoutPq twoSlots (Nat.lt_of_le_of_lt step.chainStep.fork_le early))
      (step.withoutPq twoSlots early)

/-- A genesis state is a genesis state without PQ. -/
theorem Genesis.withoutPq {g : ForkedBeaconState preset} (genesis : Genesis config checks g) :
    Genesis config.withoutPq checks g :=
  genesis

end EthLib.Consensus
