module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Cohorts
import EthLib.Consensus.Proofs.Transition.EpochReads

/-!
# The producer statements

The statements that later modules prove, the funding ceiling and the retained funding potential.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

section RunContracts
variable {g x y : ForkedBeaconState preset}

def FloorProducer : Prop := ∀ (shared : Run config checks g x) (tail : Run config checks x y)
  high, Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ events, tail.balanceEvents high = .ok events →
  ∀ i v w, x.state.validators.data[i]? = some v → y.state.validators.data[i]? = some w →
    v.slashed = false → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    high + 1 < w.exitEpoch.toNat →
    effectiveAt x i ≤ effectiveAt y i + (effectiveAt x i - actualBalanceAt x i) +
      (events.map (floorPenaltyDebit i)).sum +
          (events.map (floorPartialDebit (UInt64.ofNat i))).sum +
      (if w.slashed then
        (if x.fork < .pectra then min (max (effectiveAt x i) (actualBalanceAt x i))
          preset.MAX_EFFECTIVE_BALANCE.toNat else max (effectiveAt x i) (actualBalanceAt x i)) /
        minSlashingPenaltyQuotient preset (preElectraEpochs config x high) else 0) +
      if FirstDown tail i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0
/-- The balance floor of each key over a supported branch, with the Gloas flag `gloas`. -/
def FloorProducerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
  SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ events, tail.balanceEvents high = .ok events →
  ∀ i v w, x.state.validators.data[i]? = some v → y.state.validators.data[i]? = some w →
    v.slashed = false → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    high + 1 < w.exitEpoch.toNat →
    effectiveAt x i ≤ effectiveAt y i + (effectiveAt x i - actualBalanceAt x i) +
      (events.map (floorPenaltyDebit i)).sum +
          (events.map (floorPartialDebit (UInt64.ofNat i))).sum +
      (if w.slashed then
        (if x.fork < .pectra then min (max (effectiveAt x i) (actualBalanceAt x i))
          preset.MAX_EFFECTIVE_BALANCE.toNat else max (effectiveAt x i) (actualBalanceAt x i)) /
        minSlashingPenaltyQuotient preset (preElectraEpochs config x high) else 0) +
      if FirstDown tail i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0
/-- The balance floor with the Gloas flag off gives the balance floor of a supported branch. -/
theorem FloorProducerWith.toFloorProducer
    (producer : FloorProducerWith (config := config) (checks := checks) (g := g) (x := x) (y := y)
      false) :
    FloorProducer (config := config) (checks := checks) (g := g) (x := x) (y := y) :=
  fun shared tail high supported => producer shared tail high supported.toWith
def SelectedReleaseProducer : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
  Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ events, tail.balanceEvents high = .ok events →
  ∀ electra : .pectra ≤ x.fork, ∀ selected payments tags,
  ActualPaymentCoverage events payments (x.state.pendingConsolidations electra).data.toList →
  SelectedPayments (preset := preset) selected payments tags →
  ∀ final consumed calls,
  FreshPaymentCoverage (config := config) events
    (initialTags (x.state.pendingConsolidations electra).data.toList)
    final consumed tags payments calls →
  FreshTags (config := config) (consumed ++ final) calls →
  ∀ ledger : RoundLedger tail high,
  ∃ allocations : List OwnedRelease, ∃ before after : Ownership,
  ∃ tokens : BLSPubkey → Finset TokenOrigin,
    OwnedInitial x high before ∧
    (∃ allPayments allAllocations,
      ReservedReplay (checks := checks) x high
        (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
        x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0 events
        (initialTags (x.state.pendingConsolidations electra).data.toList) final
        allPayments allAllocations calls before after ∧
      let fresh := (allPayments.zip allAllocations).filter fun pair =>
        pair.1.1.tag.isFresh
      payments = fresh.map (fun pair => pair.1.2) ∧ allocations = fresh.map Prod.snd) ∧
    CumulativeFunding (config := config) x y high events selected allocations before after ∧
    TerminalAllocation x y after tokens ∧
    Nonempty (NewCohortAllocation tail high ledger after tokens) ∧
    Nonempty (ScheduledAllocation x y high) ∧
    EndpointDemand x y after ∧ after.issued.card ≤ gainBudget (config := config) x high ∧
    ReleasePartition selected payments allocations ∧
    (∀ j : Fin allocations.length, ∃ p, payments[j.val]? = some p ∧
      allocations[j].sourceRound =
        if p.source ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) ∧
    (allocations.map (·.sourceRound)).sum ≤ roundingBudget (config := config) x high ∧
    (allocations.map (·.baseline)).sum ≤ (selected.map (·.amount)).sum +
        roundingBudget (config := config) x high
/-- The release of the selected consolidation payments, after Electra.

The branch is supported with the Gloas flag `gloas`, and the budgets are those of the flag. -/
def SelectedReleaseProducerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
  SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ events, tail.balanceEvents high = .ok events →
  ∀ electra : .pectra ≤ x.fork, ∀ selected payments tags,
  ActualPaymentCoverage events payments (x.state.pendingConsolidations electra).data.toList →
  SelectedPayments (preset := preset) selected payments tags →
  ∀ final consumed calls,
  FreshPaymentCoverage (config := config) events
    (initialTags (x.state.pendingConsolidations electra).data.toList)
    final consumed tags payments calls →
  FreshTags (config := config) (consumed ++ final) calls →
  ∀ ledger : RoundLedgerWith gloas tail high,
  ∃ allocations : List OwnedRelease, ∃ before after : Ownership,
  ∃ tokens : BLSPubkey → Finset TokenOrigin,
    OwnedInitial x high before ∧
    (∃ allPayments allAllocations,
      ReservedReplay (checks := checks) x high
        (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
        x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0 events
        (initialTags (x.state.pendingConsolidations electra).data.toList) final
        allPayments allAllocations calls before after ∧
      let fresh := (allPayments.zip allAllocations).filter fun pair =>
        pair.1.1.tag.isFresh
      payments = fresh.map (fun pair => pair.1.2) ∧ allocations = fresh.map Prod.snd) ∧
    CumulativeFundingWith (config := config) gloas x y high events selected allocations before
      after ∧
    TerminalAllocation x y after tokens ∧
    Nonempty (NewCohortAllocationWith gloas tail high ledger after tokens) ∧
    Nonempty (ScheduledAllocation x y high) ∧
    EndpointDemand x y after ∧ after.issued.card ≤ gainBudgetWith (config := config) gloas x high ∧
    ReleasePartition selected payments allocations ∧
    (∀ j : Fin allocations.length, ∃ p, payments[j.val]? = some p ∧
      allocations[j].sourceRound =
        if p.source ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) ∧
    (allocations.map (·.sourceRound)).sum ≤ roundingBudgetWith (config := config) gloas x high ∧
    (allocations.map (·.baseline)).sum ≤ (selected.map (·.amount)).sum +
        roundingBudgetWith (config := config) gloas x high
def PenaltyProducer : Prop := ∀ (shared : Run config checks g x) (tail : Run config checks x y)
  high, Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ events, tail.balanceEvents high = .ok events →
    (events.map fun e => ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      fun i => if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
        else floorPenaltyDebit i.toNat e).sum).sum ≤
      windowPenalties (config := config) x high (ix x y + 1)
/-- The first floor is at most the active stake at `x`, with or without Gloas. -/
theorem floor_initial_le_referenceWith (gloas : Bool) (x : ForkedBeaconState preset)
    (high : Nat) : stakeFloorAtWith config gloas x high 0 ≤ referenceStake x := by
  simp only [stakeFloorAtWith, stakeFloorWith, stakeFloorPath, stakeFloorStart]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))))))
theorem floor_initial_le_reference (x : ForkedBeaconState preset) (high : Nat) :
    stakeFloorAt config x high 0 ≤ referenceStake x :=
  floor_initial_le_referenceWith false x high
/-- From Electra, the funded stake at `x` is at most the first ceiling, with or without Gloas. -/
theorem funded_le_ceiling_initialWith {x : ForkedBeaconState preset} {high : Nat}
    (electra : .pectra ≤ x.fork) (gloas : Bool) :
    fundedStake x ≤ stakeCeilingAtWith config gloas x high 0 := by
  have zero : preElectraEpochs config x high = 0 := by
    have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
    simp only [preElectraEpochs, notBefore, ↓reduceIte]
  simp only [stakeCeilingAtWith, stakeCeilingWith, zero, Nat.lt_irrefl, ↓reduceIte]
  omega
/-- From Electra, the funded stake at `x` is at most the first ceiling. -/
theorem funded_le_ceiling_initial {x : ForkedBeaconState preset} {high : Nat}
    (electra : .pectra ≤ x.fork) : fundedStake x ≤ stakeCeilingAt config x high 0 :=
  funded_le_ceiling_initialWith electra false
private theorem reference_le_ceiling_initial
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (electra : .pectra ≤ x.fork) (gloas : Bool) :
    referenceStake x ≤ stakeCeilingAtWith config gloas x high 0 :=
  (funding_active_le x (run_justified_separated shared genesis).1.registryIndexable
    (shared.pubkeysDistinct_of_keys genesis keys)).trans
    (funded_le_ceiling_initialWith electra gloas)
/-- The floor never rises along the window, with or without Gloas. -/
theorem floor_le_initialWith (gloas : Bool) (x : ForkedBeaconState preset) (high t : Nat) :
    stakeFloorAtWith config gloas x high t ≤ stakeFloorAtWith config gloas x high 0 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ih)
theorem floor_le_initial (x : ForkedBeaconState preset) (high t : Nat) :
    stakeFloorAt config x high t ≤ stakeFloorAt config x high 0 :=
  floor_le_initialWith false x high t
/-- From Electra, the floor is at most the ceiling at each epoch, with or without Gloas.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

Such a pair would be a collision of SHAKE256 at 40 bytes. -/
theorem floor_le_ceilingWith
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (electra : .pectra ≤ x.fork) (gloas : Bool) (t : Nat) :
    stakeFloorAtWith config gloas x high t ≤ stakeCeilingAtWith config gloas x high t :=
  (floor_le_initialWith gloas x high t).trans ((floor_initial_le_referenceWith gloas x high).trans
    ((reference_le_ceiling_initial shared genesis keys electra gloas).trans
      (ceilingAtWith_mono electra gloas high (Nat.zero_le t))))
theorem floor_le_ceiling
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq)
    (electra : .pectra ≤ x.fork) (t : Nat) :
    stakeFloorAt config x high t ≤ stakeCeilingAt config x high t :=
  floor_le_ceilingWith shared genesis (shared.not_legacyKeyCollision_of_lt_pq beforePq)
    electra false t
theorem total_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (_electra : .pectra ≤ x.fork)
    (indexable : x.state.RegistryIndexable)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {total : Gwei}
    (computed : getTotalActiveBalance y.state = .ok total) :
    getTotalActiveBalance x.state = .ok total := by
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := fun i member =>
    lt_size_of_mem_getActiveValidatorIndices member
  have weights := run_same_epoch_effective tail same
  have active := (activeKept_of_chainSteps tail.chainSteps
    (tail.within_of_same_epoch same)).getActiveValidatorIndices_eq
    (getCurrentEpoch_le_activityFixedEpoch x.state)
  have totalValue := (getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok computed)).2.2
  have equal : (∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset,
      effectiveAt y i.toNat) = ∑ i ∈
        (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset,
      effectiveAt x i.toNat := Finset.sum_congr rfl fun i member =>
        weights i.toNat (inside i (List.mem_toFinset.mp member))
  rw [same, active] at totalValue
  change total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset,
      effectiveAt y i.toNat) at totalValue
  rw [equal] at totalValue
  obtain ⟨initial, initialOk, initialValue⟩ := totalActive_exists (s := x.state) indexable
    ((Nat.le_max_right _ _).trans_lt (totalValue ▸ UInt64.toNat_lt total))
  have values : total.toNat = initial.toNat := totalValue.trans initialValue.symm
  have amounts : total = initial := UInt64.toNat_inj.mp values
  simpa only [amounts] using initialOk

/-- The increment is at most the active stake at a guarded start, with or without Gloas.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

Such a pair would be a collision of SHAKE256 at 40 bytes. -/
theorem increment_le_referenceWith
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (aligned : MaxEffectiveBalancesAligned preset) {gloas : Bool}
    (guard : aprioriGuardAtWith config gloas x high) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ referenceStake x := by
  have positiveFloor : 0 < stakeFloorAtWith config gloas x high 0 := by
    exact guard.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)
  have positiveStake : 0 < referenceStake x :=
    positiveFloor.trans_le (floor_initial_le_referenceWith gloas x high)
  have unique := shared.pubkeysDistinct_of_keys genesis keys
  have inside : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      i.toNat < x.state.validators.data.size := fun i member =>
    lt_size_of_mem_getActiveValidatorIndices member
  have value : referenceStake x = ∑ i ∈
      (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset,
        effectiveAt x i.toNat := by
    unfold referenceStake
    rw [activeKeys, keys_weight _ _ unique inside]
    rfl
  have divides : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ referenceStake x := by
    rw [value]
    apply Finset.dvd_sum
    intro i member
    obtain ⟨v, found, _⟩ := (mem_getActiveValidatorIndices_of_indexable
      (run_justified_separated shared genesis).1.registryIndexable).mp (List.mem_toFinset.mp member)
    have whole := reachable_effective_alignment shared genesis aligned v
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
    simpa only [effectiveAt, found, Option.map_some, Option.getD_some] using
      (Nat.dvd_of_mod_eq_zero whole)
  exact Nat.le_of_dvd positiveStake divides

theorem increment_le_reference
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq)
    (aligned : MaxEffectiveBalancesAligned preset)
    (guard : aprioriGuardAt config x high) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ referenceStake x :=
  increment_le_referenceWith shared genesis (shared.not_legacyKeyCollision_of_lt_pq beforePq)
    aligned guard

/-- From Electra, the increment is at most the first ceiling, with or without Gloas.

It assumes that no two keys of the run derive one legacy key at the upgrade to PQ.

Such a pair would be a collision of SHAKE256 at 40 bytes. -/
theorem ceiling_unit_of_guardWith
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (aligned : MaxEffectiveBalancesAligned preset) (electra : .pectra ≤ x.fork) {gloas : Bool}
    (guard : aprioriGuardAtWith config gloas x high) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0 :=
  (increment_le_referenceWith shared genesis keys aligned guard).trans
    (reference_le_ceiling_initial shared genesis keys electra gloas)

theorem ceiling_unit_of_guard
    (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (beforePq : x.fork < .pq)
    (aligned : MaxEffectiveBalancesAligned preset) (electra : .pectra ≤ x.fork)
    (guard : aprioriGuardAt config x high) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0 :=
  ceiling_unit_of_guardWith shared genesis (shared.not_legacyKeyCollision_of_lt_pq beforePq)
    aligned electra guard
def retainedFundingPotential {fork : Fork} (x : ForkedBeaconState preset)
    (s : BeaconState preset fork) (queue : List PendingConsolidation) (cutoff : Epoch) : Nat :=
  ∑ i ∈ Finset.range s.validators.data.size,
    (s.validators.data[i]?.map fun v =>
      if isActiveValidator v (getCurrentEpoch s) ||
          (decide (getCurrentEpoch s < v.activationEpoch) &&
            decide (getCurrentEpoch s < v.exitEpoch)) ||
          queue.any (fun c => c.sourceIndex.toNat == i) ||
          ((x.state.validators.data[i]?).any (fun old =>
            isActiveValidator old (getCurrentEpoch x.state) && !old.slashed) &&
              decide (cutoff < v.withdrawableEpoch)) then
        max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i)
      else 0).getD 0
theorem retainedFundingPotential_initial (x : ForkedBeaconState preset)
    (queue : List PendingConsolidation) (cutoff : Epoch) :
    retainedFundingPotential x x.state queue cutoff = fundingPotential x.state queue := by
  unfold retainedFundingPotential fundingPotential
  apply Finset.sum_congr rfl
  intro i _
  cases found : x.state.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some, Option.any_some]
    by_cases active : isActiveValidator v (getCurrentEpoch x.state) = true
    · simp only [active, Bool.true_or, Bool.true_and]
    · have inactive : isActiveValidator v (getCurrentEpoch x.state) = false :=
        Bool.eq_false_iff.mpr active
      simp only [inactive, Bool.false_or, Bool.false_and, Bool.or_false]
theorem retainedFundingPotential_cutoff_mono {fork : Fork}
    (x : ForkedBeaconState preset) (s : BeaconState preset fork)
    (queue : List PendingConsolidation) {before after : Epoch} (later : before ≤ after) :
    retainedFundingPotential x s queue after ≤ retainedFundingPotential x s queue before := by
  unfold retainedFundingPotential
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    split
    · rename_i supported
      have prior : (isActiveValidator v (getCurrentEpoch s) ||
          (decide (getCurrentEpoch s < v.activationEpoch) &&
            decide (getCurrentEpoch s < v.exitEpoch)) ||
          queue.any (fun c => c.sourceIndex.toNat == i) ||
          ((x.state.validators.data[i]?).any (fun old =>
            isActiveValidator old (getCurrentEpoch x.state) && !old.slashed) &&
              decide (before < v.withdrawableEpoch))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at supported ⊢
        rcases supported with ordinary | ⟨cohort, retained⟩
        · exact .inl ordinary
        · exact .inr ⟨cohort, UInt64.lt_of_le_of_lt later retained⟩
      simp only [prior, ↓reduceIte, Nat.le_refl]
    · exact Nat.zero_le _
/-- The eligible stake of some keys at one state is at most the retained potential at another. -/
theorem retainedFundingPotential_eligible_le {fork' fork : Fork}
    -- The start `x` of the branch, and two states `z` and `s`.
    (x : ForkedBeaconState preset) (z : BeaconState preset fork') (s : BeaconState preset fork)
    -- A consolidation queue, a cutoff epoch and a set `S` of indices.
    (queue : List PendingConsolidation) (cutoff : Epoch) (S : Finset Nat)
    -- Each index of `S` is inside the registry at `s`.
    (inside : ∀ i ∈ S, i < s.validators.data.size)
    -- Each key of `S` eligible at `z` is supported at `s`, with at least its weight there.
    (support : ∀ i ∈ S, ∀ w, z.validators.data[i]? = some w →
      isEligibleValidator (getPreviousEpoch z) w = .ok true →
      ∃ v, s.validators.data[i]? = some v ∧
        -- It is active, waits for activation, or is a source in `queue`.
        (isActiveValidator v (getCurrentEpoch s) ||
          (decide (getCurrentEpoch s < v.activationEpoch) &&
            decide (getCurrentEpoch s < v.exitEpoch)) ||
          queue.any (fun c => c.sourceIndex.toNat == i) ||
          -- Or it was active and unslashed at `x`, and is withdrawable only after `cutoff`.
          ((x.state.validators.data[i]?).any (fun old =>
            isActiveValidator old (getCurrentEpoch x.state) && !old.slashed) &&
              decide (cutoff < v.withdrawableEpoch))) = true ∧
        -- Its effective balance at `z` is at most its effective balance at `s`.
        w.effectiveBalance.toNat ≤ effectiveAt ⟨fork, s⟩ i) :
    -- The eligible stake of `S` at `z` is at most the retained potential at `s`.
    (∑ i ∈ S, eligibleWeight z i) ≤ retainedFundingPotential x s queue cutoff := by
  apply (Finset.sum_le_sum fun i member => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i member => Finset.mem_range.mpr (inside i member)) (by intros; exact Nat.zero_le _))
  unfold eligibleWeight
  cases found : z.validators.data[i]? with
  | none => simp
  | some w =>
    cases eligible : isEligibleValidator (getPreviousEpoch z) w with
    | error err => simp [eligible]
    | ok flag =>
      cases flag with
      | false => simp [eligible]
      | true =>
        obtain ⟨v, read, supported, weight⟩ := support i member w found eligible
        simp only [eligible, read, Option.map_some, Option.getD_some, supported, ↓reduceIte]
        exact weight.trans (Nat.le_max_left _ _)
private theorem eligible_withdrawable_future {fork : Fork}
    {s : BeaconState preset fork} {v : Validator}
    (ordered : v.exitEpoch.toNat + 2 ≤ v.withdrawableEpoch.toNat)
    (eligible : isEligibleValidator (getPreviousEpoch s) v = .ok true) :
    getCurrentEpoch s < v.withdrawableEpoch := by
  by_cases active : isActiveValidator v (getPreviousEpoch s) = true
  · have exit := (show v.activationEpoch ≤ getPreviousEpoch s ∧
        getPreviousEpoch s < v.exitEpoch from by
          simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using active).2
    have previous := getPreviousEpoch_toNat s
    rw [UInt64.lt_iff_toNat_lt] at exit ⊢
    omega
  · simp only [isEligibleValidator, active, Bool.false_eq_true, ↓reduceIte] at eligible
    split at eligible
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
        pure, Except.pure, Except.ok.injEq] at eligible
      obtain ⟨next, read, less⟩ := eligible
      have value := (addChecked_ok_iff.mp read).2
      have previous := getPreviousEpoch_toNat s
      have below : next < v.withdrawableEpoch := by simpa using less
      rw [UInt64.lt_iff_toNat_lt] at below ⊢
      change next.toNat = (getPreviousEpoch s).toNat + 1 at value
      omega
    · exact False.elim (Bool.noConfusion (Except.ok.inj eligible))
theorem eligible_active_or_withdrawable {fork : Fork}
    -- A state `s` and a validator `v`.
    {s : BeaconState preset fork} {v : Validator}
    -- The current epoch of `s` is below the far-future epoch.
    (finite : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    -- Once its exit is set, `v` becomes withdrawable at least two epochs after it.
    (ordered : v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.exitEpoch.toNat + 2 ≤ v.withdrawableEpoch.toNat)
    -- The validator `v` is eligible for the rewards of the previous epoch of `s`.
    (eligible : isEligibleValidator (getPreviousEpoch s) v = .ok true) :
    -- The validator `v` is active in the current epoch of `s`.
    isActiveValidator v (getCurrentEpoch s) = true ∨
      -- Or its withdrawable epoch is after the current epoch.
      getCurrentEpoch s < v.withdrawableEpoch := by
  by_cases assigned : v.exitEpoch = FAR_FUTURE_EPOCH
  · by_cases active : isActiveValidator v (getPreviousEpoch s) = true
    · left
      have activation : v.activationEpoch ≤ getPreviousEpoch s := by
        have bounds : v.activationEpoch ≤ getPreviousEpoch s ∧
            getPreviousEpoch s < v.exitEpoch := by
          simpa only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] using active
        exact bounds.1
      simp [isActiveValidator, UInt64.le_trans activation (getPreviousEpoch_le s),
        assigned, finite]
    · right
      have previous := getPreviousEpoch_toNat s
      simp only [isEligibleValidator, active, Bool.false_eq_true, ↓reduceIte] at eligible
      split at eligible
      · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
          pure, Except.pure, Except.ok.injEq] at eligible
        obtain ⟨next, read, less⟩ := eligible
        have value := (addChecked_ok_iff.mp read).2
        have below : next < v.withdrawableEpoch := by simpa using less
        rw [UInt64.lt_iff_toNat_lt] at below ⊢
        change next.toNat = (getPreviousEpoch s).toNat + 1 at value
        omega
      · exact False.elim (Bool.noConfusion (Except.ok.inj eligible))
  · exact Or.inr (eligible_withdrawable_future (ordered assigned) eligible)
theorem retainedFundingPotential_balance_change {fork : Fork}
    (x : ForkedBeaconState preset) {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (cutoff : Epoch)
    (registry : t.validators = s.validators) (slot : t.slot = s.slot) :
    retainedFundingPotential x t queue cutoff ≤ retainedFundingPotential x s queue cutoff +
      ∑ i ∈ Finset.range s.validators.data.size,
        (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i) := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  unfold retainedFundingPotential
  rw [registry, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases found : s.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some, epoch]
    have effective : effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i := by
      simp [effectiveAt, registry]
    rw [effective]
    split <;> omega
theorem retainedFundingPotential_change {fork : Fork}
    -- The start `x` of the branch, and two states `s` and `t` at the same fork.
    (x : ForkedBeaconState preset) {s t : BeaconState preset fork}
    -- The consolidation queues and the cutoff epochs read at `t` and at `s`.
    (queue beforeQueue : List PendingConsolidation) (cutoff beforeCutoff : Epoch)
    -- A credit for each index.
    (credits : Nat → Nat)
    -- The registries at `s` and `t` have the same size.
    (size : t.validators.data.size = s.validators.data.size)
    -- A key retained at `t` was retained at `s`, each with its own queue and cutoff.
    (support : ∀ i v w, s.validators.data[i]? = some v →
      t.validators.data[i]? = some w →
      (isActiveValidator w (getCurrentEpoch t) ||
        (decide (getCurrentEpoch t < w.activationEpoch) &&
          decide (getCurrentEpoch t < w.exitEpoch)) ||
        queue.any (fun c => c.sourceIndex.toNat == i) ||
        ((x.state.validators.data[i]?).any (fun old =>
          isActiveValidator old (getCurrentEpoch x.state) && !old.slashed) &&
            decide (cutoff < w.withdrawableEpoch))) = true →
      (isActiveValidator v (getCurrentEpoch s) ||
        (decide (getCurrentEpoch s < v.activationEpoch) &&
          decide (getCurrentEpoch s < v.exitEpoch)) ||
        beforeQueue.any (fun c => c.sourceIndex.toNat == i) ||
        ((x.state.validators.data[i]?).any (fun old =>
          isActiveValidator old (getCurrentEpoch x.state) && !old.slashed) &&
            decide (beforeCutoff < v.withdrawableEpoch))) = true)
    -- The larger of the effective balance and the balance of a key grows by at most its credit.
    (funding : ∀ i, max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) + credits i) :
    -- The retained potential at `t` is at most the one at `s`, plus the credits of the registry.
    retainedFundingPotential x t queue cutoff ≤
      retainedFundingPotential x s beforeQueue beforeCutoff +
        ∑ i ∈ Finset.range s.validators.data.size, credits i := by
  unfold retainedFundingPotential
  rw [size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i member
  have inside := Finset.mem_range.mp member
  have found : s.validators.data[i]? = some s.validators.data[i] := by simp [inside]
  have located : t.validators.data[i]? = some t.validators.data[i] := by simp [size, inside]
  simp only [found, located, Option.map_some, Option.getD_some]
  split
  · rename_i chosen
    have prior := support i _ _ found located chosen
    simpa only [prior, ↓reduceIte] using funding i
  · exact Nat.zero_le _
theorem retainedFundingPotential_effective_updates {fork : Fork}
    (x : ForkedBeaconState preset) {s t : BeaconState preset fork}
    (queue : List PendingConsolidation) (cutoff : Epoch)
    (matched : BalancesMatch s) (ok : processEffectiveBalanceUpdates s = .ok t) :
    retainedFundingPotential x t queue cutoff ≤ retainedFundingPotential x s queue cutoff := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp [getCurrentEpoch, (frame_processEffectiveBalanceUpdates ok).slot]
  have bound := retainedFundingPotential_change x queue queue cutoff cutoff (fun _ => 0)
    (sameSizes_processEffectiveBalanceUpdates ok).1 (fun i v w found read => ?_)
    (fun i => by simpa using processEffectiveBalanceUpdates_max_le ok i)
  · simpa using bound
  · have inside := (Array.getElem?_eq_some_iff.mp found).1
    have balanceInside : i < s.balances.data.size := by
      unfold BalancesMatch at matched
      omega
    obtain ⟨effective, located, _⟩ := processEffectiveBalanceUpdates_effectiveBalance_eq
      ok found (Array.getElem?_eq_getElem balanceInside)
    obtain rfl : w = { v with effectiveBalance := effective } :=
      Option.some.inj (read.symm.trans located)
    simpa only [isActiveValidator, epoch] using id
/-- A read total active balance is at most a bound on the increment and on the active stake. -/
theorem total_le_of_read
    {u : ForkedBeaconState preset} {total : Gwei} {bound : Nat}
    (read : getTotalActiveBalance u.state = .ok total)
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ bound)
    (stake : (∑ i ∈ (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).toFinset,
      effectiveAt u i.toNat) ≤ bound) :
    total.toNat ≤ bound := by
  obtain ⟨_, _, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok read)
  rw [value]
  exact max_le unit stake
theorem total_le_ceiling_of_read
    {u : ForkedBeaconState preset} {total : Gwei}
    (read : getTotalActiveBalance u.state = .ok total)
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high t)
    (stake : (∑ i ∈ (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).toFinset,
      effectiveAt u i.toNat) ≤ stakeCeilingAt config x high t) :
    total.toNat ≤ stakeCeilingAt config x high t :=
  total_le_of_read read unit stake
/-- The debits of the new cohort fit the partials, the slack, the penalties and the rounding. -/
theorem NewCohortCuts.debit_budget_of_penaltiesWith {gloas : Bool}
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets of the flag.
    (ledger : RoundLedgerWith gloas tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The penalty debits of the unslashed active keys at `x` fit the flag's envelope up to `y`.
    (penalties : (events.map fun e => ((getActiveValidatorIndices x.state
      (getCurrentEpoch x.state)).map fun i =>
        if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
        else floorPenaltyDebit i.toNat e).sum).sum ≤
      windowPenaltiesWith (config := config) gloas x high (ix x y + 1))
    -- An event list `parts i` for each key `i`.
    (parts : Nat → List (BalanceEvent preset))
    -- The head run of each key in the ledger replays to its list.
    (reads : ∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i)) :
    -- Over the cohort, the slack, penalties, partials and falling increments are at most a bound.
    (∑ i ∈ cohort.cohort,
      ((effectiveAt x i - actualBalanceAt x i) +
        ((parts i).map (floorPenaltyDebit i)).sum +
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
        (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0))) ≤
      -- The bound is the partial debits, the slack `Lambda`, the window penalties and the rounding.
      (∑ i ∈ cohort.cohort,
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) + startSlack x +
        windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) +
            roundingBudgetWith (config := config) gloas x high := by
  have included (i : Nat) : parts i <+: events := by
    have replay := replayed
    rw [← ledger.split i] at replay
    obtain ⟨part, read, initial⟩ :=
      (ledger.headRun i).balanceEvents_prefix (ledger.suffix i) high events replay
    have same := Except.ok.inj ((reads i).symm.trans read)
    simpa only [same] using initial
  have bounds := cohort.slack_penalty_bounds
    (run_justified_separated shared supported.1).1.registryIndexable parts events
    (fun i _ => included i)
  have horizon : ix x y + 1 ≤ driftHorizon x high + 1 := by
    have endpoint := supported.2.2.2.2.2.1
    unfold ix driftHorizon
    omega
  have penalty := bounds.2.trans (penalties.trans (penalties_monotoneWith gloas x high horizon))
  have rounding : (∑ i ∈ cohort.cohort,
      if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) ≤
      roundingBudgetWith (config := config) gloas x high := by
    calc
      _ = ∑ i ∈ cohort.cohort.filter (· ∈ ledger.falling),
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
        rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ ledger.falling, preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ member => (Finset.mem_filter.mp member).2) (fun _ _ _ => Nat.zero_le _)
      _ = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * ledger.falling.card := by
        simp [Nat.mul_comm]
      _ ≤ _ := ledger.roundBound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega
theorem NewCohortCuts.debit_budget_of_penaltyProducer
    -- On each supported branch, the penalty debits of unslashed active keys at `x` fit the window.
    (producer : PenaltyProducer (config := config) (checks := checks)
      (g := g) (x := x) (y := y))
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported, so it ends before Gloas.
    (supported : Supported shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets read without Gloas.
    (ledger : RoundLedger tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- An event list `parts i` for each key `i`.
    (parts : Nat → List (BalanceEvent preset))
    -- The head run of each key in the ledger replays to its list.
    (reads : ∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i)) :
    -- Over the cohort, the slack, penalties, partials and falling increments are at most a bound.
    (∑ i ∈ cohort.cohort,
      ((effectiveAt x i - actualBalanceAt x i) +
        ((parts i).map (floorPenaltyDebit i)).sum +
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
        (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0))) ≤
      -- The bound is the partial debits, the slack `Lambda`, the window penalties and the rounding.
      (∑ i ∈ cohort.cohort,
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) + startSlack x +
        windowPenalties (config := config) x high (driftHorizon x high + 1) +
            roundingBudget (config := config) x high :=
  cohort.debit_budget_of_penaltiesWith shared tail supported.toWith ledger replayed
    (producer shared tail high supported twoSlots events replayed) parts reads
private theorem NewCohortCuts.allocation_of_replay {gloas : Bool}
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets of the flag.
    (ledger : RoundLedgerWith gloas tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The penalty debits of the unslashed active keys at `x` fit the flag's envelope up to `y`.
    (penalties : (events.map fun e => ((getActiveValidatorIndices x.state
      (getCurrentEpoch x.state)).map fun i =>
        if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
        else floorPenaltyDebit i.toNat e).sum).sum ≤
      windowPenaltiesWith (config := config) gloas x high (ix x y + 1))
    -- An event list `parts i` for each key `i`.
    (parts : Nat → List (BalanceEvent preset))
    -- The head run of each key in the ledger replays to its list.
    (reads : ∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i))
    -- The charges of the stopped keys and the partial debits fit the queues and the due partials.
    (joint : (∑ i ∈ cohort.boundary ∪ cohort.departed, cohort.charge i) +
      (∑ i ∈ cohort.cohort,
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) ≤
          departureBudgetAtWith (config := config) gloas x high +
              duePartialWithdrawals x (driftHorizon x high))
    -- `owned` assigns tokens to keys, and `tokens` gives a set of tokens to each public key.
    (owned : Ownership) (tokens : BLSPubkey → Finset TokenOrigin) :
    -- The debit of a key is its slack, penalties and partials, and an increment if it falls.
    let debit := fun i => (effectiveAt x i - actualBalanceAt x i) +
      ((parts i).map (floorPenaltyDebit i)).sum +
      ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
      (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
    -- Suppose the effective balance at `x` of each stopped key is at most its charge and debit.
    (∀ i ∈ cohort.boundary ∪ cohort.departed,
      effectiveAt x i ≤ cohort.charge i + debit i) →
    -- Suppose each retained key loses at most its debit of effective balance from `x` to `y`.
    (∀ i ∈ cohort.cohort, i ∈ cohort.supported → i ∉ cohort.boundary →
      effectiveAt x i ≤ effectiveAt y i + debit i) →
    -- Suppose each boundary key holds endpoint tokens, one per unit of effective balance it gained.
    (∀ i ∈ cohort.boundary, ∃ v, y.state.validators.data[i]? = some v ∧
      tokens v.pubkey ⊆ held owned i ∩ owned.endpoint ∧
      (tokens v.pubkey).card = effectiveAt y i - effectiveAt x i) →
    -- Then an allocation of the new cohort exists, with the budgets of the flag.
    ∃ allocation : NewCohortAllocationWith gloas tail high ledger owned tokens,
      -- It extends the cuts `cohort`.
      allocation.toNewCohortCuts = cohort ∧
      -- Its debit is `debit`.
      allocation.debit = debit ∧
      -- The partial debit of a key is the sum of its partial withdrawal debits.
      (∀ i, allocation.partialDebit i =
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) := by
  dsimp only
  intro stopped retained selected
  have included (i : Nat) : parts i <+: events := by
    have replay := replayed
    rw [← ledger.split i] at replay
    obtain ⟨part, read, initial⟩ :=
      (ledger.headRun i).balanceEvents_prefix (ledger.suffix i) high events replay
    have same := Except.ok.inj ((reads i).symm.trans read)
    simpa only [same] using initial
  have bounds := cohort.slack_penalty_bounds
    (run_justified_separated shared supported.1).1.registryIndexable parts events
    (fun i _ => included i)
  have horizon : ix x y + 1 ≤ driftHorizon x high + 1 := by
    have endpoint := supported.2.2.2.2.2.1
    unfold ix driftHorizon
    omega
  let allocation : NewCohortAllocationWith gloas tail high ledger owned tokens := {
    toNewCohortCuts := cohort
    debit := fun i => (effectiveAt x i - actualBalanceAt x i) +
      ((parts i).map (floorPenaltyDebit i)).sum +
      ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
      (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
    slack := fun i => effectiveAt x i - actualBalanceAt x i
    penalty := fun i => ((parts i).map (floorPenaltyDebit i)).sum
    partialDebit := fun i => ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum
    exactDebit := fun _ _ => rfl
    slackBudget := bounds.1
    penaltyBudget := bounds.2.trans (penalties.trans (penalties_monotoneWith gloas x high horizon))
    stopped := stopped
    retained := retained
    selected := selected
    partialTotal := ∑ i ∈ cohort.cohort,
      ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum
    partialBudget := Nat.le_refl _
    queueBudget := joint
    debitBudget := cohort.debit_budget_of_penaltiesWith shared tail supported ledger replayed
      penalties parts reads }
  exact ⟨allocation, rfl, rfl, fun _ => rfl⟩
private theorem NewCohortCuts.allocation_electra_of_replay {gloas : Bool}
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets of the flag.
    (ledger : RoundLedgerWith gloas tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- No two keys of the registry at `y` share a public key.
    (unique : PubkeysDistinct y.state)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The penalty debits of the unslashed active keys at `x` fit the flag's envelope up to `y`.
    (penalties : (events.map fun e => ((getActiveValidatorIndices x.state
      (getCurrentEpoch x.state)).map fun i =>
        if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
        else floorPenaltyDebit i.toNat e).sum).sum ≤
      windowPenaltiesWith (config := config) gloas x high (ix x y + 1))
    -- An event list `parts i` for each key `i`.
    (parts : Nat → List (BalanceEvent preset))
    -- The head run of each key in the ledger replays to its list.
    (reads : ∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i))
    -- The charges of the stopped keys and the partial debits fit the queues and the due partials.
    (joint : (∑ i ∈ cohort.boundary ∪ cohort.departed, cohort.charge i) +
      (∑ i ∈ cohort.cohort,
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) ≤
          departureBudgetAtWith (config := config) gloas x high +
              duePartialWithdrawals x (driftHorizon x high))
    -- `owned` assigns tokens to keys, and `tokens` gives a set of tokens to each public key.
    (owned : Ownership) (tokens : BLSPubkey → Finset TokenOrigin)
    -- Each boundary key holds endpoint tokens, one for each unit of effective balance it gained.
    (selected : ∀ i ∈ cohort.boundary, ∃ v, y.state.validators.data[i]? = some v ∧
      tokens v.pubkey ⊆ held owned i ∩ owned.endpoint ∧
      (tokens v.pubkey).card = effectiveAt y i - effectiveAt x i) :
    -- An allocation of the new cohort exists, with the budgets of the flag.
    ∃ allocation : NewCohortAllocationWith gloas tail high ledger owned tokens,
      -- It extends the cuts `cohort`.
      allocation.toNewCohortCuts = cohort ∧
      -- The debit of a key is its slack, penalties and partials, and an increment if it falls.
      allocation.debit = (fun i => (effectiveAt x i - actualBalanceAt x i) +
        ((parts i).map (floorPenaltyDebit i)).sum +
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
        (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) ∧
      -- The partial debit of a key is the sum of its partial withdrawal debits.
      (∀ i, allocation.partialDebit i =
        ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) := by
  apply cohort.allocation_of_replay shared tail supported ledger replayed penalties parts reads
    joint owned tokens
  · intro i member
    exact cohort.stopped_debit_regimeWith shared supported unique (.inl electra) twoSlots member
      (reads i)
  · intro i member retained notBoundary
    exact cohort.retained_debit_regimeWith shared supported unique (.inl electra) member retained
      notBoundary (reads i)
  · exact selected
/-- From Electra, a branch's new cohort has an allocation with the budgets of the flag `gloas`. -/
theorem NewCohortCuts.allocation_electra_of_ceilingWith {gloas : Bool}
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported with the flag, which must be set if the branch reaches Gloas.
    (supported : SupportedWith gloas shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets of the flag.
    (ledger : RoundLedgerWith gloas tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- No two keys of the registry at `y` share a public key.
    (unique : PubkeysDistinct y.state)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The first ceiling `T_plus_0` holds at least one increment of effective balance.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAtWith config gloas x high 0)
    -- Rewards and sync aside, a run from `x` that ends by epoch `high + 1` credits at most `Omega`.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      (gloas = false → u.fork < .glamsterdam) → PqUncrossed x.fork u.fork →
        -- With the flag off, the run ends before Gloas.
        (getCurrentEpoch u.state).toNat ≤ high + 1 →
        ∀ found, head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowanceWith preset config gloas (referenceCount x)
            (scheduledActivationCount x) (unassignedPreStake x) (fundingCarry x)
            (exitedSlashableCount x) (driftHorizon x high) (preElectraEpochs config x high))
    -- A state between `x` and `y`, before the epoch of `y`, has active balance at least `T_minus`.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → Run config checks u y →
      -- With the flag off, the state is before Gloas.
      (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAtWith config gloas x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The penalty debits of the unslashed active keys at `x` fit the flag's envelope up to `y`.
    (penalties : (events.map fun e => ((getActiveValidatorIndices x.state
      (getCurrentEpoch x.state)).map fun i =>
        if (x.state.validators.data[i.toNat]?.map (·.slashed)).getD true then 0
        else floorPenaltyDebit i.toNat e).sum).sum ≤
      windowPenaltiesWith (config := config) gloas x high (ix x y + 1))
    -- `owned` assigns tokens to keys, and `tokens` gives a set of tokens to each public key.
    (owned : Ownership) (tokens : BLSPubkey → Finset TokenOrigin)
    -- Each boundary key holds endpoint tokens, one for each unit of effective balance it gained.
    (selected : ∀ i ∈ cohort.boundary, ∃ v, y.state.validators.data[i]? = some v ∧
      tokens v.pubkey ⊆ held owned i ∩ owned.endpoint ∧
      (tokens v.pubkey).card = effectiveAt y i - effectiveAt x i) :
    -- There are event lists `parts`, one for each key.
    ∃ parts : Nat → List (BalanceEvent preset),
      -- The head run of each key in the ledger replays to its list.
      (∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i)) ∧
      -- An allocation of the new cohort exists, with the budgets of the flag.
      ∃ allocation : NewCohortAllocationWith gloas tail high ledger owned tokens,
        -- It extends the cuts `cohort`.
        allocation.toNewCohortCuts = cohort ∧
        -- The debit of a key is its slack, penalties and partials, and an increment if it falls.
        allocation.debit = (fun i => (effectiveAt x i - actualBalanceAt x i) +
          ((parts i).map (floorPenaltyDebit i)).sum +
          ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
          (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) ∧
        -- The partial debit of a key is the sum of its partial withdrawal debits.
        (∀ i, allocation.partialDebit i =
          ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) := by
  have support := supported
  obtain ⟨genesis, _parameters, _caps, aligned, flag, endpoint, guard, _, pq⟩ := supported
  obtain ⟨parts, reads, joint⟩ := cohort.ledger_budget_of_ceilingWith shared genesis electra gloas
    flag pq unique endpoint guard aligned unit others floor replayed
  obtain ⟨allocation, same, debit, partials⟩ := cohort.allocation_electra_of_replay shared tail
    support ledger unique electra twoSlots replayed penalties parts reads joint owned tokens
      selected
  exact ⟨parts, reads, allocation, same, debit, partials⟩
theorem NewCohortCuts.allocation_electra_of_ceiling
    -- On each supported branch, the penalty debits of unslashed active keys at `x` fit the window.
    (producer : PenaltyProducer (config := config) (checks := checks)
      (g := g) (x := x) (y := y))
    -- The branch runs from the genesis `g` to `x`, then on to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The branch is supported, so it ends before Gloas.
    (supported : Supported shared tail high)
    -- `ledger` is a round ledger of the tail, with the budgets read without Gloas.
    (ledger : RoundLedger tail high)
    -- `cohort` splits the new cohort into supported and departed keys, and marks boundary keys.
    (cohort : NewCohortCuts tail high ledger.toLedgerCuts)
    -- No two keys of the registry at `y` share a public key.
    (unique : PubkeysDistinct y.state)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The first ceiling `T_plus_0` holds at least one increment of effective balance.
    (unit : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0)
    -- A pre-Gloas run from `x` by epoch `high + 1` credits at most `Omega` beyond rewards and sync.
    (others : ∀ {u : ForkedBeaconState preset} (head : Run config checks x u),
      u.fork < .glamsterdam → (getCurrentEpoch u.state).toNat ≤ high + 1 → ∀ found,
        head.balanceEvents high = .ok found → (found.map otherCredit).sum ≤
          whistleblowerAllowance preset config (referenceCount x) (scheduledActivationCount x)
            (unassignedPreStake x) (fundingCarry x) (exitedSlashableCount x)
            (driftHorizon x high) (preElectraEpochs config x high))
    -- A pre-Gloas state from `x`, before the epoch of `y`, has active balance at least `T_minus`.
    (floor : ∀ {u : ForkedBeaconState preset}, Run config checks x u → u.fork < .glamsterdam →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
        getTotalActiveBalance u.state = .ok total →
        stakeFloorAt config x high
          ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤ total.toNat)
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `owned` assigns tokens to keys, and `tokens` gives a set of tokens to each public key.
    (owned : Ownership) (tokens : BLSPubkey → Finset TokenOrigin)
    -- Each boundary key holds endpoint tokens, one for each unit of effective balance it gained.
    (selected : ∀ i ∈ cohort.boundary, ∃ v, y.state.validators.data[i]? = some v ∧
      tokens v.pubkey ⊆ held owned i ∩ owned.endpoint ∧
      (tokens v.pubkey).card = effectiveAt y i - effectiveAt x i) :
    -- There are event lists `parts`, one for each key.
    ∃ parts : Nat → List (BalanceEvent preset),
      -- The head run of each key in the ledger replays to its list.
      (∀ i, (ledger.headRun i).balanceEvents high = .ok (parts i)) ∧
      -- An allocation of the new cohort exists, with the budgets read without Gloas.
      ∃ allocation : NewCohortAllocation tail high ledger owned tokens,
        -- It extends the cuts `cohort`.
        allocation.toNewCohortCuts = cohort ∧
        -- The debit of a key is its slack, penalties and partials, and an increment if it falls.
        allocation.debit = (fun i => (effectiveAt x i - actualBalanceAt x i) +
          ((parts i).map (floorPenaltyDebit i)).sum +
          ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum +
          (if i ∈ ledger.falling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) ∧
        -- The partial debit of a key is the sum of its partial withdrawal debits.
        (∀ i, allocation.partialDebit i =
          ((parts i).map (floorPartialDebit (UInt64.ofNat i))).sum) := by
  obtain ⟨parts, reads, allocation, same, debit, partials⟩ :=
    cohort.allocation_electra_of_ceilingWith shared tail supported.toWith ledger unique electra
      twoSlots unit (fun head flag _ => others head (flag rfl))
      (fun path _ flag => floor path (flag rfl)) replayed
      (producer shared tail high supported twoSlots events replayed) owned tokens selected
  exact ⟨parts, reads, allocation, same, debit, partials⟩
def ScheduledBoundaryProducer : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
  Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ j, (getCurrentEpoch x.state).toNat ≤ j → j ≤ horizonEnd x high →
  (getCurrentEpoch y.state).toNat = j →
  (∑ i ∈ Finset.range x.state.validators.data.size,
    if (x.state.validators.data[i]?).any (fun v =>
        isActiveValidator v (getCurrentEpoch x.state) && !v.slashed &&
        decide (v.exitEpoch.toNat = j)) then effectiveAt y i - 2 * effectiveAt x i else 0) ≤
      exitCohortGrowth x high
/-- The endpoint-epoch exits of a supported branch with the Gloas flag `gloas` fit the growth. -/
def ScheduledBoundaryProducerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
  SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ j, (getCurrentEpoch x.state).toNat ≤ j → j ≤ horizonEnd x high →
  (getCurrentEpoch y.state).toNat = j →
  (∑ i ∈ Finset.range x.state.validators.data.size,
    if (x.state.validators.data[i]?).any (fun v =>
        isActiveValidator v (getCurrentEpoch x.state) && !v.slashed &&
        decide (v.exitEpoch.toNat = j)) then effectiveAt y i - 2 * effectiveAt x i else 0) ≤
      exitCohortGrowth x high
def StateProducer : Prop := ∀ (shared : Run config checks g x) (tail : Run config checks x y)
  high, Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
    stateDrift x y ≤ drift (config := config) x high
/-- The drift of a supported branch is at most the a priori drift of its window.

The branch is supported with the Gloas flag `gloas`, and the drift is that of the flag. -/
def StateProducerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
    SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
    stateDrift x y ≤ driftWith (config := config) gloas x high
/-- The drift producer with the Gloas flag off gives the drift producer. -/
theorem StateProducerWith.toStateProducer
    (producer : StateProducerWith (config := config) (checks := checks) (g := g) (x := x)
      (y := y) false) :
    StateProducer (config := config) (checks := checks) (g := g) (x := x) (y := y) :=
  fun shared tail high supported => producer shared tail high supported.toWith
def DerivedProducer : Prop :=
  ∀ (_shared : Run config checks g x) (tail : Run config checks x y),
  Genesis (config := config) (checks := checks) g → Parameters preset → CapOrder preset →
  MaxEffectiveBalancesAligned preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  y.fork < .glamsterdam → ∀ high,
    (getCurrentEpoch x.state).toNat ≤ high + 1 → aprioriGuardAt config x high →
    derivedDrift high tail ≤ drift (config := config) x high
def CommonLedger : Prop := ∀ (shared : Run config checks g x) (tail : Run config checks x y)
  high, Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → ∀ cutoff,
    exitedBefore x cutoff ∩ recentKeys y.state = ∅ → cutoff ≤ high + 1 →
    stateDrift x y + 2 * commonSlashed x y (exitedBefore x cutoff) ≤ drift (config := config) x high
/-- The derived envelope of a branch is at most the a priori drift of its window.

It assumes that with the Gloas flag `gloas` off the branch ends before Gloas.

It assumes that from Gloas the registry at its end has at most `2^40` keys.

It assumes that the branch meets the PQ guard. -/
def DerivedProducerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y),
  Genesis (config := config) (checks := checks) g → Parameters preset → CapOrder preset →
  MaxEffectiveBalancesAligned preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  (gloas = false → y.fork < .glamsterdam) →
  (.glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40) → PqGuard shared tail → ∀ high,
    (getCurrentEpoch x.state).toNat ≤ high + 1 → aprioriGuardAtWith config gloas x high →
    derivedDrift high tail ≤ driftWith (config := config) gloas x high
/-- The common ledger of a supported branch, at every cutoff that its end does not reach.

The branch is supported with the Gloas flag `gloas`, and the drift is that of the flag. -/
def CommonLedgerWith (gloas : Bool) : Prop :=
  ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
    SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → ∀ cutoff,
    exitedBefore x cutoff ∩ recentKeys y.state = ∅ → cutoff ≤ high + 1 →
    stateDrift x y + 2 * commonSlashed x y (exitedBefore x cutoff) ≤
      driftWith (config := config) gloas x high
def ReducedIdentity (x y : ForkedBeaconState preset) (c : Finset BLSPubkey) : Prop :=
  c ⊆ unslashedKeys x.state → c ∩ recentKeys y.state = ∅ →
    reducedDrift x y c + 2 * (Models.stake (effectiveWeight x.state) c - commonSlashed x y c) =
      stateDrift x y
end RunContracts

/-- The keys that exit before both selected calls are absent from the keys those calls read.

Neither branch may cross into PQ, whose upgrade rewrites the key of every validator.

No two keys of the shared run may derive one legacy key at that upgrade. -/
def CachedAbsenceProducer : Prop := ∀ {g x a b : ForkedBeaconState preset}
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  Genesis (config := config) (checks := checks) g → Parameters preset →
  PqUncrossed x.fork a.fork → PqUncrossed x.fork b.fork → ¬ LegacyKeyCollision shared.legacyKeys →
  ∀ one two : EitherCall (shared.append left) (shared.append right),
  (getCurrentEpoch x.state).toNat < min one.targetEpoch two.targetEpoch →
  exitedBefore x (min one.targetEpoch two.targetEpoch) ∩ recentKeys one.state.state = ∅ ∧
    exitedBefore x (min one.targetEpoch two.targetEpoch) ∩ recentKeys two.state.state = ∅

/-- Two conflicting finalized checkpoints give accountable stake or hash evidence.

They transfer the reduced unslashed stake to accountable keys.

Or they yield hash evidence.

Both runs must end before PQ, whose upgrade rewrites the key of every validator. -/
def ReducedTransferProducer : Prop := ∀ {g x a b : ForkedBeaconState preset}
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  Parameters preset → Genesis (config := config) (checks := checks) g →
  a.fork < .pq → b.fork < .pq →
  EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat →
  EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat →
  a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch →
  Conflict (shared.append left) (shared.append right)
    a.state.finalizedCheckpoint b.state.finalizedCheckpoint →
  (∃ one two : EitherCall (shared.append left) (shared.append right),
    a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧
    one.targetEpoch ≤ b.state.finalizedCheckpoint.epoch.toNat ∧
    a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧
    two.targetEpoch ≤ b.state.finalizedCheckpoint.epoch.toNat ∧
    let c := exitedBefore x (min one.targetEpoch two.targetEpoch)
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state \ c) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right \ c) +
        reducedDrift x one.state c + reducedDrift x two.state c) ∨
    HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)

/-- The sync debits of one epoch fit the part of `lambda_t` that the rewards pass leaves free.

The sync debits, times `28`, are at most the issuance envelope `BRF * (sqrt T + 2)`.

With `sqrt T * sqrt L <= W` and `L <= W`, that is at most `72 * BRF * W / (64 * sqrt L)`.

The rewards pass takes `40 / 64` of `BRF * W / sqrt L`, and `40 + 72 = 112 = 64 * 7 / 4`.

The 40 is the source and target weights, 14 and 26 of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem sync_le_penaltySlack {sync total lower weight : Nat}
    (syncLe : sync * 28 ≤ preset.epochIssuanceBeforeAltair total)
    (roots : total.sqrt * lower.sqrt ≤ weight) (small : lower ≤ weight) (positive : 0 < lower) :
    sync ≤ 72 * preset.BASE_REWARD_FACTOR.toNat * weight / (64 * lower.sqrt) := by
  have rootPositive : 0 < lower.sqrt := Nat.sqrt_pos.mpr positive
  have rootSmall : lower.sqrt ≤ weight := (Nat.sqrt_le_self lower).trans small
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) rootPositive)]
  unfold Preset.epochIssuanceBeforeAltair at syncLe
  generalize preset.BASE_REWARD_FACTOR.toNat = factor at *
  generalize total.sqrt = q at *
  generalize lower.sqrt = s at *
  -- Seven times the product is at most `48 * factor * weight`, well below `7 * 72`.
  have scaled : sync * (64 * s) * 7 ≤ 72 * factor * weight * 7 :=
    calc sync * (64 * s) * 7 = 16 * s * (sync * 28) := by ring
      _ ≤ 16 * s * (factor * (q + 2)) := Nat.mul_le_mul_left _ syncLe
      _ = 16 * factor * (q * s) + 32 * factor * s := by ring
      _ ≤ 16 * factor * weight + 32 * factor * weight :=
          Nat.add_le_add (Nat.mul_le_mul_left _ roots) (Nat.mul_le_mul_left _ rootSmall)
      _ = 48 * (factor * weight) := by ring
      _ ≤ 504 * (factor * weight) := Nat.mul_le_mul_right _ (by decide)
      _ = 72 * factor * weight * 7 := by ring
  exact Nat.le_of_mul_le_mul_right scaled (by decide)

/-- The first part of `lambda_t` holds `40 / 64` of the pass and `72 / 64` of the sync debits.

The 40 is the source and target weights, 14 and 26 of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
private theorem penaltyParts_le {first sync factor weight root : Nat}
    (firstLe : first ≤ 40 * factor * weight / (64 * root))
    (syncLe : sync ≤ 72 * factor * weight / (64 * root)) :
    first + sync ≤ (3 + BASE_REWARDS_PER_EPOCH.toNat) * factor * weight /
      (BASE_REWARDS_PER_EPOCH.toNat * root) := by
  have joined := (Nat.add_le_add firstLe syncLe).trans
    (Nat.div_add_div_le_add_div (x := 40 * factor * weight) (y := 72 * factor * weight)
      (z := 64 * root))
  change first + sync ≤ 7 * factor * weight / (4 * root)
  have same : 40 * factor * weight + 72 * factor * weight = 16 * (7 * factor * weight) := by ring
  rw [same, show 64 * root = 16 * (4 * root) by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 16)] at joined
  exact joined

/-- The penalties of one rewards pass and the sync debits of its epoch fit `lambda_t`. -/
theorem epoch_penalty_envelopeWith
    -- The flag `gloas` selects the ceiling and the floor with or without Gloas.
    {gloas : Bool}
    {fork : Fork} {state : BeaconState preset fork} {total : Gwei} {x : ForkedBeaconState preset}
    {high t : Nat}
    -- The fork of `state` is Altair or later.
    (altair : .altair ≤ fork)
    -- Each position of the registry of `state` fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    {rewarded : BalanceReplay preset fork}
    -- The rewards pass, replayed from `state` after the update of the scores, gives `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    -- The total active balance of `state` is `total`, and `S` is a set of keys.
    (active : getTotalActiveBalance state = .ok total) (S : Finset Nat)
    -- Each key of `S` is in the registry of `state`.
    (inside : ∀ j ∈ S, j < state.validators.data.size)
    -- Each score of `S` is at most `sigma + bias * (t + 1)`.
    (scores : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores altair).data[j]? = some score →
        score.toNat ≤ startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    -- The eligible stake of `S` is at most `W_t`, the ceiling `T_plus_t` plus `Y`.
    (weight : (∑ j ∈ S, eligibleWeight state j) ≤
      stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
    -- The total active balance `T` is at least the floor `T_minus_t`.
    (floor : stakeFloorAtWith config gloas x high t ≤ total.toNat)
    -- It is at most `W_t`.
    (totalLe : total.toNat ≤ stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is positive.
    (positive : 0 < stakeFloorAtWith config gloas x high t)
    -- The score bias times the least inactivity penalty quotient is positive.
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    -- The sync debits of the epoch, times `28`, are at most the issuance envelope of `T`.
    {sync : Nat} (syncLe : sync * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat) :
    -- The pass penalties on `S`, plus `sync`, are at most `lambda_t` of `W_t` and `T_minus_t`.
    (∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum) + sync ≤
      epochPenalty preset config (startInactivityScore config x)
        (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
        (stakeFloorAtWith config gloas x high t) t := by
  have bound := passPenalties_le altair indexable replayed active S inside scores
  generalize stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x = cap at *
  generalize stakeFloorAtWith config gloas x high t = lower at *
  have rootPositive : 0 < lower.sqrt := Nat.sqrt_pos.mpr positive
  have roots := Nat.sqrt_le_sqrt floor
  have quotient : inactivityPenaltyDivisor preset config ≤ config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
    unfold inactivityPenaltyDivisor
    apply Nat.mul_le_mul_left
    simp only [parameters]
    split_ifs <;> omega
  -- `sqrt T * sqrt L <= T <= W` and `L <= T <= W` place the sync debits in the free part.
  have product : total.toNat.sqrt * lower.sqrt ≤ cap :=
    (Nat.mul_le_mul_left _ roots).trans ((Nat.sqrt_le _).trans totalLe)
  have syncFree := sync_le_penaltySlack syncLe product (floor.trans totalLe) positive
  -- The pass takes `40 / 64` of the base rewards of its eligible stake, at `sqrt L <= sqrt T`.
  --
  -- The 40 is the source and target weights, 14 and 26 of 64.
  --
  -- The Altair beacon chain specification sets them, §Constants, Incentivization weights.
  have firstLe : (TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat) *
      preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
        (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) ≤
      40 * preset.BASE_REWARD_FACTOR.toNat * cap / (64 * lower.sqrt) := by
    change 40 * preset.BASE_REWARD_FACTOR.toNat * _ / (64 * _) ≤ _
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ weight)).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_left 64 roots) (Nat.mul_pos (by decide) rootPositive))
  have leakLe : (∑ j ∈ S, eligibleWeight state j) *
      (startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1)) /
        (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) ≤
      cap * (startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1)) /
        inactivityPenaltyDivisor preset config :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ weight)).trans
      (Nat.div_le_div_left quotient divisor)
  have parts := penaltyParts_le firstLe syncFree
  unfold epochPenalty
  omega

/-- The penalties of one rewards pass and the sync debits of its epoch fit `lambda_t`. -/
theorem epoch_penalty_envelope
    {fork : Fork} {state : BeaconState preset fork} {total : Gwei} {x : ForkedBeaconState preset}
    {high t : Nat}
    -- The fork of `state` is Altair or later.
    (altair : .altair ≤ fork)
    -- Each position of the registry of `state` fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    {rewarded : BalanceReplay preset fork}
    -- The rewards pass, replayed from `state` after the update of the scores, gives `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    -- The total active balance of `state` is `total`, and `S` is a set of keys.
    (active : getTotalActiveBalance state = .ok total) (S : Finset Nat)
    -- Each key of `S` is in the registry of `state`.
    (inside : ∀ j ∈ S, j < state.validators.data.size)
    -- Each score of `S` is at most `sigma + bias * (t + 1)`.
    (scores : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores altair).data[j]? = some score →
        score.toNat ≤ startInactivityScore config x + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    -- The eligible stake of `S` is at most `W_t`, the ceiling `T_plus_t` plus `Y`.
    (weight : (∑ j ∈ S, eligibleWeight state j) ≤
      stakeCeilingAt config x high t + slashedUnwithdrawnStake x)
    -- The total active balance `T` is at least the floor `T_minus_t`.
    (floor : stakeFloorAt config x high t ≤ total.toNat)
    -- It is at most `W_t`.
    (totalLe : total.toNat ≤ stakeCeilingAt config x high t + slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is positive.
    (positive : 0 < stakeFloorAt config x high t)
    -- The score bias times the least inactivity penalty quotient is positive.
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    -- The sync debits of the epoch, times `28`, are at most the issuance envelope of `T`.
    {sync : Nat} (syncLe : sync * 28 ≤ preset.epochIssuanceBeforeAltair total.toNat) :
    -- The pass penalties on `S`, plus `sync`, are at most `lambda_t` of `W_t` and `T_minus_t`.
    (∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum) + sync ≤
      epochPenalty preset config (startInactivityScore config x)
        (stakeCeilingAt config x high t + slashedUnwithdrawnStake x) (stakeFloorAt config x high t)
            t :=
  epoch_penalty_envelopeWith altair indexable replayed active S inside scores weight floor totalLe
    positive divisor syncLe

/-- The sync debits of an epoch with no rewards pass fit `lambda_t` alone, with or without Gloas. -/
theorem sync_penalty_envelopeWith {gloas : Bool} {x : ForkedBeaconState preset}
    {high t total sync : Nat}
    -- The sync debits `sync`, times `28`, are at most the issuance envelope of `total`.
    (syncLe : sync * 28 ≤ preset.epochIssuanceBeforeAltair total)
    -- The total active balance `total` is at most `W_t`, the ceiling `T_plus_t` plus `Y`.
    (totalLe : total ≤ stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is at most `W_t` too.
    (lowerLe : stakeFloorAtWith config gloas x high t ≤ stakeCeilingAtWith config gloas x high t +
          slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is positive.
    (positive : 0 < stakeFloorAtWith config gloas x high t) :
    -- The sync debits are at most `lambda_t` over the stake `W_t`, at the floor `T_minus_t`.
    sync ≤ epochPenalty preset config (startInactivityScore config x)
      (stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x)
      (stakeFloorAtWith config gloas x high t) t := by
  generalize stakeCeilingAtWith config gloas x high t + slashedUnwithdrawnStake x = cap at *
  generalize stakeFloorAtWith config gloas x high t = lower at *
  -- No lower bound of `total` is needed.
  --
  -- `sqrt total * sqrt lower` is at most the larger of `total` and `lower`, so at most `cap`.
  have product : total.sqrt * lower.sqrt ≤ cap := by
    rcases Nat.le_total total lower with low | low
    · exact (Nat.mul_le_mul_right _ (Nat.sqrt_le_sqrt low)).trans ((Nat.sqrt_le _).trans lowerLe)
    · exact (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt low)).trans ((Nat.sqrt_le _).trans totalLe)
  have parts := penaltyParts_le (first := 0) (Nat.zero_le _)
    (sync_le_penaltySlack syncLe product lowerLe positive)
  rw [Nat.zero_add] at parts
  unfold epochPenalty
  exact parts.trans (Nat.le_add_right _ _)


/-- The sync debits of an epoch with no rewards pass fit `lambda_t` alone. -/
theorem sync_penalty_envelope {x : ForkedBeaconState preset} {high t total sync : Nat}
    -- The sync debits `sync`, times `28`, are at most the issuance envelope of `total`.
    (syncLe : sync * 28 ≤ preset.epochIssuanceBeforeAltair total)
    -- The total active balance `total` is at most `W_t`, the ceiling `T_plus_t` plus `Y`.
    (totalLe : total ≤ stakeCeilingAt config x high t + slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is at most `W_t` too.
    (lowerLe : stakeFloorAt config x high t ≤ stakeCeilingAt config x high t +
          slashedUnwithdrawnStake x)
    -- The floor `T_minus_t` is positive.
    (positive : 0 < stakeFloorAt config x high t) :
    -- The sync debits are at most `lambda_t` over the stake `W_t`, at the floor `T_minus_t`.
    sync ≤ epochPenalty preset config (startInactivityScore config x)
      (stakeCeilingAt config x high t + slashedUnwithdrawnStake x) (stakeFloorAt config x high t)
          t :=
  sync_penalty_envelopeWith syncLe totalLe lowerLe positive
end

end EthLib.Consensus.DirectSafety.Apriori.Internal
