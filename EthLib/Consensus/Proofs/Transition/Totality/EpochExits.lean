module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: the exit queue after one epoch

One epoch carries a ceiling on the exit queue into the next, both before and from Electra.

From Electra the ceiling rises by the cost owed by the exits not yet started.

Before Electra it rises by at most the registry size.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- The end of the exit queue, and each exit epoch that is set, are at most a bound. -/
def ExitsAtMost (electra : .pectra ≤ fork) (bound : Nat) (state : BeaconState preset fork) :
    Prop :=
  (state.earliestExitEpoch electra).toNat ≤ bound ∧
    ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ bound

/-- A larger bound holds whenever a smaller one does. -/
theorem ExitsAtMost.mono {electra : .pectra ≤ fork} {low high : Nat}
    (bounded : ExitsAtMost electra low state) (le : low ≤ high) :
    ExitsAtMost electra high state :=
  ⟨Nat.le_trans bounded.1 le, fun validator member set =>
    Nat.le_trans (bounded.2 validator member set) le⟩

/-- The cost owed by the exits not yet started is at most a sum.

That sum is the effective balances in increments, plus the registry size. -/
theorem exitCost_le (state : BeaconState preset fork) :
    exitCost preset state ≤
      effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        state.validators.data.size := by
  unfold exitCost effectiveBalanceSum
  refine Nat.le_trans Base.sum_map_filter_le ?_
  rw [List.sum_map_add, ← Array.length_toList]
  simp only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one]
  refine Nat.add_le_add_right ?_ _
  exact sum_map_div_le (fun v : Validator => v.effectiveBalance.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat _

private abbrev ConsolidationKept (s t : BeaconState preset fork) : Prop :=
  t.earliestConsolidationEpoch = s.earliestConsolidationEpoch

private theorem consolidationKept_setValidatorAt {s t : BeaconState preset fork} {index : Nat}
    {v : Validator} (ok : s.setValidatorAt index v = .ok t) : ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem consolidationKept_setBalance {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} (ok : s.setBalance index balance = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  rfl

private theorem consolidationKept_exitEpochAndUpdateChurnAtFork {config : Config}
    {s t : BeaconState preset fork}
    {amount : Gwei} {epoch : Epoch}
      (ok : exitEpochAndUpdateChurnAtFork config s amount = .ok (t, epoch)) :
    ConsolidationKept s t := by
  unfold exitEpochAndUpdateChurnAtFork at ok
  split at ok
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, _, rfl, _⟩ := ok
    rfl

private theorem consolidationKept_exit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  · exact ((consolidationKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])).trans
      (consolidationKept_exitEpochAndUpdateChurnAtFork queue) :)

private theorem consolidationKept_addValidator {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry s pubkey credentials amount extras = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- Every write that an epoch step makes keeps the end of the consolidation queue. -/
private theorem consolidationLaws : EpochFrameLaws (fork := fork) (preset := preset)
    ConsolidationKept where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := consolidationKept_setValidatorAt set
  increaseBalance ok := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    exact consolidationKept_setBalance set
  decreaseBalance ok := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    exact consolidationKept_setBalance set
  initiateValidatorExit := consolidationKept_exit
  addValidatorToRegistry added _ := consolidationKept_addValidator added
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl

/-- No step of an epoch moves the end of the consolidation queue. -/
theorem processEpoch_earliestConsolidationEpoch {config : Config} {checks : SignatureChecks}
    (computed : processEpoch config checks state = .ok after) :
    after.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
  refine (processEpoch_trace computed).transport ConsolidationKept (fun _ => rfl)
    (fun one two => two.trans one) fun stage _ _ _ ok => ?_
  by_cases ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧ stage ≠ .participation ∧
      stage ≠ .pendingDeposits
  · exact consolidationLaws.toEpochStepLaws.epochEdge ordinary ok
  have edge := action_cases.mp ok
  cases stage <;> simp only [Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · have rest := weighJustificationAndFinalization_frame weighed
      rw [← rest]
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · exact edge ▸ rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := _) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.earliestConsolidationEpoch) restored
  case pendingDeposits =>
    split at edge
    · exact consolidationLaws.processPendingDeposits edge
    · exact edge ▸ rfl
  all_goals exact absurd ⟨nofun, nofun, nofun, nofun⟩ ordinary

/-- A later state keeps the slot, and each exit epoch that it sets is one set before.

From PQ a legacy deposit sets the current epoch as the exit epoch, which is also allowed. -/
private def ExitEpochsKept (state after : BeaconState preset fork) : Prop :=
  after.slot = state.slot ∧
    ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (∃ old ∈ state.validators.data, old.exitEpoch = validator.exitEpoch) ∨
        validator.exitEpoch = getCurrentEpoch state

private theorem ExitEpochsKept.refl (state : BeaconState preset fork) :
    ExitEpochsKept state state :=
  ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩

private theorem ExitEpochsKept.trans {first second third : BeaconState preset fork}
    (one : ExitEpochsKept first second) (two : ExitEpochsKept second third) :
    ExitEpochsKept first third := by
  -- The three states share the slot, so they share the current epoch.
  have epoch : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, one.1]
  refine ⟨two.1.trans one.1, fun validator member set => ?_⟩
  rcases two.2 validator member set with ⟨middle, middleMember, same⟩ | current
  · rcases one.2 middle middleMember (same ▸ set) with ⟨old, oldMember, same'⟩ | current
    · exact .inl ⟨old, oldMember, same'.trans same⟩
    · exact .inr (same ▸ current)
  · exact .inr (current.trans epoch)

/-- A later state keeps the exit queue, and each exit epoch that it sets is one set before. -/
private def ExitsKept (state after : BeaconState preset fork) : Prop :=
  after.earliestExitEpoch = state.earliestExitEpoch ∧
    after.exitBalanceToConsume = state.exitBalanceToConsume ∧ ExitEpochsKept state after

private theorem ExitsKept.refl (state : BeaconState preset fork) : ExitsKept state state :=
  ⟨rfl, rfl, .refl state⟩

private theorem ExitsKept.trans {first second third : BeaconState preset fork}
    (one : ExitsKept first second) (two : ExitsKept second third) : ExitsKept first third :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, one.2.2.trans two.2.2⟩

/-- A ceiling on the exit queue carries over to a later state that keeps the relation.

The ceiling must be at least the current epoch. -/
private theorem ExitsAtMost.of_kept {electra : .pectra ≤ fork} {bound : Nat}
    (kept : ExitsKept state after) (bounded : ExitsAtMost electra bound state)
    (current : (getCurrentEpoch state).toNat ≤ bound) :
    ExitsAtMost electra bound after := by
  refine ⟨by rw [kept.1]; exact bounded.1, fun validator member set => ?_⟩
  rcases kept.2.2.2 validator member set with ⟨old, oldMember, same⟩ | same
  · rw [← same] at set ⊢
    exact bounded.2 old oldMember set
  · rw [same]
    exact current

/-- A validator that a pending deposit adds has no exit epoch, or exits at the current epoch.

The second case is a legacy deposit from PQ. -/
private theorem ExitEpochsKept.of_applyPendingDeposit {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitEpochsKept state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩
  · refine ⟨addValidatorToRegistry_slot added, fun validator member set => ?_⟩
    rw [addValidatorToRegistry_validators_eq_push added, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · rcases depositExtras_cases (config := config) (state := state) deposit with
        ⟨far, -⟩ | ⟨-, -, current, -⟩
      · exact absurd far set
      · exact .inr current

/-- An update of one effective balance keeps every exit epoch. -/
private theorem ExitEpochsKept.of_updateEffectiveBalance {index : Nat}
    (computed : updateEffectiveBalance state index = .ok after) : ExitEpochsKept state after := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨old, found, _, _, _, _, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : state.validators.data[index] = old := by
    simpa [getValidatorAt, inside] using found
  refine ⟨rfl, fun validator member _ => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with kept | rfl
  · exact .inl ⟨validator, kept, rfl⟩
  · exact .inl ⟨old, read ▸ Array.getElem_mem inside, rfl⟩

/-- Every epoch stage other than the registry updates keeps the exit queue.

Each exit epoch it sets was set before, or is the current epoch. -/
private theorem ExitsKept.of_edge {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t) (other : stage ≠ .registry) : ExitsKept s t := by
  obtain ⟨epoch, carry⟩ := edge.exitQueue other
  refine ⟨epoch, carry, ?_⟩
  by_cases plain : stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances
  · refine ⟨edge.slot_eq, fun validator member _ => .inl ⟨validator, ?_, rfl⟩⟩
    rwa [edge.validators_eq ⟨other, plain⟩] at member
  cases stage
  case pendingDeposits =>
    simp only [Edge] at edge
    split at edge
    · obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
      have kept := foldlM_ok_rel (g := applyPendingDeposit config checks) ExitEpochsKept
        ExitEpochsKept.refl ExitEpochsKept.trans
        (fun _ _ _ step => .of_applyPendingDeposit step) run.applies
      exact kept
    · subst edge
      exact .refl _
  case effectiveBalances =>
    simp only [Edge] at edge
    exact processEffectiveBalanceUpdates_induction (ExitEpochsKept s)
      (fun _ _ _ prior step => prior.trans (.of_updateEffectiveBalance step)) (.refl s) edge
  all_goals exact absurd ⟨nofun, nofun⟩ plain

/-- From Electra, one epoch keeps a ceiling on the exit queue, raised by the cost owed. -/
theorem processEpoch_exits_of_electra
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The effective balances sum to below 2^64.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn of activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- A ceiling on the exit queue.
    {ceiling : Nat}
    -- The ceiling is at least the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- The end of the exit queue and each exit epoch that is set are at most the ceiling.
    (bounded : ExitsAtMost electra ceiling state)
    -- The ceiling plus the cost of unstarted exits and the withdrawal delay is below `2^64 - 1`.
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    -- The churn carried for exits plus three churn bounds is below `2^64`.
    (carried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64) :
    -- The queue end and each set exit epoch are at most the ceiling plus the unstarted exit cost.
    ExitsAtMost electra (ceiling + exitCost preset state) after ∧
      -- The churn carried for exits is at most the larger of the one before and one churn bound.
      (after.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) := by
  obtain ⟨before, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the validators, the slot and the exit queue.
  obtain ⟨validators, slot, epoch, carry⟩ := head.transport
    (fun (first second : BeaconState preset fork) =>
      second.validators = first.validators ∧ second.slot = first.slot ∧
        second.earliestExitEpoch = first.earliestExitEpoch ∧
        second.exitBalanceToConsume = first.exitBalanceToConsume)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.trans one.2.2.2⟩)
    fun stage member _ _ ok => by
      have edge := action_cases.mp ok
      have queue := edge.exitQueue (by rintro rfl; simp at member)
      refine ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member⟩, ?_, queue.1, queue.2⟩
      by_cases rewards : stage = .rewards
      · subst rewards
        rw [processRewardsAndPenalties_frame edge]
      · exact (edge.records ⟨rewards, by rintro rfl; simp at member,
          by rintro rfl; simp at member, by rintro rfl; simp at member,
          by rintro rfl; simp at member, by rintro rfl; simp at member⟩).2.2.2.2
  -- The pending deposits after the registry updates succeed.
  --
  -- So the churn quotient of deposits, which is that of exits, is not 0, and nor is the increment.
  obtain ⟨quotient, increment⟩ : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
    simp only [List.cons_append, List.nil_append] at tail
    obtain _ | ⟨_, rest⟩ := tail
    obtain _ | ⟨_, rest⟩ := rest
    obtain _ | ⟨deposits, -⟩ := rest
    simp only [action, electra, ↓reduceDIte] at deposits
    obtain ⟨_, _, _, _, _, _, churnOk, -⟩ := processPendingDeposits_pass deposits
    exact ⟨churnQuotient_ne_zero_of_depositChurnLimitAtFork churnOk,
      increment_ne_zero_of_depositChurnLimitAtFork churnOk⟩
  have costSame : exitCost preset before = exitCost preset state := by
    unfold exitCost
    rw [validators]
  have sumSame : effectiveBalanceSum before = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators]
  have churnSame : exitChurnCeiling config before = exitChurnCeiling config state := by
    unfold exitChurnCeiling
    rw [sumSame]
  have epochSame : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- From Electra, the registry updates bound the queue end and each exit epoch.
  --
  -- The bound is a ceiling plus the cost owed.
  --
  -- That cost counts each validator that has not started to exit.
  --
  -- Each one owes its effective balance in increments, plus one.
  --
  -- The cost is at most the sum of the effective balances in increments, plus the registry size.
  --
  -- So the ceiling rises by at most that amount in each epoch.
  --
  -- The registry updates move the exit queue by at most the cost owed.
  --
  -- The bounds on the ceiling and the exit queue are those that the registry updates need.
  obtain ⟨registered, registeredOk, queued, exits, carried', -⟩ :=
    processRegistryUpdates_total_of_electra (config := config) before electra quotient
      (by unfold BeaconState.RegistryWithinLimit; rw [validators]; exact within)
      (by rw [sumSame]; exact summed) (UInt64.pos_iff_ne_zero.mpr increment) minimum maximum ceiling
      (by rw [epochSame]; exact first) (by rw [epoch]; exact bounded.1)
      (by rw [validators]; exact bounded.2) (by rw [costSame]; exact room)
      (by rw [churnSame, carry]; exact carried)
  obtain rfl : registered = _ :=
    Except.ok.inj (registeredOk.symm.trans registryOk)
  rw [costSame] at queued exits
  rw [churnSame, carry] at carried'
  have middle : ExitsAtMost electra (ceiling + exitCost preset state) registered :=
    ⟨by omega, fun validator member set => by have := exits validator member set; omega⟩
  -- The steps after the registry updates keep the exit queue.
  --
  -- Each exit epoch they set was set before, or is the current epoch.
  --
  -- A deposit raises only the cost owed; from PQ a legacy deposit also exits at the current epoch.
  have kept := tail.transport ExitsKept ExitsKept.refl (fun one two => one.trans two)
    fun stage member _ _ ok =>
      ExitsKept.of_edge (action_cases.mp ok)
          (by rintro rfl; simp [middleStages, tailStages] at member)
  -- From PQ a legacy deposit exits at the current epoch, which is below the ceiling.
  have current : (getCurrentEpoch registered).toNat ≤ ceiling + exitCost preset state := by
    have same : getCurrentEpoch registered = getCurrentEpoch state := by
      rw [← epochSame]
      simp only [getCurrentEpoch, (frame_processRegistryUpdates registryOk).slot]
    rw [same]
    omega
  refine ⟨middle.of_kept kept current, ?_⟩
  rw [kept.2.1]
  exact carried'

/-- Before Electra, one epoch keeps a ceiling on the exit epochs, raised by the registry size. -/
theorem processEpoch_exits_of_lt_electra
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- A ceiling on the exit epochs.
    {ceiling : Nat}
    -- The ceiling must be at least the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Each exit epoch that is set must be at most the ceiling.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- The ceiling plus the registry size and the withdrawal delay must stay below 2^64.
    --
    (room : ceiling + state.validators.data.size +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    -- Take a validator after the epoch whose exit epoch is set.
    ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      -- Its exit epoch is at most the ceiling plus the registry size before the epoch.
      validator.exitEpoch.toNat ≤ ceiling + state.validators.data.size := by
  obtain ⟨middle, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the validators and the slot.
  obtain ⟨validators, slot⟩ := head.transport
    (fun (first second : BeaconState preset fork) =>
      second.validators = first.validators ∧ second.slot = first.slot)
    (fun _ => ⟨rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    fun stage member _ _ ok => by
      have edge := action_cases.mp ok
      refine ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member⟩, ?_⟩
      by_cases rewards : stage = .rewards
      · subst rewards
        rw [processRewardsAndPenalties_frame edge]
      · exact (edge.records ⟨rewards, by rintro rfl; simp at member,
          by rintro rfl; simp at member, by rintro rfl; simp at member,
          by rintro rfl; simp at member, by rintro rfl; simp at member⟩).2.2.2.2
  have sizeSame : middle.validators.data.size = state.validators.data.size := by
    rw [validators]
  have epochSame : getCurrentEpoch middle = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- The registry updates succeed, so the churn quotient that they read is not 0.
  obtain ⟨_, _, _, _, churnOk, -⟩ := processRegistryUpdates_activationEpochs before registryOk
  -- They set each exit epoch to at most the ceiling plus the registry size.
  --
  -- The hypotheses are the bounds that the registry updates need.
  obtain ⟨registered, registeredOk, bounded⟩ :=
    processRegistryUpdates_total_of_lt_electra (config := config) middle before
      (getValidatorChurnLimit_ok_iff.mp churnOk).1 ceiling
      (by rw [epochSame]; exact first) (by rw [validators]; exact exits)
      (by rw [sizeSame]; exact room)
  obtain rfl : registered = _ :=
    Except.ok.inj (registeredOk.symm.trans registryOk)
  rw [sizeSame] at bounded
  -- The steps after the registry updates set no new exit epoch.
  --
  -- So the ceiling rises by at most the registry size.
  have kept := tail.transport ExitsKept ExitsKept.refl (fun one two => one.trans two)
    fun stage member _ _ ok =>
      ExitsKept.of_edge (action_cases.mp ok)
          (by rintro rfl; simp [middleStages, tailStages] at member)
  intro validator member set
  rcases kept.2.2.2 validator member set with ⟨old, oldMember, same⟩ | current
  · rw [← same] at set ⊢
    exact bounded old oldMember set
  · -- Only a legacy deposit from PQ sets the current epoch, but the bound holds for it anyway.
    have same : getCurrentEpoch registered = getCurrentEpoch state := by
      rw [← epochSame]
      simp only [getCurrentEpoch, (frame_processRegistryUpdates registryOk).slot]
    rw [current, same]
    omega

end EthLib.Consensus
