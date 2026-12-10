module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: exit-queue ceiling across one epoch from PQ

From PQ a new legacy validator added by a pending deposit exits at the current epoch.

Since the current epoch is below the ceiling, the Electra exit-queue ceiling still holds from PQ.

Source: [EIP-8530][eip-8530].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.EpochStage EthLib.Consensus.EpochTrace

variable {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}

/-- From PQ, a pending deposit keeps the slot and only sets exit epochs at the current epoch. -/
private theorem applyPendingDeposit_exits_pq {config : Config} {checks : SignatureChecks}
    {deposit : PendingDeposit} {s t : BeaconState preset fork}
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    t.slot = s.slot ∧ ∀ validator ∈ t.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (∃ old ∈ s.validators.data, old.exitEpoch = validator.exitEpoch) ∨
        validator.exitEpoch = getCurrentEpoch s := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩
  · refine ⟨addValidatorToRegistry_slot added, fun validator member set => ?_⟩
    rw [addValidatorToRegistry_validators_eq_push added, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · -- The extras give the current epoch, or no exit at all.
      refine .inr ?_
      show (depositExtras config s deposit).exitEpoch = _
      unfold depositExtras at set ⊢
      by_cases pq : Fork.pq ≤ fork
      · rw [ite_eq_left pq] at set ⊢
        by_cases legacy : isLegacyPubkey deposit.pubkey.bytes = true ∧
            (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
        · rw [dite_eq_left_of_eq_true (eq_true legacy)]
        · rw [dite_eq_right_of_eq_false (eq_false legacy)] at set
          exact absurd rfl set
      · rw [ite_eq_right pq] at set
        exact absurd rfl set

/-- An update of one effective balance keeps every exit epoch. -/
private theorem updateEffectiveBalance_exits {index : Nat} {s t : BeaconState preset fork}
    (computed : updateEffectiveBalance s index = .ok t) :
    ∀ validator ∈ t.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ old ∈ s.validators.data, old.exitEpoch = validator.exitEpoch := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨old, found, _, _, _, _, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : s.validators.data[index] = old := by
    simpa [getValidatorAt, inside] using found
  intro validator member _
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with kept | rfl
  · exact ⟨validator, kept, rfl⟩
  · exact ⟨old, read ▸ Array.getElem_mem inside, rfl⟩

/-- From PQ, one epoch keeps a ceiling on the exit queue, raised by the cost owed.

This extends `processEpoch_exits_of_electra` from Electra–Heze to PQ under the same hypotheses. -/
theorem processEpoch_exits_of_pq {config : Config} {checks : SignatureChecks}
    (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    {ceiling : Nat}
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (bounded : ExitsAtMost (Nat.le_trans (by decide) pq) ceiling state)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state < 2 ^ 64) :
    ExitsAtMost (Nat.le_trans (by decide) pq) (ceiling + exitCost preset state) after ∧
      (after.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤
        max (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat
          (exitChurnCeiling config state) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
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
      exact ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member⟩, edge.slot_eq, queue.1,
        queue.2⟩
  -- The pending deposits after the registry updates succeed, so the churn quotient is nonzero.
  have quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
    simp only [List.cons_append, List.nil_append] at tail
    obtain _ | ⟨_, rest⟩ := tail
    obtain _ | ⟨_, rest⟩ := rest
    obtain _ | ⟨deposits, -⟩ := rest
    simp only [action, electra, ↓reduceDIte] at deposits
    obtain ⟨_, _, _, _, _, _, churnOk, -⟩ := processPendingDeposits_pass deposits
    exact churnQuotient_ne_zero_of_depositChurnLimit churnOk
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
  -- The registry updates move the exit queue by at most the cost owed.
  obtain ⟨registered, registeredOk, queued, exits, carried', -⟩ :=
    processRegistryUpdates_total_of_electra (config := config) before electra quotient
      (by unfold BeaconState.RegistryWithinLimit; rw [validators]; exact within)
      (by rw [sumSame]; exact summed) increment minimum maximum ceiling
      (by rw [epochSame]; exact first) (by rw [epoch]; exact bounded.1)
      (by rw [validators]; exact bounded.2) (by rw [costSame]; exact room)
      (by rw [churnSame, carry]; exact carried)
  obtain rfl : registered = _ :=
    Except.ok.inj (registeredOk.symm.trans registryOk)
  rw [costSame] at queued exits
  rw [churnSame, carry] at carried'
  have registeredSlot : registered.slot = before.slot :=
    EpochStage.Edge.slot_eq (stage := .registry) (config := config) (checks := checks) registryOk
  -- The steps after the registry updates keep the exit queue and the slot.
  --
  -- Each exit epoch they set was set before, or is the current epoch.
  have kept := tail.transport
    (fun (s t : BeaconState preset fork) =>
      t.earliestExitEpoch = s.earliestExitEpoch ∧
        t.exitBalanceToConsume = s.exitBalanceToConsume ∧ t.slot = s.slot ∧
        ∀ validator ∈ t.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
          (∃ old ∈ s.validators.data, old.exitEpoch = validator.exitEpoch) ∨
            validator.exitEpoch = getCurrentEpoch s)
    (fun s => ⟨rfl, rfl, rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩)
    (fun {a b c} one two => by
      refine ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
        fun validator member set => ?_⟩
      have sameEpoch : getCurrentEpoch b = getCurrentEpoch a := by
        simp only [getCurrentEpoch, one.2.2.1]
      rcases two.2.2.2 validator member set with ⟨middle, middleMember, same⟩ | current
      · rcases one.2.2.2 middle middleMember (same ▸ set) with ⟨old, oldMember, same'⟩ | current
        · exact .inl ⟨old, oldMember, same'.trans same⟩
        · exact .inr (same ▸ current)
      · exact .inr (current.trans sameEpoch))
    fun stage member s t ok => by
      have edge := action_cases.mp ok
      have other : stage ≠ .registry := by
        rintro rfl
        simp [middleStages, tailStages] at member
      obtain ⟨queueEpoch, queueCarry⟩ := edge.exitQueue other
      refine ⟨queueEpoch, queueCarry, edge.slot_eq, ?_⟩
      by_cases plain : stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances
      · rw [edge.validators_eq ⟨other, plain⟩]
        exact fun validator member _ => .inl ⟨validator, member, rfl⟩
      cases stage
      case pendingDeposits =>
        simp only [Edge, electra, ↓reduceDIte] at edge
        obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
        exact (foldlM_ok_rel (g := applyPendingDeposit config checks)
          (fun (s t : BeaconState preset fork) => t.slot = s.slot ∧
            ∀ validator ∈ t.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
              (∃ old ∈ s.validators.data, old.exitEpoch = validator.exitEpoch) ∨
                validator.exitEpoch = getCurrentEpoch s)
          (fun s => ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩)
          (fun {a b c} one two => by
            refine ⟨two.1.trans one.1, fun validator member set => ?_⟩
            have sameEpoch : getCurrentEpoch b = getCurrentEpoch a := by
              simp only [getCurrentEpoch, one.1]
            rcases two.2 validator member set with ⟨middle, middleMember, same⟩ | current
            · rcases one.2 middle middleMember (same ▸ set) with
                ⟨old, oldMember, same'⟩ | current
              · exact .inl ⟨old, oldMember, same'.trans same⟩
              · exact .inr (same ▸ current)
            · exact .inr (current.trans sameEpoch))
          (fun _ _ _ step => applyPendingDeposit_exits_pq step) run.applies).2
      case effectiveBalances =>
        simp only [Edge] at edge
        exact processEffectiveBalanceUpdates_induction
          (fun t => ∀ validator ∈ t.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
            (∃ old ∈ s.validators.data, old.exitEpoch = validator.exitEpoch) ∨
              validator.exitEpoch = getCurrentEpoch s)
          (fun _ _ _ prior step validator member set => by
            obtain ⟨middle, middleMember, same⟩ := updateEffectiveBalance_exits step validator
              member set
            rcases prior middle middleMember (same ▸ set) with ⟨old, oldMember, same'⟩ | current
            · exact .inl ⟨old, oldMember, same'.trans same⟩
            · exact .inr (same ▸ current))
          (fun validator member _ => .inl ⟨validator, member, rfl⟩) edge
      all_goals exact absurd ⟨nofun, nofun⟩ plain
  -- The current epoch is below the ceiling.
  have currentBelow : (getCurrentEpoch state).toNat ≤ ceiling + exitCost preset state := by
    omega
  have currentNext : getCurrentEpoch registered = getCurrentEpoch state := by
    simp only [getCurrentEpoch, registeredSlot, slot]
  refine ⟨⟨by rw [kept.1]; omega, fun validator member set => ?_⟩, by rw [kept.2.1]; exact carried'⟩
  rcases kept.2.2.2 validator member set with ⟨old, oldMember, same⟩ | current
  · have := exits old oldMember (same ▸ set)
    rw [← same]
    omega
  · rw [current, currentNext]
    exact currentBelow

end EthLib.Consensus
