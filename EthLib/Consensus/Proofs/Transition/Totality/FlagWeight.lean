module

public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the weight of the flags within an epoch

From Altair, the weight of the flags bounds what a block pays its proposer for attestations.

This module bounds that weight by the active balances of the two recent epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The sum of the effective balances of the validators active at an epoch. -/
def activeBalanceAt (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  ((state.validators.data.toList.filter (isActiveValidator · epoch)).map
    (·.effectiveBalance.toNat)).sum

/-- The weight of the flags is within the active balances of the two recent epochs.

It always holds before Altair, and when the total active balance cannot be computed. -/
def FlagsWithinActive (state : BeaconState preset fork) : Prop :=
  -- From Altair, a block pays its proposer for the attestations it includes.
  --
  -- That reward is at most the rise of this weight, over 448.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  --
  -- Within an epoch the base reward per increment stays.
  --
  -- So these rises add up to at most the weight at the end of the epoch.
  --
  -- That base reward shrinks as the total active balance grows.
  --
  -- So the weight needs a bound by the active balances.
  --
  -- A bound by the effective balances of the registry is not enough.
  --
  -- The active balance of the previous epoch still needs its own bound by the run.
  --
  -- The base reward is that of one increment at the total active balance of the state.
  --
  -- Each epoch counts 54 times it, once per whole increment of its active balance.
  --
  -- Both epochs read the effective balances of the state, not those at that epoch.
  flagRewardWeight preset (blockPerIncrement preset state) state ≤
    (activeBalanceAt state (getPreviousEpoch state) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      activeBalanceAt state (getCurrentEpoch state) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
      blockPerIncrement preset state * 54

/-- From Altair, the weight of the flags is that of the previous plus that of the current epoch. -/
private theorem flagRewardWeight_eq
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- A base reward per increment, and a state.
    (perIncrement : Nat)
    (state : BeaconState preset fork) :
    -- The weight at that reward per increment is a sum over the two epochs.
    flagRewardWeight preset perIncrement state =
      -- The previous epoch weighs its flags by the base reward of each position.
      flagSumOf (fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement)
          state.validators.data.size (state.previousEpochParticipation altair) +
        -- The current epoch weighs its flags by the base reward of each position.
        flagSumOf (fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement)
          state.validators.data.size (state.currentEpochParticipation altair) := by
  unfold flagRewardWeight
  split
  · rfl
  · rename_i no
    exact absurd altair no

/-- No flag is set in a zero byte. -/
private theorem hasFlag_zero (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    hasFlag 0 flag.val.toUInt64 = false := by
  revert flag
  decide +kernel

/-- One epoch of participation weighs at most 54 times the given base reward per increment.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
private theorem weigh_le
    -- A base reward per increment, a state, the flags of one epoch and a mark per position.
    (perIncrement : Nat) (state : BeaconState preset fork)
    (participation : EpochParticipation preset fork) (marks : Array Bool)
    -- Each registered position with a flag set is marked.
    (marked : ∀ (j : Nat) (flags : ParticipationFlags), participation.data[j]? = some flags →
      flags ≠ 0 → j < state.validators.data.size → (marks[j]?).getD false = true) :
    -- The weight of the flags of that epoch, at the base reward of each position, is bounded.
    flagSumOf (fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement)
        state.validators.data.size participation ≤
      -- The bound is 54 times the reward, once per whole increment of the marked balances.
      sumMarked state.validators.data marks / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        perIncrement * 54 := by
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set n := state.validators.data.size
  let eff : Nat → Nat := fun j =>
    ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
  let mark : Nat → Nat → Nat := fun j x => if (marks[j]?).getD false then x else 0
  have term : ∀ j ∈ List.range n,
      ((participation.data[j]?).map (flagValue · (eff j / inc * perIncrement))).getD 0 ≤
        mark j (eff j / inc) * perIncrement * 54 := by
    intro j member
    have lt := List.mem_range.mp member
    cases found : participation.data[j]? with
    | none => simp
    | some flags =>
      by_cases zero : flags = 0
      · subst zero
        simp [flagValue, hasFlag_zero]
      · have yes := marked j flags found zero lt
        simp only [mark, yes, ite_true, Option.map_some, Option.getD_some]
        exact flagValue_le flags _
  have step1 : flagSumOf (fun j => eff j / inc * perIncrement) n participation ≤
      ((List.range n).map fun j => mark j (eff j / inc) * perIncrement * 54).sum :=
    sum_map_le_sum_map (fun j m => term j m)
  have step2 : ((List.range n).map fun j => mark j (eff j / inc) * perIncrement * 54).sum =
      ((List.range n).map fun j => mark j (eff j / inc)).sum * perIncrement * 54 := by
    rw [sum_map_mul_right, sum_map_mul_right]
  have step3 : ((List.range n).map fun j => mark j (eff j / inc)).sum ≤
      sumMarked state.validators.data marks / inc := by
    rw [sumMarked_eq_sum]
    have eq : ((List.range n).map fun j => mark j (eff j / inc)) =
        ((List.range n).map fun j => mark j (eff j)).map (· / inc) := by
      rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [mark, Function.comp]
      split <;> simp
    rw [eq]
    simpa only [List.map_id'] using sum_map_div_le (fun n : Nat => n) inc _
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := Nat.mul_le_mul_right 54 (Nat.mul_le_mul_right perIncrement step3)

/-- The marked sum for the marks of an epoch is the active balance at that epoch. -/
private theorem sumMarked_active (state : BeaconState preset fork) (epoch : Epoch) :
    sumMarked state.validators.data (state.validators.data.map (isActiveValidator · epoch)) =
      activeBalanceAt state epoch := by
  have split := sum_map_ite_eq_sum_filter (isActiveValidator · epoch = true)
    (·.effectiveBalance.toNat) state.validators.data.toList
  simp only [Bool.decide_eq_true] at split
  rw [sumMarked_eq_sum, activeBalanceAt, ← split, ← Array.length_toList]
  rw [← sum_map_range_getElem? (fun v => if isActiveValidator v epoch = true then
    v.effectiveBalance.toNat else 0) state.validators.data.toList]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Array.getElem?_map, Array.getElem?_toList]
  cases state.validators.data[j]? <;> simp

/-- The weight of the flags is within the active balances when only active validators have flags.
-/
theorem FlagsWithinActive.of_active {state : BeaconState preset fork}
    -- From Altair, each validator with a flag set in the previous epoch is active at that epoch.
    (previous : ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags),
      (state.previousEpochParticipation altair).data[j]? = some flags → flags ≠ 0 →
      ∀ validator, state.validators.data[j]? = some validator →
        isActiveValidator validator (getPreviousEpoch state))
    -- From Altair, each validator with a flag set in the current epoch is active at that epoch.
    (current : ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags),
      (state.currentEpochParticipation altair).data[j]? = some flags → flags ≠ 0 →
      ∀ validator, state.validators.data[j]? = some validator →
        isActiveValidator validator (getCurrentEpoch state)) :
    -- The weight of the flags is within the active balances of the two recent epochs.
    FlagsWithinActive state := by
  unfold FlagsWithinActive
  by_cases altair : .altair ≤ fork
  · rw [flagRewardWeight_eq altair]
    have each : ∀ (participation : EpochParticipation preset fork) (epoch : Epoch),
        (∀ (j : Nat) (flags : ParticipationFlags), participation.data[j]? = some flags →
          flags ≠ 0 → ∀ validator, state.validators.data[j]? = some validator →
            isActiveValidator validator epoch) →
        flagSumOf (fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat * blockPerIncrement preset state)
            state.validators.data.size participation ≤
          activeBalanceAt state epoch / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            blockPerIncrement preset state * 54 := by
      intro participation epoch flagged
      have := weigh_le (blockPerIncrement preset state) state participation
        (state.validators.data.map (isActiveValidator · epoch)) fun j flags found nonzero lt => by
          obtain ⟨validator, hv⟩ : ∃ validator, state.validators.data[j]? = some validator :=
            ⟨_, Array.getElem?_eq_getElem lt⟩
          simp [Array.getElem?_map, hv, flagged j flags found nonzero validator hv]
      rwa [sumMarked_active] at this
    have first := each _ _ (previous altair)
    have second := each _ _ (current altair)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · unfold flagRewardWeight
    split
    · rename_i yes
      exact absurd yes altair
    · exact Nat.zero_le _

/-- An empty slot that does not end an epoch keeps the flags, the registry and the active balance.
-/
theorem advanceSlot_flagsKept {state after : BeaconState preset fork}
    -- An empty slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- The next slot is not the first slot of an epoch.
    (inside : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0) :
    -- The registry stays.
    after.validators = state.validators ∧
      -- The current epoch stays.
      getCurrentEpoch after = getCurrentEpoch state ∧
      -- The flags of the previous and the current epoch stay.
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation ∧
      -- The total active balance stays.
      getTotalActiveBalance after = getTotalActiveBalance state ∧
      -- The base reward of one increment stays.
      blockPerIncrement preset after = blockPerIncrement preset state ∧
      -- The weight of the flags stays at any base reward per increment.
      ∀ perIncrement, flagRewardWeight preset perIncrement after =
        flagRewardWeight preset perIncrement state := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have notZero : ¬ run.next % preset.SLOTS_PER_EPOCH = 0 := by
    intro zero
    have := congrArg UInt64.toNat zero
    rw [UInt64.toNat_mod, run.next_toNat] at this
    exact inside this
  have epochOk := run.epochedOk
  rw [processEpochIfLastSlot_of_inside notZero, Except.ok.injEq, cachedEq] at epochOk
  -- Without the epoch step, the state after the slot is the cached state at the next slot.
  rw [AdvanceSlotRun.result, ← epochOk]
  have epoch : computeEpochAtSlot preset run.next = computeEpochAtSlot preset state.slot := by
    unfold computeEpochAtSlot
    rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
    exact nextSlot_epoch_of_inside run.next_toNat notZero
  have active : ∀ s : BeaconState preset fork, s.validators = state.validators →
      s.slot = run.next → getTotalActiveBalance s = getTotalActiveBalance state := by
    intro s validators slot
    simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance,
      getCurrentEpoch, slot, epoch, validators]
    rfl
  refine ⟨rfl, epoch, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · apply active <;> rfl
  · unfold blockPerIncrement
    rw [show getTotalActiveBalance _ = getTotalActiveBalance state from by
      apply active <;> rfl]

/-- An empty slot that does not end an epoch keeps the bound on the weight of the flags. -/
theorem advanceSlot_flagsWithinActive {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (inside : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0) :
    FlagsWithinActive after ↔ FlagsWithinActive state := by
  obtain ⟨validators, epoch, -, -, -, perIncrement, weight⟩ :=
    advanceSlot_flagsKept computed inside
  unfold FlagsWithinActive activeBalanceAt getPreviousEpoch
  rw [validators, epoch, perIncrement, weight]

end EthLib.Consensus
