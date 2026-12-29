module

public import EthLib.Consensus.Proofs.HonestAttestations
public import EthLib.Consensus.Proofs.HonestSlotAggregate
public import EthLib.Consensus.Proofs.OnChainAggregateAcrossStores
public import EthLib.Consensus.Proofs.VotePacking
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept

/-!
# Proofs: processing lists of attestations and keeping their target flags

From Altair, the attestation steps of a block accept a list of honest attestations.

From Electra the same holds for a list of honest aggregates, each covering one slot.

A minimum list of joins from gossip also passes unless two stores disagree on a block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {state : BeaconState preset fork}

/-- Writing one entry of a list raises a sum read in step with it by at most a bound.

The new term at that entry must be at most the old term plus that bound. -/
private theorem sum_zipWith_set_le {α β : Type} (f : α → β → Nat) (value : β) (raise : Nat) :
    ∀ (first : List α) (second : List β) (index : Nat),
      (∀ a (inside : index < second.length), f a value ≤ f a second[index] + raise) →
      (first.zipWith f (second.set index value)).sum ≤ (first.zipWith f second).sum + raise
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: _, _ :: _, 0, bounded => by
    have := bounded a (by simp)
    simp only [List.set_cons_zero, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_zero] at this ⊢
    omega
  | _ :: first, _ :: second, index + 1, bounded => by
    have := sum_zipWith_set_le f value raise first second index fun a inside =>
      bounded a (by simpa using inside)
    simp only [List.set_cons_succ, List.zipWith_cons_cons, List.sum_cons]
    omega

/-- Raising one balance raises the stake sum by at most the raise. -/
private theorem stakeSum_increaseBalance_le {after : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    stakeSum after ≤ stakeSum state + delta.toNat := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  unfold stakeSum
  simp only [BeaconState.putBalance, Array.toList_set]
  refine sum_zipWith_set_le _ _ _ _ _ _ fun validator _ => ?_
  rw [Uint64.toNat_add_of_lt fits]
  simp only [Array.getElem_toList]
  omega

/-- Writing flags and then raising one balance keeps the bounds, with the raise added. -/
private theorem withinBudget_raise {budget scoreBound raised : Nat}
    {after : BeaconState preset fork} {current : Bool} {updated : EpochParticipation preset fork}
    {proposer : ValidatorIndex} {reward : Gwei} (holds : WithinBudget budget scoreBound state)
    (computed : increaseBalance (setEpochParticipation state current updated) proposer reward =
      .ok after)
    (enough : budget + reward.toNat ≤ raised) :
    WithinBudget raised scoreBound after := by
  obtain ⟨inside, -, written⟩ := increaseBalance_eq_ok_iff.mp computed
  have summed := stakeSum_increaseBalance_le computed
  have sameStake : stakeSum (setEpochParticipation state current updated) = stakeSum state := by
    cases current <;> rfl
  have samePending : pendingDepositSum after = pendingDepositSum state := by
    subst written
    cases current <;> rfl
  have sameSlashed : slashedBalanceSum after = slashedBalanceSum state := by
    subst written
    cases current <;> rfl
  have funded := holds.funded
  have slashed := holds.slashed
  have matched : BalancesMatch state := holds.matched
  subst written
  cases current <;>
  · refine ⟨holds.within, ?_, holds.capped, by omega, by omega, holds.scored, fun electra =>
      ⟨Nat.le_trans (holds.carried electra).1 (by omega),
        Nat.le_trans (holds.carried electra).2 (by omega)⟩⟩
    simpa [BalancesMatch, BeaconState.putBalance, setEpochParticipation] using matched

/-- A state that differs from another only in balances, flags and pending payments. -/
private def Shaped (state other : BeaconState preset fork) : Prop :=
  ∃ balances previous current payments, other = { state with
    balances := balances, previousEpochParticipation := previous,
    currentEpochParticipation := current, builderPendingPayments := payments }

/-- A state differs from itself in nothing. -/
private theorem Shaped.refl (state : BeaconState preset fork) : Shaped state state :=
  ⟨state.balances, state.previousEpochParticipation, state.currentEpochParticipation,
    state.builderPendingPayments, rfl⟩

/-- A shaped state has the registry of the first. -/
private theorem Shaped.validators {other : BeaconState preset fork} (shaped : Shaped state other) :
    other.validators = state.validators := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  rfl

/-- Writing flags, raising one balance, then writing payments changes only those fields. -/
private theorem shaped_raise {other raised after : BeaconState preset fork} {current : Bool}
    {updated : EpochParticipation preset fork} {proposer : ValidatorIndex} {reward : Gwei}
    (shaped : Shaped state other)
    (computed : increaseBalance (setEpochParticipation other current updated) proposer reward =
      .ok raised)
    (written : after = { raised with builderPendingPayments := after.builderPendingPayments }) :
    Shaped state after := by
  obtain ⟨balances, previous, current', payments, rfl⟩ := shaped
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  rw [written]
  cases current
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- Writing flags of the size of the registry and raising one balance keeps the sizes of flags. -/
private theorem participationMatches_raise {after : BeaconState preset fork} {current : Bool}
    {updated : EpochParticipation preset fork} {proposer : ValidatorIndex} {reward : Gwei}
    (participation : ParticipationMatches state)
    (sized : updated.data.size = state.validators.data.size)
    (computed : increaseBalance (setEpochParticipation state current updated) proposer reward =
      .ok after) :
    ParticipationMatches after := by
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  intro altair
  obtain ⟨previous, current'⟩ := participation altair
  cases current
  · exact ⟨sized, current'⟩
  · exact ⟨previous, sized⟩

/-- The bounds of a budget do not read the pending payments. -/
private theorem withinBudget_withPayments {budget scoreBound : Nat}
    (holds : WithinBudget budget scoreBound state)
    (payments : Since .glamsterdam fork (BuilderPendingPayments preset)) :
    WithinBudget budget scoreBound { state with builderPendingPayments := payments } :=
  ⟨holds.within, holds.matched, holds.capped, holds.funded, holds.slashed, holds.scored,
    holds.carried⟩

/-- From Altair an attestation step writes flags and raises one balance.

The proposer reward divides by 448, that is `(64 - 8) * 64 / 8`, for the proposer weight 8 of 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem processAttestation_raise {budget scoreBound : Nat} {checks : SignatureChecks}
    -- The state `after`, attestation `attestation` and parent slot `parentSlot`.
    {after : BeaconState preset fork} {attestation : Attestation preset fork} {parentSlot : Slot}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- The lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- The bound on a base reward fits in 64 bits.
    (fits : preset.baseRewardCeiling < 2 ^ 64)
    -- The budget plus 64 such bounds per validator fits in 64 bits.
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The attestation step takes the state to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- Writing the flags `updated` of one epoch, then raising one balance, gives `raised`.
    ∃ current updated proposer reward raised,
      increaseBalance (setEpochParticipation state current updated) proposer reward = .ok raised ∧
      -- The state after is `raised`, but for the pending payments it writes from Gloas.
      after = { raised with builderPendingPayments := after.builderPendingPayments } ∧
      -- The flags written have one entry for each validator.
      updated.data.size = state.validators.data.size ∧
      -- The raise is at most one reward share, 64 base reward bounds per validator over 448.
      reward.toNat ≤ state.validators.data.size * (64 * preset.baseRewardCeiling) / 448 := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  obtain ⟨named, namedOk, indices⟩ := getAttestingIndices_of_getIndexedAttestation run.indexedOk
  rw [run.attestersOk, Except.ok.injEq] at namedOk
  subst namedOk
  -- The attesters are distinct validators of the registry, so there are at most that many.
  have inside : ∀ attester ∈ run.attesters, attester.toNat < state.validators.data.size :=
    fun attester member =>
      isValidIndexedAttestation_lt_size run.validOk attester (by rw [indices]; simpa using member)
  have counted := Nat.mul_le_mul_right (64 * preset.baseRewardCeiling)
    (length_le_of_toNat_nodup (getAttestingIndices_nodup run.attestersOk) inside)
  -- The total active balance is the one that the budget bounds, so each base reward is small.
  obtain ⟨other, otherOk, low, -⟩ := getTotalActiveBalance_exists_ok holds.within
    (Nat.lt_of_le_of_lt holds.effectiveBalanceSum_le (by omega))
  rw [run.totalOk, Except.ok.injEq] at otherOk
  subst otherOk
  have baseOk := getBaseReward_exists_le altair holds increment scaled fits low
  obtain ⟨previousSize, currentSize⟩ := participation altair
  have sized : (if (attestation.data.target.epoch == getCurrentEpoch state) = true then
      state.currentEpochParticipation altair
    else state.previousEpochParticipation altair).data.size = state.validators.data.size := by
    split <;> assumption
  obtain ⟨updated', numerator', folded', numeratorLe⟩ :=
    foldlM_addAttesterFlags_exists_ok (earned := run.earned) baseOk run.attesters _ 0 sized
      inside
      (by simp only [UInt64.toNat_zero]; omega)
  rw [run.foldedOk, Except.ok.injEq, Prod.mk.injEq] at folded'
  obtain ⟨rfl, rfl⟩ := folded'
  refine ⟨_, run.updated, run.proposer, _, run.raised, run.raisedOk, run.result_writes, ?_, ?_⟩
  · exact (foldlM_addAttesterFlags_zero run.foldedOk).1.trans sized
  · -- The reward is the numerator over 448, and the numerator is at most the bound.
    have denominator : ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
        PROPOSER_WEIGHT).toNat = 448 := by decide
    rw [UInt64.toNat_div, denominator]
    exact Nat.div_le_div_right (by simp only [UInt64.toNat_zero] at numeratorLe; omega)

/-- One attestation step of a list, from Altair, spends one reward share of the budget.

The proposer reward divides by 448, that is `(64 - 8) * 64 / 8`, for the proposer weight 8 of 64.

The Altair beacon chain specification sets both, §Constants, Incentivization weights. -/
private theorem processAttestation_budgetStep {budget scoreBound spent rest : Nat}
    -- The checks `checks`, parent slot `parentSlot` and attestation `attestation`.
    {checks : SignatureChecks} {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The states `first` and `middle`, and the fork is Altair or later.
    {first middle : BeaconState preset fork} (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The registry is not empty.
    (positive : 0 < state.validators.data.size)
    -- The state before the step has the registry of `state`.
    (validators : first.validators = state.validators)
    -- It is within the budget plus `spent` reward shares of 64 bounds per validator over 448.
    (holds : WithinBudget (budget + spent * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448)) scoreBound first)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches first)
    -- The budget, `spent + rest + 1` shares and 64 reward bounds per validator fit in 64 bits.
    (room : budget + (spent + (rest + 1)) * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The attestation step takes the state before to `middle`.
    (processed : processAttestation config checks first parentSlot attestation = .ok middle) :
    -- The state after keeps the registry.
    middle.validators = state.validators ∧
      -- It is within the budget plus one more share.
      WithinBudget (budget + (spent + 1) * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448)) scoreBound middle ∧
      -- Its lists of flags have one entry for each validator.
      ParticipationMatches middle ∧
      -- If `first` differs from `state` only in balances, flags and payments, so does `middle`.
      (Shaped state first → Shaped state middle) := by
  have ceilingLe : 64 * preset.baseRewardCeiling ≤
      state.validators.data.size * (64 * preset.baseRewardCeiling) :=
    Nat.le_mul_of_pos_left _ positive
  have spentLe : spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) ≤
      (spent + (rest + 1)) * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) :=
    Nat.mul_le_mul_right _ (by omega)
  -- The step writes flags and pays the proposer one share at most, then writes only payments.
  obtain ⟨written, updated, payee, reward, raised, raisedOk, final, sized, rewardLe⟩ :=
    processAttestation_raise altair increment scaled holds participation
      (by omega) (by rw [validators]; omega) processed
  rw [validators] at rewardLe
  have shareStep : (spent + 1) *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) =
      spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) / 448 :=
    Nat.succ_mul _ _
  have raisedValidators : raised.validators = state.validators := by
    obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
    cases written <;> exact validators
  have raisedHolds := withinBudget_raise holds raisedOk
    (raised := budget + (spent + 1) * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448)) (by omega)
  have raisedParticipation := participationMatches_raise participation sized raisedOk
  refine ⟨?_, ?_, ?_, fun shaped => shaped_raise shaped raisedOk final⟩
  · rw [final]
    exact raisedValidators
  · rw [final]
    exact withinBudget_withPayments raisedHolds _
  · rw [final]
    exact raisedParticipation

/-- The attestation steps from a state that differs from the first in balances, flags, payments. -/
private theorem foldlM_processAttestation_of_accepted_from {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The registry is not empty.
    (positive : 0 < state.validators.data.size)
    -- An epoch has a slot.
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Twice the number of slots of an epoch is at most `2 ^ 64`.
    (slotsFit : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The parent slot `parentSlot` and a type `ι` of items.
    {parentSlot : Slot} {ι : Type}
    -- Each item marks some validators, and names the current or the previous epoch.
    (marked : ι → ValidatorIndex → Prop) (isCurrent : ι → Bool)
    -- The items `items` and attestations `attestations`.
    {items : List ι} {attestations : List (Attestation preset fork)}
    -- Each attestation passes at a state of this shape reached by an earlier list.
    (accepted : List.Forall₂ (fun item attestation =>
      -- For any `funds`, the state `first` differs from `state` only in balances, flags, payments.
      ∀ (funds : Nat) (first : BeaconState preset fork), Shaped state first →
        -- It is within `funds`, its flags match the registry, and from Gloas its payments fit.
        WithinBudget funds scoreBound first → ParticipationMatches first → PaymentRoom first →
        -- The funds leave room for one reward of each validator.
        funds + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
        -- The state is the result of the earlier attestation steps.
        ∀ earlier : List (Attestation preset fork),
        earlier.foldlM (processAttestation config .bls · parentSlot ·) state = .ok first →
        -- The attestation step then succeeds.
        ∃ middle, processAttestation config .bls first parentSlot attestation = .ok middle ∧
          -- It flags each validator that the item marks, in the flags of its epoch.
          ∀ index, marked item index →
            TargetFlagAt (recentParticipation middle altair (isCurrent item)) index.toNat)
      items attestations)
    -- A first state of that shape, and the reward shares already spent.
    (first : BeaconState preset fork) (spent : Nat) (shaped : Shaped state first)
    -- The attestations before the list.
    (earlier : List (Attestation preset fork))
    -- The earlier steps take the original state to this one.
    (prefixOk : earlier.foldlM (processAttestation config .bls · parentSlot ·) state = .ok first)
    -- It is within the budget plus `spent` reward shares.
    (holds : WithinBudget (budget + spent * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448)) scoreBound first)
    -- From Altair, its two lists of flags have one entry for each validator.
    (participation : ParticipationMatches first)
    -- From Gloas, each of its payments has room.
    (paid : PaymentRoom first)
    -- The budget, `spent` plus one share per step and 64 reward bounds per validator fit 64 bits.
    (room : budget + (spent + items.length) * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- The attestation steps of the list succeed from the first state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) first = .ok after ∧
      -- The state after flags each validator that an item marks, in the flags of its epoch.
      ∀ item ∈ items, ∀ index, marked item index →
        TargetFlagAt (recentParticipation after altair (isCurrent item)) index.toNat := by
  induction accepted generalizing first spent earlier with
  | nil => exact ⟨first, rfl, fun item member => absurd member List.not_mem_nil⟩
  | @cons item attestation items attestations head tail ih =>
    rw [List.length_cons] at room
    have spentLe : spent * (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) ≤
        (spent + (items.length + 1)) *
          (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) :=
      Nat.mul_le_mul_right _ (by omega)
    -- The first attestation passes on the state the list starts from.
    obtain ⟨middle, processed, flagged⟩ :=
      head _ first shaped holds participation paid (by omega) earlier prefixOk
    -- The step spends one share of the budget, and the rest of the list runs on its state.
    obtain ⟨-, raisedHolds, raisedParticipation, raisedShape⟩ :=
      processAttestation_budgetStep altair increment scaled positive shaped.validators
        holds participation room processed
    -- Append the accepted entry to the prefix that the next step needs.
    have extended : (earlier ++ [attestation]).foldlM
        (processAttestation config .bls · parentSlot ·) state = .ok middle := by
      rw [List.foldlM_append, prefixOk, ok_bind, List.foldlM_cons, processed]
      rfl
    obtain ⟨after, folded, rest⟩ := ih middle (spent + 1) (raisedShape shaped) _ extended
      raisedHolds raisedParticipation (processAttestation_paymentRoom slots slotsFit processed paid)
      (by rw [show spent + 1 + items.length = spent + (items.length + 1) by omega]; exact room)
    refine ⟨after, by rw [List.foldlM_cons, processed]; exact folded, ?_⟩
    intro other member index chosen
    rcases List.mem_cons.mp member with rfl | member
    · -- The first attestation flags what it marks, and the later steps keep the flags.
      exact foldlM_processAttestation_targetFlag altair _ _ folded (flagged index chosen)
    · exact rest other member index chosen

/-- From Altair, the attestation steps accept the honest attestations of committees. -/
theorem foldlM_processAttestation_honestAttestation {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The parent slot `parentSlot`, and the buffer of block roots reaches the previous epoch.
    (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas the weight of each pending payment plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- Each vote `votes` names its data and its committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The budget, a proposer reward share per vote and 64 reward bounds per validator fit 64 bits.
    (room : budget + votes.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each vote is the previous or the current epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The target epoch of each vote is the epoch of the slot of its data.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- The slot of each vote is before the slot of the state.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each vote.
    (early : ∀ vote ∈ votes,
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of each vote.
    (deadline : ∀ vote ∈ votes, fork < .dencun →
      state.slot.toNat ≤ vote.1.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of the data of each vote follows the rule of its fork.
    (indexed : ∀ vote ∈ votes, if .glamsterdam ≤ fork then
        -- From Gloas the index is the payload vote, below 2.
        vote.1.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0)
        -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else vote.1.index = if .pectra ≤ fork then 0 else vote.2)
    -- The committee index of each vote is below the count of committees of a slot.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot state vote.1.target.epoch)
    -- The source of each vote is the justified checkpoint of the epoch of its target.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest validator, with the public key of its secret key.
    (registered : ∀ index ∈ honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the honest members of the committee of each vote do not sum to zero.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)}
    -- In order, each attestation is the honest attestation of its vote, built from the state.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key vote.1 vote.2 = .ok attestation)
        votes attestations) :
    -- The attestation steps of the list succeed from the state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) state = .ok after ∧
      -- If the state holds the target root of a vote for its first slot, the flags below hold.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Take the committee `committee` of the vote.
        ∀ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
          -- Each honest member then holds the timely target flag of the target epoch.
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  -- The registry has a validator, so the ceiling of a base reward fits.
  have positive : 0 < state.validators.data.size := by
    obtain ⟨index, -, inside⟩ := proposer
    omega
  -- An epoch has two slots at least, and twice its slots fit in the buffer of roots.
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  -- A block runs its attestations one after the other, each on the state that the one before left.
  --
  -- Each attestation pays the proposer a reward, which the budget must leave room for.
  --
  -- Each prefix preserves the fields used to build the next honest attestation.
  obtain ⟨after, folded, flagged⟩ := foldlM_processAttestation_of_accepted_from altair
    increment scaled positive (by omega) (by omega)
    (fun (vote : AttestationData × CommitteeIndex) index =>
      getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root ∧
      ∃ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee ∧
        index ∈ committee ∧ index ∈ honest)
    (fun vote => vote.1.target.epoch == getCurrentEpoch state)
    (((List.forall₂_and_left _ _).mpr
      ⟨fun vote member => And.intro (recent vote member) (And.intro (slotEpoch vote member)
        (And.intro (past vote member) (And.intro (early vote member)
          (And.intro (deadline vote member) (And.intro (indexed vote member) (And.intro
            (below vote member) (And.intro (source vote member) (sum vote member)))))))),
        built⟩).imp
      fun vote attestation ⟨⟨recent, slotEpoch, past, early, deadline, indexed, below, source,
        sum⟩, head⟩ funds first shaped holds participation paid room _ _ => by
      -- The committee of the vote has a value, since its honest attestation reads it.
      obtain ⟨committee, committeeOk⟩ :
          ∃ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee := by
        have read := head
        unfold honestAttestation at read
        split at read
        · obtain ⟨committee, found, -⟩ := bind_ok_iff.mp read
          exact ⟨committee, mapError_ok_iff.mp found⟩
        · rename_i electra
          obtain ⟨committee, found, -⟩ := bind_ok_iff.mp read
          have notGloas : ¬.glamsterdam ≤ fork := fun gloas =>
            electra (Nat.le_trans (by decide) gloas)
          rw [ite_eq_right notGloas, ite_eq_right electra] at indexed
          rw [indexed] at found
          exact ⟨committee, mapError_ok_iff.mp found⟩
      -- An attestation changes only the flags of its attesters and the balance of the proposer.
      --
      -- So the next attestation reads the same committees, checkpoints, roots and keys.
      obtain ⟨balances, previous, current, payments, rfl⟩ := shaped
      -- Its honest attestation is the same on each such state, since it reads only those values.
      --
      -- The step reads only what the first state holds, so the honest attestation is accepted.
      obtain ⟨middle, processed, flagged⟩ := processAttestation_honestAttestation
        (state := { state with
          balances := balances, previousEpochParticipation := previous,
          currentEpochParticipation := current, builderPendingPayments := payments }) altair
        parentSlot roots gloasRoots slotRoom increment scaled holds participation paid room recent
        slotEpoch past early deadline
        indexed
        below committeeOk source
        (fun index signer => registered index (mem_honestSigners.mp signer).2)
        (sum committee committeeOk) proposer head
      refine ⟨middle, processed, fun index ⟨rooted, other, otherOk, inside, honestIndex⟩ => ?_⟩
      rw [committeeOk, Except.ok.injEq] at otherOk
      subst otherOk
      exact flagged rooted index inside honestIndex)
    state 0 (Shaped.refl state) [] rfl (by rwa [Nat.zero_mul, Nat.add_zero]) participation
    (paymentRoom_of_weight holds paymentRoom) (by rwa [Nat.zero_add])
  -- A flag once set stays set, so each honest member of each committee ends with the target flag.
  exact ⟨after, folded, fun vote member rooted committee committeeOk index inside honestIndex =>
    flagged vote member index ⟨rooted, committee, committeeOk, inside, honestIndex⟩⟩

/-- From Electra, the attestation steps accept the honest aggregates of slots. -/
theorem foldlM_processAttestation_honestSlotAggregate {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The parent slot `parentSlot`, and the buffer of block roots reaches the previous epoch.
    (parentSlot : Slot) (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas the weight of each pending payment plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The data `datas` of the aggregates.
    {datas : List AttestationData}
    -- The budget, a proposer reward share per data and 64 reward bounds per validator fit 64 bits.
    (room : budget + datas.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The slot of each data is before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each data.
    (early : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- The index of each data follows the rule of its fork.
    (indexed : ∀ data ∈ datas, if .glamsterdam ≤ fork then
        -- From Gloas the index is the payload vote, below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0.
      else data.index = 0)
    -- The active validators times the committees of the target epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest validator, with the public key of its secret key.
    (registered : ∀ index ∈ honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the honest members of the committees of each slot do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee state data.slot position.toUInt64) = .ok committees →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)}
    -- Each, in order, aggregates the committees of the slot of its data with an honest member.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config state honest key data = .ok attestation)
        datas attestations) :
    -- The attestation steps of the list succeed from the state.
    ∃ after, attestations.foldlM (processAttestation config .bls · parentSlot ·) state = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee index `committeeIndex` and a committee `committee`.
        ∀ committeeIndex committee,
          -- The committee index is below the count of committees of a slot.
          committeeIndex < getCommitteeCountPerSlot state data.target.epoch →
          -- The index names `committee` at the slot of the data.
          getBeaconCommittee state data.slot committeeIndex = .ok committee →
            -- Each honest member then holds the timely target flag of the target epoch.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  -- The registry has a validator, so the ceiling of a base reward fits.
  have positive : 0 < state.validators.data.size := by
    obtain ⟨index, -, inside⟩ := proposer
    omega
  -- An epoch has two slots at least, and twice its slots fit in the buffer of roots.
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  -- Each prefix preserves the fields used to build the next honest aggregate.
  obtain ⟨after, folded, flagged⟩ := foldlM_processAttestation_of_accepted_from altair
    increment scaled positive (by omega) (by omega)
    (fun (data : AttestationData) index =>
      getBlockRoot state data.target.epoch = .ok data.target.root ∧
      ∃ committeeIndex committee,
        committeeIndex < getCommitteeCountPerSlot state data.target.epoch ∧
        getBeaconCommittee state data.slot committeeIndex = .ok committee ∧
        index ∈ committee ∧ index ∈ honest)
    (fun data => data.target.epoch == getCurrentEpoch state)
    (((List.forall₂_and_left _ _).mpr
      ⟨fun data member => And.intro (recent data member) (And.intro (slotEpoch data member)
        (And.intro (past data member) (And.intro (early data member)
          (And.intro (indexed data member) (And.intro (shuffleRoom data member)
            (And.intro (source data member) (sum data member))))))), built⟩).imp
      fun data attestation ⟨⟨recent, slotEpoch, past, early, indexed, shuffleRoom, source,
        sum⟩, head⟩ funds first shaped holds participation paid room _ _ => by
      -- The committees of the slot have values, since the aggregate reads them.
      obtain ⟨committees, committeesOk⟩ := committees_of_honestSlotAggregate electra head
      rw [← slotEpoch] at committeesOk
      obtain ⟨balances, previous, current, payments, rfl⟩ := shaped
      -- The step reads only what the first state holds, so the honest aggregate is accepted.
      obtain ⟨middle, processed, flagged⟩ := processAttestation_honestSlotAggregate
        (state := { state with
          balances := balances, previousEpochParticipation := previous,
          currentEpochParticipation := current, builderPendingPayments := payments }) electra
        parentSlot roots gloasRoots slotRoom increment scaled holds participation paid room recent
        slotEpoch past early
        indexed
        (by rw [← slotEpoch]; exact committeesOk)
        (by rw [← slotEpoch]; exact shuffleRoom) source
        registered (sum committees committeesOk) proposer head
      refine ⟨middle, processed, fun index ⟨rooted, committeeIndex, committee, below, committeeOk,
        inside, honestIndex⟩ => ?_⟩
      exact flagged rooted committee (mem_of_mapM_getBeaconCommittee committeesOk
        (UInt64.lt_iff_toNat_lt.mp below) committeeOk) index inside honestIndex)
    state 0 (Shaped.refl state) [] rfl (by rwa [Nat.zero_mul, Nat.add_zero]) participation
    (paymentRoom_of_weight holds paymentRoom) (by rwa [Nat.zero_add])
  exact ⟨after, folded, fun data member rooted committeeIndex committee below committeeOk index
    inside honestIndex => flagged data member index
      ⟨rooted, committeeIndex, committee, below, committeeOk, inside, honestIndex⟩⟩

/-- From Altair, the attestation steps keep a budget that grows with each step. -/
theorem foldlM_processAttestation_withinBudget {budget scoreBound : Nat}
    -- The checks `checks` and parent slot `parentSlot`, and the fork is Altair or later.
    {checks : SignatureChecks} {parentSlot : Slot} (altair : .altair ≤ fork)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The registry is not empty.
    (positive : 0 < state.validators.data.size) :
    -- For every list of attestations, and a first state after `spent` reward shares.
    ∀ {attestations : List (Attestation preset fork)} {after : BeaconState preset fork}
      {spent : Nat} {first : BeaconState preset fork},
      -- The first state has the registry of `state`.
      first.validators = state.validators →
      -- It is within the budget plus `spent` shares, a share bounding the reward of the proposer.
      WithinBudget (budget + spent * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448)) scoreBound first →
      -- Its lists of flags have one entry for each validator.
      ParticipationMatches first →
      -- The budget, `spent` plus one share per step and 64 reward bounds per validator fit 64 bits.
      budget + (spent + attestations.length) * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) +
          state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64 →
      -- The attestation steps of the list take the first state to `after`.
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok after →
      -- The state after keeps the registry.
      after.validators = state.validators ∧
        -- It is within the budget plus one more share for each step.
        WithinBudget (budget + (spent + attestations.length) * (state.validators.data.size *
          (64 * preset.baseRewardCeiling) / 448)) scoreBound after ∧
        -- Its lists of flags keep one entry for each validator.
        ParticipationMatches after
  | [], after, spent, first, validators, holds, participation, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simpa using ⟨validators, holds, participation⟩
  | attestation :: rest, after, spent, first, validators, holds, participation, room,
      computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, processed, computed⟩ := computed
    rw [List.length_cons] at room
    -- The step spends one share of the budget, and the rest of the list runs on its state.
    obtain ⟨middleValidators, raisedHolds, raisedParticipation, -⟩ :=
      processAttestation_budgetStep altair increment scaled positive validators holds
        participation room processed
    have kept := foldlM_processAttestation_withinBudget altair increment scaled
      positive (spent := spent + 1) middleValidators raisedHolds raisedParticipation
      (by rw [show spent + 1 + rest.length = spent + (rest.length + 1) by omega]; exact room)
      computed
    rw [show spent + 1 + rest.length = spent + (rest.length + 1) by omega] at kept
    exact kept

/-! ## A minimum list of aggregates accepted at different stores -/

open Models.Network Networking.Gossip Networking.Gossip.ValidationResult

/-- The block processes a minimum cover and keeps its target flags, or two stores disagree. -/
theorem Store.ForwardReachableWith.foldlM_processAttestation_of_coversPool
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each signed aggregate names its own gossip store.
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {gossipStore : SignedAggregateAndProof preset fork → Store preset fork}
    {view : Set (Models.Network.Message preset fork)}
    {anchorState parent advanced input proposersDone first : BeaconState preset fork}
    {anchorBlock inclusion : BeaconBlock preset fork} {store : Store preset fork}
    {engine : ExecutionEngine preset fork} {budget scoreBound : Nat}
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the proposer's store from the anchor with BLS checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Each gossip store has the same anchor and checks, and accepts its aggregate.
    (accepted : ∀ signed ∈ signedAggregates,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (gossipStore signed) ∧
      ∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
          currentTimeMs = .ok .accept)
    -- The proposer's store holds the state of the parent of the including block.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- The slots up to the including block take the parent state to `advanced`.
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    -- The including block starts its operations at `input`.
    (started : OperationsInput config .bls engine advanced inclusion input)
    -- Its proposer slashings run first.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    -- Its attester slashings then give the state before the first attestation.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    -- The actual attestation list covers the delivered aggregates at that state.
    (covers : CoversPool first view (signedAggregates.map (·.message.aggregate))
      inclusion.body.attestations)
    -- It has exactly one entry per distinct vote.
    (minimum : inclusion.body.attestations.data.size =
      ((signedAggregates.map (·.message.aggregate)).map (·.data)).dedup.length)
    -- The preset allows fewer than `2^24` committees in an epoch.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- The preset fixes activity at least as far ahead as the seed.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The vote conditions hold for every group at the state after slashings.
    (votes : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      store.VoteInclusionConditions config anchorState first inclusion.parentRoot data)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it covers two epochs.
    (window : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The block slot plus the length of that buffer fits.
    (slotRoom : first.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Its product with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state after slashings is within the budget and the score bound.
    (holds : WithinBudget budget scoreBound first)
    -- Its participation lists match the registry.
    (participation : ParticipationMatches first)
    -- From Gloas each payment has room for the validators that may weigh it.
    (paid : PaymentRoom first)
    -- The proposer is in the registry.
    (proposer : ∃ index, getBeaconProposerIndex first = .ok index ∧
      index.toNat < first.validators.data.size)
    -- The budget leaves one proposer share per entry and room for each validator's rewards.
    (room : budget + inclusion.body.attestations.data.size * (first.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        first.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- All attestation steps succeed with the parent slot read before the header update.
    (∃ after, inclusion.body.attestations.data.toList.foldlM
      (processAttestation config .bls · advanced.latestBlockHeader.slot ·) first = .ok after ∧
      -- Take any delivered aggregate whose target root matches the state.
      ∀ a ∈ signedAggregates.map (·.message.aggregate),
        getBlockRoot first a.data.target.epoch = .ok a.data.target.root →
        -- Every one of its attesters has the target flag of that epoch after the list.
        ∀ indices, getAttestingIndices first a = .ok indices →
          ∀ index ∈ indices, TargetFlagAt (recentParticipation after
            (Nat.le_trans (by decide) electra) (a.data.target.epoch == getCurrentEpoch first))
            index.toNat) ∨
    -- Or a gossip store and the proposer's store hold different blocks at one root.
    ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision := by
  by_cases collides : ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision
  · exact .inr collides
  refine .inl ?_
  have positive : 0 < first.validators.data.size := by
    obtain ⟨_, _, inside⟩ := proposer
    omega
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  let entries := inclusion.body.attestations.data.toList
  -- Mark the voters of each joined entry at the state after slashings.
  obtain ⟨after, folded, flagged⟩ := foldlM_processAttestation_of_accepted_from
    (config := config) (state := first) (parentSlot := advanced.latestBlockHeader.slot)
    (items := entries) (attestations := entries) (Nat.le_trans (by decide) electra)
    increment scaled positive (by omega) (by omega)
    (fun entry index =>
      getBlockRoot first entry.data.target.epoch = .ok entry.data.target.root ∧
        ∃ indices, getAttestingIndices first entry = .ok indices ∧ index ∈ indices)
    (fun entry => entry.data.target.epoch == getCurrentEpoch first)
    (List.forall₂_same.mpr fun entry member funds block shaped funded matched payments enough
        earlier prefixOk => by
      obtain ⟨listed, distinct, joined⟩ :=
        covers.join_of_mem electra minimum (Array.mem_toList_iff.mp member)
      have vote := votes _ listed
      -- Filter the signed inputs before projecting out the aggregates so each keeps its store.
      let group := signedAggregates.filter fun signed =>
        decide (signed.message.aggregate.data = entry.data)
      have same : ∀ signed ∈ group, signed.message.aggregate.data = entry.data :=
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      have project : voteGroup (signedAggregates.map (·.message.aggregate)) entry.data =
          group.map (·.message.aggregate) := List.filter_map
      rw [project] at joined distinct
      -- The prefix changes only balances, participation and pending payments.
      have unchanged : getAttestingIndices block entry = getAttestingIndices first entry := by
        obtain ⟨_, _, _, _, rfl⟩ := shaped
        apply getAttestingIndices_eq_of_eq <;> rfl
      obtain ⟨balances, previous, current, pending, rfl⟩ := shaped
      have step := reached.processAttestation_onChainAggregate_of_gossip electra same
        (gossipStore := gossipStore) (fun signed h => accepted signed (List.mem_filter.mp h).1)
        small shuffles distinct joined anchorSlot vote.anchor vote.anchorRoot
        vote.afterAnchor vote.votedHeld vote.parentTarget parentHeld slotsOk
        started proposers slashings prefixOk lookahead vote.voteInRing vote.blockInRing
        roots window slotRoom increment scaled funded matched enough vote.recent
        vote.early vote.past vote.source payments proposer
      obtain ⟨middle, processed, flags⟩ := step.resolve_right fun ⟨signed, h, found⟩ =>
        collides ⟨signed, (List.mem_filter.mp h).1, found⟩
      exact ⟨middle, processed, fun index ⟨root, indices, read, inside⟩ =>
        flags indices (unchanged.trans read) root index inside⟩)
    first 0 (Shaped.refl first) [] rfl (by rwa [Nat.zero_mul, Nat.add_zero]) participation
    paid (by simpa only [Nat.zero_add, entries, Array.length_toList] using room)
  refine ⟨after, folded, ?_⟩
  intro a member rooted indices read index inside
  -- Coverage transfers the final flag of the joined entry to each input voter.
  obtain ⟨entry, listed, same, _, _, _, voters, computed, members⟩ := covers a member
  have included := (members index).mpr ⟨a, by simp [voteGroup, member], indices, read, inside⟩
  have kept := flagged entry (Array.mem_toList_iff.mpr listed) index
  rw [same] at kept
  exact kept ⟨rooted, voters, computed, included⟩

end EthLib.Consensus
