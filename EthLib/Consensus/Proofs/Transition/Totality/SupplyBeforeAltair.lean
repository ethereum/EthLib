module

public import EthLib.Consensus.Proofs.Transition.Totality.Supply
import EthLib.Base.Proofs.FilterM
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import Batteries.Data.UInt

/-!
# Proofs: the supply grows by at most the issuance over one epoch, before Altair

Before Altair the rewards of an epoch pay for the votes of the previous epoch.

Assume the signers of the source hold no more balance than is active now.

Then one epoch raises the supply by at most an issuance bound.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}
  {config : Config}

/-- A bound on what the rewards of one epoch add to the supply, before Altair.

It is the base reward factor times two more than the root of the total active balance. -/
def Preset.epochIssuanceBeforeAltair (preset : Preset) (total : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt total + 2)

/-- The bound on the issuance before Altair grows with the active balance. -/
theorem Preset.epochIssuanceBeforeAltair_mono {total total' : Nat} (le : total ≤ total') :
    preset.epochIssuanceBeforeAltair total ≤ preset.epochIssuanceBeforeAltair total' := by
  unfold Preset.epochIssuanceBeforeAltair
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt le) 2)

/-- The bound from Altair is at most the bound before Altair. -/
theorem Preset.epochIssuance_le_epochIssuanceBeforeAltair (total : Nat) :
    preset.epochIssuance total ≤ preset.epochIssuanceBeforeAltair total := by
  unfold Preset.epochIssuance Preset.epochIssuanceBeforeAltair
  omega

/-- On mainnet, at an active balance of `2^57` Gwei, the bound before Altair is below `2^35` Gwei.

That is about 24.3 ETH of rewards. -/
theorem Preset.epochIssuanceBeforeAltair_mainnet :
    Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) < 2 ^ 35 := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.epochIssuanceBeforeAltair, root]
  decide

/-- Before Altair, four base rewards are at most the effective balance times the factor.

That product is divided by the root of the total. -/
private theorem four_mul_getBaseReward_le (before : fork < .altair) {total base : Gwei}
    {index : ValidatorIndex} (computed : getBaseReward state total index = .ok base) :
    4 * base.toNat ≤ ((state.validators.data[index.toNat]?).map
      (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt total.toNat := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  unfold getBaseReward getValidator at computed
  split at computed
  · rename_i validator found
    simp only [notAltair, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, ⟨⟩, reward, rewardOk, based⟩ := computed
    simp only [liftArith, mapError_ok_iff, bind_ok_iff, mulChecked_ok_iff,
      divChecked_ok_iff] at rewardOk
    obtain ⟨product, ⟨-, productValue⟩, -, rewardValue⟩ := rewardOk
    simp only [pure, Except.pure, Except.ok.injEq] at based
    subst based
    rw [found, Option.map_some, Option.getD_some, UInt64.toNat_div, rewardValue, productValue,
      ← toNat_integerSquareroot]
    exact Nat.mul_div_le _ _
  · cases computed

/-- Before Altair, four times the reward of one kind of vote is at most the weight of a signer. -/
private theorem four_mul_componentReward_le
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The matching votes, and the rewards and penalties of that kind of vote.
    {attestations : Array (PendingAttestation preset)} {rewards penalties : Array Gwei}
    -- The rewards and penalties of the vote are `rewards` and `penalties`.
    (computed :
      getAttestationComponentDeltas config state attestations = .ok { rewards, penalties })
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The unslashed signers of the votes and their balance.
    {attesters : List ValidatorIndex} {attestingBalance : Gwei}
    -- The unslashed signers of the votes are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- Their total balance is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The signers hold no more balance than is active.
    (kept : attestingBalance ≤ total)
    -- The position `j` is a position of the registry.
    {j : Nat} (inside : j < state.validators.data.size) :
    -- Four times the reward at `j` is at most its weight if it signed, and zero otherwise.
    4 * (rewards.getD j 0).toNat ≤
      -- The weight is its effective balance times the factor, over the root of the active balance.
      if j.toUInt64 ∈ attesters then ((state.validators.data[j]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat /
          Nat.sqrt total.toNat else 0 := by
  obtain ⟨total', attesters', attestingBalance', active', listed', weighed', entries⟩ :=
    getAttestationComponentDeltas_getD within.indexable computed
  obtain rfl : total = total' := Except.ok.inj (active.symm.trans active')
  obtain rfl : attesters = attesters' := Except.ok.inj (listed.symm.trans listed')
  obtain rfl : attestingBalance = attestingBalance' :=
    Except.ok.inj (weighed.symm.trans weighed')
  obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
  cases eligible
  · rw [(notEligible rfl).1]
    simp
  · obtain ⟨base, based, present, absent⟩ := isEligible rfl
    have four := four_mul_getBaseReward_le before based
    rw [toNat_toUInt64_of_lt within inside] at four
    by_cases member : j.toUInt64 ∈ attesters
    · obtain ⟨leak, -, value, -⟩ := present member
      rw [ite_eq_left member, value]
      refine Nat.le_trans (Nat.mul_le_mul_left 4 ?_) four
      split
      · exact Nat.le_refl _
      · rcases Nat.eq_zero_or_pos (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) with
          zero | positive
        · rw [zero, Nat.div_zero]
          exact Nat.zero_le _
        · refine Nat.div_le_of_le_mul ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp kept))
    · rw [(absent member).1, ite_eq_right member]
      simp

/-- The unslashed signers of some attestations are among those of attestations that include them. -/
private theorem mem_getUnslashedAttestingIndices_of_subset
    {fewer more : Array (PendingAttestation preset)}
    (sub : ∀ attestation ∈ fewer, attestation ∈ more)
    {few many : List ValidatorIndex}
    (fewOk : getUnslashedAttestingIndices config state fewer = .ok few)
    (manyOk : getUnslashedAttestingIndices config state more = .ok many) :
    ∀ index ∈ few, index ∈ many := by
  intro index member
  unfold getUnslashedAttestingIndices at fewOk manyOk
  rw [bind_ok_iff] at fewOk manyOk
  obtain ⟨fewSigners, fewSignersOk, fewAmong⟩ := fewOk
  obtain ⟨manySigners, manySignersOk, manyAmong⟩ := manyOk
  unfold unslashedAmong at fewAmong manyAmong
  have inSet := mem_of_filterM_ok fewAmong member
  refine mem_filterM_ok_of_test manyAmong ?_ (passes_of_mem_filterM_ok fewAmong member)
  rw [mem_sortedSet] at inSet ⊢
  obtain ⟨signers, listed, signed⟩ := List.mem_flatten.mp inSet
  obtain ⟨attestation, held, signersOk⟩ := mapM_ok_mem fewSignersOk signers listed
  obtain ⟨signers', listed', signersOk'⟩ := exists_mem_of_mapM_ok manySignersOk
    (Array.mem_toList_iff.mpr (sub attestation (Array.mem_toList_iff.mp held)))
  obtain rfl : signers = signers' := Except.ok.inj (signersOk.symm.trans signersOk')
  exact List.mem_flatten.mpr ⟨signers, listed', signed⟩

/-- Before Altair, the votes that match the target are among those that match the source. -/
theorem mem_of_getMatchingTargetAttestations (before : fork < .altair) {epoch : Epoch}
    {source target : Array (PendingAttestation preset)}
    (sourceOk : getMatchingSourceAttestations state before epoch = .ok source)
    (targetOk : getMatchingTargetAttestations state before epoch = .ok target) :
    ∀ attestation ∈ target, attestation ∈ source := by
  unfold getMatchingTargetAttestations at targetOk
  rw [sourceOk, bind_ok_iff] at targetOk
  obtain ⟨_, ⟨⟩, targetOk⟩ := targetOk
  split at targetOk
  · simp only [pure, Except.pure, Except.ok.injEq] at targetOk
    subst targetOk
    simp
  · rw [bind_ok_iff] at targetOk
    obtain ⟨root, -, targetOk⟩ := targetOk
    simp only [pure, Except.pure, Except.ok.injEq] at targetOk
    subst targetOk
    exact fun attestation member => (Array.mem_filter.mp member).1

/-- Before Altair, the votes that match the head are among those that match the target. -/
theorem mem_of_getMatchingHeadAttestations (before : fork < .altair) {epoch : Epoch}
    {target head : Array (PendingAttestation preset)}
    (targetOk : getMatchingTargetAttestations state before epoch = .ok target)
    (headOk : getMatchingHeadAttestations state before epoch = .ok head) :
    ∀ attestation ∈ head, attestation ∈ target := by
  unfold getMatchingHeadAttestations at headOk
  rw [targetOk, bind_ok_iff] at headOk
  obtain ⟨_, ⟨⟩, headOk⟩ := headOk
  rw [← Array.toArray_toList (xs := target), List.filterM_toArray] at headOk
  generalize outOk : List.filterM (m := Except TransitionError) _ target.toList = out at headOk
  cases out with
  | error => cases headOk
  | ok out =>
    simp only [Functor.map, Except.map, Except.ok.injEq] at headOk
    subst headOk
    exact fun attestation member =>
      Array.mem_toList_iff.mp (mem_of_filterM_ok outOk (by simpa using member))

/-- An amount at one position, summed over the first positions, counts at most once. -/
private theorem sum_range_ite_le (n position amount : Nat) :
    ((List.range n).map fun j => if position = j then amount else 0).sum ≤ amount := by
  by_cases h : position < n <;>
    simp [sum_map_ite_eq_sum_filter, eq_comm (a := position), List.filter_eq, h]

/-- The inclusion shares, summed over the first positions, are at most their base rewards. -/
private theorem sum_range_shares_le (n : Nat) :
    -- The bound holds for every list of shares, each an attester, its vote and a base reward.
    ∀ shares : List (ValidatorIndex × PendingAttestation preset × Gwei),
      -- The sum runs over the first `n` positions, and over the shares at each position.
      ((List.range n).map fun j => (shares.map fun share =>
        -- The proposer of the vote takes the base reward divided by the proposer quotient.
        (if share.2.1.proposerIndex.toNat = j then
          share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0) +
        -- The attester takes the rest of the base reward divided by the inclusion delay.
        if share.1.toNat = j then
          (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
            share.2.1.inclusionDelay.toNat else 0).sum).sum ≤
        -- That sum is at most the sum of the base rewards of the shares.
        (shares.map fun share => share.2.2.toNat).sum
  | [] => by simp
  | share :: rest => by
    have later := sum_range_shares_le n rest
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add, List.sum_map_add]
    have first := sum_range_ite_le n share.2.1.proposerIndex.toNat
      (share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat)
    have second := sum_range_ite_le n share.1.toNat
      ((share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
        share.2.1.inclusionDelay.toNat)
    have rest := Nat.div_le_self
      (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat)
      share.2.1.inclusionDelay.toNat
    have part := Nat.div_le_self share.2.2.toNat preset.PROPOSER_REWARD_QUOTIENT.toNat
    -- The proposer part and the attester part of a share together are at most its base reward.
    omega

/-- Before Altair, four times the inclusion rewards are at most the source signers' weights. -/
private theorem four_mul_inclusionRewards_le
    -- The fork is before Altair, and the inclusion rewards and penalties.
    (before : fork < .altair)
    {rewards penalties : Array Gwei}
    -- The inclusion rewards and penalties are `rewards` and `penalties`.
    (computed : getInclusionDelayDeltas config state before = .ok { rewards, penalties })
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes and their unslashed signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`, and `n` is a count of positions.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters) (n : Nat) :
    -- Four times the rewards at the first `n` positions are at most the weights of the signers.
    4 * ((List.range n).map fun j => (rewards.getD j 0).toNat).sum ≤
      -- A weight is the effective balance times the factor, over the root of the total.
      (attesters.map fun index => ((state.validators.data[index.toNat]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat /
          Nat.sqrt total.toNat).sum := by
  obtain ⟨-, attestations', signers, attesters', total', matching', signersOk, among, active',
    shares, named, facts, entries⟩ := getInclusionDelayDeltas_getD before computed
  obtain rfl : attestations = attestations' := Except.ok.inj (matching.symm.trans matching')
  obtain rfl : total = total' := Except.ok.inj (active.symm.trans active')
  have listed' : getUnslashedAttestingIndices config state attestations = .ok attesters' := by
    unfold getUnslashedAttestingIndices
    rw [signersOk]
    exact among
  obtain rfl : attesters = attesters' := Except.ok.inj (listed.symm.trans listed')
  have summed := sum_range_shares_le (preset := preset) n shares
  rw [← funext entries] at summed
  subst named
  rw [List.map_map]
  refine Nat.le_trans (Nat.mul_le_mul_left 4 summed) ?_
  rw [← sum_map_mul_left]
  exact sum_map_le_sum_map fun share member =>
    four_mul_getBaseReward_le before (facts share member).2.1

/-- The weights of the listed validators, summed over the registry, are at most their total.

The weight is the effective balance times the factor, over some root. -/
private theorem sum_range_weights_le (within : state.RegistryWithinLimit)
    {attesters : List ValidatorIndex} {attestingBalance : Gwei}
    (weighed : getTotalBalance state attesters = .ok attestingBalance) (root : Nat) :
    ((List.range state.validators.data.size).map fun j =>
      if j.toUInt64 ∈ attesters then ((state.validators.data[j]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root
      else 0).sum ≤ attestingBalance.toNat * preset.BASE_REWARD_FACTOR.toNat / root := by
  obtain ⟨-, small, balance⟩ := getTotalBalance_ok_iff.mp weighed
  have covers : sumMarked state.validators.data
      (markIndices state.validators.data.size attesters) ≤ attestingBalance.toNat := by
    rw [balance, UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact Nat.le_max_right _ _
  rw [sumMarked_eq_sum] at covers
  refine Nat.le_trans (sum_map_le_sum_map (g := fun j =>
    (if ((markIndices state.validators.data.size attesters)[j]?).getD false then
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 else 0) *
        preset.BASE_REWARD_FACTOR.toNat / root) fun j member => ?_) ?_
  · have marked := markIndices_getD_iff within.indexable (List.mem_range.mp member) attesters
    rw [Array.getD_eq_getD_getElem?] at marked
    by_cases listed : j.toUInt64 ∈ attesters
    · simp [listed, marked.mpr listed]
    · simp [listed]
  · refine Nat.le_trans (sum_map_div_le _ _ _) (Nat.div_le_div_right ?_)
    rw [sum_map_mul_right]
    exact Nat.mul_le_mul_right _ covers

/-- The weights of the unslashed signers sum to their weights read over the registry. -/
private theorem sum_weights_eq
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Some votes and their unslashed signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    -- The unslashed signers of the votes are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    {attestingBalance : Gwei}
    -- Their total balance succeeds, and `root` is any divisor.
    (weighed : getTotalBalance state attesters = .ok attestingBalance) (root : Nat) :
    -- The weights of the signers, summed over the list of signers.
    (attesters.map fun index => ((state.validators.data[index.toNat]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root).sum =
      -- They equal the weights of the listed positions, summed over the registry.
      ((List.range state.validators.data.size).map fun j =>
        if j.toUInt64 ∈ attesters then ((state.validators.data[j]?).map
          (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root
        else 0).sum := by
  obtain ⟨inside, -, -⟩ := getTotalBalance_ok_iff.mp weighed
  have distinct : (attesters.map UInt64.toNat).Nodup := by
    unfold getUnslashedAttestingIndices at listed
    obtain ⟨_, -, among⟩ := bind_ok_iff.mp listed
    exact unslashedAmong_nodup among
  -- A position with a nonzero weight names a validator of the registry.
  have named : ∀ j, (if j.toUInt64 ∈ attesters then ((state.validators.data[j]?).map
      (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root
      else 0) ≠ 0 → j < state.validators.data.size := by
    intro j nonzero
    by_contra outside
    rw [Array.getElem?_eq_none (by omega)] at nonzero
    simp at nonzero
  have mapped : (attesters.map fun index => ((state.validators.data[index.toNat]?).map
      (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root) =
      (attesters.map UInt64.toNat).map fun j => ((state.validators.data[j]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat / root := by
    rw [List.map_map]
    rfl
  rw [mapped, ← sum_map_eq_of_nodup distinct List.nodup_range ?_ ?_]
  · congr 1
    refine List.map_congr_left fun j member => ?_
    obtain ⟨index, held, rfl⟩ := List.mem_map.mp member
    have same : index.toNat.toUInt64 = index := by
      rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]
    rw [same, ite_eq_left held]
  · intro j nonzero
    have below := named j nonzero
    have listedHere : j.toUInt64 ∈ attesters := by
      by_contra absent
      simp [absent] at nonzero
    exact List.mem_map.mpr ⟨j.toUInt64, listedHere, toNat_toUInt64_of_lt within below⟩
  · exact fun j nonzero => List.mem_range.mpr (named j nonzero)

/-- Before Altair, four times the reward of a vote that matches the source is at most a weight. -/
private theorem four_mul_componentReward_le_of_subset
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The votes of one kind, the source votes, and the rewards and penalties of that kind.
    {fewer attestations : Array (PendingAttestation preset)} {rewards penalties : Array Gwei}
    -- The rewards and penalties of the votes `fewer` are `rewards` and `penalties`.
    (computed : getAttestationComponentDeltas config state fewer = .ok { rewards, penalties })
    -- Each of those votes is a source vote.
    (sub : ∀ attestation ∈ fewer, attestation ∈ attestations)
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The unslashed signers of the source and their balance.
    {attesters : List ValidatorIndex} {attestingBalance : Gwei}
    -- The unslashed signers of the source votes are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- Their total balance is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold no more balance than is active.
    (kept : attestingBalance ≤ total)
    -- The position `j` is a position of the registry.
    {j : Nat} (inside : j < state.validators.data.size) :
    -- Four times the reward at `j` is at most its weight if it signed the source, else zero.
    4 * (rewards.getD j 0).toNat ≤
      -- The weight is its effective balance times the factor, over the root of the active balance.
      if j.toUInt64 ∈ attesters then ((state.validators.data[j]?).map
        (·.effectiveBalance.toNat)).getD 0 * preset.BASE_REWARD_FACTOR.toNat /
          Nat.sqrt total.toNat else 0 := by
  obtain ⟨-, few, fewBalance, -, fewListed, fewWeighed, -⟩ :=
    getAttestationComponentDeltas_getD within.indexable computed
  have among := mem_getUnslashedAttestingIndices_of_subset sub fewListed listed
  have lighter := getTotalBalance_le_of_subset weighed among fewWeighed
  refine Nat.le_trans (four_mul_componentReward_le before within computed active fewListed
    fewWeighed (UInt64.le_trans lighter kept) inside) ?_
  by_cases signed : j.toUInt64 ∈ few
  · rw [ite_eq_left signed, ite_eq_left (among _ signed)]
  · rw [ite_eq_right signed]
    exact Nat.zero_le _

/-- Before Altair, the attestation rewards over the registry sum to at most the issuance bound. -/
private theorem sum_attestationRewards_le
    -- A configuration, and the fork is before Altair.
    {config : Config} (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is above zero, and the attestation rewards and penalties.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) {rewards penalties : Array Gwei}
    -- The attestation rewards and penalties are `rewards` and `penalties`.
    (computed : getAttestationDeltas config state before = .ok { rewards, penalties })
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes, their unslashed signers and the balance of those signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold no more balance than is active.
    (kept : attestingBalance ≤ total) :
    -- The rewards over the registry sum to at most the issuance bound.
    ((List.range state.validators.data.size).map fun j => (rewards.getD j 0).toNat).sum ≤
      preset.epochIssuanceBeforeAltair total.toNat := by
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, ⟨targetRewards, targetPenalties⟩,
    ⟨headRewards, headPenalties⟩, ⟨inclusionRewards, inclusionPenalties⟩, inactivity, sourceOk,
    targetOk, headOk, inclusionOk, inactivityOk, entries⟩ :=
    getAttestationDeltas_getD before computed
  have sourceDeltas :
      getAttestationComponentDeltas config state attestations =
          .ok { rewards := sourceRewards, penalties := sourcePenalties } := by
    unfold getSourceDeltas at sourceOk
    rw [matching] at sourceOk
    exact sourceOk
  unfold getTargetDeltas at targetOk
  obtain ⟨target, targetMatching, targetDeltas⟩ := bind_ok_iff.mp targetOk
  unfold getHeadDeltas at headOk
  obtain ⟨head, headMatching, headDeltas⟩ := bind_ok_iff.mp headOk
  -- The target and head votes are among the source votes.
  have targetSub := mem_of_getMatchingTargetAttestations before matching targetMatching
  have headSub := mem_of_getMatchingHeadAttestations before targetMatching headMatching
  -- A matching signer earns at most one base reward for each of its source, target and head.
  --
  -- In a leak such a vote earns exactly one base reward, with no assumption.
  --
  -- The inactivity penalties pay no rewards.
  --
  -- Each validator earns at most three weights for its votes.
  have votes : ∀ j ∈ List.range state.validators.data.size,
      4 * (rewards.getD j 0).toNat ≤ 3 * (if j.toUInt64 ∈ attesters then
        ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 *
          preset.BASE_REWARD_FACTOR.toNat / Nat.sqrt total.toNat else 0) +
        4 * (inclusionRewards.getD j 0).toNat := by
    intro j member
    have inside := List.mem_range.mp member
    have source := four_mul_componentReward_le_of_subset before within sourceDeltas
      (fun _ held => held) active listed weighed kept inside
    have target := four_mul_componentReward_le_of_subset before within targetDeltas targetSub
      active listed weighed kept inside
    have head := four_mul_componentReward_le_of_subset before within headDeltas
      (fun attestation held => targetSub attestation (headSub attestation held))
      active listed weighed kept inside
    have sum := (entries j inside).1
    simp only at sum
    omega
  have summed := sum_map_le_sum_map votes
  rw [List.sum_map_add, sum_map_mul_left, sum_map_mul_left, sum_map_mul_left] at summed
  -- Its inclusion pays at most one more base reward, shared between it and the proposer.
  --
  -- So each signer brings at most four base rewards.
  have inclusion := four_mul_inclusionRewards_le before inclusionOk active matching listed
    state.validators.data.size
  rw [sum_weights_eq within listed weighed] at inclusion
  -- Together they are at most its effective balance times the factor, over the root of the total.
  have weights := sum_range_weights_le within weighed (Nat.sqrt total.toNat)
  have positive : 0 < total.toNat := Nat.lt_of_lt_of_le increment
    (UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok active)))
  have heavier : attestingBalance.toNat * preset.BASE_REWARD_FACTOR.toNat /
      Nat.sqrt total.toNat ≤ total.toNat * preset.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt total.toNat :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp kept))
  -- So the rise is at most the base reward factor times two more than the root of the total.
  have issuance := mul_div_sqrt_le positive preset.BASE_REWARD_FACTOR.toNat
  unfold Preset.epochIssuanceBeforeAltair
  omega

/-- Before Altair, the rewards and penalties raise a measure by at most the issuance bound. -/
theorem processRewardsAndPenalties_measure_le_of_lt_altair
    -- A configuration and a measure of states.
    {config : Config}
    {measure : BeaconState preset fork → Nat}
    -- The deltas raise the measure by at most their rewards.
    (raise : DeltasRaise measure)
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes, their unslashed signers and the balance of those signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold at most the active balance, an assumption that exits can break.
    (kept : attestingBalance ≤ total) :
    -- The measure rises by at most the issuance bound at the total active balance.
    measure after ≤ measure state + preset.epochIssuanceBeforeAltair total.toNat := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [processRewardsAndPenalties, genesis, notAltair, ↓reduceIte, ↓reduceDIte,
    bind_ok_iff] at computed
  obtain ⟨⟨rewards, penalties⟩, found, applied⟩ := computed
  have raised := raise.foldlM_applyDeltas_le (indices := List.range _) applied
  simp only at raised
  have bounded := sum_attestationRewards_le before within increment found active matching
    listed weighed kept
  omega

/-- Before Altair, the rewards and penalties raise the balances by at most the issuance bound. -/
theorem processRewardsAndPenalties_balanceSum_le_of_lt_altair
    -- A configuration.
    {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes, their unslashed signers and the balance of those signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold at most the active balance, an assumption that exits can break.
    (kept : attestingBalance ≤ total) :
    -- The sum of the balances rises by at most the issuance bound at the total active balance.
    balanceSum after ≤ balanceSum state + preset.epochIssuanceBeforeAltair total.toNat :=
  processRewardsAndPenalties_measure_le_of_lt_altair deltasRaise_balanceSum before within increment
    computed active matching listed weighed kept

/-- Before Altair, the steps after the rewards never raise the sum of the balances.

There are no pending deposits before Electra, and the rotation of the votes keeps the balances. -/
private theorem balanceSum_le_of_tail {config : Config} {checks : SignatureChecks}
    (before : fork < .altair)
    (trace : EpochTrace (action config checks) (stagesAfter .rewards) state after) :
    balanceSum after ≤ balanceSum state := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have notElectra : ¬ .pectra ≤ fork := fun h => notAltair (Nat.le_trans (by decide) h)
  have noDeposits : ∀ other : BeaconState preset fork, pendingDepositSum other = 0 := fun _ => by
    simp [pendingDepositSum, notElectra]
  -- Without pending deposits, a step that raises no supply raises no sum of the balances.
  have lowered {a b : BeaconState preset fork}
      (raised : balanceSum b + pendingDepositSum b ≤ balanceSum a + pendingDepositSum a) :
      balanceSum b ≤ balanceSum a := by
    rw [noDeposits, noDeposits] at raised
    exact raised
  obtain ⟨ready, updated, head, updatedOk, last⟩ :=
    trace.cut_after (last := .effectiveBalances) (by decide)
  have first := head.transport (fun first second => balanceSum second ≤ balanceSum first)
    (fun _ => Nat.le_refl _) (fun one two => Nat.le_trans two one)
    fun _ member _ _ ok => lowered (supply_le_of_mem_stagesBetween member ok)
  have update := lowered (supply_le_of_action (by simp) updatedOk)
  -- The stages after the effective balance updates keep the balances.
  have rest : balanceSum after ≤ balanceSum updated :=
    Nat.le_of_eq (balanceSum_eq_of_balances (EpochTrace.records (by decide) last).2.1)
  exact Nat.le_trans rest (Nat.le_trans update first)

/-- Justification and finalization keep every field that the rewards read before Altair. -/
private theorem processJustificationAndFinalization_rewardFields
    -- Justification and finalization take `state` to `after`.
    (computed : processJustificationAndFinalization config state = .ok after) :
    -- The registry and the slot stay.
    after.validators = state.validators ∧ after.slot = state.slot ∧
      -- The balances and the mixes stay.
      after.balances = state.balances ∧ after.randaoMixes = state.randaoMixes ∧
      -- The pending votes of both recent epochs stay.
      after.previousEpochAttestations = state.previousEpochAttestations ∧
      after.currentEpochAttestations = state.currentEpochAttestations ∧
      -- The flags of both recent epochs stay.
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation := by
  rw [processJustificationAndFinalization_eq computed]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two states with the same registry and mixes have the same unslashed signers of any votes. -/
private theorem getUnslashedAttestingIndices_congr {other : BeaconState preset fork}
    (validators : other.validators = state.validators)
    (mixes : other.randaoMixes = state.randaoMixes)
    (attestations : Array (PendingAttestation preset)) :
    getUnslashedAttestingIndices config other attestations =
      getUnslashedAttestingIndices config state attestations := by
  have committees : ∀ slot index,
      getBeaconCommittee config other slot index = getBeaconCommittee config state slot index :=
    fun slot index => CommitteesKept.of_eq Iff.rfl (congrArg (·.data) validators)
      (congrArg (·.elements) mixes) _ slot index rfl
  have pending : getPendingAttestingIndices config other =
    getPendingAttestingIndices config state :=
    funext fun attestation => by simp only [getPendingAttestingIndices, committees]
  simp only [getUnslashedAttestingIndices, unslashedAmong, pending, getValidator, validators]

/-- Before Altair, the first three steps of the epoch raise a measure by at most the bound. -/
theorem measure_le_of_head_of_lt_altair
    -- A configuration, the signature checks, and a measure of states.
    {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat}
    -- The deltas raise the measure by at most their rewards.
    (raise : DeltasRaise measure)
    -- The measure reads only the registry, the balances and the queue.
    (reads : ReadsSupply measure)
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The total active balance of the state before the epoch is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes, their unslashed signers and the balance of those signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold at most the active balance, an assumption that exits can break.
    (kept : attestingBalance ≤ total)
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The measure rises by at most the issuance bound at the total active balance.
    measure after ≤ measure state + preset.epochIssuanceBeforeAltair total.toNat := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have justifiedEq : processJustificationAndFinalization config state = .ok justified :=
    action_cases.mp justifiedOk
  have scoredEq := action_cases.mp scoredOk
  simp only [Edge, notAltair, ↓reduceDIte] at scoredEq
  subst scoredEq
  have rewardedEq : processRewardsAndPenalties config justified = .ok after :=
    action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, which the rewards do not read.
  obtain ⟨validators, slot, balances, mixes, previousVotes, currentVotes, previousFlags,
    currentFlags⟩ := processJustificationAndFinalization_rewardFields justifiedEq
  have pending : justified.pendingDeposits = state.pendingDeposits := by
    rw [processJustificationAndFinalization_eq justifiedEq]
  obtain ⟨activeSame, totalSame, -, previousSame⟩ :=
    rewardReads_congr validators slot previousFlags currentFlags
  have matchingSame : getMatchingSourceAttestations justified before
      (getPreviousEpoch justified) = .ok attestations := by
    rw [previousSame, ← matching]
    unfold getMatchingSourceAttestations getCurrentEpoch
    rw [slot, previousVotes, currentVotes, previousSame]
  have raised := processRewardsAndPenalties_measure_le_of_lt_altair raise before
    (by unfold BeaconState.RegistryWithinLimit; rw [validators]; exact within) increment
    rewardedEq (activeSame.trans active) matchingSame
    ((getUnslashedAttestingIndices_congr validators mixes attestations).trans listed)
    ((totalSame attesters).trans weighed) kept
  rw [reads validators balances pending] at raised
  exact raised

/-- Before Altair, the epoch transition raises the sum of the balances by at most the bound. -/
theorem processEpoch_supply_le_of_lt_altair
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is above zero.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The total active balance of the state before the epoch is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The source votes, their unslashed signers and the balance of those signers.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The source signers hold at most the active balance, an assumption that exits can break.
    (kept : attestingBalance ≤ total)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The sum of the balances rises by at most the issuance bound at the total active balance.
    balanceSum after ≤ balanceSum state + preset.epochIssuanceBeforeAltair total.toNat := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  -- The other steps keep or lower the balances.
  --
  -- There are no pending deposits before Electra, so the sum of the balances is the supply.
  have lowered := balanceSum_le_of_tail before tail
  -- Justification, the update of the scores and the rewards raise it by at most the bound.
  have raised := measure_le_of_head_of_lt_altair deltasRaise_balanceSum
    (fun _ balances _ => balanceSum_eq_of_balances balances) before within increment active
    matching listed weighed kept (head.snoc rewardedOk)
  omega

/-- Before Altair, without pending attestations, the signers hold no more balance than is active. -/
theorem attestingBalance_le_of_empty
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The previous epoch has no pending attestations.
    (previousEmpty : (state.previousEpochAttestations before).data = #[])
    -- The current epoch has none, as in the first epoch the previous one is the current.
    (currentEmpty : (state.currentEpochAttestations before).data = #[])
    -- The source votes, their unslashed signers, their balance and the total active balance.
    {attestations : Array (PendingAttestation preset)} {attesters : List ValidatorIndex}
    {attestingBalance total : Gwei}
    -- The source votes of the previous epoch are `attestations`.
    (matching :
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations)
    -- Their unslashed signers are `attesters`.
    (listed : getUnslashedAttestingIndices config state attestations = .ok attesters)
    -- The total balance of the signers is `attestingBalance`.
    (weighed : getTotalBalance state attesters = .ok attestingBalance)
    -- The total active balance is `total`.
    (active : getTotalActiveBalance state = .ok total) :
    -- The balance of the signers is at most the total active balance.
    attestingBalance ≤ total := by
  -- Without a signer the total is the floor of one increment, which the active balance has.
  have none : attestations = #[] := by
    unfold getMatchingSourceAttestations at matching
    rw [bind_ok_iff] at matching
    obtain ⟨_, -, matching⟩ := matching
    simp only [pure, Except.pure, Except.ok.injEq] at matching
    rw [← matching]
    split
    · exact currentEmpty
    · exact previousEmpty
  subst none
  have nobody : attesters = [] := by
    simp only [getUnslashedAttestingIndices, unslashedAmong, List.mapM_nil,
      pure, Except.pure, bind, Except.bind, List.flatten_nil] at listed
    refine List.eq_nil_iff_forall_not_mem.mpr fun index member => ?_
    have := mem_sortedSet.mp (mem_of_filterM_ok listed member)
    simp at this
  subst nobody
  obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have zero : sumMarked state.validators.data
      (markIndices state.validators.data.size []) = 0 := by
    rw [sumMarked_eq_sum]
    refine List.sum_eq_zero fun term member => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp member
    simp only [getElem?_markIndices]
    split_ifs <;> simp_all
  rw [zero, UInt64.max_def]
  split
  · simp
  · exact le_getTotalBalance (getTotalActiveBalance_ok active)

end EthLib.Consensus
