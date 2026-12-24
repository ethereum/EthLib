module

public import EthLib.Consensus.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.BeaconApi.Registries
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.Transition.BlockRewards
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.ProposerBalance
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.RewardsBeforeAltair
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: the rewards answers of the Beacon API

This file proves what the attestation, sync committee and block rewards of the Beacon API answer.

It also proves how each part moves a balance.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {state : BeaconState preset fork} {config : Config}

/-- A checked run over deltas moves a balance by the rewards minus the penalties. -/
private theorem foldlM_toNat (i : Nat) :
    -- The deltas, the balance at the start and the balance at the end.
    ∀ (deltas : List RewardsAndPenalties) (balance result : Gwei),
      -- Each step adds the reward at `i` without overflow, then takes the penalty at `i` off.
      deltas.foldlM (fun balance delta => (Uint64.addChecked balance (delta.rewards.getD i 0)).map
          fun raised => Uint64.saturatingSub raised (delta.penalties.getD i 0)) balance =
        Except.ok result →
      -- The balance covers the penalties of all the deltas, so no step stops at zero.
      (deltas.map fun delta => (delta.penalties.getD i 0).toNat).sum ≤ balance.toNat →
      -- The end balance is the start balance plus the rewards minus the penalties.
      (result.toNat : Int) = balance.toNat +
        (deltas.map fun delta => (delta.rewards.getD i 0).toNat).sum -
          (deltas.map fun delta => (delta.penalties.getD i 0).toNat).sum := by
  intro deltas balance result run covered
  -- With every penalty covered, nothing goes unpaid in the balance equation of the run.
  have equation := unpaidPenalty_balance balance.toNat
    (deltas.map fun delta => ((delta.rewards.getD i 0).toNat, (delta.penalties.getD i 0).toNat))
  rw [← toNat_foldlM_addChecked_saturatingSub run, unpaidPenalty_eq_zero_of_sum_le
    (by simpa [List.map_map, Function.comp_def] using covered)] at equation
  simp only [List.map_map, Function.comp_def] at equation
  omega

/-- A net delta exists exactly when both entries exist, and it is the reward minus the penalty. -/
theorem netDelta_ok_iff {deltas : RewardsAndPenalties} {i : Nat} {value : Int} :
    netDelta deltas i = .ok value ↔ i < deltas.rewards.size ∧ i < deltas.penalties.size ∧
      value = (deltas.rewards.getD i 0).toNat - ((deltas.penalties.getD i 0).toNat : Int) := by
  simp only [netDelta, liftAccessor_ok, bind_ok_iff, exists_rewardEntry (0 : Gwei),
    pure, Except.pure, Except.ok.injEq]
  rw [eq_comm (a := value)]

private theorem netDelta_value {deltas : RewardsAndPenalties} {i : Nat} {value : Int}
    (computed : netDelta deltas i = .ok value) :
    value = (deltas.rewards.getD i 0).toNat - ((deltas.penalties.getD i 0).toNat : Int) :=
  (netDelta_ok_iff.mp computed).2.2

private theorem rewardEntry_value {entries : Array Gwei} {i : Nat} {value : Gwei}
    (computed : rewardEntry entries i = .ok value) : entries.getD i 0 = value := by
  rw [Array.getD_eq_getD_getElem?, rewardEntry_ok_iff.mp computed, Option.getD_some]

/-! ## The validators of the answer

The attestation rewards name each requested validator once, in order of index.
-/

/-- The answer names the validators that the request selects, once each and in that order. -/
theorem attestationRewards_indices {config : Config} {ids : List ValidatorId}
    {entries : List AttestationRewards}
    (answered : attestationRewards config state ids = .ok entries) :
    entries.map (·.validatorIndex) = selectValidators state ids := by
  unfold attestationRewards at answered
  by_cases altair : .altair ≤ fork
  · simp only [altair, ↓reduceDIte, bind_ok_iff] at answered
    obtain ⟨_, _, _, _, mapped⟩ := answered
    refine (map_of_mapM_ok (p := AttestationRewards.validatorIndex) (q := id) ?_ mapped).trans
      (List.map_id _)
    intro index entry row
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at row
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := row
    rfl
  · simp only [altair, ↓reduceDIte, bind_ok_iff] at answered
    obtain ⟨_, _, _, _, _, _, _, _, _, _, mapped⟩ := answered
    refine (map_of_mapM_ok (p := AttestationRewards.validatorIndex) (q := id) ?_ mapped).trans
      (List.map_id _)
    intro index entry row
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at row
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := row
    rfl

/-- Each validator of the answer is one that the request selects. -/
private theorem mem_selectValidators_of_answered {config : Config} {ids : List ValidatorId}
    {entries : List AttestationRewards}
    (answered : attestationRewards config state ids = .ok entries)
    {entry : AttestationRewards} (member : entry ∈ entries) :
    entry.validatorIndex ∈ selectValidators state ids := by
  rw [← attestationRewards_indices answered]
  exact List.mem_map_of_mem member

/-! ## Each part

Each part is the reward minus the penalty of the deltas of its kind.

Before Altair the inclusion part is the attester's own part of the inclusion deltas.
-/

/-- From Altair, each part of the rewards of a validator is the net delta of its kind. -/
theorem attestationRewards_parts_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {flags : List RewardsAndPenalties} {inactivity : RewardsAndPenalties}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The deltas of the three flags are `flags`, in the order of the transition.
    (flagged : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
      (getFlagIndexDeltas state altair) = .ok flags)
    -- The inactivity deltas are `inactivity`.
    (penalized : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -- The source part is the net delta of the first flag, the source flag.
    netDelta (flags.getD 0 { rewards := #[], penalties := #[] }) entry.validatorIndex.toNat =
        .ok entry.source ∧
      -- The target part is the net delta of the second flag, the target flag.
      netDelta (flags.getD 1 { rewards := #[], penalties := #[] }) entry.validatorIndex.toNat =
          .ok entry.target ∧
      -- The head part is the net delta of the third flag, the head flag.
      netDelta (flags.getD 2 { rewards := #[], penalties := #[] }) entry.validatorIndex.toNat =
          .ok entry.head ∧
      -- There is no inclusion part.
      entry.inclusionDelay = none ∧
      -- The inactivity part is the net delta of the inactivity deltas.
      netDelta inactivity entry.validatorIndex.toNat = .ok entry.inactivity := by
  simp only [attestationRewards, altair, ↓reduceDIte, bind_ok_iff] at answered
  obtain ⟨inactivity', inactivityOk, flags', flagsOk, mapped⟩ := answered
  obtain rfl := Except.ok.inj (inactivityOk.symm.trans penalized)
  obtain rfl := Except.ok.inj (flagged.symm.trans flagsOk)
  have length : flags.length = 3 := by
    rw [mapM_ok_length flagged]
    simp [PARTICIPATION_FLAG_WEIGHTS]
  obtain ⟨source, target, head, rfl⟩ : ∃ source target head, flags = [source, target, head] := by
    match flags, length with
    | [source, target, head], _ => exact ⟨source, target, head, rfl⟩
  obtain ⟨index, _, row⟩ := mapM_ok_mem mapped entry member
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at row
  obtain ⟨_, headOk, _, targetOk, _, sourceOk, _, inactivityOk, rfl⟩ := row
  exact ⟨sourceOk, targetOk, headOk, rfl, inactivityOk⟩

/-- Before Altair, each part of the rewards of a validator is the net delta of its kind. -/
theorem attestationRewards_parts_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {source target head inactivity : RewardsAndPenalties} {inclusion : Array Gwei}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The source deltas are `source`.
    (sourced : getSourceDeltas config state before = .ok source)
    -- The target deltas are `target`.
    (targeted : getTargetDeltas config state before = .ok target)
    -- The head deltas are `head`.
    (headed : getHeadDeltas config state before = .ok head)
    -- The attesters' own parts of the inclusion deltas are `inclusion`.
    (included : attesterInclusionRewards config state before = .ok inclusion)
    -- The inactivity deltas are `inactivity`.
    (penalized : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -- The source part is the net delta of the source deltas.
    netDelta source entry.validatorIndex.toNat = .ok entry.source ∧
      -- The target part is the net delta of the target deltas.
      netDelta target entry.validatorIndex.toNat = .ok entry.target ∧
      -- The head part is the net delta of the head deltas.
      netDelta head entry.validatorIndex.toNat = .ok entry.head ∧
      -- The inclusion part is the attester's own inclusion reward.
      entry.inclusionDelay = some (inclusion.getD entry.validatorIndex.toNat 0) ∧
      -- The inactivity part is the net delta of the inactivity deltas.
      netDelta inactivity entry.validatorIndex.toNat = .ok entry.inactivity := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [attestationRewards, notAltair, ↓reduceDIte, bind_ok_iff] at answered
  obtain ⟨inactivity', inactivityOk, source', sourceOk, target', targetOk, head', headOk,
    inclusion', inclusionOk, mapped⟩ := answered
  obtain rfl := Except.ok.inj (inactivityOk.symm.trans penalized)
  obtain rfl := Except.ok.inj (sourceOk.symm.trans sourced)
  obtain rfl := Except.ok.inj (targetOk.symm.trans targeted)
  obtain rfl := Except.ok.inj (headOk.symm.trans headed)
  obtain rfl := Except.ok.inj (inclusionOk.symm.trans included)
  obtain ⟨index, _, row⟩ := mapM_ok_mem mapped entry member
  simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at row
  obtain ⟨_, headOk, _, targetOk, _, sourceOk, _, read, _, inactivityOk, rfl⟩ := row
  exact ⟨sourceOk, targetOk, headOk, congrArg some (rewardEntry_value read).symm, inactivityOk⟩

/-- A fold whose steps each add an amount to the entries adds the sum of those amounts. -/
private theorem foldlM_getD_sum {α : Type} {step : Array Gwei → ValidatorIndex →
      Except TransitionError (Array Gwei)} {key : α → ValidatorIndex} (amount : α → Nat → Nat) :
    ∀ (items : List α) (start result : Array Gwei),
      (∀ item ∈ items, ∀ rewards next, step rewards (key item) = .ok next →
        ∀ j, (next.getD j 0).toNat = (rewards.getD j 0).toNat + amount item j) →
      (items.map key).foldlM step start = .ok result →
      ∀ j, (result.getD j 0).toNat = (start.getD j 0).toNat + (items.map (amount · j)).sum
  | [], start, result, _, computed => by
    simp only [List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | item :: rest, start, result, added, computed => by
    rw [List.map_cons, List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, folded⟩ := computed
    intro j
    rw [foldlM_getD_sum amount rest middle result
      (fun other member => added other (List.mem_cons_of_mem _ member)) folded j,
      added item List.mem_cons_self start middle stepped j, List.map_cons, List.sum_cons,
      Nat.add_assoc]

/-- Before Altair, the inclusion deltas are the attesters' own parts plus the proposer shares. -/
theorem attesterInclusionRewards_split
    -- The fork is before Altair.
    (before : fork < .altair)
    {rewards penalties parts : Array Gwei}
    -- The inclusion deltas are `rewards` and `penalties`.
    (inclusion : getInclusionDelayDeltas config state before = .ok { rewards, penalties })
    -- The attesters' own parts of the inclusion deltas are `parts`.
    (own : attesterInclusionRewards config state before = .ok parts) :
    -- Some attestations, their signers, the attesters among them and a total balance exist.
    ∃ attestations signers attesters total,
      -- The attestations are the matching source attestations of the previous epoch.
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations ∧
      -- The signers are the attesting validators of each of them.
      attestations.toList.mapM (getPendingAttestingIndices config state) = .ok signers ∧
      -- The attesters are the unslashed signers.
      unslashedAmong state signers = .ok attesters ∧
      -- The total is the total active balance.
      getTotalActiveBalance state = .ok total ∧
      -- Each attester has a share: its index, an attestation and a base reward.
      ∃ shares : List (ValidatorIndex × PendingAttestation preset × Gwei),
        -- The shares name the attesters, in their order.
        shares.map (·.1) = attesters ∧
        -- The attestation of a share is the earliest inclusion of its attester.
        (∀ share ∈ shares, (earliestInclusions state.validators.data.size
            (attestations.zip signers.toArray)).getD share.1.toNat none = some share.2.1 ∧
          -- The base reward of a share is that of its attester.
          getBaseReward state total share.1 = .ok share.2.2 ∧
          -- The inclusion delay of that attestation is not zero.
          share.2.1.inclusionDelay ≠ 0) ∧
        -- The attester earns its base reward less the proposer share, divided by the delay.
        ∀ j, (parts.getD j 0).toNat = (shares.map fun share =>
            if share.1.toNat = j then
              (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
                share.2.1.inclusionDelay.toNat else 0).sum ∧
          -- The proposer of that inclusion earns the proposer share of the attester's base reward.
          (rewards.getD j 0).toNat = (parts.getD j 0).toNat + (shares.map fun share =>
            if share.2.1.proposerIndex.toNat = j then
              share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat else 0).sum := by
  obtain ⟨_, attestations, signers, attesters, total, attestationsOk, signersOk, attestersOk,
    totalOk, shares, named, facts, sums⟩ := getInclusionDelayDeltas_getD before inclusion
  simp only [attesterInclusionRewards, bind_ok_iff, liftAccessor_ok] at own
  obtain ⟨attestations', attestationsOk', signers', signersOk', attesters', attestersOk',
    total', totalOk', folded⟩ := own
  obtain rfl := Except.ok.inj (attestationsOk.symm.trans attestationsOk')
  obtain rfl := Except.ok.inj (signersOk.symm.trans signersOk')
  obtain rfl := Except.ok.inj (attestersOk.symm.trans attestersOk')
  obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
  rw [← named] at folded
  have own := foldlM_getD_sum (key := fun share => share.1) (fun share j =>
      if share.1.toNat = j then
        (share.2.2.toNat - share.2.2.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
          share.2.1.inclusionDelay.toNat else 0) shares _ parts
    (fun share member rewards next stepped j => by
      obtain ⟨found, based, nonzero⟩ := facts share member
      simp only [Array.getD_eq_getD_getElem?, Option.getD_eq_iff, getElem?_eq_none_iff, not_lt,
        reduceCtorEq, and_false, or_false] at found
      simp only [found, based, liftAccessor_ok, bind_ok_iff, Except.ok.injEq,
        exists_eq_left'] at stepped
      obtain ⟨reward, rewardOk, added⟩ := stepped
      rw [addDelta_getD added, (inclusionAttesterReward_ok_iff.mp rewardOk).2.2]) folded
  refine ⟨attestations, signers, attesters, total, attestationsOk, signersOk, attestersOk,
    totalOk, shares, named, facts, fun j => ⟨?_, ?_⟩⟩
  · rw [own j, replicate_getD_zero, UInt64.toNat_zero, Nat.zero_add]
  · rw [sums j, own j, replicate_getD_zero, UInt64.toNat_zero, Nat.zero_add, List.sum_map_add,
      Nat.add_comm]

/-- Before Altair, the inclusion part of a validator is at most its inclusion deltas. -/
theorem attestationRewards_inclusionDelay_le_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair) {ids : List ValidatorId} {entries : List AttestationRewards}
    {inclusionRewards inclusionPenalties : Array Gwei}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The inclusion deltas are `inclusionRewards` and `inclusionPenalties`.
    (included : getInclusionDelayDeltas config state before =
        .ok { rewards := inclusionRewards, penalties := inclusionPenalties })
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -- Its inclusion part is at most its reward in the inclusion deltas.
    (entry.inclusionDelay.getD 0).toNat ≤
      (inclusionRewards.getD entry.validatorIndex.toNat 0).toNat := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have answered' := answered
  simp only [attestationRewards, notAltair, ↓reduceDIte, bind_ok_iff] at answered'
  obtain ⟨_, inactivityOk, _, sourceOk, _, targetOk, _, headOk, parts, partsOk, _⟩ := answered'
  obtain ⟨-, -, -, inclusionPart, -⟩ :=
    attestationRewards_parts_of_lt_altair before answered sourceOk targetOk headOk partsOk
      inactivityOk member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, splits⟩ :=
    attesterInclusionRewards_split before included partsOk
  obtain ⟨_, split⟩ := splits entry.validatorIndex.toNat
  rw [inclusionPart, Option.getD_some, split]
  exact Nat.le_add_right _ _

/-! ## Ideal rewards

Each ideal entry is read at a validator of the registry with the effective balance of the entry.

Before Altair, its parts follow the formulas of the phase 0 deltas, with an inclusion delay of 1.

An eligible validator whose votes matched, included one slot after its vote, earns those parts.
-/

/-- The ideal rewards list distinct effective balances, in increasing order. -/
theorem idealAttestationRewards_sorted {ideal : List IdealAttestationRewards}
    (idealed : idealAttestationRewards config state = .ok ideal) :
    (ideal.map (·.effectiveBalance.toNat)).Pairwise (· < ·) := by
  simp only [idealAttestationRewards, idealBalances, bind_ok_iff, pure, Except.pure] at idealed
  obtain ⟨sorted, ⟨eligible, -, firsts, folded, sortedOk⟩, mapped⟩ := idealed
  obtain rfl := Except.ok.inj sortedOk.symm
  have distinct : (firsts.map (·.1)).Nodup :=
    foldlM_ok_invariant (fun found : List (Gwei × ValidatorIndex) => (found.map (·.1)).Nodup)
      (fun found index next nodup stepped => by
        simp only [bind_ok_iff, liftAccessor_ok] at stepped
        obtain ⟨validator, -, stepped⟩ := stepped
        split at stepped
        · exact (Except.ok.inj stepped) ▸ nodup
        · rename_i fresh
          obtain rfl := Except.ok.inj stepped
          simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at fresh
          rw [List.map_append, List.nodup_append]
          refine ⟨nodup, by simp, ?_⟩
          simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton]
          rintro _ ⟨pair, pairMem, rfl⟩ _ rfl same
          exact fresh pair pairMem same)
      (by simp) folded
  have balances := map_of_mapM_ok
    (p := fun rates : IdealAttestationRewards => rates.effectiveBalance)
    (q := fun pair : Gwei × ValidatorIndex => pair.1) (fun pair rates computed => by
      unfold idealRewardsOf at computed
      split at computed
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
        obtain ⟨_, _, _, _, _, _, rfl⟩ := computed
        rfl
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
        rfl) mapped
  have ordered := List.pairwise_mergeSort
    (le := fun a b : Gwei × ValidatorIndex => decide (a.1.toNat ≤ b.1.toNat))
    (fun a b c first second => by
      simp only [decide_eq_true_eq] at first second ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega)
    firsts
  have unique := ((List.mergeSort_perm firsts fun a b => decide (a.1.toNat ≤ b.1.toNat)).map
    (·.1)).nodup_iff.mpr distinct
  have mapped : ideal.map (fun rates => rates.effectiveBalance.toNat) =
      ((firsts.mergeSort fun a b => decide (a.1.toNat ≤ b.1.toNat)).map (·.1)).map
        UInt64.toNat := by
    rw [← balances, List.map_map]
    rfl
  rw [mapped, List.pairwise_map, List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at unique
  refine (ordered.and unique).imp fun {a b} both => ?_
  simp only [decide_eq_true_eq] at both
  have : a.1.toNat ≠ b.1.toNat := fun same => both.2 (UInt64.toNat_inj.mp same)
  omega

/-- From Altair, the flag reward of an eligible validator that set the flag. -/
private theorem getFlagIndexDeltas_reward_of_eligible
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas state altair flagIndex = .ok { rewards, penalties })
    -- The validators eligible for rewards are `eligible`.
    {eligible : List ValidatorIndex} (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator `index` is one of them.
    {index : ValidatorIndex} (eligibleMember : index ∈ eligible)
    -- The validator is in the registry.
    (inside : index.toNat < state.validators.data.size) :
    -- The participating validators, their balance and the total active balance exist.
    ∃ participating participatingBalance total,
      -- The participating validators are the unslashed ones that set the flag in the last epoch.
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
        (getPreviousEpoch state) = .ok participating ∧
      -- Their total balance is `participatingBalance`.
      getTotalBalance state participating = .ok participatingBalance ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- If the validator set the flag, its base reward and the leak status exist.
      (index ∈ participating → ∃ base leak, getBaseReward state total index = .ok base ∧
        isInInactivityLeak state = .ok leak ∧
        -- Its reward is zero in a leak, and otherwise its weighted share of the base reward.
        (rewards.getD index.toNat 0).toNat = if leak then 0 else
          base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
            (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat /
            ((total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * WEIGHT_DENOMINATOR.toNat)) := by
  obtain ⟨participating, participatingBalance, total, eligible', flagged, weighed, active, -,
    listed', folded⟩ := getFlagIndexDeltas_ok_iff.mp computed
  obtain rfl := Except.ok.inj (listed.symm.trans listed')
  refine ⟨participating, participatingBalance, total, flagged, weighed, active, fun present => ?_⟩
  have distinct := (getEligibleValidatorIndices_ok listed).1
  have entry := foldlM_entry (entry := fun deltas : RewardsAndPenalties =>
      deltas.rewards.getD index.toNat 0) (j := index.toNat)
    (fun _ _ _ step other => (Prod.mk.inj (addFlagDelta_getD_of_ne step (Ne.symm other))).1)
    distinct folded
  obtain ⟨last, next, start, stepped, result⟩ := entry.2 index eligibleMember rfl
  have set : (markIndices state.validators.data.size participating).getD index.toNat false =
      true := by
    rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
    simpa [inside] using ⟨index, present, rfl⟩
  obtain ⟨base, based⟩ := addFlagDelta_base stepped
  obtain ⟨leak, leaking⟩ := addFlagDelta_leak stepped set
  refine ⟨base, leak, based, leaking, ?_⟩
  simp only at start result
  rw [result, addFlagDelta_reward_of_set stepped set based leaking, start, replicate_getD_zero,
    UInt64.toNat_zero, Nat.zero_add]

/-- With a zero increment, the ideal reward of a flag divides by zero once its balance is read. -/
theorem idealFlagReward_eq_of_increment_eq_zero {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {index : ValidatorIndex}
    {participating : List ValidatorIndex} {participatingBalance : Gwei}
    -- The increment is zero.
    (zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The active unslashed validators that set the flag are `participating`.
    (flagged : getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
      (getPreviousEpoch state) = .ok participating)
    -- Their balance is `participatingBalance`.
    (weighed : getTotalBalance state participating = .ok participatingBalance) :
    -- The ideal reward fails with a division by zero.
    idealFlagReward state altair flagIndex index =
      .error (.accessor (.arith .divisionByZero)) := by
  simp only [idealFlagReward, flagged, weighed, zero, Uint64.divChecked, ↓reduceIte, liftAccessor,
    liftArith, Except.mapError, bind, Except.bind]

/-- From Altair, the ideal reward of one flag, at a validator of the registry. -/
private theorem idealFlagReward_eq
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {index : ValidatorIndex} {reward : Gwei}
    -- The ideal reward of the flag, read at the validator, is `reward`.
    (computed : idealFlagReward state altair flagIndex index = .ok reward)
    -- The validator is in the registry.
    (inside : index.toNat < state.validators.data.size) :
    -- The participating validators, the balances, the base reward and the leak status exist.
    ∃ participating participatingBalance total base leak,
      -- The participating validators are the unslashed ones that set the flag in the last epoch.
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
        (getPreviousEpoch state) = .ok participating ∧
      -- Their total balance is `participatingBalance`.
      getTotalBalance state participating = .ok participatingBalance ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- The base reward of the validator is `base`.
      getBaseReward state total index = .ok base ∧
      -- Whether the chain is in an inactivity leak is `leak`.
      isInInactivityLeak state = .ok leak ∧
      -- The reward is zero in a leak, and otherwise the weighted share of the base reward.
      reward.toNat = if leak then 0 else
          base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
            (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat /
            ((total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * WEIGHT_DENOMINATOR.toNat) := by
  simp only [idealFlagReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    Uint64.divChecked_ok_iff_div_eq] at computed
  obtain ⟨participating, flagged, participatingBalance, weighed, _, ⟨-, rfl⟩, total, active, _,
    ⟨-, rfl⟩, ⟨rewards, _⟩, stepped, read⟩ := computed
  obtain rfl := rewardEntry_value read
  have set : (Array.replicate state.validators.data.size true).getD index.toNat false = true := by
    simp [Array.getD_eq_getD_getElem?, inside]
  obtain ⟨base, based⟩ := addFlagDelta_base stepped
  obtain ⟨leak, leaking⟩ := addFlagDelta_leak stepped set
  refine ⟨participating, participatingBalance, total, base, leak, flagged, weighed, active, based,
    leaking, ?_⟩
  rw [addFlagDelta_reward_of_set stepped set based leaking, replicate_getD_zero,
    UInt64.toNat_zero, Nat.zero_add]

/-- The base reward of a validator depends only on its effective balance. -/
private theorem getBaseReward_congr_of_getValidator {total : Gwei} {first second : ValidatorIndex}
    {firstValidator secondValidator : Validator}
    (firstRead : getValidator state first = .ok firstValidator)
    (secondRead : getValidator state second = .ok secondValidator)
    (same : firstValidator.effectiveBalance = secondValidator.effectiveBalance) :
    getBaseReward state total first = getBaseReward state total second :=
  getBaseReward_congr (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp firstRead)).1
    (by rw [getValidator_eq_ok_iff.mp firstRead, getValidator_eq_ok_iff.mp secondRead]; simp [same])

/-- Each listed balance names a validator of the registry with that effective balance. -/
private theorem idealBalances_named {balances : List (Gwei × ValidatorIndex)}
    (computed : idealBalances state = .ok balances) :
    ∀ pair ∈ balances, ∃ pairValidator, getValidator state pair.2 = .ok pairValidator ∧
      pairValidator.effectiveBalance = pair.1 := by
  simp only [idealBalances, bind_ok_iff, pure, Except.pure] at computed
  obtain ⟨eligible, -, firsts, folded, sortedOk⟩ := computed
  obtain rfl := Except.ok.inj sortedOk.symm
  have named := foldlM_ok_invariant (fun found : List (Gwei × ValidatorIndex) =>
      ∀ pair ∈ found, ∃ pairValidator, getValidator state pair.2 = .ok pairValidator ∧
        pairValidator.effectiveBalance = pair.1)
    (fun found index next all stepped => by
      simp only [bind_ok_iff, liftAccessor_ok] at stepped
      obtain ⟨current, currentOk, stepped⟩ := stepped
      split at stepped
      · exact (Except.ok.inj stepped) ▸ all
      · obtain rfl := Except.ok.inj stepped
        intro pair inside
        rcases List.mem_append.mp inside with old | new
        · exact all pair old
        · obtain rfl := List.mem_singleton.mp new
          exact ⟨current, currentOk, rfl⟩)
    (by simp) folded
  exact fun pair inside => named pair ((List.mergeSort_perm _ _).mem_iff.mp inside)

/-- The effective balance of each eligible validator is listed, with a validator that has it. -/
private theorem idealBalances_mem {balances : List (Gwei × ValidatorIndex)}
    -- The listed balances, each with a validator, are `balances`.
    (computed : idealBalances state = .ok balances) {eligible : List ValidatorIndex}
    -- The validators eligible for rewards are `eligible`.
    (listed : getEligibleValidatorIndices state = .ok eligible) {index : ValidatorIndex}
    -- The validator `index` is one of them.
    (member : index ∈ eligible) {validator : Validator}
    -- The record of the validator is `validator`.
    (read : getValidator state index = .ok validator) :
    -- Its effective balance is listed with a validator `first`.
    ∃ first firstValidator, (validator.effectiveBalance, first) ∈ balances ∧
      -- The validator `first` is in the registry.
      getValidator state first = .ok firstValidator ∧
      -- It has the same effective balance.
      firstValidator.effectiveBalance = validator.effectiveBalance := by
  have named := idealBalances_named computed
  simp only [idealBalances, bind_ok_iff, pure, Except.pure] at computed
  obtain ⟨eligible', listed', firsts, folded, sortedOk⟩ := computed
  obtain rfl := Except.ok.inj (listed.symm.trans listed')
  obtain rfl := Except.ok.inj sortedOk.symm
  -- The step of the validator lists its balance, and later steps keep every pair.
  obtain ⟨position, bound, rfl⟩ := List.getElem_of_mem member
  obtain ⟨-, steps⟩ := foldlM_ok_steps
    (fun small large : List (Gwei × ValidatorIndex) => ∀ pair ∈ small, pair ∈ large)
    (fun _ _ inside => inside) (fun first second pair inside => second pair (first pair inside))
    (fun found index next stepped => by
      simp only [bind_ok_iff, liftAccessor_ok] at stepped
      obtain ⟨_, _, stepped⟩ := stepped
      split at stepped
      · exact (Except.ok.inj stepped) ▸ fun _ inside => inside
      · obtain rfl := Except.ok.inj stepped
        exact fun _ inside => List.mem_append_left _ inside) folded
  obtain ⟨middle, next, -, stepped, kept⟩ := steps position bound
  simp only [bind_ok_iff, liftAccessor_ok, read] at stepped
  obtain ⟨_, same, stepped⟩ := stepped
  obtain rfl := Except.ok.inj same
  have listedPair : ∃ first, (validator.effectiveBalance, first) ∈ next := by
    split at stepped
    · rename_i found
      obtain rfl := Except.ok.inj stepped
      obtain ⟨pair, inside, same⟩ := List.any_eq_true.mp found
      rw [beq_iff_eq] at same
      exact ⟨pair.2, same ▸ inside⟩
    · obtain rfl := Except.ok.inj stepped
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
  obtain ⟨first, inside⟩ := listedPair
  have final : _ ∈ firsts.mergeSort fun a b => decide (a.1.toNat ≤ b.1.toNat) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (kept _ inside)
  obtain ⟨firstValidator, firstRead, same⟩ := named _ final
  exact ⟨first, firstValidator, final, firstRead, same⟩

/-- Each entry of the ideal rewards is read at a validator of the registry.

That validator has the effective balance of the entry. -/
theorem idealAttestationRewards_mem {ideal : List IdealAttestationRewards}
    (idealed : idealAttestationRewards config state = .ok ideal) {rates : IdealAttestationRewards}
    (member : rates ∈ ideal) :
    ∃ balance index validator, getValidator state index = .ok validator ∧
      validator.effectiveBalance = balance ∧ idealRewardsOf config state balance index =
        .ok rates := by
  simp only [idealAttestationRewards, bind_ok_iff] at idealed
  obtain ⟨balances, balanced, mapped⟩ := idealed
  obtain ⟨⟨balance, index⟩, pairMember, computed⟩ := mapM_ok_mem mapped rates member
  obtain ⟨validator, read, same⟩ := idealBalances_named balanced _ pairMember
  exact ⟨balance, index, validator, read, same, computed⟩

/-- From Altair, an eligible validator that set a flag earns the ideal reward of its balance. -/
private theorem idealFlagReward_eq_netDelta
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {deltas : RewardsAndPenalties}
    -- The deltas of the flag are `deltas`.
    (computed : getFlagIndexDeltas state altair flagIndex = .ok deltas)
    -- The validators eligible for rewards are `eligible`.
    {eligible : List ValidatorIndex} (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator `index` is one of them.
    {index first : ValidatorIndex} (eligibleMember : index ∈ eligible)
    -- The record of `index` is `validator`.
    {validator firstValidator : Validator} (read : getValidator state index = .ok validator)
    -- The record of `first` is `firstValidator`.
    (firstRead : getValidator state first = .ok firstValidator)
    -- The validator `first` has the effective balance of `index`.
    (same : firstValidator.effectiveBalance = validator.effectiveBalance)
    -- The participating validators of the flag include `index`.
    (present : ∀ participating, getUnslashedParticipatingIndices state altair
      flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok participating →
        index ∈ participating)
    -- The ideal reward of the flag, read at `first`, is `reward`.
    {reward : Gwei} (idealed : idealFlagReward state altair flagIndex first = .ok reward) :
    -- The ideal reward is the reward minus the penalty of `index` in the deltas of the flag.
    (reward.toNat : Int) =
      (deltas.rewards.getD index.toNat 0).toNat -
          ((deltas.penalties.getD index.toNat 0).toNat : Int) := by
  obtain ⟨rewards, penalties⟩ := deltas
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  have firstInside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp firstRead)).1
  obtain ⟨participating, participatingBalance, total, flagged, weighed, active, earned⟩ :=
    getFlagIndexDeltas_reward_of_eligible computed listed eligibleMember inside
  have member := present participating flagged
  obtain ⟨base, leak, based, leaking, rewardSum⟩ := earned member
  obtain ⟨participating', participatingBalance', total', base', leak', flagged', weighed',
    active', based', leaking', idealSum⟩ := idealFlagReward_eq idealed firstInside
  obtain rfl := Except.ok.inj (flagged.symm.trans flagged')
  obtain rfl := Except.ok.inj (weighed.symm.trans weighed')
  obtain rfl := Except.ok.inj (active.symm.trans active')
  obtain rfl := Except.ok.inj (leaking.symm.trans leaking')
  rw [getBaseReward_congr_of_getValidator firstRead read same, based, Except.ok.injEq] at based'
  subst based'
  have penalty := getFlagIndexDeltas_present computed flagged member inside
  simp only [penalty, UInt64.toNat_zero, Int.natCast_zero, Int.sub_zero]
  rw [idealSum, rewardSum]

/-- From Altair, a validator that set all flags earns the ideal rewards of its effective balance. -/
theorem attestationRewards_ideal_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {ideal : List IdealAttestationRewards} {eligible : List ValidatorIndex}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The ideal rewards are `ideal`.
    (idealed : idealAttestationRewards config state = .ok ideal)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries)
    -- The validators eligible for rewards are `eligible`.
    (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator of the entry is one of them.
    (eligibleMember : entry.validatorIndex ∈ eligible)
    -- The participating validators of each flag include it.
    (full : ∀ (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) participating,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok participating →
        entry.validatorIndex ∈ participating) :
    -- Some ideal entry has the effective balance of the validator.
    ∃ rates ∈ ideal, (state.validators.data[entry.validatorIndex.toNat]?.map
        (·.effectiveBalance)) = some rates.effectiveBalance ∧
      -- Its head part is that of the entry.
      rates.head = entry.head ∧
      -- Its target part is that of the entry.
      rates.target = entry.target ∧
      -- Its source part is that of the entry.
      rates.source = entry.source ∧
      -- Its inactivity part is that of the entry.
      rates.inactivity = entry.inactivity := by
  have answered' := answered
  simp only [attestationRewards, altair, ↓reduceDIte, bind_ok_iff] at answered'
  obtain ⟨inactivity, penalized, flags, flagged, -⟩ := answered'
  obtain ⟨sourced, targeted, headed, -, inactive⟩ :=
    attestationRewards_parts_of_altair altair answered flagged penalized member
  obtain ⟨validator, found, -⟩ := (mem_getEligibleValidatorIndices_iff listed).mp eligibleMember
  have read := getValidator_eq_ok_iff.mpr found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp only [idealAttestationRewards, bind_ok_iff] at idealed
  obtain ⟨balances, balanced, mapped⟩ := idealed
  obtain ⟨first, firstValidator, pairMember, firstRead, same⟩ :=
    idealBalances_mem balanced listed eligibleMember read
  obtain ⟨rates, ratesMember, ratesOk⟩ := exists_mem_of_mapM_ok mapped pairMember
  simp only [idealRewardsOf, altair, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at ratesOk
  obtain ⟨_, ⟨headReward, headOk, rfl⟩, _, ⟨targetReward, targetOk, rfl⟩, _,
    ⟨sourceReward, sourceOk, rfl⟩, rfl⟩ := ratesOk
  -- The deltas of each flag are the entry of the list at its position.
  have flagAt (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
      getFlagIndexDeltas state altair flagIndex = .ok
          (flags.getD flagIndex.val { rewards := #[], penalties := #[] }) := by
    have length := mapM_ok_length flagged
    have bound : flagIndex.val < flags.length := by
      rw [length, List.length_finRange]; exact flagIndex.isLt
    have := mapM_ok_getElem flagged flagIndex.val
      (by rw [List.length_finRange]; exact flagIndex.isLt)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
    simpa using this
  have part (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) {reward : Gwei}
      (idealed : idealFlagReward state altair flagIndex first = .ok reward) :=
    idealFlagReward_eq_netDelta (flagAt flagIndex) listed eligibleMember read firstRead same
      (full flagIndex) idealed
  -- A validator with a timely target pays no inactivity penalty.
  obtain ⟨matching, -, -, timely, -⟩ := getFlagIndexDeltas_reward_of_eligible
    (flagAt ⟨1, by decide⟩) listed eligibleMember inside
  obtain ⟨rewards, penalties⟩ := inactivity
  have noPenalty := getInactivityPenaltyDeltas_target altair penalized timely
    (full ⟨1, by decide⟩ matching timely) inside
  have noReward := getInactivityPenaltyDeltas_rewards penalized entry.validatorIndex.toNat
  refine ⟨_, ratesMember, by rw [found, Option.map_some], ?_, ?_, ?_, ?_⟩
  · rw [part _ headOk, netDelta_value headed]; rfl
  · rw [part _ targetOk, netDelta_value targeted]; rfl
  · rw [part _ sourceOk, netDelta_value sourced]; rfl
  · rw [netDelta_value inactive]
    simp [noPenalty, noReward]

/-- Before Altair, the attester part of the inclusion rewards of each validator. -/
private theorem attesterInclusionRewards_getD
    -- The fork is before Altair.
    (before : fork < .altair)
    {parts : Array Gwei}
    -- The attester parts of the inclusion rewards are `parts`.
    (own : attesterInclusionRewards config state before = .ok parts) :
    -- The attestations, their signers, the unslashed signers and the total balance exist.
    ∃ attestations signers attesters total,
      -- The matching source attestations are those of the previous epoch.
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations ∧
      -- The signers of each of them are listed in `signers`.
      attestations.toList.mapM (getPendingAttestingIndices config state) = .ok signers ∧
      -- The unslashed signers are `attesters`.
      unslashedAmong state signers = .ok attesters ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- A validator that is not an unslashed signer has no part.
      ∀ index : ValidatorIndex, (index ∉ attesters → parts.getD index.toNat 0 = 0) ∧
        -- An unslashed signer of them has an earliest inclusion.
        (index ∈ attesters → ∃ earliest base,
          (earliestInclusions state.validators.data.size
            (attestations.zip signers.toArray)).getD index.toNat none = some earliest ∧
          -- Its base reward is `base`.
          getBaseReward state total index = .ok base ∧
          -- The delay of its earliest inclusion is nonzero.
          earliest.inclusionDelay ≠ 0 ∧
          -- Its part is the base reward less the proposer share, over that delay, rounded down.
          (parts.getD index.toNat 0).toNat =
            (base.toNat - base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) /
              earliest.inclusionDelay.toNat) := by
  simp only [attesterInclusionRewards, bind_ok_iff, liftAccessor_ok] at own
  obtain ⟨attestations, attestationsOk, signers, signersOk, attesters, attestersOk,
    total, totalOk, folded⟩ := own
  have distinct := unslashedAmong_nodup attestersOk
  refine ⟨attestations, signers, attesters, total, attestationsOk, signersOk, attestersOk,
    totalOk, fun index => ?_⟩
  -- Only the step of the validator itself changes its entry, and it starts at zero.
  have entry := foldlM_entry (entry := fun rewards : Array Gwei => rewards.getD index.toNat 0)
    (j := index.toNat) (fun rewards other next stepped differs => by
      split at stepped
      · simp only [bind_ok_iff] at stepped
        obtain ⟨_, _, _, _, added⟩ := stepped
        exact addDelta_getD_of_ne added (Ne.symm differs)
      · cases stepped) distinct folded
  refine ⟨fun absent => ?_, fun present => ?_⟩
  · rw [entry.1 fun other member same => absent (UInt64.toNat_inj.mp same ▸ member)]
    exact replicate_getD_zero _ _
  · obtain ⟨last, next, start, stepped, result⟩ := entry.2 index present rfl
    split at stepped
    · rename_i earliest found
      simp only [bind_ok_iff, liftAccessor_ok] at stepped
      obtain ⟨base, baseOk, reward, rewardOk, added⟩ := stepped
      obtain ⟨-, nonzero, value⟩ := inclusionAttesterReward_ok_iff.mp rewardOk
      refine ⟨earliest, base, by rw [Array.getD_eq_getD_getElem?, found]; rfl, baseOk, nonzero,
        ?_⟩
      rw [result, addDelta_getD_self added, start, replicate_getD_zero, UInt64.toNat_zero,
        Nat.zero_add, value]
    · cases stepped

/-- Before Altair, an eligible validator whose vote matched gets the ideal reward of its balance. -/
private theorem idealComponentReward_eq_netDelta
    {attestations : Array (PendingAttestation preset)} {deltas : RewardsAndPenalties}
    -- The registry holds at most the number of validators that the preset allows.
    (within : state.RegistryWithinLimit)
    -- The deltas of the votes that `attestations` match are `deltas`.
    (computed : getAttestationComponentDeltas config state attestations = .ok deltas)
    -- The validators eligible for rewards are `eligible`.
    {eligible : List ValidatorIndex} (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator `index` is one of them.
    {index first : ValidatorIndex} (eligibleMember : index ∈ eligible)
    -- The record of `index` is `validator`.
    {validator firstValidator : Validator} (read : getValidator state index = .ok validator)
    -- The record of `first` is `firstValidator`.
    (firstRead : getValidator state first = .ok firstValidator)
    -- The validator `first` has the effective balance of `index`.
    (same : firstValidator.effectiveBalance = validator.effectiveBalance)
    -- The unslashed signers of `attestations` include `index`.
    (present : ∀ attesters, getUnslashedAttestingIndices config state attestations = .ok attesters →
      index ∈ attesters)
    -- The ideal reward of the vote, read at `first`, is `reward`.
    {reward : Gwei} (idealed : idealComponentReward config state attestations first = .ok reward) :
    -- The ideal reward is the reward minus the penalty of `index` in the deltas.
    (reward.toNat : Int) =
      (deltas.rewards.getD index.toNat 0).toNat -
          ((deltas.penalties.getD index.toNat 0).toNat : Int) := by
  obtain ⟨rewards, penalties⟩ := deltas
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  have named : index.toNat.toUInt64 = index :=
    UInt64.toNat_inj.mp (toNat_toUInt64_of_lt within inside)
  obtain ⟨total, attesters, attestingTotal, totalOk, attestersOk, balanceOk, entries⟩ :=
    getAttestationComponentDeltas_getD within.indexable computed
  obtain ⟨decided, decidedOk, -, eligibleCase⟩ := entries index.toNat inside
  obtain ⟨decided', decidedOk', isEligible⟩ := (getEligibleValidatorIndices_ok listed).2
    index.toNat inside
  obtain rfl := Except.ok.inj (decidedOk.symm.trans decidedOk')
  obtain ⟨base, baseOk, matched, -⟩ := eligibleCase (isEligible.mp ⟨index, eligibleMember, rfl⟩)
  rw [named] at baseOk matched
  obtain ⟨leak, leakOk, rewardSum, penaltyZero⟩ := matched (present attesters attestersOk)
  simp only [idealComponentReward, attestingBalance, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure, Except.ok.injEq] at idealed
  obtain ⟨total', totalOk', base', baseOk', attestingTotal', ⟨attesters', attestersOk',
    balanceOk'⟩, ⟨reward', penalty'⟩, delta, rfl⟩ := idealed
  obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl := Except.ok.inj (attestersOk.symm.trans attestersOk')
  obtain rfl := Except.ok.inj (balanceOk.symm.trans balanceOk')
  rw [getBaseReward_congr_of_getValidator firstRead read same, baseOk, Except.ok.injEq] at baseOk'
  subst baseOk'
  obtain ⟨leak', leakOk', -, value⟩ := componentDelta_matched delta
  obtain rfl := Except.ok.inj (leakOk.symm.trans leakOk')
  simp only [penaltyZero, UInt64.toNat_zero, Int.natCast_zero, Int.sub_zero]
  rw [value, rewardSum]

/-- Before Altair, an eligible validator with a timely target pays the ideal inactivity penalty. -/
private theorem idealInactivityPenalty_eq_netDelta {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The registry holds at most the number of validators that the preset allows.
    (within : state.RegistryWithinLimit) {deltas : RewardsAndPenalties}
    -- The inactivity deltas are `deltas`.
    (penalized : getInactivityPenaltyDeltas config state = .ok deltas)
    -- The validators eligible for rewards are `eligible`.
    {eligible : List ValidatorIndex} (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator `index` is one of them.
    {index first : ValidatorIndex} (eligibleMember : index ∈ eligible)
    -- The record of `index` is `validator`.
    {validator firstValidator : Validator} (read : getValidator state index = .ok validator)
    -- The record of `first` is `firstValidator`.
    (firstRead : getValidator state first = .ok firstValidator)
    -- The validator `first` has the effective balance of `index`.
    (same : firstValidator.effectiveBalance = validator.effectiveBalance)
    -- The unslashed signers of the matching target attestations of the last epoch include `index`.
    (present : ∀ attestations attesters,
      getMatchingTargetAttestations state before (getPreviousEpoch state) = .ok attestations →
      getUnslashedAttestingIndices config state attestations = .ok attesters → index ∈ attesters)
    -- The ideal inactivity penalty, read at `first`, is `penalty`.
    {penalty : Gwei} (idealed : idealInactivityPenalty state first = .ok penalty) :
    -- The negated penalty is the reward minus the penalty of `index` in the inactivity deltas.
    -(penalty.toNat : Int) =
      (deltas.rewards.getD index.toNat 0).toNat -
          ((deltas.penalties.getD index.toNat 0).toNat : Int) := by
  obtain ⟨rewards, penalties⟩ := deltas
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  have firstInside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp firstRead)).1
  have named : index.toNat.toUInt64 = index :=
    UInt64.toNat_inj.mp (toNat_toUInt64_of_lt within inside)
  obtain ⟨noReward, leak, leakOk, calm, leaking⟩ :=
    getInactivityPenaltyDeltas_getD_of_lt_altair before within.indexable penalized
  simp only [idealInactivityPenalty, bind_ok_iff, leakOk] at idealed
  obtain ⟨leak', leakOk', idealed⟩ := idealed
  obtain rfl := Except.ok.inj leakOk'
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at idealed
    subst idealed
    simp [noReward, calm rfl]
  · obtain ⟨attestations, attesters, total, delay, attestationsOk, attestersOk, totalOk, delayOk,
      entries⟩ := leaking rfl
    obtain ⟨decided, decidedOk, -, eligibleCase⟩ := entries index.toNat inside
    obtain ⟨decided', decidedOk', isEligible⟩ := (getEligibleValidatorIndices_ok listed).2
      index.toNat inside
    obtain rfl := Except.ok.inj (decidedOk.symm.trans decidedOk')
    obtain ⟨base, baseOk, value⟩ := eligibleCase (isEligible.mp ⟨index, eligibleMember, rfl⟩)
    rw [named] at baseOk value
    simp only [present attestations attesters attestationsOk attestersOk, ↓reduceIte,
      Nat.add_zero] at value
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at idealed
    obtain ⟨total', totalOk', delay', delayOk', penalties', added, readPenalty⟩ := idealed
    obtain rfl := rewardEntry_value readPenalty
    obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
    obtain ⟨base', baseOk', timely, -⟩ := addInactivityPenalty_getD_self added
    rw [getBaseReward_congr_of_getValidator firstRead read same, baseOk, Except.ok.injEq] at baseOk'
    subst baseOk'
    have set : (Array.replicate state.validators.data.size true).getD first.toNat false =
        true := by
      simp [Array.getD_eq_getD_getElem?, firstInside]
    rw [timely set, replicate_getD_zero, UInt64.toNat_zero, Nat.zero_add] at *
    simp only [noReward, UInt64.toNat_zero, Int.natCast_zero, Int.zero_sub, value]

/-- Before Altair, the ideal rewards read at a validator, from its base reward. -/
theorem idealRewardsOf_parts_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    {balance : Gwei} {index : ValidatorIndex} {rates : IdealAttestationRewards}
    -- The ideal rewards of the balance, read at the validator `index`, are `rates`.
    (computed : idealRewardsOf config state balance index = .ok rates) :
    -- The total active balance, the base reward and the leak status exist.
    ∃ total base leak,
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- The base reward of the validator is `base`.
      getBaseReward state total index = .ok base ∧
      -- The leak status is `leak`.
      isInInactivityLeak state = .ok leak ∧
      -- The balance is only copied into the entry.
      rates.effectiveBalance = balance ∧
      -- Each vote earns the reward of a validator whose vote matched.
      (∀ vote ∈ [(getMatchingSourceAttestations state before, rates.source),
          (getMatchingTargetAttestations state before, rates.target),
          (getMatchingHeadAttestations state before, rates.head)],
        -- The matching attestations of the vote in the previous epoch are `attestations`.
        ∃ attestations matched, vote.1 (getPreviousEpoch state) = .ok attestations ∧
          -- Their unslashed attesting balance is `matched`.
          getAttestingBalance config state attestations = .ok matched ∧
          -- In a leak the reward of the vote is the base reward of the validator.
          vote.2 = ((if leak then base.toNat else
            -- Otherwise it is the base reward times the increments of the matched balance.
            base.toNat * (matched.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
              -- That product is divided by the active increments, rounding down.
              (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) : Nat) : Int)) ∧
      -- The inclusion earns the base reward less the proposer share.
      rates.inclusionDelay.map UInt64.toNat =
        some (base.toNat - base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat) ∧
      -- In a leak the validator pays four base rewards less the proposer share.
      rates.inactivity = -((if leak then BASE_REWARDS_PER_EPOCH.toNat * base.toNat -
        base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat
        -- Otherwise it pays nothing.
        else 0 : Nat) : Int) := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [idealRewardsOf, notAltair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨total, totalOk, base, baseOk, inclusion, inclusionOk, headAttestations, headListed, _,
    ⟨headReward, headIdeal, rfl⟩, targetAttestations, targetListed, _,
    ⟨targetReward, targetIdeal, rfl⟩, sourceAttestations, sourceListed, _,
    ⟨sourceReward, sourceIdeal, rfl⟩, penalty, penaltyIdeal, rfl⟩ := computed
  have inside : index.toNat < state.validators.data.size := by
    have read := baseOk
    simp only [getBaseReward, bind_ok_iff] at read
    obtain ⟨validator, read, -⟩ := read
    exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)).1
  -- The leak status is `leak`.
  obtain ⟨leak, leakOk⟩ : ∃ leak, isInInactivityLeak state = .ok leak := by
    simp only [idealInactivityPenalty, bind_ok_iff] at penaltyIdeal
    obtain ⟨leak, leakOk, -⟩ := penaltyIdeal
    exact ⟨leak, leakOk⟩
  -- Each vote reads the component reward of its matching attestations.
  have part {attestations : Array (PendingAttestation preset)} {reward : Gwei}
      (idealOk : idealComponentReward config state attestations index = .ok reward) :
      ∃ matched, getAttestingBalance config state attestations = .ok matched ∧
        ((reward.toNat : Nat) : Int) = ((if leak then base.toNat else
          base.toNat * (matched.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
            (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) : Nat) : Int) := by
    simp only [idealComponentReward, attestingBalance, bind_ok_iff, liftAccessor_ok, pure,
      Except.pure, Except.ok.injEq] at idealOk
    obtain ⟨total', totalOk', base', baseOk', matched, ⟨attesters, attestersOk, matchedOk⟩,
      ⟨reward', penalty'⟩, delta, rfl⟩ := idealOk
    obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
    obtain rfl := Except.ok.inj (baseOk.symm.trans baseOk')
    obtain ⟨leak', leakOk', -, value⟩ := componentDelta_matched delta
    obtain rfl := Except.ok.inj (leakOk.symm.trans leakOk')
    refine ⟨matched, ?_, by rw [value]⟩
    simp only [getAttestingBalance, attestersOk, bind, Except.bind]
    exact matchedOk
  refine ⟨total, base, leak, totalOk, baseOk, leakOk, rfl, ?_, ?_, ?_⟩
  · intro vote member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · obtain ⟨matched, matchedOk, value⟩ := part sourceIdeal
      exact ⟨sourceAttestations, matched, sourceListed, matchedOk, value⟩
    · obtain ⟨matched, matchedOk, value⟩ := part targetIdeal
      exact ⟨targetAttestations, matched, targetListed, matchedOk, value⟩
    · obtain ⟨matched, matchedOk, value⟩ := part headIdeal
      exact ⟨headAttestations, matched, headListed, matchedOk, value⟩
  · rw [Option.map_some, (inclusionAttesterReward_ok_iff.mp inclusionOk).2.2, UInt64.toNat_one,
      Nat.div_one]
  · simp only [idealInactivityPenalty, bind_ok_iff, leakOk] at penaltyIdeal
    obtain ⟨leak', leakOk', penaltyIdeal⟩ := penaltyIdeal
    obtain rfl := Except.ok.inj leakOk'
    cases leak
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
        at penaltyIdeal
      subst penaltyIdeal
      simp
    · simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at penaltyIdeal
      obtain ⟨total', totalOk', delay, -, penalties, added, readPenalty⟩ := penaltyIdeal
      obtain rfl := rewardEntry_value readPenalty
      obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
      obtain ⟨base', baseOk', timely, -⟩ := addInactivityPenalty_getD_self added
      obtain rfl := Except.ok.inj (baseOk.symm.trans baseOk')
      have set : (Array.replicate state.validators.data.size true).getD index.toNat false =
          true := by
        simp [Array.getD_eq_getD_getElem?, inside]
      rw [timely set, replicate_getD_zero, UInt64.toNat_zero, Nat.zero_add]
      simp

/-- Before Altair, a validator with right and timely votes gets the ideal rewards of its balance. -/
theorem attestationRewards_ideal_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {ideal : List IdealAttestationRewards} {eligible : List ValidatorIndex}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The ideal rewards are `ideal`.
    (idealed : idealAttestationRewards config state = .ok ideal)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries)
    -- The validators eligible for rewards are `eligible`.
    (listed : getEligibleValidatorIndices state = .ok eligible)
    -- The validator of the entry is one of them.
    (eligibleMember : entry.validatorIndex ∈ eligible)
    -- The unslashed signers of the matching source, target and head attestations include it.
    (matched : ∀ matching ∈ [getMatchingSourceAttestations state before,
        getMatchingTargetAttestations state before, getMatchingHeadAttestations state before],
      ∀ attestations attesters, matching (getPreviousEpoch state) = .ok attestations →
        getUnslashedAttestingIndices config state attestations = .ok attesters →
        entry.validatorIndex ∈ attesters)
    -- The earliest inclusion of its vote comes one slot after the vote.
    (prompt : ∀ attestations signers earliest,
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok attestations →
      attestations.toList.mapM (getPendingAttestingIndices config state) = .ok signers →
      (earliestInclusions state.validators.data.size (attestations.zip signers.toArray)).getD
        entry.validatorIndex.toNat none = some earliest →
      earliest.inclusionDelay = 1) :
    -- Some ideal entry has the effective balance of the validator.
    ∃ rates ∈ ideal, (state.validators.data[entry.validatorIndex.toNat]?.map
        (·.effectiveBalance)) = some rates.effectiveBalance ∧
      -- Its head part is that of the entry.
      rates.head = entry.head ∧
      -- Its target part is that of the entry.
      rates.target = entry.target ∧
      -- Its source part is that of the entry.
      rates.source = entry.source ∧
      -- Its inclusion part is that of the entry.
      rates.inclusionDelay = entry.inclusionDelay ∧
      -- Its inactivity part is that of the entry.
      rates.inactivity = entry.inactivity := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  -- Before Gloas the type of the registry keeps it within its limit.
  have within : state.RegistryWithinLimit :=
    state.validators.size_le (Nat.lt_trans before (by decide))
  have answered' := answered
  simp only [attestationRewards, notAltair, ↓reduceDIte, bind_ok_iff] at answered'
  obtain ⟨inactivity, penalized, source, sourceOk, target, targetOk, head, headOk, parts,
    partsOk, -⟩ := answered'
  obtain ⟨sourced, targeted, headed, included, inactive⟩ :=
    attestationRewards_parts_of_lt_altair before answered sourceOk targetOk headOk partsOk
      penalized member
  obtain ⟨validator, found, -⟩ := (mem_getEligibleValidatorIndices_iff listed).mp eligibleMember
  have read := getValidator_eq_ok_iff.mpr found
  simp only [idealAttestationRewards, bind_ok_iff] at idealed
  obtain ⟨balances, balanced, mapped⟩ := idealed
  obtain ⟨first, firstValidator, pairMember, firstRead, same⟩ :=
    idealBalances_mem balanced listed eligibleMember read
  obtain ⟨rates, ratesMember, ratesOk⟩ := exists_mem_of_mapM_ok mapped pairMember
  simp only [idealRewardsOf, notAltair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure, Except.ok.injEq] at ratesOk
  obtain ⟨total, totalOk, base, baseOk, inclusion, inclusionOk, headAttestations, headListed, _,
    ⟨headReward, headIdeal, rfl⟩, targetAttestations, targetListed, _,
    ⟨targetReward, targetIdeal, rfl⟩, sourceAttestations, sourceListed, _,
    ⟨sourceReward, sourceIdeal, rfl⟩, penalty, penaltyIdeal, rfl⟩ := ratesOk
  -- Each kind of vote reads the deltas of its matching attestations.
  simp only [getHeadDeltas, bind_ok_iff] at headOk
  simp only [getTargetDeltas, bind_ok_iff] at targetOk
  simp only [getSourceDeltas, bind_ok_iff] at sourceOk
  obtain ⟨_, headListed', headOk⟩ := headOk
  obtain ⟨_, targetListed', targetOk⟩ := targetOk
  obtain ⟨_, sourceListed', sourceOk⟩ := sourceOk
  obtain rfl := Except.ok.inj (headListed.symm.trans headListed')
  obtain rfl := Except.ok.inj (targetListed.symm.trans targetListed')
  obtain rfl := Except.ok.inj (sourceListed.symm.trans sourceListed')
  have part {attestations : Array (PendingAttestation preset)} {deltas : RewardsAndPenalties}
      {reward : Gwei}
      (matching : Epoch → Except TransitionError (Array (PendingAttestation preset)))
      (listedMatching : matching ∈ [getMatchingSourceAttestations state before,
        getMatchingTargetAttestations state before, getMatchingHeadAttestations state before])
      (attested : matching (getPreviousEpoch state) = .ok attestations)
      (computed : getAttestationComponentDeltas config state attestations = .ok deltas)
      (idealOk : idealComponentReward config state attestations first = .ok reward) :=
    idealComponentReward_eq_netDelta within computed listed eligibleMember read firstRead same
      (fun attesters signed => matched matching listedMatching attestations attesters attested
        signed) idealOk
  -- The attester part of its inclusion reward is that of an inclusion one slot after the vote.
  obtain ⟨attestations, signers, attesters, total', sourceListed'', signersOk, amongOk, totalOk',
    parted⟩ := attesterInclusionRewards_getD before partsOk
  obtain rfl := Except.ok.inj (totalOk.symm.trans totalOk')
  have signed : getUnslashedAttestingIndices config state attestations = .ok attesters := by
    unfold getUnslashedAttestingIndices
    rw [signersOk]
    exact amongOk
  obtain ⟨earliest, base', found', baseOk', -, partValue⟩ := (parted entry.validatorIndex).2
    (matched _ (by simp) attestations attesters sourceListed'' signed)
  have delay := prompt attestations signers earliest sourceListed'' signersOk found'
  rw [getBaseReward_congr_of_getValidator firstRead read same, baseOk', Except.ok.injEq] at baseOk
  subst baseOk
  obtain ⟨-, -, inclusionValue⟩ := inclusionAttesterReward_ok_iff.mp inclusionOk
  refine ⟨_, ratesMember, by rw [found, Option.map_some], ?_, ?_, ?_, ?_, ?_⟩
  · rw [part _ (by simp) headListed headOk headIdeal, netDelta_value headed]
  · rw [part _ (by simp) targetListed targetOk targetIdeal, netDelta_value targeted]
  · rw [part _ (by simp) sourceListed sourceOk sourceIdeal, netDelta_value sourced]
  · rw [included, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [partValue, delay, inclusionValue, UInt64.toNat_one]
  · rw [netDelta_value inactive]
    exact idealInactivityPenalty_eq_netDelta before within penalized listed eligibleMember read
      firstRead same (fun attestations attesters attested signed =>
        matched _ (by simp) attestations attesters attested signed) penaltyIdeal

/-! ## Sums

The parts add up to what the epoch transition applies to the balance, with the proposer shares.
-/

/-- Before Altair, four parts of a validator and its inclusion deltas add up to its net deltas. -/
theorem attestationRewards_sum_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {rewards penalties inclusionRewards inclusionPenalties : Array Gwei}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The deltas that the epoch transition applies are `rewards` and `penalties`.
    (deltas : getAttestationDeltas config state before = .ok { rewards, penalties })
    -- The inclusion deltas are `inclusionRewards` and `inclusionPenalties`.
    (included : getInclusionDelayDeltas config state before =
        .ok { rewards := inclusionRewards, penalties := inclusionPenalties })
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -- The four parts plus the inclusion reward, proposer shares included, are the net delta.
    entry.head + entry.target + entry.source + entry.inactivity +
        ((inclusionRewards.getD entry.validatorIndex.toNat 0).toNat : Int) =
      (rewards.getD entry.validatorIndex.toNat 0).toNat -
        ((penalties.getD entry.validatorIndex.toNat 0).toNat : Int) := by
  have indexMem := mem_selectValidators_of_answered answered member
  obtain ⟨source, target, head, inclusion, inactivity, sourceOk, targetOk, headOk,
    inclusionOk, inactivityOk, sums⟩ := getAttestationDeltas_getD before deltas
  obtain rfl := Except.ok.inj (inclusionOk.symm.trans included)
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have answered' := answered
  simp only [attestationRewards, notAltair, ↓reduceDIte, bind_ok_iff] at answered'
  obtain ⟨_, _, _, _, _, _, _, _, parts, partsOk, _⟩ := answered'
  obtain ⟨sourced, targeted, headed, -, inactive⟩ :=
    attestationRewards_parts_of_lt_altair before answered sourceOk targetOk headOk partsOk
      inactivityOk member
  obtain ⟨rewardSum, penaltySum⟩ :=
    sums _ (lt_of_mem_selectValidators indexMem)
  have noReward := getInactivityPenaltyDeltas_rewards inactivityOk entry.validatorIndex.toNat
  rw [netDelta_value sourced, netDelta_value targeted, netDelta_value headed,
    netDelta_value inactive]
  simp only [noReward, UInt64.toNat_zero] at rewardSum penaltySum ⊢
  omega

/-- From Altair, the parts of the rewards of a validator add up to its deltas for the epoch. -/
theorem attestationRewards_sum_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    {flags : List RewardsAndPenalties} {inactivity : RewardsAndPenalties}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The deltas of the three flags are `flags`, in the order of the transition.
    (flagged : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
      (getFlagIndexDeltas state altair) = .ok flags)
    -- The inactivity deltas are `inactivity`.
    (penalized : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -- The head, target, source and inactivity parts add up to the following.
    entry.head + entry.target + entry.source + entry.inactivity =
      -- The rewards of each flag, then of inactivity, as the epoch transition applies them in turn.
      (((flags ++ [inactivity]).map fun deltas =>
        (deltas.rewards.getD entry.validatorIndex.toNat 0).toNat).sum : Nat) -
      -- The penalties of the same deltas are taken off.
      (((flags ++ [inactivity]).map fun deltas =>
        (deltas.penalties.getD entry.validatorIndex.toNat 0).toNat).sum : Nat) := by
  have length : flags.length = 3 := by
    rw [mapM_ok_length flagged]
    simp [PARTICIPATION_FLAG_WEIGHTS]
  obtain ⟨sourced, targeted, headed, _, inactive⟩ :=
    attestationRewards_parts_of_altair altair answered flagged penalized member
  obtain ⟨source, target, head, rfl⟩ : ∃ source target head, flags = [source, target, head] := by
    match flags, length with
    | [source, target, head], _ => exact ⟨source, target, head, rfl⟩
  rw [netDelta_value sourced, netDelta_value targeted, netDelta_value headed,
    netDelta_value inactive]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, Int.natCast_add, Int.natCast_zero]
  omega

/-! ## Balances

When the penalties do not exhaust the balance, the balance moves by exactly the sum of the parts.
-/

/-- Before Altair, the rewards step moves a balance by the parts and the inclusion deltas. -/
theorem attestationRewards_balance_of_lt_altair {config : Config}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The current epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH) {after : BeaconState preset fork}
    -- The rewards and penalties step succeeds with the state `after`.
    (applied : processRewardsAndPenalties config state = .ok after)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    {inclusionRewards inclusionPenalties : Array Gwei}
    -- The inclusion deltas are `inclusionRewards` and `inclusionPenalties`.
    (included : getInclusionDelayDeltas config state before =
        .ok { rewards := inclusionRewards, penalties := inclusionPenalties })
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) {balance : Gwei}
    -- Its validator holds `balance`.
    (held : state.balances.data[entry.validatorIndex.toNat]? = some balance)
    -- The balance plus the reward covers the penalty.
    (covered : ∀ rewards penalties,
      getAttestationDeltas config state before = .ok { rewards, penalties } →
        (penalties.getD entry.validatorIndex.toNat 0).toNat ≤
          balance.toNat + (rewards.getD entry.validatorIndex.toNat 0).toNat) :
    -- After the step the validator holds a balance `raised`.
    ∃ raised, after.balances.data[entry.validatorIndex.toNat]? = some raised ∧
      -- It moves by the four parts and the inclusion reward, which holds the proposer shares too.
      (raised.toNat : Int) = balance.toNat + entry.head + entry.target + entry.source +
        entry.inactivity + ((inclusionRewards.getD entry.validatorIndex.toNat 0).toNat : Int) := by
  obtain ⟨rewards, penalties, deltas, steps⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before later applied
  have indexMem := mem_selectValidators_of_answered answered member
  have total := attestationRewards_sum_of_lt_altair before answered deltas included member
  obtain ⟨balance', held', noWrap, stepped⟩ :=
    (steps entry.validatorIndex.toNat).1 (lt_of_mem_selectValidators indexMem)
  obtain rfl := Option.some.inj (held.symm.trans held')
  refine ⟨_, stepped, ?_⟩
  have cover := covered rewards penalties deltas
  have added : (balance + rewards.getD entry.validatorIndex.toNat 0).toNat =
      balance.toNat + (rewards.getD entry.validatorIndex.toNat 0).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by simpa [UInt64.size] using noWrap)
  rw [Uint64.toNat_saturatingSub, added]
  omega

/-- From Altair, the rewards and penalties step moves a balance by the parts of its rewards. -/
theorem attestationRewards_balance_of_altair {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The current epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH) {after : BeaconState preset fork}
    -- The rewards and penalties step succeeds with the state `after`.
    (applied : processRewardsAndPenalties config state = .ok after)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    -- The attestation rewards answer `entries` for the identifiers `ids`.
    (answered : attestationRewards config state ids = .ok entries)
    -- The entry is one of the answer.
    {entry : AttestationRewards} (member : entry ∈ entries) {balance : Gwei}
    -- Its validator holds `balance`.
    (held : state.balances.data[entry.validatorIndex.toNat]? = some balance)
    -- The penalties of the epoch do not exceed the balance, so that no step stops at zero.
    (covered : ∀ flags inactivity,
      (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
          (getFlagIndexDeltas state altair) = .ok flags →
        getInactivityPenaltyDeltas config state = .ok inactivity →
        ((flags ++ [inactivity]).map fun deltas =>
          (deltas.penalties.getD entry.validatorIndex.toNat 0).toNat).sum ≤ balance.toNat) :
    -- After the step the validator holds a balance `raised`.
    ∃ raised, after.balances.data[entry.validatorIndex.toNat]? = some raised ∧
      -- It moves by the head, target, source and inactivity parts.
      (raised.toNat : Int) = balance.toNat + entry.head + entry.target + entry.source +
        entry.inactivity := by
  obtain ⟨flags, inactivity, flagged, penalized, steps⟩ :=
    processRewardsAndPenalties_balances_of_altair altair later applied
  have indexMem := mem_selectValidators_of_answered answered member
  have total := attestationRewards_sum_of_altair altair answered flagged penalized member
  obtain ⟨stepped, run, _⟩ := steps entry.validatorIndex.toNat
  have inside := lt_of_mem_selectValidators indexMem
  have raised := foldlM_toNat entry.validatorIndex.toNat _ balance _ (run inside balance held)
    (covered flags inactivity flagged penalized)
  rw [stepped inside, held, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  omega

/-! ## The state and the response

The answer reads the state that the rewards step of the epoch transition reads.
-/

/-- Adding an amount to some deltas succeeds only for an index inside them. -/
private theorem lt_size_of_addDelta {deltas result : Array Gwei} {index : ValidatorIndex}
    {amount : Gwei} (computed : addDelta deltas index amount = .ok result) :
    index.toNat < deltas.size := by
  unfold addDelta at computed
  split at computed
  · assumption
  · cases computed

/-- A fold succeeds from entries below those of a fold that succeeds, when each step does so. -/
private theorem foldlM_exists_ok_of_le
    {step other : Array Gwei → ValidatorIndex → Except TransitionError (Array Gwei)}
    -- From entries of the same size and below, `step` succeeds where `other` does, and stays so.
    (stepped : ∀ low high index next, low.size = high.size →
      (∀ j, (low.getD j 0).toNat ≤ (high.getD j 0).toNat) → other high index = .ok next →
      ∃ lower, step low index = .ok lower ∧ lower.size = next.size ∧
        ∀ j, (lower.getD j 0).toNat ≤ (next.getD j 0).toNat) :
    -- The indices, the low and high entries at the start, and the result of `other`.
    ∀ (indices : List ValidatorIndex) (low high result : Array Gwei),
      -- The low entries have the size of the high ones.
      low.size = high.size →
      -- Each low entry is at most the high entry at its position.
      (∀ j, (low.getD j 0).toNat ≤ (high.getD j 0).toNat) →
      -- The fold of `other` from the high entries succeeds.
      indices.foldlM other high = .ok result →
      -- Then the fold of `step` from the low entries succeeds too.
      ∃ lower, indices.foldlM step low = .ok lower
  | [], low, _, _, _, _, _ => ⟨low, rfl⟩
  | index :: rest, low, high, result, sized, below, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, otherOk, folded⟩ := computed
    obtain ⟨lower, stepOk, lowerSized, lowerBelow⟩ := stepped low high index middle sized below
      otherOk
    obtain ⟨final, finalOk⟩ :=
      foldlM_exists_ok_of_le stepped rest lower middle result lowerSized lowerBelow folded
    exact ⟨final, by rw [List.foldlM_cons, stepOk]; exact finalOk⟩

/-- Before Altair, the attesters' own inclusion parts succeed when the inclusion deltas do. -/
private theorem attesterInclusionRewards_exists_ok (before : fork < .altair)
    {deltas : RewardsAndPenalties}
    (inclusion : getInclusionDelayDeltas config state before = .ok deltas) :
    ∃ parts, attesterInclusionRewards config state before = .ok parts := by
  simp only [getInclusionDelayDeltas, bind_ok_iff, liftAccessor_ok] at inclusion
  obtain ⟨attestations, attestationsOk, signers, signersOk, attesters, attestersOk, total,
    totalOk, rewards, folded, -⟩ := inclusion
  simp only [attesterInclusionRewards, attestationsOk, signersOk, attestersOk, totalOk,
    liftAccessor, Except.mapError, bind, Except.bind]
  refine foldlM_exists_ok_of_le ?_ attesters _ _ rewards rfl (fun _ => le_refl _) folded
  intro low high index next sized below computed
  unfold addInclusionReward at computed
  split at computed
  · rename_i attestation found
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨base, baseOk, _, -, raised, raisedOk, reward, rewardOk, added⟩ := computed
    have inside : index.toNat < low.size := by
      rw [sized, ← addDelta_size raisedOk]; exact lt_size_of_addDelta added
    have fits := (next.getD index.toNat 0).toNat_lt
    rw [addDelta_getD added, addDelta_getD raisedOk] at fits
    obtain ⟨lower, lowerOk⟩ := addDelta_exists_ok (amount := reward) inside (by
      have := below index.toNat
      simp only [↓reduceIte] at fits
      omega)
    refine ⟨lower, ?_, ?_, fun j => ?_⟩
    · simp only [found, baseOk, rewardOk, lowerOk]
    · rw [addDelta_size lowerOk, addDelta_size added, addDelta_size raisedOk, sized]
    · rw [addDelta_getD lowerOk, addDelta_getD added, addDelta_getD raisedOk]
      have := below j
      split <;> split <;> omega
  · cases computed

/-- Attesters' own inclusion rewards cover every validator. -/
private theorem attesterInclusionRewards_size {before : fork < .altair} {parts : Array Gwei}
    (computed : attesterInclusionRewards config state before = .ok parts) :
    parts.size = state.validators.data.size := by
  simp only [attesterInclusionRewards, bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, _, _, folded⟩ := computed
  refine foldlM_ok_invariant (fun a : Array Gwei => a.size = state.validators.data.size)
    (fun _ _ _ size step => ?_) (by simp) folded
  split at step
  · simp only [bind_ok_iff] at step
    obtain ⟨_, _, _, _, added⟩ := step
    exact (addDelta_size added).trans size
  · cases step

private theorem netDelta_of_lt {deltas : RewardsAndPenalties} {i n : Nat}
    (inside : i < n) (sized : deltas.rewards.size = n ∧ deltas.penalties.size = n) :
    ∃ value, netDelta deltas i = .ok value :=
  ⟨_, netDelta_ok_iff.mpr ⟨by rwa [sized.1], by rwa [sized.2], rfl⟩⟩

/-- Whenever the rewards step succeeds after the first epoch, so does the answer. -/
theorem attestationRewards_ok {config : Config} (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    {after : BeaconState preset fork}
    (applied : processRewardsAndPenalties config state = .ok after) (ids : List ValidatorId) :
    ∃ entries, attestationRewards config state ids = .ok entries := by
  by_cases altair : .altair ≤ fork
  · obtain ⟨flags, inactivity, flagged, penalized, _⟩ :=
      processRewardsAndPenalties_balances_of_altair altair later applied
    have length : flags.length = 3 := by
      rw [mapM_ok_length flagged]
      simp [PARTICIPATION_FLAG_WEIGHTS]
    obtain ⟨source, target, head, rfl⟩ : ∃ source target head, flags = [source, target, head] := by
      match flags, length with
      | [source, target, head], _ => exact ⟨source, target, head, rfl⟩
    simp only [attestationRewards, altair, ↓reduceDIte, penalized, flagged, bind_ok_iff,
      Except.ok.injEq, exists_eq_left']
    apply mapM_exists_ok
    intro index selected
    have inside := lt_of_mem_selectValidators selected
    have flag (delta) (mem : delta ∈ [source, target, head]) : ∃ value,
        netDelta delta index.toNat = .ok value := by
      obtain ⟨_, _, computed⟩ := mapM_ok_mem flagged delta mem
      exact netDelta_of_lt inside (getFlagIndexDeltas_size computed)
    obtain ⟨_, sourceOk⟩ := flag source (by simp)
    obtain ⟨_, targetOk⟩ := flag target (by simp)
    obtain ⟨_, headOk⟩ := flag head (by simp)
    obtain ⟨_, inactivityOk⟩ := netDelta_of_lt inside (getInactivityPenaltyDeltas_size penalized)
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨_, _, headOk, _, targetOk, _, sourceOk, _, inactivityOk, rfl⟩
  · have before := Nat.lt_of_not_le altair
    obtain ⟨rewards, penalties, deltas, _⟩ :=
      processRewardsAndPenalties_balances_of_lt_altair before later applied
    obtain ⟨source, target, head, inclusion, inactivity, sourceOk, targetOk, headOk,
      inclusionOk, inactivityOk, _⟩ := getAttestationDeltas_getD before deltas
    obtain ⟨parts, partsOk⟩ := attesterInclusionRewards_exists_ok before inclusionOk
    simp only [attestationRewards, altair, ↓reduceDIte, inactivityOk, sourceOk, targetOk,
      headOk, partsOk, bind_ok_iff, Except.ok.injEq, exists_eq_left']
    apply mapM_exists_ok
    intro index selected
    have inside := lt_of_mem_selectValidators selected
    obtain ⟨_, sourceRead⟩ := netDelta_of_lt inside
      (getAttestationComponentDeltas_size (bind_ok_iff.mp sourceOk).choose_spec.2)
    obtain ⟨_, targetRead⟩ := netDelta_of_lt inside
      (getAttestationComponentDeltas_size (bind_ok_iff.mp targetOk).choose_spec.2)
    obtain ⟨_, headRead⟩ := netDelta_of_lt inside
      (getAttestationComponentDeltas_size (bind_ok_iff.mp headOk).choose_spec.2)
    obtain ⟨_, inactivityRead⟩ := netDelta_of_lt inside
      (getInactivityPenaltyDeltas_size inactivityOk)
    have partInside : index.toNat < parts.size := by rwa [attesterInclusionRewards_size partsOk]
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq]
    exact ⟨_, _, headRead, _, targetRead, _, sourceRead, _, rewardEntry_of_lt partInside 0,
      _, inactivityRead, rfl⟩

/-- From Altair, the ideal reward of one flag computes under the bounds of the rewards step. -/
private theorem idealFlagReward_exists_ok {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- The total active balance is `total`.
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- It is at most the budget or one increment.
    (high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)
    -- The index names a validator of the registry.
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size)
    -- Its base reward is `base`.
    {base : Gwei} (based : getBaseReward state total index = .ok base)
    -- It is at most the bound on base rewards.
    (baseLe : base.toNat ≤ preset.baseRewardCeiling)
    -- A flag.
    (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    -- The ideal reward of the flag computes.
    ∃ reward, idealFlagReward state altair flagIndex index = .ok reward := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨participating, participatingOk, inRange⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair flagIndex.val.toUInt64 (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized
  obtain ⟨participatingBalance, balanceOk, balanceLe⟩ :=
    getTotalBalance_exists_ok inRange (Nat.lt_of_le_of_lt summed budgetLt)
  -- The increments of the validators that set the flag are at most those of the budget.
  have participatingLe : (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget := toNat_div_le_budgetIncrements (by omega)
  -- The active increments times the weight denominator fit, and are positive.
  have activeFits : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      WEIGHT_DENOMINATOR.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (toNat_div_le_budgetIncrements high)) fit.activeIncrements
  have activePos : 0 < (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_pos (UInt64.le_iff_toNat_le.mp low) incPos
  -- The base reward times the weight, and that times the increments that set the flag, fit.
  have numerator := fit.flagNumerator _ (List.getElem_mem flagIndex.isLt)
  have fits : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
      (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) participatingLe) numerator
  have weighted : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (one_le_budgetIncrements positive budget))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) (Nat.le_refl _))
        numerator)
  have zeros : index.toNat < (Array.replicate state.validators.data.size (0 : Gwei)).size := by
    simpa using inside
  -- The answer runs one step of the flag deltas from zero entries, with the flag set.
  obtain ⟨next, stepped, sizeRewards, -⟩ := addFlagDelta_exists_ok
    (participated := Array.replicate state.validators.data.size true)
    (isInInactivityLeak_eq_ok finalized) activeFits activePos based weighted fits zeros zeros
    (replicate_getD_zero _ _) (replicate_getD_zero _ _)
  have readable : index.toNat < next.rewards.size := by
    rw [sizeRewards]
    exact zeros
  refine ⟨next.rewards.getD index.toNat 0, ?_⟩
  simp only [idealFlagReward, liftAccessor, liftArith, participatingOk, balanceOk, totalOk,
    Uint64.divChecked, positive, ↓reduceIte, stepped, rewardEntry_of_lt readable 0,
    Except.mapError, bind, Except.bind]

/-- The distinct eligible balances compute when every eligible index names a validator. -/
private theorem idealBalances_ok_of_eligible {eligible : List ValidatorIndex}
    (eligibleOk : getEligibleValidatorIndices state = .ok eligible)
    (valid : ∀ index ∈ eligible, ∃ validator, getValidator state index = .ok validator) :
    ∃ balances, idealBalances state = .ok balances := by
  obtain ⟨firsts, folded⟩ := foldlM_exists_ok_of_invariant (fun _ => True)
    (g := fun (found : List (Gwei × ValidatorIndex)) (index : ValidatorIndex) => do
      let balance := (← liftAccessor (getValidator state index)).effectiveBalance
      if found.any (·.1 == balance) then return found else return found ++ [(balance, index)])
    (fun acc index member _ => by
      obtain ⟨validator, read⟩ := valid index member
      simp only [liftAccessor, read, Except.mapError, bind, Except.bind]
      split <;> exact ⟨_, rfl, trivial⟩) [] trivial
  refine ⟨firsts.mergeSort fun a b => a.1.toNat ≤ b.1.toNat, ?_⟩
  unfold idealBalances
  simp only [eligibleOk, bind, Except.bind]
  simp only [bind, Except.bind] at folded
  rw [folded]
  rfl

/-- From Altair, the ideal attestation rewards compute under the bounds of the rewards step. -/
theorem idealAttestationRewards_ok_of_altair {config : Config} {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds of the rewards step; their score and configuration parts are not used here.
    (fit : RewardsFit preset config budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Each effective balance is at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state) :
    -- The ideal attestation rewards compute.
    ∃ ideal, idealAttestationRewards config state = .ok ideal := by
  obtain ⟨total, totalOk, low, highCases⟩ :=
    getTotalActiveBalance_exists_ok within (Nat.lt_of_le_of_lt summed fit.budget_lt)
  have high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
    rcases highCases with same | le
    · rw [same]
      exact Nat.le_max_left _ _
    · omega
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le positive fit.perIncrement low
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
  obtain ⟨balances, balanced⟩ := idealBalances_ok_of_eligible eligibleOk fun index member =>
    ⟨_, getValidator_eq_ok_iff.mpr
      (Array.getElem?_eq_getElem (getEligibleValidatorIndices_lt within eligibleOk index member))⟩
  -- Each balance is read at a validator of the registry, whose three flags compute.
  obtain ⟨ideal, idealOk⟩ := mapM_exists_ok (xs := balances)
    (f := fun pair => idealRewardsOf config state pair.1 pair.2) fun pair member => by
      obtain ⟨validator, read, -⟩ := idealBalances_named balanced pair member
      have found := getValidator_eq_ok_iff.mp read
      obtain ⟨base, based, baseLe⟩ := getBaseReward_le altair positive perOk perLe
        (fit.baseRewardCeiling_lt positive) found (capped validator (Array.mem_of_getElem? found))
      have flag := idealFlagReward_exists_ok altair positive fit within summed finalized sized
        totalOk low high (Array.getElem?_eq_some_iff.mp found).1 based baseLe
      obtain ⟨head, headOk⟩ := flag ⟨TIMELY_HEAD_FLAG_INDEX.toNat, by decide⟩
      obtain ⟨target, targetOk⟩ := flag ⟨TIMELY_TARGET_FLAG_INDEX.toNat, by decide⟩
      obtain ⟨source, sourceOk⟩ := flag ⟨TIMELY_SOURCE_FLAG_INDEX.toNat, by decide⟩
      simp only [idealRewardsOf, altair, dite_true, headOk, targetOk, sourceOk, bind,
        Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  refine ⟨ideal, ?_⟩
  simp only [idealAttestationRewards, balanced, bind, Except.bind]
  exact idealOk

/-- Before Altair, the ideal reward of one kind of vote computes under bounds on its inputs. -/
private theorem idealComponentReward_exists_ok {attestations : Array (PendingAttestation preset)}
    {index : ValidatorIndex} {total base matched : Gwei} {ceiling budget : Nat}
    -- The increment is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- The base reward of the validator is `base`.
    (based : getBaseReward state total index = .ok base)
    -- It is at most `ceiling`.
    (baseLe : base.toNat ≤ ceiling)
    -- The unslashed signers of the attestations hold the balance `matched`.
    (matchedOk : getAttestingBalance config state attestations = .ok matched)
    -- It is at most the budget or one increment.
    (matchedLe : matched.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)
    -- The bound on base rewards times the increments of the budget fits in 64 bits.
    (fits : ceiling * preset.budgetIncrements budget < 2 ^ 64) :
    -- The ideal reward of the vote computes.
    ∃ reward, idealComponentReward config state attestations index = .ok reward := by
  obtain ⟨delta, deltaOk⟩ := componentDelta_exists_ok (isInInactivityLeak_eq_ok finalized) true
    increment low (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul baseLe (toNat_div_le_budgetIncrements matchedLe)) fits)
  have read : attestingBalance config state attestations = .ok matched :=
    liftAccessor_ok.mpr matchedOk
  simp only [idealComponentReward, liftAccessor, totalOk, based, read, deltaOk, Except.mapError,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Before Altair, the ideal inactivity penalty computes when four base rewards fit. -/
private theorem idealInactivityPenalty_exists_ok {index : ValidatorIndex} {total base : Gwei}
    -- The proposer reward quotient is not 0.
    (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The index names a validator of the registry.
    (inside : index.toNat < state.validators.data.size)
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The base reward of the validator is `base`.
    (based : getBaseReward state total index = .ok base)
    -- Four base rewards fit in 64 bits.
    (fits : BASE_REWARDS_PER_EPOCH.toNat * base.toNat < 2 ^ 64) :
    -- The ideal inactivity penalty computes.
    ∃ penalty, idealInactivityPenalty state index = .ok penalty := by
  simp only [idealInactivityPenalty, isInInactivityLeak_eq_ok finalized, bind, Except.bind]
  -- In a leak the target vote matched, so the penalty never multiplies by the finality delay.
  split
  · have value : (BASE_REWARDS_PER_EPOCH * base).toNat = 4 * base.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]
      rfl
    -- The proposer share is at most one base reward, so the four cover it.
    have share : base / preset.PROPOSER_REWARD_QUOTIENT ≤ BASE_REWARDS_PER_EPOCH * base := by
      rw [UInt64.le_iff_toNat_le, value, UInt64.toNat_div]
      exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
    have zeros : index.toNat < (Array.replicate state.validators.data.size (0 : Gwei)).size := by
      simpa using inside
    obtain ⟨penalties, added⟩ := addDelta_exists_ok_of_zero
      (BASE_REWARDS_PER_EPOCH * base - base / preset.PROPOSER_REWARD_QUOTIENT) zeros
      (replicate_getD_zero _ _)
    have readable : index.toNat < penalties.size := by
      rw [addDelta_size added]
      exact zeros
    have hit : (Array.replicate state.validators.data.size true).getD index.toNat false =
        true := by
      simp [Array.getD_eq_getD_getElem?, inside]
    simp only [totalOk, getFinalityDelay_eq_ok finalized, addInactivityPenalty, liftAccessor,
      liftArith, based, Uint64.mulChecked_of_lt fits, proposerReward, Uint64.divChecked, quotient,
      Uint64.subChecked, share, added, hit, ↓reduceIte, Except.mapError, bind, Except.bind, pure,
      Except.pure, rewardEntry_of_lt readable 0]
    exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩

/-- Before Altair, the ideal attestation rewards compute under bounds of the rewards step. -/
theorem idealAttestationRewards_ok_of_lt_altair {budget epochBound : Nat}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The increment is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The proposer reward quotient is not 0.
    (quotient : preset.PROPOSER_REWARD_QUOTIENT ≠ 0)
    -- An epoch has two slots at least, and its buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The bounds of the rewards step; their epoch bound is free, so 0 will do.
    (fit : RewardsFitBeforeAltair preset budget epochBound)
    -- The current epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The state is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the length of that buffer is below `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Each effective balance is at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The committee and the signers of each recent pending attestation succeed.
    (resolved : PendingResolved config state)
    -- Each recent pending attestation is as inclusion in a block stored it.
    (wellFormed : PendingWellFormed state) :
    -- The ideal attestation rewards compute.
    ∃ ideal, idealAttestationRewards config state = .ok ideal := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  have rewardsFit := fit.rewards
  have penaltiesFit := fit.penalties
  rw [Nat.mul_assoc] at rewardsFit
  obtain ⟨total, totalOk, low, -⟩ :=
    getTotalActiveBalance_exists_ok within (Nat.lt_of_le_of_lt summed budgetLt)
  -- The votes that match the source, the target and the head of the previous epoch compute.
  obtain ⟨source, sourceOk, sourceIn⟩ : ∃ source,
      getMatchingSourceAttestations state before (getPreviousEpoch state) = .ok source ∧
        ∀ attestation ∈ source, attestation ∈ (state.previousEpochAttestations before).data ∨
          attestation ∈ (state.currentEpochAttestations before).data :=
    ⟨_, getMatchingSourceAttestations_eq_ok before (.inl rfl), fun _ => mem_recent_of_mem_source⟩
  obtain ⟨target, targetOk, targetIn⟩ := getMatchingTargetAttestations_exists_ok before
    (.inl rfl) (getBlockRoot_exists_ok roots last room (.inl rfl))
  obtain ⟨head, headOk, headIn⟩ :=
    getMatchingHeadAttestations_exists_ok before roots last room later wellFormed
  -- Each of the three has signers, so its balance computes, at most one increment or the budget.
  have weighed {attestations : Array (PendingAttestation preset)}
      (recent : ∀ attestation ∈ attestations,
        attestation ∈ (state.previousEpochAttestations before).data ∨
          attestation ∈ (state.currentEpochAttestations before).data) :
      ∃ matched, getAttestingBalance config state attestations = .ok matched ∧
        matched.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
    obtain ⟨matched, matchedOk, matchedLe⟩ := getAttestingBalance_exists_ok
      (Nat.lt_of_le_of_lt summed budgetLt)
      fun attestation member => resolved before attestation (recent attestation member)
    exact ⟨matched, matchedOk, le_trans matchedLe (max_le_max (le_refl _) summed)⟩
  obtain ⟨_, sourceMatched, sourceLe⟩ := weighed sourceIn
  obtain ⟨_, targetMatched, targetLe⟩ :=
    weighed fun attestation member => mem_recent_of_mem_source (targetIn attestation member)
  obtain ⟨_, headMatched, headLe⟩ :=
    weighed fun attestation member => .inl (headIn attestation member)
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within
  obtain ⟨balances, balanced⟩ := idealBalances_ok_of_eligible eligibleOk fun index member =>
    ⟨_, getValidator_eq_ok_iff.mpr
      (Array.getElem?_eq_getElem (getEligibleValidatorIndices_lt within eligibleOk index member))⟩
  -- Each balance is read at a validator of the registry, whose parts compute.
  obtain ⟨ideal, idealOk⟩ := mapM_exists_ok (xs := balances)
    (f := fun pair => idealRewardsOf config state pair.1 pair.2) fun pair member => by
      obtain ⟨validator, read, -⟩ := idealBalances_named balanced pair member
      have found := getValidator_eq_ok_iff.mp read
      have cap := capped validator (Array.mem_of_getElem? found)
      obtain ⟨base, based, baseAt⟩ :=
        getBaseReward_exists_le_of_lt_altair before increment fit.product low found cap
      have baseLe := le_trans baseAt (baseRewardBoundBeforeAltair_mono cap)
      have fits : preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance *
          preset.budgetIncrements budget < 2 ^ 64 := by omega
      obtain ⟨_, headReward⟩ := idealComponentReward_exists_ok increment finalized totalOk low
        based baseLe headMatched headLe fits
      obtain ⟨_, targetReward⟩ := idealComponentReward_exists_ok increment finalized totalOk low
        based baseLe targetMatched targetLe fits
      obtain ⟨_, sourceReward⟩ := idealComponentReward_exists_ok increment finalized totalOk low
        based baseLe sourceMatched sourceLe fits
      obtain ⟨_, penalty⟩ := idealInactivityPenalty_exists_ok quotient finalized
        (Array.getElem?_eq_some_iff.mp found).1 totalOk based (by
          rw [show BASE_REWARDS_PER_EPOCH.toNat = 4 from rfl]
          omega)
      have inclusion : inclusionAttesterReward preset base 1 =
          .ok (base - base / preset.PROPOSER_REWARD_QUOTIENT) :=
        inclusionAttesterReward_ok_iff.mpr ⟨quotient, by decide, by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_div]
            exact Nat.div_le_self _ _)), UInt64.toNat_div]
          exact (Nat.div_one _).symm⟩
      simp only [idealRewardsOf, notAltair, ↓reduceDIte, liftAccessor, totalOk, based, inclusion,
        headOk, targetOk, sourceOk, headReward, targetReward, sourceReward, penalty,
        Except.mapError, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  refine ⟨ideal, ?_⟩
  simp only [idealAttestationRewards, balanced, bind, Except.bind]
  exact idealOk

/-- The epoch transition runs its rewards step on the state that the answer reads.

This holds when the epoch transition succeeds. -/
theorem processEpoch_stateBeforeRewards {config : Config} {checks : SignatureChecks}
    {after : BeaconState preset fork} (applied : processEpoch config checks state = .ok after) :
    ∃ rewarded middle, stateBeforeRewards config state = .ok rewarded ∧
      processRewardsAndPenalties config rewarded = .ok middle := by
  obtain ⟨inactive, middle, head, middleOk, -⟩ := processEpoch_cut .rewards applied
  -- Justification and the update of the scores are the stages before the rewards.
  change EpochTrace _ [.justification, .inactivity] _ _ at head
  obtain _ | ⟨justifiedOk, head⟩ := head
  obtain _ | ⟨inactiveOk, head⟩ := head
  cases head
  refine ⟨inactive, middle, ?_, EpochStage.action_cases.mp middleOk⟩
  have justifiedOk : processJustificationAndFinalization config state = .ok _ :=
    EpochStage.action_cases.mp justifiedOk
  have inactiveOk := EpochStage.action_cases.mp inactiveOk
  by_cases altair : .altair ≤ fork
  · simp only [EpochStage.Edge, altair, ↓reduceDIte] at inactiveOk
    simp only [stateBeforeRewards, altair, ↓reduceDIte, justifiedOk, inactiveOk, bind,
      Except.bind]
  · simp only [EpochStage.Edge, altair, ↓reduceDIte] at inactiveOk
    subst inactiveOk
    simp only [stateBeforeRewards, altair, ↓reduceDIte, justifiedOk, bind, Except.bind, pure,
      Except.pure]

/-- An answer reads a state at the end of an epoch past the first, for the epoch before. -/
theorem attestationRewardsResponse_ok {config : Config} {epoch : Epoch}
    {ids : List ValidatorId} {envelope : ApiEnvelope}
    -- The endpoint answers `envelope` for the epoch and the identifiers.
    (answered : attestationRewardsResponse config state epoch ids = .ok envelope) :
    -- The current epoch is past the first.
    getCurrentEpoch state ≠ GENESIS_EPOCH ∧
      -- The requested epoch is the one before.
      getPreviousEpoch state = epoch ∧
      -- The state is at the last slot of its epoch.
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      -- The state that the rewards step reads is `rewarded`.
      ∃ rewarded ideal entries, stateBeforeRewards config state = .ok rewarded ∧
        -- The ideal rewards are read from it.
        idealAttestationRewards config rewarded = .ok ideal ∧
        -- The total rewards are read from it.
        attestationRewards config rewarded ids = .ok entries ∧
        -- Each signed amount of both fits 64 bits, as the response types require.
        ideal.all (·.fitsInt64) = true ∧ entries.all (·.fitsInt64) = true ∧
        -- The answer holds the ideal rewards, then the total rewards.
        envelope = { data := .mkObj [("ideal_rewards", .arr (ideal.map (·.toJson)).toArray),
          ("total_rewards", .arr (entries.map (·.toJson)).toArray)] } := by
  unfold attestationRewardsResponse at answered
  by_cases unknown : getCurrentEpoch state = GENESIS_EPOCH ∨ getPreviousEpoch state ≠ epoch ∨
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0
  · simp only [unknown, ↓reduceIte, bind_ok_iff] at answered
    obtain ⟨_, thrown, _⟩ := answered
    cases thrown
  · simp only [unknown, ↓reduceIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at answered
    obtain ⟨rewarded, rewardedOk, ideal, idealOk, entries, entriesOk, _, fits, rfl⟩ := answered
    simp only [not_or, not_not] at unknown
    have fit := ensure_ok_iff.mp fits
    rw [Bool.and_eq_true] at fit
    exact ⟨unknown.1, unknown.2.1, unknown.2.2, rewarded, ideal, entries, rewardedOk, idealOk,
      entriesOk, fit.1, fit.2, rfl⟩

/-- The answer gets the error of an amount out of range, code 500, exactly in these cases. -/
theorem attestationRewardsResponse_eq_rewardOutOfRange_iff {config : Config} {epoch : Epoch}
    {ids : List ValidatorId} :
    -- The endpoint fails with the error of an amount out of range.
    attestationRewardsResponse config state epoch ids = .error rewardOutOfRange ↔
      -- The current epoch is past the first.
      getCurrentEpoch state ≠ GENESIS_EPOCH ∧
        -- The requested epoch is the one before.
        getPreviousEpoch state = epoch ∧
        -- The state is at the last slot of its epoch.
        (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        -- The state that the rewards step reads is `rewarded`.
        ∃ rewarded ideal entries, stateBeforeRewards config state = .ok rewarded ∧
          -- The ideal rewards compute on it.
          idealAttestationRewards config rewarded = .ok ideal ∧
          -- The total rewards compute on it.
          attestationRewards config rewarded ids = .ok entries ∧
          -- An amount of one of them does not fit the signed 64-bit range.
          (ideal.all (·.fitsInt64) = false ∨ entries.all (·.fitsInt64) = false) := by
  unfold attestationRewardsResponse
  by_cases unknown : getCurrentEpoch state = GENESIS_EPOCH ∨ getPreviousEpoch state ≠ epoch ∨
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0
  · -- Such a state gets the error of an epoch not known, with code 404.
    simp only [unknown, ↓reduceIte]
    refine iff_of_false ?_ ?_
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, epochNotKnown,
        rewardOutOfRange, internalError]
    · rintro ⟨genesis, previous, last, -⟩
      rcases unknown with same | other | other
      · exact genesis same
      · exact other previous
      · exact other last
  · simp only [unknown, ↓reduceIte]
    simp only [not_or, not_not] at unknown
    obtain ⟨genesis, previous, last⟩ := unknown
    simp only [ne_eq, genesis, not_false_eq_true, previous, last, true_and]
    -- A failed computation gets the error that names no attestation rewards.
    cases rewardedOk : stateBeforeRewards config state with
    | error fault =>
      simp [Except.mapError, bind, Except.bind, rewardOutOfRange, internalError, toString]
    | ok rewarded =>
    cases idealOk : idealAttestationRewards config rewarded with
    | error fault =>
      simp [idealOk, Except.mapError, bind, Except.bind, rewardOutOfRange, internalError,
        toString]
    | ok ideal =>
    cases entriesOk : attestationRewards config rewarded ids with
    | error fault =>
      simp [idealOk, entriesOk, Except.mapError, bind, Except.bind, rewardOutOfRange,
        internalError, toString]
    | ok entries =>
    -- Both lists compute, so the answer is the check of the range, or the JSON after it.
    simp only [idealOk, entriesOk, Except.mapError, bind, Except.bind, Except.ok.injEq,
      exists_and_left, exists_eq_left']
    cases ideal.all (·.fitsInt64) <;> cases entries.all (·.fitsInt64) <;>
        simp [ensure, pure, Except.pure]

/-- For a state from Altair, each computed part of a vote lies strictly between `-2^58` and `2^58`.

The parts of a vote are those of the head, the target and the source. -/
theorem attestationRewards_flags_lt_of_altair {config : Config} (altair : .altair ≤ fork)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    (answered : attestationRewards config state ids = .ok entries)
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -2 ^ 58 < entry.head ∧ entry.head < 2 ^ 58 ∧ -2 ^ 58 < entry.target ∧
      entry.target < 2 ^ 58 ∧ -2 ^ 58 < entry.source ∧ entry.source < 2 ^ 58 := by
  have parts := answered
  simp only [attestationRewards, altair, ↓reduceDIte, bind_ok_iff] at parts
  obtain ⟨_, penalized, flags, flagged, -⟩ := parts
  obtain ⟨sourced, targeted, headed, -, -⟩ :=
    attestationRewards_parts_of_altair altair answered flagged penalized member
  -- A reported component comes from one of the three computed flag deltas.
  have bound {amount : Int} (k : Nat) (inside : k < 3)
      (read : netDelta
          (flags.getD k { rewards := #[], penalties := #[] }) entry.validatorIndex.toNat =
          .ok amount) :
      -2 ^ 58 < amount ∧ amount < 2 ^ 58 := by
    have length : flags.length = 3 := by
      rw [mapM_ok_length flagged]
      simp [PARTICIPATION_FLAG_WEIGHTS]
    have ok : k < flags.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ok, Option.getD_some] at read
    obtain ⟨flagIndex, -, computed⟩ := mapM_ok_mem flagged flags[k] (List.getElem_mem ok)
    have := getFlagIndexDeltas_getD_lt computed entry.validatorIndex.toNat
    rw [netDelta_value read]
    simp only [List.get_eq_getElem] at this
    omega
  exact ⟨(bound 2 (by decide) headed).1, (bound 2 (by decide) headed).2,
    (bound 1 (by decide) targeted).1, (bound 1 (by decide) targeted).2,
    bound 0 (by decide) sourced⟩

/-- For a state from Altair, each computed inactivity part lies from minus a bound to zero.

That bound is `floor((2^64 - 1) / (B * Q))`, for score bias `B` and penalty quotient `Q`. -/
theorem attestationRewards_inactivity_le_of_altair {config : Config} (altair : .altair ≤ fork)
    {ids : List ValidatorId} {entries : List AttestationRewards}
    (answered : attestationRewards config state ids = .ok entries)
    {entry : AttestationRewards} (member : entry ∈ entries) :
    -(((2 ^ 64 - 1) / (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) : Nat) : Int) ≤
      entry.inactivity ∧ entry.inactivity ≤ 0 := by
  have parts := answered
  simp only [attestationRewards, altair, ↓reduceDIte, bind_ok_iff] at parts
  obtain ⟨_, penalized, _, flagged, -⟩ := parts
  obtain ⟨-, -, -, -, inactive⟩ :=
    attestationRewards_parts_of_altair altair answered flagged penalized member
  -- The inactivity deltas hold no reward, so the part is minus a bounded penalty.
  have bound := getInactivityPenaltyDeltas_getD_le_of_altair altair penalized
    entry.validatorIndex.toNat
  have noReward := getInactivityPenaltyDeltas_rewards penalized entry.validatorIndex.toNat
  rw [netDelta_value inactive]
  simp only [noReward, UInt64.toNat_zero]
  omega

/-- From Altair, the ideal reward of a flag is below `2^58`. -/
private theorem idealFlagReward_lt {altair : .altair ≤ fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {index : ValidatorIndex} {reward : Gwei}
    (computed : idealFlagReward state altair flagIndex index = .ok reward) :
    reward.toNat < 2 ^ 58 := by
  simp only [idealFlagReward, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, -, _, -, _, -, _, -, _, -, ⟨rewards, _⟩, stepped, read⟩ := computed
  obtain rfl := rewardEntry_value read
  -- One step of the flag deltas from zero entries adds less than `2^58`.
  have bound := (addFlagDelta_getD_self_lt stepped).1
  simp only [replicate_getD_zero, UInt64.toNat_zero, Nat.zero_add] at bound
  exact bound

/-- For a state from Altair, each computed ideal part of a vote lies from zero to below `2^58`.

Each ideal inactivity part is zero. -/
theorem idealAttestationRewards_lt_of_altair (altair : .altair ≤ fork)
    {ideal : List IdealAttestationRewards} (idealed : idealAttestationRewards config state =
      .ok ideal)
    {rates : IdealAttestationRewards} (member : rates ∈ ideal) :
    0 ≤ rates.head ∧ rates.head < 2 ^ 58 ∧ 0 ≤ rates.target ∧ rates.target < 2 ^ 58 ∧
      0 ≤ rates.source ∧ rates.source < 2 ^ 58 ∧ rates.inactivity = 0 := by
  obtain ⟨_, _, _, -, -, computed⟩ := idealAttestationRewards_mem idealed member
  simp only [idealRewardsOf, altair, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, ⟨head, headOk, rfl⟩, _, ⟨target, targetOk, rfl⟩, _, ⟨source, sourceOk, rfl⟩,
    rfl⟩ := computed
  have headLt := idealFlagReward_lt headOk
  have targetLt := idealFlagReward_lt targetOk
  have sourceLt := idealFlagReward_lt sourceOk
  dsimp only
  omega

/-- For a state from Altair, the answer never gets the error of an amount out of range, code 500.

It assumes that the inactivity penalty quotient of the fork is at least 2. -/
theorem attestationRewardsResponse_ne_rewardOutOfRange_of_altair (altair : .altair ≤ fork)
    (quotient : 2 ≤ (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    (config : Config) (epoch : Epoch) (ids : List ValidatorId) :
    attestationRewardsResponse config state epoch ids ≠ .error rewardOutOfRange := by
  intro refused
  obtain ⟨-, -, -, rewarded, ideal, entries, -, idealed, answered, unfit⟩ :=
    attestationRewardsResponse_eq_rewardOutOfRange_iff.mp refused
  -- With a zero score bias the bound is zero, and any other bias divides by at least the quotient.
  have cap : (2 ^ 64 - 1) / (config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) < 2 ^ 63 := by
    rcases Nat.eq_zero_or_pos config.INACTIVITY_SCORE_BIAS.toNat with zero | positive
    · rw [zero, Nat.zero_mul, Nat.div_zero]
      exact Nat.two_pow_pos 63
    · have atMost : (2 ^ 64 - 1) / (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) ≤ (2 ^ 64 - 1) / 2 :=
        Nat.div_le_div_left (Nat.le_trans quotient (Nat.le_mul_of_pos_left _ positive))
          (by decide)
      omega
  -- Each amount of both lists fits, so the check of the range passes.
  have idealFit : ideal.all (·.fitsInt64) = true := List.all_eq_true.mpr fun rates member => by
    have := idealAttestationRewards_lt_of_altair altair idealed member
    simp only [IdealAttestationRewards.fitsInt64, int64Fits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have totalFit : entries.all (·.fitsInt64) = true := List.all_eq_true.mpr fun entry member => by
    have := attestationRewards_flags_lt_of_altair altair answered member
    have := attestationRewards_inactivity_le_of_altair altair answered member
    simp only [AttestationRewards.fitsInt64, int64Fits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [idealFit, totalFit] at unfit
  simp at unfit

/-- Before Altair, at a total of one increment or more, a base reward is at most its cap bound. -/
private theorem baseReward_le_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- Every effective balance is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The total active balance is at least one increment.
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- Computing the base reward for `index` yields `base`.
    {index : ValidatorIndex} {base : Gwei} (computed : getBaseReward state total index = .ok base) :
    -- `base` is at most the bound on the base reward at that cap.
    base.toNat ≤ preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [getBaseReward, notAltair, ↓reduceIte, bind_ok_iff, liftArith, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨validator, read, reward, ⟨product, productOk, rootOk⟩, rfl⟩ := computed
  rw [Uint64.mulChecked_ok_iff] at productOk
  rw [Uint64.divChecked_ok_iff] at rootOk
  have root := Uint64.toNat_integerSquareroot total
  have rootLow := Nat.sqrt_le_sqrt (UInt64.le_iff_toNat_le.mp low)
  have rootPos := Nat.sqrt_pos.mpr positive
  have eff := capped validator (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp read))
  rw [UInt64.toNat_div, rootOk.2, productOk.2, root]
  exact Nat.div_le_div_right (Nat.le_trans (Nat.div_le_div_left rootLow rootPos)
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ eff)))

/-- A matched vote earns at most a base bound times the increments in the largest 64-bit amount. -/
private theorem voteReward_le {leak : Bool} {base matched total inc bound : Nat}
    -- The base reward is at most `bound`.
    (baseLe : base ≤ bound)
    -- The attesting balance fits in 64 bits.
    (matchedLt : matched < 2 ^ 64)
    -- The increment is positive and fits in 64 bits.
    (pos : 0 < inc) (small : inc < 2 ^ 64) :
    -- In a leak the reward is the base reward, else it scales with the attesting increments.
    (if leak then base else base * (matched / inc) / (total / inc)) ≤
      bound * ((2 ^ 64 - 1) / inc) := by
  have one : 0 < (2 ^ 64 - 1) / inc := Nat.div_pos (by omega) pos
  have ab : matched / inc ≤ (2 ^ 64 - 1) / inc := Nat.div_le_div_right (by omega)
  split
  · exact Nat.le_trans baseLe (Nat.le_mul_of_pos_right bound one)
  · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul baseLe ab)

/-- Before Altair, a vote reward is at most the matched-vote bound, a penalty the base bound. -/
private theorem componentDeltas_le_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- Every effective balance is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The registry fits in 64-bit indices.
    (indexable : state.RegistryIndexable) {config : Config}
    {attestations : Array (PendingAttestation preset)} {deltas : RewardsAndPenalties}
    -- Computing the component deltas succeeds.
    (computed : getAttestationComponentDeltas config state attestations = .ok deltas)
    (j : Nat) :
    -- Entry `j` of rewards is at most the vote bound,
    (deltas.rewards.getD j 0).toNat ≤
        preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat *
          ((2 ^ 64 - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ∧
      -- and entry `j` of penalties is at most the bound on the base reward at the cap.
      (deltas.penalties.getD j 0).toNat ≤
        preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨total, attesters, attestingBalance, totalOk, -, -, each⟩ :=
    getAttestationComponentDeltas_getD indexable computed
  have low := le_getTotalBalance (getTotalActiveBalance_ok totalOk)
  by_cases inside : j < state.validators.data.size
  · obtain ⟨eligible, -, no, yes⟩ := each j inside
    cases eligible
    · obtain ⟨r0, p0⟩ := no rfl
      simp [r0, p0]
    · obtain ⟨base, baseOk, present, absent⟩ := yes rfl
      have baseLe := baseReward_le_of_lt_altair before positive capped low baseOk
      by_cases mem : j.toUInt64 ∈ attesters
      · obtain ⟨leak, -, value, p0⟩ := present mem
        refine ⟨?_, by simp [p0]⟩
        rw [value]
        exact voteReward_le baseLe attestingBalance.toNat_lt positive
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
      · obtain ⟨r0, rfl⟩ := absent mem
        simp only [r0, UInt64.toNat_zero, Nat.zero_le, true_and]
        exact baseLe
  · have sizes := getAttestationComponentDeltas_size computed
    have r0 : deltas.rewards.getD j 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    have p0 : deltas.penalties.getD j 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    simp [r0, p0]

/-- Before Altair, one inactivity step adds at most four base bounds plus `(2^64 - 1) / Q`. -/
private theorem addInactivityPenalty_le_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- Every effective balance is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The total active balance is at least one increment.
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) {delay : Epoch}
    {targetMatched : Array Bool} {penalties next : Array Gwei} {index : ValidatorIndex}
    -- Applying one inactivity penalty step succeeds.
    (computed : addInactivityPenalty state total delay targetMatched penalties index = .ok next) :
    -- The entry grows by at most four base bounds, one per base reward of the epoch.
    --
    -- It also grows by at most `(2^64 - 1) / Q`, for the inactivity penalty quotient `Q`.
    (next.getD index.toNat 0).toNat ≤ (penalties.getD index.toNat 0).toNat +
      (4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat +
        (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  simp only [addInactivityPenalty, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨base, baseOk, full, fullOk, paidBack, ⟨_, -, paidBackOk⟩, paid, paidOk, computed⟩ :=
    computed
  rw [Uint64.mulChecked_ok_iff] at fullOk
  rw [Uint64.subChecked_ok_iff] at paidBackOk
  have first := addDelta_getD_self paidOk
  have baseLe := baseReward_le_of_lt_altair before positive capped low baseOk
  have four : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
  rw [four] at fullOk
  have paidLe : paidBack.toNat ≤
      4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat := by
    omega
  have scaledLe : ∀ scaled : UInt64,
      scaled.toNat / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat ≤
        (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat :=
    fun scaled => Nat.div_le_div_right (by have := scaled.toNat_lt; omega)
  generalize (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat =
    quotientBound at scaledLe ⊢
  cases matched : targetMatched.getD index.toNat false
  · simp only [matched, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok,
      mapError_ok_iff] at computed
    obtain ⟨validator, -, penalty, ⟨scaled, -, penaltyOk⟩, added⟩ := computed
    have second := addDelta_getD_self added
    rw [(Uint64.divChecked_ok_iff.mp penaltyOk).2] at second
    have := scaledLe scaled
    omega
  · simp only [matched, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    omega

/-- Before Altair, each inactivity penalty is at most four base bounds plus `(2^64 - 1) / Q`. -/
private theorem inactivityPenaltyDeltas_le_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair) {config : Config}
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- Every effective balance is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    {deltas : RewardsAndPenalties}
    -- Computing the inactivity penalty deltas succeeds.
    (computed : getInactivityPenaltyDeltas config state = .ok deltas) (j : Nat) :
    -- Entry `j` is at most four base bounds plus `(2^64 - 1) / Q`.
    (deltas.penalties.getD j 0).toNat ≤
      4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat +
        (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  unfold getInactivityPenaltyDeltas at computed
  dsimp only at computed
  simp only [notAltair, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨leak, -, computed⟩ := computed
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    dsimp only
    rw [replicate_getD_zero]
    exact Nat.zero_le _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨_, -, _, -, total, totalOk, delay, -, eligible, eligibleOk, penalties, folded,
    rfl⟩ := computed
  dsimp only
  have low := le_getTotalBalance (getTotalActiveBalance_ok totalOk)
  obtain ⟨distinct, -⟩ := getEligibleValidatorIndices_ok eligibleOk
  have entry := foldlM_entry (entry := fun deltas : Array Gwei => deltas.getD j 0) (j := j)
    (fun _ _ _ step other => addInactivityPenalty_getD_of_ne step (Ne.symm other))
    distinct folded
  rw [replicate_getD_zero] at entry
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, same⟩ := named
    obtain ⟨last, next, start, step, result⟩ := entry.2 index member same
    have grow := addInactivityPenalty_le_of_lt_altair before positive capped low step
    subst same
    rw [result]
    rw [start, UInt64.toNat_zero] at grow
    omega
  · rw [entry.1 fun index member same => named ⟨index, member, same⟩, UInt64.toNat_zero]
    exact Nat.zero_le _

/-- Before Altair, every ideal and total attestation reward fits in signed 64-bit range. -/
private theorem attestationRewards_fitsInt64_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The matched-vote bound fits strictly below `2^63`.
    (voteFits : preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat *
      ((2 ^ 64 - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 63)
    -- The inactivity penalty bound is at most `2^63`.
    (penaltyFits : 4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat +
      (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat ≤ 2 ^ 63)
    -- Every effective balance is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- The registry fits in 64-bit indices.
    (indexable : state.RegistryIndexable) (config : Config) (ids : List ValidatorId) :
    -- Every computed ideal reward entry fits in signed 64-bit range,
    (∀ ideal, idealAttestationRewards config state = .ok ideal →
      ideal.all (·.fitsInt64) = true) ∧
      -- and every computed total reward entry fits in signed 64-bit range.
      (∀ entries, attestationRewards config state ids = .ok entries →
        entries.all (·.fitsInt64) = true) := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  generalize voteValue : preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat *
    ((2 ^ 64 - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) = voteBound at voteFits
  generalize quotientValue :
    (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat = quotientBound
    at penaltyFits
  constructor
  · intro ideal idealed
    refine List.all_eq_true.mpr fun rates member => ?_
    obtain ⟨balance, index, validator, -, -, computed⟩ := idealAttestationRewards_mem idealed member
    obtain ⟨total, base, leak, totalOk, baseOk, -, -, votes, -, inactive⟩ :=
      idealRewardsOf_parts_of_lt_altair before computed
    have low := le_getTotalBalance (getTotalActiveBalance_ok totalOk)
    have baseLe := baseReward_le_of_lt_altair before positive capped low baseOk
    have vote : ∀ v : Int, ∀ matched : Gwei, v = ((if leak then base.toNat else
        base.toNat * (matched.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) : Nat) : Int) →
        -2 ^ 63 ≤ v ∧ v < 2 ^ 63 := by
      intro v matched value
      have := voteReward_le (leak := leak) (total := total.toNat) baseLe matched.toNat_lt
        positive preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
      rw [voteValue] at this
      subst value
      omega
    obtain ⟨_, sourceMatched, -, -, sourceValue⟩ := votes _
      (by simp only [List.mem_cons]; exact Or.inl rfl)
    obtain ⟨_, targetMatched, -, -, targetValue⟩ := votes _
      (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))
    obtain ⟨_, headMatched, -, -, headValue⟩ := votes _
      (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
    have sourceFits := vote _ sourceMatched sourceValue
    have targetFits := vote _ targetMatched targetValue
    have headFits := vote _ headMatched headValue
    have four : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
    rw [four] at inactive
    generalize base.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat = share at inactive
    have inactivityFits : -2 ^ 63 ≤ rates.inactivity ∧ rates.inactivity < 2 ^ 63 := by
      cases leak
      · simp only [Bool.false_eq_true, ↓reduceIte] at inactive; omega
      · simp only [↓reduceIte] at inactive; omega
    simp only [IdealAttestationRewards.fitsInt64, int64Fits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨headFits, targetFits⟩, sourceFits⟩, inactivityFits⟩
  · intro entries answered
    have unfolded := answered
    simp only [attestationRewards, notAltair, ↓reduceDIte, bind_ok_iff] at unfolded
    obtain ⟨inactivityDeltas, inactivityOk, sourceDeltas, sourceOk, targetDeltas, targetOk,
      headDeltas, headOk, parts, partsOk, -⟩ := unfolded
    refine List.all_eq_true.mpr fun entry member => ?_
    obtain ⟨sourceRead, targetRead, headRead, -, inactivityRead⟩ :=
      attestationRewards_parts_of_lt_altair before answered sourceOk targetOk headOk partsOk
        inactivityOk member
    have part : ∀ {deltas : RewardsAndPenalties} {attestations : Array (PendingAttestation preset)},
        getAttestationComponentDeltas config state attestations = .ok deltas →
        ∀ v : Int, netDelta deltas entry.validatorIndex.toNat = .ok v →
          -2 ^ 63 ≤ v ∧ v < 2 ^ 63 := by
      intro deltas attestations computed v read
      have bounds := componentDeltas_le_of_lt_altair before positive capped indexable
        computed entry.validatorIndex.toNat
      rw [voteValue] at bounds
      have value := (netDelta_ok_iff.mp read).2.2
      rw [value]
      omega
    simp only [getSourceDeltas, getTargetDeltas, getHeadDeltas, bind_ok_iff]
      at sourceOk targetOk headOk
    obtain ⟨_, -, sourceOk⟩ := sourceOk
    obtain ⟨_, -, targetOk⟩ := targetOk
    obtain ⟨_, -, headOk⟩ := headOk
    have sourceFits := part sourceOk _ sourceRead
    have targetFits := part targetOk _ targetRead
    have headFits := part headOk _ headRead
    have inactivityFits : -2 ^ 63 ≤ entry.inactivity ∧ entry.inactivity < 2 ^ 63 := by
      have penalty := inactivityPenaltyDeltas_le_of_lt_altair before positive capped
        inactivityOk entry.validatorIndex.toNat
      have noReward := getInactivityPenaltyDeltas_rewards inactivityOk entry.validatorIndex.toNat
      rw [quotientValue] at penalty
      have value := (netDelta_ok_iff.mp inactivityRead).2.2
      rw [value]
      simp only [noReward, UInt64.toNat_zero]
      omega
    simp only [AttestationRewards.fitsInt64, int64Fits, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨headFits, targetFits⟩, sourceFits⟩, inactivityFits⟩

/-- Before Altair, with capped effective balances, the answer never gets the out-of-range error.

It assumes a positive increment and two bounds on the preset, which hold on mainnet and minimal. -/
theorem attestationRewardsResponse_ne_rewardOutOfRange_of_lt_altair
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The effective balance increment is positive.
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The matched-vote bound fits strictly below `2^63`.
    (voteFits : preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat *
      ((2 ^ 64 - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 63)
    -- The inactivity penalty bound is at most `2^63`.
    (penaltyFits : 4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat +
      (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat ≤ 2 ^ 63)
    -- Every effective balance in the state is at most `MAX_EFFECTIVE_BALANCE`.
    (capped : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE)
    (config : Config) (epoch : Epoch) (ids : List ValidatorId) :
    -- The answer never gets the error of an amount out of range.
    attestationRewardsResponse config state epoch ids ≠ .error rewardOutOfRange := by
  intro refused
  obtain ⟨-, -, -, rewarded, ideal, entries, rewardedOk, idealed, answered, unfit⟩ :=
    attestationRewardsResponse_eq_rewardOutOfRange_iff.mp refused
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  simp only [stateBeforeRewards, notAltair, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at rewardedOk
  obtain ⟨justified, justifiedOk, rfl⟩ := rewardedOk
  have same : justified.validators = state.validators :=
    congrArg (·.validators) (processJustificationAndFinalization_eq justifiedOk)
  have capped' : ∀ v ∈ justified.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
    rw [same]
    exact fun v member => UInt64.le_iff_toNat_le.mp (capped v member)
  have indexable : justified.RegistryIndexable :=
    BeaconState.RegistryWithinLimit.indexable
      (justified.validators.size_le (Nat.lt_of_lt_of_le before (by decide)))
  obtain ⟨idealFit, totalFit⟩ := attestationRewards_fitsInt64_of_lt_altair before positive
    voteFits penaltyFits capped' indexable config ids
  rw [idealFit ideal idealed, totalFit entries answered] at unfit
  simp at unfit

/-! ## Sync committee rewards

The sync committee rewards name each requested member once, in order of index.

Each is the sum, over the seats of the member, of the participant reward of the transition.

That reward counts for a seat that signed, and against a seat that did not.

When the balance covers each seat of the member, it moves by that sum.

The proposer also earns a share of the reward of each seat that signed.
-/

/-- A seat in front adds its reward to the net reward of the validator that holds it. -/
private theorem seatsReward_cons (reward : Gwei) (member index : ValidatorIndex) (signed : Bool)
    (rest : List (ValidatorIndex × Bool)) :
    seatsReward reward ((member, signed) :: rest) index =
      (if member = index then seatReward reward signed else 0) +
        seatsReward reward rest index := by
  unfold seatsReward
  by_cases same : member = index <;> simp [same]

/-- The sync aggregate steps move one balance by the net rewards of the seats it holds. -/
private theorem foldl_seats_balance
    -- The participant reward and the proposer share of one signature.
    (reward : Gwei) (proposerReward : Nat)
    -- The proposer `chosen`, the validator `index`, the seats and the balance of `index`.
    (chosen index : ValidatorIndex) (seats : List (ValidatorIndex × Bool)) (balance : Nat)
    -- The balance covers the participant reward once per seat it holds, so no penalty stops at 0.
    (covered : (seats.filter (·.1 == index)).length * reward.toNat ≤ balance) :
    -- A signed seat pays its member and `chosen`, and an unsigned seat charges its member.
    ((seats.foldl (fun balance member =>
      if member.2 then balance + (if member.1.toNat = index.toNat then reward.toNat else 0) +
        (if chosen.toNat = index.toNat then proposerReward else 0)
      else if member.1.toNat = index.toNat then balance - reward.toNat else balance)
        -- The run moves the balance by the net rewards of the seats of `index`.
        balance : Nat) : Int) = balance + seatsReward reward seats index +
      -- The proposer share counts once per signed seat, and only when `index` is the proposer.
      (if chosen = index then (seats.filter (·.2)).length * proposerReward else 0 : Nat) := by
  have chosenIff : chosen.toNat = index.toNat ↔ chosen = index := UInt64.toNat_inj
  induction seats generalizing balance with
  | nil => simp [seatsReward]
  | cons seat rest ih =>
    obtain ⟨member, signed⟩ := seat
    have step := seatsReward_cons reward member index signed rest
    have lenStep : (((member, signed) :: rest).filter (·.1 == index)).length =
        (rest.filter (·.1 == index)).length + if member = index then 1 else 0 := by
      by_cases same : member = index <;> simp [same]
    have signStep : (((member, signed) :: rest).filter (·.2)).length =
        (rest.filter (·.2)).length + if signed then 1 else 0 := by
      cases signed <;> simp
    have sameIff : member.toNat = index.toNat ↔ member = index := UInt64.toNat_inj
    rw [lenStep] at covered
    rw [List.foldl_cons, step, ih _ ?_]
    · by_cases same : member = index <;> by_cases ch : chosen = index <;> cases signed <;>
        simp [same, ch, chosenIff, sameIff, seatReward, Nat.add_mul] at covered ⊢ <;> omega
    · by_cases same : member = index <;> cases signed <;>
        simp [same, sameIff, Nat.add_mul] at covered ⊢ <;> (try split_ifs) <;> omega

/-- The answer names the members that the request selects, once each and in increasing order.

The members are the validators that hold the seats of the sync committee. -/
theorem syncCommitteeRewards_indices {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    {ids : List ValidatorId} {entries : List SyncCommitteeReward}
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries) :
    ∃ seats, syncRewardSeats state altair aggregate = .ok seats ∧
      (entries.map (·.validatorIndex)).Pairwise (· < ·) ∧
      ∀ index, index ∈ entries.map (·.validatorIndex) ↔
        index ∈ seats.map (·.1) ∧ (ids ≠ [] → index ∈ selectValidators state ids) := by
  unfold syncCommitteeRewards at answered
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at answered
  obtain ⟨seats, seatsOk, reward, rewardOk, rfl⟩ := answered
  refine ⟨seats, seatsOk, ?_, ?_⟩
  · simp only [List.map_map, Function.comp_def, List.map_id']
    split
    · exact sortedSet_sorted _
    · exact (sortedSet_sorted _).filter _
  · intro index
    simp only [List.map_map, Function.comp_def, List.map_id']
    split <;> rename_i h
    · simp [List.isEmpty_iff] at h
      simp [h, mem_sortedSet]
    · simp [List.isEmpty_iff] at h
      simp [h, mem_sortedSet, List.mem_filter, and_comm]

/-- The reward of a member is the sum of its seats, at the participant reward of the transition.

A seat that signed counts that reward, and a seat that did not counts minus it. -/
theorem syncCommitteeRewards_reward {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    {ids : List ValidatorId} {entries : List SyncCommitteeReward}
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries)
    {entry : SyncCommitteeReward} (member : entry ∈ entries) :
    ∃ seats reward, syncRewardSeats state altair aggregate = .ok seats ∧
      syncParticipantReward state = .ok reward ∧
      entry.reward = seatsReward reward seats entry.validatorIndex := by
  unfold syncCommitteeRewards at answered
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at answered
  obtain ⟨seats, seatsOk, reward, rewardOk, rfl⟩ := answered
  refine ⟨seats, reward, seatsOk, rewardOk, ?_⟩
  split at member <;> simp only [List.mem_map] at member <;>
    obtain ⟨index, _, rfl⟩ := member <;> rfl

/-- The net rewards of seat bits sum to the participant reward times set minus unset bits. -/
private theorem sum_map_seatReward (reward : Gwei) (bits : List Bool) :
    (bits.map (seatReward reward)).sum =
      (reward.toNat : Int) * (2 * bits.count true - bits.length) := by
  induction bits with
  | nil => simp
  | cons bit rest ih =>
    cases bit <;> simp [seatReward, ih, Int.mul_add, Int.mul_sub] <;> omega

/-- A validator's net reward is the participant reward times its signed minus unsigned seats. -/
theorem seatsReward_eq
    -- The participant reward of one seat.
    (reward : Gwei)
    -- The seats of the sync committee with their participation bits.
    (seats : List (ValidatorIndex × Bool))
    -- The validator whose net reward is computed.
    (index : ValidatorIndex) :
    -- Its net reward is the participant reward times twice its signed seats minus all its seats.
    seatsReward reward seats index =
      (reward.toNat : Int) * (2 * ((seats.filter (·.1 == index)).filter (·.2)).length -
        (seats.filter (·.1 == index)).length) := by
  have total := sum_map_seatReward reward ((seats.filter (·.1 == index)).map (·.2))
  simp only [List.count_eq_countP, List.countP_eq_length_filter, List.filter_map,
    List.length_map, Function.comp_def, beq_true] at total
  rw [← total, List.map_map]
  rfl

/-- Over distinct holders of every seat, their net rewards sum to those of the seats. -/
private theorem sum_map_seatsReward (reward : Gwei) {indices : List ValidatorIndex}
    (distinct : indices.Nodup) {seats : List (ValidatorIndex × Bool)}
    (covered : ∀ seat ∈ seats, seat.1 ∈ indices) :
    (indices.map (seatsReward reward seats)).sum =
      ((seats.map (·.2)).map (seatReward reward)).sum := by
  induction seats with
  | nil =>
    have zero : seatsReward reward [] = fun _ => 0 := funext fun _ => rfl
    simp [zero]
  | cons seat rest ih =>
    obtain ⟨holder, signed⟩ := seat
    have present : holder ∈ indices := covered (holder, signed) (by simp)
    have split : seatsReward reward ((holder, signed) :: rest) = fun index =>
        (if holder = index then seatReward reward signed else 0) + seatsReward reward rest index :=
      funext (seatsReward_cons reward holder · signed rest)
    rw [split, List.sum_map_add, ih fun seat member => covered seat (List.mem_cons_of_mem _ member)]
    -- The first seat counts once, for its holder alone.
    simp [eq_comm (a := holder), List.sum_map_ite_eq, List.count_eq_one_of_mem distinct present]

/-- The participation bits of the seats are the bits of the aggregate, in committee order. -/
private theorem syncRewardSeats_map_snd {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {seats : List (ValidatorIndex × Bool)}
    (seated : syncRewardSeats state altair aggregate = .ok seats) :
    seats.map (·.2) = aggregate.syncCommitteeBits.bits.toList := by
  unfold syncRewardSeats at seated
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at seated
  obtain ⟨members, membersOk, rfl⟩ := seated
  -- The members are one per key of the committee, as many as the bits.
  have mapped : (state.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
      (validatorIndexOfPubkey state) = .ok members.toList := by
    rw [← Array.toList_mapM, membersOk]
    rfl
  have sizeEq : members.size = preset.SYNC_COMMITTEE_SIZE.toNat := by
    simpa using mapM_ok_length mapped
  rw [Array.toList_zip, List.map_snd_zip (by simp [sizeEq])]
  rfl

/-- The rewards of every member sum to the participant reward times signed minus unsigned seats. -/
theorem syncCommitteeRewards_sum
    -- The fork is Altair to Heze, which have sync committees.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    {entries : List SyncCommitteeReward} {reward : Gwei}
    -- The answer to a request that names no validator, so one for every member, is `entries`.
    (answered : syncCommitteeRewards state altair aggregate [] = .ok entries)
    -- The participant reward of one seat is `reward`.
    (rewarded : syncParticipantReward state = .ok reward) :
    -- They sum to `reward` times twice the set bits of the aggregate minus the committee size.
    (entries.map (·.reward)).sum =
      (reward.toNat : Int) * (2 * aggregate.syncCommitteeBits.bits.toArray.countP id -
        preset.SYNC_COMMITTEE_SIZE.toNat) := by
  unfold syncCommitteeRewards at answered
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at answered
  obtain ⟨seats, seated, reward', rewardOk, rfl⟩ := answered
  rw [rewarded, Except.ok.injEq] at rewardOk
  subst rewardOk
  simp only [List.isEmpty_iff, ↓reduceIte, List.map_map]
  -- The members are distinct and hold every seat.
  have distinct : (sortedSet (seats.map (·.1))).Nodup :=
    (sortedSet_sorted _).imp fun lt => UInt64.ne_of_lt lt
  have covered : ∀ seat ∈ seats, seat.1 ∈ sortedSet (seats.map (·.1)) := fun seat member =>
    mem_sortedSet.mpr (List.mem_map.mpr ⟨seat, member, rfl⟩)
  change ((sortedSet (seats.map (·.1))).map (seatsReward reward seats)).sum = _
  rw [sum_map_seatsReward reward distinct covered, syncRewardSeats_map_snd seated,
    sum_map_seatReward]
  simp [List.count_eq_countP]
  rfl

/-- A member of the answer has the reward of its seats, at the participant reward of the step. -/
private theorem entry_reward_eq
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    {ids : List ValidatorId} {entries : List SyncCommitteeReward}
    {seats : List (ValidatorIndex × Bool)} {reward : Gwei}
    -- The sync committee rewards answer `entries`.
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries)
    -- The entry is one of them.
    {entry : SyncCommitteeReward} (member : entry ∈ entries)
    -- The seats of the committee are `seats`.
    (seated : syncRewardSeats state altair aggregate = .ok seats)
    -- The participant reward of the step is `reward`.
    (rewarded : syncParticipantReward state = .ok reward) :
    -- The reward of the entry is the sum of the net rewards of its seats.
    entry.reward = seatsReward reward seats entry.validatorIndex := by
  obtain ⟨seats', reward', seatsOk, rewardOk, entryReward⟩ :=
    syncCommitteeRewards_reward answered member
  rw [seated, Except.ok.injEq] at seatsOk
  rw [rewarded, Except.ok.injEq] at rewardOk
  subst seatsOk rewardOk
  exact entryReward

/-- The sync aggregate step moves the balance of a member by its seats and its proposer shares. -/
private theorem syncAggregate_member_balance {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset}
    {seats : List (ValidatorIndex × Bool)} {reward balance : Gwei} {index : ValidatorIndex}
    -- The sync aggregate step succeeds with the state `after`.
    (applied : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The seats of the committee are `seats`.
    (seated : syncRewardSeats state altair aggregate = .ok seats)
    -- The participant reward of the step is `reward`.
    (rewarded : syncParticipantReward state = .ok reward)
    -- The validator holds `balance`.
    (found : state.balances.data[index.toNat]? = some balance)
    -- The balance covers the participant reward once per seat that the validator holds.
    (covered : (seats.filter (·.1 == index)).length * reward.toNat ≤ balance.toNat) :
    -- After the step the validator holds `final`, and `chosen` stands for the proposer.
    ∃ final chosen, after.balances.data[index.toNat]? = some final ∧
      -- When some seat signed, `chosen` is the proposer of the slot.
      ((∃ seat ∈ seats, seat.2 = true) → getBeaconProposerIndex state = .ok chosen) ∧
      -- The balance moves by the net rewards of its seats.
      (final.toNat : Int) = balance.toNat + seatsReward reward seats index +
        -- The proposer share counts once per signed seat, when the proposer is the validator.
        (if chosen = index then (seats.filter (·.2)).length *
          (reward.toNat * PROPOSER_WEIGHT.toNat /
            (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)) else 0 : Nat) := by
  obtain ⟨computed, proposerReward, members, chosen, computedOk, shareEq, membersOk, chosenOk,
    folded⟩ := processSyncAggregate_balance applied
  rw [rewarded, Except.ok.injEq] at computedOk
  subst computedOk
  unfold syncRewardSeats at seated
  simp only [bind_ok_iff, membersOk, pure, Except.pure, Except.ok.injEq] at seated
  obtain ⟨members', membersOk', seatsEq⟩ := seated
  have sameSeats : (members.zip aggregate.syncCommitteeBits.bits.toArray).toList = seats := by
    rw [← seatsEq, ← membersOk']
  rw [sameSeats] at chosenOk folded
  obtain ⟨final, finalOk, finalValue⟩ := folded _ _ found
  refine ⟨final, chosen, finalOk, chosenOk, ?_⟩
  rw [finalValue, shareEq]
  exact foldl_seats_balance _ _ chosen index seats _ covered

/-- The sync aggregate step moves the balance of a member by exactly its reward in the answer. -/
theorem syncCommitteeRewards_balance {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {ids : List ValidatorId}
    {entries : List SyncCommitteeReward} {seats : List (ValidatorIndex × Bool)}
    {reward balance : Gwei}
    -- The sync aggregate step succeeds with the state `after`.
    (applied : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The sync committee rewards answer `entries`.
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries)
    -- The entry is one of them.
    {entry : SyncCommitteeReward} (member : entry ∈ entries)
    -- The member is not the proposer of the slot, which also earns a share for each signature.
    (notProposer : getBeaconProposerIndex state ≠ .ok entry.validatorIndex)
    -- The seats of the committee are `seats`.
    (seated : syncRewardSeats state altair aggregate = .ok seats)
    -- The participant reward of the step is `reward`.
    (rewarded : syncParticipantReward state = .ok reward)
    -- The member holds `balance`.
    (found : state.balances.data[entry.validatorIndex.toNat]? = some balance)
    -- The balance covers the participant reward once per seat, so no penalty stops at zero.
    (covered : (seats.filter (·.1 == entry.validatorIndex)).length * reward.toNat ≤
      balance.toNat) :
    -- After the step the member holds `final`.
    ∃ final, after.balances.data[entry.validatorIndex.toNat]? = some final ∧
      -- It is the balance plus the reward of the entry.
      (final.toNat : Int) = balance.toNat + entry.reward := by
  obtain ⟨final, chosen, finalOk, chosenOk, finalValue⟩ :=
    syncAggregate_member_balance applied seated rewarded found covered
  refine ⟨final, finalOk, ?_⟩
  rw [finalValue, entry_reward_eq answered member seated rewarded]
  have none : ¬(∃ seat ∈ seats, seat.2 = true) → (seats.filter (·.2)).length = 0 := by
    intro absent
    simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro seat mem
    simpa using fun flag => absent ⟨seat, mem, flag⟩
  by_cases signed : ∃ seat ∈ seats, seat.2 = true
  · have differs : chosen ≠ entry.validatorIndex := fun same =>
      notProposer (by rw [chosenOk signed, same])
    simp [differs]
  · simp [none signed]

/-- The proposer of the slot, when it holds seats, moves by its reward and a share per signature. -/
theorem syncCommitteeRewards_balance_of_proposer {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {ids : List ValidatorId}
    {entries : List SyncCommitteeReward} {seats : List (ValidatorIndex × Bool)}
    {reward balance : Gwei}
    -- The sync aggregate step succeeds with the state `after`.
    (applied : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The sync committee rewards answer `entries`.
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries)
    -- The entry is one of them.
    {entry : SyncCommitteeReward} (member : entry ∈ entries)
    -- The member is the proposer of the slot.
    (proposer : getBeaconProposerIndex state = .ok entry.validatorIndex)
    -- The seats of the committee are `seats`.
    (seated : syncRewardSeats state altair aggregate = .ok seats)
    -- The participant reward of the step is `reward`.
    (rewarded : syncParticipantReward state = .ok reward)
    -- The member holds `balance`.
    (found : state.balances.data[entry.validatorIndex.toNat]? = some balance)
    -- The balance covers the participant reward once per seat that it holds.
    (covered : (seats.filter (·.1 == entry.validatorIndex)).length * reward.toNat ≤
      balance.toNat) :
    -- After the step the member holds `final`.
    ∃ final, after.balances.data[entry.validatorIndex.toNat]? = some final ∧
      -- It is the balance plus the reward, plus a share per signed seat, its own or not.
      (final.toNat : Int) = balance.toNat + entry.reward +
        -- Each share is the reward times the proposer weight, over the denominator below.
        ((seats.filter (·.2)).length * (reward.toNat * PROPOSER_WEIGHT.toNat /
          -- The divisor is the weight denominator less the proposer weight, and it rounds down.
          (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)) : Nat) := by
  obtain ⟨final, chosen, finalOk, chosenOk, finalValue⟩ :=
    syncAggregate_member_balance applied seated rewarded found covered
  refine ⟨final, finalOk, ?_⟩
  rw [finalValue, entry_reward_eq answered member seated rewarded]
  by_cases signed : ∃ seat ∈ seats, seat.2 = true
  · have same : chosen = entry.validatorIndex := by
      have := (chosenOk signed).symm.trans proposer
      exact Except.ok.inj this
    simp [same, Int.add_assoc]
  · have none : (seats.filter (·.2)).length = 0 := by
      simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro seat mem
      simpa using fun flag => signed ⟨seat, mem, flag⟩
    simp [none]

/-- An answer comes only from Altair to Heze, and lists the sync committee rewards of the request.

Each reward fits 64 bits, as the response types require. -/
theorem syncCommitteeRewardsResponse_ok {aggregate : SyncAggregate preset}
    {ids : List ValidatorId} {envelope : ApiEnvelope}
    (answered : syncCommitteeRewardsResponse state aggregate ids = .ok envelope) :
    ∃ (altair : .altair ≤ fork ∧ fork < .pq) (entries : List SyncCommitteeReward),
      syncCommitteeRewards state altair aggregate ids = .ok entries ∧
        entries.all (·.fitsInt64) = true ∧
        envelope = { data := .arr (entries.map (·.toJson)).toArray } := by
  unfold syncCommitteeRewardsResponse at answered
  by_cases altair : .altair ≤ fork ∧ fork < .pq
  · simp only [altair, and_self, ↓reduceDIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at answered
    obtain ⟨entries, entriesOk, _, fits, rfl⟩ := answered
    exact ⟨altair, entries, entriesOk, ensure_ok_iff.mp fits, rfl⟩
  · simp [altair] at answered

/-- Outside Altair to Heze the answer is the error with code 400.

Before Altair a block has no sync aggregate, and from PQ a state has no sync committee. -/
theorem syncCommitteeRewardsResponse_of_not (outside : ¬(.altair ≤ fork ∧ fork < .pq))
    (aggregate : SyncAggregate preset) (ids : List ValidatorId) :
    syncCommitteeRewardsResponse state aggregate ids = .error invalidSyncRewardsRequest := by
  simp only [syncCommitteeRewardsResponse, outside, ↓reduceDIte]
  rfl

/-- Before Altair a block has no sync aggregate, and the answer is the error with code 400. -/
theorem syncCommitteeRewardsResponse_of_lt_altair (before : fork < .altair)
    (aggregate : SyncAggregate preset) (ids : List ValidatorId) :
    syncCommitteeRewardsResponse state aggregate ids = .error invalidSyncRewardsRequest :=
  syncCommitteeRewardsResponse_of_not (fun h => Nat.not_le_of_lt before h.1) aggregate ids

/-- The sync committee has at most as many seats as the committee size. -/
private theorem syncRewardSeats_length_le {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {seats : List (ValidatorIndex × Bool)}
    (seated : syncRewardSeats state altair aggregate = .ok seats) :
    seats.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
  unfold syncRewardSeats at seated
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at seated
  obtain ⟨members, -, rfl⟩ := seated
  -- The seats pair the members with the bits of the aggregate, one bit per seat.
  simp only [Array.length_toList, Array.size_zip, Vector.size_toArray]
  exact Nat.min_le_right _ _

/-- In absolute value, a net reward is at most the participant reward times the number of seats. -/
private theorem seatsReward_le (reward : Gwei) (seats : List (ValidatorIndex × Bool))
    (index : ValidatorIndex) :
    -((seats.length * reward.toNat : Nat) : Int) ≤ seatsReward reward seats index ∧
      seatsReward reward seats index ≤ ((seats.length * reward.toNat : Nat) : Int) := by
  induction seats with
  | nil => simp [seatsReward]
  | cons seat rest ih =>
    obtain ⟨member, signed⟩ := seat
    rw [seatsReward_cons, List.length_cons, Nat.succ_mul]
    -- The first seat moves the sum by the participant reward at most.
    by_cases same : member = index
    · cases signed
      · simp only [same, ↓reduceIte, seatReward, Bool.false_eq_true]
        omega
      · simp only [same, ↓reduceIte, seatReward]
        omega
    · simp only [same, ↓reduceIte]
      omega

/-- Each computed sync committee reward lies strictly between `-2^58` and `2^58`. -/
theorem syncCommitteeRewards_reward_lt {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {ids : List ValidatorId}
    {entries : List SyncCommitteeReward}
    (answered : syncCommitteeRewards state altair aggregate ids = .ok entries)
    {entry : SyncCommitteeReward} (member : entry ∈ entries) :
    -2 ^ 58 < entry.reward ∧ entry.reward < 2 ^ 58 := by
  obtain ⟨seats, reward, seatsOk, rewardOk, rewardEq⟩ :=
    syncCommitteeRewards_reward answered member
  -- A member holds at most every seat, and each seat moves its reward by the participant reward.
  have seatsLe := syncRewardSeats_length_le seatsOk
  have bound := seatsReward_le reward seats entry.validatorIndex
  have mono : seats.length * reward.toNat ≤ preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat :=
    Nat.mul_le_mul_right _ seatsLe
  -- The committee size times the participant reward is below `2^58`.
  have rewardLt := syncParticipantReward_mul_lt rewardOk
  rw [rewardEq]
  omega

/-- When the sync rewards of a state from Altair to Heze compute, the answer is their JSON. -/
theorem syncCommitteeRewardsResponse_of_syncCommitteeRewards
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {ids : List ValidatorId}
    {entries : List SyncCommitteeReward}
    (computed : syncCommitteeRewards state altair aggregate ids = .ok entries) :
    syncCommitteeRewardsResponse state aggregate ids =
      .ok { data := .arr (entries.map (·.toJson)).toArray } := by
  -- Each reward fits 64 bits, so the check of the range passes.
  have fit : entries.all (·.fitsInt64) = true := List.all_eq_true.mpr fun entry member => by
    have := syncCommitteeRewards_reward_lt computed member
    simp only [SyncCommitteeReward.fitsInt64, int64Fits, decide_eq_true_eq]
    omega
  simp [syncCommitteeRewardsResponse, altair, computed, Except.mapError, bind, Except.bind,
    ensure, fit, pure, Except.pure]

/-- The answer never gets the error of an amount out of range. -/
theorem syncCommitteeRewardsResponse_ne_rewardOutOfRange (aggregate : SyncAggregate preset)
    (ids : List ValidatorId) :
    syncCommitteeRewardsResponse state aggregate ids ≠ .error rewardOutOfRange := by
  by_cases altair : .altair ≤ fork ∧ fork < .pq
  · cases computed : syncCommitteeRewards state altair aggregate ids with
    | ok entries => simp [syncCommitteeRewardsResponse_of_syncCommitteeRewards computed]
    -- A failed computation gets the error that names no sync committee rewards.
    | error fault =>
      simp [syncCommitteeRewardsResponse, altair, computed, Except.mapError, bind, Except.bind,
        rewardOutOfRange, internalError, toString]
  -- Before Altair and from PQ the answer is the error with code 400.
  · simp [syncCommitteeRewardsResponse_of_not altair, invalidSyncRewardsRequest, rewardOutOfRange,
      internalError]

/-! ## Block rewards

The block rewards start from the state that the operations of the block read.
-/

/-- The state that the operations of a block read, as the steps before them give it. -/
theorem stateBeforeOperations_ok_iff {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input : BeaconState preset fork} :
    stateBeforeOperations config checks engine state block = .ok input ↔
      OperationsInput config checks engine state block input := by
  constructor
  · intro computed
    obtain ⟨run, rfl⟩ := stateBeforeOperations_ok computed
    exact .of_run run
  · intro started
    obtain ⟨run, rfl⟩ := started.exists_run
    exact stateBeforeOperations_eq_result run

/-- A block runs its operations on the state that the block rewards start from. -/
theorem processBlock_stateBeforeOperations {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {after : BeaconState preset fork}
    -- The block applies to the state, which gives `after`.
    (applied : processBlock config checks engine state block = .ok after) :
    -- The steps before the operations give the state `start` that the block rewards start from.
    ∃ start operated, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The operations of the block run on `start` and give `operated`.
      processOperations config checks start block.body state.latestBlockHeader.slot =
        .ok operated ∧
      -- From Altair the sync aggregate step then gives `after`; before, `operated` is `after`.
      (if altair : .altair ≤ fork ∧ fork < .pq then
          processSyncAggregate config checks operated altair (block.body.syncAggregate altair)
        else pure operated) = .ok after := by
  obtain ⟨run, rfl⟩ := processBlock_ok applied
  exact ⟨_, _, stateBeforeOperations_eq_result run.input, run.operatedOk, run.syncAggregate_ok⟩

/-! ### The slashing parts -/

/-- A proposer slashing adds to a sum what the proposer earns for the validator that it slashes.

That validator is read in the state before the slashing, and it can be the proposer itself.

A successful slashing reads that validator.

So the step succeeds exactly when the slashing does and the sum stays below `2^64`. -/
theorem proposerSlashingReward_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {after : BeaconState preset fork} {earned total : Gwei} {slashing : ProposerSlashing fork} :
    proposerSlashingReward config checks (state, earned) slashing = .ok (after, total) ↔
      ∃ validator reward, processProposerSlashing config checks state slashing = .ok after ∧
        getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator ∧
        whistleblowerReward preset fork validator = .ok reward ∧
        earned.toNat + reward.toNat < 2 ^ 64 ∧ total.toNat = earned.toNat + reward.toNat := by
  simp only [proposerSlashingReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, processed, validator, found, reward, rewarded, sum, summed, rfl, rfl⟩
    exact ⟨validator, reward, processed, found, rewarded, Uint64.addChecked_ok_iff.mp summed⟩
  · rintro ⟨validator, reward, processed, found, rewarded, fits, value⟩
    exact ⟨after, processed, validator, found, reward, rewarded, total,
      Uint64.addChecked_ok_iff.mpr ⟨fits, value⟩, rfl, rfl⟩

/-- A validator of an attester slashing adds what the proposer earns for it to a sum.

It adds the reward when the state before the slashing can slash it, and nothing otherwise.

The step succeeds exactly when the state holds the validator, and any reward and sum succeed. -/
theorem attesterSlashingIndexReward_eq_ok_iff {earned total : Gwei} {index : ValidatorIndex} :
    attesterSlashingIndexReward state earned index = .ok total ↔
      ∃ validator, getValidator state index = .ok validator ∧
        if isSlashableValidator validator (getCurrentEpoch state) then
          ∃ reward, whistleblowerReward preset fork validator = .ok reward ∧
            earned.toNat + reward.toNat < 2 ^ 64 ∧ total.toNat = earned.toNat + reward.toNat
        else total = earned := by
  simp only [attesterSlashingIndexReward, bind_ok_iff, liftAccessor_ok]
  refine exists_congr fun validator => and_congr_right fun _ => ?_
  by_cases slashable : isSlashableValidator validator (getCurrentEpoch state) = true
  · simp only [slashable, ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      Uint64.addChecked_ok_iff]
  · simp only [slashable, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Bool.false_eq_true]
    exact eq_comm

/-- An attester slashing adds to a sum what the proposer earns for its validators.

Those are the validators in both attestations, each read in the state before the slashing. -/
theorem attesterSlashingReward_eq_ok_iff {config : Config} {checks : SignatureChecks}
    {after : BeaconState preset fork} {earned total : Gwei}
    {slashing : AttesterSlashing preset fork} :
    attesterSlashingReward config checks (state, earned) slashing = .ok (after, total) ↔
      processAttesterSlashing config checks state slashing = .ok after ∧
        (slashingIndices slashing).foldlM (attesterSlashingIndexReward state) earned =
          .ok total := by
  simp only [attesterSlashingReward, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, processed, _, summed, rfl, rfl⟩
    exact ⟨processed, summed⟩
  · rintro ⟨processed, summed⟩
    exact ⟨after, processed, total, summed, rfl, rfl⟩

/-- A validator that is already slashed adds nothing to the sum of an attester slashing. -/
theorem attesterSlashingIndexReward_of_slashed {earned : Gwei} {index : ValidatorIndex}
    {validator : Validator} (found : getValidator state index = .ok validator)
    (slashed : validator.slashed = true) :
    attesterSlashingIndexReward state earned index = .ok earned := by
  rw [attesterSlashingIndexReward_eq_ok_iff]
  exact ⟨validator, found, by
    simp only [isSlashableValidator, slashed, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]⟩

/-- The validators of an attester slashing are each one once. -/
theorem slashingIndices_nodup (slashing : AttesterSlashing preset fork) :
    (slashingIndices slashing).Nodup :=
  (sortedSet_sorted _).imp UInt64.ne_of_lt

/-- A fold of a step paired with a sum gives, on its first part, the fold of the step alone. -/
private theorem foldlM_fst_of_paired {α σ γ ε : Type} {step : σ → α → Except ε σ}
    {paired : σ × γ → α → Except ε (σ × γ)}
    (first : ∀ s e x out, paired (s, e) x = .ok out → step s x = .ok out.1) :
    ∀ {xs : List α} {s : σ} {e : γ} {out : σ × γ},
      xs.foldlM paired (s, e) = .ok out → xs.foldlM step s = .ok out.1
  | [], _, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed ⊢
    rw [← computed]
  | x :: _, s, e, _, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed ⊢
    obtain ⟨⟨t, e'⟩, stepped, computed⟩ := computed
    exact ⟨t, first s e x _ stepped, foldlM_fst_of_paired first computed⟩

/-- A fold of a step paired with a sum, whose step alone succeeds, fails only as a sum fails. -/
private theorem foldlM_paired_of_fst {α σ γ ε : Type} {step : σ → α → Except ε σ}
    {paired : σ × γ → α → Except ε (σ × γ)} (P : ε → Prop)
    (each : ∀ s e x t, step s x = .ok t →
      (∃ e', paired (s, e) x = .ok (t, e')) ∨ ∃ fault, paired (s, e) x = .error fault ∧ P fault) :
    ∀ {xs : List α} {s t : σ} {e : γ}, xs.foldlM step s = .ok t →
      (∃ e', xs.foldlM paired (s, e) = .ok (t, e')) ∨
        ∃ fault, xs.foldlM paired (s, e) = .error fault ∧ P fault
  | [], _, _, e, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed ⊢
    exact .inl ⟨e, by rw [computed]⟩
  | x :: _, s, _, e, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, computed⟩ := computed
    simp only [List.foldlM_cons]
    rcases each s e x middle stepped with ⟨e', pairedOk⟩ | ⟨fault, pairedError, holds⟩
    · rw [pairedOk, ok_bind]
      exact foldlM_paired_of_fst P each computed
    · rw [pairedError]
      exact .inr ⟨fault, rfl, holds⟩

/-- The steps of an attester slashing read each of its validators in the state before it.

So each validator that they read is in that state. -/
private theorem getValidator_of_foldlM_slashIfSlashable {config : Config}
    {origin : BeaconState preset fork} :
    ∀ {indices : List ValidatorIndex} {first : BeaconState preset fork} {flag : Bool}
      {last : BeaconState preset fork × Bool},
      indices.Nodup → (∀ index ∈ indices, getValidator first index = getValidator origin index) →
      indices.foldlM (slashIfSlashable config) (first, flag) = .ok last →
      ∀ index ∈ indices, ∃ validator, getValidator origin index = .ok validator
  | [], _, _, _, _, _, _, _, inside => absurd inside List.not_mem_nil
  | index :: _, first, flag, _, distinct, same, computed, other, inside => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, stepped, computed⟩ := computed
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepped
    obtain ⟨absent, distinctRest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨run.validator, (same _ List.mem_cons_self).symm.trans run.validatorOk⟩
    have cases := run.result_cases flag
    generalize run.result flag = next at computed cases
    obtain ⟨next, nextFlag⟩ := next
    -- A step slashes at most its own validator, and keeps the record of each later one.
    refine getValidator_of_foldlM_slashIfSlashable distinctRest (fun later member => ?_) computed
      _ later
    have kept := same later (List.mem_cons_of_mem _ member)
    rcases cases with ⟨-, slashed, -⟩ | ⟨-, unchanged⟩
    · rw [getValidator_slashValidator_of_ne slashed (fun equal => absent (equal ▸ member))]
      exact kept
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj unchanged
      exact kept

/-- An attester slashing that the transition takes reads each of its validators in its state. -/
private theorem getValidator_of_processAttesterSlashing {config : Config}
    {checks : SignatureChecks} {after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ∀ index ∈ slashingIndices slashing, ∃ validator, getValidator state index = .ok validator :=
  getValidator_of_foldlM_slashIfSlashable (slashingIndices_nodup slashing) (fun _ _ => rfl)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

/-- An attester slashing that the transition takes slashes a validator.

So the quotient of the whistleblower reward is not zero. -/
private theorem rewardQuotient_ne_zero_of_processAttesterSlashing {config : Config}
    {checks : SignatureChecks} {after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0 :=
  -- The flag of the steps starts unset, and only a step that slashes its validator sets it.
  foldlM_ok_invariant
    (fun step => step.2 = true → (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0)
    (fun step _ _ before stepped => by
      obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepped
      rcases run.result_cases step.2 with ⟨-, slashed, -⟩ | ⟨-, kept⟩
      · obtain ⟨steps, -⟩ := slashValidator_ok slashed
        exact fun _ => steps.rewardQuotient
      · rw [kept]
        exact before)
    (fun unset => absurd unset Bool.false_ne_true)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed) rfl

/-- The sums of an attester slashing fail only by an overflow, when the state holds its validators.

The whistleblower reward quotient must not be zero. -/
private theorem foldlM_attesterSlashingIndexReward_ok_or {indices : List ValidatorIndex}
    (quotient : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0)
    (found : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator) :
    ∀ earned : Gwei, (∃ total, indices.foldlM (attesterSlashingIndexReward state) earned =
        .ok total) ∨
      ∃ fault, indices.foldlM (attesterSlashingIndexReward state) earned = .error fault ∧
        fault = .accessor (.arith .overflow) := by
  induction indices with
  | nil => exact fun earned => .inl ⟨earned, rfl⟩
  | cons index rest more =>
    intro earned
    obtain ⟨validator, read⟩ := found index List.mem_cons_self
    simp only [List.foldlM_cons, attesterSlashingIndexReward, read, liftAccessor, Except.mapError,
      ok_bind, whistleblowerReward_eq_ok_iff.mpr ⟨quotient, rfl⟩]
    split
    · cases added : Uint64.addChecked earned (validator.effectiveBalance /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) with
      | ok sum =>
        simp only [liftArith, Except.mapError, ok_bind]
        exact more (fun index member => found index (List.mem_cons_of_mem _ member)) sum
      | error fault =>
        right
        refine ⟨_, by simp only [liftArith, Except.mapError]; rfl, ?_⟩
        rw [(Uint64.addChecked_error_iff.mp added).1]
    · exact more (fun index member => found index (List.mem_cons_of_mem _ member)) earned

/-- The steps of an attester slashing raise the balance of the proposer of the slot by its sum. -/
private theorem balance_foldlM_slashIfSlashable {config : Config}
    {origin : BeaconState preset fork} {proposer : ValidatorIndex}
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- For any validators, start state `first`, flag, result `last` and sums, the parts below hold.
    ∀ {indices : List ValidatorIndex} {first : BeaconState preset fork} {flag : Bool}
      {last : BeaconState preset fork × Bool} {earned total balance : Gwei},
      -- The validators are distinct.
      indices.Nodup →
      -- The states `first` and `origin` give each listed validator the same record.
      (∀ index ∈ indices, getValidator first index = getValidator origin index) →
      -- The state `first` is at the slot of `origin`.
      first.slot = origin.slot →
      -- The proposer of the slot in `first` is `proposer`.
      getBeaconProposerIndex first = .ok proposer →
      -- No validator of the list is the proposer, so the slashing spares it.
      (∀ index ∈ indices, index.toNat ≠ proposer.toNat) →
      -- The steps of the slashing, from `first` and the flag, give `last`.
      indices.foldlM (slashIfSlashable config) (first, flag) = .ok last →
      -- The rewards for the validators, read in `origin` and added to `earned`, sum to `total`.
      indices.foldlM (attesterSlashingIndexReward origin) earned = .ok total →
      -- The proposer holds `balance` in `first`.
      first.balances.data[proposer.toNat]? = some balance →
      -- After the steps the proposer holds `paid`.
      ∃ paid, last.1.balances.data[proposer.toNat]? = some paid ∧
        -- The proposer gains what the rewards add to `earned`.
        paid.toNat + earned.toNat = balance.toNat + total.toNat ∧
        -- The proposer of the slot is still `proposer`.
        getBeaconProposerIndex last.1 = .ok proposer
  | [], _, _, _, _, _, balance, _, _, _, read, _, slashedOk, summed, held => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at slashedOk summed
    subst slashedOk summed
    exact ⟨balance, held, rfl, read⟩
  | index :: rest, first, flag, _, earned, total, balance, distinct, same, slot, read, others,
      slashedOk, summed, held => by
    simp only [List.foldlM_cons, bind_ok_iff] at slashedOk summed
    obtain ⟨middle, stepped, slashedOk⟩ := slashedOk
    obtain ⟨sum, summedOne, summed⟩ := summed
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepped
    obtain ⟨validator, found, sumValue⟩ := attesterSlashingIndexReward_eq_ok_iff.mp summedOne
    obtain ⟨absent, distinctRest⟩ := List.nodup_cons.mp distinct
    -- The step reads the validator as the state before the slashing holds it, at the same epoch.
    have foundHere : getValidator first index = .ok validator :=
      (same index List.mem_cons_self).trans found
    have sameValidator : run.validator = validator :=
      Except.ok.inj (run.validatorOk.symm.trans foundHere)
    have epoch : getCurrentEpoch first = getCurrentEpoch origin := by
      simp only [getCurrentEpoch, slot]
    have othersRest : ∀ later ∈ rest, later.toNat ≠ proposer.toNat :=
      fun later member => others later (List.mem_cons_of_mem _ member)
    have cases := run.result_cases flag
    generalize run.result flag = next at slashedOk cases
    obtain ⟨next, nextFlag⟩ := next
    rcases cases with ⟨slashableHere, slashed, -⟩ | ⟨unslashable, unchanged⟩
    · -- The step slashes the validator, which pays the proposer the reward.
      have slashable : isSlashableValidator validator (getCurrentEpoch origin) = true := by
        rw [← sameValidator, ← epoch]
        exact slashableHere
      obtain ⟨reward, paid, rewarded, paidAt, paidValue⟩ := balance_slashValidator_proposer apart
        slashed read foundHere (others index List.mem_cons_self) held
      obtain ⟨keptSlot, keptRead⟩ := slashValidator_slot_proposer apart slashed
      obtain ⟨final, finalAt, finalValue, finalRead⟩ := balance_foldlM_slashIfSlashable apart
        distinctRest (fun later member => by
          rw [getValidator_slashValidator_of_ne slashed (fun equal => absent (equal ▸ member))]
          exact same later (List.mem_cons_of_mem _ member))
        (keptSlot.trans slot) (keptRead.trans read) othersRest slashedOk summed paidAt
      refine ⟨final, finalAt, ?_, finalRead⟩
      rw [ite_eq_left slashable] at sumValue
      obtain ⟨_, sumRewarded, -, sumValue⟩ := sumValue
      obtain rfl := Except.ok.inj (rewarded.symm.trans sumRewarded)
      omega
    · -- The step keeps the state, and the sum.
      have unslashableThere : ¬isSlashableValidator validator (getCurrentEpoch origin) = true := by
        rw [← sameValidator, ← epoch, unslashable]
        exact Bool.false_ne_true
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj unchanged
      rw [ite_eq_right unslashableThere] at sumValue
      subst sumValue
      obtain ⟨final, finalAt, finalValue, finalRead⟩ := balance_foldlM_slashIfSlashable apart
        distinctRest (fun later member => same later (List.mem_cons_of_mem _ member)) slot read
        othersRest slashedOk summed held
      exact ⟨final, finalAt, by omega, finalRead⟩

/-- A proposer slashing of another validator raises the balance of the proposer by its sum. -/
private theorem balance_proposerSlashingReward {config : Config} {checks : SignatureChecks}
    {after : BeaconState preset fork} {earned total balance : Gwei}
    {slashing : ProposerSlashing fork} {proposer : ValidatorIndex}
    -- The mixes span more than the seed lookahead plus two epochs, so the proposer stays.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slashing gives the state `after`, and raises the sum `earned` to `total`.
    (computed : proposerSlashingReward config checks (state, earned) slashing = .ok (after, total))
    -- The proposer of the slot is `proposer`.
    (read : getBeaconProposerIndex state = .ok proposer)
    -- The slashed validator is another one.
    (other : slashing.signedHeader1.message.proposerIndex.toNat ≠ proposer.toNat)
    -- The proposer holds `balance`.
    (held : state.balances.data[proposer.toNat]? = some balance) :
    -- After the slashing the proposer holds `paid`.
    ∃ paid, after.balances.data[proposer.toNat]? = some paid ∧
      -- Its balance rises by what the slashing adds to the sum.
      paid.toNat + earned.toNat = balance.toNat + total.toNat ∧
      -- The proposer of the slot stays the same.
      getBeaconProposerIndex after = .ok proposer := by
  obtain ⟨validator, _, processed, found, sumRewarded, -, value⟩ :=
    proposerSlashingReward_eq_ok_iff.mp computed
  have slashed := slashValidator_of_processProposerSlashing processed
  obtain ⟨_, paid, rewarded, paidAt, paidValue⟩ :=
    balance_slashValidator_proposer apart slashed read found other held
  obtain rfl := Except.ok.inj (rewarded.symm.trans sumRewarded)
  refine ⟨paid, paidAt, ?_, (slashValidator_slot_proposer apart slashed).2.trans read⟩
  omega

/-- An attester slashing that spares the proposer of the slot raises its balance by its sum. -/
private theorem balance_attesterSlashingReward {config : Config} {checks : SignatureChecks}
    {after : BeaconState preset fork} {earned total balance : Gwei}
    {slashing : AttesterSlashing preset fork} {proposer : ValidatorIndex}
    -- The mixes span more than the seed lookahead plus two epochs, so the proposer stays.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slashing gives the state `after`, and raises the sum `earned` to `total`.
    (computed : attesterSlashingReward config checks (state, earned) slashing = .ok (after, total))
    -- The proposer of the slot is `proposer`.
    (read : getBeaconProposerIndex state = .ok proposer)
    -- No validator in both attestations of the slashing is the proposer.
    (other : ∀ index ∈ slashingIndices slashing, index.toNat ≠ proposer.toNat)
    -- The proposer holds `balance`.
    (held : state.balances.data[proposer.toNat]? = some balance) :
    -- After the slashing the proposer holds `paid`.
    ∃ paid, after.balances.data[proposer.toNat]? = some paid ∧
      -- Its balance rises by what the slashing adds to the sum.
      paid.toNat + earned.toNat = balance.toNat + total.toNat ∧
      -- The proposer of the slot stays the same.
      getBeaconProposerIndex after = .ok proposer := by
  obtain ⟨processed, summed⟩ := attesterSlashingReward_eq_ok_iff.mp computed
  exact balance_foldlM_slashIfSlashable apart (slashingIndices_nodup slashing) (fun _ _ => rfl) rfl
    read other (foldlM_slashIfSlashable_of_processAttesterSlashing processed) summed held

/-- The proposer slashings that spare the proposer of the slot raise its balance by their sum. -/
private theorem balance_foldlM_proposerSlashingReward {config : Config} {checks : SignatureChecks}
    {proposer : ValidatorIndex}
    -- The mixes span more than the seed lookahead plus two epochs, so the proposer stays.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The slashings, the states and the sums before and after them, and a balance.
    ∀ {slashings : List (ProposerSlashing fork)} {first last : BeaconState preset fork}
      {earned total balance : Gwei},
      -- The slashings, in turn, give the state `last` and raise the sum `earned` to `total`.
      slashings.foldlM (proposerSlashingReward config checks) (first, earned) = .ok (last, total) →
      -- The proposer of the slot is `proposer`.
      getBeaconProposerIndex first = .ok proposer →
      -- Each slashing slashes another validator.
      (∀ slashing ∈ slashings,
        slashing.signedHeader1.message.proposerIndex.toNat ≠ proposer.toNat) →
      -- The proposer holds `balance`.
      first.balances.data[proposer.toNat]? = some balance →
      -- After the slashings the proposer holds `paid`.
      ∃ paid, last.balances.data[proposer.toNat]? = some paid ∧
        -- Its balance rises by what the slashings add to the sum.
        paid.toNat + earned.toNat = balance.toNat + total.toNat ∧
        -- The proposer of the slot stays the same.
        getBeaconProposerIndex last = .ok proposer
  | [], _, _, _, _, balance, computed, read, _, held => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨balance, held, rfl, read⟩
  | slashing :: _, _, _, _, _, _, computed, read, others, held => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, sum⟩, stepped, computed⟩ := computed
    obtain ⟨paid, paidAt, paidValue, middleRead⟩ := balance_proposerSlashingReward apart stepped
      read (others slashing List.mem_cons_self) held
    obtain ⟨final, finalAt, finalValue, finalRead⟩ := balance_foldlM_proposerSlashingReward apart
      computed middleRead (fun later member => others later (List.mem_cons_of_mem _ member)) paidAt
    exact ⟨final, finalAt, by omega, finalRead⟩

/-- The attester slashings that spare the proposer of the slot raise its balance by their sum. -/
private theorem balance_foldlM_attesterSlashingReward {config : Config} {checks : SignatureChecks}
    {proposer : ValidatorIndex}
    -- The mixes span more than the seed lookahead plus two epochs, so the proposer stays.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The slashings, the states and the sums before and after them, and a balance.
    ∀ {slashings : List (AttesterSlashing preset fork)} {first last : BeaconState preset fork}
      {earned total balance : Gwei},
      -- The slashings, in turn, give the state `last` and raise the sum `earned` to `total`.
      slashings.foldlM (attesterSlashingReward config checks) (first, earned) = .ok (last, total) →
      -- The proposer of the slot is `proposer`.
      getBeaconProposerIndex first = .ok proposer →
      -- No slashing has the proposer in both of its attestations.
      (∀ slashing ∈ slashings, ∀ index ∈ slashingIndices slashing, index.toNat ≠ proposer.toNat) →
      -- The proposer holds `balance`.
      first.balances.data[proposer.toNat]? = some balance →
      -- After the slashings the proposer holds `paid`.
      ∃ paid, last.balances.data[proposer.toNat]? = some paid ∧
        -- Its balance rises by what the slashings add to the sum.
        paid.toNat + earned.toNat = balance.toNat + total.toNat ∧
        -- The proposer of the slot stays the same.
        getBeaconProposerIndex last = .ok proposer
  | [], _, _, _, _, balance, computed, read, _, held => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨balance, held, rfl, read⟩
  | slashing :: _, _, _, _, _, _, computed, read, others, held => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨⟨middle, sum⟩, stepped, computed⟩ := computed
    obtain ⟨paid, paidAt, paidValue, middleRead⟩ := balance_attesterSlashingReward apart stepped
      read (others slashing List.mem_cons_self) held
    obtain ⟨final, finalAt, finalValue, finalRead⟩ := balance_foldlM_attesterSlashingReward apart
      computed middleRead (fun later member => others later (List.mem_cons_of_mem _ member)) paidAt
    exact ⟨final, finalAt, by omega, finalRead⟩

/-! ### The parts of the block rewards -/

/-- The steps that the block rewards run, named, with the parts they give. -/
private theorem blockRewards_ok {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards}
    -- The block rewards are `rewards`.
    (answered : blockRewards config checks engine state block = .ok rewards) :
    -- The states between the steps, and the parts that the steps give.
    ∃ start slashed caught attested proposerPart attesterPart sync rise total,
      -- The steps before the operations give the state `start`.
      stateBeforeOperations config checks engine state block = .ok start ∧
      -- The proposer slashings give the state `slashed` and their part.
      block.body.proposerSlashings.data.foldlM (proposerSlashingReward config checks) (start, 0) =
        .ok (slashed, proposerPart) ∧
      -- The attester slashings give the state `caught` and their part.
      block.body.attesterSlashings.data.foldlM (attesterSlashingReward config checks)
        (slashed, 0) = .ok (caught, attesterPart) ∧
      -- The attestations give the state `attested`.
      block.body.attestations.data.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) caught =
        .ok attested ∧
      -- From Altair the sync part is the proposer share times the signatures; before, it is 0.
      (if altair : .altair ≤ fork ∧ fork < .pq then do
          let operated ← processOperations config checks start block.body
            state.latestBlockHeader.slot
          let share ← syncProposerReward (← syncParticipantReward operated)
          let signed := (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray.countP id
          liftAccessor (liftArith (Uint64.mulChecked share signed.toUInt64))
        else pure (0 : Gwei)) = .ok sync ∧
      -- The attestation part is the rise of the proposer's balance over the attestations.
      balanceRise block.proposerIndex caught attested = .ok rise ∧
      -- The total is the sum of the four parts, with no overflow.
      (∃ first second,
        Uint64.addChecked rise sync = .ok first ∧
        Uint64.addChecked first proposerPart = .ok second ∧
        Uint64.addChecked second attesterPart = .ok total) ∧
      -- The rewards name the proposer of the block, the total and the four parts.
      rewards =
        { proposerIndex := block.proposerIndex
          total
          attestations := rise
          syncAggregate := sync
          proposerSlashings := proposerPart
          attesterSlashings := attesterPart } := by
  simp only [blockRewards, bind_ok_iff] at answered
  obtain ⟨start, startOk, ⟨slashed, proposerPart⟩, slashedOk, answered⟩ := answered
  simp only at answered
  obtain ⟨⟨caught, attesterPart⟩, caughtOk, answered⟩ := answered
  simp only at answered
  obtain ⟨attested, attestedOk, rest⟩ := answered
  refine ⟨start, slashed, caught, attested, proposerPart, attesterPart, ?_⟩
  by_cases altair : Fork.altair ≤ fork ∧ fork < .pq
  · simp only [altair, and_self, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at rest ⊢
    obtain ⟨operated, operatedOk, reward, rewardOk, share, shareOk, sync, syncOk, rise,
      riseOk, total, ⟨first, firstOk, second, secondOk, totalOk⟩, rfl⟩ := rest
    exact ⟨sync, rise, total, startOk, slashedOk, caughtOk, attestedOk,
      ⟨operated, operatedOk, reward, rewardOk, share, shareOk, syncOk⟩, riseOk,
      ⟨first, second, firstOk, secondOk, totalOk⟩, rfl⟩
  · simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      pure, Except.pure, Except.ok.injEq] at rest ⊢
    obtain ⟨_, rfl, rise, riseOk, total, ⟨first, firstOk, second, secondOk, totalOk⟩, rfl⟩ := rest
    exact ⟨0, rise, total, startOk, slashedOk, caughtOk, attestedOk, rfl, riseOk,
      ⟨first, second, firstOk, secondOk, totalOk⟩, rfl⟩

/-- The slashing parts of the block rewards are the sums that the slashings of the block add. -/
theorem blockRewards_slashings {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards}
    -- The block rewards are `rewards`.
    (answered : blockRewards config checks engine state block = .ok rewards) :
    -- The steps before the operations give the state `start`.
    ∃ start slashed caught, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The proposer slashings start from it, and add up to their part.
      block.body.proposerSlashings.data.foldlM (proposerSlashingReward config checks) (start, 0) =
        .ok (slashed, rewards.proposerSlashings) ∧
      -- The attester slashings follow, and add up to their part.
      block.body.attesterSlashings.data.foldlM (attesterSlashingReward config checks)
        (slashed, 0) = .ok (caught, rewards.attesterSlashings) := by
  obtain ⟨start, slashed, caught, _, _, _, _, _, _, startOk, slashedOk, caughtOk, -, -, -, -,
    rfl⟩ := blockRewards_ok answered
  exact ⟨start, slashed, caught, startOk, slashedOk, caughtOk⟩

/-- The proposer slashings part of a block with one proposer slashing is the reward of it. -/
theorem blockRewards_proposerSlashings_of_single {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards} {slashing : ProposerSlashing fork}
    -- The block holds one proposer slashing.
    (single : block.body.proposerSlashings.data = #[slashing])
    -- The block rewards are `rewards`.
    (answered : blockRewards config checks engine state block = .ok rewards) :
    -- The steps before the operations give the state `start`.
    ∃ start validator, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The slashed validator has the record `validator` there.
      getValidator start slashing.signedHeader1.message.proposerIndex = .ok validator ∧
      -- The part is its whole whistleblower reward, also when it is the proposer.
      whistleblowerReward preset fork validator = .ok rewards.proposerSlashings := by
  obtain ⟨start, slashed, -, startOk, slashedOk, -⟩ := blockRewards_slashings answered
  rw [single, ← Array.foldlM_toList] at slashedOk
  simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at slashedOk
  obtain ⟨⟨_, _⟩, stepped, same⟩ := slashedOk
  cases same
  obtain ⟨validator, _, -, found, rewarded, -, value⟩ := proposerSlashingReward_eq_ok_iff.mp stepped
  rw [UInt64.toNat_zero, Nat.zero_add] at value
  exact ⟨start, validator, startOk, found, UInt64.toNat_inj.mp value ▸ rewarded⟩

/-- The block rewards name the proposer of the block, and their total is the sum of the parts. -/
theorem blockRewards_total {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards}
    (answered : blockRewards config checks engine state block = .ok rewards) :
    rewards.proposerIndex = block.proposerIndex ∧
      rewards.total.toNat = rewards.attestations.toNat + rewards.syncAggregate.toNat +
        rewards.proposerSlashings.toNat + rewards.attesterSlashings.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, ⟨first, second, firstOk, secondOk,
    totalOk⟩, rfl⟩ := blockRewards_ok answered
  rw [Uint64.addChecked_ok_iff] at firstOk secondOk totalOk
  refine ⟨rfl, ?_⟩
  dsimp only
  omega

/-- From Altair the sync part is the share of the sync aggregate step, once per signature. -/
theorem blockRewards_syncAggregate {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- The block rewards are `rewards`.
    (answered : blockRewards config checks engine state block = .ok rewards) :
    -- The states before and after the operations, the participant reward and the share.
    ∃ start operated reward share,
      -- The steps before the operations give the state `start`.
      stateBeforeOperations config checks engine state block = .ok start ∧
      -- The operations give the state `operated`, which the sync aggregate step reads.
      processOperations config checks start block.body state.latestBlockHeader.slot =
        .ok operated ∧
      -- The participant reward is read from that state.
      syncParticipantReward operated = .ok reward ∧
      -- The proposer share is computed from that reward.
      syncProposerReward reward = .ok share ∧
      -- The sync part is the share times the number of signatures.
      rewards.syncAggregate.toNat = share.toNat *
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray.countP id := by
  obtain ⟨start, _, _, _, _, _, sync, _, _, startOk, -, -, -, syncOk, -, -, rfl⟩ :=
    blockRewards_ok answered
  simp only [altair, and_self, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at syncOk
  obtain ⟨operated, operatedOk, reward, rewardOk, share, shareOk, syncOk⟩ := syncOk
  rw [Uint64.mulChecked_ok_iff] at syncOk
  refine ⟨start, operated, reward, share, startOk, operatedOk, rewardOk, shareOk, ?_⟩
  -- The count of signatures is at most the committee size, which fits in 64 bits.
  have small := Array.countP_le_size (p := id)
    (xs := (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray)
  have fits := preset.SYNC_COMMITTEE_SIZE.toNat_lt
  rw [Vector.size_toArray] at small
  rw [syncOk.2]
  simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small fits)]

/-- Outside Altair to Heze a block has no sync aggregate, and its sync part is zero. -/
theorem blockRewards_syncAggregate_of_not {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards} (outside : ¬(.altair ≤ fork ∧ fork < .pq))
    (answered : blockRewards config checks engine state block = .ok rewards) :
    rewards.syncAggregate = 0 := by
  obtain ⟨_, _, _, _, _, _, sync, _, _, -, -, -, -, syncOk, -, -, rfl⟩ := blockRewards_ok answered
  simp only [outside, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
  exact syncOk.symm

/-- A balance rise reads both balances and subtracts the earlier one, stopping at zero. -/
theorem balanceRise_ok_iff {index : ValidatorIndex} {first second : BeaconState preset fork}
    {rise : Gwei} :
    balanceRise index first second = .ok rise ↔
      ∃ earlier, first.balances.data[index.toNat]? = some earlier ∧
      ∃ later, second.balances.data[index.toNat]? = some later ∧
        Uint64.saturatingSub later earlier = rise := by
  simp only [balanceRise, liftAccessor_ok, bind_ok_iff, getBalance_eq_ok_iff, pure, Except.pure,
    Except.ok.injEq]

/-- Before Altair a block has no sync aggregate, and its attestations pay the proposer nothing. -/
theorem blockRewards_of_lt_altair {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards} (before : fork < .altair)
    (answered : blockRewards config checks engine state block = .ok rewards) :
    rewards.syncAggregate = 0 ∧ rewards.attestations = 0 := by
  have not : ¬.altair ≤ fork := Nat.not_le_of_lt before
  obtain ⟨_, _, caught, attested, _, _, sync, rise, _, -, -, -, attestedOk, syncOk, riseOk, -,
    rfl⟩ := blockRewards_ok answered
  simp only [not, false_and, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at syncOk
  refine ⟨syncOk.symm, ?_⟩
  -- Before Altair an attestation only records itself, so no balance moves.
  have same : attested.balances = caught.balances := by
    rw [← Array.foldlM_toList] at attestedOk
    refine foldlM_ok_rel (fun u v : BeaconState preset fork => v.balances = u.balances)
      (fun _ => rfl) (fun one two => two.trans one) (fun u attestation v ok => ?_)
      attestedOk
    obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records before ok
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      exact congrArg (·.balances) rest
  rw [balanceRise_ok_iff] at riseOk
  simp only [same] at riseOk
  obtain ⟨old, atOld, new, atNew, rfl⟩ := riseOk
  obtain rfl := Option.some.inj (atOld.symm.trans atNew)
  simp [Uint64.saturatingSub]

/-- The rise of a balance that does not fall is the difference of the two balances. -/
private theorem balanceRise_toNat {index : ValidatorIndex} {first second : BeaconState preset fork}
    {earlier later rise : Gwei} (computed : balanceRise index first second = .ok rise)
    (atFirst : first.balances.data[index.toNat]? = some earlier)
    (atSecond : second.balances.data[index.toNat]? = some later) (low : earlier ≤ later) :
    rise.toNat = later.toNat - earlier.toNat := by
  simp only [balanceRise_ok_iff, atFirst, atSecond, Option.some.injEq] at computed
  obtain ⟨_, rfl, _, rfl, rfl⟩ := computed
  unfold Uint64.saturatingSub
  rw [UInt64.le_iff_toNat_le] at low
  split
  · rename_i less
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt less)]
  · rename_i notLess
    rw [UInt64.lt_iff_toNat_lt] at notLess
    simp only [UInt64.toNat_zero]
    omega

/-- The share of the proposer is the participant reward times its weight, over the rest. -/
private theorem syncProposerReward_toNat {reward share : Gwei}
    (computed : syncProposerReward reward = .ok share) :
    share.toNat =
      reward.toNat * PROPOSER_WEIGHT.toNat /
        (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) := by
  simp only [syncProposerReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨scaled, scaledOk, computed⟩ := computed
  rw [Uint64.mulChecked_ok_iff] at scaledOk
  rw [Uint64.divChecked_ok_iff] at computed
  rw [computed.2, scaledOk.2]
  rfl

/-- The operations and the sync aggregate of a block raise the proposer's balance by the total. -/
theorem blockRewards_balance {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {rewards : BlockRewards} {after : BeaconState preset fork} {validator : Validator}
    -- The mixes must span more than the seed lookahead plus two epochs, as on mainnet and minimal.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The block processing of `block` on `state` gives the state `after`.
    (applied : processBlock config checks engine state block = .ok after)
    -- The block rewards endpoint answers `rewards` for the block.
    (answered : blockRewards config checks engine state block = .ok rewards)
    -- The record of the proposer of the block is `validator`.
    (found : state.validators.data[block.proposerIndex.toNat]? = some validator)
    -- The proposer must have a balance.
    (held : block.proposerIndex.toNat < state.balances.data.size)
    -- No proposer slashing of the block slashes the proposer.
    (unslashedByProposers : ∀ slashing ∈ block.body.proposerSlashings.data,
      slashing.signedHeader1.message.proposerIndex ≠ block.proposerIndex)
    -- No attester slashing of the block names the proposer in both attestations.
    (unslashedByAttesters : ∀ slashing ∈ block.body.attesterSlashings.data,
      block.proposerIndex ∉ slashingIndices slashing)
    -- Before Electra, no deposit of the block may carry its key.
    (undeposited : ∀ before : fork < .pectra,
      ∀ deposit ∈ (block.body.deposits (Nat.lt_trans before (by decide))).data,
        deposit.data.pubkey ≠ validator.pubkey)
    -- From Electra to Fulu, no consolidation request of the block may come from its key.
    (unswitched : ∀ electra : .pectra ≤ fork ∧ fork < .glamsterdam,
      ∀ request ∈ (block.body.executionRequests electra).consolidations.data,
        request.sourcePubkey ≠ validator.pubkey)
    -- From Altair, its key must hold no seat in the sync committee.
    (unseated : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      validator.pubkey ∉ (state.currentSyncCommittee altair).value.pubkeys.toList) :
    -- The state that the operations of the block read is `start`.
    ∃ start balance final, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The proposer holds `balance` in `start`.
      start.balances.data[block.proposerIndex.toNat]? = some balance ∧
      -- The proposer holds `final` in `after`.
      after.balances.data[block.proposerIndex.toNat]? = some final ∧
      -- That is `balance` plus the total of the rewards.
      final.toNat = balance.toNat + rewards.total.toNat := by
  obtain ⟨start, operated, startOk, operatedOk, synced⟩ :=
    processBlock_stateBeforeOperations applied
  obtain ⟨start', slashed, caught, attested, proposerPart, attesterPart, sync, rise, total,
    startOk', slashedOk, caughtOk, attestedOk, -, riseOk, ⟨first, second, firstOk, secondOk,
      totalOk⟩, rfl⟩ :=
    blockRewards_ok answered
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The operations start from a state with the proposer of the block and its balance.
  have started := stateBeforeOperations_ok_iff.mp startOk
  obtain ⟨readStart, committeeStart, downStart⟩ := operationsInput_proposer apart started
  obtain ⟨now, atNow, sameKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (frame_operationsInput started).pubkeysPrefix found
  obtain ⟨balance, atBalance, -⟩ := downStart _ _ (Array.getElem?_eq_getElem held)
  -- The slashings pay the proposer what they add to their parts, since they spare it.
  rw [← Array.foldlM_toList] at slashedOk caughtOk
  obtain ⟨one, atOne, valueOne, readOne⟩ := balance_foldlM_proposerSlashingReward apart
    slashedOk readStart (fun slashing member same => unslashedByProposers slashing
      (Array.mem_toList_iff.mp member) (UInt64.toNat_inj.mp same)) atBalance
  obtain ⟨two, atTwo, valueTwo, -⟩ := balance_foldlM_attesterSlashingReward apart caughtOk
    readOne (fun slashing member index inside same => unslashedByAttesters slashing
      (Array.mem_toList_iff.mp member) (UInt64.toNat_inj.mp same ▸ inside)) atOne
  -- The slashings end at the states that the operations of the block reach.
  have slashedPlain := foldlM_fst_of_paired (step := processProposerSlashing config checks)
    (fun _ _ _ ⟨_, _⟩ stepped =>
      let ⟨_, _, processed, _⟩ := proposerSlashingReward_eq_ok_iff.mp stepped
      processed) slashedOk
  have caughtPlain := foldlM_fst_of_paired (step := processAttesterSlashing config checks)
    (fun _ _ _ ⟨_, _⟩ stepped => (attesterSlashingReward_eq_ok_iff.mp stepped).1) caughtOk
  rw [Array.foldlM_toList] at slashedPlain caughtPlain
  -- The attestations raise it, and the later operations keep it.
  obtain ⟨slashed', caught', attested', slashedOk', caughtOk', attestedOk', -, -,
    attestations, stays⟩ := processOperations_balance operatedOk atNow
      (fun slashing member same =>
        unslashedByProposers slashing member (UInt64.toNat_inj.mp same))
      (fun slashing member slashedIndex inside same =>
        unslashedByAttesters slashing member (UInt64.toNat_inj.mp same ▸ inside))
      (by rw [sameKey]; exact undeposited) (by rw [sameKey]; exact unswitched)
  rw [slashedPlain, Except.ok.injEq] at slashedOk'
  subst slashedOk'
  rw [caughtPlain, Except.ok.injEq] at caughtOk'
  subst caughtOk'
  rw [attestedOk, Except.ok.injEq] at attestedOk'
  subst attestedOk'
  obtain ⟨three, atThree, lowThree⟩ := attestations two atTwo
  have atOperated := stays three atThree
  have riseThree := balanceRise_toNat riseOk atTwo atThree lowThree
  rw [UInt64.le_iff_toNat_le] at lowThree
  rw [Uint64.addChecked_ok_iff] at firstOk secondOk totalOk
  refine ⟨start, balance, ?_⟩
  by_cases altair : Fork.altair ≤ fork ∧ fork < .pq
  · simp only [altair, and_self, ↓reduceDIte] at synced
    -- The sync aggregate reads the proposer of the block, which holds no seat.
    obtain ⟨proposerSame, committeeSame⟩ := processOperations_proposer apart operatedOk
    obtain ⟨later, atLater, laterKey⟩ := validators_getElem?_of_validatorKeys_prefix
      (frame_processOperations operatedOk).pubkeysPrefix atNow
    obtain ⟨reward, proposerReward, final, rewardOk, proposerRewardValue, atFinal, finalValue⟩ :=
      processSyncAggregate_proposer synced (proposerSame.trans readStart) atLater
        (by rw [committeeSame, committeeStart, laterKey, sameKey]; exact unseated altair)
        atOperated
    obtain ⟨start', operated', reward', share, startOk', operatedOk', rewardOk', shareOk,
      syncValue⟩ := blockRewards_syncAggregate altair answered
    rw [startOk, Except.ok.injEq] at startOk'
    subst startOk'
    rw [operatedOk, Except.ok.injEq] at operatedOk'
    subst operatedOk'
    rw [rewardOk, Except.ok.injEq] at rewardOk'
    subst rewardOk'
    have shareValue := syncProposerReward_toNat shareOk
    refine ⟨final, startOk, atBalance, atFinal, ?_⟩
    dsimp only at syncValue riseThree ⊢
    rw [finalValue, totalOk.2, secondOk.2, firstOk.2, syncValue, shareValue,
      ← proposerRewardValue, riseThree]
    rw [UInt64.toNat_zero, Nat.add_zero] at valueOne valueTwo
    omega
  · simp only [altair, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
    subst synced
    have none := blockRewards_syncAggregate_of_not altair answered
    refine ⟨three, startOk, atBalance, atOperated, ?_⟩
    dsimp only at none riseThree ⊢
    rw [totalOk.2, secondOk.2, firstOk.2, none, riseThree]
    rw [UInt64.toNat_zero, Nat.add_zero] at valueOne valueTwo
    simp only [UInt64.toNat_zero]
    omega

/-- The three sums of the total fail only when one overflows. -/
private theorem sums_error {a b c d : UInt64} {fault : ArithError}
    (failed : (do
      let first ← Uint64.addChecked a b
      let second ← Uint64.addChecked first c
      Uint64.addChecked second d) = .error fault) : fault = .overflow := by
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · exact (Uint64.addChecked_error_iff.mp failed).1
  rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
  · exact (Uint64.addChecked_error_iff.mp failed).1
  · exact (Uint64.addChecked_error_iff.mp failed).1

/-- An arithmetic step that fails only by an overflow fails, lifted, with that overflow. -/
private theorem lift_error {α : Type} {step : Except ArithError α} {error : TransitionError}
    (only : ∀ fault, step = .error fault → fault = .overflow)
    (failed : liftAccessor (liftArith step) = .error error) :
    error = .accessor (.arith .overflow) := by
  obtain ⟨_, lifted, rfl⟩ := mapError_eq_error failed
  obtain ⟨fault, faulted, rfl⟩ := mapError_eq_error lifted
  rw [only fault faulted]

/-- The steps before the operations keep a balance at every position that had one. -/
private theorem balance_at_operationsInput {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {start : BeaconState preset fork} {i : Nat}
    (started : OperationsInput config checks engine state block start) :
    i < state.balances.data.size → i < start.balances.data.size := by
  have kept {u v : BeaconState preset fork} (down : BalanceDown i u v)
      (inside : i < u.balances.data.size) : i < v.balances.data.size := by
    obtain ⟨_, found, _⟩ := down _ (Array.getElem?_eq_getElem inside)
    exact (Array.getElem?_eq_some_iff.mp found).1
  exact started.step_of (fun u v => i < u.balances.data.size → i < v.balances.data.size)
    (fun _ => id) (fun one two => two ∘ one)
    (fun _ ok => kept (down_processParentExecutionPayload ok).1)
    (fun ok => by rw [(sameSizes_processBlockHeader ok).2]; exact id)
    (fun _ ok => kept (down_processBlockExecution ok).1)
    (fun ok => by rw [(sameSizes_processRandao ok).2]; exact id)
    (fun _ ok => by rw [(sameSizes_processEth1Data ok).2]; exact id)

/-- Reading a rise across a step that keeps the size can fail only on a missing balance. -/
private theorem balanceRise_error {index : ValidatorIndex} {first second : BeaconState preset fork}
    {error : TransitionError} (same : SameSizes first second)
    (failed : balanceRise index first second = .error error) :
    first.balances.data.size ≤ index.toNat ∧ error = .accessor (.indexOutOfRange index) := by
  by_cases inside : index.toNat < first.balances.data.size
  · have later : index.toNat < second.balances.data.size := by rwa [same.2]
    simp only [balanceRise, getBalance, Array.getElem?_eq_getElem inside,
      Array.getElem?_eq_getElem later, liftAccessor, Except.mapError, bind, Except.bind, pure,
      Except.pure] at failed
    cases failed
  · have past := Nat.le_of_not_lt inside
    refine ⟨past, ?_⟩
    simp only [balanceRise, getBalance, Array.getElem?_eq_none past, liftAccessor, bind,
      Except.bind, Except.mapError, Except.error.injEq] at failed
    exact failed.symm

/-- Where a block applies, its rewards fail only on overflow or a missing proposer balance. -/
theorem blockRewards_error_of_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {after : BeaconState preset fork} {error : TransitionError}
    -- The block applies, so the steps that the rewards rerun succeed.
    (applied : processBlock config checks engine state block = .ok after)
    -- The block rewards fail with `error`.
    (failed : blockRewards config checks engine state block = .error error) :
    -- The error is an overflow.
    error = .accessor (.arith .overflow) ∨
      -- Or the balances stop before the proposer, whom the block header found in the registry.
      state.balances.data.size ≤ block.proposerIndex.toNat ∧
        error = .accessor (.indexOutOfRange block.proposerIndex) := by
  obtain ⟨start, operated, startOk, operatedOk, synced⟩ :=
    processBlock_stateBeforeOperations applied
  -- The operations ran the three folds that the rewards rerun.
  obtain ⟨slashed, caught, attested, slashedOk, caughtOk, attestedOk, -⟩ :=
    processOperations_folds operatedOk
  -- The slashings and attestations keep the number of balances.
  have missing (bad : balanceRise block.proposerIndex caught attested = .error error) :
      state.balances.data.size ≤ block.proposerIndex.toNat ∧
        error = .accessor (.indexOutOfRange block.proposerIndex) := by
    have same := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processAttestation ok) attestedOk
    obtain ⟨past, exactError⟩ := balanceRise_error same bad
    have one := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processProposerSlashing ok) slashedOk
    have two := foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processAttesterSlashing ok) caughtOk
    rw [two.2, one.2] at past
    exact ⟨Nat.le_of_not_lt fun inside => Nat.not_lt.mpr past
      (balance_at_operationsInput (stateBeforeOperations_ok_iff.mp startOk) inside), exactError⟩
  -- Each slashing adds to its part only a sum, which fails only by an overflow.
  have proposersPaired := foldlM_paired_of_fst (γ := Gwei)
    (step := processProposerSlashing config checks)
    (paired := proposerSlashingReward config checks) (· = .accessor (.arith .overflow))
    (fun s e slashing t processed => by
      obtain ⟨run, rfl⟩ := processProposerSlashing_steps processed
      obtain ⟨steps, -⟩ := slashValidator_ok run.nextOk
      simp only [proposerSlashingReward, processed, run.proposerOk, liftAccessor, Except.mapError,
        ok_bind, liftArith, whistleblowerReward_eq_ok_iff.mpr ⟨steps.rewardQuotient, rfl⟩]
      cases added : Uint64.addChecked e (run.proposer.effectiveBalance /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) with
      | ok sum => exact .inl ⟨sum, rfl⟩
      | error fault =>
        refine .inr ⟨_, rfl, ?_⟩
        rw [(Uint64.addChecked_error_iff.mp added).1])
    slashedOk (e := 0)
  simp only [blockRewards] at failed
  rw [startOk, ok_bind, ← Array.foldlM_toList] at failed
  rcases proposersPaired with ⟨proposerPart, proposersOk⟩ | ⟨fault, proposersError, overflow⟩
  · rw [proposersOk, ok_bind] at failed
    simp only at failed
    rw [← Array.foldlM_toList] at failed
    have attestersPaired := foldlM_paired_of_fst (γ := Gwei)
      (step := processAttesterSlashing config checks)
      (paired := attesterSlashingReward config checks) (· = .accessor (.arith .overflow))
      (fun s e slashing t processed => by
        simp only [attesterSlashingReward]
        rw [processed, ok_bind]
        rcases foldlM_attesterSlashingIndexReward_ok_or
            (rewardQuotient_ne_zero_of_processAttesterSlashing processed)
            (getValidator_of_processAttesterSlashing processed) e with
          ⟨sum, summed⟩ | ⟨fault, summed, overflow⟩
        · rw [summed, ok_bind]
          exact .inl ⟨sum, rfl⟩
        · rw [summed]
          exact .inr ⟨fault, rfl, overflow⟩)
      caughtOk (e := 0)
    rcases attestersPaired with ⟨attesterPart, attestersOk⟩ | ⟨fault, attestersError, overflow⟩
    · rw [attestersOk, ok_bind] at failed
      simp only at failed
      rw [← Array.foldlM_toList, attestedOk, ok_bind] at failed
      -- The sync part from Altair comes before the balance reads and the sums.
      split at failed
      · rename_i altair
        simp only [altair, and_self, ↓reduceDIte] at synced
        -- The sync aggregate step computed the reward of a participant and the proposer's share.
        obtain ⟨run, -⟩ := processSyncAggregate_ok synced
        rw [operatedOk, ok_bind, run.rewardOk, ok_bind, run.proposerRewardOk, ok_bind] at failed
        rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
        · exact .inl (lift_error (fun _ p => (Uint64.mulChecked_error_iff.mp p).1) failed)
        rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
        · exact .inr (missing failed)
        rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
        · exact .inl (lift_error (fun _ sums => sums_error sums) failed)
        · cases failed
      · rw [pure_bind] at failed
        rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
        · exact .inr (missing failed)
        rcases bind_eq_error failed with failed | ⟨_, -, failed⟩
        · exact .inl (lift_error (fun _ sums => sums_error sums) failed)
        · cases failed
    · rw [attestersError] at failed
      exact .inl ((Except.error.inj failed).symm.trans overflow)
  · rw [proposersError] at failed
    exact .inl ((Except.error.inj failed).symm.trans overflow)

/-- The rewards of an imported block fail only on overflow or a missing proposer balance. -/
theorem blockRewards_error_of_fromParents {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset} {allowed : SignatureChecks → Prop}
    -- Each block but the anchor has the state that a transition from its parent's state gave.
    (imports : store.BlockStatesFromParents config allowed anchorState anchorBlock) {root : Root}
    -- The store holds `block` at `root`.
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- That block is not the anchor block.
    (imported : block ≠ anchorBlock) :
    -- The parent state, the advanced state, the block state, the checks, the engine and the block.
    ∃ parentState checks engine advanced state, ∃ signed : SignedBeaconBlock preset fork,
      -- The checks are allowed ones.
      allowed checks ∧
      -- The signed block carries the block.
      signed.message = block ∧
      -- The store holds `state` for the block.
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The store holds `parentState` for its parent.
      store.blockStates[block.parentRoot]? = some ⟨fork, parentState⟩ ∧
      -- The transition with these checks and this engine gives `state` from `parentState`.
      stateTransition config checks engine parentState signed true = .ok state ∧
      -- The state of the parent, advanced to the slot of the block, is `advanced`.
      processSlots config checks parentState block.slot = .ok advanced ∧
      -- Any failure of the block rewards on `advanced` is an overflow.
      ∀ error, blockRewards config checks engine advanced block = .error error →
        error = .accessor (.arith .overflow) ∨
          -- Or it is a missing index, when the balances stop before the proposer.
          advanced.balances.data.size ≤ block.proposerIndex.toNat ∧
            error = .accessor (.indexOutOfRange block.proposerIndex) := by
  -- The store took the block by a transition from the state of its parent.
  obtain ⟨state, stateFound, -, fromParent⟩ := imports found
  obtain ⟨parentState, checks, engine, signed, permitted, message, parentFound, transition⟩ :=
    fromParent imported
  subst message
  obtain ⟨run, -⟩ := stateTransition_steps transition
  exact ⟨parentState, checks, engine, run.advanced, state, signed, permitted, rfl, stateFound,
    parentFound, transition, run.advancedOk,
    fun _ failed => blockRewards_error_of_processBlock run.block.processedOk failed⟩

/-- The same two possible errors for a block that a reachable store imported. -/
theorem blockRewards_error_of_reachable {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    -- The handlers built the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    -- The store holds `block` at `root`.
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- That block is not the anchor block.
    (imported : block ≠ anchorBlock) :
    -- The parent state, the advanced state, the block state, the checks, the engine and the block.
    ∃ parentState checks engine advanced state, ∃ signed : SignedBeaconBlock preset fork,
      -- The signed block carries the block.
      signed.message = block ∧
      -- The store holds `state` for the block.
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The store holds `parentState` for its parent.
      store.blockStates[block.parentRoot]? = some ⟨fork, parentState⟩ ∧
      -- The transition with these checks and this engine gives `state` from `parentState`.
      stateTransition config checks engine parentState signed true = .ok state ∧
      -- The state of the parent, advanced to the slot of the block, is `advanced`.
      processSlots config checks parentState block.slot = .ok advanced ∧
      -- Any failure of the block rewards on `advanced` is an overflow.
      ∀ error, blockRewards config checks engine advanced block = .error error →
        error = .accessor (.arith .overflow) ∨
          -- Or it is a missing index, when the balances stop before the proposer.
          advanced.balances.data.size ≤ block.proposerIndex.toNat ∧
            error = .accessor (.indexOutOfRange block.proposerIndex) := by
  obtain ⟨parentState, checks, engine, advanced, state, signed, -, rest⟩ :=
    blockRewards_error_of_fromParents reachable.blockStatesFromParents found imported
  exact ⟨parentState, checks, engine, advanced, state, signed, rest⟩

/-- The block rewards of a block that a store built with one setting of the checks imported. -/
theorem blockRewards_error_of_forwardReachableWith {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset}
    -- The handlers built the store from the anchor, all with the checks `checks`.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- That block is not the anchor block.
    (imported : block ≠ anchorBlock) :
    -- The parent state, the advanced state, the block state, the engine and the signed block.
    ∃ parentState engine advanced state, ∃ signed : SignedBeaconBlock preset fork,
      -- The signed block carries the block.
      signed.message = block ∧
      -- The store holds `state` for the block.
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The store holds `parentState` for its parent.
      store.blockStates[block.parentRoot]? = some ⟨fork, parentState⟩ ∧
      -- The transition with these checks and this engine gives `state` from `parentState`.
      stateTransition config checks engine parentState signed true = .ok state ∧
      -- The state of the parent, advanced to the slot of the block, is `advanced`.
      processSlots config checks parentState block.slot = .ok advanced ∧
      -- Any failure of the block rewards on `advanced` is an overflow.
      ∀ error, blockRewards config checks engine advanced block = .error error →
        error = .accessor (.arith .overflow) ∨
          -- Or it is a missing index, when the balances stop before the proposer.
          advanced.balances.data.size ≤ block.proposerIndex.toNat ∧
            error = .accessor (.indexOutOfRange block.proposerIndex) := by
  obtain ⟨parentState, used, engine, advanced, state, signed, same, rest⟩ :=
    blockRewards_error_of_fromParents reached.blockStatesFromParents found imported
  subst same
  exact ⟨parentState, engine, advanced, state, signed, rest⟩

/-- Where a block applies to a state with one balance per validator, its proposer has a balance. -/
theorem processBlock_proposerIndex_lt_balances {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {after : BeaconState preset fork}
    -- The state has one balance for each validator.
    (matched : BalancesMatch state)
    -- The block applies to the state.
    (applied : processBlock config checks engine state block = .ok after) :
    -- The proposer has a balance in the state.
    block.proposerIndex.toNat < state.balances.data.size := by
  obtain ⟨run, -⟩ := processBlock_ok applied
  -- The header step found the proposer in the registry of its input.
  obtain ⟨-, -, -, -, proposer, found, -⟩ := processBlockHeader_checks run.input.headedOk
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  -- From Gloas, the payload of the parent before the header keeps the size of the registry.
  have same : run.input.parented.validators.data.size = state.validators.data.size := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact processParentExecutionPayload_step_of
        (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
        (fun one two => two.trans one) (fun _ same => by rw [same])
        (fun ok => (sameSizes_processWithdrawalRequest ok).1)
        (fun ok => (sameSizes_processConsolidationRequest ok).1)
        (fun ok => (sameSizes_processVoluntaryExitRequest ok).1) (run.input.parentedOk gloas)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
  unfold BalancesMatch at matched
  omega

/-- Where a block applies, one balance per validator leaves only overflow in its rewards. -/
theorem blockRewards_overflow_of_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {after : BeaconState preset fork} {error : TransitionError}
    -- The state has one balance for each validator.
    (matched : BalancesMatch state)
    -- The block applies to the state.
    (applied : processBlock config checks engine state block = .ok after)
    -- The block rewards fail with `error`.
    (failed : blockRewards config checks engine state block = .error error) :
    -- The error is an overflow.
    error = .accessor (.arith .overflow) := by
  rcases blockRewards_error_of_processBlock applied failed with overflow | ⟨outside, -⟩
  · exact overflow
  · exact absurd (processBlock_proposerIndex_lt_balances matched applied)
      (Nat.not_lt.mpr outside)

/-- From an anchor with one balance per validator, imported block rewards fail only by overflow. -/
theorem blockRewards_overflow_of_reachable {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    -- The anchor state has one balance for each validator.
    (anchorMatched : BalancesMatch anchorState)
    -- The handlers built the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    -- The store holds `block` at `root`.
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- That block is not the anchor block.
    (imported : block ≠ anchorBlock) :
    -- The parent state, checks, engine, advanced state, block state and signed block.
    ∃ parentState checks engine advanced state, ∃ signed : SignedBeaconBlock preset fork,
      -- The signed block carries the block.
      signed.message = block ∧
      -- The store holds `state` for the block.
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The store holds `parentState` for its parent.
      store.blockStates[block.parentRoot]? = some ⟨fork, parentState⟩ ∧
      -- The transition with these checks and this engine gives `state` from `parentState`.
      stateTransition config checks engine parentState signed true = .ok state ∧
      -- The state of the parent, advanced to the slot of the block, is `advanced`.
      processSlots config checks parentState block.slot = .ok advanced ∧
      -- The proposer has a balance in `advanced`.
      block.proposerIndex.toNat < advanced.balances.data.size ∧
      -- Any failure of the block rewards on `advanced` is an overflow.
      ∀ error, blockRewards config checks engine advanced block = .error error →
        error = .accessor (.arith .overflow) := by
  obtain ⟨parentState, checks, engine, advanced, state, signed, message, stateFound, parentFound,
    transition, advancedOk, -⟩ := blockRewards_error_of_reachable reachable found imported
  subst message
  obtain ⟨run, -⟩ := stateTransition_steps transition
  cases Except.ok.inj (run.advancedOk.symm.trans advancedOk)
  have matched := processSlots_balancesMatch
    (reachable.blockState_balancesMatch anchorMatched parentFound) advancedOk
  exact ⟨parentState, checks, engine, run.advanced, state, signed, rfl, stateFound, parentFound,
    transition, advancedOk, processBlock_proposerIndex_lt_balances matched run.block.processedOk,
    fun _ => blockRewards_overflow_of_processBlock matched run.block.processedOk⟩

/-- The same overflow-only failure for a store built with one setting of the checks. -/
theorem blockRewards_overflow_of_forwardReachableWith {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset}
    -- The anchor state has one balance for each validator.
    (anchorMatched : BalancesMatch anchorState)
    -- The handlers built the store from the anchor, all with the checks `checks`.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- That block is not the anchor block.
    (imported : block ≠ anchorBlock) :
    -- The parent state, the engine, the advanced state, the block state and the signed block.
    ∃ parentState engine advanced state, ∃ signed : SignedBeaconBlock preset fork,
      -- The signed block carries the block.
      signed.message = block ∧
      -- The store holds `state` for the block.
      store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- The store holds `parentState` for its parent.
      store.blockStates[block.parentRoot]? = some ⟨fork, parentState⟩ ∧
      -- The transition with `checks` and this engine gives `state` from `parentState`.
      stateTransition config checks engine parentState signed true = .ok state ∧
      -- The state of the parent, advanced to the slot of the block, is `advanced`.
      processSlots config checks parentState block.slot = .ok advanced ∧
      -- The proposer has a balance in `advanced`.
      block.proposerIndex.toNat < advanced.balances.data.size ∧
      -- Any failure of the block rewards on `advanced` is an overflow.
      ∀ error, blockRewards config checks engine advanced block = .error error →
        error = .accessor (.arith .overflow) := by
  obtain ⟨parentState, engine, advanced, state, signed, message, stateFound, parentFound,
    transition, advancedOk, -⟩ := blockRewards_error_of_forwardReachableWith reached found imported
  subst message
  obtain ⟨run, -⟩ := stateTransition_steps transition
  cases Except.ok.inj (run.advancedOk.symm.trans advancedOk)
  have matched := processSlots_balancesMatch
    (reached.reachable.blockState_balancesMatch anchorMatched parentFound) advancedOk
  exact ⟨parentState, engine, run.advanced, state, signed, rfl, stateFound, parentFound,
    transition, advancedOk, processBlock_proposerIndex_lt_balances matched run.block.processedOk,
    fun _ => blockRewards_overflow_of_processBlock matched run.block.processedOk⟩

/-- An answer is the JSON of the block rewards. -/
theorem blockRewardsResponse_ok {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {envelope : ApiEnvelope}
    (answered : blockRewardsResponse config checks engine state block = .ok envelope) :
    ∃ rewards, blockRewards config checks engine state block = .ok rewards ∧
      envelope = { data := rewards.toJson } := by
  simp only [blockRewardsResponse, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at answered
  obtain ⟨rewards, rewardsOk, rfl⟩ := answered
  exact ⟨rewards, rewardsOk, rfl⟩

end EthLib.Consensus.BeaconApi
