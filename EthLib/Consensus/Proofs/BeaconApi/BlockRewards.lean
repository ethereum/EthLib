module

public import EthLib.Consensus.Proofs.BeaconApi.Rewards

/-!
# Proofs: the slashing parts of block rewards as sums of credits

The slashing parts of the block rewards sum the credits of the validators they slash.

The credit of a validator is the whistleblower reward that slashing it would still pay.

Both sums run over sets of distinct validators, and the attester set leaves out the proposer set.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state middle after : BeaconState preset fork} {seen more : Finset ValidatorIndex}

/-- The whistleblower reward that slashing a validator would still pay at the state's epoch.

A validator that is missing or not slashable there has none, as with a quotient of zero. -/
def whistleblowerCredit (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  let eligible := (getValidator state index).toOption.filter
    (isSlashableValidator · (getCurrentEpoch state))
  ((eligible.bind (whistleblowerReward preset fork · |>.toOption)).map (·.toNat)).getD 0

/-- With a nonzero quotient, the reward is the effective balance over the quotient. -/
private theorem whistleblowerReward_toOption {validator : Validator}
    (nonzero : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0) :
    (whistleblowerReward preset fork validator).toOption = some
      (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT) := by
  simp [whistleblowerReward, Uint64.divChecked, nonzero, liftArith, Except.mapError,
    Except.toOption]

/-- The credit of a validator in the registry is its reward if the state can slash it, else 0. -/
theorem whistleblowerCredit_of_getValidator {index : ValidatorIndex} {validator : Validator}
    -- The registry holds the record `validator` at `index`.
    (found : getValidator state index = .ok validator) :
    -- A slashable validator has its whole reward as credit, and any other validator none.
    whistleblowerCredit state index =
      if isSlashableValidator validator (getCurrentEpoch state) then
        (validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat
      else 0 := by
  by_cases nonzero : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT = 0
  -- With a zero quotient the reward fails, and the 64-bit division also gives zero.
  · by_cases slashable : isSlashableValidator validator (getCurrentEpoch state) <;>
      simp [whistleblowerCredit, found, slashable, nonzero, whistleblowerReward,
        Uint64.divChecked, liftArith, Except.mapError, Except.toOption, Option.filter_some]
  · simp only [whistleblowerCredit, whistleblowerReward_toOption nonzero]
    by_cases slashable : isSlashableValidator validator (getCurrentEpoch state) <;>
      simp [found, slashable, Except.toOption, Option.filter_some]

/-- The named validators have no credit left, and every other credit is unchanged. -/
private def CreditsSpent (state after : BeaconState preset fork) (seen : Finset ValidatorIndex) :
    Prop :=
  ∀ index,
    whistleblowerCredit after index = if index ∉ seen then whistleblowerCredit state index else 0

/-- Composing two credit-spending steps spends the union of their validator sets. -/
private theorem CreditsSpent.trans (first : CreditsSpent state middle seen)
    (next : CreditsSpent middle after more) :
    CreditsSpent state after (seen ∪ more) := by
  intro index
  rw [next index, first index]
  by_cases old : index ∈ seen <;> simp [old]

/-- Remaining credits on a set equal the original credits outside the already-spent set. -/
private theorem CreditsSpent.remaining (paid : CreditsSpent state after seen)
    (more : Finset ValidatorIndex) :
    more.sum (whistleblowerCredit after) = (more \ seen).sum (whistleblowerCredit state) := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun index _ => paid index

/-- The union sum splits into the spent set plus the remaining credits on the next set. -/
private theorem CreditsSpent.sum (paid : CreditsSpent state after seen)
    (more : Finset ValidatorIndex) :
    (seen ∪ more).sum (whistleblowerCredit state) =
      seen.sum (whistleblowerCredit state) + more.sum (whistleblowerCredit after) := by
  rw [paid.remaining, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

/-- Slashing one validator spends only that validator's credit. -/
private theorem slashValidator_creditsSpent {index : ValidatorIndex}
    (slashed : slashValidator config state index = .ok after) :
    CreditsSpent state after {index} := by
  intro other
  by_cases same : other = index
  · subst other
    have flag := (slashValidator_slashedFlag slashed).1
    cases read : getValidator after index <;> simp [slashedFlag, read, Except.map] at flag
    simp [whistleblowerCredit, read, Except.toOption, Option.filter_some, isSlashableValidator,
      flag]
  · simp [whistleblowerCredit, same, getValidator_slashValidator_of_ne slashed same,
      getCurrentEpoch, (payloadInputs_slashValidator slashed).slot]

/-- Splitting a 64-bit sum into two additions succeeds exactly when the total equals the sum. -/
private theorem exists_split_sum (earned total : Gwei) (first rest : Nat) :
    (∃ part : Gwei, part.toNat = earned.toNat + first ∧ total.toNat = part.toNat + rest) ↔
      total.toNat = earned.toNat + (first + rest) := by
  constructor
  · rintro ⟨part, value, final⟩
    rw [final, value, Nat.add_assoc]
  · intro final
    have fits := total.toNat_lt
    obtain ⟨part, value⟩ := Uint64.exists_toNat_eq (n := earned.toNat + first) (by omega)
    exact ⟨part, value, by omega⟩

/-- Distinct attester-slashing indices spend exactly their own credits.

Read in the original state, their rewards add exactly the sum of those credits. -/
private theorem slashingIndices_credits {origin : BeaconState preset fork}
    {indices : List ValidatorIndex}
    {flag last : Bool}
    -- Each record occurs at most once within this operation.
    (distinct : indices.Nodup)
    -- Unread records agree with the original registry.
    (same : ∀ i ∈ indices, getValidator origin i = getValidator state i)
    -- Both states use the same epoch for eligibility.
    (epoch : getCurrentEpoch origin = getCurrentEpoch state)
    -- The transition reads and processes every index.
    (steps : indices.foldlM (slashIfSlashable config) (state, flag) = .ok (after, last)) :
    -- These indices have no credit left, and the frozen reads give exactly their sum.
    CreditsSpent state after indices.toFinset ∧ ∀ earned total : Gwei,
      indices.foldlM (attesterSlashingIndexReward origin) earned = .ok total ↔
        total.toNat = earned.toNat + indices.toFinset.sum (whistleblowerCredit state) := by
  induction indices generalizing state flag with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at steps
    rw [steps.1]
    simp [CreditsSpent, pure, Except.pure, UInt64.toNat_inj, eq_comm]
  | cons index rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at steps
    obtain ⟨⟨next, newFlag⟩, step, tail⟩ := steps
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨run, cases⟩ := slashIfSlashable_cases step
    have read := (same index List.mem_cons_self).trans run.validatorOk
    have move : CreditsSpent state next {index} ∧ getCurrentEpoch state = getCurrentEpoch next ∧
        (∀ i, i ≠ index → getValidator next i = getValidator state i) ∧
        ∀ earned total : Gwei, attesterSlashingIndexReward origin earned index = .ok total ↔
          total.toNat = earned.toNat + whistleblowerCredit state index := by
      rcases cases with ⟨eligible, slash, -⟩ | ⟨skip, rfl, -⟩
      · obtain ⟨details, -⟩ := slashValidator_ok slash
        have slot := (payloadInputs_slashValidator slash).slot
        refine ⟨slashValidator_creditsSpent slash, by simp only [getCurrentEpoch, slot],
          fun _ => getValidator_slashValidator_of_ne slash, fun earned total => ?_⟩
        simp only [whistleblowerCredit, whistleblowerReward_toOption details.rewardQuotient]
        simp [attesterSlashingIndexReward_eq_ok_iff, read, epoch, eligible,
          whistleblowerReward_eq_ok_iff, details.rewardQuotient, run.validatorOk,
          Except.toOption, Option.filter_some, UInt64.toNat_div]
        have fits := total.toNat_lt
        omega
      · refine ⟨?_, rfl, fun _ _ => rfl, fun earned total => ?_⟩
        · intro other
          by_cases equal : other = index <;> simp [equal, whistleblowerCredit, run.validatorOk,
            skip, Except.toOption, Option.filter_some]
        · simp [attesterSlashingIndexReward_eq_ok_iff, read, epoch, skip, whistleblowerCredit,
            run.validatorOk, Except.toOption, Option.filter_some, UInt64.toNat_inj]
    obtain ⟨spent, kept, others, one⟩ := move
    obtain ⟨later, sum⟩ := ih nodup (fun i member => by
      rw [others i (fun equal => absent (equal ▸ member))]
      exact same i (List.mem_cons_of_mem _ member)) (epoch.trans kept) tail
    rw [List.toFinset_cons, ← Finset.singleton_union]
    refine ⟨spent.trans later, fun earned total => ?_⟩
    simp only [List.foldlM_cons, bind_ok_iff, one, sum, exists_split_sum, spent.sum,
      Finset.sum_singleton]

/-- A rewarded step spends the named credits and adds exactly their sum to the reward. -/
private def CreditsPaid (state after : BeaconState preset fork) (seen : Finset ValidatorIndex)
    (paid : Gwei → Gwei → Prop) : Prop :=
  ∀ earned total, paid earned total →
    CreditsSpent state after seen ∧
      total.toNat = earned.toNat + seen.sum (whistleblowerCredit state)

/-- One proposer slashing spends the credit of the validator it slashes and adds that credit. -/
private theorem proposerSlashing_credits (slashing : ProposerSlashing)
    (state after : BeaconState preset fork) :
    CreditsPaid state after [slashing.signedHeader1.message.proposerIndex].toFinset
      (fun earned total => proposerSlashingReward config checks (state, earned) slashing =
        .ok (after, total)) := by
  intro earned total paid
  obtain ⟨-, -, done, -⟩ := proposerSlashingReward_eq_ok_iff.mp paid
  obtain ⟨run, rfl⟩ := processProposerSlashing_steps done
  refine ⟨slashValidator_creditsSpent run.nextOk, ?_⟩
  obtain ⟨details, -⟩ := slashValidator_ok run.nextOk
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
    whistleblowerCredit, whistleblowerReward_toOption details.rewardQuotient]
  simp [proposerSlashingReward_eq_ok_iff, done, run.proposerOk, run.slashable,
    Except.toOption, Option.filter_some, whistleblowerReward_eq_ok_iff, details.rewardQuotient,
    UInt64.toNat_div] at paid ⊢
  omega

/-- One attester slashing spends the credits of the validators in both attestations, adding them. -/
private theorem attesterSlashing_credits (slashing : AttesterSlashing preset fork)
    (state after : BeaconState preset fork) :
    CreditsPaid state after (slashingIndices slashing).toFinset
      (fun earned total => attesterSlashingReward config checks (state, earned) slashing =
        .ok (after, total)) := by
  intro earned total paid
  obtain ⟨done, folded⟩ := attesterSlashingReward_eq_ok_iff.mp paid
  obtain ⟨spent, sum⟩ :=
    slashingIndices_credits (slashingIndices_nodup slashing) (fun _ _ => rfl) rfl
    (foldlM_slashIfSlashable_of_processAttesterSlashing done)
  exact ⟨spent, (sum _ _).mp folded⟩

/-- Each operation pays only the part of its set that earlier operations have not spent. -/
private theorem foldlM_credits {α : Type} (names : α → List ValidatorIndex)
    (pay : BeaconState preset fork × Gwei → α →
      Except TransitionError (BeaconState preset fork × Gwei))
    -- Each rewarded step accounts for its own set.
    (one : ∀ op start stop, CreditsPaid start stop (names op).toFinset
      (fun a b => pay (start, a) op = .ok (stop, b))) (ops : List α)
    (state after : BeaconState preset fork) :
    -- The whole list accounts for the union of the sets.
    CreditsPaid state after (ops.flatMap names).toFinset
      (fun a b => ops.foldlM pay (state, a) = .ok (after, b)) := by
  induction ops generalizing state with
  | nil =>
    rintro earned total paid
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at paid
    obtain ⟨rfl, rfl⟩ := paid
    simp [CreditsSpent]
  | cons op rest ih =>
    rintro earned total paid
    simp only [List.foldlM_cons, bind_ok_iff, Prod.exists] at paid
    obtain ⟨mid, part, head, tail⟩ := paid
    obtain ⟨first, value⟩ := one op state mid _ _ head
    obtain ⟨later, final⟩ := ih mid _ _ tail
    simp only [List.flatMap_cons, List.toFinset_append]
    refine ⟨first.trans later, ?_⟩
    rw [first.sum, final, value, Nat.add_assoc]

/-- The slashing parts of the block rewards sum the credits of the validators they slash.

Both parts read the credits in the state before the operations.

So together they credit each validator that the block slashes at most once. -/
theorem blockRewards_slashings_eq_sum {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {rewards : BlockRewards}
    -- The block rewards are `rewards`.
    (answered : blockRewards config checks engine state block = .ok rewards) :
    -- The steps before the operations give the state `start`.
    ∃ start, stateBeforeOperations config checks engine state block = .ok start ∧
      -- The proposer slashing part sums the credits of the validators those slashings slash.
      rewards.proposerSlashings.toNat =
        ∑ index ∈ (block.body.proposerSlashings.data.toList.map
          (·.signedHeader1.message.proposerIndex)).toFinset, whistleblowerCredit start index ∧
      -- The attester slashing part sums the credits of the validators they name, outside that set.
      rewards.attesterSlashings.toNat =
        ∑ index ∈ (block.body.attesterSlashings.data.toList.flatMap slashingIndices).toFinset \
          (block.body.proposerSlashings.data.toList.map
            (·.signedHeader1.message.proposerIndex)).toFinset,
            whistleblowerCredit start index := by
  obtain ⟨start, slashed, caught, startOk, proposerOk, attesterOk⟩ :=
    blockRewards_slashings answered
  rw [← Array.foldlM_toList] at proposerOk attesterOk
  obtain ⟨spent, proposerSum⟩ := foldlM_credits (pure ∘ fun op : ProposerSlashing =>
    op.signedHeader1.message.proposerIndex) (proposerSlashingReward config checks)
    proposerSlashing_credits _ start slashed _ _ proposerOk
  obtain ⟨-, attesterSum⟩ := foldlM_credits slashingIndices (attesterSlashingReward config checks)
    attesterSlashing_credits _ slashed caught _ _ attesterOk
  simp only [List.flatMap_pure_eq_map, UInt64.toNat_zero, Nat.zero_add]
    at spent proposerSum attesterSum
  exact ⟨start, startOk, proposerSum, attesterSum.trans (spent.remaining _)⟩

end EthLib.Consensus.BeaconApi
