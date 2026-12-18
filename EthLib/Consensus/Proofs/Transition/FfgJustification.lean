module

public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.FfgVotes
public import EthLib.Consensus.Proofs.Transition.TargetPending

/-!
# Proofs: justification in the beacon chain as a supermajority link of Casper FFG

The epoch step justifies the previous or the current epoch from the stake of its attesters.

Each attester that the step counts meets three conditions:

- It is active in the epoch of the target.
- It cast a vote of a set whose source is the justified checkpoint of that epoch.
- The target of that vote is the checkpoint of the epoch.

The step drops slashed attesters, so the attesters are a subset of the voters of the model.

Gasper §4.4, Definitions 4.5 and 4.6, justify a checkpoint by a supermajority link.

Gasper §8.6 lets the validator set change, with a set for each block.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.Ffg

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {β : Type*}
  {attested : Set (ValidatorIndex × AttestationData)}

/-- The stake bound of a supermajority link of Casper FFG, up to a term of churn.

The caller must give the epoch of the target, which this does not check.

The model needs the validator set and the stakes fixed across states, which this does not show.
-/
def LinkWithChurn (state : BeaconState preset fork) (votes : Set (Vote ValidatorIndex β))
    (epoch : Epoch) (source target : Models.Ffg.Checkpoint β) : Prop :=
  -- In the model of Casper FFG, a supermajority link counts the stake of the voters of a link.
  --
  -- The voters belong to the validator set of the target, here the active set of the given epoch.
  --
  -- Each validator weighs its effective balance in the state.
  --
  -- Twice the stake of that set is at most three times the stake of its voters for the link.
  --
  -- A supermajority link of the model asks for the bound without the term of churn.
  --
  -- A slack link takes it.
  --
  -- Both ask for a source epoch below the target epoch.
  --
  -- Both also ask for the source block in the chain of the target block.
  2 * stake (fun index => balanceAt state index.toNat)
      (getActiveValidatorIndices state epoch).toFinset ≤
    3 * stake (fun index => balanceAt state index.toNat)
        (signers (getActiveValidatorIndices state epoch).toFinset votes source target) +
      -- The term of churn: twice the stake of that set outside the active set of the current epoch.
      --
      -- The step divides by the active stake of the current epoch, not of the epoch of the target.
      --
      -- For the previous epoch, validators that exit at the current epoch count in the target set.
      --
      -- They do not count in that total, so their stake enters the bound as a term of churn.
      --
      -- For the current epoch that term is the stake of the empty set, zero.
      --
      -- It is the stake of the exited set of Gasper §8.6, Definition 8.1.
      2 * stake (fun index => balanceAt state index.toNat)
        ((getActiveValidatorIndices state epoch).toFinset \
          (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)

/-- A vote of the set for the link of an epoch, by an active validator, is a voter of the model. -/
theorem mem_signers_of_linkVote {block : Root → β} {votes : Set (Vote ValidatorIndex β)}
    -- The votes of the model that `attested` casts are in `votes`.
    (contains : ffgVotes block attested ⊆ votes)
    {current : Bool} {root : Root}
    -- The block root of the current epoch if `current`, else of the previous one, is `root`.
    (rootOk : getBlockRoot state
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok root)
    {index : ValidatorIndex}
    -- The validator `index` is active in that epoch.
    (active : index ∈ getActiveValidatorIndices state
      (if current then getCurrentEpoch state else getPreviousEpoch state))
    -- The vote `vote` of `index` is for the link of that epoch.
    {vote : ValidatorIndex × AttestationData} (link : LinkVote state current index.toNat vote)
    -- The vote is in `attested`.
    (cast : vote ∈ attested) :
    -- The validator is a voter of the model, from the active set of that epoch.
    index ∈ signers
      (getActiveValidatorIndices state
        (if current then getCurrentEpoch state else getPreviousEpoch state)).toFinset votes
      -- The link goes from the justified checkpoint that the state holds for that epoch.
      ((if current then state.currentJustifiedCheckpoint
        else state.previousJustifiedCheckpoint).toFfg block)
      -- The link goes to the checkpoint of that epoch and `root`.
      (Checkpoint.toFfg block
        { epoch := if current then getCurrentEpoch state else getPreviousEpoch state, root }) := by
  obtain ⟨position, epoch, source, targetRoot⟩ := link
  obtain ⟨validator, data⟩ := vote
  have same : validator = index := UInt64.toNat_inj.mp position
  subst same
  dsimp only at epoch source targetRoot
  rw [epoch, rootOk, Except.ok.injEq] at targetRoot
  have target : data.target =
      ⟨if current then getCurrentEpoch state else getPreviousEpoch state, root⟩ := by
    rw [← epoch, targetRoot]
  simp only [signers, Finset.mem_filter, List.mem_toFinset]
  refine ⟨active, contains ⟨(validator, data), cast, ?_⟩⟩
  simp [AttestationData.toFfgVote, source, target]

/-- A validator active in one epoch and not in the next exits at the next one.

Each position of the registry must fit 64 bits, so that an index names one validator. -/
theorem exists_exitEpoch_eq_of_mem_sdiff_active_next (indexable : state.RegistryIndexable)
    {epoch next : Epoch} (succ : next.toNat = epoch.toNat + 1) {index : ValidatorIndex}
    (member : index ∈ (getActiveValidatorIndices state epoch).toFinset \
      (getActiveValidatorIndices state next).toFinset) :
    ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      validator.exitEpoch = next := by
  simp only [Finset.mem_sdiff, List.mem_toFinset,
    mem_getActiveValidatorIndices_of_indexable indexable] at member
  obtain ⟨⟨validator, found, active⟩, inactive⟩ := member
  refine ⟨validator, found, ?_⟩
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at active
  have notActive : ¬(validator.activationEpoch.toNat ≤ next.toNat ∧
      next.toNat < validator.exitEpoch.toNat) := fun h =>
    inactive ⟨validator, found, by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt]
      exact h⟩
  apply UInt64.toNat_inj.mp
  omega

/-- A validator active in the previous epoch and not in the current one exits at the current one.

The registry must stay within the limit of the preset, so that an index names one validator. -/
theorem exists_exitEpoch_eq_of_mem_sdiff_active (within : state.RegistryWithinLimit)
    {index : ValidatorIndex}
    (member : index ∈ (getActiveValidatorIndices state (getPreviousEpoch state)).toFinset \
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) :
    ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      validator.exitEpoch = getCurrentEpoch state := by
  have previous := getPreviousEpoch_toNat state
  by_cases first : (getCurrentEpoch state).toNat = 0
  · -- In the first epoch the previous epoch is the current one, so no validator left.
    rw [getPreviousEpoch_eq_of_genesis first, Finset.sdiff_self] at member
    simp at member
  · exact exists_exitEpoch_eq_of_mem_sdiff_active_next within.indexable (by omega) member

/-- A previous participant is outside the current active set exactly when it exits now. -/
theorem mem_participating_sdiff_active_iff
    -- The registry is within the limit of the preset.
    (within : state.RegistryWithinLimit)
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : UInt64} {indices : List ValidatorIndex}
    {index : ValidatorIndex}
    -- From Altair, the unslashed participants with the flag in the previous epoch are `indices`.
    (listed : getUnslashedParticipatingIndices state altair flagIndex
      (getPreviousEpoch state) = .ok indices) :
    -- The left side says that `index` is in `indices` and not in the current active set.
    index ∈ indices.toFinset \
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ↔
      -- That holds exactly when `index` is in `indices` and the registry holds a validator at it.
      index ∈ indices ∧ ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        -- That validator exits at the current epoch.
        validator.exitEpoch = getCurrentEpoch state := by
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  refine and_congr_right fun member => ⟨fun inactive => ?_, ?_⟩
  · -- A participant was active in the previous epoch.
    have previous := (mem_getUnslashedParticipatingIndices listed index member).1
    exact exists_exitEpoch_eq_of_mem_sdiff_active within (by
      simp only [Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨previous, inactive⟩)
  · -- A validator that exits at the current epoch is not active in it.
    rintro ⟨validator, found, exits⟩ active
    obtain ⟨other, read, activeNow⟩ := (mem_getActiveValidatorIndices within).mp active
    obtain rfl := Option.some.inj (found.symm.trans read)
    simp only [isActiveValidator, exits, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.lt_irrefl, and_false] at activeNow

/-- The balance of previous-epoch participants is at most the active balance plus exiting stake. -/
theorem getTotalBalance_le_active_add_exiting
    -- The registry is within the limit of the preset.
    (within : state.RegistryWithinLimit)
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : UInt64} {indices : List ValidatorIndex}
    {participating total : Gwei}
    -- From Altair, the unslashed participants with the flag in the previous epoch are `indices`.
    (listed : getUnslashedParticipatingIndices state altair flagIndex
      (getPreviousEpoch state) = .ok indices)
    -- Their total balance is `participating`.
    (participatingOk : getTotalBalance state indices = .ok participating)
    -- The total active balance is `total`.
    (activeOk : getTotalActiveBalance state = .ok total) :
    -- The balance `participating` is at most `total` plus an exiting stake.
    participating.toNat ≤ total.toNat +
      -- The exiting stake is the effective balance of some participants.
      stake (fun index => balanceAt state index.toNat)
        -- They are the participants whose validator is in the registry.
        {index ∈ indices.toFinset | ∃ validator,
          state.validators.data[index.toNat]? = some validator ∧
            -- That validator exits at the current epoch.
            validator.exitEpoch = getCurrentEpoch state} := by
  have bound := getTotalBalance_le_active_add_sdiff participatingOk activeOk
  -- The participants outside the current active set are those that exit at the current epoch.
  have exiting : indices.toFinset \
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset =
      {index ∈ indices.toFinset | ∃ validator,
        state.validators.data[index.toNat]? = some validator ∧
          validator.exitEpoch = getCurrentEpoch state} := by
    ext index
    rw [mem_participating_sdiff_active_iff within listed, Finset.mem_filter, List.mem_toFinset]
  rwa [exiting] at bound

/-- A passing test of justification bounds the stake of a target set by the stake of a vote set. -/
private theorem stake_le_of_justificationTest {attesting : List ValidatorIndex}
    {total balance threshold weight : Gwei} {target voters : Finset ValidatorIndex}
    -- The total active balance of the current epoch, which the test divides by, is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The total balance of the attesters `attesting` is `balance`.
    (balanceOk : getTotalBalance state attesting = .ok balance)
    -- The threshold is twice `total`, with no overflow.
    (thresholdOk : mulChecked total 2 = .ok threshold)
    -- The weight is three times `balance`, with no overflow.
    (weightOk : mulChecked balance 3 = .ok weight)
    -- The test passes: the threshold is at most the weight.
    (passed : threshold ≤ weight)
    -- The active stake must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The attesters must lie in the vote set.
    (subset : attesting.toFinset ⊆ voters) :
    -- Twice the stake of `target` is at most three times the stake of `voters`, plus a term.
    2 * stake (fun index => balanceAt state index.toNat) target ≤
      3 * stake (fun index => balanceAt state index.toNat) voters +
        -- The term is twice the stake of the target outside the active set of the current epoch.
        2 * stake (fun index => balanceAt state index.toNat)
          (target \ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset) := by
  have test := (justificationTest_iff_stake (getTotalActiveBalance_ok totalOk) balanceOk
    thresholdOk weightOk large).mp passed
  have attesters := stake_mono (w := fun index => balanceAt state index.toNat) subset
  have split := stake_add_stake_sdiff (w := fun index => balanceAt state index.toNat)
    (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset target
  omega

/-- From Altair, each attester that justification counts for an epoch cast a vote of the set. -/
theorem TargetFlagsVoted.attester
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (holds : TargetFlagsVoted attested state)
    -- Justification must run, so the current epoch must be past the first two.
    (late : ¬getCurrentEpoch state ≤ GENESIS_EPOCH + 1)
    -- The epoch is the current one when `current` holds, and the previous one otherwise.
    (current : Bool)
    {indices : List ValidatorIndex}
    -- The attesters are the unslashed validators with the timely target flag for that epoch.
    (counted : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok indices)
    {index : ValidatorIndex}
    -- The validator `index` is one of those attesters.
    (member : index ∈ indices) :
    -- It is active in that epoch.
    index ∈ getActiveValidatorIndices state
        (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
      -- It cast a vote of `attested` for the link of that epoch.
      ∃ vote, LinkVote state current index.toNat vote ∧ vote ∈ attested := by
  -- After the first two epochs, the previous epoch is not the current one.
  have distinct : getPreviousEpoch state ≠ getCurrentEpoch state := by
    intro same
    have := congrArg UInt64.toNat same
    rw [getPreviousEpoch_toNat] at this
    exact late (UInt64.le_iff_toNat_le.mpr (by simp [GENESIS_EPOCH]; omega))
  obtain ⟨active, -, flags, read, set⟩ := mem_getUnslashedParticipatingIndices counted index member
  have link := holds altair current index.toNat ⟨flags, ?_, set⟩
  · obtain ⟨vote, cast, linked⟩ := link
    exact ⟨active, vote, linked, cast⟩
  · cases current
    · simpa [recentParticipation, distinct] using read
    · simpa [recentParticipation] using read

/-- A passing test of justification for an epoch gives the stake bound of its link, with churn. -/
theorem linkWithChurn_of_test
    -- The active stake of the current epoch must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model; `votes` is a set of model votes.
    (block : Root → β) {votes : Set (Vote ValidatorIndex β)}
    -- The votes of the model must hold those of the data the state signs, with blocks for roots.
    (contains : ffgVotes block attested ⊆ votes)
    -- The epoch is the current one when `current` holds, and the previous one otherwise.
    {current : Bool}
    {attesting : List ValidatorIndex} {total balance threshold weight : Gwei} {root : Root}
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The target balance is the total balance of a list of attesters.
    (balanceOk : getTotalBalance state attesting = .ok balance)
    -- The threshold is twice `total`, with no overflow.
    (thresholdOk : mulChecked total 2 = .ok threshold)
    -- The weight is three times `balance`, with no overflow.
    (weightOk : mulChecked balance 3 = .ok weight)
    -- The test passes: the threshold is at most the weight.
    (passed : threshold ≤ weight)
    -- The block root that the state records for the first slot of that epoch is `root`.
    (rootOk : getBlockRoot state
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok root)
    -- Each attester must be active in that epoch.
    (counted : ∀ index ∈ attesting,
      index ∈ getActiveValidatorIndices state
          (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
        -- Each attester must also have cast a vote of `attested` for the link of that epoch.
        ∃ vote, LinkVote state current index.toNat vote ∧ vote ∈ attested) :
    -- For the link of that epoch, `votes` meet the supermajority stake bound, up to churn.
    LinkWithChurn state votes
      (if current then getCurrentEpoch state else getPreviousEpoch state)
      -- The link goes from the justified checkpoint that the state holds for that epoch.
      ((if current then state.currentJustifiedCheckpoint
        else state.previousJustifiedCheckpoint).toFfg block)
      -- The link goes to the checkpoint of that epoch and `root`.
      (Checkpoint.toFfg block
        { epoch := if current then getCurrentEpoch state else getPreviousEpoch state, root }) := by
  unfold LinkWithChurn
  refine stake_le_of_justificationTest totalOk balanceOk thresholdOk weightOk passed large
    fun index member => ?_
  obtain ⟨active, vote, link, signed⟩ := counted index (List.mem_toFinset.mp member)
  exact mem_signers_of_linkVote contains rootOk active link signed

/-- The counted attesters of each epoch whose test passes are voters of the link of that epoch. -/
private theorem linkWithChurn_of_weigh
    -- Three increments are less than twice the current active stake.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model; `votes` is a set of model votes.
    (block : Root → β) {votes : Set (Vote ValidatorIndex β)}
    -- The votes of the model that `attested` casts are in `votes`.
    (contains : ffgVotes block attested ⊆ votes)
    {total previousBalance currentBalance : Gwei} {previous current : List ValidatorIndex}
    -- The total active balance is `total`.
    (totalOk : getTotalActiveBalance state = .ok total)
    -- The total balance of the attesters `previous` is `previousBalance`.
    (previousOk : getTotalBalance state previous = .ok previousBalance)
    -- The total balance of the attesters `current` is `currentBalance`.
    (currentOk : getTotalBalance state current = .ok currentBalance)
    -- Each attester of an epoch, current if `recent` and else previous, is active then.
    (counted : ∀ (recent : Bool), ∀ index ∈ (if recent then current else previous),
      index ∈ getActiveValidatorIndices state
          (if recent then getCurrentEpoch state else getPreviousEpoch state) ∧
        -- Each such attester cast a vote of `attested` for the link of that epoch.
        ∃ vote, LinkVote state recent index.toNat vote ∧ vote ∈ attested)
    -- An epoch chosen by `recent`, two weights and a root.
    (recent : Bool) (threshold weight : Gwei) (root : Root)
    -- The threshold is twice `total`, with no overflow.
    (thresholdOk : mulChecked total 2 = .ok threshold)
    -- The weight is three times the target balance of the chosen epoch, with no overflow.
    (weightOk : mulChecked (if recent then currentBalance else previousBalance) 3 = .ok weight)
    -- The test passes.
    (passed : threshold ≤ weight)
    -- The block root of the chosen epoch is `root`.
    (rootOk : getBlockRoot state
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok root) :
    -- For the link of the chosen epoch, `votes` meet the supermajority stake bound, up to churn.
    LinkWithChurn state votes
      (if recent then getCurrentEpoch state else getPreviousEpoch state)
      -- The link goes from the justified checkpoint that the state holds for that epoch.
      ((if recent then state.currentJustifiedCheckpoint
        else state.previousJustifiedCheckpoint).toFfg block)
      -- The link goes to the checkpoint of that epoch and `root`.
      (Checkpoint.toFfg block
        { epoch := if recent then getCurrentEpoch state else getPreviousEpoch state, root }) := by
  have balanceOk : getTotalBalance state (if recent then current else previous) =
      .ok (if recent then currentBalance else previousBalance) := by
    cases recent
    · exact previousOk
    · exact currentOk
  exact linkWithChurn_of_test large block contains totalOk balanceOk thresholdOk weightOk passed
    rootOk (counted recent)

/-- Justification changes nothing, or weighs balances that bound the links of passing tests. -/
theorem processJustificationAndFinalization_weighed
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- The active stake of the current epoch must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model; `votes` is a set of model votes.
    (block : Root → β) {votes : Set (Vote ValidatorIndex β)}
    -- The votes of the model must hold those of the data the state signs, with blocks for roots.
    (contains : ffgVotes block attested ⊆ votes)
    -- Justification and finalization succeed on `state` with the state `after`.
    (computed : processJustificationAndFinalization state = .ok after) :
    -- In the first two epochs the step leaves the state as it is.
    (getCurrentEpoch state ≤ GENESIS_EPOCH + 1 ∧ after = state) ∨
      -- Otherwise the current epoch is past the first two, with a total and two target balances.
      GENESIS_EPOCH + 1 < getCurrentEpoch state ∧ ∃ total previousBalance currentBalance : Gwei,
        -- The total active balance is `total`.
        getTotalActiveBalance state = .ok total ∧
        -- The step weighs `total` and the two target balances, and returns `after`.
        weighJustificationAndFinalization state total previousBalance currentBalance = .ok after ∧
          -- Each recent epoch whose test passes then gives the stake bound of its link, with churn.
          ∀ (recent : Bool) (threshold weight : Gwei) (root : Root),
            -- The threshold is twice `total`, with no overflow.
            mulChecked total 2 = .ok threshold →
            -- The weight is three times the target balance of that epoch, with no overflow.
            mulChecked (if recent then currentBalance else previousBalance) 3 = .ok weight →
            -- The test passes: the threshold is at most the weight.
            threshold ≤ weight →
            -- The block root that the state records for the first slot of that epoch is `root`.
            getBlockRoot state
                (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok root →
              -- For the link of that epoch, `votes` meet the supermajority bound, up to churn.
              LinkWithChurn state votes
                (if recent then getCurrentEpoch state else getPreviousEpoch state)
                -- The source of the link is the justified checkpoint of the epoch.
                ((if recent then state.currentJustifiedCheckpoint
                  else state.previousJustifiedCheckpoint).toFfg block)
                -- Its target is the checkpoint of the epoch and `root`.
                (Checkpoint.toFfg block
                  { root
                    epoch :=
                      if recent then getCurrentEpoch state else getPreviousEpoch state }) := by
  rcases processJustificationAndFinalization_reads computed with early | ⟨late, previous, current,
    total, previousBalance, currentBalance, previousOk, currentOk, totalOk, previousBalanceOk,
    currentBalanceOk, weighed⟩
  · exact .inl early
  refine .inr ⟨late, total, previousBalance, currentBalance, totalOk, weighed,
    linkWithChurn_of_weigh large block contains totalOk previousBalanceOk currentBalanceOk
      fun recent index member => ?_⟩
  have counted : targetIndices state
      (if recent then getCurrentEpoch state else getPreviousEpoch state) =
        .ok (if recent then current else previous) := by
    cases recent
    · exact previousOk
    · exact currentOk
  rcases targetIndices_ok counted with ⟨altair, counted⟩ |
    ⟨before, pending, pendingOk, indicesOk⟩
  · -- From Altair the counted attesters hold the target flag of the epoch.
    exact TargetFlagsVoted.attester altair flagsVoted (UInt64.not_le.mpr late) recent counted
      member
  · -- Before Altair the counted attesters cast a pending attestation of the epoch.
    have early : JustifiedEarly state := fun first => absurd first (UInt64.not_le.mpr late)
    obtain ⟨active, data, link, signed⟩ := PendingVoted.attester before
      pendingVoted early recent pendingOk indicesOk member
    exact ⟨active, (index, data), link, signed⟩

/-- Justification gives the stake bound of a supermajority link of Casper FFG, with churn. -/
theorem processJustificationAndFinalization_linkWithChurn
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- The active stake of the current epoch must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- The map `block` sends each root to a block of the model; `votes` is a set of model votes.
    (block : Root → β) {votes : Set (Vote ValidatorIndex β)}
    -- The votes of the model must hold those of the data the state signs, with blocks for roots.
    (contains :
      -- The meaningful `attested` holds the votes of applied blocks, whose signature checks passed.
      ffgVotes block attested ⊆
        -- They lie in `votes`, read as signed, which assumes BLS checks and unforgeable aggregates.
        votes)
    -- Justification and finalization succeed on `state` with the state `after`.
    (computed : processJustificationAndFinalization state = .ok after) :
    -- Then the step keeps the current justified checkpoint.
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∨
      -- Or it replaces it by the checkpoint of the previous or current epoch, whose test passes.
      ∃ current : Bool,
        -- Its epoch is the current one if `current`, else the previous; the other gets no claim.
        after.currentJustifiedCheckpoint.epoch =
            (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
          -- Its root is the block root that the state records for the first slot of that epoch.
          getBlockRoot state after.currentJustifiedCheckpoint.epoch =
            .ok after.currentJustifiedCheckpoint.root ∧
          -- Twice the target stake is at most three times its voters' stake, plus a churn term.
          LinkWithChurn state votes
            -- The target set is the active set of that epoch, weighed in the state before the step.
            (if current then getCurrentEpoch state else getPreviousEpoch state)
            -- The source is the justified checkpoint of that epoch.
            ((if current then state.currentJustifiedCheckpoint
              else state.previousJustifiedCheckpoint).toFfg block)
            -- The target is the new checkpoint.
            (after.currentJustifiedCheckpoint.toFfg block) := by
  -- The step drops slashed attesters, so the attesters it counts are voters of the model.
  rcases processJustificationAndFinalization_weighed (votes := votes) flagsVoted pendingVoted
    large block contains computed with ⟨-, same⟩ | ⟨-, _, _, _, -, weighed, link⟩
  · exact .inl (same ▸ rfl)
  rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ | ⟨recent,
    threshold, weight, thresholdOk, weightOk, passed, epoch, rootOk⟩
  · exact .inl same
  refine .inr ⟨recent, epoch, rootOk, ?_⟩
  rw [epoch] at rootOk
  have checkpoint : after.currentJustifiedCheckpoint =
      ⟨if recent then getCurrentEpoch state else getPreviousEpoch state,
        after.currentJustifiedCheckpoint.root⟩ := by
    rw [← epoch]
  rw [checkpoint]
  exact link recent threshold weight _ thresholdOk weightOk passed rootOk

/-- The validators whose votes a state can count for a target.

Each is active in the epoch of the state or in the one before, and is not slashed. -/
def quorumVoters (state : BeaconState preset fork) : Finset ValidatorIndex :=
  {v ∈ (getActiveValidatorIndices state (getCurrentEpoch state) ++
      getActiveValidatorIndices state (getPreviousEpoch state)).toFinset |
    (state.validators.data[v.toNat]?.map (·.slashed)).getD true = false}

/-- The votes for the links of the two recent epochs have a target epoch at most the current one.

So every such vote lies in the set of votes whose target epoch is at most the current epoch. -/
theorem TargetFlagsVoted.earlier {votes : Set (ValidatorIndex × AttestationData)}
    {state : BeaconState preset fork}
    (flags : TargetFlagsVoted votes state) (pending : PendingVoted votes state) :
    TargetFlagsVoted {vote | vote.2.target.epoch ≤ getCurrentEpoch state} state ∧
      PendingVoted {vote | vote.2.target.epoch ≤ getCurrentEpoch state} state := by
  -- The current and the previous epoch are both at most the current one.
  have recent : ∀ current : Bool,
      (if current then getCurrentEpoch state else getPreviousEpoch state) ≤
        getCurrentEpoch state := fun current => by
    cases current
    · exact getPreviousEpoch_le state
    · exact UInt64.le_refl _
  refine ⟨fun altair current position flagged => ?_, fun before current attestation member => ?_⟩
  -- A target flag comes from a vote for the link of the current or the previous epoch.
  · -- The vote behind a flag has the target epoch of the flag.
    obtain ⟨vote, -, link⟩ := flags altair current position flagged
    exact ⟨vote, show _ ≤ _ from link.2.1 ▸ recent current, link⟩
  -- A pending attestation is a vote for the link of the epoch of its list.
  · -- Each vote of a pending attestation holds its data, whose target epoch is that of its list.
    obtain ⟨epoch, slot, source, -⟩ := pending before current attestation member
    exact ⟨epoch, slot, source, fun _ _ _ _ => show _ ≤ _ from epoch ▸ recent current⟩

/-- Each attester that justification counts for a recent epoch is a quorum voter with a vote. -/
private theorem counted_quorumVoter {attested : Set (ValidatorIndex × AttestationData)}
    {state : BeaconState preset fork}
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- Justification must run, so the current epoch must be past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch state)
    -- The epoch is the current one when `current` holds, and the previous one otherwise.
    (current : Bool)
    {indices : List ValidatorIndex}
    -- The attesters that justification counts for the target of that epoch are `indices`.
    (counted : targetIndices state
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok indices)
    {index : ValidatorIndex}
    -- The validator `index` is one of those attesters.
    (member : index ∈ indices) :
    -- It is a quorum voter: active in the current or the previous epoch, and not slashed.
    index ∈ quorumVoters state ∧
      -- It cast a vote of `attested` for the link of that epoch.
      ∃ vote ∈ attested, LinkVote state current index.toNat vote := by
  -- An active validator of a recent epoch that is not slashed is a quorum voter.
  have voter : index ∈ getActiveValidatorIndices state
        (if current then getCurrentEpoch state else getPreviousEpoch state) →
      (∃ validator, getValidator state index = .ok validator ∧ validator.slashed = false) →
      index ∈ quorumVoters state := by
    rintro active ⟨validator, found, unslashed⟩
    rw [getValidator_eq_ok_iff] at found
    simp only [quorumVoters, Finset.mem_filter, List.mem_toFinset, List.mem_append, found,
      Option.map_some, Option.getD_some, unslashed, and_true]
    cases current
    · exact .inr active
    · exact .inl active
  -- From Altair the target flags give the vote, and before Altair the pending attestations do.
  rcases targetIndices_ok counted with ⟨altair, counted⟩ |
    ⟨before, pending, pendingOk, indicesOk⟩
  · -- From Altair the counted attesters are unslashed and hold the target flag of the epoch.
    obtain ⟨active, unslashed, -⟩ := mem_getUnslashedParticipatingIndices counted index member
    obtain ⟨-, vote, link, cast⟩ := TargetFlagsVoted.attester altair flagsVoted
      (UInt64.not_le.mpr late) current counted member
    exact ⟨voter active unslashed, vote, cast, link⟩
  · -- Before Altair the counted attesters cast a pending attestation of the epoch.
    have early : JustifiedEarly state := fun first => absurd first (UInt64.not_le.mpr late)
    obtain ⟨active, data, link, cast⟩ := PendingVoted.attester before
      pendingVoted early current pendingOk indicesOk member
    -- The filter of unslashed attesters kept the attester, so its validator is not slashed.
    simp only [getUnslashedAttestingIndices, bind_ok_iff, unslashedAmong] at indicesOk
    obtain ⟨_, _, filtered⟩ := indicesOk
    have passes := passes_of_mem_filterM_ok filtered member
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at passes
    obtain ⟨validator, found, fresh⟩ := passes
    exact ⟨voter active ⟨validator, found, by simpa using fresh⟩, (index, data), cast, link⟩

/-- When justification moves the current justified checkpoint, a voter with `p` voted for it. -/
theorem processJustificationAndFinalization_exists_voter
    {attested : Set (ValidatorIndex × AttestationData)} {state after : BeaconState preset fork}
    -- A decidable property `p` of validators is given.
    (p : ValidatorIndex → Prop) [DecidablePred p]
    -- From Altair each target flag must come from a vote of `attested` for the link of its epoch.
    (flagsVoted : TargetFlagsVoted attested state)
    -- Before Altair each recent pending attestation must be a vote of `attested` for its link.
    (pendingVoted : PendingVoted attested state)
    -- The active stake of the current epoch must be more than one and a half increments.
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)
    -- Three times the stake of the quorum voters without `p` is below twice the total.
    (few : ∀ total, getTotalActiveBalance state = .ok total →
      3 * stake (fun index => balanceAt state index.toNat) {v ∈ quorumVoters state | ¬p v} <
        2 * total.toNat)
    -- Justification and finalization succeed on `state` with the state `after`.
    (computed : processJustificationAndFinalization state = .ok after)
    -- The step moves the current justified checkpoint.
    (changed : after.currentJustifiedCheckpoint ≠ state.currentJustifiedCheckpoint) :
    -- For some recent epoch, per Gasper §4.4 (https://arxiv.org/abs/2003.03052v3), the rest holds.
    ∃ current : Bool,
      -- As in a supermajority link (Definition 4.5), some vote of `attested` has a voter with `p`.
      ∃ vote ∈ attested, p vote.1 ∧
      -- It is a vote for the link of the current epoch if `current`, else of the previous one.
      LinkVote state current vote.1.toNat vote ∧
      -- The target of that vote is the new checkpoint.
      vote.2.target = after.currentJustifiedCheckpoint := by
  -- In the first two epochs the step changes nothing, so justification ran.
  rcases processJustificationAndFinalization_reads computed with ⟨-, same⟩ | ⟨late, previous,
    current, total, previousBalance, currentBalance, previousOk, currentOk, totalOk,
    previousBalanceOk, currentBalanceOk, weighed⟩
  · exact absurd (same ▸ rfl) changed
  -- The step justifies the checkpoint of the current or previous epoch only when its test passes.
  --
  -- That is the justification rule of the epoch step.
  --
  -- The checkpoint moved, so the test of a recent epoch passed, and the checkpoint is its own.
  rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ | ⟨recent,
    threshold, weight, thresholdOk, weightOk, passed, epoch, rootOk⟩
  · exact absurd same changed
  have counted : targetIndices state
      (if recent then getCurrentEpoch state else getPreviousEpoch state) =
        .ok (if recent then current else previous) := by
    cases recent
    · exact previousOk
    · exact currentOk
  have balanceOk : getTotalBalance state (if recent then current else previous) =
      .ok (if recent then currentBalance else previousBalance) := by
    cases recent
    · exact previousBalanceOk
    · exact currentBalanceOk
  -- The test asks twice the total active balance to be at most three times the target balance.
  --
  -- The target balance counts unslashed attesters that are active in that epoch.
  --
  -- So they are quorum voters.
  by_cases found : ∃ index ∈ (if recent then current else previous), p index
  · obtain ⟨index, member, holds⟩ := found
    obtain ⟨-, vote, cast, link⟩ :=
      counted_quorumVoter flagsVoted pendingVoted late recent counted member
    -- One of them has the property, and it cast a vote of the set for the link of the epoch.
    --
    -- The vote is cast by the attester itself.
    have voter : vote.1 = index := UInt64.toNat_inj.mp link.1
    refine ⟨recent, vote, cast, voter ▸ holds, voter ▸ link, ?_⟩
    -- The target has the epoch of the new checkpoint, and the root the state records for it.
    --
    -- Its epoch is that epoch.
    --
    -- Its root is the block root that the state records for that epoch.
    obtain ⟨-, targetEpoch, -, targetRoot⟩ := link
    have sameEpoch : vote.2.target.epoch = after.currentJustifiedCheckpoint.epoch :=
      targetEpoch.trans epoch.symm
    rw [sameEpoch, rootOk, Except.ok.injEq] at targetRoot
    -- Two checkpoints with the same epoch and the same root are equal.
    cases target : vote.2.target
    cases checkpoint : after.currentJustifiedCheckpoint
    rw [target] at sameEpoch targetRoot
    rw [checkpoint] at sameEpoch targetRoot
    simp only at sameEpoch targetRoot
    rw [sameEpoch, targetRoot]
  -- If none of them had the property, the test would fail by the bound on the voters without it.
  · -- Otherwise every counted attester is a quorum voter without the property.
    exfalso
    have subset : (if recent then current else previous).toFinset ⊆
        {v ∈ quorumVoters state | ¬p v} := fun index member => by
      have listed := List.mem_toFinset.mp member
      exact Finset.mem_filter.mpr
        ⟨(counted_quorumVoter flagsVoted pendingVoted late recent counted listed).1,
          fun holds => found ⟨index, listed, holds⟩⟩
    -- Above one and a half increments, the passing test bounds the active stake without floors.
    have test := (justificationTest_iff_stake (getTotalActiveBalance_ok totalOk) balanceOk
      thresholdOk weightOk large).mp passed
    have attesters := stake_mono (w := fun index => balanceAt state index.toNat) subset
    -- The total is the active stake, since that is above one increment.
    obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
    have bound := few total totalOk
    rw [totalEq] at bound
    omega

end EthLib.Consensus
