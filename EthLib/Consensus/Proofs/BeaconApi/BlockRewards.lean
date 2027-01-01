module

public import EthLib.Consensus.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Transition.StateTransition
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: distinct slashing credits of block rewards

Block rewards credit each slashed validator at most once from the registry entering operations.

Proposer slashings sum over their set; attester slashings sum over remaining validators.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state middle after : BeaconState preset fork} {seen more : Finset ValidatorIndex}

/-- The whistleblower reward left for one validator at the current epoch of the state. -/
def slashingCredit (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  let eligible := (getValidator state index).toOption.filter
    (isSlashableValidator · (getCurrentEpoch state))
  (eligible.map (·.effectiveBalance.toNat)).getD 0 /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- Only the named validators lose their remaining slashing credit. -/
private def Spent (state after : BeaconState preset fork) (seen : Finset ValidatorIndex) : Prop :=
  ∀ index, slashingCredit after index = if index ∉ seen then slashingCredit state index else 0

/-- Composing two credit-spending steps spends the union of their validator sets. -/
private theorem Spent.trans (first : Spent state middle seen) (next : Spent middle after more) :
    Spent state after (seen ∪ more) := by
  intro index
  rw [next index, first index]
  by_cases old : index ∈ seen <;> simp [old]

/-- Remaining credits on a set equal the original credits outside the already-spent set. -/
private theorem Spent.remaining (paid : Spent state after seen) (more : Finset ValidatorIndex) :
    more.sum (slashingCredit after) = (more \ seen).sum (slashingCredit state) := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun index _ => paid index

/-- The union sum splits into the spent set plus the remaining credits on the next set. -/
private theorem Spent.sum (paid : Spent state after seen) (more : Finset ValidatorIndex) :
    (seen ∪ more).sum (slashingCredit state) =
      seen.sum (slashingCredit state) + more.sum (slashingCredit after) := by
  rw [paid.remaining, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

/-- Slashing one validator exhausts only that validator's credit. -/
private theorem spent_slash {index : ValidatorIndex}
    (slashed : slashValidator config state index = .ok after) : Spent state after {index} := by
  intro other
  by_cases same : other = index
  · subst other
    have flag := (slashValidator_slashedFlag slashed).1
    cases read : getValidator after index <;> simp [slashedFlag, read, Except.map] at flag
    simp [slashingCredit, read, Except.toOption, Option.filter_some, isSlashableValidator, flag]
  · simp [slashingCredit, same, getValidator_slashValidator_of_ne slashed same, getCurrentEpoch,
      (payloadInputs_slashValidator slashed).slot]

/-- Splitting a 64-bit sum into two additions succeeds exactly when the total equals the sum. -/
private theorem split_sum (earned total : Gwei) (first rest : Nat) :
    (∃ part : Gwei, part.toNat = earned.toNat + first ∧ total.toNat = part.toNat + rest) ↔
      total.toNat = earned.toNat + (first + rest) := by
  constructor
  · rintro ⟨part, value, final⟩
    rw [final, value, Nat.add_assoc]
  · intro final
    have fits := total.toNat_lt
    obtain ⟨part, value⟩ := Uint64.exists_toNat_eq (n := earned.toNat + first) (by omega)
    exact ⟨part, value, by omega⟩

/-- The index fold reads the original records while the slashing steps update the registry. -/
private theorem index_fold {origin : BeaconState preset fork} {indices : List ValidatorIndex}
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
    Spent state after indices.toFinset ∧ ∀ earned total : Gwei,
      indices.foldlM (attesterSlashingIndexReward origin) earned = .ok total ↔
        total.toNat = earned.toNat + indices.toFinset.sum (slashingCredit state) := by
  induction indices generalizing state flag with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at steps
    rw [steps.1]
    simp [Spent, pure, Except.pure, UInt64.toNat_inj, eq_comm]
  | cons index rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at steps
    obtain ⟨⟨next, newFlag⟩, step, tail⟩ := steps
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨run, cases⟩ := slashIfSlashable_cases step
    have read := (same index List.mem_cons_self).trans run.validatorOk
    have move : Spent state next {index} ∧ getCurrentEpoch state = getCurrentEpoch next ∧
        (∀ i, i ≠ index → getValidator next i = getValidator state i) ∧
        ∀ earned total : Gwei, attesterSlashingIndexReward origin earned index = .ok total ↔
          total.toNat = earned.toNat + slashingCredit state index := by
      rcases cases with ⟨eligible, slash, -⟩ | ⟨skip, rfl, -⟩
      · obtain ⟨details, -⟩ := slashValidator_ok slash
        have slot := (payloadInputs_slashValidator slash).slot
        refine ⟨spent_slash slash, by simp only [getCurrentEpoch, slot],
          fun _ => getValidator_slashValidator_of_ne slash, fun earned total => ?_⟩
        simp [attesterSlashingIndexReward_eq_ok_iff, read, epoch, eligible,
          whistleblowerReward_eq_ok_iff, details.rewardQuotient, slashingCredit, run.validatorOk,
          Except.toOption, Option.filter_some, UInt64.toNat_div]
        have fits := total.toNat_lt
        omega
      · refine ⟨?_, rfl, fun _ _ => rfl, fun earned total => ?_⟩
        · intro other
          by_cases equal : other = index <;> simp [equal, slashingCredit, run.validatorOk, skip,
            Except.toOption, Option.filter_some]
        · simp [attesterSlashingIndexReward_eq_ok_iff, read, epoch, skip, slashingCredit,
            run.validatorOk, Except.toOption, Option.filter_some, UInt64.toNat_inj]
    obtain ⟨spent, kept, others, one⟩ := move
    obtain ⟨later, sum⟩ := ih nodup (fun i member => by
      rw [others i (fun equal => absent (equal ▸ member))]
      exact same i (List.mem_cons_of_mem _ member)) (epoch.trans kept) tail
    rw [List.toFinset_cons, ← Finset.singleton_union]
    refine ⟨spent.trans later, fun earned total => ?_⟩
    simp only [List.foldlM_cons, bind_ok_iff, one, sum, split_sum, spent.sum, Finset.sum_singleton]

/-- A transition exhausts the named credits and adds exactly their sum to the reward. -/
private def Accounts (state after : BeaconState preset fork) (seen : Finset ValidatorIndex)
    (run : Prop) (paid : Gwei → Gwei → Prop) : Prop :=
  (run → Spent state after seen) ∧ ∀ earned total, paid earned total ↔
    run ∧ total.toNat = earned.toNat + seen.sum (slashingCredit state)

/-- One proposer slashing exhausts its proposer index and credits its whistleblower reward. -/
private theorem proposer_accounts (slashing : ProposerSlashing)
    (state after : BeaconState preset fork) :
    Accounts state after [slashing.signedHeader1.message.proposerIndex].toFinset
      (processProposerSlashing config checks state slashing = .ok after)
      (fun earned total => proposerSlashingReward config checks (state, earned) slashing =
        .ok (after, total)) := by
  by_cases done : processProposerSlashing config checks state slashing = .ok after
  · obtain ⟨run, rfl⟩ := processProposerSlashing_steps done
    refine ⟨fun _ => spent_slash run.nextOk, fun earned total => ?_⟩
    obtain ⟨details, -⟩ := slashValidator_ok run.nextOk
    simp [proposerSlashingReward_eq_ok_iff, done, run.proposerOk, run.slashable, slashingCredit,
      Except.toOption, Option.filter_some, whistleblowerReward_eq_ok_iff, details.rewardQuotient,
      UInt64.toNat_div]
    have fits := total.toNat_lt
    omega
  · simp [Accounts, proposerSlashingReward_eq_ok_iff, done]

/-- One attester slashing exhausts its common indices and credits their remaining rewards. -/
private theorem attester_accounts (slashing : AttesterSlashing preset fork)
    (state after : BeaconState preset fork) :
    Accounts state after (slashingIndices slashing).toFinset
      (processAttesterSlashing config checks state slashing = .ok after)
      (fun earned total => attesterSlashingReward config checks (state, earned) slashing =
        .ok (after, total)) := by
  by_cases done : processAttesterSlashing config checks state slashing = .ok after
  · obtain ⟨spent, sum⟩ := index_fold (slashingIndices_nodup slashing) (fun _ _ => rfl) rfl
      (foldlM_slashIfSlashable_of_processAttesterSlashing done)
    exact ⟨fun _ => spent, fun _ _ => attesterSlashingReward_eq_ok_iff.trans
      (and_congr_right fun _ => sum _ _)⟩
  · simp [Accounts, attesterSlashingReward_eq_ok_iff, done]

/-- Each operation pays only the part of its set that earlier operations have not spent. -/
private theorem account_fold {α : Type} (names : α → List ValidatorIndex)
    -- One operation, with and without reward accounting.
    (step : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (pay : BeaconState preset fork × Gwei → α →
      Except TransitionError (BeaconState preset fork × Gwei))
    -- Each step accounts for its own set.
    (one : ∀ op start stop, Accounts start stop (names op).toFinset (step start op = .ok stop)
      (fun a b => pay (start, a) op = .ok (stop, b))) (ops : List α)
    (state after : BeaconState preset fork) :
    -- The whole list accounts for the union of the sets.
    Accounts state after (ops.flatMap names).toFinset (ops.foldlM step state = .ok after)
      (fun a b => ops.foldlM pay (state, a) = .ok (after, b)) := by
  induction ops generalizing state with
  | nil =>
    simp [Accounts, pure, Except.pure, UInt64.toNat_inj, eq_comm]
    rintro rfl
    simp [Spent]
  | cons op rest ih =>
    simp only [Accounts, List.foldlM_cons, bind_ok_iff, Prod.exists, List.flatMap_cons,
      List.toFinset_append]
    constructor
    · rintro ⟨mid, done, later⟩
      exact ((one op state mid).1 done).trans ((ih mid).1 later)
    intro earned total
    constructor
    · rintro ⟨mid, part, head, tail⟩
      obtain ⟨done, value⟩ := ((one op state mid).2 _ _).mp head
      obtain ⟨later, final⟩ := ((ih mid).2 _ _).mp tail
      refine ⟨⟨mid, done, later⟩, ?_⟩
      rw [((one op state mid).1 done).sum, final, value, Nat.add_assoc]
    · rintro ⟨⟨mid, done, later⟩, final⟩
      rw [((one op state mid).1 done).sum, ← split_sum] at final
      obtain ⟨part, value, sum⟩ := final
      exact ⟨mid, part, ((one op state mid).2 _ _).mpr ⟨done, value⟩,
        ((ih mid).2 _ _).mpr ⟨later, sum⟩⟩

/-- Checked 64-bit addition succeeds with a word exactly when its value is the sum. -/
private theorem addChecked_eq_ok_iff_toNat (left right total : Gwei) :
    Uint64.addChecked left right = .ok total ↔ total.toNat = left.toNat + right.toNat := by
  rw [Uint64.addChecked_ok_iff]
  exact and_iff_right_of_imp fun eq => eq ▸ total.toNat_lt

/-- Adding the four reward parts in sequence succeeds exactly when the total equals their sum. -/
private theorem total_sum (rise sync proposers attesters total : Gwei) :
    (∃ first, Uint64.addChecked rise sync = .ok first ∧
      ∃ second, Uint64.addChecked first proposers = .ok second ∧
        Uint64.addChecked second attesters = .ok total) ↔
      total.toNat = rise.toNat + sync.toNat + proposers.toNat + attesters.toNat := by
  simp only [addChecked_eq_ok_iff_toNat, split_sum, Nat.add_assoc]

/-- The sync-aggregate reward branch computes the product from Altair onward and zero before. -/
private theorem sync_part {start : BeaconState preset fork} {block : BeaconBlock preset fork}
    {parent : Slot} {rewards : BlockRewards} {finish : Gwei → Except TransitionError BlockRewards} :
    -- Only forks from Altair onward read the state after all operations.
    (if altair : .altair ≤ fork then do
        let operated ← processOperations config checks start block.body parent
        let share ← syncProposerReward (← syncParticipantReward operated)
        let signed := (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray.countP id
        let sync ← liftAccessor (liftArith (Uint64.mulChecked share signed.toUInt64))
        finish sync
      else pure (0 : Gwei) >>= finish) = .ok rewards ↔
      -- The rest of the computation receives the exact product or zero.
      ∃ sync : Gwei, (if altair : .altair ≤ fork then
        ∃ operated reward share,
          processOperations config checks start block.body parent = .ok operated ∧
          syncParticipantReward operated = .ok reward ∧ syncProposerReward reward = .ok share ∧
          sync.toNat = share.toNat *
            (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray.countP id
      else sync = 0) ∧ finish sync = .ok rewards := by
  by_cases altair : .altair ≤ fork
  · have small := Array.countP_le_size (p := id)
      (xs := (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray)
    rw [Vector.size_toArray] at small
    have fits := Nat.lt_of_le_of_lt small preset.SYNC_COMMITTEE_SIZE.toNat_lt
    simp only [altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, Uint64.mulChecked_ok_iff, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt fits]
    constructor
    · rintro ⟨operated, done, reward, paid, share, got, sync, ⟨-, value⟩, rest⟩
      exact ⟨sync, ⟨operated, reward, share, done, paid, got, value⟩, rest⟩
    · rintro ⟨sync, ⟨operated, reward, share, done, paid, got, value⟩, rest⟩
      exact ⟨operated, done, reward, paid, share, got, sync, ⟨value ▸ sync.toNat_lt, value⟩, rest⟩
  · simp [altair]

/-- Block rewards succeed exactly when each stage does, crediting each slashed validator once. -/
theorem blockRewards_eq_ok_iff {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {rewards : BlockRewards} :
    -- The API returns these rewards exactly under the following conditions.
    blockRewards config checks engine state block = .ok rewards ↔
      ∃ start afterProposers afterSlashings attested,
        -- Both slashing rewards use the registry that enters the operations.
        stateBeforeOperations config checks engine state block = .ok start ∧
        -- The proposer index matches the block proposer.
        rewards.proposerIndex = block.proposerIndex ∧
        -- The proposer slashing part sums credits over the proposer-slashing validator set.
        rewards.proposerSlashings.toNat =
          (∑ index ∈ (block.body.proposerSlashings.data.toList.map
            (·.signedHeader1.message.proposerIndex)).toFinset, slashingCredit start index) ∧
        -- The attester slashing part sums credits over attester-slashing indices outside that set.
        rewards.attesterSlashings.toNat =
          (∑ index ∈ (block.body.attesterSlashings.data.toList.flatMap slashingIndices).toFinset \
            (block.body.proposerSlashings.data.toList.map
              (·.signedHeader1.message.proposerIndex)).toFinset, slashingCredit start index) ∧
        -- The union counts every slashed validator's credit once in the total.
        rewards.total.toNat = rewards.attestations.toNat + rewards.syncAggregate.toNat +
          ∑ index ∈ (block.body.proposerSlashings.data.toList.map
            (·.signedHeader1.message.proposerIndex)).toFinset ∪
            (block.body.attesterSlashings.data.toList.flatMap slashingIndices).toFinset,
              slashingCredit start index ∧
        -- Both ordinary slashing transitions succeed in block order.
        block.body.proposerSlashings.data.toList.foldlM
          (processProposerSlashing config checks) start = .ok afterProposers ∧
        block.body.attesterSlashings.data.toList.foldlM
          (processAttesterSlashing config checks) afterProposers = .ok afterSlashings ∧
        -- The balance rise across the attestations gives their part.
        block.body.attestations.data.toList.foldlM
          (processAttestation config checks · state.latestBlockHeader.slot ·) afterSlashings =
            .ok attested ∧
        balanceRise block.proposerIndex afterSlashings attested = .ok rewards.attestations ∧
        -- The sync share after operations counts once per set bit from Altair onward.
        (if altair : .altair ≤ fork then
          ∃ operated reward share,
            processOperations config checks start block.body state.latestBlockHeader.slot =
              .ok operated ∧
            syncParticipantReward operated = .ok reward ∧
            syncProposerReward reward = .ok share ∧
            rewards.syncAggregate.toNat = share.toNat *
              (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray.countP id
         else rewards.syncAggregate = 0) := by
  have proposerFold := account_fold (preset := preset) (fork := fork)
    (pure ∘ fun op : ProposerSlashing =>
    op.signedHeader1.message.proposerIndex) (processProposerSlashing config checks)
    (proposerSlashingReward config checks) proposer_accounts
    block.body.proposerSlashings.data.toList
  have attesterFold := account_fold slashingIndices (processAttesterSlashing config checks)
    (attesterSlashingReward config checks) attester_accounts
    block.body.attesterSlashings.data.toList
  simp only [List.flatMap_pure_eq_map] at proposerFold
  simp only [blockRewards, ← Array.foldlM_toList, bind_ok_iff, Prod.exists, sync_part]
  simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, total_sum, pure,
    Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨start, ready, slashed, proposerPart, paid, caught, attesterPart, counted, attested,
      votes, sync, signed, rise, gained, total, sum, rfl⟩
    obtain ⟨first, pSum⟩ := ((proposerFold start slashed).2 0 proposerPart).mp paid
    obtain ⟨second, aSum⟩ := ((attesterFold slashed caught).2 0 attesterPart).mp counted
    simp only [UInt64.toNat_zero, Nat.zero_add] at pSum aSum
    have spent := (proposerFold start slashed).1 first
    refine ⟨start, slashed, caught, attested, ready, rfl, pSum, aSum.trans (spent.remaining _), ?_,
      first, second, votes, gained, signed⟩
    rw [spent.sum, sum, pSum, aSum, Nat.add_assoc]
  · rintro ⟨start, slashed, caught, attested, ready, index, pSum, aSum, sum, first, second,
      votes, gained, signed⟩
    have spent := (proposerFold start slashed).1 first
    rw [← spent.remaining] at aSum
    rw [spent.sum, ← pSum, ← aSum, ← Nat.add_assoc] at sum
    refine ⟨start, ready, slashed, rewards.proposerSlashings, ?_, caught,
      rewards.attesterSlashings, ?_, attested, votes, rewards.syncAggregate, signed,
      rewards.attestations, gained, rewards.total, sum, ?_⟩
    · exact ((proposerFold start slashed).2 _ _).mpr ⟨first, by simpa using pSum⟩
    · exact ((attesterFold slashed caught).2 _ _).mpr ⟨second, by simpa using aSum⟩
    · rw [← index]

end EthLib.Consensus.BeaconApi
