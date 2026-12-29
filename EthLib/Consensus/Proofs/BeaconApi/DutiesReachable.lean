module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: a proposer answer on a state that a chain reaches

From Fulu a proposer answer reads the lookahead only for a served epoch.

Along a chain from a state before Fulu, or with assigned proposers, each entry names a validator.

Looking it up in the registry then cannot fail.

So, under the two bounds on slots, such an answer fails only with code 400.

Along a run from Altair, sync duties fetched for the current or next period stay unchanged.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Fulu, a proposer answer on a state reached along a chain fails only with code 400. -/
theorem dutiesResponse_proposer_error_code_of_chainSteps {first last : ForkedBeaconState preset}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {error : ErrorMessage}
    -- The first state is before Fulu or has each lookahead proposer assigned.
    (held : AssignedProposers first.state)
    -- A chain of steps leads from the first state to the last.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- From Fulu the answers read the proposers of a served epoch from the lookahead.
    (fulu : .fusaka ≤ last.fork)
    -- One of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the requested epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the last state plus the length of the buffer of roots is at most `2^64`.
    (room : last.state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The proposer answer at the epoch, on the last state, fails with `error`.
    (failed : dutiesResponse config last.state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  refine dutiesResponse_proposer_error_code fulu version slotsFit room
    (fun proposer member => ?_) failed
  -- Each proposer of the last lookahead is assigned, so its index is inside the registry.
  obtain ⟨_, found, -⟩ :=
    assignedProposers_of_chainSteps held steps fulu proposer (by simpa using member)
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- From Fulu, a proposer answer on a state that a run reaches fails only with code 400. -/
theorem dutiesResponse_proposer_error_code_of_run {g x : ForkedBeaconState preset}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {error : ErrorMessage}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the state `x`.
    (run : Run config checks g x)
    -- From Fulu the answers read the proposers of a served epoch from the lookahead.
    (fulu : .fusaka ≤ x.fork)
    -- One of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the requested epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : x.state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The proposer answer at the epoch, on the state `x`, fails with `error`.
    (failed : dutiesResponse config x.state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 :=
  dutiesResponse_proposer_error_code_of_chainSteps
    -- Genesis is before Fulu, so it has no lookahead.
    (AssignedProposers.of_lt_fusaka (Nat.lt_of_lt_of_le genesis.before (by decide)))
    run.chainSteps fulu version slotsFit room failed

/-- The period of an epoch, counted in epochs per sync committee period. -/
private theorem period_toNat (period : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    (epoch : Epoch) :
    (computeSyncCommitteePeriod preset epoch).toNat =
      epoch.toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
  have positive : 1 ≤ preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    Nat.one_le_iff_ne_zero.mpr (fun zero =>
      period (UInt64.toNat_inj.mp (by rw [zero]; rfl)))
  rw [computeSyncCommitteePeriod, UInt64.toNat_div, Nat.max_eq_right positive]

/-- One sync duty depends only on the validator key and the committee keys in order. -/
private theorem syncDuty_eq_of_keys {fork post : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    {committee other : SyncCommittee preset} {index : ValidatorIndex}
    {validator current : Validator}
    -- The validator is present in the first state.
    (found : getValidator state index = .ok validator)
    -- The validator is present in the second state.
    (kept : getValidator after index = .ok current)
    -- Both entries carry the same public key.
    (sameKey : current.pubkey = validator.pubkey)
    -- Both sync committees hold the same keys in order.
    (sameCommittee : other.pubkeys.toList = committee.pubkeys.toList) :
    -- Both states compute the same sync duty for the validator.
    syncDuty after other index = syncDuty state committee index := by
  have seats : syncSeats other validator.pubkey = syncSeats committee validator.pubkey := by
    simp only [syncSeats, sameCommittee]
  simp only [syncDuty, requestedValidator, kept, found, Except.mapError, bind, Except.bind,
    sameKey, seats]

/-- The committee a state holds for an epoch of its own sync committee period. -/
private theorem syncCommitteeOf_current {state : BeaconState preset fork}
    (altair : .altair ≤ fork) {epoch : Epoch}
    (same : computeSyncCommitteePeriod preset epoch =
      computeSyncCommitteePeriod preset (getCurrentEpoch state)) :
    syncCommitteeOf state altair epoch = .ok (state.currentSyncCommittee altair).value := by
  simp [syncCommitteeOf, syncCommitteeOfPeriod, same]

/-- The committee a state holds for an epoch of the next sync committee period. -/
private theorem syncCommitteeOf_next {state : BeaconState preset fork}
    (altair : .altair ≤ fork) {epoch : Epoch}
    (next : (computeSyncCommitteePeriod preset epoch).toNat =
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1) :
    syncCommitteeOf state altair epoch = .ok (state.nextSyncCommittee altair).value := by
  have apart : computeSyncCommitteePeriod preset epoch ≠
      computeSyncCommitteePeriod preset (getCurrentEpoch state) := by
    intro equal
    rw [equal] at next
    omega
  simp [syncCommitteeOf, syncCommitteeOfPeriod, apart, next]

/-- Sync duties fetched for the current or next period stay the same along any run.

The result holds across fork upgrades from Altair, within the period or across the boundary. -/
theorem syncDuties_eq_of_run {x y : ForkedBeaconState preset}
    -- A run of slot and block steps from `x` to `y`.
    (run : Run config checks x y)
    -- The starting state is at Altair or later.
    (altair : .altair ≤ x.fork)
    -- The sync committee period length is non-zero.
    (period : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    {epoch : Epoch} {indices : List ValidatorIndex}
    -- Every requested index is registered in the starting state.
    (registered : ∀ index ∈ indices, ∃ validator, getValidator x.state index = .ok validator)
    -- The epoch is in the current or next period of `x`, and `y` stays in or enters that period.
    (window :
      (computeSyncCommitteePeriod preset epoch =
          computeSyncCommitteePeriod preset (getCurrentEpoch x.state) ∧
        computeSyncCommitteePeriod preset (getCurrentEpoch y.state) =
          computeSyncCommitteePeriod preset (getCurrentEpoch x.state)) ∨
      ((computeSyncCommitteePeriod preset epoch).toNat =
          (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat + 1 ∧
        (computeSyncCommitteePeriod preset (getCurrentEpoch y.state) =
            computeSyncCommitteePeriod preset (getCurrentEpoch x.state) ∨
          (computeSyncCommitteePeriod preset (getCurrentEpoch y.state)).toNat =
            (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat + 1))) :
    -- Both states return the same sync duties answer.
    syncDuties y.state (Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)) epoch indices =
      syncDuties x.state altair epoch indices := by
  have altairY : .altair ≤ y.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)
  have keys : validatorKeys x.state <+: validatorKeys y.state :=
    (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps).1
  obtain ⟨committeeX, committeeY, foundX, foundY, sameCommittee⟩ :
      ∃ committeeX committeeY,
        syncCommitteeOf x.state altair epoch = .ok committeeX ∧
        syncCommitteeOf y.state altairY epoch = .ok committeeY ∧
        committeeY.pubkeys.toList = committeeX.pubkeys.toList := by
    rcases window with ⟨epochSame, stateSame⟩ | ⟨epochNext, stateSame | stateNext⟩
    · refine ⟨_, _, syncCommitteeOf_current altair epochSame,
        syncCommitteeOf_current altairY (by rw [stateSame, epochSame]), ?_⟩
      apply Run.currentSyncCommittee_eq_of_same_period run _ altairY altair
      rw [← period_toNat period, ← period_toNat period, stateSame]
    · refine ⟨_, _, syncCommitteeOf_next altair epochNext,
        syncCommitteeOf_next altairY (by rw [stateSame, epochNext]), ?_⟩
      apply Run.nextSyncCommittee_eq_of_same_period run _ altairY altair
      rw [← period_toNat period, ← period_toNat period, stateSame]
    · refine ⟨_, _, syncCommitteeOf_next altair epochNext,
        syncCommitteeOf_current altairY (UInt64.toNat_inj.mp (by rw [epochNext, stateNext])), ?_⟩
      apply Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period run period _ altairY altair
      rw [← period_toNat period, ← period_toNat period, stateNext]
  have duties : ∀ index ∈ indices,
      syncDuty y.state committeeY index = syncDuty x.state committeeX index := by
    intro index member
    obtain ⟨validator, found⟩ := registered index member
    have listed : x.state.validators.data[index.toNat]? = some validator := by
      unfold getValidator at found
      split at found <;> simp_all
    obtain ⟨current, keptListed, sameKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix keys listed
    have kept : getValidator y.state index = .ok current := by
      simp [getValidator, keptListed]
    exact syncDuty_eq_of_keys found kept sameKey sameCommittee
  unfold syncDuties
  by_cases empty : indices.isEmpty
  · simp [empty, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp only [empty, Bool.false_eq_true, ↓reduceIte, foundX, foundY, bind, Except.bind,
      pure, Except.pure]
    have mapEq : ∀ list : List ValidatorIndex,
        (∀ index ∈ list, syncDuty y.state committeeY index = syncDuty x.state committeeX index) →
        list.mapM (syncDuty y.state committeeY) = list.mapM (syncDuty x.state committeeX) := by
      intro list
      induction list with
      | nil => intro _; rfl
      | cons head tail ih =>
        intro each
        have headEq := each head (by simp)
        have tailEq := ih (fun index member => each index (List.mem_cons_of_mem head member))
        simp [List.mapM_cons, headEq, tailEq]
    rw [mapEq indices duties]

end EthLib.Consensus.BeaconApi
