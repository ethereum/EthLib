module

public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: duty answers on a state that a chain reaches

From Fulu a proposer answer reads the lookahead only for a served epoch.

Along a chain from a state before Fulu, or with assigned proposers, each entry names a validator.

Looking it up in the registry then cannot fail.

So, under the two bounds on slots, such an answer fails only with code 400.

Along a run from Altair, a sync duties answer stays while its period is current or next for both.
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

/-- As a natural number, the sync committee period of an epoch is the epoch over its length. -/
private theorem period_toNat (epoch : Epoch) :
    (computeSyncCommitteePeriod preset epoch).toNat =
      epoch.toNat / max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
  have positive : 0 < preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    Nat.pos_of_ne_zero fun zero =>
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero (UInt64.toNat_inj.mp zero)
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

/-- For an epoch in the current period of a state, the lookup returns its current committee. -/
private theorem syncCommitteeOf_current {state : BeaconState preset fork}
    (altair : .altair ≤ fork) {epoch : Epoch}
    (same : (computeSyncCommitteePeriod preset epoch).toNat =
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat) :
    syncCommitteeOf state altair epoch = .ok (state.currentSyncCommittee altair).value := by
  simp [syncCommitteeOf, syncCommitteeOfPeriod, UInt64.toNat_inj.mp same]

/-- For an epoch in the next period of a state, the lookup returns its next committee. -/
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

/-- From Altair, a sync duties answer stays along a run while its period is current or next. -/
theorem syncDuties_eq_of_run {x y : ForkedBeaconState preset}
    -- A run of slot and block steps from `x` to `y`.
    (run : Run config checks x y)
    -- The starting state is at Altair or later.
    (altair : .altair ≤ x.fork)
    {epoch : Epoch} {indices : List ValidatorIndex}
    -- No requested index names a validator that the run added.
    (registered : ∀ index ∈ indices,
      (∃ validator, getValidator y.state index = .ok validator) →
        ∃ validator, getValidator x.state index = .ok validator)
    -- The period of the epoch is not before the period of `y`.
    (notPast : (computeSyncCommitteePeriod preset (getCurrentEpoch y.state)).toNat ≤
      (computeSyncCommitteePeriod preset epoch).toNat)
    -- The period of the epoch is at most the one after the period of `x`.
    (notFar : (computeSyncCommitteePeriod preset epoch).toNat ≤
      (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat + 1) :
    -- Both states return the same sync duties answer.
    syncDuties y.state (Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)) epoch indices =
      syncDuties x.state altair epoch indices := by
  have altairY := Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)
  -- The period of `y` is not before the period of `x`.
  have later : (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat ≤
      (computeSyncCommitteePeriod preset (getCurrentEpoch y.state)).toNat := by
    rw [period_toNat, period_toNat]
    exact Nat.div_le_div_right
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps))
  obtain ⟨committeeX, committeeY, foundX, foundY, sameCommittee⟩ :
      ∃ committeeX committeeY,
        syncCommitteeOf x.state altair epoch = .ok committeeX ∧
        syncCommitteeOf y.state altairY epoch = .ok committeeY ∧
        committeeY.pubkeys.toList = committeeX.pubkeys.toList := by
    by_cases epochSame : (computeSyncCommitteePeriod preset epoch).toNat =
        (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat
    · -- The epoch is in the period of `x`, so `y` is still in it.
      refine ⟨_, _, syncCommitteeOf_current altair epochSame,
        syncCommitteeOf_current altairY (by omega), ?_⟩
      apply Run.currentSyncCommittee_eq_of_same_period run _ altairY altair
      rw [← period_toNat, ← period_toNat]
      omega
    by_cases stateSame : (computeSyncCommitteePeriod preset (getCurrentEpoch y.state)).toNat =
        (computeSyncCommitteePeriod preset (getCurrentEpoch x.state)).toNat
    · -- The epoch is in the next period, and `y` is still in the period of `x`.
      refine ⟨_, _, syncCommitteeOf_next altair (by omega),
        syncCommitteeOf_next altairY (by omega), ?_⟩
      apply Run.nextSyncCommittee_eq_of_same_period run _ altairY altair
      rw [← period_toNat, ← period_toNat]
      exact stateSame
    · -- The epoch is in the next period, and `y` has entered it.
      refine ⟨_, _, syncCommitteeOf_next altair (by omega),
        syncCommitteeOf_current altairY (by omega), ?_⟩
      apply Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period run
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero _ altairY altair
      rw [← period_toNat, ← period_toNat]
      omega
  have keys := (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps).1
  have duties : ∀ index ∈ indices,
      syncDuty y.state committeeY index = syncDuty x.state committeeX index := by
    intro index member
    cases foundX : getValidator x.state index with
    | ok validator =>
      -- A validator of `x` keeps its key, so it gets the same duty.
      obtain ⟨current, kept, sameKey⟩ :=
        validators_getElem?_of_validatorKeys_prefix keys (getValidator_eq_ok_iff.mp foundX)
      exact syncDuty_eq_of_keys foundX (getValidator_eq_ok_iff.mpr kept) sameKey sameCommittee
    | error _ =>
      -- An index unknown to both states gets the same invalid index error.
      cases foundY : getValidator y.state index with
      | ok current =>
        obtain ⟨validator, found⟩ := registered index member ⟨current, foundY⟩
        rw [foundX] at found
        cases found
      | error _ =>
        simp [syncDuty, requestedValidator, foundX, foundY, Except.mapError, bind, Except.bind]
  simp only [syncDuties, foundX, foundY, bind, Except.bind]
  rw [mapM_congr duties]

end EthLib.Consensus.BeaconApi
