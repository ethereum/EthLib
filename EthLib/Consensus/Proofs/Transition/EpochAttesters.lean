module

public import EthLib.Consensus.Proofs.Transition.RandaoRun
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# The attesters of a vote through the following epoch

The run preserves the active indices and shuffle seed of the vote's epoch.
-/

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A run from the vote's epoch through at most the next one keeps its attesters. -/
public theorem Run.getAttestingIndices_eq_of_recent {first last : BeaconState preset fork}
    -- The run stays on one fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The buffer of RANDAO mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The vote belongs to the starting epoch.
    {a : Attestation preset fork} (inside : computeEpochAtSlot preset a.data.slot =
      getCurrentEpoch first)
    -- The run ends in that epoch or the following one.
    (recent : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch first).toNat + 1) :
    -- Both states read the same attesters.
    getAttestingIndices config last a = getAttestingIndices config first a := by
  -- The run stays on one fork, so it does not cross PQ.
  have uncrossed : PqUncrossed fork fork :=
    if early : fork < .pq then .inl early else .inr (Nat.le_of_not_lt early)
  have active := activeKept_of_chainSteps run.chainSteps uncrossed
  have fixed : computeEpochAtSlot preset a.data.slot ≤ activityFixedEpoch first :=
    inside ▸ getCurrentEpoch_le_activityFixedEpoch first
  refine getAttestingIndices_eq_of_seed (active.getActiveValidatorIndices_eq fixed)
    (active.getActiveValidatorIndicesChecked_eq fixed) ?_
  -- Neither epoch writes the position that the seed of the starting epoch reads.
  rw [inside]
  exact getSeed_eq_of_mixes_apart run.readCircular_randaoMixes (Nat.le_add_right _ _)
    (by dsimp only; omega) _

/-- The endpoints of a run within one epoch agree on the attesters of a vote of that epoch. -/
public theorem Run.getAttestingIndices_eq_of_same_epoch {first last : BeaconState preset fork}
    -- The run starts at `first` and ends at `last`.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The buffer of RANDAO mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run stays within one epoch.
    (same : getCurrentEpoch last = getCurrentEpoch first)
    -- The slot of the vote lies in that epoch.
    {a : Attestation preset fork} (inside : computeEpochAtSlot preset a.data.slot =
      getCurrentEpoch first) :
    -- The attesters read at the end are those read at the start.
    getAttestingIndices config last a = getAttestingIndices config first a := by
  -- The run stays on one fork, so it does not cross PQ.
  have uncrossed : PqUncrossed fork fork :=
    if early : fork < .pq then .inl early else .inr (Nat.le_of_not_lt early)
  have active := activeKept_of_chainSteps run.chainSteps uncrossed
  refine getAttestingIndices_eq_of_activeKept apart
    (active.mono (inside ▸ getCurrentEpoch_le_activityFixedEpoch first)) ?_
    (UInt64.le_of_eq inside) (by rw [inside]; exact Nat.le_succ _)
  -- The only position the run can write is that of its own epoch.
  intro read other
  refine run.readCircular_randaoMixes read fun written low high => ?_
  have current : written = getCurrentEpoch first := UInt64.le_antisymm
    (UInt64.le_trans high (UInt64.le_of_eq same)) low
  rw [current]
  exact Ne.symm other

end EthLib.Consensus
