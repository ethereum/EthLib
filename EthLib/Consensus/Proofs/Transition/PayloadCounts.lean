module

public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Transition.Execution

/-!
# Proofs: the PQ registration count of a payload, and the blob limit of a block

From Heze a payload may carry PQ registrations of validators and of builders.

Their count is the sum of the lengths of the two lists, and is zero before Heze.

The most blobs that a block may commit to grows from Deneb to Electra.

From Fulu the blob schedule sets it for the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- From Heze, the count of PQ registrations sums the two lists of a payload. -/
theorem ExecutionRequests.pqCount_of_hegota (heze : .hegota ≤ fork)
    (requests : ExecutionRequests preset fork) :
    requests.pqCount = (requests.validatorPqRegistrations heze).data.size +
      (requests.builderPqRegistrations heze).data.size := by
  simp only [ExecutionRequests.pqCount, heze, ↓reduceDIte]

/-- Before Heze, a payload carries no PQ registration. -/
theorem ExecutionRequests.pqCount_of_lt_hegota (before : fork < .hegota)
    (requests : ExecutionRequests preset fork) :
    requests.pqCount = 0 := by
  have later : ¬ Fork.hegota ≤ fork := Nat.not_le.mpr before
  simp only [ExecutionRequests.pqCount, later, ↓reduceDIte]

/-- From Heze, a payload has no PQ registration exactly when both of its lists are empty. -/
theorem ExecutionRequests.pqCount_eq_zero_iff (heze : .hegota ≤ fork)
    {requests : ExecutionRequests preset fork} :
    requests.pqCount = 0 ↔ (requests.validatorPqRegistrations heze).data = #[] ∧
      (requests.builderPqRegistrations heze).data = #[] := by
  rw [requests.pqCount_of_hegota heze, Nat.add_eq_zero_iff, Array.size_eq_zero_iff,
    Array.size_eq_zero_iff]

/-- From Fulu, the blob limit of a block is the one that the schedule sets for the epoch. -/
theorem maxBlobsPerBlock_of_fusaka (fulu : .fusaka ≤ fork) {config : Config}
    (state : BeaconState preset fork) :
    maxBlobsPerBlock config state =
      (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock := by
  simp only [maxBlobsPerBlock, fulu, ↓reduceIte]

/-- At Electra, the blob limit of a block is the one that Electra sets. -/
theorem maxBlobsPerBlock_of_pectra (electra : .pectra ≤ fork) (before : fork < .fusaka)
    {config : Config} (state : BeaconState preset fork) :
    maxBlobsPerBlock config state = config.MAX_BLOBS_PER_BLOCK_ELECTRA := by
  have fulu : ¬ Fork.fusaka ≤ fork := Nat.not_le.mpr before
  simp only [maxBlobsPerBlock, fulu, electra, ↓reduceIte]

/-- Before Electra, the blob limit of a block is the one that Deneb sets.

No block before Deneb reads it. -/
theorem maxBlobsPerBlock_of_lt_pectra (before : fork < .pectra) {config : Config}
    (state : BeaconState preset fork) :
    maxBlobsPerBlock config state = config.MAX_BLOBS_PER_BLOCK := by
  have fulu : ¬ Fork.fusaka ≤ fork := fun h => Nat.not_le.mpr before (Nat.le_trans (by decide) h)
  have electra : ¬ Fork.pectra ≤ fork := Nat.not_le.mpr before
  simp only [maxBlobsPerBlock, fulu, electra, ↓reduceIte]

end EthLib.Consensus
