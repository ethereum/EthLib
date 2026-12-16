module

public import EthLib.Consensus.Transition.Execution

/-!
# Proofs: the blob limit of a block

The most blobs that a block may commit to grows from Deneb to Electra.

From Fulu the blob schedule sets it for the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- From Fulu, the blob limit of a block is the one that the blob schedule sets for the epoch. -/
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
