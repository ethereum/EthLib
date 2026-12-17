module

public import EthLib.Execution.History.HeaderProof
public import EthLib.Consensus.Proofs.LightClient.Containers

/-!
# Proofs: the nodes of a beacon block that the header proofs of history files open

A header proof climbs from the block hash to the root of a beacon block, then to a period root.

The history files fix the nodes and depths of both climbs by numbers.

Each number is the one of the beacon containers: the block at every preset, the period on mainnet.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Consensus
open EthLib.Serialization.Ssz
open EthLib.Execution.History

variable {preset : Preset} {fork : Base.Fork}

/-- From the Merge until Deneb, the block hash of the payload is node 3228 of a beacon block. -/
theorem executionProofGindex_eq (merged : .paris ≤ fork) (beforeDeneb : fork < .dencun) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "execution_payload", .field "block_hash"] =
      .ok EXECUTION_PROOF_GINDEX := by
  -- The block hash is node 412 of the body, and the body is node 12 of the block.
  have beforeGloas : fork < .glamsterdam := by
    cases fork <;> first | exact absurd beforeDeneb (by decide) | decide
  have notDeneb : ¬ .dencun ≤ fork := by
    cases fork <;> first | exact absurd beforeDeneb (by decide) | decide
  have inner := executionBlockHashGindex_eq_of_lt (preset := preset) merged beforeGloas
  simp only [notDeneb, ↓reduceIte] at inner
  exact BeaconBlock.getGeneralizedIndex_body inner
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From Deneb until Gloas, the block hash of the payload is node 6444 of a beacon block. -/
theorem executionProofGindexDeneb_eq (deneb : .dencun ≤ fork)
    (beforeGloas : fork < .glamsterdam) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "execution_payload", .field "block_hash"] =
      .ok EXECUTION_PROOF_GINDEX_DENEB := by
  -- The block hash is node 812 of the body, and the body is node 12 of the block.
  have merged : .paris ≤ fork := Nat.le_trans (by decide) deneb
  have inner := executionBlockHashGindex_eq_of_lt (preset := preset) merged beforeGloas
  simp only [deneb, ↓reduceIte] at inner
  exact BeaconBlock.getGeneralizedIndex_body inner
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- From Gloas, the parent block hash of the bid is node 25384 of a beacon block. -/
theorem executionProofGindexGloas_eq (gloas : .glamsterdam ≤ fork) :
    getGeneralizedIndex (SszType.desc (BeaconBlock preset fork))
      [.field "body", .field "signed_execution_payload_bid", .field "message",
        .field "parent_block_hash"] =
      .ok EXECUTION_PROOF_GINDEX_GLOAS := by
  -- The parent block hash is node 2856 of the body, and the body is node 12 of the block.
  exact BeaconBlock.getGeneralizedIndex_body (executionBlockHashGindexGloas_eq_of_le gloas)
    (by rw [gindexConcat_eq (by decide) (by decide)]; exact congrArg Except.ok (by decide))

/-- In a vector of 8192 roots, the root at the place `i` is node `2^13 + i`. -/
private theorem roots_gindex {i : Nat} (inside : i < SLOTS_PER_HISTORICAL_ROOT) :
    getGeneralizedIndex
        (SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat))
        [.position i] =
      .ok (2 ^ HISTORICAL_SUMMARIES_PROOF_DEPTH + i) := by
  -- A vector of 8192 roots has 8192 chunks, so element i is leaf 2^13 + i.
  have resolved := resolveStep_vector (SszType.desc Root) 8192 i inside
  -- A root is 32 bytes, so every element fills one chunk and the 8192 chunks fill 2^13 leaves.
  have item : (SszType.desc Root).itemLength = 32 := rfl
  have leaves : nextPow2 ((8192 * 32 + bytesPerChunk - 1) / bytesPerChunk) = 2 ^ 13 := by
    decide +kernel
  have chunk : i * 32 / bytesPerChunk = i := by
    show i * 32 / 32 = i
    omega
  rw [item, leaves, chunk] at resolved
  exact getGeneralizedIndex_step resolved (getGeneralizedIndex_nil _)
    (gindexConcat_root_right (by have := Nat.one_le_two_pow (n := 13); omega))

/-- The period of the proofs of history files is the one of the mainnet preset, 8192 slots. -/
theorem slotsPerHistoricalRoot_eq :
    SLOTS_PER_HISTORICAL_ROOT = Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat := by
  rfl

/-- The root of the block at the place `i` of a period is node `2^14 + i` of its historical batch.

So its branch to the historical root of the period has 14 nodes. -/
theorem historicalBatchBlockRoot_gindex {i : Nat} (inside : i < SLOTS_PER_HISTORICAL_ROOT) :
    getGeneralizedIndex (SszType.desc (HistoricalBatch .mainnet))
        [.field "block_roots", .position i] =
      .ok (2 ^ HISTORICAL_ROOTS_PROOF_DEPTH + i) := by
  have desc : SszType.desc (HistoricalBatch .mainnet) =
      .container ["block_roots", "state_roots"]
        [SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat),
          SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat)] := rfl
  -- The batch has 2 fields, so block roots is node 2, and the place `i` is below it.
  have named : (SszType.desc (HistoricalBatch .mainnet)).resolveStep (.field "block_roots") =
      .ok (2, some (SszType.desc
        (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat))) := by
    rw [desc]
    simpa [nextPow2, depthFor] using resolveStep_container
      ["block_roots", "state_roots"]
      [SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat),
        SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat)]
      "block_roots" 0 _ rfl rfl
  have small : i < 2 ^ 13 := inside
  refine getGeneralizedIndex_step named (roots_gindex inside) ?_
  have summaries : HISTORICAL_SUMMARIES_PROOF_DEPTH = 13 := rfl
  have roots : HISTORICAL_ROOTS_PROOF_DEPTH = 14 := rfl
  rw [summaries, gindexConcat_eq (by decide) (by omega), roots]
  congr 1
  -- The leading bit of node `2^13 + i` is bit 13, since `i < 2^13`.
  have log : Nat.log2 (2 ^ 13 + i) = 13 := by
    rw [Nat.log2_eq_iff (by omega)]
    omega
  rw [log]
  omega

/-- The root of the block at the place `i` of a period is node `2^13 + i` of its block roots.

So its branch to the block summary root of the period has 13 nodes. -/
theorem blockSummaryRoot_gindex {i : Nat} (inside : i < SLOTS_PER_HISTORICAL_ROOT) :
    getGeneralizedIndex
        (SszType.desc (RootedVector Root Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat))
        [.position i] =
      .ok (2 ^ HISTORICAL_SUMMARIES_PROOF_DEPTH + i) := by
  exact roots_gindex inside

end EthLib.Engine
