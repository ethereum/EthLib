module

public import EthLib.Consensus.Exports.Parameters
public import EthLib.Consensus.Shuffle

/-!
# `Exports.Shuffle`

C-ABI exports of the swap-or-not shuffle, under the rounds of a named preset.

The exports take typed Python values, and the shuffled list comes back as a list of integers.

A seed that is not 32 bytes, or an unknown name, has code 0.
-/

public section

namespace EthLib.Consensus.Exports

open EthLib.Exports (ExportError Result PyValue pyExport toResult)

open Lean Base

/-- The message of a shuffle error, for a Python traceback. -/
def shuffleErrorText : ShuffleError → String
  | .indexOutOfRange index count => s!"index {index} is not below the index count {count}"
  | .noCommittee index => s!"the committee count is zero, for committee {index}"
  | .overflow size index =>
    s!"a bound of committee {index} of {size} indices is 2^64 or more"
  | .countTooLarge count => s!"the index count {count} is above 2^40"
  | .roundCountTooLarge rounds => s!"the round count {rounds} is above 256"

/-- A shuffle error reaches Python with its code, and its message names the fault. -/
instance : ExportError ShuffleError where
  code := ShuffleError.code
  message := shuffleErrorText

/-- The shuffled position of every index below the count, which must be at most `2^40`.

The preset must have at most 256 rounds. -/
def computeShuffledPermutationOf (args : String × UInt64 × Bytes32) : Result (List UInt64) := do
  let (name, count, seed) := args
  let preset ← presetOf name
  let shuffled ← toResult none (computeShuffledPermutation preset count seed)
  return shuffled.toList

/-- The shuffled position of every index below a count of at most `2^40`, as a list.

The preset must have at most 256 rounds.

The arguments are the name of the preset, the count and the seed of 32 bytes. -/
@[export eth_consensus_compute_shuffled_permutation]
def computeShuffledPermutationExport (args : PyValue) : Result PyValue :=
  pyExport computeShuffledPermutationOf args

/-- The shuffled position of one index. -/
def computeShuffledIndexOf (args : String × UInt64 × UInt64 × Bytes32) : Result UInt64 := do
  let (name, index, count, seed) := args
  let preset ← presetOf name
  toResult none (computeShuffledIndex preset index count seed)

/-- The shuffled position of one index.

The arguments are the name of the preset, the index, the count and the seed of 32 bytes. -/
@[export eth_consensus_compute_shuffled_index]
def computeShuffledIndexExport (args : PyValue) : Result PyValue :=
  pyExport computeShuffledIndexOf args

end EthLib.Consensus.Exports
