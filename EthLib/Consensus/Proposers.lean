module

public import EthLib.Consensus.PayloadTimeliness

/-!
# `Consensus.Proposers`

From Fulu: the proposers of every slot of an epoch, and the lookahead of proposers in the state.

The state keeps the proposers of the current epoch and of the epochs of the seed lookahead.

At each epoch boundary the lookahead moves by one epoch, and its last epoch is computed anew.

The proposer of a slot is drawn from the candidates with a seed of its slot.

The draw walks the candidates in shuffled order, each with a chance that grows with its balance.

From Gloas the draw is a balance-weighted selection of one candidate, on the same random bytes.

From Gloas a slashed validator is not a candidate.

A 64-bit overflow, or a slot with no candidate, is an error.

[EIP-7917] adds the lookahead, and [EIP-8045] drops slashed proposers.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
[EIP-8045]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8045.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The seed of the proposer draw of a slot: the hash of the epoch's seed and the slot. -/
def proposerSlotSeed (seed : Bytes32) (slot : Slot) : Bytes32 :=
  -- `SHA-256(seed || s as 8 bytes, little-endian)`, for the slot `s`, as EIP-7917 specifies.
  Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩

/-- The proposer of a slot, drawn from candidates with the seed of the slot.

Before Gloas it is the proposer draw; from Gloas, a balance-weighted selection of one. -/
def computeSlotProposer (state : BeaconState preset fork) (indices : Array ValidatorIndex)
    (seed : Bytes32) : Except AccessorError ValidatorIndex := do
  -- From Gloas, one candidate of a shuffled balance-weighted selection, as EIP-7732 specifies.
  if .glamsterdam ≤ fork then
    let selected ← computeBalanceWeightedSelection state indices seed 1 true
    return selected[0]
  -- Before Gloas, the proposer draw.
  else computeProposerIndex state indices seed

/-- The proposers of the slots of an epoch, drawn from candidates with a seed of the epoch. -/
def computeProposerIndices (state : BeaconState preset fork) (epoch : Epoch) (seed : Bytes32)
    (indices : Array ValidatorIndex) :
    Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  -- Slot `s = e * SLOTS_PER_EPOCH + j` for each `j < SLOTS_PER_EPOCH`, for the epoch `e`.
  --
  -- Its proposer is drawn with the seed of the slot, as EIP-7917 specifies.
  let start ← liftArith (computeStartSlotAtEpoch preset epoch)
  (Vector.range _).mapM fun offset => do
    let slot ← liftArith (addChecked start offset.toUInt64)
    computeSlotProposer state indices (proposerSlotSeed seed slot)

/-- The candidates to propose from a supplied list of indices, unslashed from Gloas. -/
def proposerCandidates (state : BeaconState preset fork) (active : Array ValidatorIndex) :
    Array ValidatorIndex :=
  -- From Gloas the spec excludes slashed validators, as EIP-8045 specifies.
  --
  -- An index with no record stays, so the draw fails on it, as the spec fails on it.
  if .glamsterdam ≤ fork then
    active.filter fun index =>
      match state.validators.data[index.toNat]? with
      | some validator => !validator.slashed
      | none => true
  else active

/-- The proposers of the slots of an epoch. -/
def getBeaconProposerIndices (state : BeaconState preset fork) (epoch : Epoch) :
    Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  -- The candidates among the active validators of the epoch, and its seed for proposers.
  let active ← getActiveValidatorIndicesChecked state epoch
  let seed ← getSeed state epoch DOMAIN_BEACON_PROPOSER
  computeProposerIndices state epoch seed (proposerCandidates state active.toArray)

/-- From Fulu: the proposers of the current epoch and of each epoch of the seed lookahead.

An epoch past `2^64 - 1` is an error. -/
def initializeProposerLookahead (state : BeaconState preset fork) : Except AccessorError
    (Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)) := do
  -- The proposers of epochs `e` to `e + MIN_SEED_LOOKAHEAD` in turn, for the epoch `e`.
  --
  -- EIP-7917 specifies that lookahead.
  let epochs ← (Vector.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).mapM fun offset => do
    let epoch ← liftArith (addChecked (getCurrentEpoch state) offset.toUInt64)
    getBeaconProposerIndices state epoch
  return epochs.flatten

/-- The state with its lookahead of proposers moved by one epoch, as [EIP-7917] specifies.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
-/
def processProposerLookahead (state : BeaconState preset fork) (fulu : .fusaka ≤ fork) :
    Except AccessorError (BeaconState preset fork) := do
  let lookahead := state.proposerLookahead fulu
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  -- The proposers of epoch `e + MIN_SEED_LOOKAHEAD + 1`, for the current epoch `e`.
  let epoch ← liftArith do
    addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
  let last ← getBeaconProposerIndices state epoch
  -- The lookahead drops its first `SLOTS_PER_EPOCH` entries, and those proposers join its end.
  let moved := Vector.ofFn fun (position : Fin _) =>
    if kept : position.val + perEpoch < lookahead.size then lookahead[position.val + perEpoch]
    else last[position.val + perEpoch - lookahead.size]'(by
      have := position.isLt
      simp only [Vector.size] at kept ⊢
      omega)
  return { state with proposerLookahead := fun _ => moved }

end EthLib.Consensus
