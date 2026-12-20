module

public import EthLib.Consensus.Containers.AggregationCommittee
public import EthLib.Consensus.PayloadTimeliness

/-!
# `Consensus.AggregationCommittee`

From PQ: the aggregation committee of each beacon committee, and the window that keeps them.

Its members are drawn one at a time from the beacon committee, by balance-weighted selection.

A slot outside the window, an index past the committees or a 64-bit overflow is an error.

[EIP-8530] fixes four members, drawn by effective balance and kept in the state.

On 2026-12-05 the EIP was a Draft; the steps below state the rest of the rule.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8530.md#aggregation-committees
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- The seed of the aggregation committee of a beacon committee, from the seed of its epoch. -/
def aggregationCommitteeSeed (epochSeed : Bytes32) (slot : Slot) (index : CommitteeIndex) :
    Bytes32 :=
  -- `SHA-256(epoch seed || s as 8 bytes || i as 8 bytes)`, little-endian, for slot `s`, index `i`.
  Cryptography.Hash.Sha256.hash32 ⟨epochSeed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray ++
    (ByteOrder.toLE 8 index.toNat).toArray⟩

/-- The seed of the draw of aggregator number `k`, from the seed of the aggregation committee. -/
def aggregatorSeed (seed : Bytes32) (k : Nat) : Bytes32 :=
  -- `SHA-256(seed || k as 8 bytes, little-endian)`.
  Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 k).toArray⟩

/-- The aggregators drawn from some candidates, after the ones already drawn.

At most `remaining` more are drawn, and the draws stop when no candidate is left. -/
def drawAggregators (state : BeaconState preset fork) (seed : Bytes32) :
    (remaining : Nat) → (drawn candidates : Array ValidatorIndex) →
      Except AccessorError (Array ValidatorIndex)
  | 0, drawn, _ => .ok drawn
  | remaining + 1, drawn, candidates =>
    if candidates.size = 0 then .ok drawn
    else do
      -- Aggregator `k`, for `k` drawn so far, is one balance-weighted pick in candidate order.
      let pick ← computeBalanceWeightedSelection state candidates (aggregatorSeed seed drawn.size)
        1 false
      let aggregator := pick[0]'(by decide)
      -- It joins the aggregators, and every copy of it leaves the candidates.
      drawAggregators state seed remaining (drawn.push aggregator)
        (candidates.filter (· != aggregator))

/-- The aggregation committee of a beacon committee, from its seed.

It draws up to `AGGREGATORS_PER_COMMITTEE` distinct members, each by effective balance. -/
def computeAggregationCommitteeOf (state : BeaconState preset fork) (seed : Bytes32)
    (committee : Array ValidatorIndex) : Except AccessorError AggregationCommittee :=
  (⟨·⟩) <$> drawAggregators state seed AGGREGATORS_PER_COMMITTEE.toNat #[] committee

/-- The aggregation committees of a slot, one for each of its beacon committees, in order.

The beacon committees are cut from the given active validators and shuffle.

The count of committees in the slot is given, and so is the seed of its epoch for this duty. -/
def computeAggregationCommitteesOf (state : BeaconState preset fork) (slot : Slot)
    (epochSeed : Bytes32) (perSlot : UInt64) (active : Array ValidatorIndex)
    (shuffled : Array UInt64) : Except AccessorError AggregationCommittees := do
  -- The aggregation committee of each beacon committee `i < c`, for `c` committees in the slot.
  let committees ← (List.range perSlot.toNat).mapM fun index => do
    let committee ← beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled
    computeAggregationCommitteeOf state (aggregationCommitteeSeed epochSeed slot index.toUInt64)
      committee
  return ⟨committees.toArray⟩

/-- The inputs that the aggregation committees of an epoch share.

These are the seed of the epoch for this duty, its count of committees per slot and its shuffle. -/
def aggregationInputs (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    Except AccessorError (Bytes32 × UInt64 × Array ValidatorIndex × Array UInt64) := do
  -- The seed is the epoch seed under the domain of the selection proof.
  return (← getSeed state epoch DOMAIN_SELECTION_PROOF, getCommitteeCountPerSlot config state epoch,
    ← attesterShuffle state epoch)

/-- The aggregation committees of a slot, from the inputs shared by its epoch. -/
def aggregationCommitteesAt (config : Config) (state : BeaconState preset fork) (slot : Slot)
    (inputs : Except AccessorError (Bytes32 × UInt64 × Array ValidatorIndex × Array UInt64)) :
    Except AccessorError AggregationCommittees := do
  -- A slot with no committee has no aggregation committee, and reads none of the inputs.
  if getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) = 0 then return ⟨#[]⟩
  let (epochSeed, perSlot, active, shuffled) ← inputs
  computeAggregationCommitteesOf state slot epochSeed perSlot active shuffled

/-- The aggregation committees of a slot, one for each of its beacon committees, in order. -/
def computeAggregationCommittees (config : Config) (state : BeaconState preset fork) (slot : Slot) :
    Except AccessorError AggregationCommittees :=
  aggregationCommitteesAt config state slot
    (aggregationInputs config state (computeEpochAtSlot preset slot))

/-- The aggregation committee at an index, among the aggregation committees of a slot. -/
def aggregationCommitteeAt (committees : AggregationCommittees) (index : CommitteeIndex) :
    Except AccessorError AggregationCommittee :=
  match committees.data[index.toNat]? with
  | some committee => .ok committee
  | none => .error (.aggregationIndexOutOfRange index committees.data.size)

/-- The aggregation committee of the beacon committee of a slot with a given index.

It reads the committees of the slot in a window, at the position of the slot. -/
def windowAggregationCommittee (window : AggregationCommitteeWindow preset)
    (state : BeaconState preset fork) (slot : Slot) (index : CommitteeIndex) :
    Except AccessorError AggregationCommittee := do
  let outOfRange := AccessorError.aggregationSlotOutOfRange slot state.slot
  -- The committees at the position of the slot in the window, then the one at the index.
  let position ← committeeWindowPosition outOfRange state slot
  let some committees := window[position.toNat]? | throw outOfRange
  aggregationCommitteeAt committees index

/-- The window of aggregation committees when the field first appears, at the fork or at genesis.

The previous epoch holds no committee.

The other epochs hold their computed committees.

Their slots end before the first slot of the epoch after the lookahead, which must fit 64 bits. -/
def initializeAggregationCommitteeWindow (config : Config) (state : BeaconState preset fork) :
    Except AccessorError (AggregationCommitteeWindow preset) := do
  -- The first slot of the epoch `e + MIN_SEED_LOOKAHEAD + 1`, for the current epoch `e`.
  discard <| liftArith do
    computeStartSlotAtEpoch preset
      (← addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1)
  RootedVector.elements <$> initializeCommitteeWindow state ⟨#[]⟩ (aggregationInputs config state)
    (aggregationCommitteesAt config state)
    (.aggregationSlotOutOfRange · state.slot)

/-- A window of aggregation committees moved by one epoch, as at an epoch boundary.

It drops its first epoch, and appends the computed committees of the epoch after the lookahead. -/
def shiftAggregationCommitteeWindow (config : Config) (state : BeaconState preset fork)
    (window : AggregationCommitteeWindow preset) :
    Except AccessorError (AggregationCommitteeWindow preset) :=
  RootedVector.elements <$> shiftCommitteeWindow state (RootedVector.ofVector window)
    (aggregationInputs config state) (aggregationCommitteesAt config state)

/-- From PQ: the aggregation committee of the beacon committee of a slot with a given index.

The slot is in the previous epoch, the current epoch or the lookahead; the state window holds it. -/
def getAggregationCommittee (state : BeaconState preset fork) (pq : .pq ≤ fork) (slot : Slot)
    (index : CommitteeIndex) : Except AccessorError AggregationCommittee :=
  windowAggregationCommittee (state.aggregationCommitteeWindow pq) state slot index

/-- From PQ: the state with its window of aggregation committees moved on by one epoch. -/
def processAggregationCommitteeWindow (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) : Except AccessorError (BeaconState preset fork) := do
  let window ← shiftAggregationCommitteeWindow config state (state.aggregationCommitteeWindow pq)
  return { state with aggregationCommitteeWindow := fun _ => window }

end EthLib.Consensus
