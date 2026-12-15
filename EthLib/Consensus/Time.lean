module

public import EthLib.Base.Fork
public import EthLib.Base.Uint64
public import EthLib.Consensus.Config
public import EthLib.Consensus.Preset

/-!
# `Consensus.Time`

The beacon chain counts time in slots and epochs from genesis.

A slot lasts a fixed number of milliseconds, and an epoch is a fixed number of slots.

A conversion whose result leaves the 64-bit range fails there instead of wrapping.

A duty is due a fixed part of a slot after its start, given in basis points.

From Gloas, EIP-7732 moves the attestation and aggregation deadlines earlier, and adds two.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Seconds in milliseconds, or the largest 64-bit integer when the product does not fit. -/
def secondsToMilliseconds (seconds : UInt64) : UInt64 :=
  -- `1000 * t` for `t` seconds, saturated at `2^64 - 1`.
  if UINT64_MAX / 1000 < seconds then UINT64_MAX else seconds * 1000

/-- Milliseconds in whole seconds, rounded down. -/
def millisecondsToSeconds (milliseconds : UInt64) : UInt64 :=
  -- `floor(t / 1000)` for `t` milliseconds.
  milliseconds / 1000

/-- The time at the start of a slot, in milliseconds, from the time of genesis. -/
def computeTimeAtSlotMs (config : Config) (genesisTimeMs : UInt64) (slot : Slot) :
    Except ArithError UInt64 := do
  -- `g + s * SLOT_DURATION_MS`, for the genesis time `g` and the slot `s`.
  addChecked genesisTimeMs (← mulChecked slot config.SLOT_DURATION_MS)

/-- The time at the start of a slot, in seconds, from the time of genesis. -/
def computeTimeAtSlot (config : Config) (genesisTime : UInt64) (slot : Slot) :
    Except ArithError UInt64 := do
  -- The time in milliseconds from the genesis time in milliseconds, then in whole seconds.
  return millisecondsToSeconds
    (← computeTimeAtSlotMs config (secondsToMilliseconds genesisTime) slot)

/-- The slot at a time in milliseconds, from the time of genesis.

A time before genesis has no slot. -/
def computeSlotAtTimeMs (config : Config) (genesisTimeMs timeMs : UInt64) :
    Except ArithError Slot := do
  -- `floor((t - g) / SLOT_DURATION_MS)`, for the time `t` and the genesis time `g`.
  --
  -- It fails for `t < g`, and for a slot duration of 0.
  divChecked (← subChecked timeMs genesisTimeMs) config.SLOT_DURATION_MS

/-- The slot at a time in seconds, from the time of genesis. -/
def computeSlotAtTime (config : Config) (genesisTime time : UInt64) : Except ArithError Slot :=
  -- Both times in milliseconds.
  computeSlotAtTimeMs config (secondsToMilliseconds genesisTime) (secondsToMilliseconds time)

/-- The epoch that contains a slot. -/
def computeEpochAtSlot (preset : Preset) (slot : Slot) : Epoch :=
  -- `floor(s / SLOTS_PER_EPOCH)`, for the slot `s`, where a preset never has 0 slots per epoch.
  slot / preset.SLOTS_PER_EPOCH

/-- From Altair: the period of the sync committees that contains an epoch.

A period is a fixed number of epochs, and one sync committee serves through each. -/
def computeSyncCommitteePeriod (preset : Preset) (epoch : Epoch) : UInt64 :=
  -- `floor(e / EPOCHS_PER_SYNC_COMMITTEE_PERIOD)`, for the epoch `e`, never by 0 epochs per period.
  epoch / preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD

/-- From Altair: the period of the sync committees that contains a slot. -/
def computeSyncCommitteePeriodAtSlot (preset : Preset) (slot : Slot) : UInt64 :=
  computeSyncCommitteePeriod preset (computeEpochAtSlot preset slot)

/-- The first slot of an epoch. -/
def computeStartSlotAtEpoch (preset : Preset) (epoch : Epoch) : Except ArithError Slot :=
  -- `e * SLOTS_PER_EPOCH`.
  mulChecked epoch preset.SLOTS_PER_EPOCH

/-- The slots of an epoch, in order.

The length of an epoch adds to its first slot as a 64-bit sum.

So the slot after the last one must be a 64-bit slot too. -/
def epochSlots (preset : Preset) (epoch : Epoch) : Except ArithError (List Slot) := do
  let startSlot ← computeStartSlotAtEpoch preset epoch
  let _ ← addChecked startSlot preset.SLOTS_PER_EPOCH
  return (List.range preset.SLOTS_PER_EPOCH.toNat).map fun offset => startSlot + offset.toUInt64

/-- The epoch in which an activation or an exit that starts in a given epoch takes effect.

The delay keeps the validators of an epoch fixed once the seed of its committees is known. -/
def computeActivationExitEpoch (preset : Preset) (epoch : Epoch) : Except ArithError Epoch := do
  -- `e + 1 + MAX_SEED_LOOKAHEAD`.
  addChecked (← addChecked epoch 1) preset.MAX_SEED_LOOKAHEAD

/-- A part of a slot in milliseconds, from that part in basis points.

It rounds to the nearest millisecond, and a half rounds up. -/
def getSlotComponentDurationMs (config : Config) (basisPoints : UInt64) :
    Except ArithError UInt64 := do
  -- `floor((b * SLOT_DURATION_MS + floor(BASIS_POINTS / 2)) / BASIS_POINTS)`, for `b` basis points.
  return (← addChecked (← mulChecked basisPoints config.SLOT_DURATION_MS) (BASIS_POINTS / 2)) /
    BASIS_POINTS

/-- The time into a slot after which a proposer does not reorganize its head. -/
def getProposerReorgCutoffMs (config : Config) : Except ArithError UInt64 :=
  getSlotComponentDurationMs config config.PROPOSER_REORG_CUTOFF_BPS

/-- The time into a slot at which an attestation is due. -/
def getAttestationDueMs (config : Config) (fork : Fork) : Except ArithError UInt64 :=
  -- From Gloas, the earlier deadline, as EIP-7732 specifies.
  getSlotComponentDurationMs config <|
    if fork ≥ .glamsterdam then config.ATTESTATION_DUE_BPS_GLOAS else config.ATTESTATION_DUE_BPS

/-- From PQ: the delay of the aggregator at a position of its aggregation committee.

Each later position waits one more aggregator delay, a part of the slot set by the configuration.
-/
def getAggregatorDelayMs (config : Config) (position : UInt64) : Except ArithError UInt64 := do
  -- `position * part(AGGREGATOR_DELAY_BPS)`.
  mulChecked position (← getSlotComponentDurationMs config config.AGGREGATOR_DELAY_BPS)

/-- The time into a slot at which an aggregate is due.

From PQ the aggregators of a committee are staggered by their position in its aggregation committee.

Before PQ the position plays no part. -/
def getAggregateDueMs (config : Config) (fork : Fork) (position : UInt64) :
    Except ArithError UInt64 :=
  if fork ≥ .pq then do
    -- From PQ, `part(AGGREGATE_DUE_BPS_PQ)` plus the delay of the position.
    let delay ← getAggregatorDelayMs config position
    addChecked (← getSlotComponentDurationMs config config.AGGREGATE_DUE_BPS_PQ) delay
  else
    -- From Gloas to Heze, the earlier deadline, as EIP-7732 specifies.
    getSlotComponentDurationMs config <|
      if fork ≥ .glamsterdam then config.AGGREGATE_DUE_BPS_GLOAS else config.AGGREGATE_DUE_BPS

/-- From PQ: the time into a slot at which the aggregator at a position stops collecting votes.

The cutoffs are staggered by position as the times at which the aggregates are due. -/
def getAggregationCutoffMs (config : Config) (position : UInt64) : Except ArithError UInt64 := do
  -- `part(AGGREGATION_CUTOFF_BPS)` plus the delay of the position.
  let delay ← getAggregatorDelayMs config position
  addChecked (← getSlotComponentDurationMs config config.AGGREGATION_CUTOFF_BPS) delay

/-- From Altair: the time into a slot at which a sync committee message is due. -/
def getSyncMessageDueMs (config : Config) (fork : Fork) : Except ArithError UInt64 :=
  -- From Gloas, the earlier deadline, as EIP-7732 specifies.
  getSlotComponentDurationMs config <|
    if fork ≥ .glamsterdam then config.SYNC_MESSAGE_DUE_BPS_GLOAS
    else config.SYNC_MESSAGE_DUE_BPS

/-- From Altair: the time into a slot at which a sync committee contribution is due. -/
def getContributionDueMs (config : Config) (fork : Fork) : Except ArithError UInt64 :=
  -- From Gloas, the earlier deadline, as EIP-7732 specifies.
  getSlotComponentDurationMs config <|
    if fork ≥ .glamsterdam then config.CONTRIBUTION_DUE_BPS_GLOAS
    else config.CONTRIBUTION_DUE_BPS

/-- From Gloas: the time into a slot at which the builder's payload is due. -/
def getPayloadDueMs (config : Config) : Except ArithError UInt64 :=
  getSlotComponentDurationMs config config.PAYLOAD_DUE_BPS

/-- From Gloas: the time into a slot at which a payload attestation is due. -/
def getPayloadAttestationDueMs (config : Config) : Except ArithError UInt64 :=
  getSlotComponentDurationMs config config.PAYLOAD_ATTESTATION_DUE_BPS

end EthLib.Consensus
