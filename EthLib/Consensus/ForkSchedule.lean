module

public import EthLib.Base.Fork
public import EthLib.Consensus.Config
public import EthLib.Consensus.Preset

/-!
# `Consensus.ForkSchedule`

A configuration gives the first epoch and the version of each fork of the consensus layer.

The fork at an epoch is the latest of these forks whose first epoch is at or before it.

From Fulu on, the blob schedule raises the most blobs in a block at given epochs.

Such a change is not a fork of the consensus layer.

So the fork at an epoch is never one of BPO1 to BPO5, and the version of each is that of Fulu.

From Gloas, the largest blob limit bounds the size of a data column sidecar.

From Gloas on, a gas limit schedule recommends a gas limit at given epochs, without a validity rule.
-/

@[expose] public section

namespace EthLib.Base.Fork

/-- From Phase 0, the consensus fork in force at a fork: the latest consensus fork at or before it.

[EIP-7892] keeps the fork version of a BPO fork that of the fork that it applies to.

[EIP-7892]: https://eips.ethereum.org/EIPS/eip-7892#modified-compute_fork_digest -/
def consensus (fork : Fork) : Fork :=
  -- From the latest consensus fork down, the first at or before the fork.
  --
  -- A fork of only the execution layer keeps the consensus fork before it.
  --
  -- So does a fork of only the blob schedule: BPO1 to BPO5 are Fusaka on the consensus layer.
  if pq ≤ fork then pq
  else if hegota ≤ fork then hegota
  else if glamsterdam ≤ fork then glamsterdam
  else if fusaka ≤ fork then fusaka
  else if pectra ≤ fork then pectra
  else if dencun ≤ fork then dencun
  else if shapella ≤ fork then shapella
  else if bellatrix ≤ fork then bellatrix
  else if altair ≤ fork then altair
  -- Before Phase 0 there is no beacon chain, and Phase 0 stands for it.
  else phase0

end EthLib.Base.Fork

namespace EthLib.Consensus

open Base

namespace Config

/-- The first epoch of each consensus fork in a configuration, and nothing for other forks. -/
def activationEpoch (config : Config) : Fork → Option Epoch
  | .phase0 => some 0
  | .altair => some config.ALTAIR_FORK_EPOCH
  | .bellatrix => some config.BELLATRIX_FORK_EPOCH
  | .shapella => some config.CAPELLA_FORK_EPOCH
  | .dencun => some config.DENEB_FORK_EPOCH
  | .pectra => some config.ELECTRA_FORK_EPOCH
  | .fusaka => some config.FULU_FORK_EPOCH
  | .glamsterdam => some config.GLOAS_FORK_EPOCH
  | .hegota => some config.HEZE_FORK_EPOCH
  | .pq => some config.PQ_FORK_EPOCH
  | _ => none

/-- The fork of the consensus layer at an epoch.

It is the latest consensus fork whose first epoch is at or before the epoch. -/
def consensusForkAtEpoch (config : Config) (epoch : Epoch) : Fork :=
  -- From the latest fork down, the first whose fork epoch is at most the epoch.
  if config.PQ_FORK_EPOCH ≤ epoch then .pq
  else if config.HEZE_FORK_EPOCH ≤ epoch then .hegota
  else if config.GLOAS_FORK_EPOCH ≤ epoch then .glamsterdam
  else if config.FULU_FORK_EPOCH ≤ epoch then .fusaka
  else if config.ELECTRA_FORK_EPOCH ≤ epoch then .pectra
  else if config.DENEB_FORK_EPOCH ≤ epoch then .dencun
  else if config.CAPELLA_FORK_EPOCH ≤ epoch then .shapella
  else if config.BELLATRIX_FORK_EPOCH ≤ epoch then .bellatrix
  else if config.ALTAIR_FORK_EPOCH ≤ epoch then .altair
  else .phase0

/-- The version of a fork: that of the consensus fork in force at it. -/
def forkVersion (config : Config) (fork : Fork) : Version :=
  -- A fork that changes only the execution layer, or only the blob schedule, keeps that version.
  --
  -- The configuration lists the forks up to PQ, the last fork on the timeline.
  match fork.consensus with
  | .altair => config.ALTAIR_FORK_VERSION
  | .bellatrix => config.BELLATRIX_FORK_VERSION
  | .shapella => config.CAPELLA_FORK_VERSION
  | .dencun => config.DENEB_FORK_VERSION
  | .pectra => config.ELECTRA_FORK_VERSION
  | .fusaka => config.FULU_FORK_VERSION
  | .glamsterdam => config.GLOAS_FORK_VERSION
  | .hegota => config.HEZE_FORK_VERSION
  | .pq => config.PQ_FORK_VERSION
  -- Phase 0 has the genesis version.
  | _ => config.GENESIS_FORK_VERSION

/-- The version of the fork at an epoch. -/
def computeForkVersion (config : Config) (epoch : Epoch) : Version :=
  -- The version of the fork at the epoch.
  config.forkVersion (config.consensusForkAtEpoch epoch)

/-- The consensus fork after a consensus fork, with its first epoch. -/
def nextConsensusFork (config : Config) : Fork → Option (Fork × Epoch)
  -- Each consensus fork to the next, with the fork epoch of the configuration.
  | .phase0 => some (.altair, config.ALTAIR_FORK_EPOCH)
  | .altair => some (.bellatrix, config.BELLATRIX_FORK_EPOCH)
  | .bellatrix => some (.shapella, config.CAPELLA_FORK_EPOCH)
  | .shapella => some (.dencun, config.DENEB_FORK_EPOCH)
  | .dencun => some (.pectra, config.ELECTRA_FORK_EPOCH)
  | .pectra => some (.fusaka, config.FULU_FORK_EPOCH)
  | .fusaka => some (.glamsterdam, config.GLOAS_FORK_EPOCH)
  | .glamsterdam => some (.hegota, config.HEZE_FORK_EPOCH)
  | .hegota => some (.pq, config.PQ_FORK_EPOCH)
  -- PQ has none yet.
  --
  -- A fork that is not a consensus fork has none: no state is of it, so nothing upgrades from it.
  --
  -- So BPO1 to BPO5, which are Fusaka on the consensus layer, start no upgrade of the state.
  --
  -- The node record still counts them as next forks, since the fork digest changes at each.
  | _ => none

end Config

/-- From Fulu: the blob limit in force at an epoch, with the epoch from which it holds. -/
structure BlobParameters where
  /-- The first epoch of the limit. -/
  epoch : Epoch
  /-- The most blobs in one block. -/
  maxBlobsPerBlock : UInt64
  deriving DecidableEq, Repr

/-- The entry of a list with the latest first epoch at or before an epoch.

Among entries with that same first epoch, the first in the list wins. -/
def latestStarted {α : Type} (first : α → Epoch) (entries : List α) (epoch : Epoch) :
    Option α :=
  -- The merge sort is stable, so entries with equal epochs keep their order.
  (entries.mergeSort fun a b => first b ≤ first a).find? (first · ≤ epoch)

namespace Config

/-- From Fulu: the blob limit at an epoch.

It is the limit of the blob schedule entry with the latest first epoch at or before the epoch.

Among entries with that same first epoch, the first in the blob schedule wins.

With no such entry, the limit of Electra holds, from the first epoch of Electra.

[EIP-7892] adds the blob schedule.

[EIP-7892]: https://eips.ethereum.org/EIPS/eip-7892#consensus-layer-configuration
-/
def getBlobParameters (config : Config) (epoch : Epoch) : BlobParameters :=
  -- The entry with the latest first epoch at or before the epoch, as EIP-7892 specifies.
  match latestStarted (·.EPOCH) config.BLOB_SCHEDULE epoch with
  | some entry => { epoch := entry.EPOCH, maxBlobsPerBlock := entry.MAX_BLOBS_PER_BLOCK }
  -- Else the limit of Electra, from the first epoch of Electra.
  | none =>
    { epoch := config.ELECTRA_FORK_EPOCH, maxBlobsPerBlock := config.MAX_BLOBS_PER_BLOCK_ELECTRA }

/-- The largest blob limit, among the limit of Electra and the limits of the blob schedule.

It need not be the limit at the current epoch. -/
def largestBlobLimit (config : Config) : UInt64 :=
  -- The maximum of `MAX_BLOBS_PER_BLOCK_ELECTRA` and every limit of the blob schedule.
  config.BLOB_SCHEDULE.foldl (fun largest entry => max largest entry.MAX_BLOBS_PER_BLOCK)
    config.MAX_BLOBS_PER_BLOCK_ELECTRA

/-- From Fulu: whether the blob schedule of a configuration meets the rules of Fulu.

[EIP-7892] adds the blob schedule, with entries after Electra.

The Fulu configuration states the rules.

[EIP-7892]: https://eips.ethereum.org/EIPS/eip-7892#consensus-layer-configuration -/
def blobScheduleValid (preset : Preset) (config : Config) : Bool :=
  -- A blob schedule that breaks one of these rules makes the configuration invalid.
  --
  -- The blob schedule may be empty.
  --
  -- Increasing order of epoch is only recommended, so any order passes.
  --
  -- Fulu: no two entries share an epoch.
  decide (config.BLOB_SCHEDULE.map (·.EPOCH)).Nodup &&
    config.BLOB_SCHEDULE.all fun entry =>
      -- Fulu: each entry starts at or after the first epoch of Fulu.
      config.FULU_FORK_EPOCH ≤ entry.EPOCH &&
        -- Fulu: the limit of each entry is at most the number of blob commitments in a block.
        entry.MAX_BLOBS_PER_BLOCK ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK

/-- From PQ: whether the committee counts of a configuration pass the checks made on reading it.

The most committees in a slot is at most the number of committee bits of the preset.

Each count of the rotation is a power of two, from one up to that most, and no count repeats.

So a rotation that lists counts has a most of at least one, as an enabled rotation needs.

With no counts, a most of zero passes, and from PQ still gives one committee in each slot.

The checks on the genesis state of a rotation are not made here. -/
def committeeCountsValid (preset : Preset) (config : Config) : Bool :=
  -- The most committees in a slot fits the committee bits.
  config.X_MAX_COMMITTEE_COUNT_PER_SLOT ≤ preset.MAX_COMMITTEES_PER_SLOT_PQ &&
    -- No count repeats.
    decide config.X_COMMITTEE_COUNTS.Nodup &&
    config.X_COMMITTEE_COUNTS.all fun count =>
      -- Each count `c` is from one up to the most, and `c & (c - 1) = 0`.
      1 ≤ count && count ≤ config.X_MAX_COMMITTEE_COUNT_PER_SLOT && count &&& (count - 1) == 0

/-- From Gloas: the gas limit that the gas limit schedule recommends at an epoch, if any.

It is the limit of the entry with the latest first epoch at or before the epoch.

With no such entry, the gas limit schedule recommends nothing.

[EIP-8261] adds the gas limit schedule, which changes no validity rule.

The EIP also has clients ignore the gas limit schedule for duties before the first epoch of Gloas.

Every entry starts at or after that epoch, so it recommends nothing before that epoch anyway.

[EIP-8261]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8261.md#gas-limit-schedule
-/
def getScheduledGasLimit (config : Config) (epoch : Epoch) : Option UInt64 :=
  -- The limit of the entry with the latest start at or before the epoch, as EIP-8261 says.
  (latestStarted (·.EPOCH) config.GAS_LIMIT_SCHEDULE epoch).map (·.GAS_LIMIT)

/-- From Gloas: whether the gas limit schedule of a configuration meets the rules of Gloas.

[EIP-8261] adds the gas limit schedule and ignores it before Gloas.

The Gloas configuration states the rules.

[EIP-8261]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8261.md#gas-limit-schedule -/
def gasLimitScheduleValid (config : Config) : Bool :=
  -- A gas limit schedule that breaks one of these rules makes the configuration invalid.
  --
  -- The gas limit schedule may be empty.
  --
  -- Increasing order of epoch is only recommended, so any order passes.
  --
  -- Gloas: no two entries share an epoch.
  decide (config.GAS_LIMIT_SCHEDULE.map (·.EPOCH)).Nodup &&
    -- Gloas: each entry starts at or after the first epoch of Gloas, so none is left to ignore.
    config.GAS_LIMIT_SCHEDULE.all fun entry => config.GLOAS_FORK_EPOCH ≤ entry.EPOCH

end Config

end EthLib.Consensus
