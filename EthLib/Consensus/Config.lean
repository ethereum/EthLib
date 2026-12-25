module

public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Consensus.Constants
public import EthLib.Networking.Gossip.Parameters

/-!
# `Consensus.Config`

A configuration fixes the values of one network, such as its genesis and the epochs of its forks.

It holds each value under the name of its source, from Phase 0 to PQ.

Most values of Gloas come from EIP-7732 and EIP-8061, and EIP-8261 defines the gas limit schedule.

The three EIPs, in Last Call on 2026-11-03, can change until they are final.

EIP-8530, a Draft on 2026-12-05, fixes 16 attestation subnets.

The other values of PQ are provisional.

The parameters of the attestation subnets come from the networking layer, which reads them too.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- From Fulu: one entry of the blob schedule.

The Fulu beacon chain specification gives each entry an epoch and a blob limit.

See §Configs, Blob schedule. -/
structure BlobScheduleEntry where
  /-- The first epoch of the entry. -/
  EPOCH : Epoch
  /-- The most blobs in one block from that epoch on. -/
  MAX_BLOBS_PER_BLOCK : UInt64
  deriving DecidableEq, Repr

/-- From Gloas: one entry of the gas limit schedule.

The Gloas beacon chain specification gives each entry an epoch and a gas limit.

See §Configs, Gas limit schedule. -/
structure GasLimitScheduleEntry where
  /-- The first epoch of the entry. -/
  EPOCH : Epoch
  /-- The gas limit that the gas limit schedule recommends from that epoch on. -/
  GAS_LIMIT : UInt64
  deriving DecidableEq, Repr

/-- The values of a configuration, from Phase 0 to PQ. -/
structure Config extends Networking.Gossip.SubnetParameters where
  /-- The name of the preset that the configuration uses. -/
  PRESET_BASE : String
  /-- The name of the configuration. -/
  CONFIG_NAME : String
  /-- From Bellatrix: the total difficulty at which the execution chain stops proof of work.

  The Bellatrix beacon chain specification sets `58750000000000000000000` on mainnet.

  See §Configs, Transition settings. -/
  TERMINAL_TOTAL_DIFFICULTY : U256
  /-- From Bellatrix: the hash of a block that overrides the terminal total difficulty.

  The Bellatrix beacon chain specification sets 32 zero bytes on mainnet.

  See §Configs, Transition settings. -/
  TERMINAL_BLOCK_HASH : Hash32
  /-- From Bellatrix: the epoch from which the terminal block hash applies.

  The Bellatrix beacon chain specification sets `2^64 - 1` on mainnet.

  See §Configs, Transition settings. -/
  TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH : Epoch
  /-- The fewest active validators at genesis.

  The Phase 0 beacon chain specification sets `2^14` on mainnet, §Configs, Genesis settings. -/
  MIN_GENESIS_ACTIVE_VALIDATOR_COUNT : UInt64
  /-- The earliest time of genesis, in seconds since the Unix epoch.

  [EIP-2982 §Parameters][eip-2982] sets `1606824000` on mainnet.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters -/
  MIN_GENESIS_TIME : UInt64
  /-- The version of Phase 0.

  The Phase 0 beacon chain specification sets `0x00000000` on mainnet.

  See §Configs, Genesis settings. -/
  GENESIS_FORK_VERSION : Version
  /-- The seconds from the block that triggers genesis to genesis.

  The Phase 0 beacon chain specification sets `604800` on mainnet, §Configs, Genesis settings. -/
  GENESIS_DELAY : UInt64
  /-- The version of Altair.

  The Altair fork logic specification sets `0x01000000` on mainnet, §Configs. -/
  ALTAIR_FORK_VERSION : Version
  /-- The first epoch of Altair.

  The Altair fork logic specification sets `74240` on mainnet, §Configs. -/
  ALTAIR_FORK_EPOCH : Epoch
  /-- The version of Bellatrix.

  The Bellatrix fork logic specification sets `0x02000000` on mainnet, §Configs. -/
  BELLATRIX_FORK_VERSION : Version
  /-- The first epoch of Bellatrix.

  The Bellatrix fork logic specification sets `144896` on mainnet, §Configs. -/
  BELLATRIX_FORK_EPOCH : Epoch
  /-- The version of Capella.

  The Capella fork logic specification sets `0x03000000` on mainnet, §Configs. -/
  CAPELLA_FORK_VERSION : Version
  /-- The first epoch of Capella.

  The Capella fork logic specification sets `194048` on mainnet, §Configs. -/
  CAPELLA_FORK_EPOCH : Epoch
  /-- The version of Deneb.

  The Deneb fork logic specification sets `0x04000000` on mainnet, §Configs. -/
  DENEB_FORK_VERSION : Version
  /-- The first epoch of Deneb.

  The Deneb fork logic specification sets `269568` on mainnet, §Configs. -/
  DENEB_FORK_EPOCH : Epoch
  /-- The version of Electra.

  The Electra fork logic specification sets `0x05000000` on mainnet, §Configs. -/
  ELECTRA_FORK_VERSION : Version
  /-- The first epoch of Electra.

  The Electra fork logic specification sets `364032` on mainnet, §Configs. -/
  ELECTRA_FORK_EPOCH : Epoch
  /-- The version of Fulu.

  The Fulu fork logic specification sets `0x06000000` on mainnet, §Configs. -/
  FULU_FORK_VERSION : Version
  /-- The first epoch of Fulu.

  The Fulu fork logic specification sets `411392` on mainnet, §Configs. -/
  FULU_FORK_EPOCH : Epoch
  /-- The version of Gloas.

  The Gloas fork logic specification sets `0x07000000` on mainnet, §Configs. -/
  GLOAS_FORK_VERSION : Version
  /-- The first epoch of Gloas.

  The Gloas fork logic specification sets `505600` on mainnet, §Configs. -/
  GLOAS_FORK_EPOCH : Epoch
  /-- The version of Heze. -/
  HEZE_FORK_VERSION : Version
  /-- The first epoch of Heze. -/
  HEZE_FORK_EPOCH : Epoch
  /-- The version of PQ. -/
  PQ_FORK_VERSION : Version
  /-- The first epoch of PQ. -/
  PQ_FORK_EPOCH : Epoch
  /-- The length of a slot, in milliseconds.

  The Phase 0 beacon chain specification sets `12000` on mainnet, §Configs, Time parameters. -/
  SLOT_DURATION_MS : UInt64
  /-- The expected time between two blocks of the deposit chain, in seconds.

  The Phase 0 beacon chain specification sets `14` on mainnet, §Configs, Time parameters. -/
  SECONDS_PER_ETH1_BLOCK : UInt64
  /-- The fewest epochs from the exit of a validator to its withdrawal.

  The Phase 0 beacon chain specification sets `2^8` on mainnet, §Configs, Time parameters. -/
  MIN_VALIDATOR_WITHDRAWABILITY_DELAY : Epoch
  /-- From Gloas: the fewest epochs from the exit of a builder to its withdrawal.

  [EIP-7732][eip-7732] defines it.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#time-parameters
  -/
  MIN_BUILDER_WITHDRAWABILITY_DELAY : Epoch
  /-- The fewest epochs from the activation of a validator to its voluntary exit.

  The Phase 0 beacon chain specification sets `2^8` on mainnet, §Configs, Time parameters. -/
  SHARD_COMMITTEE_PERIOD : Epoch
  /-- The number of blocks of the deposit chain that a vote on its state stays behind.

  The Phase 0 beacon chain specification sets `2^11` on mainnet, §Configs, Time parameters. -/
  ETH1_FOLLOW_DISTANCE : UInt64
  /-- The part of a slot, in basis points, after which a proposer does not reorganize its head.

  The Phase 0 fork choice specification sets `1667` on mainnet.

  See §Fork choice, Configs, Time parameters. -/
  PROPOSER_REORG_CUTOFF_BPS : UInt64
  /-- The part of a slot, in basis points, at which an attestation is due.

  The Phase 0 honest validator specification sets `3333` on mainnet, §Configs, Time parameters. -/
  ATTESTATION_DUE_BPS : UInt64
  /-- The part of a slot, in basis points, at which an aggregate is due.

  The Phase 0 honest validator specification sets `6667` on mainnet, §Configs, Time parameters. -/
  AGGREGATE_DUE_BPS : UInt64
  /-- From Altair: the part of a slot, in basis points, at which a sync committee message is due.

  The Altair honest validator specification sets `3333` on mainnet, §Configs, Time parameters. -/
  SYNC_MESSAGE_DUE_BPS : UInt64
  /-- From Altair: the part of a slot, in basis points, at which a contribution is due.

  The Altair honest validator specification sets `6667` on mainnet, §Configs, Time parameters. -/
  CONTRIBUTION_DUE_BPS : UInt64
  /-- From Gloas: the part of a slot, in basis points, at which an attestation is due.

  [EIP-7732][eip-7732] gives it.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
  -/
  ATTESTATION_DUE_BPS_GLOAS : UInt64
  /-- From Gloas: the part of a slot, in basis points, at which an aggregate is due.

  [EIP-7732 §Fork-Choice changes][eip-7732] sets `5000` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes -/
  AGGREGATE_DUE_BPS_GLOAS : UInt64
  /-- From Gloas: the part of a slot, in basis points, at which a sync committee message is due.

  [EIP-7732 §Fork-Choice changes][eip-7732] sets `2500` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes -/
  SYNC_MESSAGE_DUE_BPS_GLOAS : UInt64
  /-- From Gloas: the part of a slot, in basis points, at which a contribution is due.

  [EIP-7732 §Fork-Choice changes][eip-7732] sets `5000` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes -/
  CONTRIBUTION_DUE_BPS_GLOAS : UInt64
  /-- From Gloas: the part of a slot, in basis points, by which the payload must be seen.

  [EIP-7732 §Fork-Choice changes][eip-7732] sets `5000` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes -/
  PAYLOAD_DUE_BPS : UInt64
  /-- From Gloas: the part of a slot, in basis points, at which a payload attestation is due.

  [EIP-7732 §Fork-Choice changes][eip-7732] sets `7500` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes -/
  PAYLOAD_ATTESTATION_DUE_BPS : UInt64
  /-- From Altair: the inactivity score that a validator gains in each epoch that it misses.

  The Altair beacon chain specification sets `2^2` on mainnet, §Configs, Inactivity penalties. -/
  INACTIVITY_SCORE_BIAS : UInt64
  /-- From Altair: the most inactivity score that a validator loses in an epoch without a leak.

  The Altair beacon chain specification sets `2^4` on mainnet, §Configs, Inactivity penalties. -/
  INACTIVITY_SCORE_RECOVERY_RATE : UInt64
  /-- An active validator whose effective balance is at most this amount is ejected.

  The Phase 0 beacon chain specification sets `2^4 * 10^9` on mainnet, §Configs, Validator cycle. -/
  EJECTION_BALANCE : Gwei
  /-- Before Electra: the smallest churn limit, as a count of validators.

  The Phase 0 beacon chain specification sets `2^2` on mainnet, §Configs, Validator cycle. -/
  MIN_PER_EPOCH_CHURN_LIMIT : UInt64
  /-- The active validators divided by this give the churn limit, and from Electra their balance.

  The Phase 0 beacon chain specification sets `2^16` on mainnet, §Configs, Validator cycle. -/
  CHURN_LIMIT_QUOTIENT : UInt64
  /-- In Deneb: the largest churn limit for activations, as a count of validators.

  [EIP-7514 §Constants][eip-7514] sets `2^3` on mainnet.

  [eip-7514]: https://eips.ethereum.org/EIPS/eip-7514#constants -/
  MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT : UInt64
  /-- From Electra: the smallest churn limit, as a balance.

  The Electra beacon chain specification sets `2^7 * 10^9` on mainnet, §Configs, Validator cycle. -/
  MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA : Gwei
  /-- From Electra: the largest churn limit for activations and exits, as a balance.

  The Electra beacon chain specification sets `2^8 * 10^9` on mainnet, §Configs, Validator cycle. -/
  MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT : Gwei
  /-- From Gloas: the active balance divided by this gives the churn of activations and exits.

  [EIP-8061][eip-8061] defines it.

  [eip-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#configuration
  -/
  CHURN_LIMIT_QUOTIENT_GLOAS : UInt64
  /-- From Gloas: the active balance divided by this gives the churn of consolidations.

  [EIP-8061 §Configuration][eip-8061] sets `2^16` on mainnet.

  [eip-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#configuration -/
  CONSOLIDATION_CHURN_LIMIT_QUOTIENT : UInt64
  /-- From Gloas: the largest churn for activations, as a balance.

  [EIP-8061][eip-8061] names it without the Gloas suffix and writes `2^8`, with no unit.

  The Gloas beacon chain specification gives it in Gwei, `2^8 * 10^9`, §Validator cycle.

  [eip-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#configuration
  -/
  MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS : Gwei
  /-- The boost of the weight of a timely proposal, in percent of a committee's weight.

  The Phase 0 fork choice specification sets `40` on mainnet, §Fork choice, Configs. -/
  PROPOSER_SCORE_BOOST : UInt64
  /-- A late head is reorganized only below this weight, in percent of a committee's weight.

  The Phase 0 fork choice specification sets `20` on mainnet, §Fork choice, Configs. -/
  REORG_HEAD_WEIGHT_THRESHOLD : UInt64
  /-- A late head is reorganized only when its parent weighs more, in percent of a committee.

  The Phase 0 fork choice specification sets `160` on mainnet, §Fork choice, Configs. -/
  REORG_PARENT_WEIGHT_THRESHOLD : UInt64
  /-- A late head is reorganized only when finality is at most this many epochs behind.

  The Phase 0 fork choice specification sets `2` on mainnet, §Fork choice, Configs. -/
  REORG_MAX_EPOCHS_SINCE_FINALIZATION : Epoch
  /-- From Fulu to PQ, blocks of this epoch and later carry no attester slashing.

  From this epoch to PQ, the topic of attester slashings ignores every message.

  The Fulu fork choice specification sets `501248` on mainnet, §Configs.

  EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End, sets the same.

  It sets `373880` on Sepolia and `148672` on Hoodi.

  The pause ends at Izar, the upgrade to post-quantum signatures, which EthLib calls PQ.

  The minimal configuration sets `FAR_FUTURE_EPOCH`, so the pause never starts there. -/
  ATTESTER_SLASHINGS_DISABLED_EPOCH : Epoch
  /-- The chain ID of the deposit chain.

  The Phase 0 deposit contract specification sets `1` on mainnet, §Configs. -/
  DEPOSIT_CHAIN_ID : UInt64
  /-- The network ID of the deposit chain.

  The Phase 0 deposit contract specification sets `1` on mainnet, §Configs. -/
  DEPOSIT_NETWORK_ID : UInt64
  /-- The address of the deposit contract.

  [EIP-2982 §Parameters][eip-2982] sets `0x00000000219ab540356cBB839Cbe05303d7705Fa` on mainnet.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters -/
  DEPOSIT_CONTRACT_ADDRESS : ExecutionAddress
  /-- The largest payload of a gossip message, a request or a response chunk, in SSZ bytes.

  The Phase 0 networking specification sets `10 * 2^20` on mainnet.

  See §Consensus-layer network interaction domains, Configs. -/
  MAX_PAYLOAD_SIZE : UInt64
  /-- Before Deneb: the most blocks in one request.

  The Phase 0 networking specification sets `2^10` on mainnet.

  See §Consensus-layer network interaction domains, Configs. -/
  MAX_REQUEST_BLOCKS : UInt64
  /-- The most slots during which an attestation can propagate.

  The Phase 0 networking specification sets `32` on mainnet.

  See §Consensus-layer network interaction domains, Configs. -/
  ATTESTATION_PROPAGATION_SLOT_RANGE : Slot
  /-- The largest clock disparity between honest nodes, in milliseconds.

  The Phase 0 networking specification sets `500` on mainnet.

  See §Consensus-layer network interaction domains, Configs. -/
  MAXIMUM_GOSSIP_CLOCK_DISPARITY : UInt64
  /-- From Deneb: the most blocks in one request.

  The Deneb networking specification sets `2^7` on mainnet, §Configs. -/
  MAX_REQUEST_BLOCKS_DENEB : UInt64
  /-- From Deneb: the fewest recent epochs whose blob sidecars a node serves.

  [EIP-4844 §Parameters][eip-4844] sets `2^12` on mainnet.

  [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
  MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS : Epoch
  /-- In Deneb: the number of subnets of blob sidecars.

  The Deneb networking specification sets `6` on mainnet, §Configs. -/
  BLOB_SIDECAR_SUBNET_COUNT : UInt64
  /-- In Deneb: the most blobs in one block.

  The Deneb beacon chain specification sets `6` on mainnet, §Configs, Execution. -/
  MAX_BLOBS_PER_BLOCK : UInt64
  /-- From Electra: the number of subnets of blob sidecars.

  The Electra networking specification sets `9` on mainnet, §Configs. -/
  BLOB_SIDECAR_SUBNET_COUNT_ELECTRA : UInt64
  /-- From Electra: the most blobs in one block, until the blob schedule sets another limit.

  [EIP-7691 §Parameters][eip-7691] sets `9` on mainnet.

  [eip-7691]: https://eips.ethereum.org/EIPS/eip-7691#parameters -/
  MAX_BLOBS_PER_BLOCK_ELECTRA : UInt64
  /-- From Fulu: the number of custody groups.

  The Fulu data availability sampling specification sets `128` on mainnet.

  See §Configs, Custody setting. -/
  NUMBER_OF_CUSTODY_GROUPS : UInt64
  /-- From Fulu: the number of subnets of data column sidecars.

  The Fulu networking specification sets `2^7` on mainnet, §Configs. -/
  DATA_COLUMN_SIDECAR_SUBNET_COUNT : UInt64
  /-- From Fulu: the fewest samples that an honest node takes in one slot.

  The Fulu data availability sampling specification sets `8` on mainnet.

  See §Configs, Custody setting. -/
  SAMPLES_PER_SLOT : UInt64
  /-- From Fulu: the fewest custody groups of an honest node.

  The Fulu data availability sampling specification sets `4` on mainnet.

  See §Configs, Custody setting. -/
  CUSTODY_REQUIREMENT : UInt64
  /-- From Fulu: the fewest custody groups of an honest node with validators attached.

  The Fulu honest validator specification sets `8` on mainnet, §Configs, Custody setting. -/
  VALIDATOR_CUSTODY_REQUIREMENT : UInt64
  /-- From Fulu: the balance of attached validators that adds one custody group.

  The Fulu honest validator specification sets `32 * 10^9` on mainnet, §Configs, Custody setting. -/
  BALANCE_PER_ADDITIONAL_CUSTODY_GROUP : Gwei
  /-- From Fulu: the fewest recent epochs whose data column sidecars a node serves.

  The Fulu networking specification sets `2^12` on mainnet, §Configs. -/
  MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS : Epoch
  /-- From Gloas: the most execution payload envelopes in one request.

  The Gloas networking specification sets `2^7` on mainnet, §Configs. -/
  MAX_REQUEST_PAYLOADS : UInt64
  /-- From Gloas: a lower bound on the gas that one transaction uses.

  So a payload of gas limit `g` can hold at most `floor(g / MIN_TRANSACTION_GAS)` transactions.

  The cheapest transaction of Glamsterdam uses 12,000 gas, well above this bound.

  The Gloas networking specification sets `2^12` on mainnet, §Configs. -/
  MIN_TRANSACTION_GAS : UInt64
  /-- From Fulu: the limits of blobs from given epochs, as EIP-7892 allows. -/
  BLOB_SCHEDULE : List BlobScheduleEntry
  /-- From Gloas: the gas limits that the schedule recommends from given epochs.

  It adds no validity rule.

  [EIP-8261][eip-8261] defines it.

  [eip-8261]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8261.md#gas-limit-schedule
  -/
  GAS_LIMIT_SCHEDULE : List GasLimitScheduleEntry
  /-- The largest share of Byzantine validators, in percent, that fast confirmation assumes.

  The Phase 0 fast confirmation specification sets `25` on mainnet.

  See §Fast Confirmation Rule, Configs. -/
  CONFIRMATION_BYZANTINE_THRESHOLD : UInt64
  /-- From PQ: the epochs from the fork until a validator that did not register can withdraw.

  Such a validator exits at the fork, unless it could already withdraw earlier. -/
  UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY : Epoch
  /-- From PQ: the time in a slot, in basis points, when the first aggregator stops collecting. -/
  AGGREGATION_CUTOFF_BPS : UInt64
  /-- From PQ: the time in a slot, in basis points, when the first aggregate is due. -/
  AGGREGATE_DUE_BPS_PQ : UInt64
  /-- From PQ: the delay, in basis points of a slot, of each aggregator after the one before. -/
  AGGREGATOR_DELAY_BPS : UInt64
  /-- From PQ: the most committees in one slot, for devnets only.

  It is at most the most committees in one slot of the preset.

  A rotation that lists counts needs it to be at least one. -/
  X_MAX_COMMITTEE_COUNT_PER_SLOT : UInt64
  /-- From PQ: the committee counts of a rotation from genesis, for devnets only.

  Each count holds for eight epochs, and the rotation then returns to the first.

  The empty list turns the rotation off. -/
  X_COMMITTEE_COUNTS : List UInt64
  /-- From PQ: the number of attestation subnets. -/
  ATTESTATION_SUBNET_COUNT_PQ : UInt64
  /-- From PQ: the number of attestation subnets that each node subscribes to. -/
  SUBNETS_PER_NODE_PQ : UInt64
  deriving DecidableEq, Repr

namespace Config

/-- The configuration of mainnet. -/
def mainnet : Config where
  PRESET_BASE := "mainnet"
  CONFIG_NAME := "mainnet"
  TERMINAL_TOTAL_DIFFICULTY := 58750000000000000000000
  TERMINAL_BLOCK_HASH := Vector.replicate 32 0
  TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH := FAR_FUTURE_EPOCH
  MIN_GENESIS_ACTIVE_VALIDATOR_COUNT := 2 ^ 14
  MIN_GENESIS_TIME := 1606824000
  GENESIS_FORK_VERSION := #v[0x00, 0x00, 0x00, 0x00]
  GENESIS_DELAY := 604800
  ALTAIR_FORK_VERSION := #v[0x01, 0x00, 0x00, 0x00]
  ALTAIR_FORK_EPOCH := 74240
  BELLATRIX_FORK_VERSION := #v[0x02, 0x00, 0x00, 0x00]
  BELLATRIX_FORK_EPOCH := 144896
  CAPELLA_FORK_VERSION := #v[0x03, 0x00, 0x00, 0x00]
  CAPELLA_FORK_EPOCH := 194048
  DENEB_FORK_VERSION := #v[0x04, 0x00, 0x00, 0x00]
  DENEB_FORK_EPOCH := 269568
  ELECTRA_FORK_VERSION := #v[0x05, 0x00, 0x00, 0x00]
  ELECTRA_FORK_EPOCH := 364032
  FULU_FORK_VERSION := #v[0x06, 0x00, 0x00, 0x00]
  FULU_FORK_EPOCH := 411392
  GLOAS_FORK_VERSION := #v[0x07, 0x00, 0x00, 0x00]
  GLOAS_FORK_EPOCH := 505600
  HEZE_FORK_VERSION := #v[0x08, 0x00, 0x00, 0x00]
  HEZE_FORK_EPOCH := FAR_FUTURE_EPOCH
  PQ_FORK_VERSION := #v[0xe0, 0x00, 0x00, 0x00]
  PQ_FORK_EPOCH := FAR_FUTURE_EPOCH
  SLOT_DURATION_MS := 12000
  SECONDS_PER_ETH1_BLOCK := 14
  MIN_VALIDATOR_WITHDRAWABILITY_DELAY := 2 ^ 8
  MIN_BUILDER_WITHDRAWABILITY_DELAY := 2 ^ 6
  SHARD_COMMITTEE_PERIOD := 2 ^ 8
  ETH1_FOLLOW_DISTANCE := 2 ^ 11
  PROPOSER_REORG_CUTOFF_BPS := 1667
  ATTESTATION_DUE_BPS := 3333
  AGGREGATE_DUE_BPS := 6667
  SYNC_MESSAGE_DUE_BPS := 3333
  CONTRIBUTION_DUE_BPS := 6667
  ATTESTATION_DUE_BPS_GLOAS := 2500
  AGGREGATE_DUE_BPS_GLOAS := 5000
  SYNC_MESSAGE_DUE_BPS_GLOAS := 2500
  CONTRIBUTION_DUE_BPS_GLOAS := 5000
  PAYLOAD_DUE_BPS := 5000
  PAYLOAD_ATTESTATION_DUE_BPS := 7500
  INACTIVITY_SCORE_BIAS := 2 ^ 2
  INACTIVITY_SCORE_RECOVERY_RATE := 2 ^ 4
  EJECTION_BALANCE := 2 ^ 4 * 10 ^ 9
  MIN_PER_EPOCH_CHURN_LIMIT := 2 ^ 2
  CHURN_LIMIT_QUOTIENT := 2 ^ 16
  MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT := 2 ^ 3
  MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 2 ^ 7 * 10 ^ 9
  MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT := 2 ^ 8 * 10 ^ 9
  CHURN_LIMIT_QUOTIENT_GLOAS := 2 ^ 15
  CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 2 ^ 16
  MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS := 2 ^ 8 * 10 ^ 9
  PROPOSER_SCORE_BOOST := 40
  REORG_HEAD_WEIGHT_THRESHOLD := 20
  REORG_PARENT_WEIGHT_THRESHOLD := 160
  REORG_MAX_EPOCHS_SINCE_FINALIZATION := 2
  ATTESTER_SLASHINGS_DISABLED_EPOCH := 501248
  DEPOSIT_CHAIN_ID := 1
  DEPOSIT_NETWORK_ID := 1
  DEPOSIT_CONTRACT_ADDRESS := #v[0x00, 0x00, 0x00, 0x00, 0x21, 0x9a, 0xb5, 0x40, 0x35, 0x6c,
    0xbb, 0x83, 0x9c, 0xbe, 0x05, 0x30, 0x3d, 0x77, 0x05, 0xfa]
  -- 10 MiB.
  MAX_PAYLOAD_SIZE := 10 * 2 ^ 20
  MAX_REQUEST_BLOCKS := 2 ^ 10
  EPOCHS_PER_SUBNET_SUBSCRIPTION := 2 ^ 8
  ATTESTATION_PROPAGATION_SLOT_RANGE := 32
  MAXIMUM_GOSSIP_CLOCK_DISPARITY := 500
  SUBNETS_PER_NODE := 2
  ATTESTATION_SUBNET_COUNT := 2 ^ 6
  ATTESTATION_SUBNET_EXTRA_BITS := 0
  MAX_REQUEST_BLOCKS_DENEB := 2 ^ 7
  MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS := 2 ^ 12
  BLOB_SIDECAR_SUBNET_COUNT := 6
  MAX_BLOBS_PER_BLOCK := 6
  BLOB_SIDECAR_SUBNET_COUNT_ELECTRA := 9
  MAX_BLOBS_PER_BLOCK_ELECTRA := 9
  NUMBER_OF_CUSTODY_GROUPS := 128
  DATA_COLUMN_SIDECAR_SUBNET_COUNT := 2 ^ 7
  SAMPLES_PER_SLOT := 8
  CUSTODY_REQUIREMENT := 4
  VALIDATOR_CUSTODY_REQUIREMENT := 8
  BALANCE_PER_ADDITIONAL_CUSTODY_GROUP := 32 * 10 ^ 9
  MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS := 2 ^ 12
  MAX_REQUEST_PAYLOADS := 2 ^ 7
  MIN_TRANSACTION_GAS := 2 ^ 12
  -- The Fulu beacon chain specification lists these two entries, §Configs, Blob schedule.
  BLOB_SCHEDULE :=
    [{ EPOCH := 412672, MAX_BLOBS_PER_BLOCK := 15 }, { EPOCH := 419072, MAX_BLOBS_PER_BLOCK := 21 }]
  -- The Gloas beacon chain specification lists this entry, §Configs, Gas limit schedule.
  GAS_LIMIT_SCHEDULE := [{ EPOCH := 505600, GAS_LIMIT := 200000000 }]
  CONFIRMATION_BYZANTINE_THRESHOLD := 25
  UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY := 2 ^ 14
  AGGREGATION_CUTOFF_BPS := 4000
  AGGREGATE_DUE_BPS_PQ := 6000
  AGGREGATOR_DELAY_BPS := 500
  X_MAX_COMMITTEE_COUNT_PER_SLOT := 2 ^ 4
  X_COMMITTEE_COUNTS := []
  ATTESTATION_SUBNET_COUNT_PQ := 2 ^ 4
  SUBNETS_PER_NODE_PQ := 1

/-- The minimal configuration, which the minimal preset uses for tests. -/
def minimal : Config :=
  { mainnet with
    PRESET_BASE := "minimal"
    CONFIG_NAME := "minimal"
    TERMINAL_TOTAL_DIFFICULTY :=
      115792089237316195423570985008687907853269984665640564039457584007913129638912
    MIN_GENESIS_ACTIVE_VALIDATOR_COUNT := 64
    MIN_GENESIS_TIME := 1578009600
    GENESIS_FORK_VERSION := #v[0x00, 0x00, 0x00, 0x01]
    GENESIS_DELAY := 300
    ALTAIR_FORK_VERSION := #v[0x01, 0x00, 0x00, 0x01]
    ALTAIR_FORK_EPOCH := FAR_FUTURE_EPOCH
    BELLATRIX_FORK_VERSION := #v[0x02, 0x00, 0x00, 0x01]
    BELLATRIX_FORK_EPOCH := FAR_FUTURE_EPOCH
    CAPELLA_FORK_VERSION := #v[0x03, 0x00, 0x00, 0x01]
    CAPELLA_FORK_EPOCH := FAR_FUTURE_EPOCH
    DENEB_FORK_VERSION := #v[0x04, 0x00, 0x00, 0x01]
    DENEB_FORK_EPOCH := FAR_FUTURE_EPOCH
    ELECTRA_FORK_VERSION := #v[0x05, 0x00, 0x00, 0x01]
    ELECTRA_FORK_EPOCH := FAR_FUTURE_EPOCH
    FULU_FORK_VERSION := #v[0x06, 0x00, 0x00, 0x01]
    FULU_FORK_EPOCH := FAR_FUTURE_EPOCH
    GLOAS_FORK_VERSION := #v[0x07, 0x00, 0x00, 0x01]
    GLOAS_FORK_EPOCH := FAR_FUTURE_EPOCH
    HEZE_FORK_VERSION := #v[0x08, 0x00, 0x00, 0x01]
    PQ_FORK_VERSION := #v[0xe0, 0x00, 0x00, 0x01]
    SLOT_DURATION_MS := 6000
    ATTESTER_SLASHINGS_DISABLED_EPOCH := FAR_FUTURE_EPOCH
    MIN_BUILDER_WITHDRAWABILITY_DELAY := 2
    SHARD_COMMITTEE_PERIOD := 64
    ETH1_FOLLOW_DISTANCE := 16
    MIN_PER_EPOCH_CHURN_LIMIT := 2
    CHURN_LIMIT_QUOTIENT := 32
    MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT := 4
    MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 64000000000
    MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT := 128000000000
    CHURN_LIMIT_QUOTIENT_GLOAS := 16
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 32
    MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS := 128000000000
    DEPOSIT_CHAIN_ID := 5
    DEPOSIT_NETWORK_ID := 5
    DEPOSIT_CONTRACT_ADDRESS := #v[0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34, 0x56, 0x78, 0x90,
      0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34, 0x56, 0x78, 0x90]
    BLOB_SCHEDULE := []
    GAS_LIMIT_SCHEDULE := []
    X_MAX_COMMITTEE_COUNT_PER_SLOT := 2 ^ 2 }

/-- The configuration of the Sepolia test network, from its [configuration file][sepolia].

Every value that differs from mainnet is set below.

The file sets no Heze values, no lower gas bound of a transaction and no confirmation threshold.

Those keep their mainnet values, so Heze never starts on Sepolia.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954 sets its epoch, §Activation and End.

[sepolia]: https://github.com/eth-clients/sepolia/blob/7b1b9d9549787b6bbf538f943304c4cf84f7e39e/metadata/config.yaml
-/
def sepolia : Config :=
  { mainnet with
    CONFIG_NAME := "sepolia"
    -- Sepolia left proof of work at this total difficulty, after the block of this hash.
    --
    -- The hash replaces the difficulty check, and a merge block before epoch 3599 is refused.
    TERMINAL_TOTAL_DIFFICULTY := 17000000000000000
    TERMINAL_BLOCK_HASH := #v[0xd0, 0x7c, 0xce, 0x97, 0x85, 0xd3, 0x9c, 0x0d, 0xd2, 0x40, 0x9b,
      0x7d, 0x8e, 0x69, 0xd6, 0xbf, 0xf2, 0x6a, 0x69, 0xa0, 0xfa, 0x53, 0x08, 0xac, 0x78, 0x1c,
      0x63, 0xff, 0xe2, 0xa3, 0x7b, 0xc1]
    TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH := 3599
    -- The genesis values.
    MIN_GENESIS_ACTIVE_VALIDATOR_COUNT := 1300
    MIN_GENESIS_TIME := 1655647200
    GENESIS_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x69]
    GENESIS_DELAY := 86400
    -- Each fork from Altair to Gloas, with its version and its first epoch.
    ALTAIR_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x70]
    ALTAIR_FORK_EPOCH := 50
    BELLATRIX_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x71]
    BELLATRIX_FORK_EPOCH := 100
    CAPELLA_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x72]
    CAPELLA_FORK_EPOCH := 56832
    DENEB_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x73]
    DENEB_FORK_EPOCH := 132608
    ELECTRA_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x74]
    ELECTRA_FORK_EPOCH := 222464
    FULU_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x75]
    FULU_FORK_EPOCH := 272640
    GLOAS_FORK_VERSION := #v[0x90, 0x00, 0x00, 0x76]
    GLOAS_FORK_EPOCH := 353024
    -- The deposit contract, on the Sepolia execution chain.
    DEPOSIT_CHAIN_ID := 11155111
    DEPOSIT_NETWORK_ID := 11155111
    DEPOSIT_CONTRACT_ADDRESS := #v[0x7f, 0x02, 0xc3, 0xe3, 0xc9, 0x8b, 0x13, 0x30, 0x55, 0xb8,
      0xb3, 0x48, 0xb2, 0xac, 0x62, 0x56, 0x69, 0xed, 0x29, 0x5d]
    -- The blob limits of BPO1 and BPO2.
    BLOB_SCHEDULE :=
      [{ EPOCH := 274176, MAX_BLOBS_PER_BLOCK := 15 },
        { EPOCH := 275712, MAX_BLOBS_PER_BLOCK := 21 }]
    -- From Gloas, a gas limit of 200 million.
    GAS_LIMIT_SCHEDULE := [{ EPOCH := 353024, GAS_LIMIT := 200000000 }]
    -- From this epoch, EIP-8560 disables attester slashings.
    ATTESTER_SLASHINGS_DISABLED_EPOCH := 373880 }

/-- The configuration of the Hoodi test network, from its [configuration file][hoodi].

Every value that differs from mainnet is set below.

The file sets no Heze values and no confirmation threshold.

Those keep their mainnet values, so Heze never starts on Hoodi.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954 sets its epoch, §Activation and End.

[hoodi]: https://github.com/eth-clients/hoodi/blob/615af5e5c734f1515f1ee1b9f935220bb2601b50/metadata/config.yaml
-/
def hoodi : Config :=
  { mainnet with
    CONFIG_NAME := "hoodi"
    -- Hoodi has no proof of work: it starts merged, so its terminal total difficulty is 0.
    TERMINAL_TOTAL_DIFFICULTY := 0
    -- The genesis values.
    MIN_GENESIS_TIME := 1742212800
    GENESIS_FORK_VERSION := #v[0x10, 0x00, 0x09, 0x10]
    GENESIS_DELAY := 600
    -- Each fork from Altair to Gloas, with its version and its first epoch.
    --
    -- Every fork up to Deneb starts at epoch 0.
    ALTAIR_FORK_VERSION := #v[0x20, 0x00, 0x09, 0x10]
    ALTAIR_FORK_EPOCH := 0
    BELLATRIX_FORK_VERSION := #v[0x30, 0x00, 0x09, 0x10]
    BELLATRIX_FORK_EPOCH := 0
    CAPELLA_FORK_VERSION := #v[0x40, 0x00, 0x09, 0x10]
    CAPELLA_FORK_EPOCH := 0
    DENEB_FORK_VERSION := #v[0x50, 0x00, 0x09, 0x10]
    DENEB_FORK_EPOCH := 0
    ELECTRA_FORK_VERSION := #v[0x60, 0x00, 0x09, 0x10]
    ELECTRA_FORK_EPOCH := 2048
    FULU_FORK_VERSION := #v[0x70, 0x00, 0x09, 0x10]
    FULU_FORK_EPOCH := 50688
    GLOAS_FORK_VERSION := #v[0x80, 0x00, 0x09, 0x10]
    GLOAS_FORK_EPOCH := 143616
    -- An execution block every 12 seconds, against 14 on mainnet.
    SECONDS_PER_ETH1_BLOCK := 12
    -- The deposit contract at its mainnet address, on the Hoodi execution chain.
    DEPOSIT_CHAIN_ID := 560048
    DEPOSIT_NETWORK_ID := 560048
    -- The blob limits of BPO1 and BPO2.
    BLOB_SCHEDULE :=
      [{ EPOCH := 52480, MAX_BLOBS_PER_BLOCK := 15 }, { EPOCH := 54016, MAX_BLOBS_PER_BLOCK := 21 }]
    -- From Gloas, a gas limit of 200 million.
    GAS_LIMIT_SCHEDULE := [{ EPOCH := 143616, GAS_LIMIT := 200000000 }]
    -- From this epoch, EIP-8560 disables attester slashings.
    ATTESTER_SLASHINGS_DISABLED_EPOCH := 148672 }

end Config

end EthLib.Consensus
