module

public import EthLib.Base.Fork
public import EthLib.Consensus.Types

/-!
# `Consensus.Preset`

A preset fixes the values that differ between modes of operation, such as mainnet and testing.

It holds each value under the name of its source, so a value that a fork replaces has two fields.

The parameters at a fork take, for each such value, the field in force at that fork.

The values of Gloas come from EIP-7732 and EIP-8282, in Last Call on 2026-11-03.

The values of Heze come from [EIP-8483], a Draft on 2026-12-16.

EIP-8530, a Draft on 2026-12-05, fixes 16 committees per slot and an inclusion delay of two slots.

The other values of PQ are provisional, since no EIP fixes them yet.

From Gloas the list types declare their limits, so no preset bounds the size of a message for them.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The values of a preset, from Phase 0 to PQ. -/
structure Preset where
  /-- The most committees in one slot.

  The Phase 0 beacon chain specification sets `2^6` on mainnet, §Presets, Misc. -/
  MAX_COMMITTEES_PER_SLOT : UInt64
  /-- The committee size that the assignment of committees aims for.

  The Phase 0 beacon chain specification sets `2^7` on mainnet, §Presets, Misc. -/
  TARGET_COMMITTEE_SIZE : UInt64
  /-- The most validators in one committee.

  The Phase 0 beacon chain specification sets `2^11` on mainnet, §Presets, Misc. -/
  MAX_VALIDATORS_PER_COMMITTEE : UInt64
  /-- The number of rounds of the shuffle.

  The Phase 0 beacon chain specification sets `90` on mainnet, §Presets, Misc. -/
  SHUFFLE_ROUND_COUNT : UInt64
  /-- The balance increment divided by this is one step of hysteresis.

  The Phase 0 beacon chain specification sets `4` on mainnet, §Presets, Misc. -/
  HYSTERESIS_QUOTIENT : UInt64
  /-- A balance more than this many steps below the effective balance lowers it.

  The Phase 0 beacon chain specification sets `1` on mainnet, §Presets, Misc. -/
  HYSTERESIS_DOWNWARD_MULTIPLIER : UInt64
  /-- A balance more than this many steps above the effective balance raises it.

  The Phase 0 beacon chain specification sets `5` on mainnet, §Presets, Misc. -/
  HYSTERESIS_UPWARD_MULTIPLIER : UInt64
  /-- The smallest amount of a deposit.

  The Phase 0 beacon chain specification sets `2^0 * 10^9` on mainnet, §Presets, Gwei values. -/
  MIN_DEPOSIT_AMOUNT : Gwei
  /-- The largest effective balance of a validator before Electra.

  The Phase 0 beacon chain specification sets `2^5 * 10^9` on mainnet, §Presets, Gwei values. -/
  MAX_EFFECTIVE_BALANCE : Gwei
  /-- Each effective balance is a multiple of this amount.

  The Phase 0 beacon chain specification sets `2^0 * 10^9` on mainnet, §Presets, Gwei values. -/
  EFFECTIVE_BALANCE_INCREMENT : Gwei
  /-- The fewest slots from the slot of an attestation to the block that includes it.

  The Phase 0 beacon chain specification sets `2^0` on mainnet, §Presets, Time parameters. -/
  MIN_ATTESTATION_INCLUSION_DELAY : Slot
  /-- The number of slots in one epoch.

  The Phase 0 beacon chain specification sets `2^5` on mainnet, §Presets, Time parameters. -/
  SLOTS_PER_EPOCH : Slot
  /-- The committees of an epoch are fixed at least this many epochs before it starts.

  The Phase 0 beacon chain specification sets `2^0` on mainnet, §Presets, Time parameters. -/
  MIN_SEED_LOOKAHEAD : Epoch
  /-- An activation or an exit takes effect one more than this many epochs after the current one.

  The Phase 0 beacon chain specification sets `2^2` on mainnet, §Presets, Time parameters. -/
  MAX_SEED_LOOKAHEAD : Epoch
  /-- The number of epochs in one period of votes on the state of the deposit contract.

  The Phase 0 beacon chain specification sets `2^6` on mainnet, §Presets, Time parameters. -/
  EPOCHS_PER_ETH1_VOTING_PERIOD : Epoch
  /-- The number of recent block roots and state roots that the state keeps.

  The Phase 0 beacon chain specification sets `2^13` on mainnet, §Presets, Time parameters. -/
  SLOTS_PER_HISTORICAL_ROOT : Slot
  /-- The inactivity leak starts when finality lags the previous epoch by more than this.

  The Phase 0 beacon chain specification sets `2^2` on mainnet, §Presets, Time parameters. -/
  MIN_EPOCHS_TO_INACTIVITY_PENALTY : Epoch
  /-- The number of recent epochs whose RANDAO mix the state keeps.

  The Phase 0 beacon chain specification sets `2^16` on mainnet, §Presets, State list lengths. -/
  EPOCHS_PER_HISTORICAL_VECTOR : Epoch
  /-- The number of recent epochs whose slashed balance the state keeps.

  The Phase 0 beacon chain specification sets `2^13` on mainnet, §Presets, State list lengths. -/
  EPOCHS_PER_SLASHINGS_VECTOR : Epoch
  /-- The most historical roots that the state can hold.

  The Phase 0 beacon chain specification sets `2^24` on mainnet, §Presets, State list lengths. -/
  HISTORICAL_ROOTS_LIMIT : UInt64
  /-- Before Gloas: the most validators that the registry can hold.

  From Gloas the registry has no limit, and an added validator needs only a 64-bit index.

  A validator at a position of 2^40 or more would then read as a builder in a withdrawal.

  At every fork the value bounds the lists with one entry per validator in the API messages.

  The Phase 0 beacon chain specification sets `2^40` on mainnet, §Presets, State list lengths. -/
  VALIDATOR_REGISTRY_LIMIT : UInt64
  /-- The factor that scales the base reward.

  [EIP-2982 §Parameters][eip-2982] sets `2^6` on mainnet.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters -/
  BASE_REWARD_FACTOR : UInt64
  /-- Before Electra: the slashed effective balance divided by this is the whistleblower reward.

  The Phase 0 beacon chain specification sets `2^9` on mainnet, §Presets, Rewards and penalties. -/
  WHISTLEBLOWER_REWARD_QUOTIENT : UInt64
  /-- In Phase 0: a reward divided by this is the share of the block proposer.

  The Phase 0 beacon chain specification sets `2^3` on mainnet, §Presets, Rewards and penalties. -/
  PROPOSER_REWARD_QUOTIENT : UInt64
  /-- In Phase 0: the divisor of the inactivity penalty.

  [EIP-2982][eip-2982] sets it to four times its final value, so the inactivity leak is slower.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#initial-punitive-parameters -/
  INACTIVITY_PENALTY_QUOTIENT : UInt64
  /-- In Phase 0: the effective balance divided by this is the first penalty of a slashing.

  [EIP-2982 §Parameters][eip-2982] sets `2^7` on mainnet.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters -/
  MIN_SLASHING_PENALTY_QUOTIENT : UInt64
  /-- In Phase 0: the factor of the total slashed balance in the penalty of a slashing.

  [EIP-2982 §Parameters][eip-2982] sets `1` on mainnet.

  [eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters -/
  PROPORTIONAL_SLASHING_MULTIPLIER : UInt64
  /-- The most proposer slashings in one block.

  The Phase 0 beacon chain specification sets `2^4` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_PROPOSER_SLASHINGS : UInt64
  /-- Before Electra: the most attester slashings in one block.

  The Phase 0 beacon chain specification sets `2^1` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_ATTESTER_SLASHINGS : UInt64
  /-- Before Electra: the most attestations in one block.

  The Phase 0 beacon chain specification sets `2^7` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_ATTESTATIONS : UInt64
  /-- The most deposits in one block.

  The Phase 0 beacon chain specification sets `2^4` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_DEPOSITS : UInt64
  /-- The most voluntary exits in one block.

  The Phase 0 beacon chain specification sets `2^4` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_VOLUNTARY_EXITS : UInt64
  /-- In Altair: the divisor of the inactivity penalty.

  The Altair beacon chain specification sets `3 * 2^24` on mainnet.

  See §Presets, Rewards and penalties. -/
  INACTIVITY_PENALTY_QUOTIENT_ALTAIR : UInt64
  /-- In Altair: the effective balance divided by this is the first penalty of a slashing.

  The Altair beacon chain specification sets `2^6` on mainnet, §Presets, Rewards and penalties. -/
  MIN_SLASHING_PENALTY_QUOTIENT_ALTAIR : UInt64
  /-- In Altair: the factor of the total slashed balance in the penalty of a slashing.

  The Altair beacon chain specification sets `2` on mainnet, §Presets, Rewards and penalties. -/
  PROPORTIONAL_SLASHING_MULTIPLIER_ALTAIR : UInt64
  /-- From Altair: the number of members of a sync committee.

  The Altair beacon chain specification sets `2^9` on mainnet, §Presets, Sync committee. -/
  SYNC_COMMITTEE_SIZE : UInt64
  /-- From Altair: the number of epochs that one sync committee serves.

  The Altair beacon chain specification sets `2^8` on mainnet, §Presets, Sync committee. -/
  EPOCHS_PER_SYNC_COMMITTEE_PERIOD : Epoch
  /-- From Altair: a light client accepts an update only with at least this many signers.

  The Altair light client sync protocol sets `1` on mainnet, §Presets, Misc. -/
  MIN_SYNC_COMMITTEE_PARTICIPANTS : UInt64
  /-- From Altair: the age in slots past which a light client forces its best update.

  The age runs from the slot of its finalized header to the current slot.

  The Altair light client sync protocol gives `32 * 256 = 8192` on mainnet, §Presets, Misc. -/
  UPDATE_TIMEOUT : Slot
  /-- From Bellatrix: the divisor of the inactivity penalty.

  The Bellatrix beacon chain specification sets `2^24` on mainnet.

  See §Presets, Rewards and penalties. -/
  INACTIVITY_PENALTY_QUOTIENT_BELLATRIX : UInt64
  /-- From Bellatrix to Deneb: the effective balance divided by this is the first penalty.

  The Bellatrix beacon chain specification sets `2^5` on mainnet.

  See §Presets, Rewards and penalties. -/
  MIN_SLASHING_PENALTY_QUOTIENT_BELLATRIX : UInt64
  /-- From Bellatrix: the factor of the total slashed balance in the penalty of a slashing.

  The Bellatrix beacon chain specification sets `3` on mainnet, §Presets, Rewards and penalties. -/
  PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX : UInt64
  /-- From Bellatrix: the most bytes in one transaction of an execution payload.

  The Bellatrix beacon chain specification sets `2^30` on mainnet, §Presets, Execution. -/
  MAX_BYTES_PER_TRANSACTION : UInt64
  /-- From Bellatrix: the most transactions in one execution payload.

  The Bellatrix beacon chain specification sets `2^20` on mainnet, §Presets, Execution. -/
  MAX_TRANSACTIONS_PER_PAYLOAD : UInt64
  /-- From Bellatrix: the number of bytes of the logs bloom of an execution payload.

  The Bellatrix beacon chain specification sets `2^8` on mainnet, §Presets, Execution. -/
  BYTES_PER_LOGS_BLOOM : UInt64
  /-- From Bellatrix: the most bytes of extra data in an execution payload.

  The Bellatrix beacon chain specification sets `2^5` on mainnet, §Presets, Execution. -/
  MAX_EXTRA_DATA_BYTES : UInt64
  /-- From Capella to Heze: the most changes of withdrawal credentials in one block.

  The Capella beacon chain specification sets `2^4` on mainnet.

  See §Presets, Max operations per block. -/
  MAX_BLS_TO_EXECUTION_CHANGES : UInt64
  /-- From Capella: the most withdrawals in one execution payload.

  The Capella beacon chain specification sets `2^4` on mainnet, §Presets, Execution. -/
  MAX_WITHDRAWALS_PER_PAYLOAD : UInt64
  /-- From Capella: the most validators that one sweep for withdrawals reads.

  The Capella beacon chain specification sets `2^14` on mainnet.

  See §Presets, Withdrawals processing. -/
  MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP : UInt64
  /-- From Deneb: the most blob commitments in one block.

  The Deneb beacon chain specification sets `2^12` on mainnet, §Presets, Execution. -/
  MAX_BLOB_COMMITMENTS_PER_BLOCK : UInt64
  /-- From Deneb: the depth of the proof that one blob commitment is in a block body.

  The Deneb networking specification sets `17` on mainnet, §Presets. -/
  KZG_COMMITMENT_INCLUSION_PROOF_DEPTH : UInt64
  /-- From Deneb: the number of field elements in a blob.

  [EIP-4844 §Parameters][eip-4844] sets `4096` on mainnet.

  [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
  FIELD_ELEMENTS_PER_BLOB : UInt64
  /-- From Electra: the balance that activates a validator.

  It is also the largest effective balance without compounding.

  [EIP-7251](https://eips.ethereum.org/EIPS/eip-7251#consensus-layer) defines it. -/
  MIN_ACTIVATION_BALANCE : Gwei
  /-- From Electra: the largest effective balance of a compounding validator.

  [EIP-7251](https://eips.ethereum.org/EIPS/eip-7251#consensus-layer) defines it. -/
  MAX_EFFECTIVE_BALANCE_ELECTRA : Gwei
  /-- From Electra: the effective balance divided by this is the first penalty of a slashing.

  The Electra beacon chain specification sets `2^12` on mainnet, §Presets, Rewards and penalties. -/
  MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA : UInt64
  /-- From Electra: the slashed effective balance divided by this is the whistleblower reward.

  The Electra beacon chain specification sets `2^12` on mainnet, §Presets, Rewards and penalties. -/
  WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA : UInt64
  /-- From Electra to before Gloas: the most pending deposits that the state can hold.

  From Gloas the queue of pending deposits has no limit.

  The Electra beacon chain specification sets `2^27` on mainnet, §Presets, State list lengths. -/
  PENDING_DEPOSITS_LIMIT : UInt64
  /-- From Electra: the most pending partial withdrawals that the state can hold.

  The Electra beacon chain specification sets `2^27` on mainnet, §Presets, State list lengths. -/
  PENDING_PARTIAL_WITHDRAWALS_LIMIT : UInt64
  /-- From Electra: the most pending consolidations that the state can hold.

  The Electra beacon chain specification sets `2^18` on mainnet, §Presets, State list lengths. -/
  PENDING_CONSOLIDATIONS_LIMIT : UInt64
  /-- From Electra: the most attester slashings in one block.

  [EIP-7549](https://eips.ethereum.org/EIPS/eip-7549#max_attester_slashings-value) lowers it. -/
  MAX_ATTESTER_SLASHINGS_ELECTRA : UInt64
  /-- From Electra: the most attestations in one block.

  [EIP-7549](https://eips.ethereum.org/EIPS/eip-7549#max_attestations-value) lowers it. -/
  MAX_ATTESTATIONS_ELECTRA : UInt64
  /-- From Electra: the most deposit requests in one execution payload.

  The Electra beacon chain specification sets `2^13` on mainnet, §Presets, Execution. -/
  MAX_DEPOSIT_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Electra: the most withdrawal requests in one execution payload.

  The Electra beacon chain specification sets `2^4` on mainnet, §Presets, Execution. -/
  MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Electra: the most consolidation requests in one execution payload.

  The Electra beacon chain specification sets `2^1` on mainnet, §Presets, Execution. -/
  MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Electra: the most pending partial withdrawals that one sweep processes.

  The Electra beacon chain specification sets `2^3` on mainnet, §Presets, Withdrawals processing. -/
  MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP : UInt64
  /-- From Electra: the most pending deposits that one epoch processes.

  The Electra beacon chain specification sets `2^4` on mainnet.

  See §Presets, Pending deposits processing. -/
  MAX_PENDING_DEPOSITS_PER_EPOCH : UInt64
  /-- From Fulu: the depth of the proof that the list of blob commitments is in a block body.

  The Fulu networking specification sets `4` on mainnet, §Presets. -/
  KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH : UInt64
  /-- From Fulu: the number of field elements in a cell.

  The Fulu data availability sampling specification sets `64` on mainnet, §Presets, Blob. -/
  FIELD_ELEMENTS_PER_CELL : UInt64
  /-- From Gloas: the number of members of the payload timeliness committee of a slot.

  [EIP-7732][eip-7732] defines it.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#misc-1
  -/
  PTC_SIZE : UInt64
  /-- From Gloas to Heze: the most payload attestations in one block.

  [EIP-7732 §Preset, Max operations per block][eip-7732] sets `2^2` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#max-operations-per-block -/
  MAX_PAYLOAD_ATTESTATIONS : UInt64
  /-- From Gloas: the most builder deposit requests in one execution payload.

  [EIP-7732 §Preset, Execution][eip-7732] sets `2^6` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#execution -/
  MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Gloas: the most builder exit requests in one execution payload.

  [EIP-7732 §Preset, Execution][eip-7732] sets `2^4` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#execution -/
  MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Gloas: the most builders that one sweep for withdrawals reads.

  [EIP-7732 §Preset, Withdrawals processing][eip-7732] sets `2^14` on mainnet.

  [eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#withdrawals-processing -/
  MAX_BUILDERS_PER_WITHDRAWALS_SWEEP : UInt64
  /-- From Heze: the most validator PQ registration requests in one execution payload. -/
  MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD : UInt64
  /-- From Heze: the most builder PQ registration requests in one execution payload. -/
  MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD : UInt64
  /-- From PQ: the most committees in one slot, the length of the committee bits. -/
  MAX_COMMITTEES_PER_SLOT_PQ : UInt64
  /-- From PQ: the number of members of the payload timeliness committee of a slot. -/
  PTC_SIZE_PQ : UInt64
  /-- From PQ: the fewest slots from the slot of an attestation to the block that includes it.

  [EIP-8530][eip8530-delay] raises it from one slot to two.

  [eip8530-delay]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-inclusion-delay -/
  MIN_ATTESTATION_INCLUSION_DELAY_PQ : Slot
  /-- From PQ: the most bytes of a STARK proof of attestations, a placeholder value. -/
  MAX_STARK_PROOF_SIZE : UInt64
  /-- From PQ: the most attestations in one block. -/
  MAX_ATTESTATIONS_PQ : UInt64
  /-- From PQ: the most voluntary exit requests in one execution payload. -/
  MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD : UInt64
  /-- EthLib requires at least one slot in an epoch, which its sources do not state.

  So the epoch of a slot never divides by 0. -/
  SLOTS_PER_EPOCH_ne_zero : SLOTS_PER_EPOCH ≠ 0 := by decide
  /-- EthLib requires at least one epoch in a period of sync committees, unstated in its sources.

  So the period of an epoch never divides by 0. -/
  EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero : EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 := by decide
  deriving DecidableEq, Repr

namespace Preset

variable (preset : Preset)

/-- From Fulu: the number of field elements in an extended blob, twice those of a blob.

The Fulu data availability sampling specification defines it so, §Presets, Blob. -/
def FIELD_ELEMENTS_PER_EXT_BLOB : UInt64 := 2 * preset.FIELD_ELEMENTS_PER_BLOB

/-- From Fulu: the number of cells in an extended blob.

The Fulu data availability sampling specification defines it so, §Presets, Blob. -/
def CELLS_PER_EXT_BLOB : UInt64 :=
  preset.FIELD_ELEMENTS_PER_EXT_BLOB / preset.FIELD_ELEMENTS_PER_CELL

/-- From Fulu: the number of columns of the matrix of extended blobs, one for each cell.

The Fulu data availability sampling specification defines it so, §Presets, Size parameters. -/
def NUMBER_OF_COLUMNS : UInt64 := preset.CELLS_PER_EXT_BLOB

/-- The mainnet preset. -/
def mainnet : Preset where
  MAX_COMMITTEES_PER_SLOT := 2 ^ 6
  TARGET_COMMITTEE_SIZE := 2 ^ 7
  MAX_VALIDATORS_PER_COMMITTEE := 2 ^ 11
  SHUFFLE_ROUND_COUNT := 90
  HYSTERESIS_QUOTIENT := 4
  HYSTERESIS_DOWNWARD_MULTIPLIER := 1
  HYSTERESIS_UPWARD_MULTIPLIER := 5
  MIN_DEPOSIT_AMOUNT := 2 ^ 0 * 10 ^ 9
  MAX_EFFECTIVE_BALANCE := 2 ^ 5 * 10 ^ 9
  EFFECTIVE_BALANCE_INCREMENT := 2 ^ 0 * 10 ^ 9
  MIN_ATTESTATION_INCLUSION_DELAY := 2 ^ 0
  SLOTS_PER_EPOCH := 2 ^ 5
  MIN_SEED_LOOKAHEAD := 2 ^ 0
  MAX_SEED_LOOKAHEAD := 2 ^ 2
  EPOCHS_PER_ETH1_VOTING_PERIOD := 2 ^ 6
  SLOTS_PER_HISTORICAL_ROOT := 2 ^ 13
  MIN_EPOCHS_TO_INACTIVITY_PENALTY := 2 ^ 2
  EPOCHS_PER_HISTORICAL_VECTOR := 2 ^ 16
  EPOCHS_PER_SLASHINGS_VECTOR := 2 ^ 13
  HISTORICAL_ROOTS_LIMIT := 2 ^ 24
  VALIDATOR_REGISTRY_LIMIT := 2 ^ 40
  BASE_REWARD_FACTOR := 2 ^ 6
  WHISTLEBLOWER_REWARD_QUOTIENT := 2 ^ 9
  PROPOSER_REWARD_QUOTIENT := 2 ^ 3
  INACTIVITY_PENALTY_QUOTIENT := 2 ^ 26
  MIN_SLASHING_PENALTY_QUOTIENT := 2 ^ 7
  PROPORTIONAL_SLASHING_MULTIPLIER := 1
  MAX_PROPOSER_SLASHINGS := 2 ^ 4
  MAX_ATTESTER_SLASHINGS := 2 ^ 1
  MAX_ATTESTATIONS := 2 ^ 7
  MAX_DEPOSITS := 2 ^ 4
  MAX_VOLUNTARY_EXITS := 2 ^ 4
  INACTIVITY_PENALTY_QUOTIENT_ALTAIR := 3 * 2 ^ 24
  MIN_SLASHING_PENALTY_QUOTIENT_ALTAIR := 2 ^ 6
  PROPORTIONAL_SLASHING_MULTIPLIER_ALTAIR := 2
  SYNC_COMMITTEE_SIZE := 2 ^ 9
  EPOCHS_PER_SYNC_COMMITTEE_PERIOD := 2 ^ 8
  MIN_SYNC_COMMITTEE_PARTICIPANTS := 1
  UPDATE_TIMEOUT := 8192
  INACTIVITY_PENALTY_QUOTIENT_BELLATRIX := 2 ^ 24
  MIN_SLASHING_PENALTY_QUOTIENT_BELLATRIX := 2 ^ 5
  PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX := 3
  MAX_BYTES_PER_TRANSACTION := 2 ^ 30
  MAX_TRANSACTIONS_PER_PAYLOAD := 2 ^ 20
  BYTES_PER_LOGS_BLOOM := 2 ^ 8
  MAX_EXTRA_DATA_BYTES := 2 ^ 5
  MAX_BLS_TO_EXECUTION_CHANGES := 2 ^ 4
  MAX_WITHDRAWALS_PER_PAYLOAD := 2 ^ 4
  MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP := 2 ^ 14
  MAX_BLOB_COMMITMENTS_PER_BLOCK := 2 ^ 12
  KZG_COMMITMENT_INCLUSION_PROOF_DEPTH := 17
  FIELD_ELEMENTS_PER_BLOB := 4096
  MIN_ACTIVATION_BALANCE := 2 ^ 5 * 10 ^ 9
  MAX_EFFECTIVE_BALANCE_ELECTRA := 2 ^ 11 * 10 ^ 9
  MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := 2 ^ 12
  WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA := 2 ^ 12
  PENDING_DEPOSITS_LIMIT := 2 ^ 27
  PENDING_PARTIAL_WITHDRAWALS_LIMIT := 2 ^ 27
  PENDING_CONSOLIDATIONS_LIMIT := 2 ^ 18
  MAX_ATTESTER_SLASHINGS_ELECTRA := 2 ^ 0
  MAX_ATTESTATIONS_ELECTRA := 2 ^ 3
  MAX_DEPOSIT_REQUESTS_PER_PAYLOAD := 2 ^ 13
  MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD := 2 ^ 4
  MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD := 2 ^ 1
  MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP := 2 ^ 3
  MAX_PENDING_DEPOSITS_PER_EPOCH := 2 ^ 4
  KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH := 4
  FIELD_ELEMENTS_PER_CELL := 64
  PTC_SIZE := 2 ^ 9
  MAX_PAYLOAD_ATTESTATIONS := 2 ^ 2
  MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD := 2 ^ 6
  MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD := 2 ^ 4
  MAX_BUILDERS_PER_WITHDRAWALS_SWEEP := 2 ^ 14
  MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD := 2 ^ 10
  MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD := 2 ^ 10
  MAX_COMMITTEES_PER_SLOT_PQ := 2 ^ 4
  PTC_SIZE_PQ := 2 ^ 5
  MIN_ATTESTATION_INCLUSION_DELAY_PQ := 2 ^ 1
  MAX_STARK_PROOF_SIZE := 2 ^ 20
  MAX_ATTESTATIONS_PQ := 2 ^ 4
  MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD := 2 ^ 4

/-- The minimal preset, which shrinks the mainnet preset for tests. -/
def minimal : Preset :=
  { mainnet with
    MAX_COMMITTEES_PER_SLOT := 2 ^ 2
    TARGET_COMMITTEE_SIZE := 2 ^ 2
    SHUFFLE_ROUND_COUNT := 10
    SLOTS_PER_EPOCH := 2 ^ 3
    EPOCHS_PER_ETH1_VOTING_PERIOD := 2 ^ 2
    SLOTS_PER_HISTORICAL_ROOT := 2 ^ 6
    EPOCHS_PER_HISTORICAL_VECTOR := 2 ^ 6
    EPOCHS_PER_SLASHINGS_VECTOR := 2 ^ 6
    INACTIVITY_PENALTY_QUOTIENT := 2 ^ 25
    MIN_SLASHING_PENALTY_QUOTIENT := 2 ^ 6
    PROPORTIONAL_SLASHING_MULTIPLIER := 2
    SYNC_COMMITTEE_SIZE := 2 ^ 5
    EPOCHS_PER_SYNC_COMMITTEE_PERIOD := 2 ^ 3
    UPDATE_TIMEOUT := 64
    MAX_WITHDRAWALS_PER_PAYLOAD := 2 ^ 2
    MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP := 2 ^ 4
    PENDING_PARTIAL_WITHDRAWALS_LIMIT := 2 ^ 6
    PENDING_CONSOLIDATIONS_LIMIT := 2 ^ 6
    MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP := 2 ^ 1
    PTC_SIZE := 2 ^ 4
    MAX_BUILDERS_PER_WITHDRAWALS_SWEEP := 2 ^ 4
    MAX_COMMITTEES_PER_SLOT_PQ := 2 ^ 2
    PTC_SIZE_PQ := 2 ^ 3
    SLOTS_PER_EPOCH_ne_zero := by decide
    EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero := by decide }

end Preset

/-- The values of a preset that a fork replaces, as they stand at one fork. -/
structure Parameters where
  /-- The divisor of the inactivity penalty.

  The Phase 0, Altair and Bellatrix beacon chain specifications set it.

  See §Presets, Rewards and penalties, in each. -/
  INACTIVITY_PENALTY_QUOTIENT : UInt64
  /-- The effective balance divided by this is the first penalty of a slashing.

  The Phase 0, Altair, Bellatrix and Electra beacon chain specifications set it.

  See §Presets, Rewards and penalties, in each. -/
  MIN_SLASHING_PENALTY_QUOTIENT : UInt64
  /-- The factor of the total slashed balance in the penalty of a slashing.

  The Phase 0, Altair and Bellatrix beacon chain specifications set it.

  See §Presets, Rewards and penalties, in each. -/
  PROPORTIONAL_SLASHING_MULTIPLIER : UInt64
  /-- The slashed effective balance divided by this is the whistleblower reward.

  The Phase 0 and Electra beacon chain specifications set it.

  See §Presets, Rewards and penalties, in each. -/
  WHISTLEBLOWER_REWARD_QUOTIENT : UInt64
  /-- The most attester slashings in one block.

  The Phase 0 and Electra beacon chain specifications set it.

  See §Presets, Max operations per block, in each. -/
  MAX_ATTESTER_SLASHINGS : UInt64
  /-- The most attestations in one block.

  The Phase 0 and Electra beacon chain specifications set it.

  See §Presets, Max operations per block, in each. -/
  MAX_ATTESTATIONS : UInt64
  deriving DecidableEq, Repr

/-- The parameters of a preset at a fork.

Altair and Bellatrix raise the penalties of inactivity and slashing in two steps.

Electra lowers the first penalty of a slashing and the whistleblower reward.

Electra also lowers the most attestations and attester slashings in one block.

An attestation can then cover every committee of a slot, so it grows.

[EIP-7549](https://eips.ethereum.org/EIPS/eip-7549#rationale) gives these limits.

PQ raises the most attestations in one block to `MAX_ATTESTATIONS_PQ`.

A block then carries one proof of all its attestations, as [EIP-8530][eip-8530] describes.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs -/
def parameters (preset : Preset) (fork : Fork) : Parameters where
  INACTIVITY_PENALTY_QUOTIENT :=
    if fork ≥ .bellatrix then preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX
    else if fork ≥ .altair then preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR
    else preset.INACTIVITY_PENALTY_QUOTIENT
  MIN_SLASHING_PENALTY_QUOTIENT :=
    if fork ≥ .pectra then preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA
    else if fork ≥ .bellatrix then preset.MIN_SLASHING_PENALTY_QUOTIENT_BELLATRIX
    else if fork ≥ .altair then preset.MIN_SLASHING_PENALTY_QUOTIENT_ALTAIR
    else preset.MIN_SLASHING_PENALTY_QUOTIENT
  PROPORTIONAL_SLASHING_MULTIPLIER :=
    if fork ≥ .bellatrix then preset.PROPORTIONAL_SLASHING_MULTIPLIER_BELLATRIX
    else if fork ≥ .altair then preset.PROPORTIONAL_SLASHING_MULTIPLIER_ALTAIR
    else preset.PROPORTIONAL_SLASHING_MULTIPLIER
  WHISTLEBLOWER_REWARD_QUOTIENT :=
    if fork ≥ .pectra then preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA
    else preset.WHISTLEBLOWER_REWARD_QUOTIENT
  MAX_ATTESTER_SLASHINGS :=
    if fork ≥ .pectra then preset.MAX_ATTESTER_SLASHINGS_ELECTRA
    else preset.MAX_ATTESTER_SLASHINGS
  MAX_ATTESTATIONS :=
    if fork ≥ .pq then preset.MAX_ATTESTATIONS_PQ
    else if fork ≥ .pectra then preset.MAX_ATTESTATIONS_ELECTRA
    else preset.MAX_ATTESTATIONS

end EthLib.Consensus
