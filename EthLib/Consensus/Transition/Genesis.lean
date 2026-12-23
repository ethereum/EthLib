module

public import EthLib.Consensus.Transition.Operations

/-!
# `Consensus.Transition.Genesis`

The genesis of the beacon chain, from a block of the proof-of-work chain and its deposits.

The candidate state starts empty at the genesis fork version.

Its genesis time is the time of the block plus a fixed delay.

Every RANDAO mix is the block hash.

The deposits then run in order.

Before each one, the vote on the deposit contract takes the root of the deposits up to it.

A validator whose balance reaches the largest effective balance is active from the genesis epoch.

The root of the registry then tells this chain apart from others.

A candidate state launches the chain once it is late enough and has enough active validators.

Genesis is defined at Phase 0 only.

A chain reaches each later fork through the upgrade of its state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Serialization.Ssz.SszType Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- Phase 0 is before Altair. -/
theorem lt_altair_of_phase0 (phase0 : fork = .phase0) : fork < .altair :=
  phase0 ▸ (by decide : Fork.phase0 < .altair)

/-- A field that Altair or a later fork adds has no value before Altair. -/
theorem not_since_of_before_altair {added : Base.Fork} (before : fork < .altair)
    (later : .altair ≤ added) (since : added ≤ fork) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before (Nat.le_trans later since))

/-- The empty body of a block before Altair, whose root the empty genesis header holds. -/
def emptyBody (before : fork < .altair) : BeaconBlockBody preset fork where
  randaoReveal := fun _ => Vector.replicate 96 0
  vrfReveal := fun since => (not_since_of_before_altair before (by decide) since).elim
  eth1Data := fun _ =>
    { depositRoot := Vector.replicate 32 0, depositCount := 0, blockHash := Vector.replicate 32 0 }
  graffiti := Vector.replicate 32 0
  proposerSlashings := ⟨#[], withinBound_zero _⟩
  attesterSlashings := ⟨#[], withinBound_zero _⟩
  attestations := ⟨#[], withinBound_zero _⟩
  deposits := fun _ => ⟨#[], withinBound_zero _⟩
  voluntaryExits := fun _ => ⟨#[], withinBound_zero _⟩
  syncAggregate := fun during => (not_since_of_before_altair before (by decide) during.1).elim
  executionPayload := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  blsToExecutionChanges := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  blobKzgCommitments := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  executionRequests := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  signedExecutionPayloadBid := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  payloadAttestations := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  parentExecutionRequests := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  proof := fun since => (not_since_of_before_altair before (by decide) since).elim

/-- The empty state before Altair from which genesis starts.

It holds the genesis time and the genesis fork version.

Its vote holds the deposit count and the block hash, and its header the root of the empty body.

Every RANDAO mix is the block hash.

Everything else is zero or empty. -/
def emptyGenesisState (config : Config) (before : fork < .altair) (genesisTime : UInt64)
    (eth1BlockHash : Hash32) (depositCount : UInt64) (bodyRoot : Root) :
    BeaconState preset fork where
  genesisTime
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := GENESIS_SLOT
  forkVersions :=
    { previousVersion := config.GENESIS_FORK_VERSION
      currentVersion := config.GENESIS_FORK_VERSION
      epoch := GENESIS_EPOCH }
  latestBlockHeader :=
    { slot := 0
      proposerIndex := 0
      parentRoot := Vector.replicate 32 0
      stateRoot := Vector.replicate 32 0
      bodyRoot }
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data :=
    fun _ => { depositRoot := Vector.replicate 32 0, depositCount, blockHash := eth1BlockHash }
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (withinBound_zero _)
  balances := ⟨#[], withinBound_zero _⟩
  randaoMixes := .ofVector (Vector.replicate _ eth1BlockHash)
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun _ => ⟨#[], by simp⟩
  currentEpochAttestations := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  currentEpochParticipation := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  currentJustifiedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  finalizedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  inactivityScores := fun since => (not_since_of_before_altair before (by decide) since).elim
  currentSyncCommittee := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  nextSyncCommittee := fun during => (not_since_of_before_altair before (by decide) during.1).elim
  latestExecutionPayloadHeader := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  latestBlockHash := fun since => (not_since_of_before_altair before (by decide) since).elim
  nextWithdrawalIndex := fun since => (not_since_of_before_altair before (by decide) since).elim
  nextWithdrawalValidatorIndex := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  historicalSummaries := fun since => (not_since_of_before_altair before (by decide) since).elim
  depositRequestsStartIndex := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  depositBalanceToConsume := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  exitBalanceToConsume := fun since => (not_since_of_before_altair before (by decide) since).elim
  earliestExitEpoch := fun since => (not_since_of_before_altair before (by decide) since).elim
  consolidationBalanceToConsume := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  earliestConsolidationEpoch := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  pendingDeposits := fun since => (not_since_of_before_altair before (by decide) since).elim
  pendingPartialWithdrawals := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  pendingConsolidations := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  proposerLookahead := fun since => (not_since_of_before_altair before (by decide) since).elim
  builders := fun since => (not_since_of_before_altair before (by decide) since).elim
  nextWithdrawalBuilderIndex := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  executionPayloadAvailability := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  builderPendingPayments := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  builderPendingWithdrawals := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  latestExecutionPayloadBid := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  payloadExpectedWithdrawals := fun since =>
    (not_since_of_before_altair before (by decide) since).elim
  ptcWindow := fun since => (not_since_of_before_altair before (by decide) since).elim
  validatorPqRegistrations := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  builderPqRegistrations := fun during =>
    (not_since_of_before_altair before (by decide) during.1).elim
  aggregationCommitteeWindow := fun since =>
    (not_since_of_before_altair before (by decide) since).elim

/-- The limit of the list of deposit data: two to the depth of the deposit tree.

The Phase 0 beacon chain specification sets it, §DepositDataList.

The [deposit contract][contract] accepts one deposit fewer: at most `2^32 - 1`.

[contract]: https://github.com/ethereum/solidity-deposit-contract/blob/5bf2741b50c58b844225f89018041c5d54726f8e/deposit_contract.sol#L67
-/
abbrev DEPOSIT_CONTRACT_LIMIT : Nat := 2 ^ DEPOSIT_CONTRACT_TREE_DEPTH.toNat

/-- The root of the first deposits, as a list of deposit data within its limit.

More deposits than that limit are an error. -/
def depositRootOf (leaves : Array DepositData) (count : Nat) : Except TransitionError Root :=
  -- The first `n` deposit data, for the count `n`.
  let first := leaves.extract 0 count
  -- Their root as a list of at most `2^DEPOSIT_CONTRACT_TREE_DEPTH` entries.
  if bound : first.size ≤ DEPOSIT_CONTRACT_LIMIT then
    liftSsz (hashTreeRoot (⟨first, bound⟩ : SszList DepositData DEPOSIT_CONTRACT_LIMIT))
  else throw (.ssz (.merkleizeLimit first.size DEPOSIT_CONTRACT_LIMIT))

/-- The state after one deposit at genesis. -/
def genesisDeposit (config : Config) (checks : SignatureChecks) (before : fork < .hegota)
    (leaves : Array DepositData) (state : BeaconState preset fork) (entry : Deposit × Nat) :
    Except TransitionError (BeaconState preset fork) := do
  let (deposit, index) := entry
  -- The deposit root of the vote becomes the root of deposits `0` to `i`, for the index `i`.
  let depositRoot ← depositRootOf leaves (index + 1)
  let eth1Data := { state.eth1Data before with depositRoot }
  -- Then the deposit applies, against that root.
  processDeposit config checks before { state with eth1Data := fun _ => eth1Data } deposit

/-- The state in which one validator has its effective balance from its balance at genesis.

An increment of 0 is an error. -/
def activateAtGenesis (state : BeaconState preset fork) (index : Nat) :
    Except TransitionError (BeaconState preset fork) := do
  let validator ← liftAccessor (getValidatorAt state index)
  let balance ← liftAccessor (getBalanceAt state index)
  -- For the balance `b`, `min(b - b mod EFFECTIVE_BALANCE_INCREMENT, MAX_EFFECTIVE_BALANCE)`.
  let effectiveBalance := min (← liftAccessor (liftArith (roundToIncrement preset balance)))
    preset.MAX_EFFECTIVE_BALANCE
  let validator := { validator with effectiveBalance }
  -- A validator at `MAX_EFFECTIVE_BALANCE` is eligible and active from `GENESIS_EPOCH`.
  let validator :=
    if effectiveBalance = preset.MAX_EFFECTIVE_BALANCE then
      { validator with
        activationEligibilityEpoch := GENESIS_EPOCH, activationEpoch := GENESIS_EPOCH }
    else validator
  liftAccessor (state.setValidatorAt index validator)

/-- The candidate genesis state of a block of the proof-of-work chain, at Phase 0.

It takes the hash and the time of the block, and every deposit up to and including the block.

The genesis time and the deposit count must fit in 64 bits, and every deposit must be valid. -/
def initializeBeaconStateFromEth1 (config : Config) (checks : SignatureChecks)
    (eth1BlockHash : Hash32) (eth1Timestamp : UInt64) (deposits : Array Deposit)
    (phase0 : fork = .phase0) : Except TransitionError (BeaconState preset fork) := do
  -- Genesis is defined at Phase 0 only, the first consensus fork.
  --
  -- The forks of the timeline before Altair also hold execution forks, with no beacon genesis.
  have before := lt_altair_of_phase0 phase0
  have beforeHeze : fork < .hegota := Nat.lt_trans before (by decide)
  -- The genesis time is `t + GENESIS_DELAY`, for the time `t` of the block.
  let genesisTime ← liftAccessor (liftArith (addChecked eth1Timestamp config.GENESIS_DELAY))
  -- The deposit count of the vote is the number of deposits, a 64-bit integer.
  ensure (deposits.size < 2 ^ 64) (.accessor (.arith .overflow))
  -- The empty state at the genesis fork version, whose header holds the root of the empty body.
  --
  -- Its vote holds the block hash, and every RANDAO mix is the block hash.
  let bodyRoot ← liftSsz (hashTreeRoot (emptyBody (preset := preset) before))
  let state := emptyGenesisState config before genesisTime eth1BlockHash
    deposits.size.toUInt64 bodyRoot
  -- The deposits apply in order.
  let leaves := deposits.map (·.data)
  let state ← deposits.toList.zipIdx.foldlM (genesisDeposit config checks beforeHeze leaves)
    state
  -- Then each validator in order takes its effective balance, and may be active at genesis.
  let state ← (List.range state.validators.data.size).foldlM activateAtGenesis state
  -- The root of the registry becomes the genesis validators root, which tells chains apart.
  let genesisValidatorsRoot ← liftSsz (hashTreeRoot state.validators)
  return { state with genesisValidatorsRoot }

/-- Whether a candidate state launches the chain. -/
def isValidGenesisState (config : Config) (state : BeaconState preset fork) : Bool :=
  -- Its genesis time is at least `MIN_GENESIS_TIME`.
  --
  -- At least `MIN_GENESIS_ACTIVE_VALIDATOR_COUNT` validators are active at `GENESIS_EPOCH`.
  config.MIN_GENESIS_TIME ≤ state.genesisTime &&
    config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat ≤
      (getActiveValidatorIndices state GENESIS_EPOCH).length

end EthLib.Consensus
