module

public import EthLib.Consensus.AggregationCommittee
public import EthLib.Consensus.Builders
public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Upgrade
public import Std.Data.TreeMap

/-!
# `Consensus.Transition.UpgradePq`

From PQ: the upgrade of a Heze state, as [EIP-8530] specifies.

A validator that registered its PQ data at Heze takes its keys; another one exits by the fork epoch.

A builder takes its leanXMSS key in the request form, in its 48-byte key field, as a validator does.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset}

/-- The validator registrations of a Heze state, without those of a legacy key of a validator.

Anyone can compute a legacy key, so its registration would give two validators one key.

A consolidation holds no key, so its validator counts as one without a registration.

It exits by the fork epoch, and its balance does not move to the target. -/
def getValidatorPqRegistrations (pre : BeaconState preset .hegota) :
    Array ValidatorPQRegistration :=
  let legacy := pre.validators.data.map (computeLegacyXmssPubkey ·.pubkey.bytes)
  (pre.validatorPqRegistrations (by decide)).data.filter fun registration =>
    -- The registration is one of the validator for itself.
    registration.targetIndex == registration.validatorIndex &&
      !legacy.contains ⟨pqKey registration.pqData⟩

/-- The builder registrations of a Heze state, without those of a legacy key of a builder. -/
def getBuilderPqRegistrations (pre : BeaconState preset .hegota) :
    Array BuilderPQRegistration :=
  let legacy := (pre.builders (by decide)).data.map (computeLegacyXmssPubkey ·.pubkey.bytes)
  (pre.builderPqRegistrations (by decide)).data.filter fun registration =>
    !legacy.contains ⟨pqKey registration.pqData⟩

/-- The PQ data that each registered validator of a Heze state takes, by validator index.

A later registration of the same validator takes the place of an earlier one. -/
def validatorPqData (pre : BeaconState preset .hegota) :
    Std.TreeMap ValidatorIndex (Vector UInt8 80) :=
  (getValidatorPqRegistrations pre).foldl (fun map r => map.insert r.validatorIndex r.pqData) {}

/-- The validators of a Heze state, with their PQ keys. -/
def computeValidators (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (Array Validator) := do
  let epoch := getCurrentEpoch pre
  pre.validators.data.mapIdxM fun position validator => do
    let index ← liftAccessor (liftArith (ofNatChecked position))
    match (validatorPqData pre)[index]? with
    | some pqData =>
      -- A validator that registered takes its keys, and keeps its epochs.
      --
      -- Its 48-byte key becomes the request form of its leanXMSS key.
      return { validator with
        pubkey := requestPubkey ⟨pqKey pqData⟩
        xmssPubkey := ⟨pqKey pqData⟩
        vrfRoot := pqVrfRoot pqData }
    | none =>
      -- Another one takes the legacy keys of its BLS key, and exits now, unless sooner.
      --
      -- Unless sooner, it becomes withdrawable after a delay of epochs.
      --
      -- That delay is `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.
      --
      -- A slashed one keeps its withdrawable epoch, so its slashing penalty still applies.
      --
      -- The sum is computed only for a validator that is not slashed.
      let withdrawableEpoch ← if validator.slashed then pure validator.withdrawableEpoch
        else do
          let late ← liftAccessor (liftArith
            (addChecked epoch config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY))
          pure (min validator.withdrawableEpoch late)
      return { validator with
        pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
        xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
        vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
        exitEpoch := min validator.exitEpoch epoch
        withdrawableEpoch }

/-- The pending deposits of a Heze state, given its validators with their PQ keys.

A deposit for a validator names its leanXMSS key, after 12 zero bytes, so it still names it.

A deposit for a new key keeps its key field.

It is a legacy deposit unless that field starts with the zero prefix of a leanXMSS key. -/
def computePendingDeposits (pre : BeaconState preset .hegota) (validators : Array Validator) :
    PendingDeposits preset .pq :=
  -- Each validator of the state, with its PQ keys; the first one with the key of a deposit counts.
  let pairs := pre.validators.data.zip validators
  ⟨(pre.pendingDeposits (by decide)).data.map fun deposit =>
    match pairs.find? (·.1.pubkey == deposit.pubkey) with
    | some (_, validator) =>
      { deposit with pubkey := requestPubkey validator.xmssPubkey }
    | none => deposit,
    withinBound_forkLimit_none fun before => absurd before (by decide)⟩

/-- The builders of a Heze state, at PQ.

Each builder takes its leanXMSS key, and its 48-byte key becomes the request form of that key.

A builder that did not register takes the key derived from its BLS key.

It becomes withdrawable at the current epoch, unless sooner. -/
def computeBuilders (pre : BeaconState preset .hegota) : Builders .pq :=
  let epoch := getCurrentEpoch pre
  let registrations := getBuilderPqRegistrations pre
  ⟨(pre.builders (by decide)).data.map fun builder =>
    -- A later registration of the same key takes the place of an earlier one.
    match registrations.findRev? (·.builderPubkey == builder.pubkey) with
    | some registration =>
      -- Heze keeps all 40 bytes distinct, so two builders can still share these 36 bytes.
      { builder with
        pubkey := requestPubkey ⟨pqKey registration.pqData⟩
        xmssPubkey := ⟨pqKey registration.pqData⟩ }
    | none =>
      { builder with
        pubkey := requestPubkey (computeLegacyXmssPubkey builder.pubkey.bytes)
        withdrawableEpoch := min builder.withdrawableEpoch epoch
        xmssPubkey := computeLegacyXmssPubkey builder.pubkey.bytes }⟩

/-- The builder withdrawals of a Heze state, with the payments of unregistered builders.

A payment of a builder that did not register joins the withdrawals if it reaches the quorum. -/
def computeBuilderPendingWithdrawals (pre : BeaconState preset .hegota) :
    Except TransitionError BuilderPendingWithdrawals := do
  let registered := (getBuilderPqRegistrations pre).map (·.builderPubkey)
  let quorum ← liftAccessor (getBuilderPaymentQuorumThreshold pre)
  let withdrawals ← (pre.builderPendingPayments (by decide)).elements.toArray.foldlM
    (init := (pre.builderPendingWithdrawals (by decide)).data) fun withdrawals payment => do
      -- A position that holds no bid adds nothing.
      if payment.withdrawal.amount == 0 then return withdrawals
      let builder ← liftAccessor (getBuilder pre (by decide) payment.withdrawal.builderIndex)
      if !registered.contains builder.pubkey && quorum ≤ payment.weight then
        return withdrawals.push payment.withdrawal
      return withdrawals
  return ⟨withdrawals⟩

/-- The builder payments of a Heze state, with those of unregistered builders cleared. -/
def computeBuilderPendingPayments (pre : BeaconState preset .hegota) :
    Except TransitionError (BuilderPendingPayments preset) := do
  let registered := (getBuilderPqRegistrations pre).map (·.builderPubkey)
  let payments ← (pre.builderPendingPayments (by decide)).elements.mapM fun payment => do
    -- A position that holds no bid stays.
    if payment.withdrawal.amount == 0 then return payment
    let builder ← liftAccessor (getBuilder pre (by decide) payment.withdrawal.builderIndex)
    return if registered.contains builder.pubkey then payment else .empty
  return .ofVector payments

/-- The PQ state of a Heze state, with the window of aggregation committees still empty.

The sync committees and the PQ registrations are dropped, and the preregistrations start empty. -/
def upgradePqFields (config : Config) (pre : BeaconState preset .hegota)
    (validators : Array Validator) (builderPendingPayments : BuilderPendingPayments preset)
    (builderPendingWithdrawals : BuilderPendingWithdrawals)
    (ptcWindow : PayloadTimelinessCommitteeWindow preset .pq) : BeaconState preset .pq :=
  { genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions :=
      { previousVersion := pre.forkVersions.currentVersion
        currentVersion := config.PQ_FORK_VERSION
        epoch := getCurrentEpoch pre }
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := RootedForkList.ofData validators
      (withinBound_forkLimit_none fun before => absurd before (by decide))
    balances := carryList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ =>
      carryList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ =>
      carryList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun during => absurd during.2 (by decide)
    nextSyncCommittee := fun during => absurd during.2 (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun during => absurd during.2 (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => computePendingDeposits pre validators
    pendingPartialWithdrawals := fun _ =>
      carryList (by decide) (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => carryList (by decide) (pre.pendingConsolidations (by decide))
    proposerLookahead := fun _ => pre.proposerLookahead (by decide)
    builders := fun _ => computeBuilders pre
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => builderPendingPayments
    builderPendingWithdrawals := fun _ => builderPendingWithdrawals
    latestExecutionPayloadBid := fun _ =>
      carryBid (by decide) (pre.latestExecutionPayloadBid (by decide))
    payloadExpectedWithdrawals := fun _ =>
      carryLimited (pre.payloadExpectedWithdrawals (by decide))
    ptcWindow := fun _ => ptcWindow
    validatorPqRegistrations := fun during => absurd during.2 (by decide)
    builderPqRegistrations := fun during => absurd during.2 (by decide)
    validatorPreregistrations := fun _ => ⟨#[]⟩
    builderPreregistrations := fun _ => ⟨#[]⟩
    aggregationCommitteeWindow := fun _ => Vector.replicate _ ⟨#[]⟩ }

/-- The PQ state of a Heze state, at the first slot of the fork epoch.

The proposer lookahead carries over, and each payload committee keeps its first members.

So the duties that they give to the validators that did not register are missed.

[EIP-8530] keeps the payload committees whole; the cut fits the smaller size of PQ.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/
def upgradeToPq (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let validators ← computeValidators config pre
  let builderPendingPayments ← computeBuilderPendingPayments pre
  let builderPendingWithdrawals ← computeBuilderPendingWithdrawals pre
  -- Each committee of the payload window keeps its first `PTC_SIZE_PQ` members.
  let ptcWindow ← liftSsz (cutPtcWindow .pq (pre.ptcWindow (by decide)))
  let post := upgradePqFields config pre validators builderPendingPayments builderPendingWithdrawals
    ptcWindow
  -- The window of aggregation committees is computed on the new state.
  let window ← liftAccessor (initializeAggregationCommitteeWindow config post)
  return { post with aggregationCommitteeWindow := fun _ => window }

end EthLib.Consensus
