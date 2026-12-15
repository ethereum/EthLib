module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.ForkSchedule
public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Consensus.Proposers
public import EthLib.Consensus.SyncCommittee
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.EpochJustification

/-!
# `Consensus.Transition.Upgrade`

The upgrade of a state to the next consensus fork, at the first slot of the fork epoch.

Up to Fulu, an upgrade carries every field and starts each new one at zero or empty.

Altair then turns the pending attestations of the previous epoch into flags.

It also fills both sync committees with the next sync committee.

Electra sets its churns and queues the balances of the validators that are not yet active.

It also queues the excess balance of each validator with compounding credentials.

Fulu computes the proposers of the current epoch and of the lookahead.

From Gloas: the upgrade of a Fulu state to a Gloas state.

From Heze: the upgrade of a Gloas state to a Heze state, at the first slot of its fork epoch.

The Gloas state keeps every Fulu field but the latest payload header.

The hash of that header becomes the latest block hash, and its fields seed the latest bid.

That bid is a self-build for the slot of the latest block, with no value.

The new builder fields start empty.

Every recent payload counts as available, except that of the fork slot.

The window of payload committees is computed for the current epoch and the lookahead.

Last, only pending deposits with builder credentials can fund builders, and the others stay queued.

[EIP-7732] adds the fields and the onboarding of builders at the fork.

[EIP-8282] keeps that onboarding and specifies the contract for later builder deposits.

The Heze state keeps every Gloas field but those that [EIP-8015] removes.

These are the deposit contract data, its votes and the two deposit indices.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#specification
[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#fork-transition-onboarding
[EIP-8015]: https://github.com/ethereum/EIPs/blob/0ebff04bf89b696d51ebf2ff9d029940ef3ed693/EIPS/eip-8015.md#beaconstate-modifications
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset}

/-- A list of a state as the same list at a later fork.

From Gloas the lists of a state have no limit, so the list fits at any later fork. -/
def carryList {fork post : Fork} {α : Type} {limit : Nat} (upgrade : fork < post)
    (list : ForkList .glamsterdam fork α limit none) : ForkList .glamsterdam post α limit none :=
  ⟨list.data, withinBound_forkLimit_none fun before =>
    list.size_le (Nat.lt_trans upgrade before)⟩

/-- A rooted list of a state as the same list at a later fork, with its tree built again. -/
def carryRooted {fork post : Fork} {α : Type} {codec later : SszType α} {limit : Nat}
    (upgrade : fork < post) (list : RootedForkListWith .glamsterdam fork α codec limit none) :
    RootedForkListWith .glamsterdam post α later limit none :=
  -- The later fork may encode the elements with another codec, so the tree is built with it.
  RootedForkList.ofData list.data (withinBound_forkLimit_none fun before =>
    RootedForkList.size_le list (Nat.lt_trans upgrade before))

/-- A list with one zero for each validator of a state, at a later fork. -/
def zeroPerValidator {fork post : Fork} {α : Type} [OfNat α 0] {limit : Nat}
    (upgrade : fork < post) {codec : SszType Validator}
    (validators : RootedForkListWith .glamsterdam fork Validator codec limit none) :
    ForkList .glamsterdam post α limit none :=
  ⟨Array.replicate validators.data.size 0, withinBound_forkLimit_none fun before => by
    simpa using RootedForkList.size_le validators (Nat.lt_trans upgrade before)⟩

/-- The state of a later fork before Gloas, with the fields of a state of an earlier fork.

The fork version moves to that of the later fork, at the current epoch.

Every field that both forks hold carries over.

A field that only the later fork holds starts at its initial value.

The flags and inactivity scores start at zero for each validator.

The latest payload header has zero in each field that the earlier header lacks.

The index of the first deposit request starts unset, as `2^64 - 1`.

Every other new field is zero or empty, and the upgrade to each fork computes those it needs. -/
def carryFields (config : Config) (post : Fork) {fork : Fork} (pre : BeaconState preset fork)
    (upgrade : fork < post) (before : post < .glamsterdam) : BeaconState preset post :=
  have early : fork < .glamsterdam := Nat.lt_trans upgrade before
  have beforeHeze : fork < .hegota := Nat.lt_trans early (by decide)
  have beforePq : fork < .pq := Nat.lt_trans early (by decide)
  -- The new values are built here, once, so that a read of a field does not build them again.
  let previousEpochParticipation : EpochParticipation preset post :=
    if altair : .altair ≤ fork then carryList upgrade (pre.previousEpochParticipation altair)
    else zeroPerValidator upgrade pre.validators
  let currentEpochParticipation : EpochParticipation preset post :=
    if altair : .altair ≤ fork then carryList upgrade (pre.currentEpochParticipation altair)
    else zeroPerValidator upgrade pre.validators
  let inactivityScores : InactivityScores preset post :=
    if altair : .altair ≤ fork then carryList upgrade (pre.inactivityScores altair)
    else zeroPerValidator upgrade pre.validators
  let currentSyncCommittee :=
    if altair : .altair ≤ fork then pre.currentSyncCommittee ⟨altair, beforePq⟩
    else .of (SyncCommittee.empty preset)
  let nextSyncCommittee :=
    if altair : .altair ≤ fork then pre.nextSyncCommittee ⟨altair, beforePq⟩
    else .of (SyncCommittee.empty preset)
  let latestExecutionPayloadHeader :=
    if bellatrix : .bellatrix ≤ fork then
      (pre.latestExecutionPayloadHeader ⟨bellatrix, early⟩).upgrade post
    else ExecutionPayloadHeader.empty preset post
  let pendingDeposits : PendingDeposits preset post :=
    if electra : .pectra ≤ fork then carryList upgrade (pre.pendingDeposits electra)
    else ⟨#[], withinBound_zero _⟩
  let pendingPartialWithdrawals : PendingPartialWithdrawals preset post :=
    if electra : .pectra ≤ fork then carryList upgrade (pre.pendingPartialWithdrawals electra)
    else ⟨#[], withinBound_zero _⟩
  let pendingConsolidations : PendingConsolidations preset post :=
    if electra : .pectra ≤ fork then carryList upgrade (pre.pendingConsolidations electra)
    else ⟨#[], withinBound_zero _⟩
  let proposerLookahead :=
    if fulu : .fusaka ≤ fork then pre.proposerLookahead fulu else Vector.replicate _ 0
  { genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions :=
      { previousVersion := pre.forkVersions.currentVersion
        currentVersion := config.forkVersion post
        epoch := getCurrentEpoch pre }
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun _ => pre.eth1Data beforeHeze
    eth1DataVotes := fun _ => pre.eth1DataVotes beforeHeze
    eth1DepositIndex := fun _ => pre.eth1DepositIndex beforeHeze
    validators := carryRooted upgrade pre.validators
    balances := carryList upgrade pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun phase0 =>
      pre.previousEpochAttestations (Nat.lt_trans upgrade phase0)
    currentEpochAttestations := fun phase0 =>
      pre.currentEpochAttestations (Nat.lt_trans upgrade phase0)
    previousEpochParticipation := fun _ => previousEpochParticipation
    currentEpochParticipation := fun _ => currentEpochParticipation
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => inactivityScores
    currentSyncCommittee := fun _ => currentSyncCommittee
    nextSyncCommittee := fun _ => nextSyncCommittee
    latestExecutionPayloadHeader := fun _ => latestExecutionPayloadHeader
    latestBlockHash := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    nextWithdrawalIndex := fun _ =>
      if capella : .shapella ≤ fork then pre.nextWithdrawalIndex capella else 0
    nextWithdrawalValidatorIndex := fun _ =>
      if capella : .shapella ≤ fork then pre.nextWithdrawalValidatorIndex capella else 0
    historicalSummaries := fun _ =>
      if capella : .shapella ≤ fork then pre.historicalSummaries capella
      else ⟨#[], Nat.zero_le _⟩
    depositRequestsStartIndex := fun _ =>
      if electra : .pectra ≤ fork then pre.depositRequestsStartIndex ⟨electra, beforeHeze⟩
      else UNSET_DEPOSIT_REQUESTS_START_INDEX
    depositBalanceToConsume := fun _ =>
      if electra : .pectra ≤ fork then pre.depositBalanceToConsume electra else 0
    exitBalanceToConsume := fun _ =>
      if electra : .pectra ≤ fork then pre.exitBalanceToConsume electra else 0
    earliestExitEpoch := fun _ =>
      if electra : .pectra ≤ fork then pre.earliestExitEpoch electra else 0
    consolidationBalanceToConsume := fun _ =>
      if electra : .pectra ≤ fork then pre.consolidationBalanceToConsume electra else 0
    earliestConsolidationEpoch := fun _ =>
      if electra : .pectra ≤ fork then pre.earliestConsolidationEpoch electra else 0
    pendingDeposits := fun _ => pendingDeposits
    pendingPartialWithdrawals := fun _ => pendingPartialWithdrawals
    pendingConsolidations := fun _ => pendingConsolidations
    proposerLookahead := fun _ => proposerLookahead
    builders := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    nextWithdrawalBuilderIndex := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    executionPayloadAvailability := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    builderPendingPayments := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    builderPendingWithdrawals := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    latestExecutionPayloadBid := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    payloadExpectedWithdrawals := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    ptcWindow := fun gloas => absurd gloas (Nat.not_le_of_lt before)
    validatorPqRegistrations := fun heze =>
      absurd (Nat.le_trans (by decide) heze.1) (Nat.not_le_of_lt before)
    builderPqRegistrations := fun heze =>
      absurd (Nat.le_trans (by decide) heze.1) (Nat.not_le_of_lt before)
    validatorPreregistrations := fun pq =>
      absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before)
    builderPreregistrations := fun pq =>
      absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before)
    aggregationCommitteeWindow := fun pq =>
      absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before) }

/-- From Altair: the state with the flags that one pending attestation of Phase 0 earned.

The attestation earns the flags of its source, target and head, at its inclusion delay. -/
def translateAttestation (config : Config) {fork : Fork} (state : BeaconState preset fork)
    (altair : .altair ≤ fork) (attestation : PendingAttestation preset) :
    Except TransitionError (BeaconState preset fork) := do
  -- The flags that its data earn at its inclusion delay.
  --
  -- The slot of the parent block matters only from Gloas.
  let flags ← liftAccessor (getAttestationParticipationFlagIndices state attestation.data
    attestation.inclusionDelay state.latestBlockHeader.slot)
  -- Each member of its committee whose bit is set gets those flags for the previous epoch.
  let attesters ← liftAccessor (getPendingAttestingIndices config state attestation)
  let participation ← attesters.foldlM (init := state.previousEpochParticipation altair)
    fun participation index => do
      if inside : index.toNat < participation.data.size then
        let old := participation.data[index.toNat]
        return ⟨participation.data.set index.toNat (flags.foldl addFlag old) inside,
          by simpa using participation.bound⟩
      else throw (.accessor (.indexOutOfRange index))
  return { state with previousEpochParticipation := fun _ => participation }

/-- The Altair state of a Phase 0 state, at the first slot of the fork epoch. -/
def upgradeToAltair (config : Config) (pre : BeaconState preset .phase0) :
    Except TransitionError (BeaconState preset .altair) := do
  -- The fields carry over, with zero flags and scores for each validator.
  let post := carryFields config .altair pre (by decide) (by decide)
  -- The pending attestations of the previous epoch become flags, in order.
  let post ← (pre.previousEpochAttestations (by decide)).data.foldlM
    (fun state attestation => translateAttestation config state (by decide) attestation) post
  -- Both sync committees are then the next sync committee of that state.
  let committee := Rooted.of (← liftAccessor (getNextSyncCommittee post))
  return { post with
    currentSyncCommittee := fun _ => committee
    nextSyncCommittee := fun _ => committee }

/-- From Electra: the state in which a validator that is not yet active waits as a deposit.

The genesis slot tells that deposit apart from one that comes as a request. -/
def queuePreActivation {fork : Fork} (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) : Except TransitionError (BeaconState preset fork) := do
  let validator ← liftAccessor (getValidator state index)
  let balance ← liftAccessor (getBalance state index)
  -- Its whole balance waits as a pending deposit, with the key and credentials of the validator.
  --
  -- The deposit has the signature of the point at infinity and the slot `GENESIS_SLOT`.
  let deposit : PendingDeposit := ⟨validator.pubkey, validator.withdrawalCredentials, balance,
    Cryptography.Bls.Signatures.G2_POINT_AT_INFINITY, GENESIS_SLOT⟩
  let pending ← liftAccessor (appendWithinLimit (state.pendingDeposits electra) deposit)
  -- Its balance and effective balance become 0.
  --
  -- Its eligibility epoch becomes `FAR_FUTURE_EPOCH`.
  let validator := { validator with
    effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
  let state ← liftAccessor (state.setBalance index 0)
  let state ← liftAccessor (state.setValidator index validator)
  return { state with pendingDeposits := fun _ => pending }

/-- The validators of a state that are not yet active.

They come in order of their eligibility epoch, and of their index within one epoch. -/
def preActivationIndices {fork : Fork} (state : BeaconState preset fork) : List ValidatorIndex :=
  -- The validators whose activation epoch is `FAR_FUTURE_EPOCH`.
  let waiting := state.validators.data.toList.zipIdx.filter
    fun (validator, _) => validator.activationEpoch = FAR_FUTURE_EPOCH
  -- Sorted by activation eligibility epoch, then by index.
  let sorted := waiting.mergeSort fun (first, i) (second, j) =>
    first.activationEligibilityEpoch < second.activationEligibilityEpoch ||
      (first.activationEligibilityEpoch == second.activationEligibilityEpoch && i ≤ j)
  sorted.map (·.2.toUInt64)

/-- From Electra: the state after the queueing of the excess balance of one validator.

Only a validator with compounding credentials queues its balance above the activation balance.
-/
def queueCompoundingExcess {fork : Fork} (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (index : Nat) : Except TransitionError (BeaconState preset fork) :=
  match state.validators.data[index]? with
  | some validator =>
    -- A validator with the prefix `0x02` queues its balance above `MIN_ACTIVATION_BALANCE`.
    if hasCompoundingWithdrawalCredential validator then
      liftAccessor (queueExcessActiveBalance state electra index.toUInt64)
    else pure state
  | none => pure state

/-- The Electra state of a Deneb state, at the first slot of the fork epoch.

[EIP-7251] introduces the new fields, the churns and the queues.

[EIP-6110] adds the index of the first deposit request.

That index starts unset.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer -/
def upgradeToElectra (config : Config) (pre : BeaconState preset .dencun) :
    Except TransitionError (BeaconState preset .pectra) := do
  -- The activation exit epoch `a = e + 1 + MAX_SEED_LOOKAHEAD`, for the current epoch `e`.
  let activationExit ← liftAccessor (liftArith (computeActivationExitEpoch preset
    (getCurrentEpoch pre)))
  -- The earliest exit epoch is `1 + max(a, x)`, for the latest set exit epoch `x`.
  --
  -- An exit epoch is set when it is not `FAR_FUTURE_EPOCH`.
  let latestExit := pre.validators.data.foldl (init := activationExit) fun latest validator =>
    if validator.exitEpoch = FAR_FUTURE_EPOCH then latest else max latest validator.exitEpoch
  let earliestExit ← liftAccessor (liftArith (addChecked latestExit 1))
  -- The fields carry over, and the earliest consolidation epoch is `a`.
  let post := carryFields config .pectra pre (by decide) (by decide)
  let post := { post with
    earliestExitEpoch := fun _ => earliestExit
    earliestConsolidationEpoch := fun _ => activationExit }
  -- The churns of exits and of consolidations start full, read on the new state.
  let exitChurn ← liftAccessor (getActivationExitChurnLimit config post)
  let post := { post with exitBalanceToConsume := fun _ => exitChurn }
  let consolidationChurn ← liftAccessor (getConsolidationChurnLimit config post)
  let post := { post with consolidationBalanceToConsume := fun _ => consolidationChurn }
  -- Each validator not yet active then waits as a pending deposit, by eligibility, then index.
  let post ← (preActivationIndices post).foldlM
    (fun state index => queuePreActivation state (by decide) index) post
  -- Last, each validator with compounding credentials queues its excess, in order of index.
  (List.range post.validators.data.size).foldlM
    (fun state index => queueCompoundingExcess state (by decide) index) post

/-- The Fulu state of an Electra state, at the first slot of the fork epoch.

[EIP-7917] specifies the lookahead.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification -/
def upgradeToFulu (config : Config) (pre : BeaconState preset .pectra) :
    Except TransitionError (BeaconState preset .fusaka) := do
  -- The fields carry over.
  let post := carryFields config .fusaka pre (by decide) (by decide)
  -- The proposers of the current epoch and of the lookahead are computed on the new state.
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

/-- Whether a queue of deposits holds one for a key with a valid signature. -/
def isPendingValidator (config : Config) (checks : SignatureChecks)
    (pending : List PendingDeposit) (pubkey : BLSPubkey) : Except TransitionError Bool :=
  -- Some deposit of the queue has the key and a valid deposit signature.
  pending.anyM fun deposit =>
    if deposit.pubkey = pubkey then
      isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
        deposit.amount deposit.signature
    else pure false

/-- One pending deposit at the fork: it stays in the queue, funds a builder, or is dropped.

The keys of the validators are fixed for the whole onboarding. -/
def onboardDeposit (config : Config) (checks : SignatureChecks)
    (validatorKeys : List BLSPubkey)
    (step : BeaconState preset .glamsterdam × Array PendingDeposit)
    (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset .glamsterdam × Array PendingDeposit) := do
  let (state, kept) := step
  let gloas : Fork.glamsterdam ≤ .glamsterdam := by decide
  -- A deposit without the builder prefix stays in the queue, even for the key of a builder.
  if isBuilderWithdrawalCredential deposit.withdrawalCredentials = false then
    return (state, kept.push deposit)
  match findBuilderByPubkey state gloas deposit.pubkey with
  -- A builder deposit for the key of a builder tops up its balance, whatever its signature.
  --
  -- A 64-bit overflow of that balance is an error.
  | some index =>
    let _ ← liftAccessor (liftArith (ofNatChecked index.val))
    let builder := (state.builders gloas).data[index]
    let balance ← liftAccessor (liftArith (addChecked builder.balance deposit.amount))
    return (state.putBuilder gloas index index.isLt { builder with balance }, kept)
  | none =>
    -- A valid signature makes a payload builder, deposited at the slot of the deposit.
    --
    -- That holds even for the key of a validator, since the two registries are apart.
    --
    -- EIP-7732 keeps every deposit for the key of a validator in the queue.
    --
    -- This step follows the later rule of the consensus layer, which EIPs#12627 brings to the EIP.
    if ← isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
        deposit.amount deposit.signature then
      let state ← addBuilderToRegistry state gloas deposit.pubkey PAYLOAD_BUILDER_VERSION
        (credentialAddress deposit.withdrawalCredentials) deposit.amount deposit.slot
      return (state, kept)
    -- An invalid one stays in the queue as a top-up of a validator of its key.
    if deposit.pubkey ∈ validatorKeys then return (state, kept.push deposit)
    -- It also stays when a deposit kept so far has its key and a valid signature.
    if ← isPendingValidator config checks kept.toList deposit.pubkey then
      return (state, kept.push deposit)
    -- Otherwise it is dropped.
    return (state, kept)

/-- The state after the pending deposits of builders become builders, at the fork. -/
def onboardBuildersFromPendingDeposits (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .glamsterdam) :
    Except TransitionError (BeaconState preset .glamsterdam) := do
  let gloas : Fork.glamsterdam ≤ .glamsterdam := by decide
  -- The keys of the validators, fixed for the whole onboarding.
  let validatorKeys := (state.validators.data.map (·.pubkey)).toList
  -- Each pending deposit in order, and the queue keeps those that stay, in their order.
  let (state, kept) ← (state.pendingDeposits (by decide)).data.foldlM
    (onboardDeposit config checks validatorKeys) (state, #[])
  return { state with
    pendingDeposits := fun _ => ⟨kept, withinBound_forkLimit_none fun before =>
      absurd before (by decide)⟩ }

/-- A list of a Fulu state as the same list of a Gloas state, whose type has no limit. -/
def toGloasList {α : Type} {limit : Nat} (list : ForkList .glamsterdam .fusaka α limit none) :
    ForkList .glamsterdam .glamsterdam α limit none :=
  ⟨list.data, withinBound_forkLimit_none fun before => absurd before (by decide)⟩

/-- The latest bid of a fresh Gloas state: the latest payload, built by its proposer.

It has the slot of the latest block, no value, no blobs and the root of no requests. -/
def upgradeBidToGloas (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    ExecutionPayloadBid preset .glamsterdam :=
  let header := pre.latestExecutionPayloadHeader (by decide)
  { parentBlockHash := header.parentHash
    parentBlockRoot := pre.latestBlockHeader.parentRoot
    blockHash := header.blockHash
    prevRandao := header.prevRandao
    feeRecipient := Vector.replicate 20 0
    gasLimit := header.gasLimit
    builderIndex := BUILDER_INDEX_SELF_BUILD
    slot := pre.latestBlockHeader.slot
    value := 0
    executionPayment := 0
    blobKzgCommitments := ⟨#[], withinBound_zero _⟩
    executionRequestsRoot := requestsRoot }

/-- The Gloas state of a Fulu state, with its fields carried over and the new fields added.

The new fields are those of an empty registry of builders and of a self-built latest payload.

Every recent payload counts as available, except that of the fork slot. -/
def upgradeGloasFields (config : Config) (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    BeaconState preset .glamsterdam :=
  let header := pre.latestExecutionPayloadHeader (by decide)
  -- The empty payments are rooted here, once, so that a read of the field does not root them.
  let payments : BuilderPendingPayments preset := .ofVector (Vector.replicate _ .empty)
  { genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions :=
      { previousVersion := pre.forkVersions.currentVersion
        currentVersion := config.GLOAS_FORK_VERSION
        epoch := getCurrentEpoch pre }
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun _ => pre.eth1Data (by decide)
    eth1DataVotes := fun _ => pre.eth1DataVotes (by decide)
    eth1DepositIndex := fun _ => pre.eth1DepositIndex (by decide)
    validators := carryRooted (by decide) pre.validators
    balances := toGloasList pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ => toGloasList (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => toGloasList (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => toGloasList (pre.inactivityScores (by decide))
    currentSyncCommittee := fun _ => pre.currentSyncCommittee (by decide)
    nextSyncCommittee := fun _ => pre.nextSyncCommittee (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => header.blockHash
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun _ => pre.depositRequestsStartIndex (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => toGloasList (pre.pendingDeposits (by decide))
    pendingPartialWithdrawals := fun _ => toGloasList (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => toGloasList (pre.pendingConsolidations (by decide))
    proposerLookahead := fun _ => pre.proposerLookahead (by decide)
    builders := fun _ => ⟨#[]⟩
    nextWithdrawalBuilderIndex := fun _ => 0
    -- The payloads before the fork count as available.
    --
    -- The step before a slot clears its bit, but the step before the fork slot ran under Fulu.
    --
    -- So the bit of the fork slot `s`, at `s mod SLOTS_PER_HISTORICAL_ROOT`, is cleared here.
    executionPayloadAvailability := fun _ =>
      ⟨Vector.ofFn fun i => i.val != (pre.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat⟩
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => ⟨#[]⟩
    latestExecutionPayloadBid := fun _ => upgradeBidToGloas pre requestsRoot
    payloadExpectedWithdrawals := fun _ => ⟨#[], withinBound_zero _⟩
    ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
    validatorPqRegistrations := fun heze => absurd heze.1 (by decide)
    builderPqRegistrations := fun heze => absurd heze.1 (by decide)
    validatorPreregistrations := fun pq => absurd pq (by decide)
    builderPreregistrations := fun pq => absurd pq (by decide)
    aggregationCommitteeWindow := fun pq => absurd pq (by decide) }

/-- The Gloas state of a Fulu state, at the first slot of the fork epoch. -/
def upgradeToGloas (config : Config) (checks : SignatureChecks) (pre : BeaconState preset .fusaka) :
    Except TransitionError (BeaconState preset .glamsterdam) := do
  -- The fields carry over, with a self-built latest bid on the root of empty requests.
  let requestsRoot ← liftSsz (SszType.hashTreeRoot (ExecutionRequests.empty preset .glamsterdam))
  let post := upgradeGloasFields config pre requestsRoot
  -- The window of payload committees is computed on the new state.
  let window ← liftAccessor (initializePtcWindow config post)
  -- Then the pending deposits of builders become builders, as EIP-7732 specifies.
  onboardBuildersFromPendingDeposits config checks { post with ptcWindow := fun _ => window }

/-- A list of a Gloas state as the same list of a Heze state, with the same limit. -/
def toHezeList {α : Type} {limit : Nat} {progressive : Option Nat}
    (list : ForkList .glamsterdam .glamsterdam α limit progressive) :
    ForkList .glamsterdam .hegota α limit progressive :=
  -- Both forks are past the switch, so both take the limit of the progressive list.
  ⟨list.data, by
    rw [forkLimit_eq_of_switch (fork' := .glamsterdam) (by decide) (by decide)]
    exact list.bound⟩

/-- A list that keeps its limit from the switch on, as the same list at another fork. -/
def carryLimited {fork post : Fork} {α : Type} {limit : Nat}
    (list : ForkList .glamsterdam fork α limit (some limit)) :
    ForkList .glamsterdam post α limit (some limit) :=
  ⟨list.data, withinBound_forkLimit_same list.size_le_limit⟩

/-- A bid as the same bid at a later fork, field by field. -/
def carryBid {fork post : Fork} (_upgrade : fork < post) (bid : ExecutionPayloadBid preset fork) :
    ExecutionPayloadBid preset post :=
  { parentBlockHash := bid.parentBlockHash
    parentBlockRoot := bid.parentBlockRoot
    blockHash := bid.blockHash
    prevRandao := bid.prevRandao
    feeRecipient := bid.feeRecipient
    gasLimit := bid.gasLimit
    builderIndex := bid.builderIndex
    slot := bid.slot
    value := bid.value
    executionPayment := bid.executionPayment
    blobKzgCommitments := carryLimited bid.blobKzgCommitments
    executionRequestsRoot := bid.executionRequestsRoot }

/-- The latest bid of a fresh Heze state: the Gloas bid, field by field. -/
def upgradeBidToHeze (bid : ExecutionPayloadBid preset .glamsterdam) :
    ExecutionPayloadBid preset .hegota :=
  carryBid (by decide) bid

/-- The Heze state of a Gloas state, with the fields of the deposit contract removed.

The PQ data of validators and of builders starts empty, and every other field carries over. -/
def upgradeHezeFields (config : Config) (pre : BeaconState preset .glamsterdam) :
    BeaconState preset .hegota :=
  { genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions :=
      { previousVersion := pre.forkVersions.currentVersion
        currentVersion := config.HEZE_FORK_VERSION
        epoch := getCurrentEpoch pre }
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := carryRooted (by decide) pre.validators
    balances := toHezeList pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ => toHezeList (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => toHezeList (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => toHezeList (pre.inactivityScores (by decide))
    currentSyncCommittee := fun _ => pre.currentSyncCommittee (by decide)
    nextSyncCommittee := fun _ => pre.nextSyncCommittee (by decide)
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
    pendingDeposits := fun _ => toHezeList (pre.pendingDeposits (by decide))
    pendingPartialWithdrawals := fun _ => toHezeList (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => toHezeList (pre.pendingConsolidations (by decide))
    proposerLookahead := fun _ => pre.proposerLookahead (by decide)
    builders := fun _ => pre.builders (by decide)
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => pre.builderPendingPayments (by decide)
    builderPendingWithdrawals := fun _ => pre.builderPendingWithdrawals (by decide)
    latestExecutionPayloadBid := fun _ =>
      upgradeBidToHeze (pre.latestExecutionPayloadBid (by decide))
    payloadExpectedWithdrawals := fun _ => toHezeList (pre.payloadExpectedWithdrawals (by decide))
    ptcWindow := fun _ => pre.ptcWindow (by decide)
    validatorPqRegistrations := fun _ => ⟨#[]⟩
    builderPqRegistrations := fun _ => ⟨#[]⟩
    validatorPreregistrations := fun pq => absurd pq (by decide)
    builderPreregistrations := fun pq => absurd pq (by decide)
    aggregationCommitteeWindow := fun pq => absurd pq (by decide) }

/-- The Heze state of a Gloas state, at the first slot of the fork epoch, which never fails. -/
def upgradeToHeze (config : Config) (pre : BeaconState preset .glamsterdam) :
    Except TransitionError (BeaconState preset .hegota) :=
  -- The result type is that of the other upgrades, so the fork boundary runs each alike.
  --
  -- Unlike the activation condition of EIP-8015, no check compares the two deposit indices.
  --
  -- That condition constrains the choice of the fork epoch, not the upgrade.
  --
  -- Both indices stopped changing at Fulu, so no such check protects a deposit.
  --
  -- A network that starts at Fulu or later never sets the start index of the requests.
  --
  -- The fields of the deposit contract go, the PQ data starts empty, and the others carry over.
  pure (upgradeHezeFields config pre)

end EthLib.Consensus
