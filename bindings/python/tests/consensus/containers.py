"""The beacon containers that EthLib defines, and the forks that have each."""

import pytest

# Each fork of the beacon chain up to Heze, as consensus-specs names it, with its name in Lean.
FORKS = {
    "phase0": "phase0",
    "altair": "altair",
    "bellatrix": "bellatrix",
    "capella": "shapella",
    "deneb": "dencun",
    "electra": "pectra",
    "fulu": "fusaka",
    "gloas": "glamsterdam",
    "heze": "hegota",
}

# Each container that EthLib defines, with the first fork at which EthLib holds it.
# It also gives the first fork at which EthLib does not hold it.
# At that fork, the fork drops it, or EthLib does not hold its form yet.
CONTAINERS = {
    "Fork": ("phase0", None),
    "ForkData": ("phase0", None),
    "SigningData": ("phase0", None),
    "Checkpoint": ("phase0", None),
    "Validator": ("phase0", None),
    "AttestationData": ("phase0", None),
    "PendingAttestation": ("phase0", "altair"),
    "Eth1Data": ("phase0", None),
    "HistoricalBatch": ("phase0", "capella"),
    "DepositMessage": ("phase0", None),
    "DepositData": ("phase0", None),
    "BeaconBlockHeader": ("phase0", None),
    "SignedBeaconBlockHeader": ("phase0", None),
    "Eth1Block": ("phase0", None),
    "ProposerSlashing": ("phase0", None),
    "Deposit": ("phase0", None),
    "VoluntaryExit": ("phase0", None),
    "SignedVoluntaryExit": ("phase0", None),
    "Attestation": ("phase0", None),
    "IndexedAttestation": ("phase0", None),
    "AttesterSlashing": ("phase0", None),
    "AggregateAndProof": ("phase0", None),
    "SignedAggregateAndProof": ("phase0", None),
    "SingleAttestation": ("electra", None),
    "SyncCommittee": ("altair", None),
    "SyncAggregate": ("altair", None),
    "SyncCommitteeMessage": ("altair", None),
    "SyncCommitteeContribution": ("altair", None),
    "ContributionAndProof": ("altair", None),
    "SignedContributionAndProof": ("altair", None),
    "SyncAggregatorSelectionData": ("altair", None),
    "HistoricalSummary": ("capella", None),
    "BLSToExecutionChange": ("capella", None),
    "SignedBLSToExecutionChange": ("capella", None),
    "PendingDeposit": ("electra", None),
    "PendingPartialWithdrawal": ("electra", None),
    "PendingConsolidation": ("electra", None),
    "DepositRequest": ("electra", None),
    "WithdrawalRequest": ("electra", None),
    "ConsolidationRequest": ("electra", None),
    "ExecutionRequests": ("electra", None),
    "BeaconBlockBody": ("phase0", None),
    "BeaconBlock": ("phase0", None),
    "SignedBeaconBlock": ("phase0", None),
    "BeaconState": ("phase0", None),
    "BlobSidecar": ("deneb", "fulu"),
    "LightClientHeader": ("altair", None),
    "LightClientBootstrap": ("altair", None),
    "LightClientUpdate": ("altair", None),
    "LightClientFinalityUpdate": ("altair", None),
    "LightClientOptimisticUpdate": ("altair", None),
    "BlobIdentifier": ("deneb", "fulu"),
    "DataColumnSidecar": ("fulu", None),
    "DataColumnsByRootIdentifier": ("fulu", None),
    "MatrixEntry": ("fulu", None),
    "PartialDataColumnSidecar": ("fulu", None),
    "PartialDataColumnPartsMetadata": ("fulu", None),
    "PartialDataColumnHeader": ("fulu", "gloas"),
    "PartialDataColumnGroupID": ("fulu", None),
    "Withdrawal": ("capella", None),
    "ExecutionPayload": ("bellatrix", None),
    "ExecutionPayloadHeader": ("bellatrix", "gloas"),
    "PowBlock": ("bellatrix", None),
    "Builder": ("gloas", None),
    "BuilderPendingPayment": ("gloas", None),
    "BuilderPendingWithdrawal": ("gloas", None),
    "BuilderDepositRequest": ("gloas", None),
    "BuilderExitRequest": ("gloas", None),
    "PayloadAttestationData": ("gloas", None),
    "PayloadAttestationMessage": ("gloas", None),
    "PayloadAttestation": ("gloas", None),
    "IndexedPayloadAttestation": ("gloas", None),
    "NewPayloadRequest": ("bellatrix", None),
    "ExecutionPayloadBid": ("gloas", None),
    "SignedExecutionPayloadBid": ("gloas", None),
    "ExecutionPayloadEnvelope": ("gloas", None),
    "SignedExecutionPayloadEnvelope": ("gloas", None),
    "ProposerPreferences": ("gloas", None),
    "SignedProposerPreferences": ("gloas", None),
}

# The Heze containers that hold the lists of PQ registrations of EIP-8483.
# The pinned release adds those lists to Heze, and EthLib leaves EIP-8483 out of Heze.
# EIP-8081 schedules EIP-8483, and EthLib waits for the decision of issue #2011 before it adds it.
# So a Heze case of these containers fails to decode, and the suites expect that until then.
# Every Heze state holds the lists, so every Heze case that reads a state fails too.
PQ_DATA_SIZES = "the Heze state and body of the release hold the PQ registrations of EIP-8483"
HEZE_PQ_DATA = frozenset(
    {
        "BeaconBlockBody",
        "BeaconBlock",
        "SignedBeaconBlock",
        "BeaconState",
        "ExecutionRequests",
        "NewPayloadRequest",
        "ExecutionPayloadEnvelope",
        "SignedExecutionPayloadEnvelope",
    }
)


def case_forks(container: str) -> tuple[str, ...]:
    """The forks, as consensus-specs names them, whose cases of a container EthLib runs."""
    first, dropped = CONTAINERS[container]
    forks = tuple(FORKS)
    return forks[forks.index(first) : len(forks) if dropped is None else forks.index(dropped)]


def holds_pq_data(fork: str, container: str | None) -> bool:
    """Whether a case holds PQ registrations; `container` is `None` for a case with a state."""
    return fork == "heze" and (container is None or container in HEZE_PQ_DATA)


# The mark of a Heze case that holds PQ registrations, which EthLib cannot decode.
# The runners report that failure in different ways, so the mark names no exception.
PQ_DATA_XFAIL = pytest.mark.xfail(strict=True, reason=PQ_DATA_SIZES)
