module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Cryptography.Proofs.Xmss.Checks
public import EthLib.Consensus.Proofs.Transition.SyncAggregateKeys
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# The signature checks that blocks of a run make

Two runs share a run from genesis to a state `x`, then split into two tails.

Each check that a block of a run makes is a call of a signature check.

An accepted call is a signature by the key that it reads, under an assumption on those calls.

The assumption says that none of those calls accepted a forgery.

Before PQ the checks of attestations and headers are BLS checks, and from PQ leanXMSS checks.

Under the same assumptions, a key that one run newly slashes signed two conflicting objects.

Otherwise SHA-256 collides in the signing roots of that run.

This module does not show that a block of either run could include a slashing of those keys.

With a signature by the key alone on each data, a separate module shows when a state accepts one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A run keeps the genesis validators root of its first state. -/
theorem _root_.EthLib.Consensus.Run.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    (run : Run config checks g a) :
    a.state.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
  genesisValidatorsRoot_chainSteps run.chainSteps

/-- A run from a genesis of deposits reaches only states that hold versions of the config. -/
theorem _root_.EthLib.Consensus.Run.forkVersions_ofConfig {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) :
    a.state.forkVersions.OfConfig config := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact forkVersions_ofConfig_of_genesis_chainSteps initialized run.chainSteps

/-- A run from a genesis of deposits reaches only states that read one of two versions.

At each epoch the state reads the version of its fork, or that of the consensus fork before it. -/
theorem _root_.EthLib.Consensus.Run.versionAt_of_genesis {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) (epoch : Epoch) :
    a.state.forkVersions.versionAt epoch = config.forkVersion a.fork ∨
      ∃ previous first, config.nextConsensusFork previous = some (a.fork, first) ∧
        a.state.forkVersions.versionAt epoch = config.forkVersion previous := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact versionAt_of_genesis_chainSteps initialized run.chainSteps epoch

/-- The state before a block of the run has the genesis validators root of the run. -/
theorem CheckSite.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    site.before.genesisValidatorsRoot = g.state.genesisValidatorsRoot := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact pre.genesisValidatorsRoot

/-- A block of a run that ends before PQ is at a fork before PQ. -/
theorem CheckSite.fork_lt_pq {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (early : a.fork < .pq) : site.fork < .pq :=
  Nat.lt_of_le_of_lt (run.fork_le_last_of_contains site.member) early

/-- The steps before the operations of a block of the run reach the state at which they start. -/
theorem CheckSite.stateBeforeOperations_eq {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    stateBeforeOperations config checks site.engine site.before site.signed.message =
      .ok site.input := by
  obtain ⟨inputRun, inputEq⟩ := site.started.exists_run
  rw [inputEq]
  exact stateBeforeOperations_eq_result inputRun

/-- The call of an aggregate check of given keys on a state, when its domain and root compute.

It holds the keys, the signing root of the data as bytes, and the signature. -/
def keyedCall {α : Type} [SszType α] {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (keys : Array BLSPubkey) (domainType : DomainType)
    (epoch : Epoch) (data : α) (signature : BLSSignature) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  let domain ← (getDomain config state domainType (some epoch)).toOption
  let root ← (computeSigningRoot data domain).toOption
  return (keys, bytesOfVector root, signature)

/-- The call of given keys is some call exactly when its domain and root give that call. -/
theorem keyedCall_eq_some_iff {α : Type} [SszType α] {fork : Fork}
    -- The state, the keys, the domain type, the epoch, the data, the signature and the call.
    {state : BeaconState preset fork} {keys : Array BLSPubkey} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the keys is `call` exactly when some domain and some root give the facts below.
    keyedCall config state keys domainType epoch data signature = some call ↔ ∃ domain root,
      -- The state gives that domain for the domain type at the epoch.
      getDomain config state domainType (some epoch) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot data domain = .ok root ∧
        -- The call `call` holds the keys, that root as bytes, and the signature.
        call = (keys, bytesOfVector root, signature) := by
  simp only [keyedCall, Option.bind_eq_some_iff, bind, pure, Option.some.injEq,
    toOption_eq_some_iff, eq_comm (b := call), exists_and_left]

/-- The call of an aggregate check of signers on a state, when each of its reads succeeds.

It holds the keys of the signers, the signing root of the data as bytes, and the signature. -/
def checkCall {α : Type} [SszType α] {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (indices : List ValidatorIndex) (domainType : DomainType)
    (epoch : Epoch) (data : α) (signature : BLSSignature) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  let keys ← (indices.toArray.mapM fun index => do
    return (← liftAccessor (getValidator state index)).pubkey).toOption
  keyedCall config state keys domainType epoch data signature

/-- The call of a check is some call exactly when each of its reads succeeds with that call. -/
theorem checkCall_eq_some_iff {α : Type} [SszType α] {fork : Fork}
    -- The state, the signers, the domain type, the epoch, the data, the signature and the call.
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the check is `call` exactly when some domain and some root give the facts below.
    checkCall config state indices domainType epoch data signature = some call ↔ ∃ domain root,
      -- Each signer is a validator of the state, and their keys in order are the keys of `call`.
      (indices.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that domain for the domain type at the epoch.
        getDomain config state domainType (some epoch) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the signature.
        call.2 = (bytesOfVector root, signature) := by
  obtain ⟨keys, bytes, signature⟩ := call
  simp only [checkCall, Option.bind_eq_some_iff, bind, toOption_eq_some_iff,
    keyedCall_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, keysOk, domain, root, domainOk, rootOk, rfl, rfl, rfl⟩
    exact ⟨domain, root, keysOk, domainOk, rootOk, rfl, rfl⟩
  · rintro ⟨domain, root, keysOk, domainOk, rootOk, rfl, rfl⟩
    exact ⟨_, keysOk, domain, root, domainOk, rootOk, rfl, rfl, rfl⟩

/-- The call of a check holds one key for each signer. -/
theorem size_of_checkCall_eq_some {α : Type} [SszType α] {fork : Fork}
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (called : checkCall config state indices domainType epoch data signature = some call) :
    call.1.size = indices.length := by
  obtain ⟨-, -, mapped, -, -, -⟩ := checkCall_eq_some_iff.mp called
  simpa using (array_mapM_ok mapped).1

/-- Before PQ, the call of a check of an indexed attestation on a state, when its reads succeed.

It holds the keys that the check reads, the signing root as bytes, and the signature. -/
def indexedCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (indexed : IndexedAttestation preset fork) (before : fork < .pq) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) :=
  checkCall config state indexed.attestingIndices.data.toList DOMAIN_BEACON_ATTESTER
    indexed.data.target.epoch indexed.data (indexed.signature before)

/-- The call of a check is some call exactly when each of its reads succeeds with that call. -/
theorem indexedCall_eq_some_iff {fork : Fork}
    -- The state, the indexed attestation and the call.
    {state : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork} {before : fork < .pq}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the check is `call` exactly when some domain and some root give the facts below.
    indexedCall config state indexed before = some call ↔ ∃ domain root,
      -- Each attester is a validator of the state, and their keys in order are those of `call`.
      (indexed.attestingIndices.data.toList.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that attester domain at the target epoch of the data.
        getDomain config state DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
          .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot indexed.data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the signature of the attestation.
        call.2 = (bytesOfVector root, indexed.signature before) :=
  checkCall_eq_some_iff

/-- The call of a check of an indexed payload attestation, when each of its reads succeeds.

It holds the keys that the check reads, the signing root as bytes, and the signature. -/
def indexedPayloadCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (indexed : IndexedPayloadAttestation preset) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) :=
  checkCall config state indexed.attestingIndices.data.toList DOMAIN_PTC_ATTESTER
    (computeEpochAtSlot preset indexed.data.slot) indexed.data indexed.signature

/-- The call of a payload attestation check is some call exactly when its reads give that call. -/
theorem indexedPayloadCall_eq_some_iff {fork : Fork}
    -- The state, the indexed payload attestation and the call.
    {state : BeaconState preset fork}
    {indexed : IndexedPayloadAttestation preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the check is `call` exactly when some domain and some root give the facts below.
    indexedPayloadCall config state indexed = some call ↔ ∃ domain root,
      -- Each attester is a validator of the state, and their keys in order are those of `call`.
      (indexed.attestingIndices.data.toList.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that payload timeliness domain at the epoch of the slot of the data.
        getDomain config state DOMAIN_PTC_ATTESTER
            (some (computeEpochAtSlot preset indexed.data.slot)) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot indexed.data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the signature of the attestation.
        call.2 = (bytesOfVector root, indexed.signature) :=
  checkCall_eq_some_iff

/-- Before PQ, the call that checks a signed header under `key`, when its domain and root compute.

It holds the key, the signing root as bytes, and the signature. -/
def headerCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (key : BLSPubkey) (header : SignedBeaconBlockHeader fork) (before : fork < .pq) :
    Option (BLSPubkey × ByteArray × BLSSignature) := do
  let domain ← (getDomain config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset header.message.slot))).toOption
  let root ← (computeSigningRoot header.message domain).toOption
  return (key, bytesOfVector root, header.signature before)

/-- The call of a header check is some call exactly when its domain and signing root give it. -/
theorem headerCall_eq_some_iff {fork : Fork} {state : BeaconState preset fork} {key : BLSPubkey}
    {header : SignedBeaconBlockHeader fork} {before : fork < .pq}
    {call : BLSPubkey × ByteArray × BLSSignature} :
    headerCall config state key header before = some call ↔ ∃ domain root,
      getDomain config state DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (key, bytesOfVector root, header.signature before) := by
  simp only [headerCall, Option.bind_eq_some_iff, bind, pure, Option.some.injEq,
    toOption_eq_some_iff]
  constructor
  · rintro ⟨domain, domainOk, root, rootOk, rfl⟩
    exact ⟨domain, root, domainOk, rootOk, rfl⟩
  · rintro ⟨domain, root, domainOk, rootOk, rfl⟩
    exact ⟨domain, domainOk, root, rootOk, rfl⟩

/-- The aggregate calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature.

Each check before PQ gives one call, since only then does an attestation carry a BLS signature. -/
def aggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ before : c.fork < .pq,
    indexedCall config c.checked c.indexed before = some call}

/-- The BLS calls of the accepted checks of slashed headers that blocks of the run made.

Each call holds the key of the proposer, the signing root of a header as bytes, and its signature.

Each proposer slashing before PQ gives two calls, one for each of its headers. -/
def verifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ before : c.fork < .pq,
      headerCall config c.checked key header before = some call}

/-- The leanXMSS calls of the accepted checks of slashed headers that blocks of the run made.

Each call holds the leanXMSS key of the proposer, the signing root of a header, and its signature.

The root is padded to 40 bytes, as leanXMSS signs it.

Each proposer slashing from PQ gives two calls, one for each of its headers. -/
def xmssVerifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (XMSSPubkey × Bytes40 × XMSSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      ∃ later : .pq ≤ c.fork,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (c.xmssKey, padToMessage root, header.xmssSignature later)}

/-- A run that ends before PQ makes no leanXMSS header call, since no block of it is at PQ. -/
theorem xmssVerifyCalls_eq_empty {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (early : a.fork < .pq) : xmssVerifyCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, c, _, _, _, _, later, -⟩
  exact absurd later (Nat.not_le.mpr (c.toCheckSite.fork_lt_pq early))

/-- Two runs that end before PQ meet the assumption on leanXMSS header calls.

It holds for any check and any relation, since the runs make no such call. -/
theorem xmssVerifySoundOn_of_lt_pq {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b) (beforeA : a.fork < .pq)
    (beforeB : b.fork < .pq) (xmssSigned : XMSSPubkey → Bytes40 → Prop) :
    checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls left ∪ xmssVerifyCalls right) xmssSigned := by
  intro _ _ _ call
  simp [xmssVerifyCalls_eq_empty left beforeA, xmssVerifyCalls_eq_empty right beforeB] at call

/-- The proof calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds one statement and the bytes of the proof of the attestation.

The statement holds the leanXMSS keys that the check read, and the signing root of the data.

leanXMSS signs that root padded to 40 bytes.

Each check from PQ gives one call, since only then does an attestation carry a proof. -/
def xmssAggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array XMSSAggregateStatement × ByteArray) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ pubkeys domain root, ∃ later : .pq ≤ c.fork,
    (c.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
        return (← liftAccessor (getValidator c.checked index)).xmssPubkey) = .ok pubkeys ∧
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      call = (#[{ pubkeys, message := padToMessage root }], ⟨(c.indexed.proof later).data⟩)}

/-- A run that ends before PQ makes no proof call for an indexed attestation. -/
theorem xmssAggregateCalls_eq_empty {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (early : a.fork < .pq) : xmssAggregateCalls run = ∅ := by
  ext call
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, c, _, _, _, later, -⟩
  exact absurd later (Nat.not_le.mpr (c.toCheckSite.fork_lt_pq early))

/-- From Gloas, a check of a payload attestation that a block of the run executed and accepted.

The check ran where the operations of the block put it, in the fold of the payload attestations.

That fold starts from the state after the changes of credentials, and each check keeps the state. -/
structure PayloadAttestationCheck {g a : ForkedBeaconState preset} (run : Run config checks g a)
    extends CheckSite run where
  gloas : .glamsterdam ≤ fork
  /-- The operations of the block, from the state at which they start. -/
  operations : OperationsGloasRun config checks input signed.message.body gloas
    before.latestBlockHeader.slot
  attestation : PayloadAttestation preset
  /-- The state that the check reads. -/
  checked : BeaconState preset fork
  /-- The fold of the payload attestations reaches that state just before the attestation. -/
  visits : FoldVisits (processPayloadAttestation config checks · gloas ·) operations.changed
    signed.message.body.payloadVotes.toList checked attestation
  indexed : IndexedPayloadAttestation preset
  indexedOk : getIndexedPayloadAttestation config checked gloas attestation = .ok indexed
  valid : isValidIndexedPayloadAttestation config checks checked indexed = .ok true

/-- From Gloas, the calls of the accepted payload attestation checks that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature. -/
def payloadAttestationCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ c : PayloadAttestationCheck run,
    indexedPayloadCall config c.checked c.indexed = some call}

/-- From Altair, the sync committees and the sync aggregates of the accepted sync checks of the run.

Each check reads the current sync committee of the state after the operations of its block. -/
def syncAggregateChecks {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (SyncCommittee preset × SyncAggregate preset) :=
  {pair | ∃ c : CheckSite run, ∃ block : BlockRun config checks c.engine c.before c.signed.message,
    block.result = c.after ∧ ∃ altair : .altair ≤ c.fork ∧ c.fork < .pq,
      pair = ((block.operated.currentSyncCommittee altair).value,
        c.signed.message.body.syncAggregate altair)}

/-- From Altair, the call of the check of a sync aggregate on a state, when its reads succeed.

It holds the keys of the members whose bit is set, in committee order, one for each such seat.

It also holds the signing root of the block root at the slot before as bytes, and the signature.

The check itself may read other keys. -/
def syncAggregateCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (altair : .altair ≤ fork ∧ fork < .pq) (aggregate : SyncAggregate preset) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  -- The root of the block at the slot before, `max(s, 1) - 1` for the slot `s` of the state.
  let root ← (getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1)).toOption
  keyedCall config state
    ((state.currentSyncCommittee altair).value.participantKeys aggregate.syncCommitteeBits)
    DOMAIN_SYNC_COMMITTEE (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)) root
    aggregate.syncCommitteeSignature

/-- The call of a sync aggregate check is some call exactly when its reads give that call. -/
theorem syncAggregateCall_eq_some_iff {fork : Fork}
    -- A state of that fork.
    {state : BeaconState preset fork}
    -- The fork of the state is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    -- A sync aggregate and a call.
    {aggregate : SyncAggregate preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call is `call` exactly when some block root, domain and signing root give these facts.
    syncAggregateCall config state altair aggregate = some call ↔ ∃ root domain signingRoot,
      -- The state gives that block root at the slot before its own, `max(s, 1) - 1`.
      getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root ∧
        -- The state gives that sync committee domain at the epoch of that slot.
        getDomain config state DOMAIN_SYNC_COMMITTEE
          (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1))) = .ok domain ∧
        -- The block root has that signing root in that domain.
        computeSigningRoot root domain = .ok signingRoot ∧
        -- The call holds the keys of the set seats, that signing root as bytes, and the signature.
        call = ((state.currentSyncCommittee altair).value.participantKeys
            aggregate.syncCommitteeBits,
          bytesOfVector signingRoot, aggregate.syncCommitteeSignature) := by
  simp only [syncAggregateCall, Option.bind_eq_some_iff, bind, toOption_eq_some_iff,
    keyedCall_eq_some_iff]
  exact ⟨fun ⟨root, rootOk, domain, signingRoot, rest⟩ => ⟨root, domain, signingRoot, rootOk, rest⟩,
    fun ⟨root, domain, signingRoot, rootOk, rest⟩ => ⟨root, rootOk, domain, signingRoot, rest⟩⟩

/-- From Altair, the calls of the accepted sync checks of the run, each under its signers' keys.

Each call holds the keys of the members whose bit is set, the signing root and the signature.

A sync committee may hold a key in several seats.

A call lists such a key once for each of its seats whose bit is set. -/
def syncAggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ c : CheckSite run, ∃ block : BlockRun config checks c.engine c.before c.signed.message,
    block.result = c.after ∧ ∃ altair : .altair ≤ c.fork ∧ c.fork < .pq,
      syncAggregateCall config block.operated altair
        (c.signed.message.body.syncAggregate altair) = some call}

/-- `key` signed `root`, the signing root of `object` in a domain of the given type and version.

The domain is that of the given genesis validators root and of the given fork version. -/
def SignedIn (config : Config) (genesisRoot : Root) (signed : BLSPubkey → ByteArray → Prop)
    (key : BLSPubkey) (domainType : DomainType) (version : Version) {α : Type} [SszType α]
    (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ signed key (bytesOfVector root)

/-- The leanXMSS key `key` signed `root`, the signing root of `object` in a domain.

The domain is that of the given type, genesis validators root and fork version.

The signed message is that root padded to 40 bytes. -/
def XmssSignedIn (config : Config) (genesisRoot : Root)
    (xmssSigned : XMSSPubkey → Bytes40 → Prop) (key : XMSSPubkey) (domainType : DomainType)
    (version : Version) {α : Type} [SszType α] (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ xmssSigned key (padToMessage root)

/-- The attestation data of the accepted checks of indexed attestations of the run.

Each comes with the attester domain that its check reads, at the target epoch of the data. -/
def attestationSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (AttestationData × Domain) :=
  {pair | ∃ key, ∃ c : AttestationCheck run key, c.indexed.data = pair.1 ∧
    getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
      .ok pair.2}

/-- The headers of the accepted checks of proposer slashings of the run.

Each comes with the proposer domain that its check reads, at the epoch of the slot of the header. -/
def headerSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BeaconBlockHeader × Domain) :=
  {pair | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], header.message = pair.1 ∧
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset header.message.slot)) = .ok pair.2}

/-- A key read at each index holds the key that it reads at a given index of the registry. -/
private theorem read_mem_of_mapM {β : Type} {fork : Fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (read : Validator → β) {keys : Array β}
    (mapped : (indices.toArray.mapM fun index => do
      return read (← liftAccessor (getValidator state index))) = .ok keys)
    {i : ValidatorIndex} (member : i ∈ indices) {v : Validator}
    (found : state.validators.data[i.toNat]? = some v) : read v ∈ keys := by
  simp only [bind_pure_comp, Array.mapM_eq_mapM_toList] at mapped
  cases listed : (indices.mapM fun index => read <$> liftAccessor (getValidator state index)) with
  | error e =>
    rw [listed] at mapped
    cases mapped
  | ok ys =>
    rw [listed] at mapped
    simp only [Functor.map, Except.map, Except.ok.injEq] at mapped
    subst mapped
    obtain ⟨y, mem, readOk⟩ := exists_mem_of_mapM_ok listed member
    simp [getValidator, found, liftAccessor, Except.mapError, Functor.map, Except.map] at readOk
    subst readOk
    simpa using mem

/-- From PQ, a valid indexed attestation carries a proof of the statement of its validators.

The statement holds their leanXMSS keys, in order, and the signing root of its data.

leanXMSS signs that root padded to 40 bytes. -/
private theorem isValidIndexedAttestation_proof {fork : Fork} {state : BeaconState preset fork}
    {attestation : IndexedAttestation preset fork} (later : .pq ≤ fork)
    (valid : isValidIndexedAttestation config checks state attestation = .ok true) :
    ∃ pubkeys domain signingRoot,
      attestation.attestingIndices.data.toList.toArray.mapM
          (fun index => do return (← liftAccessor (getValidator state index)).xmssPubkey) =
        .ok pubkeys ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot attestation.data domain = .ok signingRoot ∧
      checks.xmss.verifyAggregates #[{ pubkeys, message := padToMessage signingRoot }]
        ⟨(attestation.proof later).data⟩ = true := by
  simp only [isValidIndexedAttestation] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · split at valid
    · rename_i before
      exact absurd later (Nat.not_le.mpr before)
    simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure,
      Except.ok.injEq] at valid
    obtain ⟨pubkeys, pubkeysOk, domain, domainOk, signingRoot, rootOk, verified⟩ := valid
    exact ⟨pubkeys, domain, signingRoot, pubkeysOk, domainOk, rootOk, verified⟩

/-- An accepted check of an indexed attestation that names `key` is a signature by `key`. -/
theorem AttestationCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) (before : c.fork < .pq)
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of the run accepted a forgery under `signed`.
    (sound : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed) :
    -- The data and domain of the check are a signing of the run.
    ∃ domain root, (c.indexed.data, domain) ∈ attestationSignings run ∧
      -- The signed root is the root of that signing.
      computeSigningRoot c.indexed.data domain = .ok root ∧
      -- The key signed the signing root of the data, in the attester domain of the run.
      -- The version is what the state before the block reads at the target epoch of the data.
      SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_BEACON_ATTESTER
        (c.before.forkVersions.versionAt c.indexed.data.target.epoch) c.indexed.data root := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_signature before c.valid
  -- The call is one of the aggregate calls of the run.
  have call : (pubkeys, bytesOfVector root, c.indexed.signature before) ∈ aggregateCalls run :=
    ⟨key, c, before, indexedCall_eq_some_iff.mpr ⟨domain, root, keysOk, domainOk, rootOk, rfl⟩⟩
  -- The data and its domain are one of the attestation signings of the run.
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The aggregate reads the key of each of its indices, so it holds the key of `i`.
  have holds : v.pubkey ∈ pubkeys := read_mem_of_mapM Validator.pubkey keysOk member found
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    (c.site.frame.genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    c.site.frame.forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  exact ⟨domain, root, signing, rootOk, domain, domainOk, rootOk,
    sound _ _ _ call verified _ holds⟩

/-- From PQ, an accepted check of an indexed attestation that names `key` is a leanXMSS signature.

The signer is a validator with `key` in the checked state, and the key is its leanXMSS key.

This needs the assumption on the proof calls of the checks of indexed attestations of the run. -/
theorem AttestationCheck.xmssSignedIn {g a : ForkedBeaconState preset}
    -- A check in the run of an indexed attestation that names the BLS key `key`.
    {run : Run config checks g a} {key : BLSPubkey} (c : AttestationCheck run key)
    -- The check is from PQ, and `xmssSigned` relates leanXMSS keys to messages.
    (later : .pq ≤ c.fork) {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- The proof checks of the attestations of attester slashings meet the assumption.
    (sound : checks.xmss.AggregateSoundOn (· ∈ xmssAggregateCalls run) xmssSigned) :
    -- The data and domain of the check are a signing of the run, and the signed root is its root.
    ∃ domain root, (c.indexed.data, domain) ∈ attestationSignings run ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      -- A validator with `key` at the checked state signed the root with its leanXMSS key.
      --
      -- The version is what the state before the block reads at the target epoch of the data.
      ∃ v ∈ c.checked.validators.data, v.pubkey = key ∧
        XmssSignedIn config g.state.genesisValidatorsRoot xmssSigned v.xmssPubkey
          DOMAIN_BEACON_ATTESTER (c.before.forkVersions.versionAt c.indexed.data.target.epoch)
          c.indexed.data root := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_proof later c.valid
  -- The call is one of the proof calls of the run.
  have call : (#[{ pubkeys, message := padToMessage root }],
      (⟨(c.indexed.proof later).data⟩ : ByteArray)) ∈ xmssAggregateCalls run :=
    ⟨key, c, pubkeys, domain, root, later, keysOk, domainOk, rootOk, rfl⟩
  -- The data and its domain are one of the attestation signings of the run.
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The statement reads the leanXMSS key of each index, so it holds the key of `i`.
  have holds : v.xmssPubkey ∈ pubkeys := read_mem_of_mapM Validator.xmssPubkey keysOk member found
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    (c.site.frame.genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    c.site.frame.forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  exact ⟨domain, root, signing, rootOk, v, Array.mem_of_getElem? found, rfl, domain, domainOk,
    rootOk, sound _ _ call verified { pubkeys, message := padToMessage root } (by simp) _ holds⟩

/-- Both headers of a checked proposer slashing are signatures by `key`. -/
theorem HeaderCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : HeaderCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    {xmssSigned : XMSSPubkey → Bytes40 → Prop}
    -- No header call of the run accepted a forgery under `signed`.
    (sound : checks.VerifySoundOn (· ∈ verifyCalls run) signed)
    -- No leanXMSS header call of the run accepted a forgery under `xmssSigned`.
    (xmssSound : checks.xmss.VerifySoundOn (· ∈ xmssVerifyCalls run) xmssSigned) :
    -- The facts below hold for each of the two headers of the slashing.
    ∀ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2],
      -- The header and the domain of its check are a signing of the run.
      ∃ domain root, (header.message, domain) ∈ headerSignings run ∧
        -- The signed root is the root of that signing.
        computeSigningRoot header.message domain = .ok root ∧
        -- Before PQ, the key signed the header's signing root, in the proposer domain of the run.
        ((c.fork < .pq ∧ SignedIn config g.state.genesisValidatorsRoot signed key
            DOMAIN_BEACON_PROPOSER
            -- The version is what the state before the block reads at the header's epoch.
            (c.before.forkVersions.versionAt (computeEpochAtSlot preset header.message.slot))
            header.message root) ∨
          -- From PQ, the leanXMSS key of the check signed it, in the same domain and version.
          (.pq ≤ c.fork ∧ XmssSignedIn config g.state.genesisValidatorsRoot xmssSigned c.xmssKey
            DOMAIN_BEACON_PROPOSER
            (c.before.forkVersions.versionAt (computeEpochAtSlot preset header.message.slot))
            header.message root)) := by
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    ((BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  intro header member
  have checked : checkHeaderSignature config checks c.checked key c.xmssKey header = .ok () := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact c.first
    · exact c.second
  obtain ⟨domain, root, domainOk, rootOk, verified⟩ := checkHeaderSignature_ok checked
  -- The proposer signed the root: by a BLS call before PQ, and by a leanXMSS call from PQ.
  have signs : (c.fork < .pq ∧ signed key (bytesOfVector root)) ∨
      (.pq ≤ c.fork ∧ xmssSigned c.xmssKey (padToMessage root)) := by
    by_cases before : c.fork < .pq
    · rw [checks.verifyAt_of_lt_pq before] at verified
      exact .inl ⟨before, sound _ _ _
        ⟨key, c, header, member, before,
          headerCall_eq_some_iff.mpr ⟨domain, root, domainOk, rootOk, rfl⟩⟩ verified⟩
    · have later : .pq ≤ c.fork := Nat.le_of_not_lt before
      rw [checks.verifyAt_of_pq_le later] at verified
      exact .inr ⟨later, xmssSound _ _ _
        ⟨key, c, header, member, domain, root, later, domainOk, rootOk, rfl⟩ verified⟩
  -- The header and its domain are one of the header signings of the run.
  have signing : (header.message, domain) ∈ headerSignings run :=
    ⟨key, c, header, member, rfl, domainOk⟩
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  refine ⟨domain, root, signing, rootOk, ?_⟩
  rcases signs with ⟨before, signs⟩ | ⟨later, signs⟩
  · exact .inl ⟨before, domain, domainOk, rootOk, signs⟩
  · exact .inr ⟨later, domain, domainOk, rootOk, signs⟩

/-- The state before a block of a run from a genesis of deposits reads a version of the config.

At each epoch, that version is the version of a fork of the config. -/
theorem CheckSite.versionAt {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (genesis : Genesis config checks g) (epoch : Epoch) :
    ∃ read : Fork, site.before.forkVersions.versionAt epoch = config.forkVersion read := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact (pre.forkVersions_ofConfig genesis).versionAt epoch

/-- A block step of a tail, read as a block step of the run that the tail ends. -/
def CheckSite.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} (site : CheckSite tail) : CheckSite (shared.append tail) :=
  { site with member := (shared.contains_append tail _).mpr (.inr site.member) }

/-- A check of an indexed attestation by a tail, read as a check by the run that it ends. -/
def AttestationCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : AttestationCheck tail key) :
    AttestationCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- A check of a proposer slashing by a tail, read as a check by the run that it ends. -/
def HeaderCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : HeaderCheck tail key) :
    HeaderCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- The proposer of a proposer slashing checked in a tail holds its key at its index at `x`.

The key is at some index of the registry at `x`, and no two validators share a key at `x`.

The registry keeps its keys and their distinctness, so the proposer index is that index.

The tail must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem HeaderCheck.proposerIndex_eq {x a : ForkedBeaconState preset}
    {tail : Run config checks x a} {key : BLSPubkey} (c : HeaderCheck tail key)
    (distinctX : PubkeysDistinct x.state) (within : PqUncrossed x.fork a.fork) {i : Nat}
    {v : Validator} (found : x.state.validators.data[i]? = some v) (keyEq : v.pubkey = key) :
    c.slashing.signedHeader1.message.proposerIndex.toNat = i := by
  obtain ⟨pre, -, -⟩ := tail.contains_split _ c.member
  -- The registry at `x` is a prefix of the registry before the block, with distinct keys.
  obtain ⟨prefixed, carried⟩ := validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
    (within_pq_split (fork_le_of_chainSteps pre.chainSteps) (tail.fork_le_last_of_contains c.member)
      within).1
  -- The block keeps the keys and their distinctness up to the check.
  have frame : BlockFrame c.before c.checked :=
    (frame_operationsInput c.started).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier)
  have distinct := frame.pubkeysDistinct (carried distinctX)
  -- The key of `x` stays at its index, and the proposer index holds the same key.
  obtain ⟨w, wFound, wKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (prefixed.trans frame.pubkeysPrefix) found
  obtain ⟨u, uFound, uKey, -⟩ := c.proposer
  exact distinct.index_eq uFound wFound ((uKey.trans keyEq.symm).trans wKey.symm)

/-! ## The deposits of the keys of accepted calls -/

/-- A key of the registry after a block of a run from genesis is that of a deposit of the run. -/
private theorem CheckSite.deposited_after {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it, and a key.
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .pq)
    {key : BLSPubkey}
    -- The key is in the registry of the state after the block.
    (member : key ∈ validatorKeys site.after) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  -- The run up to the block reaches the state after it.
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ :=
    ((pre.snoc (.block site.engine site.signed site.due site.applied)).depositsWitnessed
      initialized early).keys _ member
  refine ⟨data, input.imp_right fun earlier => ?_, key, accepted⟩
  rw [same, Run.deposit_append]
  exact .inl earlier

/-- A key of the registry before a block of a run from genesis is that of a deposit of the run. -/
private theorem CheckSite.deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it, and a key.
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .pq)
    {key : BLSPubkey}
    -- The key is in the registry of the state before the block.
    (member : key ∈ validatorKeys site.before) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ := (pre.depositsWitnessed initialized early).keys _ member
  refine ⟨data, input.imp_right fun earlier => ?_, key, accepted⟩
  rw [same, Run.deposit_append]
  exact .inl (by simp only [Run.Deposit]; exact .inl earlier)

/-- A key that a read of the keys of some indices returns is a key of the registry. -/
private theorem mem_validatorKeys_of_mapM_getValidator {fork : Fork}
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {keys : Array BLSPubkey}
    (read : (indices.toArray.mapM fun index => do
        return (← liftAccessor (getValidator state index)).pubkey) = .ok keys)
    {key : BLSPubkey} (member : key ∈ keys) : key ∈ validatorKeys state := by
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray] at read
  cases listed : indices.mapM (fun index =>
      liftAccessor (getValidator state index) >>= fun validator => pure validator.pubkey) with
  | error => rw [listed] at read; cases read
  | ok list =>
    rw [listed] at read
    cases read
    -- The keys are those of the validators that the indices name.
    obtain ⟨-, rfl⟩ := mapM_getValidator_pubkey_eq_ok_iff.mp listed
    obtain ⟨index, -, found⟩ := List.mem_filterMap.mp (List.mem_toArray.mp member)
    simp only [Option.map_eq_some_iff] at found
    obtain ⟨validator, found, rfl⟩ := found
    exact List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩

/-- Each key of an accepted indexed attestation check of a run from genesis is that of a deposit. -/
theorem aggregateCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of an indexed attestation by a block of the run.
    (hcall : call ∈ aggregateCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, before, called⟩ := hcall
  obtain ⟨_, _, keysOk, -, -, -⟩ := indexedCall_eq_some_iff.mp called
  -- The key is read from the registry of the state that the check reads.
  have member := mem_validatorKeys_of_mapM_getValidator keysOk hkey
  -- The steps from the state before the block to that state keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size c.site.frame.pubkeysPrefix c.site.sameSizes.1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.deposited initialized before (keys ▸ member)

/-- The key of an accepted check of a slashed header of a run from genesis is that of a deposit. -/
theorem verifyCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of a slashed header by a block of the run.
    (hcall : call ∈ verifyCalls run) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is the key of the call.
      data.pubkey = call.1 ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, _, _, before, called⟩ := hcall
  obtain ⟨_, _, _, _, rfl⟩ := headerCall_eq_some_iff.mp called
  -- The key is the one of the proposer in the registry of the state that the check reads.
  obtain ⟨validator, found, rfl, -⟩ := c.proposer
  have member : validator.pubkey ∈ validatorKeys c.checked :=
    List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩
  -- The proposer slashings before it and the steps before the operations keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier).pubkeysPrefix
      (foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
        (fun _ _ _ ok => sameSizes_processProposerSlashing ok) c.earlier).1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.toCheckSite.deposited initialized before (keys ▸ member)

/-- From Gloas, each key of an accepted payload attestation check is that of a deposit. -/
theorem payloadAttestationCalls_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} (early : a.fork < .pq)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of a payload attestation by a block of the run.
    (hcall : call ∈ payloadAttestationCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, called⟩ := hcall
  obtain ⟨_, _, keysOk, -, -, -⟩ := indexedPayloadCall_eq_some_iff.mp called
  -- The key is read from the registry of the state that the check reads.
  have member := mem_validatorKeys_of_mapM_getValidator keysOk hkey
  -- The payload attestations keep the state, so that state is the one after the operations.
  obtain ⟨_, _, -, earlier⟩ := c.visits
  have checkedEq : c.checked = c.operations.result :=
    (foldlM_ok_rel (fun a b : BeaconState preset c.fork => b = a) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ _ _ ok => processPayloadAttestation_eq ok)
      earlier).trans c.operations.result_eq_changed.symm
  -- Those are the operations of the block, and the sync aggregate keeps the keys after them.
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, processed⟩ := processBlock_ok blockRun.processedOk
  have operated : block.operated = c.operations.result := by
    have computed := block.operatedOk
    rw [← OperationsInput.unique c.started (.of_run block.input)] at computed
    simp only [processOperations, c.gloas, ↓reduceDIte,
      processOperationsGloas_eq_result c.operations, Except.ok.injEq] at computed
    exact computed.symm
  refine c.deposited_after initialized (c.toCheckSite.fork_lt_pq early) ?_
  rw [after]
  show key ∈ validatorKeys blockRun.processed
  rw [processed]
  exact block.frame_syncAggregate.pubkeysPrefix.subset
    (by rw [operated, ← checkedEq]; exact member)

/-- The committee of an accepted sync check is the current one of a state that the run reaches.

That state is the one before the block of the check. -/
private theorem syncAggregateChecks_currentSyncCommittee {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    (hpair : pair ∈ syncAggregateChecks run) :
    ∃ (c : CheckSite run) (altair : .altair ≤ c.fork ∧ c.fork < .pq),
      Nonempty (Run config checks g ⟨c.fork, c.before⟩) ∧
        pair.1 = (c.before.currentSyncCommittee altair).value := by
  obtain ⟨c, block, -, altair, rfl⟩ := hpair
  -- The steps before the sync aggregate keep the committee of the state before the block.
  have same : block.operated.currentSyncCommittee altair = c.before.currentSyncCommittee altair :=
    (processOperations_currentSyncCommittee altair block.operatedOk).trans
      (OperationsInput.currentSyncCommittee_eq altair (.of_run block.input))
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  exact ⟨c, altair, ⟨pre⟩, by rw [same]⟩

/-- From Altair, each key of the committee of an accepted sync check is that of a deposit. -/
theorem syncAggregateChecks_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} (early : a.fork < .pq)
    {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run) {key : BLSPubkey}
    -- The committee holds `key` in some seat.
    (hkey : key ∈ pair.1.pubkeys.toList) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, altair, ⟨pre⟩, same⟩ := syncAggregateChecks_currentSyncCommittee hpair
  rw [same] at hkey
  -- On a run from genesis, each key of the current sync committee is in the registry.
  have member := (pre.syncCommittee_keys
    ⟨eth1BlockHash, eth1Timestamp, deposits, phase0, initialized⟩ altair).1 key hkey
  exact c.deposited initialized (c.fork_lt_pq early) member

/-- From Altair, the committee of an accepted sync check holds the sum of its keys. -/
theorem syncAggregateChecks_aggregatePubkeys {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run) :
    -- The keys of the committee aggregate to its aggregate key.
    aggregatePubkeys pair.1.pubkeys.toArray = .ok pair.1.aggregatePubkey := by
  obtain ⟨c, altair, ⟨pre⟩, same⟩ := syncAggregateChecks_currentSyncCommittee hpair
  rw [same]
  -- On a run from genesis, the aggregate key of the current committee is that of its keys.
  exact (pre.syncCommittee_aggregate
    ⟨eth1BlockHash, eth1Timestamp, deposits, phase0, initialized⟩ altair).1

/-- From Altair, with at most half signing, a key that a sync check reads is that of a deposit. -/
theorem syncAggregateChecks_deposited_of_le_half [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} (early : a.fork < .pq)
    {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run) {keys : Array BLSPubkey}
    -- The check reads the keys `keys` for the bits of the aggregate.
    (read : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys)
    -- At most half of the bits are set.
    (half : pair.2.syncCommitteeBits.bits.toArray.countP id ≤
      preset.SYNC_COMMITTEE_SIZE.toNat / 2)
    -- Those keys hold `key`.
    {key : BLSPubkey} (hkey : key ∈ keys) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true :=
  -- Those keys are keys of the committee.
  syncAggregateChecks_deposited initialized early hpair
    (syncParticipantPubkeys_mem_of_le_half read half hkey)

/-- From Altair, the keys that a sync check reads have the scalar sum of its signers' keys. -/
theorem syncAggregateChecks_keyScalar_sum {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {keys : Array BLSPubkey}
    -- The check reads the keys `keys`.
    (ok : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys) :
    -- Their scalars sum to the scalars of the keys of the members whose bit is set.
    (keys.toList.map Signatures.keyScalar).sum =
      ((pair.1.participantKeys pair.2.syncCommitteeBits).toList.map Signatures.keyScalar).sum :=
  -- When those sum to 0, the check may read the encoding of the point at infinity, of scalar 0.
  syncParticipantPubkeys_keyScalar_sum (syncAggregateChecks_aggregatePubkeys initialized hpair) ok

/-- From Altair, the sum of the keys that a sync check reads represents its signers' keys. -/
theorem syncAggregateChecks_represents {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {keys : Array BLSPubkey}
    -- The check reads the keys `keys`.
    (ok : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys)
    -- Those keys have a sum, the point `P`.
    {P : G1} (summed : Signatures.aggregatePubkeyPoint keys = .ok P) :
    -- `P` represents the sum of the scalars of the keys of the members whose bit is set.
    G1.Represents P
      ((pair.1.participantKeys pair.2.syncCommitteeBits).toList.map Signatures.keyScalar).sum :=
  syncParticipantPubkeys_represents (syncAggregateChecks_aggregatePubkeys initialized hpair) ok
    summed

/-- From Altair, each key of a sync aggregate call of a run from genesis is that of a deposit. -/
theorem syncAggregateCalls_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} (early : a.fork < .pq)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted sync check by a block of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, block, after, altair, called⟩ := hcall
  obtain ⟨_, _, _, -, -, -, rfl⟩ := syncAggregateCall_eq_some_iff.mp called
  -- The key is that of a member of the committee of the accepted sync check of the block.
  exact syncAggregateChecks_deposited initialized early ⟨c, block, after, altair, rfl⟩
    (SyncCommittee.mem_pubkeys_of_mem_participantKeys hkey)

/-- From Altair, the BLS sync check accepts each sync aggregate call of a run from genesis. -/
theorem syncAggregateCalls_syncAggregateVerify {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run; it may list no key.
    (hcall : call ∈ syncAggregateCalls run) :
    -- The BLS sync check accepts the call, though the block's own check may read other keys.
    syncAggregateVerify .bls call.1 call.2.1 call.2.2 = true := by
  subst bls
  obtain ⟨c, block, after, altair, called⟩ := hcall
  obtain ⟨root, domain, signingRoot, rootOk, domainOk, signingRootOk, rfl⟩ :=
    syncAggregateCall_eq_some_iff.mp called
  -- The sync aggregate step of the block accepted the keys that it reads, on the same root.
  obtain ⟨sync, -⟩ := processSyncAggregate_ok (block.syncedOk altair)
  obtain rfl : sync.root = root := Except.ok.inj (sync.rootOk.symm.trans rootOk)
  obtain rfl : sync.domain = domain := Except.ok.inj (sync.domainOk.symm.trans domainOk)
  obtain rfl : sync.signingRoot = signingRoot :=
    Except.ok.inj (sync.signingRootOk.symm.trans signingRootOk)
  -- Those keys and the keys of the signers have one sum, so the check accepts the signers too.
  exact syncAggregateVerify_signers_of_syncParticipantPubkeys
    (syncAggregateChecks_aggregatePubkeys initialized ⟨c, block, after, altair, rfl⟩)
    sync.pubkeysOk sync.verified

/-- From Altair, the BLS fast aggregate check accepts each sync aggregate call that lists a key. -/
theorem syncAggregateCalls_fastAggregateVerify {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists a key.
    (listed : call.1 ≠ #[]) :
    -- The fast aggregate check of BLS accepts its keys, its signing root and its signature.
    SignatureChecks.bls.fastAggregateVerify call.1 call.2.1 call.2.2 = true :=
  (syncAggregateVerify_of_ne_empty listed _ _).symm.trans
    (syncAggregateCalls_syncAggregateVerify bls initialized hcall)

/-- From Altair, each key of a sync aggregate call of a run signed the message of the call. -/
theorem syncAggregateCalls_signed {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {signed : BLSPubkey → ByteArray → Prop}
    -- Assume that the aggregate check accepts no forged sync aggregate call of the run.
    (sound : checks.AggregateSoundOn (· ∈ syncAggregateCalls run) signed)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists `key`, the key of a member whose bit is set.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- The key signed the message of the call, whichever keys the check of the block read.
    signed key call.2.1 :=
  -- The call lists a key, so the BLS fast aggregate check accepts it.
  sound _ _ _ hcall (bls ▸ syncAggregateCalls_fastAggregateVerify bls initialized hcall
    (Array.ne_empty_of_mem hkey)) key hkey

/-- From Altair, each block of the run has its sync aggregate call: each read of the call succeeds.

The call reads the state after the operations of the block, as the sync check does. -/
theorem syncAggregateCalls_complete {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (c : CheckSite run)
    (altair : .altair ≤ c.fork ∧ c.fork < .pq) :
    ∃ block : BlockRun config checks c.engine c.before c.signed.message, block.result = c.after ∧
      ∃ call ∈ syncAggregateCalls run, syncAggregateCall config block.operated altair
        (c.signed.message.body.syncAggregate altair) = some call := by
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, processed⟩ := processBlock_ok blockRun.processedOk
  have result : block.result = c.after := (after.trans processed).symm
  -- The sync aggregate step of the block computed the root, the domain and the signing root.
  obtain ⟨sync, -⟩ := processSyncAggregate_ok (block.syncedOk altair)
  have called : syncAggregateCall config block.operated altair
      (c.signed.message.body.syncAggregate altair) = some _ :=
    syncAggregateCall_eq_some_iff.mpr ⟨sync.root, sync.domain, sync.signingRoot, sync.rootOk,
      sync.domainOk, sync.signingRootOk, rfl⟩
  exact ⟨block, result, _, ⟨c, block, result, altair, called⟩, called⟩

/-- From Altair, the message of a block's sync aggregate call is over the block's parent root. -/
theorem CheckSite.syncAggregateCall_message {g a : ForkedBeaconState preset}
    -- A run and a block of it.
    {run : Run config checks g a} (c : CheckSite run)
    -- If the first state is past its latest header, it records the header root at the slot before.
    (first : g.state.latestBlockHeader.slot < g.state.slot → ∃ root,
      readCircular g.state.blockRoots.elements (g.state.slot - 1) = .ok root ∧
        SszType.hashTreeRoot g.state.latestBlockHeader = .ok root)
    -- The steps of the block up to the state after it.
    (block : BlockRun config checks c.engine c.before c.signed.message)
    -- The fork of the block is Altair or later, and before PQ.
    {altair : .altair ≤ c.fork ∧ c.fork < .pq}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The sync aggregate of the block gives the call `call` at the state after its operations.
    (called : syncAggregateCall config block.operated altair
      (c.signed.message.body.syncAggregate altair) = some call) :
    -- Some domain and signing root have the facts below.
    ∃ domain root,
      -- The domain is the sync committee domain of the genesis validators root of the run.
      computeDomain config DOMAIN_SYNC_COMMITTEE
        -- The state before the block reads its version, at the epoch of the slot before the block.
        (c.before.forkVersions.versionAt (computeEpochAtSlot preset (c.signed.message.slot - 1)))
        g.state.genesisValidatorsRoot = .ok domain ∧
      -- The message is the signing root of the parent root in that domain, as bytes.
      computeSigningRoot c.signed.message.parentRoot domain = .ok root ∧
      call.2.1 = bytesOfVector root := by
  obtain ⟨recorded, domain, root, rootOk, domainOk, signingRootOk, rfl⟩ :=
    syncAggregateCall_eq_some_iff.mp called
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  -- The block is at the slot of the state before it, after the slot of the latest block header.
  obtain ⟨blockRun, -⟩ := applySignedBlock_steps c.applied
  obtain ⟨atSlot, newer, parentOk⟩ := processBlock_parentRoot blockRun.processedOk
  -- So the slot of the block is at least 1, and `slot - 1` does not wrap.
  rw [atSlot] at newer
  -- So that state records the root of the header at the slot before, as the first state does.
  obtain ⟨parent, read, hashed⟩ :=
    latestBlockHeader_recorded_of_chainSteps pre.chainSteps first newer
  obtain rfl : parent = c.signed.message.parentRoot :=
    Except.ok.inj (hashed.symm.trans parentOk)
  -- The steps before the sync aggregate keep the slot, the block roots and what a domain reads.
  have input := frame_operationsInput (.of_run block.input)
  have operated := frame_processOperations block.operatedOk
  have slot : block.operated.slot = c.before.slot := operated.slot.trans input.slot
  have roots : block.operated.blockRoots = c.before.blockRoots :=
    (payloadInputs_processOperations block.operatedOk).blockRoots.trans input.blockRoots
  have before : Uint64.saturatingSub block.operated.slot 1 = c.signed.message.slot - 1 := by
    have := UInt64.lt_iff_toNat_lt.mp newer
    rw [slot, atSlot, ← UInt64.toNat_inj, Uint64.toNat_saturatingSub,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  -- So the call reads the root that the state before the block records, the parent root.
  rw [before, getBlockRootAtSlot_congr slot roots, atSlot] at rootOk
  obtain rfl : recorded = c.signed.message.parentRoot :=
    Except.ok.inj ((getBlockRootAtSlot_read rootOk).2.symm.trans read)
  simp only [getDomain, Option.getD_some, mapError_ok_iff, before,
    operated.forkVersions.trans input.forkVersions,
    (operated.genesisValidatorsRoot.trans input.genesisValidatorsRoot).trans
      c.genesisValidatorsRoot] at domainOk
  exact ⟨domain, root, domainOk, signingRootOk, rfl⟩

/-- From Altair, each key of a block's sync aggregate call signed its parent root's signing root. -/
theorem CheckSite.syncAggregateCall_signedIn {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it, and the relation `signed`, all that "signed" means in the conclusion.
    {run : Run config checks g a} (c : CheckSite run) {signed : BLSPubkey → ByteArray → Prop}
    -- Assume that the aggregate check accepts no forged sync aggregate call of the run.
    (sound : checks.AggregateSoundOn (· ∈ syncAggregateCalls run) signed)
    -- The steps of the block up to the state after it.
    (block : BlockRun config checks c.engine c.before c.signed.message)
    -- The fork of the block is Altair or later, and before PQ.
    {altair : .altair ≤ c.fork ∧ c.fork < .pq}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The sync aggregate of the block gives the call `call` at the state after its operations.
    (called : syncAggregateCall config block.operated altair
      (c.signed.message.body.syncAggregate altair) = some call)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- The key signed the parent root's signing root, in the sync committee domain of the run.
    ∃ root, SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_SYNC_COMMITTEE
      -- The state before the block reads the version, at the epoch of the slot before the block.
      (c.before.forkVersions.versionAt (computeEpochAtSlot preset (c.signed.message.slot - 1)))
      c.signed.message.parentRoot root := by
  -- The genesis state is at slot 0, so it is not after the slot of its latest header.
  have first : g.state.latestBlockHeader.slot < g.state.slot → ∃ root,
      readCircular g.state.blockRoots.elements (g.state.slot - 1) = .ok root ∧
        SszType.hashTreeRoot g.state.latestBlockHeader = .ok root := fun lt => by
    rw [(initializeBeaconStateFromEth1_checkpoints initialized).1] at lt
    exact absurd lt (UInt64.not_lt.mpr UInt64.zero_le)
  -- The block is after the slot of the latest header before it, so `slot - 1` does not wrap.
  obtain ⟨domain, root, domainOk, rootOk, message⟩ := c.syncAggregateCall_message first block called
  -- Block processing gives one result, so the steps end at the state after the block step.
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  have result : block.result = c.after :=
    (Except.ok.inj ((processBlock_eq_result block).symm.trans blockRun.processedOk)).trans
      after.symm
  -- The key signed the message of the call, which is that signing root as bytes.
  exact ⟨root, domain, domainOk, rootOk, message ▸ syncAggregateCalls_signed bls initialized sound
    ⟨c, block, result, altair, called⟩ hkey⟩

/-- From Gloas, each payload attestation of a block of the run has an accepted check and a call. -/
theorem payloadAttestationCalls_complete {g a : ForkedBeaconState preset}
    -- A run and a block of it.
    {run : Run config checks g a} (c : CheckSite run)
    -- The fork of the block is Gloas or later.
    (gloas : .glamsterdam ≤ c.fork ∧ c.fork < .pq)
    {attestation : PayloadAttestation preset}
    -- The block carries the payload attestation `attestation`.
    (member : attestation ∈ (c.signed.message.body.payloadAttestations gloas).data.toList) :
    -- The operations of the block run an accepted check on the attestation.
    ∃ check : PayloadAttestationCheck run, check.toCheckSite = c ∧
      -- The check is on `attestation`, and it reads some keys, a domain and a signing root.
      check.attestation = attestation ∧ ∃ keys domain root,
        -- The keys that the check reads, its domain and its signing root.
        (check.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
            return (← liftAccessor (getValidator check.checked index)).pubkey) = .ok keys ∧
          getDomain config check.checked DOMAIN_PTC_ATTESTER
              (some (computeEpochAtSlot preset check.indexed.data.slot)) = .ok domain ∧
          computeSigningRoot check.indexed.data domain = .ok root ∧
          -- Its call is among the payload attestation calls of the run.
          (keys, bytesOfVector root, check.indexed.signature) ∈ payloadAttestationCalls run := by
  -- The block runs its operations from the state at which they start.
  obtain ⟨blockRun, -⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, -⟩ := processBlock_ok blockRun.processedOk
  have computed := block.operatedOk
  rw [← OperationsInput.unique c.started (.of_run block.input)] at computed
  obtain ⟨operations, -⟩ := processOperations_steps_of_gloas gloas.1 computed
  -- The fold of the payload attestations runs the check of this one.
  have votes : c.signed.message.body.payloadVotes =
      (c.signed.message.body.payloadAttestations gloas).data := by
    simp only [BeaconBlockBody.payloadVotes, gloas, and_self, ↓reduceDIte]
  rw [← votes] at member
  obtain ⟨pre, post, checked, next, split, earlier, checkedOk⟩ :=
    foldlM_ok_of_mem member operations.payloadAttestedOk
  simp only [processPayloadAttestation, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at checkedOk
  obtain ⟨-, -, -, -, indexed, indexedOk, valid, validOk, -, accept, -⟩ := checkedOk
  subst accept
  let check : PayloadAttestationCheck run :=
    { c with
      gloas := gloas.1
      operations := operations
      attestation := attestation
      checked := checked
      visits := ⟨pre, post, split, earlier⟩
      indexed := indexed
      indexedOk := indexedOk
      valid := validOk }
  -- The check computed its keys, its domain and its signing root.
  obtain ⟨keys, domain, root, keysOk, domainOk, rootOk, -⟩ :=
    isValidIndexedPayloadAttestation_call validOk
  exact ⟨check, rfl, rfl, keys, domain, root, keysOk, domainOk, rootOk,
    check, indexedPayloadCall_eq_some_iff.mpr ⟨domain, root, keysOk, domainOk, rootOk, rfl⟩⟩

end EthLib.Consensus.DirectSafety
