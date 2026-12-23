module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ForkVersions
import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Includable slashings of the keys of signed direct safety

Signed direct safety finds keys that signed two conflicting attestation data.

It does not show that a state could slash them.

This module builds that slashing for a key that signed each data alone.

When the validator of the key is already slashed, that slashing fails, and so does its block.

Two aggregates that runs accepted can serve too, where their signers keep their keys.

Their slashing fails at its last check exactly when none in both is slashable.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz BlockLedger

variable {preset : Preset} {fork : Fork}

/-- The attester slashing of one validator by two signatures, one on each of two data.

Each attestation names the validator alone.

The preset must allow one attester or more, so that one index fits the list before Gloas. -/
def singleAttesterSlashing (index : ValidatorIndex) (first second : AttestationData)
    (firstSignature secondSignature : BLSSignature) (attesters : 1 ≤ maxAttesters preset fork) :
    AttesterSlashing preset fork :=
  -- An aggregate names all its signers, and its signature cannot drop one.
  --
  -- So an aggregate of one run may not verify against the registry of the other.
  --
  -- So a signature by the key alone on each data is the simplest case that suffices.
  let indices : ForkList .glamsterdam fork ValidatorIndex (maxAttesters preset fork)
      (some (maxAttesters preset fork)) :=
    .ofSszList ⟨#[index], attesters⟩
  { attestation1 := { attestingIndices := indices, data := first, signature := firstSignature }
    attestation2 := { attestingIndices := indices, data := second, signature := secondSignature } }

/-- Slashing a key by two signed conflicting data returns what slashing its validator returns. -/
theorem processAttesterSlashing_single_eq_slashValidator {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork} {genesisRoot : Root}
    {key : BLSPubkey} {first second : AttestationData} {firstFork secondFork : Fork}
    {firstDomain secondDomain : Domain} {firstRoot secondRoot : Root}
    -- The two data are a double or surround vote.
    (conflict : isSlashableAttestationData first second = true)
    -- The first domain is that of a fork version and of the genesis validators root `genesisRoot`.
    (firstDomained : computeDomain config DOMAIN_BEACON_ATTESTER (config.forkVersion firstFork)
      genesisRoot = .ok firstDomain)
    -- The first data has the signing root `firstRoot` under the first domain.
    (firstRooted : computeSigningRoot first firstDomain = .ok firstRoot)
    -- The second domain is that of a fork version and of the genesis validators root `genesisRoot`.
    (secondDomained : computeDomain config DOMAIN_BEACON_ATTESTER
      (config.forkVersion secondFork) genesisRoot = .ok secondDomain)
    -- The second data has the signing root `secondRoot` under the second domain.
    (secondRooted : computeSigningRoot second secondDomain = .ok secondRoot)
    -- Take two signatures.
    (firstSignature secondSignature : BLSSignature)
    -- The first signature is by the key alone, and it verifies on the first signing root.
    (firstVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector firstRoot) firstSignature = true)
    -- The second signature is by the key alone, and it verifies on the second signing root.
    (secondVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector secondRoot) secondSignature = true)
    -- The state has the genesis validators root of the signatures.
    (rooted : state.genesisValidatorsRoot = genesisRoot)
    -- At the first target epoch, the state reads the first fork version, as previous or current.
    (windowFirst : state.forkVersions.versionAt first.target.epoch = config.forkVersion firstFork)
    -- At the second target epoch, it reads the second fork version, as previous or current.
    (windowSecond :
      state.forkVersions.versionAt second.target.epoch = config.forkVersion secondFork)
    {index : ValidatorIndex} {validator : Validator}
    -- The state holds `validator` at `index`.
    (found : getValidator state index = .ok validator)
    -- That validator has the key.
    (keyEq : validator.pubkey = key)
    -- The validator is slashable at the epoch of the state, which no withdrawable one is.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    -- The preset allows one attester or more, so a list of one index fits.
    (attesters : 1 ≤ maxAttesters preset fork) :
    -- It returns what slashing the validator returns, so it is accepted exactly when that is.
    processAttesterSlashing config checks state
        (singleAttesterSlashing index first second firstSignature secondSignature attesters) =
      liftAccessor (slashValidator config state index) := by
  subst keyEq
  -- The state reads each fork version and the genesis root of its signature, so the same domain.
  refine processAttesterSlashing_eq_slashValidator_of_single rfl rfl conflict found slashable
    ⟨firstDomain, firstRoot, ?_, firstRooted, firstVerified⟩
    ⟨secondDomain, secondRoot, ?_, secondRooted, secondVerified⟩
  · simp [singleAttesterSlashing, getDomain, windowFirst, rooted, firstDomained, Except.mapError]
  · simp [singleAttesterSlashing, getDomain, windowSecond, rooted, secondDomained, Except.mapError]

/-- The same, at a state that a run reaches from the genesis of the signatures. -/
theorem processAttesterSlashing_single_eq_slashValidator_run {config : Config}
    {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    -- A run from `g` to `y`: as each state of the runs, `y` has the genesis validators root of `g`.
    (run : Run config checks g y)
    {key : BLSPubkey} {first second : AttestationData} {firstFork secondFork : Fork}
    {firstDomain secondDomain : Domain} {firstRoot secondRoot : Root}
    -- The two data are a double or surround vote.
    (conflict : isSlashableAttestationData first second = true)
    -- The first domain is that of a fork version and of the genesis validators root of `g`.
    (firstDomained : computeDomain config DOMAIN_BEACON_ATTESTER (config.forkVersion firstFork)
      g.state.genesisValidatorsRoot = .ok firstDomain)
    -- The first data has the signing root `firstRoot` under the first domain.
    (firstRooted : computeSigningRoot first firstDomain = .ok firstRoot)
    -- The second domain is that of a fork version and of the genesis validators root of `g`.
    (secondDomained : computeDomain config DOMAIN_BEACON_ATTESTER
      (config.forkVersion secondFork) g.state.genesisValidatorsRoot = .ok secondDomain)
    -- The second data has the signing root `secondRoot` under the second domain.
    (secondRooted : computeSigningRoot second secondDomain = .ok secondRoot)
    -- Take two signatures.
    (firstSignature secondSignature : BLSSignature)
    -- The first signature is by the key alone, and it verifies on the first signing root.
    (firstVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector firstRoot) firstSignature = true)
    -- The second signature is by the key alone, and it verifies on the second signing root.
    (secondVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector secondRoot) secondSignature = true)
    -- The state `y` reads the first fork version at the target epoch of the first data.
    (windowFirst :
      y.state.forkVersions.versionAt first.target.epoch = config.forkVersion firstFork)
    -- The state `y` reads the second fork version at the target epoch of the second data.
    (windowSecond :
      y.state.forkVersions.versionAt second.target.epoch = config.forkVersion secondFork)
    {index : ValidatorIndex} {validator : Validator}
    -- The state `y` holds a validator at `index`.
    (found : getValidator y.state index = .ok validator)
    -- That validator has the key.
    (keyEq : validator.pubkey = key)
    -- The validator is slashable at the epoch of `y`.
    (slashable : isSlashableValidator validator (getCurrentEpoch y.state) = true)
    -- The preset allows one attester or more.
    (attesters : 1 ≤ maxAttesters preset y.fork) :
    -- At `y`, the slashing of the key by the two data returns what slashing the validator returns.
    processAttesterSlashing config checks y.state
        (singleAttesterSlashing index first second firstSignature secondSignature attesters) =
      liftAccessor (slashValidator config y.state index) :=
  -- The run gives `y` the genesis validators root, so only the fork versions remain to check.
  processAttesterSlashing_single_eq_slashValidator conflict firstDomained firstRooted
    secondDomained secondRooted firstSignature secondSignature firstVerified secondVerified
    run.genesisValidatorsRoot windowFirst windowSecond found keyEq slashable attesters

/-- Two attestations valid in states of their own forks, carried to a slashing at another state. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys_atFork {config : Config}
    {checks : SignatureChecks} {fork1 fork2 post : Base.Fork} {one : BeaconState preset fork1}
    {two : BeaconState preset fork2} {state : BeaconState preset post}
    {attestation1 : IndexedAttestation preset fork1}
    {attestation2 : IndexedAttestation preset fork2}
    -- The first attestation fits the bound on the indices at the fork of the slashing state.
    (fits1 : attestation1.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The second attestation fits that bound too.
    (fits2 : attestation2.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The two data are a double or surround vote.
    (conflict : isSlashableAttestationData attestation1.data attestation2.data = true)
    -- The first attestation is valid in the state `one`, as an accepted check of a run is.
    (valid1 : isValidIndexedAttestation config checks one attestation1 = .ok true)
    -- The second attestation is valid in the state `two`.
    (valid2 : isValidIndexedAttestation config checks two attestation2 = .ok true)
    -- Each signer of the first names in the slashing state the key that it names in `one`.
    (keys1 : ∀ index ∈ attestation1.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator state index = .ok current ∧ current.pubkey = validator.pubkey)
    -- Each signer of the second names in the slashing state the key that it names in `two`.
    (keys2 : ∀ index ∈ attestation2.attestingIndices.data.toList, ∀ validator,
      getValidator two index = .ok validator →
        ∃ current, getValidator state index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The slashing state reads the version of `one` at the target epoch of the first data.
    (version1 : state.forkVersions.versionAt attestation1.data.target.epoch =
      one.forkVersions.versionAt attestation1.data.target.epoch)
    -- It reads the version of `two` at the target epoch of the second data.
    (version2 : state.forkVersions.versionAt attestation2.data.target.epoch =
      two.forkVersions.versionAt attestation2.data.target.epoch)
    -- It has the genesis validators root of `one`.
    (root1 : state.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- It has the genesis validators root of `two`.
    (root2 : state.genesisValidatorsRoot = two.genesisValidatorsRoot) :
    -- The slashing fails at its last check, with the count of the indices in both attestations.
    processAttesterSlashing config checks state
        { attestation1 := attestation1.atFork fits1, attestation2 := attestation2.atFork fits2 } =
        .error (.noneSlashed (slashingIndices
          { attestation1 := attestation1.atFork fits1
            attestation2 := attestation2.atFork fits2 }).length) ↔
      -- That holds exactly when each validator of the state at an index in both is as stated next.
      ∀ index ∈ slashingIndices
          { attestation1 := attestation1.atFork fits1, attestation2 := attestation2.atFork fits2 },
        ∀ validator, getValidator state index = .ok validator →
          -- That validator is not slashable at the epoch of the state.
          isSlashableValidator validator (getCurrentEpoch state) = false :=
  processAttesterSlashing_eq_noneSlashed_iff conflict
    (isValidIndexedAttestation_atFork_of_signerKeys fits1 valid1 keys1 version1 root1)
    (isValidIndexedAttestation_atFork_of_signerKeys fits2 valid2 keys2 version2 root2)

/-- A slashing of two attestations, each valid in its own state, at another state. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys {config : Config}
    {checks : SignatureChecks} {one two state : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- The first attestation is valid in the state `one`, as an accepted check of a run is.
    (valid1 : isValidIndexedAttestation config checks one slashing.attestation1 = .ok true)
    -- The second attestation is valid in the state `two`.
    (valid2 : isValidIndexedAttestation config checks two slashing.attestation2 = .ok true)
    -- Each signer of the first names in the slashing state the key that it names in `one`.
    (keys1 : ∀ index ∈ slashing.attestation1.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator state index = .ok current ∧ current.pubkey = validator.pubkey)
    -- Each signer of the second names in the slashing state the key that it names in `two`.
    (keys2 : ∀ index ∈ slashing.attestation2.attestingIndices.data.toList, ∀ validator,
      getValidator two index = .ok validator →
        ∃ current, getValidator state index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The slashing state reads the version of `one` at the target epoch of the first data.
    (version1 : state.forkVersions.versionAt slashing.attestation1.data.target.epoch =
      one.forkVersions.versionAt slashing.attestation1.data.target.epoch)
    -- It reads the version of `two` at the target epoch of the second data.
    (version2 : state.forkVersions.versionAt slashing.attestation2.data.target.epoch =
      two.forkVersions.versionAt slashing.attestation2.data.target.epoch)
    -- It has the genesis validators root of `one`.
    (root1 : state.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- It has the genesis validators root of `two`.
    (root2 : state.genesisValidatorsRoot = two.genesisValidatorsRoot) :
    -- The slashing fails at its last check, with the count of the indices in both attestations.
    processAttesterSlashing config checks state slashing =
        .error (.noneSlashed (slashingIndices slashing).length) ↔
      -- That holds exactly when each validator of the state at an index in both is as stated next.
      ∀ index ∈ slashingIndices slashing, ∀ validator, getValidator state index = .ok validator →
        -- That validator is not slashable at the epoch of the state.
        isSlashableValidator validator (getCurrentEpoch state) = false :=
  processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys_atFork
    slashing.attestation1.attestingIndices.size_le_limit
    slashing.attestation2.attestingIndices.size_le_limit conflict valid1 valid2 keys1 keys2 version1
    version2 root1 root2

/-! ## A slashing in a block of a key activated and not yet withdrawable -/

/-- Two attestation data that the test of slashable votes flags, each with a signing root.

Each root is in the attester domain of a version of the config.

For each data, a state on a run from `g` reads that version at the target epoch of the data. -/
structure VotePairAt (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset)
    (d1 d2 : AttestationData) (f1 f2 : Fork) (r1 r2 : Root) (z1 z2 : ForkedBeaconState preset) :
    Prop where
  /-- The two data are a double or surround vote. -/
  conflict : isSlashableAttestationData d1 d2 = true
  /-- The first root is the signing root of the first data, in its attester domain. -/
  root1 : ∃ domain, computeDomain config DOMAIN_BEACON_ATTESTER (config.forkVersion f1)
    g.state.genesisValidatorsRoot = .ok domain ∧ computeSigningRoot d1 domain = .ok r1
  /-- The second root is the signing root of the second data, in its attester domain. -/
  root2 : ∃ domain, computeDomain config DOMAIN_BEACON_ATTESTER (config.forkVersion f2)
    g.state.genesisValidatorsRoot = .ok domain ∧ computeSigningRoot d2 domain = .ok r2
  /-- A run from `g` reaches the first reference state. -/
  run1 : Nonempty (Run config checks g z1)
  /-- The first reference state reads the first version at the target epoch of the first data. -/
  read1 : z1.state.forkVersions.versionAt d1.target.epoch = config.forkVersion f1
  /-- A run from `g` reaches the second reference state. -/
  run2 : Nonempty (Run config checks g z2)
  /-- The second reference state reads the second version at the second data's target epoch. -/
  read2 : z2.state.forkVersions.versionAt d2.target.epoch = config.forkVersion f2

/-- Advancing to a slot still in the epoch of a state keeps its fork and its registry. -/
private theorem validators_advanceSlotsAcross_of_epoch {config : Config}
    {checks : SignatureChecks} :
    -- For each count of slots and states `x` and `y`.
    ∀ (count : Nat) {x y : ForkedBeaconState preset},
      -- Advancing `x` by `count` slots gives `y`.
      advanceSlotsAcross config checks count x = .ok y →
      -- The slot reached is still in the epoch of `x`.
      (x.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch x.state).toNat →
      -- The state `y` keeps the fork of `x`.
      ∃ last : BeaconState preset x.fork, y = ⟨x.fork, last⟩ ∧
        -- It keeps the registry of `x`.
        last.validators = x.state.validators
  | 0, x, y, computed, _ => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨x.state, computed.symm, rfl⟩
  | count + 1, x, y, computed, inside => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨middle, middleOk, rest⟩ := computed
    have middleSlot := advanceSlotsAcross_slot 1 (by
      simpa [advanceSlotsAcross] using middleOk : advanceSlotsAcross config checks 1 x = .ok middle)
    have xEpoch := getCurrentEpoch_toNat x.state
    have sameEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, middleSlot]
      have upper : (x.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
          (x.state.slot.toNat + (count + 1)) / preset.SLOTS_PER_EPOCH.toNat :=
        Nat.div_le_div_right (by omega)
      have lower : x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          (x.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat :=
        Nat.div_le_div_right (by omega)
      omega
    have restInside : (middle.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch middle.state).toNat := by
      rw [sameEpoch, middleSlot, show x.state.slot.toNat + 1 + count =
        x.state.slot.toNat + (count + 1) by omega]
      exact inside
    obtain ⟨cached, next, cachedOk, rfl⟩ := advanceSlotAcross_of_same_epoch middleOk sameEpoch
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    obtain ⟨last, rfl, same⟩ := validators_advanceSlotsAcross_of_epoch count rest restInside
    exact ⟨last, rfl, same⟩

/-- The registry of the second state is that of the first, aged.

Each old validator keeps its index, its activation epoch and any assigned exit epoch.

Once its exit is set, its withdrawable epoch only rises, and a set slashed flag stays set.

New validators are not activated. -/
private def Ages {fork : Fork} (a b : BeaconState preset fork) : Prop :=
  Lives a b ∧ RegistryLifecycle a b ∧ SlashedPersistence a b

private theorem Ages.trans {fork : Fork} {a b c : BeaconState preset fork} (one : Ages a b)
    (two : Ages b c) : Ages a c :=
  ⟨one.1.trans two.1 one.2.1 two.2.2, one.2.1.trans two.2.1, one.2.2.trans two.2.2⟩

private theorem Ages.of_validators {fork : Fork} {a b : BeaconState preset fork}
    (same : b.validators = a.validators) : Ages a b :=
  ⟨Lives.of_data (congrArg (·.data) same), .of_data (congrArg (·.data) same),
    .of_data (congrArg (·.data) same)⟩

/-- The steps of a block before its operations age the registry. -/
private theorem ages_operationsInput {config : Config} {checks : SignatureChecks} {fork : Fork}
    {engine : ExecutionEngine preset fork} {state input : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input) : Ages state input :=
  started.step_of Ages (fun _ => Ages.of_validators rfl) Ages.trans
    (fun _ paid => ⟨lives_processParentExecutionPayload paid,
      registryLifecycle_processParentExecutionPayload paid,
      .of_frame (frame_processParentExecutionPayload paid).toFrame⟩)
    (fun headed => Ages.of_validators (by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      rfl))
    (fun _ executed => Ages.of_validators (processBlockExecution_validators executed))
    (fun revealed => Ages.of_validators (by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      rfl))
    (fun voted => Ages.of_validators (by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest]))

/-- All proposer slashings and the first `j` attester slashings of a block age the registry. -/
private theorem ages_slashings {config : Config} {checks : SignatureChecks} {fork : Fork}
    {block : BeaconBlock preset fork} {j : Nat} {input proposed turn : BeaconState preset fork}
    (proposersOk : block.body.proposerSlashings.data.foldlM (processProposerSlashing config checks)
      input = .ok proposed)
    (attestersOk : (block.body.attesterSlashings.data.toList.take j).foldlM
      (processAttesterSlashing config checks) proposed = .ok turn) :
    Ages input turn := by
  rw [← Array.foldlM_toList] at proposersOk
  have proposedAges : Ages input proposed :=
    foldlM_ok_rel Ages (fun _ => Ages.of_validators rfl) Ages.trans (fun _ _ _ ok =>
      ⟨lives_processProposerSlashing ok, registryLifecycle_processProposerSlashing ok,
        .of_frame (frame_processProposerSlashing ok).toFrame⟩) proposersOk
  exact foldlM_ok_invariant (Ages input) (fun _ _ _ before ok => before.trans
      ⟨lives_processAttesterSlashing ok, registryLifecycle_processAttesterSlashing ok,
        .of_frame (frame_processAttesterSlashing ok).toFrame⟩)
      proposedAges attestersOk

/-- The steps of a block before its attester slashing at a position age the registry. -/
private theorem ages_slashingTurn {config : Config} {checks : SignatureChecks} {fork : Fork}
    {engine : ExecutionEngine preset fork} {state turn : BeaconState preset fork}
    {block : BeaconBlock preset fork} {j : Nat}
    (turned : SlashingTurn config checks engine state block j turn) : Ages state turn := by
  obtain ⟨input, proposed, started, proposersOk, attestersOk⟩ := turned
  exact (ages_operationsInput started).trans (ages_slashings proposersOk attestersOk)

/-- A validator activated at `x` with no exit set stays active at the epoch of `x` along a chain. -/
private theorem active_of_unexited {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to `y`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x y)
    {i : Nat} {validator : Validator}
    -- The validator is at position `i` of `x`.
    (found : x.state.validators.data[i]? = some validator)
    -- It is activated by the epoch of `x`.
    (activation : validator.activationEpoch ≤ getCurrentEpoch x.state)
    -- It has no exit set.
    (far : validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- The epoch of `x` is below the far future.
    (belowFar : getCurrentEpoch x.state < FAR_FUTURE_EPOCH) :
    -- The record at position `i` of `y` exists.
    ∃ record, y.state.validators.data[i]? = some record ∧
      -- It is active at the epoch of `x`.
      isActiveValidator record (getCurrentEpoch x.state) = true := by
  have active : isActiveValidator validator (getCurrentEpoch x.state) = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, far]
    exact ⟨activation, belowFar⟩
  have activeKept : isActiveAt y.state (getCurrentEpoch x.state) i = true := by
    rw [activeKept_of_chainSteps steps _ (getCurrentEpoch_le_activityFixedEpoch x.state)]
    exact isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩
  exact isActiveAt_eq_true_iff.mp activeKept

/-- A validator active as a block starts and unslashed at the turn of a slashing is slashable. -/
private theorem slashable_of_active {config : Config} {checks : SignatureChecks} {fork : Fork}
    {engine : ExecutionEngine preset fork} {advanced turn : BeaconState preset fork}
    {block : BeaconBlock preset fork} {j : Nat}
    -- From `advanced`, the block reaches `turn`, the state before its attester slashing at `j`.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The exits of the turn must be ordered.
    (ordered : ExitsOrdered turn)
    -- The turn is in the epoch of `advanced`.
    (epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced)
    {i : Nat} {mid : Validator}
    -- The validator `mid` is at index `i` of `advanced`.
    (midFound : advanced.validators.data[i]? = some mid)
    -- It is active at the epoch of `advanced`.
    (active : isActiveValidator mid (getCurrentEpoch advanced) = true)
    {current : Validator}
    -- The validator `current` is at index `i` of the turn.
    (currentFound : turn.validators.data[i]? = some current)
    -- It is unslashed at the turn.
    (unslashed : current.slashed = false) :
    -- It is slashable at the turn.
    isSlashableValidator current (getCurrentEpoch turn) = true := by
  obtain ⟨input, started, -, keepsKept, -⟩ := slashingTurn_kept turned
  have stepActive : ActiveStep advanced turn :=
    (activeStep_operationsInput started).trans keepsKept.2
  have activeTurn : isActiveAt turn (getCurrentEpoch advanced) i = true := by
    rw [stepActive.2 _ (getCurrentEpoch_le_activityFixedEpoch advanced)]
    exact isActiveAt_eq_true_iff.mpr ⟨mid, midFound, active⟩
  obtain ⟨current', currentFound', currentActive⟩ := isActiveAt_eq_true_iff.mp activeTurn
  rw [currentFound, Option.some.injEq] at currentFound'
  subst currentFound'
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at currentActive
  -- Its exit is no later than its withdrawable epoch.
  have exitLe := ordered current (Array.mem_of_getElem? currentFound)
  simp only [isSlashableValidator, unslashed, epochTurn, Bool.not_false, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨currentActive.1, UInt64.lt_of_lt_of_le currentActive.2 exitLe⟩

/-- A validator of `x`, activated by the epoch of `x`, is slashable at a turn in the next epoch. -/
private theorem slashable_of_nextEpoch {config : Config} {checks : SignatureChecks}
    -- A run from `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawal delay must be positive.
    (withdrawableDelay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The record at position `i` of `x` is `validator`.
    {i : Nat} {validator : Validator} (found : x.state.validators.data[i]? = some validator)
    -- Its activation epoch is at most the epoch of `x`.
    (activation : validator.activationEpoch ≤ getCurrentEpoch x.state)
    {advanced turn : BeaconState preset x.fork}
    {engine : ExecutionEngine preset x.fork} {block : BeaconBlock preset x.fork} {j : Nat}
    -- A run from `x` reaches a state `advanced` at the fork of `x`.
    (slots : Run config checks x ⟨x.fork, advanced⟩)
    -- The epoch of `advanced` is the one after the epoch of `x`.
    (next : (getCurrentEpoch advanced).toNat = (getCurrentEpoch x.state).toNat + 1)
    -- If unslashed at `x`, the record's withdrawable epoch there is after the epoch of `advanced`.
    (withdrawableNext : validator.slashed = false →
      (getCurrentEpoch advanced).toNat < validator.withdrawableEpoch.toNat)
    -- The steps of the block from `advanced` before its attester slashing at `j` reach `turn`.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- At `turn`, each validator may withdraw no earlier than it exits.
    (ordered : ExitsOrdered turn)
    -- The turn is in the epoch of `advanced`.
    (epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced)
    -- The record at position `i` of the turn is `current`.
    {current : Validator} (currentFound : turn.validators.data[i]? = some current)
    -- That record is unslashed.
    (unslashed : current.slashed = false) :
    -- That record is slashable at the epoch of the turn.
    isSlashableValidator current (getCurrentEpoch turn) = true := by
  have aged := ages_slashingTurn turned
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The record at `advanced`, which the slots keep at the same position.
  obtain ⟨mid, midFound, midLife⟩ := slots.registryLifecycle.validators i validator found
  have stays := aged.1.later i mid current midFound currentFound
  -- Unslashed at the turn, the record was unslashed at `x`, since a set flag is never cleared.
  have xUnslashed : validator.slashed = false := by
    cases flag : validator.slashed
    · rfl
    · obtain ⟨w, read, marked⟩ := (slots.slashedPersistence.trans aged.2.2) i validator found flag
      rw [currentFound, Option.some.injEq] at read
      rw [← read, unslashed] at marked
      cases marked
  -- The epoch after `x` is below the withdrawable epoch at `x`, so below the far future.
  have bound := withdrawableNext xUnslashed
  have capped := validator.withdrawableEpoch.toNat_lt
  have activationSet : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro same
    have := UInt64.le_iff_toNat_le.mp activation
    rw [same, farNat] at this
    omega
  have activationTurn : current.activationEpoch = validator.activationEpoch :=
    stays.activation.trans (midLife.activationEpoch activationSet)
  have extended := shared.append slots
  -- It remains that the epoch of the turn is below the withdrawable epoch at the turn.
  have ofLate : (getCurrentEpoch advanced).toNat < current.withdrawableEpoch.toNat →
      isSlashableValidator current (getCurrentEpoch turn) = true := fun late => by
    simp only [isSlashableValidator, unslashed, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, epochTurn, activationTurn]
    refine ⟨?_, UInt64.lt_iff_toNat_lt.mpr late⟩
    rw [UInt64.le_iff_toNat_le, next]
    have := UInt64.le_iff_toNat_le.mp activation
    omega
  by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
  · -- With no exit at `x`, the record is active at the epoch of `x`, up to `advanced`.
    obtain ⟨mid', midFound', midActive⟩ := active_of_unexited slots.chainSteps found activation
      far (by rw [UInt64.lt_iff_toNat_lt, farNat]; omega)
    rw [midFound, Option.some.injEq] at midFound'
    subst midFound'
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at midActive
    by_cases midFar : mid.exitEpoch = FAR_FUTURE_EPOCH
    · -- Still no exit at `advanced`: active at the epoch of the turn, kept inside the block.
      have midActiveNext : isActiveValidator mid (getCurrentEpoch advanced) = true := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, midFar]
        constructor
        · rw [UInt64.le_iff_toNat_le, next]
          have := UInt64.le_iff_toNat_le.mp midActive.1
          omega
        · rw [UInt64.lt_iff_toNat_lt, farNat]
          omega
      exact slashable_of_active turned ordered epochTurn midFound midActiveNext currentFound
        unslashed
    · -- An exit set by `advanced` is after the epoch of `x`, and the delay follows it.
      have delay := extended.exit_withdrawable_delay genesis i mid midFound midFar
      have rises := (stays.withdrawable midFar).1
      have exitAfter := UInt64.lt_iff_toNat_lt.mp midActive.2
      rw [UInt64.le_iff_toNat_le] at rises
      exact ofLate (by omega)
  · -- An exit set at `x` is kept, and its withdrawable epoch is the delay after it.
    have exact := shared.withdrawable_eq_exit_delay genesis i validator found xUnslashed
    have midExit := midLife.exitEpoch far
    have midFar : mid.exitEpoch ≠ FAR_FUTURE_EPOCH := by rw [midExit]; exact far
    have delay := extended.exit_withdrawable_delay genesis i mid midFound midFar
    have rises := (stays.withdrawable midFar).1
    rw [UInt64.le_iff_toNat_le] at rises
    rw [midExit] at delay
    rcases exact with ⟨unset, -⟩ | equal
    · exact absurd unset far
    · exact ofLate (by omega)

/-- At its slashing turn, a validator of `x` keeps its key, and is slashed or the slashing works. -/
private theorem attesterSlashing_accepted_of_lifetime {config : Config} {checks : SignatureChecks}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- A run from `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : step.Covers preset limits start budget epochs)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The quotient of the first penalty is not zero at the fork of `x`.
    (penalty : (parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0)
    -- The state `x` keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks x.state)
    -- The epoch of `x` is at most the first epoch of the chain plus the epochs.
    (within : (getCurrentEpoch x.state).toNat ≤ startEpoch + epochs)
    -- The record at position `i` of `x` is `validator`.
    {i : Nat} {validator : Validator} (found : x.state.validators.data[i]? = some validator)
    -- Its activation epoch is at most the epoch of `x`.
    (lifetime : validator.activationEpoch ≤ getCurrentEpoch x.state ∧
      -- The epoch of `x` is before its withdrawable epoch.
      getCurrentEpoch x.state < validator.withdrawableEpoch)
    {d1 d2 : AttestationData} {f1 f2 : Fork} {r1 r2 : Root} {z1 z2 : ForkedBeaconState preset}
    -- The data conflict, with signing roots `r1`, `r2` under versions read at `z1`, `z2`.
    (pair : VotePairAt config checks g d1 d2 f1 f2 r1 r2 z1 z2)
    -- The first reference state is at the fork of `x`.
    (sameFork1 : z1.fork = x.fork)
    -- The second reference state is at the fork of `x`.
    (sameFork2 : z2.fork = x.fork)
    -- Take two signatures.
    (s1 s2 : BLSSignature)
    -- The first signature is by the key of the validator alone, and it verifies on `r1`.
    (verified1 : checks.fastAggregateVerify #[validator.pubkey] (bytesOfVector r1) s1 = true)
    -- The second signature is by the key of the validator alone, and it verifies on `r2`.
    (verified2 : checks.fastAggregateVerify #[validator.pubkey] (bytesOfVector r2) s2 = true)
    -- The preset allows one attester or more at the fork of `x`.
    (attesters : 1 ≤ maxAttesters preset x.fork)
    -- The block is at the fork of `x`.
    {engine : ExecutionEngine preset x.fork} {block : BeaconBlock preset x.fork}
    {advanced turn : BeaconState preset x.fork} {j : Nat}
    -- The slots from `x` up to the slot of the block reach `advanced`, at the fork of `x`.
    (advancedOk : advanceSlotsAcross config checks (block.slot.toNat - x.state.slot.toNat) x =
      .ok ⟨x.fork, advanced⟩)
    -- The slot of the block is after the slot of `x`.
    (later : x.state.slot.toNat < block.slot.toNat)
    -- The block is in the epoch of `x` or in the next epoch.
    (nextAtMost : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch x.state).toNat + 1)
    -- In the next epoch, the theorem takes three assumptions.
    (crossing : (getCurrentEpoch x.state).toNat < block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      -- The block's epoch is at most the first epoch of the chain plus its number of epochs.
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
      -- Signers of the previous epoch of `x` hold at most the active balance of the epoch of `x`.
      SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
      -- If the validator is unslashed at `x`, the block's epoch is before its withdrawable epoch.
      (validator.slashed = false →
        block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < validator.withdrawableEpoch.toNat))
    -- The steps before the slashing in its body succeed, and reach a state.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The block is within the limits.
    (bounded : BlockBounded limits block.body)
    -- Its body contains the slashing of the validator by those votes, at a position.
    (atJ : block.body.attesterSlashings.data.toList[j]? =
      some (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters)) :
    -- At the turn, position `i` holds a record `later`.
    ∃ later, turn.validators.data[i]? = some later ∧
      -- That record has the key of the validator.
      later.pubkey = validator.pubkey ∧
      -- Either that record is already slashed.
      (later.slashed = true ∨
        -- Or the slashing of the validator by the two votes succeeds at the turn.
        ∃ after, processAttesterSlashing config checks turn
          (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters) = .ok after) := by
  -- The registry of `x` is within its limit, so the position is the index.
  have registry : x.state.RegistryWithinLimit :=
    (RunBounded.size_le holds.bounded).trans (holds.run conditions within).load.1
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have numeric := toNat_toUInt64_of_lt registry inside
  -- The slots stay in the epoch of `x` or reach the next one.
  obtain ⟨slots⟩ := run_of_advanceSlotsAcross _ advancedOk
  have slotsSteps := slots.chainSteps
  have advancedSlot : advanced.slot.toNat = block.slot.toNat := by
    have := advanceSlotsAcross_slot _ advancedOk
    dsimp only at this
    omega
  have advancedEpoch : (getCurrentEpoch advanced).toNat =
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat, advancedSlot]
  have xEpoch := getCurrentEpoch_toNat x.state
  have notBefore : (getCurrentEpoch x.state).toNat ≤
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [xEpoch]
    exact Nat.div_le_div_right later.le
  -- The steps before the slashing keep the frame and activity.
  obtain ⟨input, started, frameKept, keepsKept, -⟩ := slashingTurn_kept turned
  have frameTurn := (frame_operationsInput started).toFrame.trans frameKept
  have ordered : ExitsOrdered turn := frameTurn.exitsOrdered
    ((advanceSlotsAcross_invariant holds.invariant advancedOk).1.exitsOrdered)
  -- The validator keeps its key at the turn.
  have prefixTurn : validatorKeys x.state <+: validatorKeys turn :=
    ((validatorKeys_prefix_and_distinct_of_chainSteps slotsSteps).1.trans
      frameTurn.pubkeysPrefix)
  obtain ⟨current, currentFound, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix prefixTurn found
  -- The epoch of the turn is the epoch of the block.
  have epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [frameTurn.slot]
  -- The block's epoch, the signers at the epoch ends, and slashability at the turn.
  obtain ⟨blockWithin, signers, slashableTurn⟩ : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + epochs ∧
      SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
      (current.slashed = false → isSlashableValidator current (getCurrentEpoch turn) = true) := by
    by_cases sameEpoch : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch x.state).toNat
    · have epochAdvanced : getCurrentEpoch advanced = getCurrentEpoch x.state :=
        UInt64.toNat_inj.mp (advancedEpoch.trans sameEpoch)
      refine ⟨by omega, ?_, ?_⟩
      · -- In the same epoch, no slot before the block ends an epoch: the condition holds.
        intro steps below reached reachedOk ends
        have reachedSlot := advanceSlotsAcross_slot _ reachedOk
        exfalso
        have boundary : (reached.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
            reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 :=
          Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero ends)
        have upper : (reached.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
            block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
          Nat.div_le_div_right (by omega)
        have lower : x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
            reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
          Nat.div_le_div_right (by omega)
        omega
      · intro unslashed
        by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
        · -- With no exit yet at `x`, it is active at the epoch of `x`, up to `advanced`.
          have below := getCurrentEpoch_succ_lt_farFuture conditions.run.roots.twoSlots x.state
          obtain ⟨mid, midFound, midActive⟩ := active_of_unexited slotsSteps found lifetime.1 far
            (by rw [UInt64.lt_iff_toNat_lt]; omega)
          exact slashable_of_active turned ordered epochTurn midFound
            (epochAdvanced ▸ midActive) currentFound unslashed
        · -- With an exit set, it keeps its activation, and its withdrawable epoch only rises.
          rw [epochTurn, epochAdvanced]
          obtain ⟨last, same, sameValidators⟩ :=
            validators_advanceSlotsAcross_of_epoch _ advancedOk
              (by rw [Nat.add_sub_cancel' (Nat.le_of_lt later)]; exact sameEpoch)
          obtain rfl : advanced = last := eq_of_heq (ForkedBeaconState.mk.inj same).2
          have aged := ages_slashingTurn turned
          have stays := aged.1.later i validator current (by rw [sameValidators]; exact found)
            currentFound
          simp only [isSlashableValidator, unslashed, stays.activation, Bool.not_false,
            Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨lifetime.1, UInt64.lt_of_lt_of_le lifetime.2 (stays.withdrawable far).1⟩
    · -- In the next epoch, the premise for that case gives the three requirements.
      have crossed : (getCurrentEpoch x.state).toNat <
          block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by omega
      -- No chain fact gives the signers condition: signers may be inactive in the epoch of `x`.
      obtain ⟨blockWithin, signers, withdrawableNext⟩ := crossing crossed
      refine ⟨blockWithin, signers, fun unslashed => slashable_of_nextEpoch shared genesis
        withdrawable found lifetime.1 slots (by omega)
        (fun flag => advancedEpoch ▸ withdrawableNext flag) turned ordered epochTurn
        currentFound unslashed⟩
  refine ⟨current, currentFound, currentKey, ?_⟩
  cases slashedFlag : current.slashed
  · right
    have slashable := slashableTurn slashedFlag
    -- The versions and the genesis root of the turn are those of the signatures.
    obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
    obtain ⟨run1⟩ := pair.run1
    obtain ⟨run2⟩ := pair.run2
    have toAdvanced := shared.chainSteps.trans slotsSteps
    have versions1 := forkVersions_eq_of_fork initialized run1.chainSteps toAdvanced sameFork1
    have versions2 := forkVersions_eq_of_fork initialized run2.chainSteps toAdvanced sameFork2
    have rooted : turn.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
      frameTurn.genesisValidatorsRoot.trans
        ((genesisValidatorsRoot_chainSteps slotsSteps).trans shared.genesisValidatorsRoot)
    obtain ⟨domain1, domained1, rooted1⟩ := pair.root1
    obtain ⟨domain2, domained2, rooted2⟩ := pair.root2
    have window1 : turn.forkVersions.versionAt d1.target.epoch = config.forkVersion f1 := by
      rw [frameTurn.forkVersions]
      exact versions1 ▸ pair.read1
    have window2 : turn.forkVersions.versionAt d2.target.epoch = config.forkVersion f2 := by
      rw [frameTurn.forkVersions]
      exact versions2 ▸ pair.read2
    have currentRead : getValidator turn i.toUInt64 = .ok current :=
      getValidator_eq_ok_iff.mpr (by rwa [numeric])
    have accepted := processAttesterSlashing_single_eq_slashValidator pair.conflict domained1
      rooted1 domained2 rooted2 s1 s2 verified1 verified2 rooted window1 window2 currentRead
      currentKey slashable attesters
    -- Slashing the validator succeeds there.
    have insideTurn : i.toUInt64.toNat < turn.validators.data.size := by
      rw [numeric]
      exact (Array.getElem?_eq_some_iff.mp currentFound).1
    obtain ⟨after, slashed⟩ := slashValidator_total_of_block conditions fits covers withdrawable
      activationIncrement holds penalty advancedOk later turned bounded blockWithin signers atJ
      (by rfl) insideTurn
    refine ⟨after, ?_⟩
    rw [accepted, slashed]
    rfl
  · exact .inl rfl

/-- A successful slashing of one validator leaves that validator slashed, with its key. -/
private theorem processAttesterSlashing_single_slashed {config : Config}
    {checks : SignatureChecks} {turn after : BeaconState preset fork}
    {index : ValidatorIndex} {later : Validator}
    {d1 d2 : AttestationData} {s1 s2 : BLSSignature}
    -- The preset allows one attester or more.
    {attesters : 1 ≤ maxAttesters preset fork}
    -- The validator `later` is at `index` of `turn`.
    (found : getValidator turn index = .ok later)
    -- The slashing of that validator alone, by two data, succeeds from `turn` to `after`.
    (accepted : processAttesterSlashing config checks turn
      (singleAttesterSlashing index d1 d2 s1 s2 attesters) = .ok after) :
    -- A validator is at `index` of `after`.
    ∃ slashed, getValidator after index = .ok slashed ∧
      -- It keeps the key of `later`.
      slashed.pubkey = later.pubkey ∧
      -- It is slashed.
      slashed.slashed = true := by
  -- Both lists of the slashing are `[index]`, so the slashed validator is the one at `index`.
  obtain ⟨named, member, -, flag⟩ := processAttesterSlashing_slashed accepted
  obtain rfl : named = index := by simpa [singleAttesterSlashing] using member
  -- The operation keeps the keys of the registry as a prefix, so that validator keeps its key.
  obtain ⟨current, currentFound, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix
      (frame_processAttesterSlashing accepted).pubkeysPrefix (getValidator_eq_ok_iff.mp found)
  have read : getValidator after named = .ok current := getValidator_eq_ok_iff.mpr currentFound
  exact ⟨current, read, currentKey, by simpa [slashedFlag, read, Except.map] using flag⟩

/-- A block can slash a key of a validator of `x` that is activated and not withdrawable there. -/
theorem processAttesterSlashing_single_slashed_or_accepted_at {config : Config}
    {checks : SignatureChecks}
    -- The slashings vector has a nonzero length.
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- A run from `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits.
    (covers : step.Covers preset limits start budget epochs)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The quotient of the first penalty is not zero at the fork of `x`.
    (penalty : (parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0)
    -- The facts of a chain hold at `x`, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks x.state)
    -- The epoch of `x` is at most the first epoch of the chain plus the epochs.
    (within : (getCurrentEpoch x.state).toNat ≤ startEpoch + epochs)
    {key : BLSPubkey}
    -- A record `v` is at position `i` of `x`; it may have exited, and may already be slashed.
    (lifetime : ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧
      -- That record has the key.
      v.pubkey = key ∧
      -- Its activation epoch is at most the epoch of `x`.
      v.activationEpoch ≤ getCurrentEpoch x.state ∧
      -- The epoch of `x` is before its withdrawable epoch.
      getCurrentEpoch x.state < v.withdrawableEpoch)
    {d1 d2 : AttestationData} {f1 f2 : Fork} {r1 r2 : Root} {z1 z2 : ForkedBeaconState preset}
    -- The data conflict, with roots read at assumed states `z1`, `z2`, not facts of the run.
    (pair : VotePairAt config checks g d1 d2 f1 f2 r1 r2 z1 z2)
    -- The first vote is read at the fork of `x`, though the next fork also reads earlier targets.
    (sameFork1 : z1.fork = x.fork)
    -- The second vote is read at the fork of `x` too.
    (sameFork2 : z2.fork = x.fork)
    -- Take two signatures, which are assumptions, not facts of the run.
    (s1 s2 : BLSSignature)
    -- The first signature is by the key alone, and it verifies on the first signing root.
    (verified1 : checks.fastAggregateVerify #[key] (bytesOfVector r1) s1 = true)
    -- The second signature is by the key alone, and it verifies on the second signing root.
    (verified2 : checks.fastAggregateVerify #[key] (bytesOfVector r2) s2 = true)
    -- An attester slashing of one validator fits at the fork of `x`.
    (attesters : 1 ≤ maxAttesters preset x.fork) :
    -- The validator at `index` of `x` is chosen before the block.
    ∃ index validator, (getValidator x.state index = .ok validator ∧
      -- That validator has the key.
      validator.pubkey = key) ∧
      -- Take any block within the limits, applied at `x` at a later slot, at the fork of `x`.
      ∀ {engine : ExecutionEngine preset x.fork} {block : BeaconBlock preset x.fork}
        {advanced turn : BeaconState preset x.fork} {j : Nat},
        -- The slots from `x` up to the slot of the block reach `advanced`.
        advanceSlotsAcross config checks (block.slot.toNat - x.state.slot.toNat) x =
          .ok ⟨x.fork, advanced⟩ →
        -- The slot of the block is after the slot of `x`.
        x.state.slot.toNat < block.slot.toNat →
        -- The block is in the epoch of `x` or the next; a later block is not covered.
        block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ (getCurrentEpoch x.state).toNat + 1 →
        -- In the next epoch, the slots cross one epoch end, and three assumptions apply.
        ((getCurrentEpoch x.state).toNat < block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
          -- The block's epoch is at most the first epoch of the chain plus its number of epochs.
          block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
          -- No chain fact gives this: previous-epoch signers stay within the active balance of `x`.
          SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
          -- If unslashed at `x`, the validator's withdrawable epoch there is after the block's.
          (validator.slashed = false →
            block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < validator.withdrawableEpoch.toNat)) →
        -- The steps before its operations and its slashings before `j` succeed, count checks aside.
        SlashingTurn config checks engine advanced block j turn →
        -- The block is within the limits.
        BlockBounded limits block.body →
        -- Its body contains the slashing of that validator by those votes, at a position.
        block.body.attesterSlashings.data.toList[j]? =
          some (singleAttesterSlashing index d1 d2 s1 s2 attesters) →
        -- At the state those steps reach, not after the block, a record `later` is at `index`.
        ∃ later, getValidator turn index = .ok later ∧
          -- That record still has the key.
          later.pubkey = key ∧
          -- Either the validator is already slashed there.
          ((later.slashed = true ∧
              -- Then the slashing fails there.
              (∀ after, processAttesterSlashing config checks turn
                (singleAttesterSlashing index d1 d2 s1 s2 attesters) ≠ .ok after) ∧
              -- The block fails too.
              ∀ after, processBlock config checks engine advanced block ≠ .ok after) ∨
            -- Or the slashing succeeds there.
            ∃ after slashed, processAttesterSlashing config checks turn
            (singleAttesterSlashing index d1 d2 s1 s2 attesters) = .ok after ∧
              -- Right after that operation, a record `slashed` is at `index`.
              getValidator after index = .ok slashed ∧
                -- That record still has the key.
                slashed.pubkey = key ∧
                -- That record is slashed.
                slashed.slashed = true) := by
  -- The key names a validator of `x`, activated and not yet withdrawable at its epoch.
  have registry : x.state.RegistryWithinLimit :=
    (RunBounded.size_le holds.bounded).trans (holds.run conditions within).load.1
  obtain ⟨i, validator, found, keyEq, activation, withdrawal⟩ := lifetime
  have numeric := toNat_toUInt64_of_lt registry (Array.getElem?_eq_some_iff.mp found).1
  subst keyEq
  refine ⟨i.toUInt64, validator, ⟨getValidator_eq_ok_iff.mpr (by rwa [numeric]), rfl⟩, ?_⟩
  intro engine block advanced turn j advancedOk later nextAtMost crossing turned bounded atJ
  obtain ⟨current, currentFound, currentKey, outcome⟩ := attesterSlashing_accepted_of_lifetime
    shared genesis conditions fits covers withdrawable activationIncrement penalty holds within
    found ⟨activation, withdrawal⟩ pair sameFork1 sameFork2 s1 s2 verified1 verified2 attesters
    advancedOk later nextAtMost crossing turned bounded atJ
  have found : getValidator turn i.toUInt64 = .ok current :=
    getValidator_eq_ok_iff.mpr (by rwa [numeric])
  -- After a successful slashing, the validator at that index is slashed and keeps the key.
  refine ⟨current, found, currentKey, outcome.imp (fun already => ?_) fun ⟨after, accepted⟩ => ?_⟩
  · -- An accepted slashing needs a slashable validator in both lists, and the one there is slashed.
    have rejected : ∀ after, processAttesterSlashing config checks turn
        (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters) ≠ .ok after := by
      intro after accepted
      obtain ⟨named, member, validator, read, slashable⟩ :=
        processAttesterSlashing_slashable_of_ok accepted
      rw [slashingIndices, mem_sortedSet, List.mem_filter] at member
      obtain rfl : named = i.toUInt64 := by simpa [singleAttesterSlashing] using member.1
      obtain rfl := Except.ok.inj (read.symm.trans found)
      simp [isSlashableValidator, already] at slashable
    exact ⟨already, rejected, processBlock_ne_ok_of_processAttesterSlashing turned atJ rejected⟩
  obtain ⟨slashed, read, slashedKey, flag⟩ := processAttesterSlashing_single_slashed found accepted
  exact ⟨after, slashed, accepted, read, slashedKey.trans currentKey, flag⟩

private def ForkEntry (config : Config) (fork : Fork) (versions : ForkVersions) : Prop :=
  (fork < .altair ∧
      versions =
        { previousVersion := config.GENESIS_FORK_VERSION
          currentVersion := config.GENESIS_FORK_VERSION
          epoch := GENESIS_EPOCH }) ∨
    ∃ previous epoch, config.nextConsensusFork previous = some (fork, epoch) ∧
      versions =
        { previousVersion := config.forkVersion previous
          currentVersion := config.forkVersion fork
          epoch }

private theorem nextConsensusFork_unique {config : Config} {previous other fork : Fork}
    {epoch later : Epoch}
    (one : config.nextConsensusFork previous = some (fork, epoch))
    (two : config.nextConsensusFork other = some (fork, later)) :
    previous = other ∧ epoch = later := by
  cases previous <;>
    simp only [Config.nextConsensusFork, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at one <;>
    obtain ⟨rfl, rfl⟩ := one <;>
    cases other <;> simp_all [Config.nextConsensusFork]

private theorem altair_le_of_nextConsensusFork {config : Config} {previous fork : Fork}
    {epoch : Epoch}
    (next : config.nextConsensusFork previous = some (fork, epoch)) : .altair ≤ fork := by
  cases previous <;>
    simp only [Config.nextConsensusFork, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at next <;>
    obtain ⟨rfl, -⟩ := next <;> decide

private theorem forkEntry_upgrade {config : Config} {checks : SignatureChecks}
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (due : upgradeDue config pre = true)
    (holds : ForkEntry config pre.fork pre.state.forkVersions) :
    ForkEntry config post.val.fork post.val.state.forkVersions := by
  have versions := upgradeNext_forkVersions computed
  have fork := upgradeNext_fork computed
  have next : config.nextConsensusFork pre.fork = some
    (post.val.fork, getCurrentEpoch pre.state) := by
    cases found : config.nextConsensusFork pre.fork with
    | none => simp [found] at fork
    | some entry =>
      obtain ⟨nextConsensusFork, epoch⟩ := entry
      rw [found] at fork
      simp only [Option.map_some, Option.some.injEq] at fork
      simp only [upgradeDue, found, Bool.and_eq_true, Option.any_some, beq_iff_eq] at due
      simp [fork, getCurrentEpoch, due.2]
  refine .inr ⟨pre.fork, getCurrentEpoch pre.state, next, ?_⟩
  rw [versions]
  rcases holds with ⟨early, same⟩ | ⟨previous, epoch, -, same⟩
  · rw [same, forkVersion_of_lt_altair early]
  · rw [same]

private theorem forkEntry_of_genesis_chainSteps {config : Config} {checks : SignatureChecks}
    -- Any state reached from genesis records its fork entry.
    {fork0 : Fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {genesisState : BeaconState preset fork0}
    -- The required precondition holds.
    {last : ForkedBeaconState preset} {phase0 : fork0 = .phase0}
    -- The genesis state comes from Eth1 initialization.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesisState)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesisState⟩ last) :
    -- The state records its fork entry.
    ForkEntry config last.fork last.state.forkVersions :=
  chainSteps_forkVersions (property := ForkEntry config)
    (fun computed due holds => forkEntry_upgrade computed due holds) steps
    (.inl ⟨lt_altair_of_phase0 phase0, initializeBeaconStateFromEth1_forkVersions initialized⟩)

private theorem versionAt_eq_of_compat {config : Config} {checks : SignatureChecks}
    -- A compatible vote target keeps its fork version across one upgrade.
    {fork0 : Fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {genesisState : BeaconState preset fork0}
    -- The required precondition holds.
    {z a : ForkedBeaconState preset} {phase0 : fork0 = .phase0} {targetEpoch : Epoch}
    -- The genesis state comes from Eth1 initialization.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesisState)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesisState⟩ z)
    (toA : Relation.ReflTransGen (ChainStep config checks) ⟨fork0, genesisState⟩ a)
    -- The vote target is compatible with the block fork.
    (compat : z.fork = a.fork ∨
      ∃ upgradeEpoch, config.nextConsensusFork z.fork = some (a.fork, upgradeEpoch) ∧
        targetEpoch < upgradeEpoch ∧ z.state.forkVersions.epoch ≤ targetEpoch) :
    -- Both states agree on the fork version at the target epoch.
    a.state.forkVersions.versionAt targetEpoch = z.state.forkVersions.versionAt targetEpoch := by
  rcases compat with sameFork | ⟨upgradeEpoch, nextFork, beforeUpgrade, afterZFork⟩
  · rw [forkVersions_eq_of_fork initialized toA toZ sameFork.symm]
  · have entryA := forkEntry_of_genesis_chainSteps initialized toA
    have entryZ := forkEntry_of_genesis_chainSteps initialized toZ
    have aAltair := altair_le_of_nextConsensusFork nextFork
    rcases entryA with ⟨earlyA, _⟩ | ⟨prev, ep, nextA, versionsA⟩
    · exact absurd aAltair (Nat.not_le_of_lt earlyA)
    · obtain ⟨rfl, rfl⟩ := nextConsensusFork_unique nextA nextFork
      have aRead : a.state.forkVersions.versionAt targetEpoch = config.forkVersion z.fork := by
        simp [ForkVersions.versionAt, versionsA, beforeUpgrade]
      rw [aRead]
      rcases entryZ with ⟨earlyZ, versionsZ⟩ | ⟨_, _, _, versionsZ⟩
      · rw [forkVersion_of_lt_altair earlyZ]
        simp [ForkVersions.versionAt, versionsZ]
      · have notLt : ¬targetEpoch < z.state.forkVersions.epoch := UInt64.not_lt.mpr afterZFork
        rw [versionsZ] at notLt
        simp [ForkVersions.versionAt, notLt, versionsZ]

private theorem sortedSet_singleton (index : ValidatorIndex) : sortedSet [index] = [index] := by
  simp [sortedSet, keepNew]

private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    -- A single-signer indexed attestation passes validation when its signature verifies.
    {fork : Fork} {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator}
    -- The attestation names only the single validator.
    (single : attestation.attestingIndices.data.toList = [index])
    -- The validator is present at `index`.
    (found : getValidator state index = .ok validator)
    (signs : SignsAttestationAt config checks state validator.pubkey attestation.data
      (attestation.signature)) :
    -- The single-validator indexed attestation validates.
    isValidIndexedAttestation config checks state attestation = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signs
  have passes : ¬ ([index] = [] ∨ [index] ≠ sortedSet [index]) := by
    rw [sortedSet_singleton]
    rintro (empty | unsorted)
    · exact List.cons_ne_nil _ _ empty
    · exact unsorted rfl
  simp only [isValidIndexedAttestation, single]
  rw [ite_eq_right passes]
  simp [Array.mapM_eq_mapM_toList, found, domained, rooted, verifies, liftAccessor,
    liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure, List.mapM_cons, Functor.map,
    Except.map]

private theorem processAttesterSlashing_single_eq_noneSlashed {config : Config}
    -- When the lone validator is already slashed, the slashing fails with `noneSlashed 1`.
    {checks : SignatureChecks} {fork : Fork} {state : BeaconState preset fork}
    {genesisRoot : Root}
    {key : BLSPubkey} {first second : AttestationData} {firstFork secondFork : Fork}
    {firstDomain secondDomain : Domain} {firstRoot secondRoot : Root}
    -- The two attestation data conflict.
    (conflict : isSlashableAttestationData first second = true)
    -- The first domain computes successfully.
    (firstDomained : computeDomain config DOMAIN_BEACON_ATTESTER (config.forkVersion firstFork)
      genesisRoot = .ok firstDomain)
    -- The first signing root computes successfully.
    (firstRooted : computeSigningRoot first firstDomain = .ok firstRoot)
    -- The second domain computes successfully.
    (secondDomained : computeDomain config DOMAIN_BEACON_ATTESTER
      (config.forkVersion secondFork) genesisRoot = .ok secondDomain)
    -- The second signing root computes successfully.
    (secondRooted : computeSigningRoot second secondDomain = .ok secondRoot)
    (firstSignature secondSignature : BLSSignature)
    -- The first signature verifies for the key.
    (firstVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector firstRoot) firstSignature = true)
    -- The second signature verifies for the key.
    (secondVerified :
      checks.fastAggregateVerify #[key] (bytesOfVector secondRoot) secondSignature = true)
    -- The state shares the genesis validators root.
    (rooted : state.genesisValidatorsRoot = genesisRoot)
    -- The first vote target uses the first fork version.
    (windowFirst : state.forkVersions.versionAt first.target.epoch = config.forkVersion firstFork)
    -- The second vote target uses the second fork version.
    (windowSecond :
      state.forkVersions.versionAt second.target.epoch = config.forkVersion secondFork)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator is present at `index`.
    (found : getValidator state index = .ok validator)
    -- The validator holds the given public key.
    (keyEq : validator.pubkey = key)
    -- The validator is already slashed.
    (already : validator.slashed = true)
    -- At least one attester fits in an attestation.
    (attesters : 1 ≤ maxAttesters preset fork) :
    -- The attester slashing fails with `noneSlashed 1`.
    processAttesterSlashing config checks state
        (singleAttesterSlashing index first second firstSignature secondSignature attesters) =
        .error (.noneSlashed 1) := by
  subst keyEq
  let slashing := singleAttesterSlashing index first second firstSignature secondSignature attesters
  have valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true :=
    isValidIndexedAttestation_single rfl found
      ⟨firstDomain, firstRoot, by
        simp [slashing, singleAttesterSlashing, getDomain, windowFirst, rooted, firstDomained,
          Except.mapError],
        firstRooted, firstVerified⟩
  have valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true :=
    isValidIndexedAttestation_single rfl found
      ⟨secondDomain, secondRoot, by
        simp [slashing, singleAttesterSlashing, getDomain, windowSecond, rooted, secondDomained,
          Except.mapError],
        secondRooted, secondVerified⟩
  have indices : slashingIndices slashing = [index] := by
    simp [slashingIndices, slashing, singleAttesterSlashing, sortedSet_singleton]
  have noneSlashable : ∀ idx ∈ slashingIndices slashing, ∀ v,
      getValidator state idx = .ok v → isSlashableValidator v (getCurrentEpoch state) = false := by
    intro idx member v read
    rw [indices, List.mem_singleton] at member
    subst member
    obtain rfl := Except.ok.inj (read.symm.trans found)
    simp [isSlashableValidator, already]
  have res := (processAttesterSlashing_eq_noneSlashed_iff conflict valid1 valid2).mpr noneSlashable
  simpa [indices] using res

private theorem slashable_of_multiEpoch {config : Config} {checks : SignatureChecks}
    -- An unslashed validator stays slashable across multiple epochs within its withdrawable bound.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis config checks g)
    -- Each epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The required precondition holds.
    {i : Nat} {validator : Validator} (found : x.state.validators.data[i]? = some validator)
    -- Hypothesis `activation` holds.
    (activation : validator.activationEpoch ≤ getCurrentEpoch x.state)
    {advFork : Fork}
    {advanced turn : BeaconState preset advFork}
    {engine : ExecutionEngine preset advFork} {block : BeaconBlock preset advFork} {j : Nat}
    (slots : Run config checks x ⟨advFork, advanced⟩)
    -- Hypothesis `notBefore` holds.
    (notBefore : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch advanced).toNat)
    -- Hypothesis `withdrawableBound` holds.
    (withdrawableBound : validator.slashed = false →
      (getCurrentEpoch advanced).toNat < validator.withdrawableEpoch.toNat ∧
      (validator.exitEpoch = FAR_FUTURE_EPOCH →
        (getCurrentEpoch advanced).toNat ≤
          (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    (turned : SlashingTurn config checks engine advanced block j turn)
    (ordered : ExitsOrdered turn)
    -- The turn state stays at the advanced epoch.
    (epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced)
    -- The required precondition holds.
    {current : Validator} (currentFound : turn.validators.data[i]? = some current)
    -- The validator is not yet slashed at the turn.
    (unslashed : current.slashed = false) :
    -- The validator is slashable at the slashing turn.
    isSlashableValidator current (getCurrentEpoch turn) = true := by
  have aged := ages_slashingTurn turned
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  obtain ⟨mid, midFound, midLife⟩ :=
    slots.registryLifecycle.validators i validator found
  have stays := aged.1.later i mid current midFound currentFound
  have xUnslashed : validator.slashed = false := by
    cases flag : validator.slashed
    · rfl
    · obtain ⟨w, read, marked⟩ := (slots.slashedPersistence.trans aged.2.2) i validator found flag
      rw [currentFound, Option.some.injEq] at read
      rw [← read, unslashed] at marked
      cases marked
  obtain ⟨ltWithdrawable, unexitedWindow⟩ := withdrawableBound xUnslashed
  have xEpochLtFar := getCurrentEpoch_succ_lt_farFuture twoSlots x.state
  have advEpochLtFar := getCurrentEpoch_succ_lt_farFuture twoSlots advanced
  have activationSet : validator.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro same
    have := UInt64.le_iff_toNat_le.mp activation
    rw [same, farNat] at this
    omega
  have activationTurn : current.activationEpoch = validator.activationEpoch :=
    stays.activation.trans (midLife.activationEpoch activationSet)
  have extended := shared.append slots
  have ofLate : (getCurrentEpoch advanced).toNat < current.withdrawableEpoch.toNat →
      isSlashableValidator current (getCurrentEpoch turn) = true := fun late => by
    simp only [isSlashableValidator, unslashed, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, epochTurn, activationTurn]
    refine ⟨?_, UInt64.lt_iff_toNat_lt.mpr late⟩
    rw [UInt64.le_iff_toNat_le]
    have := UInt64.le_iff_toNat_le.mp activation
    omega
  by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
  · have window := unexitedWindow far
    let e0 : Epoch := UInt64.ofNat
      (min ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) (2 ^ 64 - 2))
    have e0Nat : e0.toNat =
        min ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) (2 ^ 64 - 2) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e0LeFixed : e0 ≤ activityFixedEpoch x.state := by
      rw [UInt64.le_iff_toNat_le, e0Nat, activityFixedEpoch_toNat]
      omega
    have activeX : isActiveValidator validator e0 = true := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, far]
      constructor
      · rw [UInt64.le_iff_toNat_le, e0Nat]
        have := UInt64.le_iff_toNat_le.mp activation
        omega
      · rw [UInt64.lt_iff_toNat_lt, e0Nat, farNat]
        omega
    have activeMid : isActiveAt advanced e0 i = true := by
      rw [activeKept_of_chainSteps slots.chainSteps e0 e0LeFixed]
      exact isActiveAt_eq_true_iff.mpr ⟨validator, found, activeX⟩
    obtain ⟨mid', midFound', midActive⟩ := isActiveAt_eq_true_iff.mp activeMid
    rw [midFound, Option.some.injEq] at midFound'
    subst midFound'
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at midActive
    by_cases midFar : mid.exitEpoch = FAR_FUTURE_EPOCH
    · have midActiveAdv : isActiveValidator mid (getCurrentEpoch advanced) = true := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, midFar]
        constructor
        · rw [midLife.activationEpoch activationSet, UInt64.le_iff_toNat_le]
          have := UInt64.le_iff_toNat_le.mp activation
          omega
        · rw [UInt64.lt_iff_toNat_lt, farNat]
          omega
      exact slashable_of_active turned ordered epochTurn midFound midActiveAdv
        currentFound unslashed
    · have delay := extended.exit_withdrawable_delay genesis i mid midFound midFar
      have rises := UInt64.le_iff_toNat_le.mp (stays.withdrawable midFar).1
      have exitAfter := UInt64.lt_iff_toNat_lt.mp midActive.2
      have midExitLt : mid.exitEpoch.toNat < 2 ^ 64 - 1 := by
        have hlt := mid.exitEpoch.toNat_lt
        have hne : mid.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun eq =>
          midFar (UInt64.toNat_inj.mp (eq.trans farNat.symm))
        omega
      exact ofLate (by omega)
  · have exact := shared.withdrawable_eq_exit_delay genesis i validator found xUnslashed
    have midExit := midLife.exitEpoch far
    have midFar : mid.exitEpoch ≠ FAR_FUTURE_EPOCH := by rw [midExit]; exact far
    have delay := extended.exit_withdrawable_delay genesis i mid midFound midFar
    have rises := UInt64.le_iff_toNat_le.mp (stays.withdrawable midFar).1
    rw [midExit] at delay
    rcases exact with ⟨unset, -⟩ | equal
    · exact absurd unset far
    · exact ofLate (by omega)

private theorem frame_after_slashingTurn {config : Config} {checks : SignatureChecks} {fork : Fork}
    -- A succeeding block preserves the validator frame from after the slashing to block end.
    {engine : ExecutionEngine preset fork} {advanced turn after final : BeaconState preset fork}
    {block : BeaconBlock preset fork} {j : Nat} {slashing : AttesterSlashing preset fork}
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The slashing sits at index `j` in the block body.
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- Hypothesis `slashedOk` holds.
    (slashedOk : processAttesterSlashing config checks turn slashing = .ok after)
    -- The full block succeeds.
    (blockOk : processBlock config checks engine advanced block = .ok final) :
    -- The post-slashing frame carries through the rest of the block.
    Frame after final := by
  obtain ⟨run, rfl⟩ := processBlock_ok blockOk
  obtain ⟨input, proposed, started, proposedOk, prefixOk⟩ := turned
  obtain ⟨inputRun, rfl⟩ := started.exists_run
  have sameInput : inputRun.result = run.input.result :=
    OperationsInput.unique (.of_run inputRun) (.of_run run.input)
  obtain ⟨proposed', slashingsDone, attested, proposedOk', slashedAllOk, attestedOk, tailFrame⟩ :=
    processOperations_folds_of Frame Frame.refl Frame.trans
      (fun ok => (frame_processDeposit ok).toFrame)
      (fun ok => (frame_processVoluntaryExit ok).toFrame)
      (fun ok => (frame_processBlsToExecutionChange ok).toFrame)
      (fun ok => (frame_processExecutionRequests ok).toFrame) run.operatedOk
  rw [← sameInput] at proposedOk'
  rw [← Array.foldlM_toList] at proposedOk
  obtain rfl := Except.ok.inj (proposedOk.symm.trans proposedOk')
  have split := List.take_append_drop j block.body.attesterSlashings.data.toList
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atJ).1,
    (List.getElem?_eq_some_iff.mp atJ).2] at split
  rw [← split, List.foldlM_append, prefixOk] at slashedAllOk
  simp only [bind, Except.bind, List.foldlM_cons, slashedOk] at slashedAllOk
  have restSlashings : Frame after slashingsDone :=
    foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processAttesterSlashing ok).toFrame) slashedAllOk
  have attestFrame : Frame slashingsDone attested :=
    foldlM_ok_rel Frame Frame.refl Frame.trans
      (fun _ _ _ ok => frame_processAttestation ok) attestedOk
  exact (restSlashings.trans (attestFrame.trans tailFrame)).trans run.frame_syncAggregate.toFrame

/-- A single-validator slashing either fails with `noneSlashed 1` or slashes across upgrades. -/
theorem processAttesterSlashing_single_slashed_or_accepted_across {config : Config}
    -- The chain, genesis, run bounds, validator lifetime, and conflicting signed vote pair.
    {checks : SignatureChecks}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis config checks g)
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The run epochs fit within the horizon.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs)
    -- The withdrawability delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The balance increment is at most the activation threshold.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks x.state)
    -- The block epoch stays within the run horizon.
    (within : (getCurrentEpoch x.state).toNat ≤ startEpoch + epochs)
    {key : BLSPubkey}
    -- The key belongs to an activated, non-withdrawable validator at `x`.
    (lifetime : ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧
      v.pubkey = key ∧ v.activationEpoch ≤ getCurrentEpoch x.state ∧
      getCurrentEpoch x.state < v.withdrawableEpoch)
    {d1 d2 : AttestationData} {f1 f2 : Fork} {r1 r2 : Root} {z1 z2 : ForkedBeaconState preset}
    (pair : VotePairAt config checks g d1 d2 f1 f2 r1 r2 z1 z2)
    (s1 s2 : BLSSignature)
    -- The first signature verifies for the key.
    (verified1 : checks.fastAggregateVerify #[key] (bytesOfVector r1) s1 = true)
    -- The second signature verifies for the key.
    (verified2 : checks.fastAggregateVerify #[key] (bytesOfVector r2) s2 = true) :
    -- A validator with that key exists at `x` and is either already slashed or slashed.
    ∃ index validator, (getValidator x.state index = .ok validator ∧
      -- The stated postcondition holds.
      validator.pubkey = key) ∧
      -- For any later block across upgrades and epochs that includes the slashing:
      ∀ {advFork : Fork}
        (attesters : 1 ≤ maxAttesters preset advFork)
        {engine : ExecutionEngine preset advFork} {block : BeaconBlock preset advFork}
        {advanced turn : BeaconState preset advFork} {j : Nat},
        (parameters preset advFork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0 →
        advanceSlotsAcross config checks (block.slot.toNat - x.state.slot.toNat) x =
          .ok ⟨advFork, advanced⟩ →
        x.state.slot.toNat < block.slot.toNat →
        ((getCurrentEpoch x.state).toNat < block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
          block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
          SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
          (validator.slashed = false →
            block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < validator.withdrawableEpoch.toNat ∧
            (validator.exitEpoch = FAR_FUTURE_EPOCH →
              block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
                (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
                  config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))) →
        (z1.fork = advFork ∨
          ∃ upgradeEpoch, config.nextConsensusFork z1.fork = some (advFork, upgradeEpoch) ∧
            d1.target.epoch < upgradeEpoch ∧ z1.state.forkVersions.epoch ≤ d1.target.epoch) →
        (z2.fork = advFork ∨
          ∃ upgradeEpoch, config.nextConsensusFork z2.fork = some (advFork, upgradeEpoch) ∧
            d2.target.epoch < upgradeEpoch ∧ z2.state.forkVersions.epoch ≤ d2.target.epoch) →
        SlashingTurn config checks engine advanced block j turn →
        BlockBounded limits block.body →
        block.body.attesterSlashings.data.toList[j]? =
          some (singleAttesterSlashing index d1 d2 s1 s2 attesters) →
        ∃ later, getValidator turn index = .ok later ∧ later.pubkey = key ∧
          -- The stated postcondition holds.
          ((later.slashed = true ∧
              processAttesterSlashing config checks turn
                (singleAttesterSlashing index d1 d2 s1 s2 attesters) =
                .error (.noneSlashed 1) ∧
              ∀ after, processBlock config checks engine advanced block ≠ .ok after) ∨
            ∃ after slashed, processAttesterSlashing config checks turn
                (singleAttesterSlashing index d1 d2 s1 s2 attesters) = .ok after ∧
              getValidator after index = .ok slashed ∧ slashed.pubkey = key ∧
              slashed.slashed = true ∧
              ∀ final, processBlock config checks engine advanced block = .ok final →
                ∃ post, getValidator final index = .ok post ∧ post.pubkey = key ∧
                  post.slashed = true) := by
  have registry : x.state.RegistryWithinLimit :=
    (RunBounded.size_le holds.bounded).trans (holds.run conditions within).load.1
  obtain ⟨i, validator, found, keyEq, activation, withdrawal⟩ := lifetime
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have numeric := toNat_toUInt64_of_lt registry inside
  subst keyEq
  refine ⟨i.toUInt64, validator, ⟨getValidator_eq_ok_iff.mpr (by rwa [numeric]), rfl⟩, ?_⟩
  intro advFork attesters engine block advanced turn j penalty advancedOk later crossing
    compat1 compat2 turned bounded atJ
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  obtain ⟨slots⟩ := run_of_advanceSlotsAcross _ advancedOk
  have slotsSteps := slots.chainSteps
  have advancedSlot : advanced.slot.toNat = block.slot.toNat := by
    have := advanceSlotsAcross_slot _ advancedOk
    dsimp only at this
    omega
  have advancedEpoch : (getCurrentEpoch advanced).toNat =
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat, advancedSlot]
  have xEpoch := getCurrentEpoch_toNat x.state
  have notBefore : (getCurrentEpoch x.state).toNat ≤
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [xEpoch]
    exact Nat.div_le_div_right later.le
  obtain ⟨input, started, frameKept, -, -⟩ := slashingTurn_kept turned
  have frameTurn := (frame_operationsInput started).toFrame.trans frameKept
  have ordered : ExitsOrdered turn := frameTurn.exitsOrdered
    ((advanceSlotsAcross_invariant holds.invariant advancedOk).1.exitsOrdered)
  have prefixTurn : validatorKeys x.state <+: validatorKeys turn :=
    ((validatorKeys_prefix_and_distinct_of_chainSteps slotsSteps).1.trans
      frameTurn.pubkeysPrefix)
  obtain ⟨current, currentFound, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix prefixTurn found
  have epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [frameTurn.slot]
  obtain ⟨blockWithin, signers, withdrawableBound⟩ :
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
      SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
      (validator.slashed = false →
        (getCurrentEpoch advanced).toNat < validator.withdrawableEpoch.toNat ∧
        (validator.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch advanced).toNat ≤
            (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) := by
    by_cases sameEpoch : block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch x.state).toNat
    · refine ⟨by omega, ?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
      · intro steps below reached reachedOk ends
        have reachedSlot := advanceSlotsAcross_slot _ reachedOk
        exfalso
        have boundary : (reached.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
            reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 :=
          Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero ends)
        have upper : (reached.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤
            block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
          Nat.div_le_div_right (by omega)
        have lower : x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
            reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
          Nat.div_le_div_right (by omega)
        omega
      · rw [advancedEpoch, sameEpoch]
        exact UInt64.lt_iff_toNat_lt.mp withdrawal
      · rw [advancedEpoch, sameEpoch]
        omega
    · have crossed : (getCurrentEpoch x.state).toNat <
          block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by omega
      obtain ⟨bWithin, sEnds, wBound⟩ := crossing crossed
      refine ⟨bWithin, sEnds, fun flag => ?_⟩
      obtain ⟨ltW, win⟩ := wBound flag
      exact ⟨advancedEpoch ▸ ltW, fun far => advancedEpoch ▸ win far⟩
  have ⟨hash, time, deposits, _, initialized⟩ := genesis
  obtain ⟨run1⟩ := pair.run1
  obtain ⟨run2⟩ := pair.run2
  have toAdvanced := shared.chainSteps.trans slotsSteps
  have versions1 := versionAt_eq_of_compat initialized run1.chainSteps toAdvanced compat1
  have versions2 := versionAt_eq_of_compat initialized run2.chainSteps toAdvanced compat2
  have rooted : turn.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    frameTurn.genesisValidatorsRoot.trans
      ((genesisValidatorsRoot_chainSteps slotsSteps).trans shared.genesisValidatorsRoot)
  obtain ⟨domain1, domained1, rooted1⟩ := pair.root1
  obtain ⟨domain2, domained2, rooted2⟩ := pair.root2
  have window1 : turn.forkVersions.versionAt d1.target.epoch = config.forkVersion f1 := by
    rw [frameTurn.forkVersions, versions1]
    exact pair.read1
  have window2 : turn.forkVersions.versionAt d2.target.epoch = config.forkVersion f2 := by
    rw [frameTurn.forkVersions, versions2]
    exact pair.read2
  have currentRead : getValidator turn i.toUInt64 = .ok current :=
    getValidator_eq_ok_iff.mpr (by rwa [numeric])
  refine ⟨current, currentRead, currentKey, ?_⟩
  cases slashedFlag : current.slashed
  · right
    have slashable := slashable_of_multiEpoch shared genesis conditions.run.roots.twoSlots
      found activation slots (advancedEpoch ▸ notBefore) withdrawableBound turned
      ordered epochTurn currentFound slashedFlag
    have accepted := processAttesterSlashing_single_eq_slashValidator pair.conflict
      domained1 rooted1 domained2 rooted2 s1 s2 verified1 verified2 rooted window1 window2
      currentRead currentKey slashable attesters
    have insideTurn : i.toUInt64.toNat < turn.validators.data.size := by
      rw [numeric]
      exact (Array.getElem?_eq_some_iff.mp currentFound).1
    obtain ⟨after, slashed⟩ := slashValidator_total_of_block conditions fits covers withdrawable
      activationIncrement holds penalty advancedOk later turned bounded blockWithin signers
      atJ (by rfl) insideTurn
    have acceptedOk : processAttesterSlashing config checks turn
        (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters) = .ok after := by
      rw [accepted, slashed]
      rfl
    obtain ⟨slashedVal, read, slashedKey, flag⟩ :=
      processAttesterSlashing_single_slashed currentRead acceptedOk
    refine ⟨after, slashedVal, acceptedOk, read, slashedKey.trans currentKey, flag, ?_⟩
    intro final blockOk
    have postFrame := frame_after_slashingTurn turned atJ acceptedOk blockOk
    have persist : SlashedPersistence after final := .of_frame postFrame
    obtain ⟨post, postFound, postSlashed⟩ :=
      persist i.toUInt64.toNat slashedVal (getValidator_eq_ok_iff.mp read) flag
    obtain ⟨post', postFound', postKey⟩ := validators_getElem?_of_validatorKeys_prefix
      postFrame.pubkeysPrefix (getValidator_eq_ok_iff.mp read)
    rw [postFound, Option.some.injEq] at postFound'
    subst postFound'
    exact ⟨post, getValidator_eq_ok_iff.mpr postFound,
      postKey.trans (slashedKey.trans currentKey), postSlashed⟩
  · left
    have noneErr := processAttesterSlashing_single_eq_noneSlashed pair.conflict
      domained1 rooted1 domained2 rooted2 s1 s2 verified1 verified2 rooted window1 window2
      currentRead currentKey slashedFlag attesters
    have rejected : ∀ after, processAttesterSlashing config checks turn
        (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters) ≠ .ok after := by
      intro after ok
      rw [noneErr] at ok
      cases ok
    exact ⟨rfl, noneErr, processBlock_ne_ok_of_processAttesterSlashing turned atJ rejected⟩

end EthLib.Consensus.DirectSafety
