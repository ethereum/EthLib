module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.BranchKeys
import EthLib.Consensus.Proofs.Transition.ChainRoots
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

From Electra until Gloas, the aggregates can also come from another branch of a common state.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz BlockLedger

variable {preset : Preset} {fork : Fork}

/-- The attester slashing of one validator by two signatures, one on each of two data.

Each attestation names the validator alone.

The preset must allow one attester or more, so that one index fits the list before Gloas.

It exists before PQ, while attestations carry a BLS signature. -/
def singleAttesterSlashing (index : ValidatorIndex) (first second : AttestationData)
    (firstSignature secondSignature : BLSSignature) (attesters : 1 ≤ maxAttesters preset fork)
    (before : fork < .pq) : AttesterSlashing preset fork :=
  -- An aggregate names all its signers, and its signature cannot drop one.
  --
  -- So an aggregate of one run may not verify against the registry of the other.
  --
  -- So a signature by the key alone on each data is the simplest case that suffices.
  let indices : ForkList .glamsterdam fork ValidatorIndex (maxAttesters preset fork)
      (some (maxAttesters preset fork)) :=
    .ofSszList ⟨#[index], attesters⟩
  { attestation1 :=
      { attestingIndices := indices, data := first, signature := fun _ => firstSignature
        proof := .absent before }
    attestation2 :=
      { attestingIndices := indices, data := second, signature := fun _ => secondSignature
        proof := .absent before } }

/-- Slashing a key by two signed conflicting data returns what slashing its validator returns. -/
theorem processAttesterSlashing_single_eq_slashValidator {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork} {genesisRoot : Root}
    (before : fork < .pq)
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
        (singleAttesterSlashing index first second firstSignature secondSignature attesters
          before) =
      liftAccessor (slashValidator config state index) := by
  subst keyEq
  -- The state reads each fork version and the genesis root of its signature, so the same domain.
  refine processAttesterSlashing_eq_slashValidator_of_single before rfl rfl conflict found
    slashable
      ⟨firstDomain, firstRoot, ?_, firstRooted, firstVerified⟩
      ⟨secondDomain, secondRoot, ?_, secondRooted, secondVerified⟩
  · simp [singleAttesterSlashing, getDomain, windowFirst, rooted, firstDomained, Except.mapError]
  · simp [singleAttesterSlashing, getDomain, windowSecond, rooted, secondDomained, Except.mapError]

/-- The same, at a state that a run reaches from the genesis of the signatures. -/
theorem processAttesterSlashing_single_eq_slashValidator_run {config : Config}
    {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    -- A run from `g` to `y`: as each state of the runs, `y` has the genesis validators root of `g`.
    (run : Run config checks g y)
    (before : y.fork < .pq)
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
        (singleAttesterSlashing index first second firstSignature secondSignature attesters
          before) =
      liftAccessor (slashValidator config y.state index) :=
  -- The run gives `y` the genesis validators root, so only the fork versions remain to check.
  processAttesterSlashing_single_eq_slashValidator before conflict firstDomained firstRooted
    secondDomained secondRooted firstSignature secondSignature firstVerified secondVerified
    run.genesisValidatorsRoot windowFirst windowSecond found keyEq slashable attesters

/-- Two attestations valid in states of their own forks, carried to a slashing at another state. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys_atFork {config : Config}
    {checks : SignatureChecks} {fork1 fork2 post : Base.Fork} {one : BeaconState preset fork1}
    {two : BeaconState preset fork2} {state : BeaconState preset post}
    {attestation1 : IndexedAttestation preset fork1}
    {attestation2 : IndexedAttestation preset fork2}
    -- All three forks come before PQ, while attestations carry a BLS signature.
    (before1 : fork1 < .pq) (before2 : fork2 < .pq) (postBefore : post < .pq)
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
        { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
          attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) } =
        .error (.noneSlashed (slashingIndices
          { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
            attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) }).length) ↔
      -- That holds exactly when each validator of the state at an index in both is as stated next.
      ∀ index ∈ slashingIndices
          { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
            attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) },
        ∀ validator, getValidator state index = .ok validator →
          -- That validator is not slashable at the epoch of the state.
          isSlashableValidator validator (getCurrentEpoch state) = false :=
  processAttesterSlashing_eq_noneSlashed_iff conflict
    (isValidIndexedAttestation_atFork_of_signerKeys before1 postBefore fits1 valid1 keys1
      version1 root1)
    (isValidIndexedAttestation_atFork_of_signerKeys before2 postBefore fits2 valid2 keys2
      version2 root2)

/-- A slashing of two attestations, each valid in its own state, at another state. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys {config : Config}
    {checks : SignatureChecks} {one two state : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- The fork comes before PQ, while attestations carry a BLS signature.
    (before : fork < .pq)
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
  processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys_atFork before before before
    slashing.attestation1.attestingIndices.size_le_limit
    slashing.attestation2.attestingIndices.size_le_limit conflict valid1 valid2 keys1 keys2 version1
    version2 root1 root2

/-- A slashing of two attestations that other branches found valid, from Electra until Gloas.

Take the branch of each check with the branch of the slashing.

At least one of the two has finalized no epoch that starts at or after the slot of `x`.

Then a signer inside the registry of the slashing state has there the key that it had in the check.

The slashing fails at its last check exactly when no validator in both is slashable. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_branches {config : Config}
    {checks : SignatureChecks} {fork1 fork2 post : Base.Fork} {one : BeaconState preset fork1}
    {two : BeaconState preset fork2} {state : BeaconState preset post}
    {x left1 left2 right : ForkedBeaconState preset}
    -- Steps of a chain lead from a common state `x` to the end of the branch of the first check.
    (toLeft1 : Relation.ReflTransGen (ChainStep config checks) x left1)
    -- Steps of a chain lead from `x` to the end of the branch of the second check.
    (toLeft2 : Relation.ReflTransGen (ChainStep config checks) x left2)
    -- Steps of a chain lead from `x` to the end of the branch of the slashing.
    (toRight : Relation.ReflTransGen (ChainStep config checks) x right)
    -- The keys of `one` are a prefix of those at the end of its branch, as inside a block.
    (keys1 : validatorKeys one <+: validatorKeys left1.state)
    -- The keys of `two` are a prefix of those at the end of its branch.
    (keys2 : validatorKeys two <+: validatorKeys left2.state)
    -- The keys of the slashing state are a prefix of those at the end of its branch.
    (keys : validatorKeys state <+: validatorKeys right.state)
    -- The common state has the properties that every step of a chain keeps.
    (invariant : Invariant x.state)
    -- It is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism can follow it.
    (bridgeDone : bridgeDepositsPending x.state = false)
    -- The branch of the first check ends before Gloas.
    (early1 : left1.fork < .glamsterdam)
    -- The branch of the second check ends before Gloas.
    (early2 : left2.fork < .glamsterdam)
    -- The branch of the slashing ends before Gloas.
    (early : right.fork < .glamsterdam)
    -- The branch of the first check or of the slashing finalized no epoch from the slot of `x` on.
    (shared1 :
      min left1.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat)
    -- So did the branch of the second check or of the slashing.
    (shared2 :
      min left2.state.finalizedCheckpoint.epoch.toNat right.state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat)
    {attestation1 : IndexedAttestation preset fork1}
    {attestation2 : IndexedAttestation preset fork2}
    -- All three forks come before PQ, while attestations carry a BLS signature.
    (before1 : fork1 < .pq) (before2 : fork2 < .pq) (postBefore : post < .pq)
    -- The first attestation fits the bound on the indices at the fork of the slashing state.
    (fits1 : attestation1.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The second attestation fits that bound too.
    (fits2 : attestation2.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The two data are a double or surround vote.
    (conflict : isSlashableAttestationData attestation1.data attestation2.data = true)
    -- The first attestation is valid in `one`, as an accepted check of a run is.
    (valid1 : isValidIndexedAttestation config checks one attestation1 = .ok true)
    -- The second attestation is valid in `two`.
    (valid2 : isValidIndexedAttestation config checks two attestation2 = .ok true)
    -- Each signer of the first has a position in the registry of the slashing state.
    (inside1 : ∀ index ∈ attestation1.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    -- Each signer of the second has one too.
    (inside2 : ∀ index ∈ attestation2.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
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
        { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
          attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) } =
        .error (.noneSlashed (slashingIndices
          { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
            attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) }).length) ↔
      -- That holds exactly when each validator of the state at an index in both is as stated next.
      ∀ index ∈ slashingIndices
          { attestation1 := attestation1.atFork fits1 (iff_of_true before1 postBefore)
            attestation2 := attestation2.atFork fits2 (iff_of_true before2 postBefore) },
        ∀ validator, getValidator state index = .ok validator →
          -- That validator is not slashable at the epoch of the state.
          isSlashableValidator validator (getCurrentEpoch state) = false := by
  -- A signer inside the slashing registry has one key in both registries.
  have read {f : Base.Fork} {checked : BeaconState preset f} {left : ForkedBeaconState preset}
      (toLeft : Relation.ReflTransGen (ChainStep config checks) x left)
      (checkedKeys : validatorKeys checked <+: validatorKeys left.state)
      (leftEarly : left.fork < .glamsterdam)
      (shared : min left.state.finalizedCheckpoint.epoch.toNat
        right.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
          x.state.slot.toNat)
      (index : ValidatorIndex) (inside : index.toNat < state.validators.data.size)
      (validator : Validator) (found : getValidator checked index = .ok validator) :
      ∃ current, getValidator state index = .ok current ∧ current.pubkey = validator.pubkey :=
    ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside),
      (pubkey_eq_of_branches toLeft toRight checkedKeys keys invariant electra bridgeDone leftEarly
        early shared (getValidator_eq_ok_iff.mp found) (Array.getElem?_eq_getElem inside)).symm⟩
  exact processAttesterSlashing_eq_noneSlashed_iff_of_signerKeys_atFork before1 before2 postBefore
    fits1 fits2 conflict valid1 valid2
    (fun index member => read toLeft1 keys1 early1 shared1 index (inside1 index member))
    (fun index member => read toLeft2 keys2 early2 shared2 index (inside2 index member)) version1
    version2 root1 root2

/-- A slashing by two aggregates that blocks of other branches accepted, tested inside a block.

The state `turn` is the one that the block reaches after its first `j` attester slashings.

The theorem does not say that the block contains this slashing. -/
theorem processAttesterSlashing_eq_noneSlashed_iff_of_attestationChecks {config : Config}
    {checks : SignatureChecks} {g x left1 left2 : ForkedBeaconState preset}
    {state turn : BeaconState preset fork}
    -- A run from `g` reaches a common state `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- Two runs go on from `x`.
    {toLeft1 : Run config checks x left1} {toLeft2 : Run config checks x left2}
    -- A block of the first accepted an indexed attestation.
    {key1 key2 : BLSPubkey} (check1 : AttestationCheck (shared.append toLeft1) key1)
    -- A block of the second accepted another.
    (check2 : AttestationCheck (shared.append toLeft2) key2)
    -- A third run goes on from `x` to the state before a block.
    (toRight : Run config checks x ⟨fork, state⟩)
    -- That block reaches `turn` after its first `j` attester slashings, or all if it has fewer.
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork} {j : Nat}
    (turned : SlashingTurn config checks engine state block j turn)
    -- The common state is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- No deposit of the old mechanism can follow it.
    (bridgeDone : bridgeDepositsPending x.state = false)
    -- The branch of the first check ends before Gloas.
    (early1 : left1.fork < .glamsterdam)
    -- The branch of the second check ends before Gloas.
    (early2 : left2.fork < .glamsterdam)
    -- The block is before Gloas.
    (early : fork < .glamsterdam)
    -- The branch of the first check or of the slashing finalized no epoch from the slot of `x` on.
    (shared1 :
      min left1.state.finalizedCheckpoint.epoch.toNat state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat)
    -- So did the branch of the second check or of the slashing.
    (shared2 :
      min left2.state.finalizedCheckpoint.epoch.toNat state.finalizedCheckpoint.epoch.toNat *
        preset.SLOTS_PER_EPOCH.toNat < x.state.slot.toNat)
    -- The first attestation fits the bound on the indices at the fork of the block.
    (fits1 : check1.indexed.attestingIndices.data.size ≤ maxAttesters preset fork)
    -- The second attestation fits that bound too.
    (fits2 : check2.indexed.attestingIndices.data.size ≤ maxAttesters preset fork)
    -- The two data are a double or surround vote.
    (conflict : isSlashableAttestationData check1.indexed.data check2.indexed.data = true)
    -- Each signer of the first has a position in the registry before the block.
    (inside1 : ∀ index ∈ check1.indexed.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    -- Each signer of the second has one too.
    (inside2 : ∀ index ∈ check2.indexed.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    -- At the target epoch of the first data, the block and the first check read one version.
    (version1 : state.forkVersions.versionAt check1.indexed.data.target.epoch =
      check1.before.forkVersions.versionAt check1.indexed.data.target.epoch)
    -- At the target epoch of the second data, the block and the second check read one version.
    (version2 : state.forkVersions.versionAt check2.indexed.data.target.epoch =
      check2.before.forkVersions.versionAt check2.indexed.data.target.epoch) :
    -- The slashing of the two attestations; the forks of the checks and the block are before PQ.
    let slashing : AttesterSlashing preset fork :=
      { attestation1 := check1.indexed.atFork fits1 (iff_of_true
          (Nat.lt_of_le_of_lt ((shared.append toLeft1).fork_le_last_of_contains check1.member)
            (Nat.lt_trans early1 (by decide))) (Nat.lt_trans early (by decide)))
        attestation2 := check2.indexed.atFork fits2 (iff_of_true
          (Nat.lt_of_le_of_lt ((shared.append toLeft2).fork_le_last_of_contains check2.member)
            (Nat.lt_trans early2 (by decide))) (Nat.lt_trans early (by decide))) }
    -- The slashing fails at its last check, with the count of the indices in both attestations.
    processAttesterSlashing config checks turn slashing =
        .error (.noneSlashed (slashingIndices slashing).length) ↔
      -- That holds exactly when each validator of `turn` at an index in both is as stated next.
      ∀ index ∈ slashingIndices slashing,
        ∀ validator, getValidator turn index = .ok validator →
          -- That validator is not slashable at the epoch of `turn`.
          isSlashableValidator validator (getCurrentEpoch turn) = false := by
  -- The steps of a block up to a check or a slashing keep the keys, the versions and the root.
  have size : turn.validators.data.size = state.validators.data.size := by
    simpa [validatorKeys] using congrArg List.length turned.validatorKeys_eq
  obtain ⟨input, started, kept, -, -⟩ := slashingTurn_kept turned
  have frame := (frame_operationsInput started).toFrame.trans kept
  have checkFrame {a : ForkedBeaconState preset} {run : Run config checks g a} {key : BLSPubkey}
      (c : AttestationCheck run key) : Frame c.before c.checked :=
    (frame_operationsInput c.started).toFrame.trans c.site.frame
  have root {a : ForkedBeaconState preset} {run : Run config checks g a} {key : BLSPubkey}
      (c : AttestationCheck run key) :
      turn.genesisValidatorsRoot = c.checked.genesisValidatorsRoot := by
    obtain ⟨pre, -, -⟩ := run.contains_split (.block c.engine c.signed c.due c.applied) c.member
    rw [frame.genesisValidatorsRoot, (checkFrame c).genesisValidatorsRoot]
    exact (shared.append toRight).genesisValidatorsRoot.trans pre.genesisValidatorsRoot.symm
  -- The forks of the checks come at or before the ends of their branches, so before PQ.
  have before1 : check1.fork < .pq :=
    Nat.lt_of_le_of_lt ((shared.append toLeft1).fork_le_last_of_contains check1.member)
      (Nat.lt_trans early1 (by decide))
  have before2 : check2.fork < .pq :=
    Nat.lt_of_le_of_lt ((shared.append toLeft2).fork_le_last_of_contains check2.member)
      (Nat.lt_trans early2 (by decide))
  exact processAttesterSlashing_eq_noneSlashed_iff_of_branches toLeft1.chainSteps toLeft2.chainSteps
    toRight.chainSteps (check1.validatorKeys_prefix (.of_lt_pq (Nat.lt_trans early1 (by decide))))
    (check2.validatorKeys_prefix (.of_lt_pq (Nat.lt_trans early2 (by decide))))
    (turned.validatorKeys_eq ▸ List.prefix_refl _) (shared.invariant genesis.invariant) electra
    bridgeDone early1 early2 early shared1 shared2 before1 before2 (Nat.lt_trans early (by decide))
    fits1 fits2 conflict check1.valid check2.valid
    (fun index member => size ▸ inside1 index member)
    (fun index member => size ▸ inside2 index member)
    (by rw [frame.forkVersions, (checkFrame check1).forkVersions]; exact version1)
    (by rw [frame.forkVersions, (checkFrame check2).forkVersions]; exact version2)
    (root check1) (root check2)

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
    (fun _ voted => Ages.of_validators (by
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

/-- A validator of `x`, activated by the epoch of `x`, is slashable at a turn in a later epoch.

Unslashed at `x`, it must not be withdrawable by the epoch of the turn.

With no exit at `x`, the turn is at most the lookahead and delay epochs after `x`. -/
private theorem slashable_of_laterEpoch {config : Config} {checks : SignatureChecks}
    -- A run from `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The record at position `i` of `x` is `validator`.
    {i : Nat} {validator : Validator} (found : x.state.validators.data[i]? = some validator)
    -- Its activation epoch is at most the epoch of `x`.
    (activation : validator.activationEpoch ≤ getCurrentEpoch x.state)
    {blockFork : Fork} {advanced turn : BeaconState preset blockFork}
    {engine : ExecutionEngine preset blockFork} {block : BeaconBlock preset blockFork} {j : Nat}
    -- A run from `x` reaches a state `advanced`, at any fork.
    (slots : Run config checks x ⟨blockFork, advanced⟩)
    -- The fork of `advanced` is before PQ, whose upgrade changes the registry.
    (beforePq : blockFork < .pq)
    -- The epoch of `advanced` is not before the epoch of `x`.
    (notBefore : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch advanced).toNat)
    -- If unslashed at `x`, the record is not yet withdrawable at the epoch of `advanced`.
    (withdrawableBound : validator.slashed = false →
      (getCurrentEpoch advanced).toNat < validator.withdrawableEpoch.toNat ∧
      -- With no exit at `x`, `advanced` is at most the lookahead and delay epochs after `x`.
      (validator.exitEpoch = FAR_FUTURE_EPOCH →
        (getCurrentEpoch advanced).toNat ≤
          (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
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
  -- The run stays before PQ, so it does not cross the upgrade to it.
  have early : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps slots.chainSteps) beforePq
  have uncrossed : PqUncrossed x.fork blockFork := .inl beforePq
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The record at `advanced`, which the slots keep at the same position.
  obtain ⟨mid, midFound, midLife⟩ :=
    (slots.registryLifecycle uncrossed).validators i validator found
  have stays := aged.1.later i mid current midFound currentFound
  -- Unslashed at the turn, the record was unslashed at `x`, since a set flag is never cleared.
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
  -- It remains that the epoch of the turn is below the withdrawable epoch at the turn.
  have ofLate : (getCurrentEpoch advanced).toNat < current.withdrawableEpoch.toNat →
      isSlashableValidator current (getCurrentEpoch turn) = true := fun late => by
    simp only [isSlashableValidator, unslashed, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, epochTurn, activationTurn]
    refine ⟨?_, UInt64.lt_iff_toNat_lt.mpr late⟩
    rw [UInt64.le_iff_toNat_le]
    have := UInt64.le_iff_toNat_le.mp activation
    omega
  by_cases far : validator.exitEpoch = FAR_FUTURE_EPOCH
  · -- With no exit at `x`, the record is active up to the lookahead after `x`, which stays fixed.
    have window := unexitedWindow far
    let fixedEpoch : Epoch := UInt64.ofNat
      (min ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) (2 ^ 64 - 2))
    have fixedNat : fixedEpoch.toNat =
        min ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) (2 ^ 64 - 2) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have fixedLe : fixedEpoch ≤ activityFixedEpoch x.state := by
      rw [UInt64.le_iff_toNat_le, fixedNat, activityFixedEpoch_toNat]
      omega
    have activeX : isActiveValidator validator fixedEpoch = true := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, far]
      constructor
      · rw [UInt64.le_iff_toNat_le, fixedNat]
        have := UInt64.le_iff_toNat_le.mp activation
        omega
      · rw [UInt64.lt_iff_toNat_lt, fixedNat, farNat]
        omega
    have activeMid : isActiveAt advanced fixedEpoch i = true := by
      rw [activeKept_of_chainSteps slots.chainSteps uncrossed fixedEpoch fixedLe]
      exact isActiveAt_eq_true_iff.mpr ⟨validator, found, activeX⟩
    obtain ⟨mid', midFound', midActive⟩ := isActiveAt_eq_true_iff.mp activeMid
    rw [midFound, Option.some.injEq] at midFound'
    subst midFound'
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at midActive
    by_cases midFar : mid.exitEpoch = FAR_FUTURE_EPOCH
    · -- Still no exit at `advanced`: active at the epoch of the turn, kept inside the block.
      have midActiveAdv : isActiveValidator mid (getCurrentEpoch advanced) = true := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, midFar]
        constructor
        · rw [midLife.activationEpoch activationSet, UInt64.le_iff_toNat_le]
          have := UInt64.le_iff_toNat_le.mp activation
          omega
        · rw [UInt64.lt_iff_toNat_lt, farNat]
          omega
      exact slashable_of_active turned ordered epochTurn midFound midActiveAdv
        currentFound unslashed
    · -- An exit set by `advanced` is after the lookahead, and the delay follows it.
      have delay := extended.exit_withdrawable_delay genesis (absurd · (Nat.not_le_of_lt beforePq))
        i mid midFound midFar
      have rises := UInt64.le_iff_toNat_le.mp (stays.withdrawable midFar).1
      have exitAfter := UInt64.lt_iff_toNat_lt.mp midActive.2
      have midExitLt : mid.exitEpoch.toNat < 2 ^ 64 - 1 := by
        have below := mid.exitEpoch.toNat_lt
        have notFar : mid.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
          midFar (UInt64.toNat_inj.mp (same.trans farNat.symm))
        omega
      exact ofLate (by omega)
  · -- An exit set at `x` is kept, and its withdrawable epoch is the delay after it.
    have exact := shared.withdrawable_eq_exit_delay genesis early i validator found xUnslashed
    have midExit := midLife.exitEpoch far
    have midFar : mid.exitEpoch ≠ FAR_FUTURE_EPOCH := by rw [midExit]; exact far
    have delay := extended.exit_withdrawable_delay genesis (absurd · (Nat.not_le_of_lt beforePq))
        i mid midFound midFar
    have rises := UInt64.le_iff_toNat_le.mp (stays.withdrawable midFar).1
    rw [midExit] at delay
    rcases exact with ⟨unset, -⟩ | equal
    · exact absurd unset far
    · exact ofLate (by omega)

/-- A successful slashing of one validator leaves that validator slashed, with its key. -/
private theorem processAttesterSlashing_single_slashed {config : Config}
    {checks : SignatureChecks} {turn after : BeaconState preset fork}
    {index : ValidatorIndex} {later : Validator}
    {d1 d2 : AttestationData} {s1 s2 : BLSSignature}
    -- The preset allows one attester or more.
    {attesters : 1 ≤ maxAttesters preset fork} {before : fork < .pq}
    -- The validator `later` is at `index` of `turn`.
    (found : getValidator turn index = .ok later)
    -- The slashing of that validator alone, by two data, succeeds from `turn` to `after`.
    (accepted : processAttesterSlashing config checks turn
      (singleAttesterSlashing index d1 d2 s1 s2 attesters before) = .ok after) :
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

/-- Slashing a key by two signed conflicting data fails when its validator is already slashed. -/
private theorem processAttesterSlashing_single_eq_noneSlashed {config : Config}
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
    -- That validator is already slashed.
    (already : validator.slashed = true)
    -- The preset allows one attester or more, so a list of one index fits.
    (attesters : 1 ≤ maxAttesters preset fork)
    -- The fork is before PQ, while attestations carry a BLS signature.
    (before : fork < .pq) :
    -- The slashing fails with the error that it slashed none of its one candidate.
    processAttesterSlashing config checks state
        (singleAttesterSlashing index first second firstSignature secondSignature attesters
          before) =
      .error (.noneSlashed 1) := by
  subst keyEq
  -- The state reads each fork version and the genesis root of its signature, so the same domain.
  refine processAttesterSlashing_eq_noneSlashed_of_single before rfl rfl conflict found already
    ⟨firstDomain, firstRoot, ?_, firstRooted, firstVerified⟩
    ⟨secondDomain, secondRoot, ?_, secondRooted, secondVerified⟩
  · simp [singleAttesterSlashing, getDomain, windowFirst, rooted, firstDomained, Except.mapError]
  · simp [singleAttesterSlashing, getDomain, windowSecond, rooted, secondDomained, Except.mapError]

/-- In a block that succeeds, the rest of the block after an attester slashing keeps the frame. -/
private theorem frame_after_slashingTurn {config : Config} {checks : SignatureChecks} {fork : Fork}
    {engine : ExecutionEngine preset fork} {advanced turn after final : BeaconState preset fork}
    {block : BeaconBlock preset fork} {j : Nat} {slashing : AttesterSlashing preset fork}
    -- From `advanced`, the block reaches `turn`, the state before its attester slashing at `j`.
    (turned : SlashingTurn config checks engine advanced block j turn)
    -- The attester slashing at position `j` of the block is `slashing`.
    (atJ : block.body.attesterSlashings.data.toList[j]? = some slashing)
    -- That slashing takes `turn` to `after`.
    (slashedOk : processAttesterSlashing config checks turn slashing = .ok after)
    -- The block takes `advanced` to `final`.
    (blockOk : processBlock config checks engine advanced block = .ok final) :
    -- The frame holds from `after` to `final`.
    Frame after final := by
  obtain ⟨run, rfl⟩ := processBlock_ok blockOk
  obtain ⟨input, proposed, started, proposedOk, prefixOk⟩ := turned
  -- The steps before the operations are those of the run, so the operations start there too.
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
  -- The attester slashings split at the position, so the rest of them run from `after`.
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

/-- A block can slash a key of a validator of `x` that is activated and not withdrawable there.

The block may be several epochs after `x`, and at the fork of each vote or the fork after it.

The block is before PQ, while attester slashings carry BLS signatures. -/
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
    -- Take two signatures, which are assumptions, not facts of the run.
    (s1 s2 : BLSSignature)
    -- The first signature is by the key alone, and it verifies on the first signing root.
    (verified1 : checks.fastAggregateVerify #[key] (bytesOfVector r1) s1 = true)
    -- The second signature is by the key alone, and it verifies on the second signing root.
    (verified2 : checks.fastAggregateVerify #[key] (bytesOfVector r2) s2 = true) :
    -- The validator at `index` of `x` is chosen before the block.
    ∃ index validator, (getValidator x.state index = .ok validator ∧
      -- That validator has the key.
      validator.pubkey = key) ∧
      -- Take any block within the limits, applied at `x` at a later slot, at a fork `blockFork`.
      ∀ {blockFork : Fork}
        -- An attester slashing of one validator fits at that fork.
        (attesters : 1 ≤ maxAttesters preset blockFork)
        -- That fork is before PQ, while attester slashings carry BLS signatures.
        (blockBeforePq : blockFork < .pq)
        {engine : ExecutionEngine preset blockFork} {block : BeaconBlock preset blockFork}
        {advanced turn : BeaconState preset blockFork} {j : Nat},
        -- The quotient of the first penalty is not zero at that fork.
        (parameters preset blockFork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0 →
        -- The slots from `x` up to the slot of the block, with their upgrades, reach `advanced`.
        advanceSlotsAcross config checks (block.slot.toNat - x.state.slot.toNat) x =
          .ok ⟨blockFork, advanced⟩ →
        -- The slot of the block is after the slot of `x`.
        x.state.slot.toNat < block.slot.toNat →
        -- In a later epoch, the slots cross epoch ends, and three assumptions apply.
        ((getCurrentEpoch x.state).toNat < block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
          -- The block's epoch is at most the first epoch of the chain plus its number of epochs.
          block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs ∧
          -- No chain fact gives this: at each epoch end, signers stay within the active balance.
          SignersAtEnds config checks x (block.slot.toNat - x.state.slot.toNat) ∧
          -- If unslashed at `x`, the validator's withdrawable epoch there is after the block's.
          (validator.slashed = false →
            block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < validator.withdrawableEpoch.toNat ∧
            -- With no exit at `x`, the block is at most the lookahead and delay epochs after `x`.
            (validator.exitEpoch = FAR_FUTURE_EPOCH →
              block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
                (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
                  config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))) →
        -- The first vote is read at the block's fork.
        (z1.fork = blockFork ∨
          -- Or at the fork before, with its target before the upgrade and not before its start.
          ∃ upgrade, config.nextConsensusFork z1.fork = some (blockFork, upgrade) ∧
            d1.target.epoch < upgrade ∧ z1.state.forkVersions.epoch ≤ d1.target.epoch) →
        -- The second vote is read in the same way.
        (z2.fork = blockFork ∨
          ∃ upgrade, config.nextConsensusFork z2.fork = some (blockFork, upgrade) ∧
            d2.target.epoch < upgrade ∧ z2.state.forkVersions.epoch ≤ d2.target.epoch) →
        -- The steps before its operations and its slashings before `j` succeed, count checks aside.
        SlashingTurn config checks engine advanced block j turn →
        -- The block is within the limits.
        BlockBounded limits block.body →
        -- Its body contains the slashing of that validator by those votes, at a position.
        block.body.attesterSlashings.data.toList[j]? =
          some (singleAttesterSlashing index d1 d2 s1 s2 attesters blockBeforePq) →
        -- At the state those steps reach, a record `later` is at `index`.
        ∃ later, getValidator turn index = .ok later ∧
          -- That record still has the key.
          later.pubkey = key ∧
          -- Either the validator is already slashed there.
          ((later.slashed = true ∧
              -- Then the slashing fails there, at its last check.
              processAttesterSlashing config checks turn
                (singleAttesterSlashing index d1 d2 s1 s2 attesters blockBeforePq) =
                .error (.noneSlashed 1) ∧
              -- The block fails too.
              ∀ after, processBlock config checks engine advanced block ≠ .ok after) ∨
            -- Or the slashing succeeds there.
            ∃ after slashed, processAttesterSlashing config checks turn
                (singleAttesterSlashing index d1 d2 s1 s2 attesters blockBeforePq) = .ok after ∧
              -- Right after that operation, a record `slashed` is at `index`.
              getValidator after index = .ok slashed ∧
              -- That record still has the key.
              slashed.pubkey = key ∧
              -- That record is slashed.
              slashed.slashed = true ∧
              -- If the block succeeds, the record at `index` after it has the key and is slashed.
              ∀ final, processBlock config checks engine advanced block = .ok final →
                ∃ post, getValidator final index = .ok post ∧ post.pubkey = key ∧
                  post.slashed = true) := by
  -- The key names a validator of `x`, activated and not yet withdrawable at its epoch.
  have registry : x.state.RegistryWithinLimit :=
    (RunBounded.size_le holds.bounded).trans (holds.run conditions within).load.1
  obtain ⟨i, validator, found, keyEq, activation, withdrawal⟩ := lifetime
  have numeric := toNat_toUInt64_of_lt registry (Array.getElem?_eq_some_iff.mp found).1
  subst keyEq
  refine ⟨i.toUInt64, validator, ⟨getValidator_eq_ok_iff.mpr (by rwa [numeric]), rfl⟩, ?_⟩
  intro blockFork attesters blockBeforePq engine block advanced turn j penalty advancedOk later
    crossing compat1 compat2 turned bounded atJ
  -- The slots reach the slot of the block, in its epoch.
  obtain ⟨slots⟩ := run_of_advanceSlotsAcross _ advancedOk
  have slotsSteps := slots.chainSteps
  have advancedSlot : advanced.slot.toNat = block.slot.toNat := by
    have := advanceSlotsAcross_slot _ advancedOk
    dsimp only at this
    omega
  have advancedEpoch : (getCurrentEpoch advanced).toNat =
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat, advancedSlot]
  have notBefore : (getCurrentEpoch x.state).toNat ≤
      block.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat x.state]
    exact Nat.div_le_div_right later.le
  -- The steps of the block before the slashing keep the frame, so the key and ordered exits.
  obtain ⟨input, started, frameKept, -, -⟩ := slashingTurn_kept turned
  have frameTurn := (frame_operationsInput started).toFrame.trans frameKept
  have ordered : ExitsOrdered turn := frameTurn.exitsOrdered
    ((advanceSlotsAcross_invariant holds.invariant advancedOk).1.exitsOrdered)
  have prefixTurn : validatorKeys x.state <+: validatorKeys turn :=
    ((validatorKeys_prefix_and_distinct_of_chainSteps slotsSteps (.inl blockBeforePq)).1.trans
      frameTurn.pubkeysPrefix)
  obtain ⟨current, currentFound, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix prefixTurn found
  have epochTurn : getCurrentEpoch turn = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [frameTurn.slot]
  -- In the epoch of `x`, the lifetime gives the three assumptions; later, the premise does.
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
      · -- No epoch ends before the block, so no signers condition applies.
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
        have := getCurrentEpoch_toNat x.state
        omega
      · rw [advancedEpoch, sameEpoch]
        exact UInt64.lt_iff_toNat_lt.mp withdrawal
      · rw [advancedEpoch, sameEpoch]
        omega
    · obtain ⟨bWithin, sEnds, wBound⟩ := crossing (by omega)
      refine ⟨bWithin, sEnds, fun flag => ?_⟩
      obtain ⟨ltW, win⟩ := wBound flag
      exact ⟨advancedEpoch ▸ ltW, fun far => advancedEpoch ▸ win far⟩
  -- Unslashed at the turn, the validator is slashable there.
  have slashableTurn := fun unslashed : current.slashed = false =>
    slashable_of_laterEpoch shared genesis conditions.run.roots.twoSlots found activation slots
      blockBeforePq (advancedEpoch ▸ notBefore) withdrawableBound turned ordered epochTurn
      currentFound unslashed
  -- The turn reads each vote at the version and the genesis root of its signature.
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  obtain ⟨run1⟩ := pair.run1
  obtain ⟨run2⟩ := pair.run2
  have toAdvanced := shared.chainSteps.trans slotsSteps
  have versions1 : advanced.forkVersions.versionAt d1.target.epoch =
      z1.state.forkVersions.versionAt d1.target.epoch := by
    rcases compat1 with same | ⟨upgrade, next, before, start⟩
    · rw [forkVersions_eq_of_fork initialized toAdvanced run1.chainSteps same.symm]
    · exact versionAt_eq_of_nextConsensusFork initialized run1.chainSteps toAdvanced next before
        start
  have versions2 : advanced.forkVersions.versionAt d2.target.epoch =
      z2.state.forkVersions.versionAt d2.target.epoch := by
    rcases compat2 with same | ⟨upgrade, next, before, start⟩
    · rw [forkVersions_eq_of_fork initialized toAdvanced run2.chainSteps same.symm]
    · exact versionAt_eq_of_nextConsensusFork initialized run2.chainSteps toAdvanced next before
        start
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
  · -- Unslashed at the turn, slashing the validator succeeds there.
    right
    have slashable := slashableTurn slashedFlag
    have accepted := processAttesterSlashing_single_eq_slashValidator blockBeforePq pair.conflict
      domained1 rooted1 domained2 rooted2 s1 s2 verified1 verified2 rooted window1 window2
      currentRead currentKey slashable attesters
    have insideTurn : i.toUInt64.toNat < turn.validators.data.size := by
      rw [numeric]
      exact (Array.getElem?_eq_some_iff.mp currentFound).1
    obtain ⟨after, slashed⟩ := slashValidator_total_of_block conditions fits covers withdrawable
      activationIncrement holds penalty advancedOk later turned bounded blockWithin signers
      (.of_fork_lt_pq advancedOk blockBeforePq) atJ (by rfl) insideTurn
    have acceptedOk : processAttesterSlashing config checks turn
        (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters blockBeforePq) = .ok after := by
      rw [accepted, slashed]
      rfl
    obtain ⟨slashedVal, read, slashedKey, flag⟩ :=
      processAttesterSlashing_single_slashed currentRead acceptedOk
    refine ⟨after, slashedVal, acceptedOk, read, slashedKey.trans currentKey, flag, ?_⟩
    -- The rest of a block that succeeds keeps the flag and the key.
    intro final blockOk
    have postFrame := frame_after_slashingTurn turned atJ acceptedOk blockOk
    obtain ⟨post, postFound, postSlashed⟩ := (SlashedPersistence.of_frame postFrame)
      i.toUInt64.toNat slashedVal (getValidator_eq_ok_iff.mp read) flag
    obtain ⟨post', postFound', postKey⟩ := validators_getElem?_of_validatorKeys_prefix
      postFrame.pubkeysPrefix (getValidator_eq_ok_iff.mp read)
    rw [postFound, Option.some.injEq] at postFound'
    subst postFound'
    exact ⟨post, getValidator_eq_ok_iff.mpr postFound,
      postKey.trans (slashedKey.trans currentKey), postSlashed⟩
  · -- Already slashed at the turn, the slashing fails at its last check, and so does the block.
    left
    have failed := processAttesterSlashing_single_eq_noneSlashed pair.conflict
      domained1 rooted1 domained2 rooted2 s1 s2 verified1 verified2 rooted window1 window2
      currentRead currentKey slashedFlag attesters blockBeforePq
    have rejected : ∀ after, processAttesterSlashing config checks turn
        (singleAttesterSlashing i.toUInt64 d1 d2 s1 s2 attesters blockBeforePq) ≠ .ok after := by
      intro after ok
      rw [failed] at ok
      cases ok
    exact ⟨rfl, failed, processBlock_ne_ok_of_processAttesterSlashing turned atJ rejected⟩

end EthLib.Consensus.DirectSafety
