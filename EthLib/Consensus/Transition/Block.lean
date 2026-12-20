module

public import EthLib.Consensus.Containers.Block
public import EthLib.Consensus.Transition.Basic

/-!
# `Consensus.Transition.Block`

The first steps of a block: its header, its RANDAO reveal and its vote on the deposit contract.

Also the slashings of proposers and attesters, and the check of the block signature.

The rules are those of Phase 0, which no later fork changes up to Fulu.

Gloas also rejects an indexed attestation with more indices than one slot can hold.

[EIP-7688] asks for such a check on each list that it makes progressive.

[EIP-7688]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7688.md#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz.SszType Cryptography.Xmss Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork}

/-- The state after the header of a block. -/
def processBlockHeader (state : BeaconState preset fork) (block : BeaconBlock preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  -- The block is at the slot of the state.
  ensure (block.slot = state.slot) (.slotMismatch block.slot state.slot)
  -- The block is newer than the latest block header.
  ensure (state.latestBlockHeader.slot < block.slot)
    (.notNewer block.slot state.latestBlockHeader.slot)
  -- Its proposer index is that of the proposer of the slot.
  let proposer ← liftAccessor (getBeaconProposerIndex state)
  ensure (block.proposerIndex = proposer) (.wrongProposer block.proposerIndex proposer)
  -- Its parent root is the root of the latest block header.
  let parentRoot ← liftSsz (hashTreeRoot state.latestBlockHeader)
  ensure (block.parentRoot = parentRoot) (.wrongParent block.parentRoot parentRoot)
  let bodyRoot ← liftSsz (hashTreeRoot block.body)
  -- Its proposer is not slashed.
  --
  -- The rule checks this after it replaces the header.
  --
  -- The header holds no validator, so the order changes nothing.
  let validator ← liftAccessor (getValidator state block.proposerIndex)
  ensure (validator.slashed = false) (.proposerSlashed block.proposerIndex)
  -- The header of the block becomes the latest one, with the root of its body.
  --
  -- Its state root stays 32 zero bytes until the next slot caches it.
  return { state with
    latestBlockHeader :=
      { slot := block.slot, proposerIndex := block.proposerIndex, parentRoot := block.parentRoot,
        stateRoot := Vector.replicate 32 0, bodyRoot } }

/-- Whether the RANDAO reveal of a body is valid for a validator, at the slot of a state.

Before PQ it is the proposer's BLS signature of the current epoch, under the RANDAO domain.

From PQ it is the proposer's VRF reveal of the slot, under its VRF root. -/
def randaoRevealValid (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork) (proposer : Validator) :
    Except TransitionError Bool :=
  if before : fork < .pq then do
    -- Before PQ: the signature of the current epoch `e`, under the RANDAO domain.
    let domain ← liftAccessor (getDomain config state DOMAIN_RANDAO)
    let signingRoot ← liftSsz (computeSigningRoot (getCurrentEpoch state) domain)
    return checks.verify proposer.pubkey (bytesOfVector signingRoot) (body.randaoReveal before)
  -- From PQ: the reveal opens the leaf of the slot under the VRF root of the proposer.
  else return isValidVrfProof proposer.vrfRoot state.slot (body.vrfReveal (Nat.le_of_not_lt before))

/-- The mix that the RANDAO reveal of a body makes of the mix of the epoch. -/
def BeaconBlockBody.mixReveal (body : BeaconBlockBody preset fork) (mix : Bytes32) : Bytes32 :=
  -- Before PQ: the mix XOR the SHA-256 hash of the reveal.
  if before : fork < .pq then
    Vector.zipWith (· ^^^ ·) mix
      (Cryptography.Hash.Sha256.hash32 (bytesOfVector (body.randaoReveal before)))
  -- From PQ: `SHA-256(mix || secret || DOMAIN_RANDAO)`.
  --
  -- The secret is that of the slot that the reveal opens.
  else
    let secret := (body.vrfReveal (Nat.le_of_not_lt before))[0]
    Cryptography.Hash.Sha256.hash32
      (bytesOfVector mix ++ bytesOfVector secret ++ bytesOfVector DOMAIN_RANDAO)

/-- The state after the RANDAO reveal of a block.

From PQ the reveal is a VRF reveal of the slot, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
-/
def processRandao (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) : Except TransitionError (BeaconState preset fork) := do
  -- The current epoch `e` and the proposer of the slot.
  let epoch := getCurrentEpoch state
  let index ← liftAccessor (getBeaconProposerIndex state)
  let proposer ← liftAccessor (getValidator state index)
  -- The reveal is valid for the proposer.
  let valid ← randaoRevealValid config checks state body proposer
  ensure (valid = true) (.invalidRandaoReveal index epoch)
  -- The reveal is mixed into the mix of `e`.
  let mix ← liftAccessor (getRandaoMix state epoch)
  let mix := body.mixReveal mix
  -- It is entry `e mod EPOCHS_PER_HISTORICAL_VECTOR` of the mixes.
  let randaoMixes ← liftAccessor (writeCircularRooted state.randaoMixes epoch mix)
  return { state with randaoMixes }

/-- The state after the vote of a block on the deposit contract.

The step exists only before Heze, which removes the vote. -/
def processEth1Data (before : fork < .hegota) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) : Except TransitionError (BeaconState preset fork) := do
  -- The vote `v` of the block joins the votes of the period.
  let vote := body.eth1Data before
  let votes := (state.eth1DataVotes before).data.push vote
  -- The list holds at most one vote per slot of the period, so a vote past it is an error.
  if bound : votes.size ≤ preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat
  then
    -- The period has `EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH` slots.
    let slots ← liftAccessor (liftArith
      (mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH))
    let state := { state with eth1DataVotes := fun _ => ⟨votes, bound⟩ }
    -- `v` wins once twice its count of votes exceeds the slots of the period.
    if slots.toNat < votes.count vote * 2 then
      return { state with eth1Data := fun _ => vote }
    else return state
  else throw (.tooManyEth1Votes votes.size
    (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat))

/-- Whether Casper FFG forbids a validator to sign both votes.

These are the two slashing conditions of [Casper FFG], §2.

The votes link `s_1` to `t_1` and `s_2` to `t_2`.

[Casper FFG]: https://arxiv.org/abs/1710.09437v4
-/
def isSlashableAttestationData (data1 data2 : AttestationData) : Bool :=
  -- A double vote: two different attestation data with `t_1 = t_2`, heights being epochs here.
  --
  -- The data hold the head vote too, so one link with two heads is a double vote here.
  --
  -- A surround vote: `s_1 < s_2` and `t_2 < t_1`.
  --
  -- So the first vote surrounds the second, and this clause fails with the two swapped.
  --
  -- The paper's surround also has `s_2 < t_2`, which this rule does not ask.
  (data1 != data2 && data1.target.epoch == data2.target.epoch) ||
    (data1.source.epoch < data2.source.epoch && data2.target.epoch < data1.target.epoch)

/-- Whether an indexed attestation is valid.

Before PQ its signature is the aggregate BLS signature of its validators on its data.

From PQ its STARK proof proves one statement: the leanXMSS keys of its validators, in order.

The message of that statement is the signing root of its data.

[EIP-8530][eip-8530] describes the proofs that replace the signatures.

An index that names no validator is an error.

The keys and the domain come from the state, read at its own fork, which may differ.

The domain takes the fork versions of that state, as the source's domain does.

EthLib's choice: from PQ, a state before PQ gives the zero leanXMSS key.

The proof is checked against that key.

The source reads that key unguarded, so it leaves that case open.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def isValidIndexedAttestation (config : Config) (checks : SignatureChecks) {stateFork : Base.Fork}
    (state : BeaconState preset stateFork) (attestation : IndexedAttestation preset fork) :
    Except TransitionError Bool := do
  let indices := attestation.attestingIndices.data.toList
  -- The indices are nonempty and strictly increasing: sorted, with each index once.
  --
  -- Their type bounds their count, so decoding has checked it.
  if indices = [] ∨ indices ≠ sortedSet indices then
    return false
  else if before : fork < .pq then
    -- The public keys of the validators at the indices, in order.
    let pubkeys ← indices.toArray.mapM fun index => do
      return (← liftAccessor (getValidator state index)).pubkey
    -- The domain of attesters at the target epoch of the data.
    let domain ← liftAccessor
      (getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch))
    -- The signature is their aggregate signature of the data, which FastAggregateVerify checks.
    let signingRoot ← liftSsz (computeSigningRoot attestation.data domain)
    return checks.fastAggregateVerify pubkeys (bytesOfVector signingRoot)
      (attestation.signature before)
  else
    -- From PQ: the leanXMSS keys of the validators at the indices, in order.
    let pubkeys ← indices.toArray.mapM fun index => do
      return (← liftAccessor (getValidator state index)).xmssPubkey
    -- The domain of attesters at the target epoch of the data.
    let domain ← liftAccessor
      (getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch))
    -- The proof proves the one statement of those keys on the signing root of the data.
    let signingRoot ← liftSsz (computeSigningRoot attestation.data domain)
    return checks.xmss.verifyAggregates #[{ pubkeys, message := padToMessage signingRoot }]
      ⟨(attestation.proof (Nat.le_of_not_lt before)).data⟩

/-- From PQ: the statements that the signatures of an attestation prove, cut from a given shuffle.

There is one statement for each committee of the attestation, in increasing order of index.

It holds the leanXMSS keys of the attesters of that committee, in committee order.

Its message is the signing root of the data, under the domain of attesters at the target epoch.

A STARK proof states the signatures of these statements; [EIP-8530][eip-8530] describes the proofs.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def attestationStatementsOf (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (attestation : Attestation preset fork) (perSlot : UInt64)
    (active : Array ValidatorIndex) (shuffled : Array UInt64) :
    Except TransitionError (Array XMSSAggregateStatement) := do
  -- The message: the signing root of the data, under the domain of attesters at its target epoch.
  let domain ← liftAccessor
    (getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch))
  -- leanXMSS signs the root padded to 40 bytes.
  let message := padToMessage (← liftSsz (computeSigningRoot attestation.data domain))
  -- The attesters of each committee of the committee bits, in order, its bits after the others.
  let committees := getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq))
  let groups ← liftAccessor (committeesAttesterGroupsOf preset attestation.data.slot
    attestation.aggregationBits.bits perSlot active shuffled committees 0)
  -- Each committee gives the leanXMSS keys of its attesters, with the message.
  groups.toArray.mapM fun group => do
    let pubkeys ← group.toArray.mapM fun index => do
      return (← liftAccessor (getValidator state index)).xmssPubkey
    return { pubkeys, message }

/-- From PQ: the statements that the signatures of an attestation prove.

The committees share one shuffle of the epoch of the slot, computed once.

An attestation that names no committee computes no shuffle. -/
def getAttestationStatements (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (attestation : Attestation preset fork) :
    Except TransitionError (Array XMSSAggregateStatement) := do
  -- The rule reads no committee for an empty list, so it reads no shuffle either.
  if getCommitteeIndices (attestation.committeeBits (Nat.le_trans (by decide) pq)) = [] then
    -- No committee is cut, so the count, the active validators and the shuffle go unread.
    attestationStatementsOf config state pq attestation 0 #[] #[]
  else
    -- The active validators, the shuffle and the count of committees per slot of the epoch.
    let epoch := computeEpochAtSlot preset attestation.data.slot
    let (active, shuffled) ← liftAccessor (attesterShuffle state epoch)
    attestationStatementsOf config state pq attestation
      (getCommitteeCountPerSlot config state epoch) active shuffled

/-- The check that a signed header is signed by a signer, in the epoch of its slot.

The signer has a BLS key and a leanXMSS key, and the fork reads one of them. -/
def checkHeaderSignature (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (pubkey : BLSPubkey) (xmssPubkey : XMSSPubkey)
    (signed : SignedBeaconBlockHeader fork) : Except TransitionError Unit := do
  -- The domain of proposers at the epoch of the slot of the header.
  let domain ← liftAccessor (getDomain config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset signed.message.slot)))
  -- The signature of the header verifies under the key: BLS before PQ, leanXMSS from PQ.
  let signingRoot ← liftSsz (computeSigningRoot signed.message domain)
  ensure (checks.verifyAt pubkey xmssPubkey signingRoot signed.signature signed.xmssSignature =
      true)
    (.invalidHeaderSignature signed.message.proposerIndex signingRoot)

/-- The state after a proposer slashing. -/
def processProposerSlashing (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (slashing : ProposerSlashing fork) :
    Except TransitionError (BeaconState preset fork) := do
  let header1 := slashing.signedHeader1.message
  let header2 := slashing.signedHeader2.message
  -- The two headers have one slot.
  ensure (header1.slot = header2.slot) (.headerSlotsDiffer header1.slot header2.slot)
  -- They have one proposer.
  ensure (header1.proposerIndex = header2.proposerIndex)
    (.headerProposersDiffer header1.proposerIndex header2.proposerIndex)
  -- They differ.
  ensure (header1 ≠ header2) (.sameHeaders header1.slot header1.proposerIndex)
  -- The proposer is slashable in the current epoch.
  let proposer ← liftAccessor (getValidator state header1.proposerIndex)
  ensure (isSlashableValidator proposer (getCurrentEpoch state) = true)
    (.notSlashable header1.proposerIndex)
  -- The proposer signed both headers.
  checkHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
    slashing.signedHeader1
  checkHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
    slashing.signedHeader2
  -- The proposer is slashed.
  liftAccessor (slashValidator config state header1.proposerIndex)

/-- One step of an attester slashing: slash a validator if it may be slashed, and record it.

The flag records whether a step has slashed a validator. -/
def slashIfSlashable (config : Config) (step : BeaconState preset fork × Bool)
    (index : ValidatorIndex) : Except TransitionError (BeaconState preset fork × Bool) := do
  let (state, slashedAny) := step
  -- A validator slashable in the current epoch is slashed, and the flag is set.
  if isSlashableValidator (← liftAccessor (getValidator state index)) (getCurrentEpoch state) then
    return (← liftAccessor (slashValidator config state index), true)
  else return (state, slashedAny)

/-- The validators in both attestations of an attester slashing, in increasing order. -/
def slashingIndices (slashing : AttesterSlashing preset fork) : List ValidatorIndex :=
  -- The intersection of the two sets of indices, sorted.
  let second := slashing.attestation2.attestingIndices.data.toList
  sortedSet (slashing.attestation1.attestingIndices.data.toList.filter (· ∈ second))

/-- The state after an attester slashing. -/
def processAttesterSlashing (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (slashing : AttesterSlashing preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  let data1 := slashing.attestation1.data
  let data2 := slashing.attestation2.data
  -- Casper FFG forbids a validator to sign both data.
  ensure (isSlashableAttestationData data1 data2 = true)
    (.notSlashableData data1.source.epoch data1.target.epoch data2.source.epoch
      data2.target.epoch)
  -- Both indexed attestations are valid.
  let valid1 ← isValidIndexedAttestation config checks state slashing.attestation1
  ensure (valid1 = true) (.invalidIndexedAttestation 1)
  let valid2 ← isValidIndexedAttestation config checks state slashing.attestation2
  ensure (valid2 = true) (.invalidIndexedAttestation 2)
  -- Each validator in both that is slashable is slashed, in increasing order of index.
  let candidates := slashingIndices slashing
  let (state, slashedAny) ← candidates.foldlM (slashIfSlashable config) (state, false)
  -- At least one validator was slashed.
  ensure (slashedAny = true) (.noneSlashed candidates.length)
  return state

/-- Whether a signed block carries the signature of its proposer, in the current epoch. -/
def verifyBlockSignature (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedBeaconBlock preset fork) :
    Except TransitionError Bool := do
  -- The key of the proposer that the block names, and the domain of proposers at the current epoch.
  let proposer ← liftAccessor (getValidator state signed.message.proposerIndex)
  let domain ← liftAccessor (getDomain config state DOMAIN_BEACON_PROPOSER)
  -- The signature of the block verifies under that key: BLS before PQ, leanXMSS from PQ.
  let signingRoot ← liftSsz (computeSigningRoot signed.message domain)
  return checks.verifyAt proposer.pubkey proposer.xmssPubkey signingRoot signed.signature
    signed.xmssSignature

end EthLib.Consensus
