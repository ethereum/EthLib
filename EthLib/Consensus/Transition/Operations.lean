module

public import EthLib.Consensus.Participation
public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Consensus.Transition.Block
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.Preregistrations
public import EthLib.Consensus.Transition.Requests
public import EthLib.Consensus.Transition.Withdrawals
public import EthLib.Serialization.Ssz.Merkle.Branch

/-!
# `Consensus.Transition.Operations`

The operations of a block: slashings, attestations, deposits and voluntary exits.

From Capella a block also changes BLS credentials to addresses.

From Electra the requests of the execution layer follow: deposits, withdrawals and consolidations.

A block runs them in that order, each kind in the order of the block.

Before Altair an attestation joins the pending attestations of its target epoch.

From Altair it sets the participation flags of its attesters, and pays the proposer for new flags.

A deposit must lie in the deposit tree that the chain has agreed on, at the next deposit index.

A deposit to a new key adds a validator if its signature is valid, and else changes nothing.

A deposit to a known key adds to the balance of that validator.

From Electra the amount of a deposit waits in a queue instead.

A deposit that the execution layer requests waits there too.

A voluntary exit starts the exit of an active validator that has been active for long enough.

From Electra its validator must have no pending partial withdrawal.

Where a later fork changes a rule, the step fails as not yet specified there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-! ## Attestations -/

/-- Before Electra, the bits of an attestation fit the bits of a pending attestation. -/
theorem aggregationBits_size_le (attestation : Attestation preset fork)
    (before : fork < .pectra) :
    attestation.aggregationBits.bits.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  have bound := attestation.aggregationBits.bound (Nat.lt_trans before (by decide))
  have notElectra : ¬Fork.pectra ≤ fork := fun le =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before le)
  simpa [maxAttesters, notElectra] using bound

/-- Before Altair: the state with a pending attestation appended to those of an epoch.

The epoch is the current one when the flag is set, and the previous one otherwise.

A list at its limit is an error. -/
def recordPendingAttestation (state : BeaconState preset fork) (before : fork < .altair)
    (current : Bool) (pending : PendingAttestation preset) :
    Except TransitionError (BeaconState preset fork) :=
  -- The pending attestations of the current epoch, or else of the previous one.
  let list := if current then state.currentEpochAttestations before
    else state.previousEpochAttestations before
  -- The list holds at most `MAX_ATTESTATIONS * SLOTS_PER_EPOCH` of them.
  if fits : list.data.size < preset.MAX_ATTESTATIONS.toNat * preset.SLOTS_PER_EPOCH.toNat then
    let list : SszList (PendingAttestation preset) _ :=
      ⟨list.data.push pending, by simp only [Array.size_push]; omega⟩
    if current then .ok { state with currentEpochAttestations := fun _ => list }
    else .ok { state with previousEpochAttestations := fun _ => list }
  else .error (.tooManyPendingAttestations list.data.size
    (preset.MAX_ATTESTATIONS.toNat * preset.SLOTS_PER_EPOCH.toNat))

/-- From Altair: one flag of one attester, set if the attestation earns it and it is not yet set.

A newly set flag adds the attester's base reward times the flag's weight to the numerator. -/
def addFlagReward (state : BeaconState preset fork) (total : Gwei) (earned : List UInt64)
    (index : ValidatorIndex) (step : ParticipationFlags × Gwei)
    (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    Except TransitionError (ParticipationFlags × Gwei) := do
  let (flags, numerator) := step
  let flagIndex := flag.val.toUInt64
  -- A flag that the attestation earns and that the attester does not hold yet is set.
  --
  -- It adds `b * w` to the numerator, for the base reward `b` and the weight `w` of the flag.
  if flagIndex ∈ earned ∧ hasFlag flags flagIndex = false then
    let reward ← liftAccessor (getBaseReward state total index)
    let weighted ← liftAccessor (liftArith (mulChecked reward PARTICIPATION_FLAG_WEIGHTS[flag]))
    return (addFlag flags flagIndex, ← liftAccessor (liftArith (addChecked numerator weighted)))
  else return (flags, numerator)

/-- From Altair: the flags of the epoch with those of one attester set, and the numerator. -/
def addAttesterFlags (state : BeaconState preset fork) (total : Gwei) (earned : List UInt64)
    (step : EpochParticipation preset fork × Gwei) (index : ValidatorIndex) :
    Except TransitionError (EpochParticipation preset fork × Gwei) := do
  let (participation, numerator) := step
  if inside : index.toNat < participation.data.size then
    -- Each flag in order of index.
    let (flags, numerator) ← (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
      (addFlagReward state total earned index) (participation.data[index.toNat], numerator)
    return (⟨participation.data.set index.toNat flags inside,
      fun before => by simpa using participation.bound before⟩, numerator)
  else throw (.accessor (.indexOutOfRange index))

/-- From Altair: the state with the flags of the current epoch, or else of the previous epoch.
-/
def setEpochParticipation (state : BeaconState preset fork) (current : Bool)
    (participation : EpochParticipation preset fork) : BeaconState preset fork :=
  if current then { state with currentEpochParticipation := fun _ => participation }
  else { state with previousEpochParticipation := fun _ => participation }

/-- Before Deneb: an attestation must be included at most one epoch after its slot.

A 64-bit overflow of that last slot is an error.

From Deneb there is no such bound, as [EIP-7045] says, and nothing is computed.

[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#specification
-/
def checkInclusionDeadline (state : BeaconState preset fork) (slot : Slot) :
    Except TransitionError Unit :=
  -- Before Deneb the slot of the state is at most `s + SLOTS_PER_EPOCH`, for the slot `s` given.
  if fork < .dencun then do
    let latest ← liftAccessor (liftArith (addChecked slot preset.SLOTS_PER_EPOCH))
    ensure (state.slot ≤ latest) (.attestationTooLate slot state.slot)
  else pure ()

/-- From Electra: the total size of some committees of a slot, each with an attester.

The committees are cut from the given active validators and shuffle.

Each index must be below the given bound.

Each committee is cut with the given count of committees per slot. -/
def attestationCommitteesSizeOf (preset : Preset) (slot : Slot) (bits : Array Bool)
    (count perSlot : UInt64) (active : Array ValidatorIndex) (shuffled : Array UInt64) :
    List CommitteeIndex → Nat → Except TransitionError Nat
  | [], offset => pure offset
  | index :: rest, offset => do
    -- Each committee index is below the count of committees per slot.
    ensure (index < count) (.committeeIndexOutOfRange index count)
    -- Member `i` of the committee attests when bit `o + i` is set, for the offset `o`.
    let committee ← liftAccessor (beaconCommitteeOf preset slot index perSlot active shuffled)
    let attesters ← liftAccessor (committeeAttesters bits offset committee)
    -- The committee has at least one attester.
    ensure (attesters ≠ []) (.noCommitteeAttester index)
    -- The offset grows by the size of the committee.
    attestationCommitteesSizeOf preset slot bits count perSlot active shuffled rest
      (offset + committee.size)

/-- From Electra: the total size of some committees of a slot, each with an attester.

The bits must reach past each committee, else the attestation is invalid.

The committees share one shuffle of the active validators, computed once for the list.

A list that names no committee computes no shuffle. -/
def attestationCommitteesSize (config : Config) (state : BeaconState preset fork)
    (data : AttestationData) (bits : Array Bool) :
    List CommitteeIndex → Nat → Except TransitionError Nat
  | [], offset => pure offset
  | index :: rest, offset => do
    let count ← liftAccessor (getCommitteeCountPerSlotChecked config state data.target.epoch)
    -- A first index out of range fails here, before the shuffle is computed.
    ensure (index < count) (.committeeIndexOutOfRange index count)
    let epoch := computeEpochAtSlot preset data.slot
    let (active, shuffled) ← liftAccessor (attesterShuffle state epoch)
    -- The walk checks the first index again, and that check never fails.
    attestationCommitteesSizeOf preset data.slot bits count
      (getCommitteeCountPerSlot config state epoch) active shuffled (index :: rest) offset

/-- The check that an attestation has one bit for each member of its committees.

From Electra its committee bits name the committees, as [EIP-7549] specifies.

From Gloas its index is its vote on the payload, as [EIP-7732] specifies.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#state-transition
-/
def checkAttestationCommittees (config : Config) (state : BeaconState preset fork)
    (attestation : Attestation preset fork) : Except TransitionError Unit := do
  let data := attestation.data
  let bits := attestation.aggregationBits.bits
  if electra : .pectra ≤ fork then
    -- From Gloas the index is 0 or 1, its vote on the payload, as EIP-7732 specifies.
    if .glamsterdam ≤ fork then ensure (data.index < 2) (.attestationIndexAboveOne data.index)
    -- In Electra and Fulu the index is 0, as EIP-7549 specifies.
    else ensure (data.index = 0) (.attestationIndexNotZero data.index)
    -- The committees that the committee bits name, in increasing order, each with an attester.
    let size ← attestationCommitteesSize config state data bits
      (getCommitteeIndices (attestation.committeeBits electra)) 0
    -- The aggregation bits number the members of those committees together.
    ensure (bits.size = size) (.aggregationBitsLength bits.size size)
  else
    -- Before Electra the index names one committee of the slot.
    let count ← liftAccessor (getCommitteeCountPerSlotChecked config state data.target.epoch)
    ensure (data.index < count) (.committeeIndexOutOfRange data.index count)
    -- The aggregation bits number its members.
    let committee ← liftAccessor (getBeaconCommittee config state data.slot data.index)
    ensure (bits.size = committee.size) (.aggregationBitsLength bits.size committee.size)

/-- From Gloas: the position of the pending payment of the block at a slot.

A slot of the current epoch pays in the second half, and a slot of the previous epoch in the first.
-/
def attestationPaymentPosition (preset : Preset) (current : Bool) (slot : Slot) : Nat :=
  -- For the slot `s` and `P = SLOTS_PER_EPOCH`: `P + s mod P` in the current epoch, else `s mod P`.
  ((if current then preset.SLOTS_PER_EPOCH else 0) + slot % preset.SLOTS_PER_EPOCH).toNat

/-- From Gloas: the weight of a payment after the attesters of an attestation.

A sum that reaches `2^64` is an error. -/
def addPaymentWeight (state : BeaconState preset fork)
    (before after : EpochParticipation preset fork) (weight : Gwei) (index : ValidatorIndex) :
    Except TransitionError Gwei := do
  let some old := before.data[index.toNat]? | throw (.accessor (.indexOutOfRange index))
  let some new := after.data[index.toNat]? | throw (.accessor (.indexOutOfRange index))
  -- An attester adds its effective balance if it had no flag in the epoch and now has one.
  --
  -- This compares the flags before and after the attestation, instead of tracking new flags.
  if old = 0 ∧ new ≠ old then
    let validator ← liftAccessor (getValidator state index)
    liftAccessor (liftArith (addChecked weight validator.effectiveBalance))
  else return weight

/-- From Gloas: the state with the payment of an attested block weighed by its new attesters.

An attestation for another slot, or a payment of 0, leaves the weight unchanged. -/
def recordPaymentWeight (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (data : AttestationData) (current : Bool) (before after : EpochParticipation preset fork)
    (attesters : List ValidatorIndex) : Except TransitionError (BeaconState preset fork) := do
  -- The pending payment of the block at the slot of the attestation.
  let position := attestationPaymentPosition preset current data.slot
  let payments := state.builderPendingPayments gloas
  if inside : position < payments.elements.size then
    let payment := payments[position]
    -- Only an attestation for the block of its own slot weighs, and only for a positive amount.
    let sameSlot ← liftAccessor (isAttestationSameSlot state data)
    let weight ← (if sameSlot ∧ 0 < payment.withdrawal.amount then
        attesters.foldlM (addPaymentWeight state before after) payment.weight
      else pure payment.weight)
    let payments := payments.set position { payment with weight } inside
    return { state with builderPendingPayments := fun _ => payments }
  else throw (.accessor (.paymentIndexOutOfRange position.toUInt64))

/-- From Altair: the state after an attestation.

Before Deneb it must be included at most one epoch after its slot, which [EIP-7045] removes.

From Gloas the payload vote and the weight of the builder payment follow [EIP-7732].

[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#specification
[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
-/
def processAttestationAltair (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (attestation : Attestation preset fork)
    (altair : .altair ≤ fork) (parentSlot : Slot) :
    Except TransitionError (BeaconState preset fork) := do
    let data := attestation.data
    let currentEpoch := getCurrentEpoch state
    -- The target epoch is the previous or the current epoch.
    ensure (data.target.epoch = getPreviousEpoch state ∨ data.target.epoch = currentEpoch)
      (.attestationTargetNotRecent data.target.epoch currentEpoch)
    -- It is the epoch of the slot of the attestation.
    ensure (data.target.epoch = computeEpochAtSlot preset data.slot)
      (.attestationTargetNotSlotEpoch data.target.epoch (computeEpochAtSlot preset data.slot))
    -- The attestation is included at least the least delay of the fork after its slot.
    let earliest ←
      liftAccessor (liftArith (addChecked data.slot (minAttestationInclusionDelay preset fork)))
    ensure (earliest ≤ state.slot) (.attestationTooEarly data.slot state.slot)
    -- Before Deneb, at most one epoch after it.
    checkInclusionDeadline state data.slot
    -- It has one bit for each member of its committees.
    checkAttestationCommittees config state attestation
    -- The flags that its source, target and head earn at its inclusion delay.
    --
    -- From Gloas the head flag also needs the payload vote to match at the parent slot.
    --
    -- A source that is not the justified checkpoint is an error here.
    let earned ← liftAccessor
      (getAttestationParticipationFlagIndices state data (state.slot - data.slot) parentSlot)
    -- Before PQ its signature is the aggregate signature of its attesters.
    --
    -- From PQ it carries none, and the proof of the block shows the signatures of its attesters.
    if before : fork < .pq then
      let indexed ←
        liftAccessor (getIndexedAttestation config state attestation (.absent before))
      let valid ← isValidIndexedAttestation config checks state indexed
      ensure (valid = true) (.invalidAttestation data.slot indexed.attestingIndices.data.size)
    -- The flags of the epoch of the target.
    let current := data.target.epoch == currentEpoch
    let participation := if current then state.currentEpochParticipation altair
      else state.previousEpochParticipation altair
    -- Each attester gets the flags it earned, and the numerator `n` sums the rewards of new flags.
    let total ← liftAccessor (getTotalActiveBalance state)
    let attesters ← liftAccessor (getAttestingIndices config state attestation)
    let (updated, numerator) ←
      attesters.foldlM (addAttesterFlags state total earned) (participation, 0)
    let state := setEpochParticipation state current updated
    -- `d = floor((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)`.
    --
    -- The proposer earns `floor(n / d)`.
    let denominator := (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT
    let proposer ← liftAccessor (getBeaconProposerIndex state)
    let state ← liftAccessor (increaseBalance state proposer (numerator / denominator))
    -- From Gloas the new attesters of a vote for the block of its slot weigh its builder payment.
    --
    -- It runs after the proposer reward, which writes another field, so the result is the same.
    if gloas : .glamsterdam ≤ fork then
      recordPaymentWeight state gloas data current participation updated attesters
    else pure state

/-- The state after an attestation.

A 64-bit overflow is an error.

From Gloas the slot of the parent block decides the payload vote. -/
def processAttestation (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (parentSlot : Slot) (attestation : Attestation preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  -- From Altair the rule records participation flags.
  if altair : .altair ≤ fork then
    processAttestationAltair config checks state attestation altair parentSlot
  else do
    have before : fork < .altair := Nat.lt_of_not_le altair
    let data := attestation.data
    let currentEpoch := getCurrentEpoch state
    -- The target epoch is the previous or the current epoch, and the epoch of the slot.
    ensure (data.target.epoch = getPreviousEpoch state ∨ data.target.epoch = currentEpoch)
      (.attestationTargetNotRecent data.target.epoch currentEpoch)
    ensure (data.target.epoch = computeEpochAtSlot preset data.slot)
      (.attestationTargetNotSlotEpoch data.target.epoch (computeEpochAtSlot preset data.slot))
    -- The inclusion delay is at least `MIN_ATTESTATION_INCLUSION_DELAY` and at most an epoch.
    let earliest ←
      liftAccessor (liftArith (addChecked data.slot preset.MIN_ATTESTATION_INCLUSION_DELAY))
    ensure (earliest ≤ state.slot) (.attestationTooEarly data.slot state.slot)
    let latest ← liftAccessor (liftArith (addChecked data.slot preset.SLOTS_PER_EPOCH))
    ensure (state.slot ≤ latest) (.attestationTooLate data.slot state.slot)
    -- The index names a committee of the slot, and the bits number its members.
    let count ← liftAccessor (getCommitteeCountPerSlotChecked config state data.target.epoch)
    ensure (data.index < count) (.committeeIndexOutOfRange data.index count)
    let committee ← liftAccessor (getBeaconCommittee config state data.slot data.index)
    let bits := attestation.aggregationBits.bits
    ensure (bits.size = committee.size) (.aggregationBitsLength bits.size committee.size)
    -- The pending attestation keeps its bits, its data, its inclusion delay and the proposer.
    let proposer ← liftAccessor (getBeaconProposerIndex state)
    let pending : PendingAttestation preset :=
      ⟨⟨bits, aggregationBits_size_le attestation (Nat.lt_trans before (by decide))⟩, data,
        state.slot - data.slot, proposer⟩
    -- The source is the justified checkpoint that the state holds for the target epoch.
    let current := data.target.epoch == currentEpoch
    let justified :=
      if current then state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint
    ensure (data.source = justified)
      (.wrongAttestationSource data.source.epoch data.source.root justified.epoch justified.root)
    -- It joins the pending attestations of the target epoch.
    let updated ← recordPendingAttestation state before current pending
    -- Its signature is then the aggregate signature of the members whose bit is set.
    let indexed ← liftAccessor
      (getIndexedAttestation config updated attestation (.absent (Nat.lt_trans before (by decide))))
    let valid ← isValidIndexedAttestation config checks updated indexed
    ensure (valid = true) (.invalidAttestation data.slot indexed.attestingIndices.data.size)
    return updated

/-! ## Deposits -/

/-- From PQ: the VRF root and the exit and withdrawable epochs of the validator a deposit creates.

Before PQ the root is not read, and both epochs are `FAR_FUTURE_EPOCH`.

The exit comes no later than the withdrawal. -/
structure DepositExtras where
  /-- From PQ: the VRF root of the validator. -/
  vrfRoot : Root
  /-- The exit epoch of the validator. -/
  exitEpoch : Epoch
  /-- The withdrawable epoch of the validator. -/
  withdrawableEpoch : Epoch
  /-- The exit comes no later than the withdrawal. -/
  ordered : exitEpoch ≤ withdrawableEpoch

/-- The extras of a validator that neither exits nor withdraws, with a zero VRF root. -/
def DepositExtras.none : DepositExtras :=
  ⟨ZERO_HASH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, UInt64.le_refl _⟩

/-- The validator that a deposit creates.

From Electra the largest effective balance depends on its credentials, as [EIP-7251] specifies.

From PQ the key is the request form of the leanXMSS key, and the extras give the VRF root.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/
def getValidatorFromDeposit (preset : Preset) (fork : Base.Fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (extras : DepositExtras := .none) :
    Validator :=
  -- It is not slashed.
  --
  -- Its eligibility and activation epochs are `FAR_FUTURE_EPOCH`, and the extras give the others.
  --
  -- From PQ its key is the request form of the leanXMSS key that the deposit names.
  let validator : Validator :=
    { pubkey := depositRegistryKey fork pubkey, withdrawalCredentials, effectiveBalance := 0
      slashed := false
      activationEligibilityEpoch := FAR_FUTURE_EPOCH, activationEpoch := FAR_FUTURE_EPOCH
      exitEpoch := extras.exitEpoch, withdrawableEpoch := extras.withdrawableEpoch
      -- Before PQ the PQ fields are zero; from PQ the key field carries the leanXMSS key.
      xmssPubkey :=
        if .pq ≤ fork then computeDepositPubkey pubkey.bytes else Validator.zeroXmssPubkey
      vrfRoot := if .pq ≤ fork then extras.vrfRoot else ZERO_HASH }
  -- Its effective balance is `min(a - a mod EFFECTIVE_BALANCE_INCREMENT, M)`.
  --
  -- Here `a` is the amount and `M` the largest effective balance.
  { validator with
    effectiveBalance := min (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (withdrawalMaxEffectiveBalance preset fork validator) }

/-- From Altair: the state with a new validator at the index for a new validator.

A list at its limit is an error, and so is a registry of `2^64` validators or more. -/
def addValidatorToRegistryAltair (state : BeaconState preset fork) (altair : .altair ≤ fork)
    (pubkey : BLSPubkey) (withdrawalCredentials : Bytes32) (amount : Gwei)
    (extras : DepositExtras := .none) : Except TransitionError (BeaconState preset fork) :=
  liftAccessor do
    -- The index is the size of the registry.
    let index ← getIndexForNewValidator state
    -- The validator and its balance go at that index.
    let validator := getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras
    let validators ← setOrAppendRooted state.validators index validator
    let balances ← setOrAppendList state.balances index amount
    -- It has no participation flag in either epoch, and an inactivity score of 0.
    let previous ← setOrAppendList (state.previousEpochParticipation altair) index 0
    let current ← setOrAppendList (state.currentEpochParticipation altair) index 0
    let scores ← setOrAppendList (state.inactivityScores altair) index 0
    return { state with
      validators, balances
      previousEpochParticipation := fun _ => previous
      currentEpochParticipation := fun _ => current
      inactivityScores := fun _ => scores }

/-- The state with a new validator at the end of the registry, and its balance.

A registry at its limit is an error. -/
def addValidatorToRegistry (state : BeaconState preset fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (extras : DepositExtras := .none) :
    Except TransitionError (BeaconState preset fork) :=
  -- From Altair a new validator also gets participation flags and an inactivity score.
  if altair : .altair ≤ fork then
    addValidatorToRegistryAltair state altair pubkey withdrawalCredentials amount extras
  -- Before Altair the validator and its balance are appended.
  else
    if fits : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
        state.balances.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat then
      .ok { state with
        validators :=
          state.validators.push
            (getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras)
            fun _ => fits.1
        balances :=
          ⟨state.balances.data.push amount, fun _ => by simp only [Array.size_push]; omega⟩ }
    else .error (.registryFull preset.VALIDATOR_REGISTRY_LIMIT.toNat)

/-- From PQ: whether a deposit is accepted without a signature check, since it carries none. -/
def depositSignatureAccepted (config : Config) (checks : SignatureChecks) (fork : Base.Fork)
    (deposit : PendingDeposit) : Except TransitionError Bool :=
  -- Before PQ the deposit carries the signature of its key.
  if .pq ≤ fork then pure true
  else isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
    deposit.amount deposit.signature

/-- From PQ: whether a legacy deposit to a known key is refused, since its credentials differ.

Anyone can make a regular deposit for the leanXMSS key derived from a BLS key.

So a legacy deposit tops up only a validator with the same withdrawal credentials.

A change to EIP-8530 proposes this rule ([ethereum/EIPs#12817][pr]); the pinned EIP lacks it.

[pr]: https://github.com/tcoratger/EIPs/blob/12ff5c07f9b1db0d14515708a349c27758c68a13/EIPS/eip-8530.md#execution-requests -/
def topUpRefused (state : BeaconState preset fork) (index : ValidatorIndex)
    (deposit : PendingDeposit) : Except AccessorError Bool :=
  if .pq ≤ fork ∧ isLegacyPubkey deposit.pubkey.bytes = true then do
    let validator ← getValidator state index
    return validator.withdrawalCredentials != deposit.withdrawalCredentials
  else pure false

/-- The extras of the validator that a deposit creates.

From PQ they hold its VRF root.

For a legacy deposit they hold an exit now and a withdrawal after the least delay, without churn.

A withdrawable epoch past `2^64` never occurs, since the deposit checks it first. -/
def depositExtras (config : Config) (state : BeaconState preset fork) (deposit : PendingDeposit) :
    DepositExtras :=
  if .pq ≤ fork then
    let vrfRoot := computeDepositVrfRoot deposit.pubkey.bytes deposit.signature
    -- The exit is the current epoch `e`, and the withdrawal `e + D` for the least delay `D`.
    let epoch := getCurrentEpoch state
    let delay := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    if legacy : isLegacyPubkey deposit.pubkey.bytes = true ∧
        epoch.toNat + delay.toNat < 2 ^ 64 then
      ⟨vrfRoot, epoch, epoch + delay, by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt legacy.2]
        omega⟩
    else { DepositExtras.none with vrfRoot }
  else .none

/-- From PQ: the check that the withdrawable epoch of a legacy deposit's validator fits 64 bits. -/
def checkDepositExtras (config : Config) (state : BeaconState preset fork)
    (deposit : PendingDeposit) : Except TransitionError Unit :=
  if .pq ≤ fork ∧ isLegacyPubkey deposit.pubkey.bytes = true then
    discard <| liftAccessor (liftArith
      (addChecked (getCurrentEpoch state) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  else pure ()

/-- The state after a deposit is credited.

A known key at a position of `2^64` or more has no validator index, an overflow.

Before Electra a deposit is credited at once; from Electra it waits in the pending deposits.

From Heze a deposit to a new key with BLS withdrawal credentials changes nothing.

It is not refunded, as [EIP-8365] specifies.

From PQ a deposit names a leanXMSS key and carries no signature, as [EIP-8530] specifies.

[EIP-8365]: https://github.com/ethereum/EIPs/blob/718595d75a86eafcf6f005c2b79e23ef941381e5/EIPS/eip-8365.md#deposit-processing
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/
def applyPendingDeposit (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset fork) :=
  -- The first validator with the key in the form of the registry, if any.
  --
  -- From PQ a legacy BLS key names the leanXMSS key derived from it.
  match state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) with
  | none =>
    -- From Heze a new key with BLS withdrawal credentials changes nothing, as EIP-8365 specifies.
    if .hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] then
      pure state
    else do
      -- A new key gets a new validator if the deposit carries its signature.
      --
      -- An invalid signature changes nothing; from PQ no signature is checked.
      if ← depositSignatureAccepted config checks fork deposit then
        -- From PQ the new validator takes its VRF root, and a legacy one exits at once.
        checkDepositExtras config state deposit
        addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials deposit.amount
          (depositExtras config state deposit)
      else return state
  -- A known key adds the amount to the balance of that validator, unless the top-up is refused.
  | some position => liftAccessor do
    let index ← liftArith (ofNatChecked position)
    if ← topUpRefused state index deposit then pure state
    else increaseBalance state index deposit.amount

/-- From Electra: the state after the deposit of an amount to a key, as [EIP-7251] specifies.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/
def applyDepositElectra (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (signature : BLSSignature) :
    Except TransitionError (BeaconState preset fork) := do
  -- The pending deposit has the genesis slot, which tells it apart from a request.
  let deposit : PendingDeposit := ⟨pubkey, withdrawalCredentials, amount, signature, GENESIS_SLOT⟩
  match state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) with
  | none =>
    -- A new key with a valid signature gets a new validator with a balance of 0.
    if ← isValidDepositSignature config checks pubkey withdrawalCredentials amount signature then
      let state ← addValidatorToRegistry state pubkey withdrawalCredentials 0
      -- The amount then waits in the pending deposits.
      liftAccessor (addPendingDeposit state electra deposit)
    -- An invalid signature changes nothing.
    else return state
  -- A known key: the amount waits in the pending deposits.
  | some _ => liftAccessor (addPendingDeposit state electra deposit)

/-- The state after the deposit of an amount to a key. -/
def applyDeposit (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (pubkey : BLSPubkey) (withdrawalCredentials : Bytes32) (amount : Gwei)
    (signature : BLSSignature) : Except TransitionError (BeaconState preset fork) :=
  -- From Electra the deposit waits in the pending deposits.
  if electra : .pectra ≤ fork then
    applyDepositElectra config checks state electra pubkey withdrawalCredentials amount signature
  -- Before Electra the deposit is credited at once.
  else
    applyPendingDeposit config checks state
      ⟨pubkey, withdrawalCredentials, amount, signature, GENESIS_SLOT⟩

/-- The state after a deposit of a block.

The step exists only before Heze, which removes deposits from blocks. -/
def processDeposit (config : Config) (checks : SignatureChecks) (before : fork < .hegota)
    (state : BeaconState preset fork) (deposit : Deposit) :
    Except TransitionError (BeaconState preset fork) := do
  -- The Merkle branch leads from the root of the deposit data to the deposit root.
  --
  -- It sits at the next deposit index, at depth `DEPOSIT_CONTRACT_TREE_DEPTH + 1`.
  --
  -- The extra level mixes in the number of deposits.
  let leaf ← liftSsz (hashTreeRoot deposit.data)
  let index := state.eth1DepositIndex before
  ensure (isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
    index.toNat (state.eth1Data before).depositRoot = true)
    (.invalidDepositProof index leaf (state.eth1Data before).depositRoot)
  -- The next deposit index grows by 1, then the deposit applies.
  let next ← liftAccessor (liftArith (addChecked index 1))
  applyDeposit config checks { state with eth1DepositIndex := fun _ => next } deposit.data.pubkey
    deposit.data.withdrawalCredentials deposit.data.amount deposit.data.signature

/-- In Electra: the state that records the index of the first deposit request.

A state that holds such an index already keeps it.

From Fulu nothing is recorded. -/
def recordDepositRequestsStart (state : BeaconState preset fork) (index : UInt64) :
    BeaconState preset fork :=
  -- In Electra a start index still unset takes the index of the request.
  if electra : .pectra ≤ fork ∧ fork < .fusaka then
    if state.depositRequestsStartIndex ⟨electra.1, Nat.lt_trans electra.2 (by decide)⟩ =
        UNSET_DEPOSIT_REQUESTS_START_INDEX then
      { state with depositRequestsStartIndex := fun _ => index }
    else state
  else state

/-- From Electra: the state after a deposit that the execution layer requests, as [EIP-6110] adds.

From PQ the deposit first meets the preregistration of its key, as [EIP-8205] adds.

[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer
[EIP-8205]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md#consensus-layer
-/
def processDepositRequest (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (request : DepositRequest) : Except TransitionError (BeaconState preset fork) :=
  -- In Electra the first request records its index as the start of the requests.
  --
  -- From Fulu nothing is recorded.
  let state := recordDepositRequestsStart state request.index
  -- From PQ a preregistration of the key binds its credentials and VRF root.
  --
  -- A request that does not match changes nothing, and else it uses the preregistration up.
  match usePreregistration state request with
  | none => return state
  | some state =>
    -- The deposit joins the pending deposits, at the current slot.
    liftAccessor (addPendingDeposit state electra
      ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
        state.slot⟩)

/-! ## Voluntary exits -/

/-- The balance that a validator has queued to withdraw, at every fork. -/
def pendingBalanceToWithdraw (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Gwei :=
  -- From Electra the sum of the pending partial withdrawals of the validator.
  if electra : .pectra ≤ fork then getPendingBalanceToWithdraw state electra index
  -- Before Electra there is no pending partial withdrawal.
  else pure 0

/-- The check that a validator has no pending partial withdrawal. -/
def checkNoPendingWithdrawal (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except TransitionError Unit := do
  -- The pending partial withdrawals of the validator sum to 0.
  let pending ← liftAccessor (pendingBalanceToWithdraw state index)
  ensure (pending = 0) (.exitPendingWithdrawal index)

/-- The domain under which a validator signs a voluntary exit for an epoch.

Before Deneb it is the domain of the fork at that epoch.

From Deneb it is fixed on the fork version of Capella, as [EIP-7044] specifies.

So an exit signed once stays valid at every later fork.

[EIP-7044]: https://eips.ethereum.org/EIPS/eip-7044#specification
-/
def voluntaryExitDomain (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    Except TransitionError Domain :=
  -- From Deneb the domain uses the Capella fork version and the genesis validators root.
  if .dencun ≤ fork then
    liftSsz (computeDomain config DOMAIN_VOLUNTARY_EXIT config.CAPELLA_FORK_VERSION
      state.genesisValidatorsRoot)
  -- Before Deneb, the domain of the fork at the epoch of the exit.
  else liftAccessor (getDomain config state DOMAIN_VOLUNTARY_EXIT (some epoch))

/-- The state after a voluntary exit.

From Electra the validator must have no pending partial withdrawal, as [EIP-7251] specifies.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/
def processVoluntaryExit (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedVoluntaryExit) :
    Except TransitionError (BeaconState preset fork) := do
    let exit := signed.message
    let validator ← liftAccessor (getValidator state exit.validatorIndex)
    let epoch := getCurrentEpoch state
    -- The validator is active in the current epoch `e`.
    ensure (isActiveValidator validator epoch = true)
      (.exitingValidatorNotActive exit.validatorIndex)
    -- It has not started to exit: its exit epoch is `FAR_FUTURE_EPOCH`.
    ensure (validator.exitEpoch = FAR_FUTURE_EPOCH) (.exitAlreadyInitiated exit.validatorIndex)
    -- The exit is for an epoch at most `e`.
    ensure (exit.epoch ≤ epoch) (.exitNotYetValid exit.epoch epoch)
    -- The validator has been active for `SHARD_COMMITTEE_PERIOD` epochs at least.
    let eligible ←
      liftAccessor (liftArith (addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD))
    ensure (eligible ≤ epoch) (.exitTooSoon exit.validatorIndex)
    -- From Electra it has no pending partial withdrawal.
    checkNoPendingWithdrawal state exit.validatorIndex
    -- The validator signed the exit, under the domain of a voluntary exit.
    let domain ← voluntaryExitDomain config state exit.epoch
    let signingRoot ← liftSsz (computeSigningRoot exit domain)
    ensure (checks.verify validator.pubkey (packBytes signingRoot) signed.signature = true)
      (.invalidExitSignature exit.validatorIndex signingRoot)
    -- The validator starts to exit.
    liftAccessor (initiateValidatorExit config state exit.validatorIndex)

/-! ## All the operations of a block -/

/-- The number of deposits that a block must hold, before Heze.

In Electra the deposits of the contract stop at the first deposit request, as [EIP-6110] specifies.

Before Electra, a deposit index past the deposit count is a 64-bit underflow, and an error.

[EIP-6110]: https://eips.ethereum.org/EIPS/eip-6110#consensus-layer
-/
def expectedDepositCount (state : BeaconState preset fork) (before : fork < .hegota) :
    Except TransitionError Nat :=
  -- The next deposit index `i` and the deposit count `n` of the agreed deposit root.
  let index := state.eth1DepositIndex before
  let count := (state.eth1Data before).depositCount
  -- From Fulu a block holds no deposit.
  if .fusaka ≤ fork then pure 0
  -- In Electra the limit is `l = min(n, start)`, for the index `start` of the first request.
  --
  -- A block holds `min(MAX_DEPOSITS, l - i)` deposits if `i < l`, and else none.
  else if electra : .pectra ≤ fork then
    let limit := min count (state.depositRequestsStartIndex ⟨electra, before⟩)
    pure (if index < limit then (min preset.MAX_DEPOSITS (limit - index)).toNat else 0)
  -- Before Electra a block holds `min(MAX_DEPOSITS, n - i)` deposits.
  else do
    let outstanding ← liftAccessor (liftArith (subChecked count index))
    return (min preset.MAX_DEPOSITS outstanding).toNat

/-- From Electra to Fulu: the state after the requests of the execution layer in a block. -/
def processExecutionRequests (config : Config) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) (electra : .pectra ≤ fork ∧ fork < .glamsterdam) :
    Except TransitionError (BeaconState preset fork) := do
  -- The deposit requests run first, then the withdrawal requests and the consolidation requests.
  let requests := body.executionRequests electra
  let state ← requests.deposits.data.foldlM (processDepositRequest · electra.1 ·) state
  let state ← requests.withdrawals.data.foldlM (processWithdrawalRequest config · electra.1 ·) state
  requests.consolidations.data.foldlM (processConsolidationRequest config · electra.1 ·) state

/-- From Capella to Heze: the state after the changes of BLS credentials of a block.

At the other forks the block holds none, and the state stays the same. -/
def processBlsToExecutionChanges (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  -- Each change of the block, in order.
  body.credentialChanges.foldlM (processBlsToExecutionChange config checks) state

/-- From PQ: the statements of the attestations of a block, one after another, in its order. -/
def getBlockStatements (config : Config) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) (pq : .pq ≤ fork) :
    Except TransitionError (Array XMSSAggregateStatement) :=
  -- The statements of each attestation, in order.
  body.attestations.data.foldlM (init := #[]) fun statements attestation =>
    return statements ++ (← getAttestationStatements config state pq attestation)

/-- From PQ: the check of the proof of a block, over the signatures of all its attestations.

The statements of the attestations follow one another, in the order of the block.

A block without attestations carries the empty proof, since a STARK cannot prove an empty set.

[EIP-8530][eip-8530] describes the proof of a block.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-proofs
-/
def processStark (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) (pq : .pq ≤ fork) : Except TransitionError Unit :=
  -- Without attestations the proof is empty, and no check of a proof runs.
  if body.attestations.data.size = 0 then
    ensure ((body.proof pq).data.size = 0) (.invalidStarkProof 0)
  else do
    -- The statements of the attestations of the block.
    let statements ← getBlockStatements config state body pq
    -- The proof of the block proves them all.
    ensure (checks.xmss.verifyAggregates statements ⟨(body.proof pq).data⟩ = true)
      (.invalidStarkProof statements.size)

/-- From Gloas: the state after the operations of a block.

The requests of the execution layer run with the parent payload, as [EIP-7732] specifies.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#state-transition
-/
def processOperationsGloas (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork)
    (gloas : .glamsterdam ≤ fork) (parentSlot : Slot) :
    Except TransitionError (BeaconState preset fork) := do
  -- Before Heze the block holds no deposit.
  (if before : fork < .hegota then
      ensure ((body.deposits before).data.size = 0)
        (.wrongDepositCount (body.deposits before).data.size 0)
    else pure ())
  -- From PQ the block holds no voluntary exit, no change of credentials and no payload vote.
  --
  -- Their limits and their steps then have nothing to check.
  let payloadAttestations := body.payloadVotes
  -- Each list holds at most its limit per block, a check that EIP-7688 asks of a progressive list.
  checkCount body.proposerSlashings.data.size preset.MAX_PROPOSER_SLASHINGS
  checkCount body.attesterSlashings.data.size preset.MAX_ATTESTER_SLASHINGS_ELECTRA
  checkCount body.attestations.data.size (parameters preset fork).MAX_ATTESTATIONS
  checkCount body.exits.size preset.MAX_VOLUNTARY_EXITS
  checkCount body.credentialChanges.size preset.MAX_BLS_TO_EXECUTION_CHANGES
  checkCount payloadAttestations.size preset.MAX_PAYLOAD_ATTESTATIONS
  -- The proposer slashings, the attester slashings, then the attestations.
  let state ← body.proposerSlashings.data.foldlM (processProposerSlashing config checks) state
  let state ← body.attesterSlashings.data.foldlM (processAttesterSlashing config checks) state
  -- The attestations read the slot of the parent block, for their payload vote.
  let state ← body.attestations.data.foldlM (processAttestation config checks · parentSlot ·) state
  -- From PQ the proof of the block shows the signatures of all its attestations.
  if pq : .pq ≤ fork then processStark config checks state body pq
  -- The voluntary exits and the changes of credentials follow, and the payload attestations last.
  let state ← body.exits.foldlM (processVoluntaryExit config checks) state
  let state ← processBlsToExecutionChanges config checks state body
  payloadAttestations.foldlM (processPayloadAttestation config checks · gloas ·) state

/-- The state after the operations of a block. -/
def processOperations (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork) (parentSlot : Slot) :
    Except TransitionError (BeaconState preset fork) :=
  -- From Gloas the operations change, and the attestations read the slot of the parent block.
  if gloas : .glamsterdam ≤ fork then
    processOperationsGloas config checks state body gloas parentSlot
  else do
    have before : fork < .hegota := Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide)
    -- The block holds the number of deposits that the state expects, so from Fulu none runs.
    let expected ← expectedDepositCount state before
    let deposits := (body.deposits before).data
    ensure (deposits.size = expected) (.wrongDepositCount deposits.size expected)
    -- The proposer slashings, the attester slashings, the attestations, the deposits, the exits.
    let state ← body.proposerSlashings.data.foldlM (processProposerSlashing config checks) state
    let state ← body.attesterSlashings.data.foldlM (processAttesterSlashing config checks) state
    let state ←
      body.attestations.data.foldlM (processAttestation config checks · parentSlot ·) state
    let state ← deposits.foldlM (processDeposit config checks before) state
    let state ← body.exits.foldlM (processVoluntaryExit config checks) state
    -- From Capella the changes of BLS credentials follow.
    let state ← processBlsToExecutionChanges config checks state body
    -- From Electra the requests of the execution layer run last.
    if electra : .pectra ≤ fork then
      processExecutionRequests config state body ⟨electra, Nat.lt_of_not_le gloas⟩
    else return state

end EthLib.Consensus
