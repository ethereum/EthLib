module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: an honest member of a payload timeliness committee keeps its seat on its chain

A validator finds the slot of its payload timeliness committee in the state of its duty.

The handler of its message checks the seat in the state of the block that the message names.

The two states agree on that committee when chain steps reach both from one state of Gloas.

The epoch of the slot is at most the last epoch of the lookahead of that state.

When all three states are at one fork, the member can sign under the state of its duty.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- From Gloas: the handler takes the message of a committee member that signs under its block.

The validator found the slot of its committee in the state of its duty.

It signs under the state of the block that the message names, where the handler reads the seat.

The handler reduces to recording the votes of the message at each position of the validator. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment {config : Config}
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot, and names a known block of that slot.
    (forSlot : message.data.slot = slot)
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    (atSlot : message.data.slot = state.slot)
    -- Chain steps reach the state of the duty and the state of the block from one state.
    --
    -- That common state is from Gloas, since the upgrade to Gloas draws a new window.
    (baseGloas : .glamsterdam ≤ base.fork)
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of the common state.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block's state fits in 64 bits, and so does the window.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of the block, with the key of its public key.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    ∃ ptc : PayloadTimelinessCommittee preset,
      getPtc config state gloas message.data.slot = .ok ptc ∧
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨inEpoch, ⟨assignedPtc, assignedOk, member⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok assignedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have forkLe := (ptcWindowPosition_sound positionOk).1
  -- The block is at the slot, so its window covers the slot as one of the current epoch.
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot := by
    rw [← forSlot, atSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := state) gloas (slot := slot)
    positive blockFits windowFits forkLe (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Both states reach the slot's committee from the common state.
  have same := getPtc_eq_of_chainSteps toDuty toBlock baseGloas (lastGloas := gloas)
    (by rw [inEpoch]; exact lookahead) (getPtcAssignment_fits assigned) blockFits windowFits
    assignedOk ptcOk
  subst same
  rw [← forSlot] at ptcOk
  exact ⟨_, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageSignature known atSlot
    ptcOk member signed found keyed current⟩

/-- From Gloas, within one fork, the handler takes the message of a member that signs for its duty.

The validator found the slot of its committee in the state of its duty, and signs under that state.

The state of the duty and the state of the block follow one common state of the same fork.

So both states read one domain, and the signature is the one under the state of the block. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned {config : Config}
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    {base duty state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex = .ok (some slot))
    -- Assume the message is for that slot, and names a known block of that slot.
    (forSlot : message.data.slot = slot)
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    (atSlot : message.data.slot = state.slot)
    -- Assume chain steps reach the state of the duty and the state of the block from one state.
    --
    -- All three states are at one fork, so no upgrade lies between them.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, duty⟩)
    (toBlock : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, state⟩)
    -- Assume the epoch is at most the last epoch of the lookahead of the common state.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume the last epoch of the lookahead of the block's state fits in 64 bits.
    --
    -- Assume the length of the window fits too.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Assume the validator signs under the state of its duty, with the key of its public key.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- Assume the message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    ∃ ptc : PayloadTimelinessCommittee preset,
      getPtc config state gloas message.data.slot = .ok ptc ∧
      store.onPayloadAttestationMessage config .bls gloas { message with signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  -- Both states keep the fork versions and the genesis validators root of the common state.
  have dutyContext := SigningContextKept.of_chainSteps toDuty
  have blockContext := SigningContextKept.of_chainSteps toBlock
  have underBlock : getPayloadAttestationMessageSignature config state message key =
      .ok signature := by
    unfold getPayloadAttestationMessageSignature at signed ⊢
    rw [signAtEpoch_eq_of_versionAt (state := duty)
      (by rw [blockContext.forkVersions, dutyContext.forkVersions])
      (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
    exact signed
  exact onPayloadAttestationMessage_of_getPtcAssignment (duty := ⟨fork, duty⟩)
    (dutyGloas := gloas) assigned forSlot known atSlot gloas toDuty toBlock lookahead blockFits
    windowFits underBlock found keyed current

end EthLib.Consensus
