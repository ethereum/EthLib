module

public import EthLib.Consensus.Proofs.BeaconApi.GloasVoteData
public import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# Proofs: Gloas attesters and payload committee members can vote

From Gloas before PQ, a payload committee member of a current-slot block signs its message.

Its store accepts that message.

On mainnet at Gloas, an attester on duty signs and aggregates its vote, which its node accepts.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

section Ptc

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- From Gloas before PQ, a payload timeliness committee member signs, and its store accepts. -/
theorem Store.ReachableAt.ptc_member_message_accepted
    -- The handlers build the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The fork is Gloas or later, before PQ.
    {gloas : .glamsterdam ≤ fork} (before : fork < .pq)
    {state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    {key : Signatures.SecretKey}
    -- The message names a held block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some ⟨fork, state⟩)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The committee of that slot, as the state of the block reads it, is `ptc`.
    (seated : getPtc config state gloas message.data.slot = .ok ptc)
    -- The validator holds a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- In that state, the registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- That validator has the public key of the secret key.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The validator signs the message under the state of the block.
    ∃ signature, getPayloadAttestationMessageSignature config state message key = .ok signature ∧
      -- The handler accepts the signed message from the wire.
      ∃ after, store.onPayloadAttestationMessage config .bls gloas
        { message with signature := fun _ => signature } false = .ok after := by
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_PTC_ATTESTER
    (some (computeEpochAtSlot preset message.data.slot))
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total message.data (SszType.sized_of_countsBounded (by decide) _) domain
  obtain ⟨signature, signs⟩ := Signatures.sign_ok key (bytesOfVector root)
  have signed : getPayloadAttestationMessageSignature config state message key =
      .ok signature := by
    rw [getPayloadAttestationMessageSignature, signAtEpoch, domained, mapError_ok_bind, rooted,
      mapError_ok_bind, signs]
    rfl
  refine ⟨signature, signed, ?_⟩
  rw [onPayloadAttestationMessage_getPayloadAttestationMessageSignature known atSlot seated member
    signed found keyed current before]
  -- The block is known, so the store holds its committee votes, which take the record.
  refine reachable.recordPtcVotes_exists_ok gloas _ ?_ _
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  exact reachable.known_of_blockState known

end Ptc

section Mainnet

variable {anchorState : BeaconState Preset.mainnet .glamsterdam}
  {anchorBlock : BeaconBlock Preset.mainnet .glamsterdam} {store : Store Preset.mainnet}

/-- On mainnet at Gloas, a validator on duty can vote.

The head and the data of the vote exist, and a key whose public key is registered builds it.

Its signature of the data must not be the point at infinity.

After one tick to a later slot of the same or the next epoch, the node accepts it. -/
theorem Store.ForwardReachableWith.gloas_attester_can_vote_mainnet
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is at the slot of its state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The anchor state records the header of the anchor block, with a zero state root.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet .glamsterdam),
      store.blocks[root]? = some ⟨.glamsterdam, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- The blocks of the chain to a held state spend at most the mainnet allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨.glamsterdam, anchorState⟩ count
          spent ⟨.glamsterdam, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- On the empty slots after a held state, the signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    -- On the same slots, the random draws of the epoch transitions end.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    -- On the same slots, each state from Gloas on the way is sized, so it has a root.
    (sized : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        StatesSized Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    {justified : BeaconState Preset.mainnet .glamsterdam}
    -- The store holds the state of its justified checkpoint at Gloas.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨.glamsterdam, justified⟩)
    -- Each equivocator active in the state of a held block has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store justified) :
    -- There are a head, its block, its state, and that state at the current slot.
    ∃ (head : ForkChoiceNode) (headBlock : ForkedBeaconBlock Preset.mainnet)
      (headState state : BeaconState Preset.mainnet .glamsterdam),
      store.getHead Config.mainnet .glamsterdam = .ok head ∧
      store.blocks[head.root]? = some headBlock ∧
      store.blockState .glamsterdam head.root = .ok headState ∧
      lookaheadState Config.mainnet .bls headState current = .ok state ∧
      -- Take any validator whose committee attests in the current slot.
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment Config.mainnet state (computeEpochAtSlot Preset.mainnet current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        -- The committee fits an attestation.
        committee.size ≤ maxAttesters Preset.mainnet .glamsterdam →
        -- The registry holds the validator, with the public key of the secret key.
        getValidator state v = .ok validator → validator.pubkey = Signatures.skToPk key →
        -- Then the data of its vote exists.
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- The signature of the data by the key is not the point at infinity.
          ((∀ domain root,
            getDomain Config.mainnet state DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
              .ok domain →
            computeSigningRoot data domain = .ok root →
              Signatures.Apart [key] (bytesOfVector root)) →
          ∀ (prover : XMSSProver) (xmssKey : Since .pq .glamsterdam Bytes32)
            (leaf : Since .pq .glamsterdam UInt64),
          -- It signs and builds its vote in that state, as the honest validator guide says.
          ∃ single attestation,
            constructSingleAttestation Config.mainnet state prover data index v (fun _ => key)
              xmssKey leaf = .ok single ∧
            constructAggregateOfSingleAttestations Config.mainnet state data index [single] =
              .ok attestation ∧ attestation.data = data ∧
            -- After a tick to a later slot of this epoch or the next, its node accepts the vote.
            ∀ (time : UInt64) (next : Store Preset.mainnet) (later : Slot),
              store.onTick Config.mainnet time = .ok next →
              next.getCurrentSlot Config.mainnet = .ok later →
              current < later →
              (computeEpochAtSlot Preset.mainnet later).toNat ≤
                (computeEpochAtSlot Preset.mainnet current).toNat + 1 →
              ∃ after, next.onAttestation Config.mainnet .bls attestation .wire = .ok after) := by
  -- Mainnet schedules Heze at the far-future epoch, which no slot reaches.
  have early : ∀ next ∈ Config.mainnet.nextConsensusFork .glamsterdam,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat := by
    intro next scheduled
    have far : next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat = (2 ^ 64 - 1) * 32 := by
      cases scheduled
      decide
    have := current.toNat_lt
    omega
  obtain ⟨advance, ⟨head, headOk⟩, -, -⟩ :=
    reached.gloas_vote_data_mainnet (UInt64.le_of_eq anchorSlot) boundary unknown started holds
      currentOk within bounded allowance signers draws sized justifiedHeld registered
  obtain ⟨heldWithin, -, -, -, advancedWithin⟩ :=
    reached.heldStates_fit_and_advance_mainnet rfl (UInt64.le_of_eq anchorSlot) started holds
      currentOk early within bounded allowance signers draws sized justifiedHeld
  have slotNat : current.toNat < (startEpoch + 6501) * 32 := by
    have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
    rw [length] at within
    omega
  obtain ⟨headBlock, headState, state, rest⟩ := reached.vote_accepted_of_head (by decide)
    (by decide) anchorSlot boundary tied nonzero (by decide) currentOk early (by decide)
    (by decide)
    (by
      have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
      omega) (by decide)
    (fun root base state epoch held aheadOk => by
      -- A held state advanced to the current slot has its registry within the limit.
      have fits : state.RegistryWithinLimit := by
        rcases lookaheadState_eq_ok_iff.mp aheadOk with ⟨later, slotsOk⟩ | ⟨-, rfl⟩
        · exact advancedWithin root base state current held later (UInt64.le_refl _) slotsOk
        · exact heldWithin root _ held
      exact ⟨getCommitteeCountPerSlotChecked_of_within fits epoch, UInt64.le_iff_toNat_le.mpr
        (toNat_getCommitteeCountPerSlot_le Config.committeeCountsValid_mainnet state epoch
          (by decide))⟩)
    advance headOk
  exact ⟨head, headBlock, headState, state, headOk, rest⟩

end Mainnet

end EthLib.Consensus
