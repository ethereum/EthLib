module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorCanVote

/-!
# Proofs: a Gloas mainnet node serves validator vote data

On mainnet at Gloas, a reachable store has a head and advances empty slots up to the current slot.

Neither attestation data nor payload attestation data fails with code 500.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models

variable {anchorState : BeaconState Preset.mainnet .glamsterdam}
  {anchorBlock : BeaconBlock Preset.mainnet .glamsterdam} {store : Store Preset.mainnet}

/-- On a mainnet store at Gloas, attesters and payload committees get their data.

Each held state goes through the empty slots up to the current slot, and the store has a head.

Neither request for vote data is refused with code 500. -/
theorem Store.ForwardReachableWith.gloas_vote_data_mainnet
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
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
    -- On the same slots, the lists of each state are within their limits.
    (sized : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        StatesSized Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet .glamsterdam}
    -- The store holds that state at Gloas.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨.glamsterdam, justified⟩)
    -- Each equivocator active in the state of a held block has a place in that state.
    (registered : ActiveEquivocatorsRegistered store justified) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam) (slot : Slot),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ → state.slot < slot →
        slot ≤ current → ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- The store has a head.
      (∃ head, store.getHead Config.mainnet .glamsterdam = .ok head) ∧
      -- No request for payload attestation data is refused with code 500.
      (∀ (slot : Slot) (payloadPresent blobDataAvailable : Bool),
        ¬ ∃ error, BeaconApi.producePayloadAttestationData Config.mainnet .glamsterdam store slot
          payloadPresent blobDataAvailable = .error error ∧ error.code = 500) ∧
      -- No request for attestation data is refused with code 500.
      ∀ (optimistic : OptimisticStore Preset.mainnet .glamsterdam) (slot : Slot)
        (committeeIndex : CommitteeIndex),
        ¬ ∃ error, BeaconApi.produceAttestationData Config.mainnet store optimistic slot
          committeeIndex = .error error ∧ error.code = 500 := by
  have forward := reached.forwardReachable
  -- Mainnet schedules Heze at the far-future epoch, which no slot reaches.
  have early : ∀ next ∈ Config.mainnet.nextConsensusFork .glamsterdam,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat := by
    intro next scheduled
    have far : next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat = (2 ^ 64 - 1) * 32 := by
      cases scheduled
      decide
    have := current.toNat_lt
    omega
  obtain ⟨heldWithin, light, justifiedWithin, advance⟩ :=
    reached.heldStates_fit_and_advance_mainnet rfl anchorSlot started holds currentOk early within
      bounded allowance signers draws sized justifiedHeld
  -- The viable nodes are computed and the justified stake is small, so the head exists.
  obtain ⟨base, start, baseHeld, -, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := forward.getFilteredNodeTree_exists holds.invariant (by decide)
    anchorSlot boundary unknown (by decide) (forward.reachable.known_of_blockState baseHeld)
  obtain ⟨head, found⟩ := Store.getHead_exists_of_gloas (Nat.le_refl _) forward anchorSlot unknown
    Config.committeeWindowsFit_mainnet Config.proposerScoreFits_mainnet
    Config.headWeightsFit_mainnet tree justifiedHeld justifiedWithin heldWithin
    (Store.headWeightAtMost_of_effectiveBalanceSum_le store
      (light.trans (by decide : 2 ^ 57 ≤ 2 * 10 ^ 17))) registered
  refine ⟨advance, ⟨head, found⟩, fun _ _ _ =>
    BeaconApi.producePayloadAttestationData_ne_internal_of_getHead found,
    fun optimistic slot committeeIndex refused => ?_⟩
  -- A request after the current slot is refused earlier, with another code.
  by_cases le : slot ≤ current
  · exact BeaconApi.produceAttestationData_ne_internal_of_forwardReachable_mainnet forward found
      (fun state held later => advance _ _ _ held later le) refused
  obtain ⟨state, stateHeld⟩ := forward.reachable.blockState_of_getHead found
  obtain ⟨block, blockHeld⟩ := Store.getHead_known found
  rcases BeaconApi.produceAttestationData_internal_iff.mp refused with
    ⟨fault, noHead⟩ | ⟨found', got, rest⟩
  · rw [found] at noHead
    cases noHead
  rw [found, Except.ok.injEq] at got
  subst got
  rcases rest with noBlock | noState | ⟨-, forked, -, -, -, noSlot | ⟨other, otherOk, le', -⟩⟩
  · simp [blockHeld] at noBlock
  · simp [stateHeld] at noState
  · obtain ⟨fault, noSlot⟩ := noSlot
    rw [currentOk] at noSlot
    cases noSlot
  · rw [currentOk, Except.ok.injEq] at otherOk
    exact le (otherOk ▸ le')

end EthLib.Consensus
