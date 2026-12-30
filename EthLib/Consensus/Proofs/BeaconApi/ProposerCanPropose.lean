module

public import EthLib.Consensus.Proofs.BeaconApi.OnBlockMainnet
public import EthLib.Consensus.Proofs.HonestBlock
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.HonestBlockLimits
import EthLib.Consensus.Proofs.Transition.Eth1DataVotes
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: a proposer on duty can propose

On mainnet at Fulu before Gloas, the head state goes through the empty slots to the current slot.

It names a registered proposer, whose honest block with no attestation passes the block steps.

Signed by the proposer's key, with its data available, the block is added by the proposer's node.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls

/-! ## The honest block of the proposer -/

section Block

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- On mainnet, with at most 2^57 Gwei of effective balance, a sync committee reward has a value. -/
private theorem syncParticipantReward_exists_mainnet {state : BeaconState Preset.mainnet fork}
    (within : state.RegistryWithinLimit) (light : effectiveBalanceSum state ≤ 2 ^ 57) :
    ∃ reward, syncParticipantReward state = .ok reward := by
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok within
    (Nat.lt_of_le_of_lt light (by decide))
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  have small : per.toNat ≤ 2023908 := by
    refine perLe.trans ?_
    rw [increment, factor]
    have root : 31622 ≤ (10 ^ 9 : Nat).sqrt := Nat.le_sqrt.mpr (by decide)
    exact (Nat.div_le_div_left root (by decide)).trans (by decide)
  have totalLe : total.toNat ≤ 2 ^ 57 := by
    rcases bounded with rfl | le
    · rw [increment]
      decide
    · exact le.trans light
  have many : (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ 144115189 := by
    rw [UInt64.toNat_div, increment]
    omega
  have product := Nat.mul_le_mul small many
  have baseFits : per.toNat * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat <
      2 ^ 64 := by omega
  have weightedFits : (per * (total / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT)).toNat *
      SYNC_REWARD_WEIGHT.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt baseFits, show SYNC_REWARD_WEIGHT.toNat = 2 from rfl]
    omega
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
  exact ⟨_, total, totalOk, per, perOk, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.mulChecked_of_lt baseFits, _, Uint64.mulChecked_of_lt weightedFits, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩⟩

end Block

/-! ## The proposal -/

section Main

variable {fork : Fork} {store : Store Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}

private instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
private instance : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT_PQ.toNat := ⟨by decide⟩

/-- On mainnet at Fulu before Gloas, the proposer on duty can propose on the head.

The head state goes through the empty slots to the current slot and names a registered proposer.

The honest block of that proposer, with no attestation, passes the block steps.

Once signed, with its data available, the proposer's own node adds it. -/
theorem Store.ForwardReachableWith.proposer_can_propose_mainnet
    -- The fork is Fulu or later, before Gloas.
    (fulu : .fusaka ≤ fork) (gloas : fork < .glamsterdam)
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- A run of slots, upgrades and blocks takes a genesis state to the anchor state.
    {genesisState : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet .bls genesisState)
    (run : Run Config.mainnet .bls genesisState ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of its state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state records the header of the anchor block, with a zero state root.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- Every target participation flag in the anchor state comes from a vote.
    (flags : TargetFlagsVoted Set.univ anchorState)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The fork of the current epoch is `fork`.
    (atFork : Config.mainnet.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet current) =
      fork)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- The shuffling dependent slot of the current epoch is `dependent`.
    {dependent : Slot} (dependentOk : computeShufflingDependentSlot Preset.mainnet
      (computeEpochAtSlot Preset.mainnet current) = .ok dependent)
    -- The anchor block is at or before it.
    (anchorLe : anchorBlock.slot ≤ dependent)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- Each held block is before the current slot.
    (open_ : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.slot < current)
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block.stateRoot ≠ Vector.replicate 32 0)
    -- For each held state, with the empty slots after it up to the current slot:
    (states : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        -- The blocks of the chain to the state spend at most the mainnet allowance.
        (∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
          count spent ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance) ∧
        -- On those slots, the signers hold at most the active balance.
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
        -- On those slots, the random draws of the epoch transitions end.
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- The state `justified` is that state.
    (justifiedHeld : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- The filtered node tree is not empty.
    (viable : store.getFilteredNodeTree Config.mainnet fork ≠ .ok [])
    -- The finalized epoch is not genesis, where the head filter skips the finalized block.
    (past : store.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH) :
    -- The store has a head, whose state goes through the empty slots and names a proposer.
    ∃ (head : ForkChoiceNode) (state slotted : BeaconState Preset.mainnet fork)
      (proposer : ValidatorIndex) (validator : Validator),
      store.getHead Config.mainnet fork = .ok head ∧
      store.blockStates[head.root]? = some ⟨fork, state⟩ ∧
      processSlots Config.mainnet .bls state current = .ok slotted ∧
      getBeaconProposerIndex slotted = .ok proposer ∧
      getValidator slotted proposer = .ok validator ∧
      -- Let the proposer be unslashed, and the active balance more than 1.5 ETH.
      (validator.slashed = false →
        (∀ total, getTotalActiveBalance slotted = .ok total →
          3 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) →
        -- Take an honest block for this state, with no attestation, made with its secret key.
        ∀ (sources : BlockSources Preset.mainnet fork) (key : Signatures.SecretKey)
          (vrfSeed : Bytes32) (block : BeaconBlock Preset.mainnet fork),
          HonestBlock Config.mainnet slotted key vrfSeed block →
          block.body.attestations.data = #[] →
          validator.pubkey = Signatures.skToPk key →
          -- Assume its withdrawals and payload step passes on the state after its header.
          (∀ headed, processBlockHeader slotted block = .ok headed →
            ∀ bellatrix : .bellatrix ≤ fork, ∃ executed, processBlockExecution Config.mainnet
              .bls sources.engine headed block.body bellatrix = .ok executed) →
          -- Then the block builds on the head, it passes, and its state has a root.
          block.parentRoot = head.root ∧ ∃ after stateRoot,
            processBlock Config.mainnet .bls sources.engine slotted block = .ok after ∧
            SszType.hashTreeRoot after = .ok stateRoot ∧
            -- Signed by its key with that state root, with its data available, the node adds it.
            ∀ (signed : SignedBeaconBlock Preset.mainnet fork) (root : Root),
              signed.message = { block with stateRoot } →
              SszType.hashTreeRoot signed.message = .ok root →
              (∀ before : fork < .pq, getBlockSignature Config.mainnet slotted signed.message key =
                .ok (signed.signature before)) →
              validateDataAvailability Config.mainnet sources signed.message root = .ok () →
              ∃ added, store.onBlock Config.mainnet .bls sources signed = .ok added) := by
  have consensus : fork.consensus = fork := atFork ▸ Config.consensusForkAtEpoch_consensus _
  have early := Config.lt_nextConsensusFork_of_consensusForkAtEpoch (by decide) atFork
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have beforePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have reachable := reached.reachable
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have allowance := fun root state found => (states root state found).1
  have signers := fun root state found => (states root state found).2.1
  have draws := fun root state found => (states root state found).2.2
  obtain ⟨bodyRoot, body, tiedEq⟩ := tied
  obtain ⟨advance, head, headOk⟩ := reached.heldStates_advance_and_head_mainnet gloas consensus
    (UInt64.le_of_eq anchorSlot) boundary unknown started holds currentOk early within bounded
    allowance signers draws justifiedHeld
  -- The block and the state of the head.
  obtain ⟨headBlock, headKnown⟩ := Store.getHead_known headOk
  obtain ⟨tipBlock, rfl⟩ := reachable.block_of_fork headKnown
  obtain ⟨state, held, -⟩ := reached.blockStatesFromParents headKnown
  have header : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot := by
    rw [tiedEq]
    exact ⟨rfl, rfl, rfl, body⟩
  obtain ⟨tipSlot, headerSlot, headerProposer, headerParent, headerBody⟩ :=
    reachable.blockState_latestBlockHeader anchorSlot header headKnown held
  have later : state.slot < current := tipSlot ▸ open_ _ _ headKnown
  obtain ⟨slotted, slottedOk⟩ := advance _ _ _ held later (UInt64.le_refl _)
  have atSlot := (processSlots_slot slottedOk).2
  -- The run from genesis to the state at the current slot names a registered proposer.
  obtain ⟨current', clock', -, statesLe⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans clock')
  obtain ⟨toHead⟩ := reachable.nonempty_run_of_blockState reached.blockStatesFromParents
    (fun next scheduled _ _ found =>
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ found)).trans_lt (early next scheduled)) held
  obtain ⟨toSlot⟩ := run_of_processSlots slottedOk early
  have whole := (run.append toHead).append toSlot
  obtain ⟨proposer, proposes, registered⟩ :=
    whole.getBeaconProposerIndex_ok (by decide) genesis fulu
  obtain ⟨validator, found⟩ : ∃ validator, getValidator slotted proposer = .ok validator :=
    ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem registered)⟩
  refine ⟨head, state, slotted, proposer, validator, headOk, held, slottedOk, proposes, found, ?_⟩
  intro unslashed large sources key vrfSeed block honest noVotes owned executes
  have blockSlot : block.slot = current := honest.slot.trans atSlot
  have blockProposer : block.proposerIndex = proposer :=
    Except.ok.inj (honest.proposer.symm.trans proposes)
  subst blockProposer
  -- The state at the current slot keeps the facts of a chain.
  obtain ⟨number, spent, reaches⟩ := reached.chain_of_held slots (UInt64.le_of_eq anchorSlot)
    consensus currentOk early bounded signers held
  have spentLe := allowance _ _ held _ _ reaches
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  have conditions := (chainConditions_mainnet started).spend spentLe
  have parentHolds := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe ((Nat.div_le_div_right ahead.le).trans within)
  have across : processSlotsAcross Config.mainnet .bls ⟨fork, state⟩ current =
      .ok ⟨fork, slotted⟩ := by
    rw [processSlotsAcross_of_before early, slottedOk]
    rfl
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  obtain ⟨-, advancedAcross⟩ := processSlotsAcross_ok_iff.mp across
  have slottedHolds := ChainHolds.of_advanceSlotsAcross conditions (Nat.le_refl _) _ parentHolds
    (by dsimp only; rw [Nat.add_sub_cancel' ahead.le]; exact within)
    (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
    (.of_lt_pq (by dsimp only; rw [Nat.add_sub_cancel' ahead.le, far]; omega)) advancedAcross
  have light : effectiveBalanceSum slotted ≤ 2 ^ 57 :=
    ChainHolds.effectiveBalanceSum_le conditions slottedHolds (by rw [atSlot]; exact within)
  -- The latest header is that of the head block, whose root is the head.
  have unfilled : state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
    by_cases same : tipBlock = anchorBlock
    · obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents headKnown
      simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
        at keptFound
      rw [keptFound, isAnchor same, tiedEq]
    · obtain ⟨-, -, bodyRoot, -, header⟩ := reachable.blockState_header headKnown held same
      rw [header]
  have filled := processSlots_latestBlockHeader_of_zero unfilled
    (reachable.blockState_root headKnown held) (nonzero _ _ headKnown) slottedOk
  have parentHead : SszType.hashTreeRoot slotted.latestBlockHeader = .ok head.root := by
    rw [filled]
    have rooted := (BeaconBlock.hashTreeRoot_header headerBody).trans (reachable.root headKnown)
    simp only [headerSlot, headerProposer, headerParent]
    exact rooted
  have blockParent : block.parentRoot = head.root :=
    Except.ok.inj (honest.parent.symm.trans parentHead)
  have fresh : slotted.latestBlockHeader.slot < slotted.slot := by
    rw [filled, atSlot]
    exact headerSlot ▸ tipSlot ▸ later
  -- The votes on the deposit contract have room for the vote of the block.
  have votesRoom := eth1DataVotes_size_lt_of_chain (by decide) (by decide)
    (eth1DataVotesWithinSlots_of_genesis genesis) (run.append toHead).chainSteps across
  -- The steps before the operations pass, and the operations change nothing.
  have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) fulu, beforePq⟩
  have beforeHeze : fork < .hegota := Nat.lt_trans gloas (by decide)
  obtain ⟨input, startedOk, -, kept⟩ := stateBeforeOperations_honestBlock (checks := .bls)
    (engine := sources.engine) (by decide) (fun _ => rfl) honest
    ⟨validator, found, fun _ => owned, unslashed⟩
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (fun pq => absurd pq (Nat.not_le_of_lt beforePq)) fresh votesRoom (by decide)
    (fun late => absurd late notGloas) (fun _ => executes) (fun late => absurd late notGloas)
    (fun late => absurd late notGloas)
  -- The empty sync aggregate passes on the state before the operations.
  have matched : BalancesMatch input := by
    obtain ⟨steps, rfl⟩ := stateBeforeOperations_ok startedOk
    exact (frame_operationsInput (.of_run steps)).balancesMatch
      slottedHolds.invariant.balancesMatch
  have inputWithin := BeaconState.registryWithinLimit_of_lt gloas input
  -- The state before the operations holds the root of the slot before the current one.
  have previous : (Uint64.saturatingSub input.slot 1).toNat = current.toNat - 1 := by
    rw [Uint64.toNat_saturatingSub, kept.slot, atSlot]
    rfl
  have bound : current.toNat / 32 ≤ 2 ^ 40 + 6500 := by rw [← length]; omega
  have ring : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  obtain ⟨synced, syncedOk⟩ := processSyncAggregate_exists_of_empty (config := Config.mainnet)
    (checks := .bls) (state := input) altair (honest.syncBits altair)
    (honest.syncSignature altair)
    (getBlockRootAtSlot_exists (by rw [previous, kept.slot, atSlot]; omega)
      (by rw [previous, ring]; omega) (by rw [previous, ring, kept.slot, atSlot]; omega)
      (by rw [ring]; decide))
    (syncParticipantReward_exists_mainnet inputWithin
      (by unfold effectiveBalanceSum; rw [kept.validators]; exact light))
    (fun key member => by
      rw [kept.syncCommittee] at member
      obtain ⟨validator, listed, same⟩ := List.mem_map.mp
        ((whole.syncCommittee_keys genesis altair).1 key member)
      exact ⟨validator, by rw [kept.validators]; exact listed, same⟩)
    inputWithin matched
  have processed : processBlock Config.mainnet .bls sources.engine slotted block = .ok synced := by
    unfold processBlock
    simp only [altair, and_self, ↓reduceDIte, processBlockAltair, bind_ok_iff]
    refine ⟨input, startedOk, input, ?_, syncedOk⟩
    -- The honest block has no slashing, exit, change, request, attestation or deposit.
    have noDeposits := honest.deposits_eq_empty_of_fusaka fulu beforeHeze
    exact processOperations_honestBlock honest
      (fun before => by rw [expectedDepositCount_of_fusaka fulu, noDeposits]; rfl)
      (by rw [noVotes]; rfl) (fun pq => absurd pq (Nat.not_le_of_lt beforePq))
      (fun before => by rw [noDeposits]; rfl) (fun late => absurd late notGloas)
  obtain ⟨stateRoot, rooted⟩ := SszType.hashTreeRoot_total (BeaconState.sized_of_lt gloas synced)
  refine ⟨blockParent, synced, stateRoot, processed, rooted, ?_⟩
  intro signed root message hash signedBy available
  have signature := verifyBlockSignature_of_getBlockSignature beforePq
    (by rw [message]; exact found) owned
    (by rw [message]; show computeEpochAtSlot _ block.slot = _; rw [blockSlot, ← atSlot]; rfl)
    (signedBy beforePq)
  clear signedBy
  obtain ⟨_, sig, xmssSig⟩ := signed
  dsimp only at message hash signature available ⊢
  subst message
  -- The new state root of the block, computed on the head state, is that of `synced`.
  have computed : computeNewStateRoot Config.mainnet .bls sources.engine state block =
      .ok stateRoot := by
    refine computeNewStateRoot_eq_ok_iff.mpr ⟨synced, stateTransition_eq_result
      { advanced := slotted
        advancedOk := ?_
        block :=
          { signatureOk := fun checked => absurd checked Bool.false_ne_true
            processed := synced
            processedOk := processed
            rootOk := fun checked => absurd checked Bool.false_ne_true } }, rooted⟩
    rw [blockSlot]
    exact slottedOk
  have anchorLt : anchorState.slot < current := by
    obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
    exact anchorSlot ▸ open_ _ _ anchorFound
  obtain ⟨post, valid⟩ := reached.validateOnBlock_of_computeNewStateRoot electra consensus
    holds.invariant slots (UInt64.le_of_eq anchorSlot) currentOk early anchorLt headOk viable past
    (Store.blockState_ok_iff.mpr held) blockParent blockSlot computed
    (fun other otherOk => by
      rw [blockSlot, slottedOk, Except.ok.injEq] at otherOk
      exact otherOk ▸ signature)
    (fun late => absurd late notGloas) available
    (by simp [attesterSlashingsAllowed, honest.attesterSlashings])
  -- The state after the block in the store is `synced`.
  have accepted : stateTransition Config.mainnet .bls sources.engine state
      { message := { block with stateRoot }, signature := sig, xmssSignature := xmssSig } true =
      .ok synced :=
    stateTransition_eq_result
      { advanced := slotted
        advancedOk := blockSlot ▸ slottedOk
        block :=
          { signatureOk := fun _ => signature
            processed := synced
            processedOk := (processBlock_stateRoot _ _ _ _ _ _).trans processed
            rootOk := fun _ => rooted } }
  obtain ⟨_, preFound, -, -, transitioned⟩ := Store.validateOnBlock_ok valid
  dsimp only at preFound transitioned
  rw [blockParent, held, Option.some.injEq] at preFound
  subst preFound
  rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      (by rw [blockSlot]; exact early next scheduled), accepted, Except.ok.injEq] at transitioned
  subst transitioned
  have free := honest.blockSpend_eq_zero_of_fusaka fulu beforePq
  exact reached.onBlock_exists_mainnet electra (UInt64.le_of_eq anchorSlot) boundary unknown
    started holds flags currentOk atFork within dependentOk anchorLe bounded allowance signers draws
    (fun late => absurd late notGloas) justifiedHeld (fun late => absurd late notGloas) hash valid
    (honest.blockBounded_of_fusaka fulu beforePq BlockLimits.mainnet)
    (fun _ _ spent preHeld prior _ => by
      rw [free]
      cases spent
      exact allowance _ _ preHeld _ _ prior)
    (fun total totalOk => large total (by
      rw [← processBlock_getTotalActiveBalance processed]
      exact totalOk))

end Main

end EthLib.Consensus
