module

public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Gossip.Block
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.Transition.AssignedProposers
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.ExitSlashing
import EthLib.Consensus.Proofs.Gossip.BlockHandler
public import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator

/-!
# Proofs: cross-node portability of accepted proposer slashings

A proposer slashing that one node accepts on gossip is valid evidence on another node.

The other node can take a held state and advance it to a later slot, before any block step.

Processing the slashing there slashes the proposer, if the proposer is still slashable.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

section Evidence

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A header signature that the topic accepts in one state passes in the block step of another. -/
private theorem checkHeaderSignature_of_isValidHeaderSignature
    {base one other : BeaconState preset fork}
    (toOne : SigningContextKept base one) (toOther : SigningContextKept base other)
    {pubkey : Cryptography.Bls.BLSPubkey} {signed : SignedBeaconBlockHeader}
    (valid : isValidHeaderSignature config checks one pubkey signed = .ok true) :
    checkHeaderSignature config checks other pubkey signed = .ok () := by
  simp only [isValidHeaderSignature, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at valid
  obtain ⟨domain, domainOk, signingRoot, rootOk, checked⟩ := valid
  unfold checkHeaderSignature
  rw [toOne.getDomain_eq toOther, domainOk, liftAccessor_ok.mpr rfl, ok_bind, rootOk,
    liftSsz_ok.mpr rfl, ok_bind]
  exact ensure_ok_iff.mpr checked

/-- What an accepted proposer slashing says about the state of the head. -/
private theorem accepted {store : Store preset fork} {seen : Seen} {slashing : ProposerSlashing}
    -- The proposer slashing passes gossip validation.
    (ok : validateProposerSlashing config checks seen store slashing = .ok .accept) :
    -- The head state holds the proposer, the headers conflict, and both signatures are valid.
    ∃ state proposer, store.headState config = .ok state ∧
      state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
        some proposer ∧
      slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot ∧
      slashing.signedHeader1.message.proposerIndex =
        slashing.signedHeader2.message.proposerIndex ∧
      slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
      isValidHeaderSignature config checks state proposer.pubkey slashing.signedHeader1 =
        .ok true ∧
      isValidHeaderSignature config checks state proposer.pubkey slashing.signedHeader2 =
        .ok true := by
  unfold validateProposerSlashing at ok
  simp only [Networking.Gossip.ValidationResult.andThenM_eq_ok_accept,
    Networking.Gossip.ignoreUnless_eq_accept, Networking.Gossip.rejectUnless_eq_accept,
    beq_iff_eq, bne_iff_ne, ne_eq] at ok
  obtain ⟨-, slots, proposers, differ, ok⟩ := ok
  obtain ⟨state, head, ok⟩ := bind_ok_iff.mp ok
  cases found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? with
  | none =>
    simp only [found, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at ok
  | some proposer =>
    simp only [found, Networking.Gossip.ValidationResult.andThenM_eq_ok_accept,
      Networking.Gossip.rejectUnless_eq_accept] at ok
    obtain ⟨-, ok⟩ := ok
    obtain ⟨valid1, first, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨accept1, ok⟩ := Networking.Gossip.ValidationResult.andThenM_eq_ok_accept.mp ok
    rw [Networking.Gossip.rejectUnless_eq_accept] at accept1
    subst accept1
    obtain ⟨valid2, second, ok⟩ := bind_ok_iff.mp ok
    simp only [pure, Except.pure, Except.ok.injEq, Networking.Gossip.rejectUnless_eq_accept] at ok
    subst ok
    exact ⟨state, proposer, head, found, slots, proposers, differ, first, second⟩

end Evidence

section Room

variable {preset : Preset} {fork : Fork} {config : Config}

/-- From Electra, a state within the chain bounds has room to slash any validator of its registry.

The proportional slashing multiplier must be at least one, and eight times the budget below `2^64`.

Its proposer, the whistleblower, must be a validator of the registry too. -/
theorem ChainHolds.slashRoom [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- The fork is at least Electra.
    (electra : .pectra ≤ fork)
    -- The proportional slashing multiplier is at least one.
    (heavy : 1 ≤ (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain conditions hold over the window.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The window fits before the last epoch and the budget fits in 64 bits.
    (fits : startEpoch + epochs ≤ lastEpoch) (small : budget * 8 < 2 ^ 64)
    {state : BeaconState preset fork}
    -- The state satisfies the chain invariant.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The state epoch lies inside the window.
    (le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs)
    -- The current proposer is computed and registered.
    {proposer : ValidatorIndex} (proposes : getBeaconProposerIndex state = .ok proposer)
    -- The proposer index is in bounds.
    (registered : proposer.toNat < state.validators.data.size)
    {index : ValidatorIndex} {validator : Validator}
    -- The target validator is present in the registry.
    (found : state.validators.data[index.toNat]? = some validator) :
    -- The state has room to slash the validator.
    SlashRoom config state validator index := by
  have bounded := holds.bounded
  have started := holds.started
  have run := holds.run conditions (by omega)
  have effectiveLe := bounded.effective_le run le
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have matched := holds.invariant.balancesMatch
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT :=
    UInt64.pos_iff_ne_zero.mpr run.positive.increment
  have tripled := run.tripled
  have own : validator.effectiveBalance.toNat ≤ effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    exact List.le_sum_of_mem (List.mem_map_of_mem
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)))
  have firstLe := run.first_le_ceilingAt fits started
  have exitRoom := run.exitRoom
  have ceilingLe : ((start.afterChain step blocks ((getCurrentEpoch state).toNat -
      startEpoch)).ceilingAt preset budget ((getCurrentEpoch state).toNat - startEpoch)) ≤
      (start.afterChain step blocks ((getCurrentEpoch state).toNat -
      startEpoch)).ceilingAt preset budget epochs := by
    unfold RunStart.ceilingAt
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have sized := RunBounded.size_le bounded
  have cost : exitCost preset state ≤ (start.afterChain step blocks
      ((getCurrentEpoch state).toNat - startEpoch)).exitStep preset budget := by
    refine (exitCost_le state).trans ?_
    unfold RunStart.exitStep
    have := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) effectiveLe
    omega
  have churnLe : exitChurnCeiling config state ≤ exitChurnBound preset config budget := by
    unfold exitChurnCeiling exitChurnBound
    omega
  have churnRoom := run.churnRoom
  have carried := bounded.exitChurn electra
  have epochRoom := run.epochRoom
  have supply := bounded.supply
  have supplyRoom := run.supplyRoom
  have supplyLe : ((getCurrentEpoch state).toNat - startEpoch) *
      preset.epochIssuanceBeforeAltair budget ≤
      epochs * preset.epochIssuanceBeforeAltair budget := Nat.mul_le_mul_right _ le
  refine ⟨?_, by omega, Uint64.ne_zero_of_neZero_toNat, fun amount read => ?_, fun _ => ?_, ?_, ?_⟩
  · exact initiateValidatorExit_total_of_electra electra run.configPositive.exitQuotient
      (sized.trans run.load.1) (by omega) increment run.minimum run.maximum inside
      (bound := (start.afterChain step blocks ((getCurrentEpoch state).toNat -
        startEpoch)).ceilingAt preset budget ((getCurrentEpoch state).toNat - startEpoch) + 1)
      (by omega) (bounded.queue electra)
      (fun v member set => (bounded.exits v member set).trans (Nat.le_succ _)) (by omega)
      (by omega)
  · have slashed := bounded.slashed
    have entry : amount.toNat ≤ slashedBalanceSum state := by
      unfold readCircular at read
      split at read
      · cases read
      · cases read
        unfold slashedBalanceSum
        exact List.le_sum_of_mem (List.mem_map_of_mem (Vector.mem_toList_iff.mpr
          (Vector.getElem_mem _)))
    have slashedRoom := run.slashed fork
    have twice := Nat.mul_le_mul_left (start.afterChain step blocks
      ((getCurrentEpoch state).toNat - startEpoch)).slashed (Nat.add_le_add_right heavy 1)
    omega
  · rw [UInt64.toNat_div]
    have weight : PROPOSER_WEIGHT.toNat = 8 := rfl
    rw [weight]
    have := Nat.div_le_self validator.effectiveBalance.toNat
      ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat
    omega
  · refine ⟨proposer, _, proposes, getBalance_eq_ok_iff.mpr
      (Array.getElem?_eq_getElem (matched ▸ registered)), ?_⟩
    have := balance_le_balanceSum state (matched ▸ registered)
    omega
  · exact ⟨_, getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem (matched ▸ inside))⟩

end Room

section Chain

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- The chain of blocks from the anchor state to a held state. -/
private theorem chain_of_held {limits : BlockLimits}
    -- The store is forward-reachable from the anchor with BLS checks enabled.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Slot duration is positive and the anchor block is not after its state.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork) {current : Slot}
    -- The current slot of the store is computed.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- No successor consensus fork is due at the current slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Every non-anchor block satisfies the block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some block → block ≠ anchorBlock → BlockBounded limits block.body)
    -- Every held state satisfies the signer bound through the current slot.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- The target state is held in the store.
    (held : store.blockStates[root]? = some state) :
    -- A bounded chain reaches the held state from the anchor.
    ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count spent
      ⟨fork, state⟩ := by
  obtain ⟨current', currentOk', -, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  refine reached.reachable.blockState_induction reached.blockStatesFromParents
    (fun _ state => ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count
      spent ⟨fork, state⟩) (fun _ _ => ⟨0, 0, .start⟩) ?_ held
  intro root block parentState state checks engine signed found stateHeld other allowed message
    parentHeld transitioned ⟨count, spent, prior⟩
  subst allowed
  subst message
  obtain ⟨later, atSlot⟩ := stateTransition_slot transitioned
  have stateLe := UInt64.le_iff_toNat_le.mp (statesLe _ _ stateHeld)
  rw [atSlot] at stateLe
  refine ⟨_, _, .block (engine := engine) (validateResult := true) prior
    (bounded _ _ found other) ?_ ?_⟩
  · intro steps below
    exact signers _ _ parentHeld steps (by dsimp only at below ⊢; omega)
  · rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      stateLe.trans_lt (early next scheduled)]
    exact transitioned

/-- A consensus run reaches a held state from the anchor state. -/
private theorem held_context {checks : SignatureChecks}
    -- The store is forward-reachable from the anchor.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- Slot duration is positive and the anchor block is not after its state.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The current slot of the store is computed.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- No successor consensus fork is due at the current slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {root : Root} {state : BeaconState preset fork}
    -- The target state is held in the store.
    (held : store.blockStates[root]? = some state) :
    -- A consensus run connects the anchor state to the held state.
    Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) := by
  obtain ⟨current', currentOk', -, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  exact reached.reachable.nonempty_run_of_blockState reached.blockStatesFromParents
    (fun next scheduled _ _ found =>
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ found)).trans_lt (early next scheduled)) held

/-- A proposer slashing that one node accepts does on another node what slashing the proposer does.

Both nodes build their stores from one anchor state, and the proposer is in its registry.

It holds at any preset, on a held state of the other node advanced to a slot, before a block.

No upgrade to a later consensus fork may be due at either node. -/
theorem processProposerSlashing_eq_slashValidator_of_validateProposerSlashing
    {checks : SignatureChecks} {anchorBlock' : BeaconBlock preset fork}
    {here there : Store preset fork}
    -- The first node built its store from the anchor state.
    (hereReached : Store.ForwardReachableWith config checks anchorState anchorBlock here)
    -- The second node built its store from the same anchor state.
    (thereReached : Store.ForwardReachableWith config checks anchorState anchorBlock' there)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block of the first node is not after the anchor state.
    (hereAnchor : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block of the second node is not after the anchor state.
    (thereAnchor : anchorBlock'.slot ≤ anchorState.slot)
    -- The first node computes its current slot.
    {hereSlot thereSlot : Slot} (hereNow : here.getCurrentSlot config = .ok hereSlot)
    -- The second node computes its current slot.
    (thereNow : there.getCurrentSlot config = .ok thereSlot)
    -- No upgrade to a later consensus fork is due at the current slot of the first node.
    (hereEarly : ∀ next ∈ config.nextConsensusFork fork,
      hereSlot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Nor at the current slot of the second node.
    (thereEarly : ∀ next ∈ config.nextConsensusFork fork,
      thereSlot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {seen : Seen} {slashing : ProposerSlashing}
    -- The first node accepts the proposer slashing on gossip.
    (accepts : validateProposerSlashing config checks seen here slashing = .ok .accept)
    -- The proposer is in the registry of the anchor state.
    (registered : slashing.signedHeader1.message.proposerIndex.toNat <
      anchorState.validators.data.size)
    {root : Root} {parent state : BeaconState preset fork} {slot : Slot}
    -- The second node holds `parent` on some branch.
    (held : there.blockStates[root]? = some parent)
    -- The slot `slot` is not after the current slot of the second node.
    (notFuture : slot ≤ thereSlot)
    -- Advancing `parent` to `slot` gives `state`.
    (advanced : processSlots config checks parent slot = .ok state)
    {validator : Validator}
    -- The proposer is `validator` in `state`.
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator)
    -- It is still slashable there.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    -- Processing the slashing on `state` gives the same result as slashing the proposer.
    processProposerSlashing config checks state slashing =
      liftAccessor (slashValidator config state slashing.signedHeader1.message.proposerIndex) := by
  -- The head state of the first node keeps the signing context of the anchor.
  obtain ⟨head, signer, headOk, atHead, sameSlot, sameProposer, distinct, valid1, valid2⟩ :=
    accepted accepts
  obtain ⟨headRoot, headHeld⟩ := Store.exists_blockStates_of_headState headOk
  obtain ⟨toHead⟩ := held_context hereReached slots hereAnchor hereNow hereEarly headHeld
  -- So does the state of the second node.
  obtain ⟨toParent⟩ := held_context thereReached slots thereAnchor thereNow thereEarly held
  obtain ⟨toState⟩ := run_of_processSlots advanced fun next scheduled =>
    (UInt64.le_iff_toNat_le.mp notFuture).trans_lt (thereEarly next scheduled)
  have keptHead : SigningContextKept anchorState head := .of_chainSteps toHead.chainSteps
  have keptState : SigningContextKept anchorState state :=
    .of_chainSteps (toParent.append toState).chainSteps
  -- Both states read the key that the anchor state holds at the index.
  obtain ⟨base, baseFound⟩ : ∃ base,
      anchorState.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
        some base := ⟨_, Array.getElem?_eq_getElem registered⟩
  obtain ⟨atHead', atHead'Found, headKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix keptHead.keys baseFound
  obtain ⟨atState, atStateFound, stateKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix keptState.keys baseFound
  rw [atHead] at atHead'Found
  obtain rfl := Option.some.inj atHead'Found
  rw [getValidator_eq_ok_iff.mp found] at atStateFound
  obtain rfl := Option.some.inj atStateFound
  have key : validator.pubkey = signer.pubkey := stateKey.trans headKey.symm
  exact processProposerSlashing_eq_slashValidator sameSlot sameProposer distinct found slashable
    (key ▸ checkHeaderSignature_of_isValidHeaderSignature keptHead keptState valid1)
    (key ▸ checkHeaderSignature_of_isValidHeaderSignature keptHead keptState valid2)

end Chain

section Mainnet

variable {fork : Fork} {genesis : ForkedBeaconState Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock anchorBlock' : BeaconBlock Preset.mainnet fork}
  {here there : Store Preset.mainnet fork}

/-- From Fulu, a proposer slashing that one mainnet node accepts succeeds on a state of another.

The anchor state follows genesis and is within the mainnet chain bounds, from an epoch up to `2^40`.

It assumes the signer bound, the block limits and the allowance on every branch of the other. -/
theorem processProposerSlashing_of_validateProposerSlashing
    -- The fork of the chain is from Fulu.
    (fulu : .fusaka ≤ fork)
    -- It is a consensus fork, not a fork that only changes the blob parameters.
    (consensus : fork.consensus = fork)
    -- The genesis state starts a valid mainnet chain.
    (begins : Genesis Config.mainnet .bls genesis)
    -- A run reaches the shared anchor state from genesis.
    (first : Run Config.mainnet .bls genesis ⟨fork, anchorState⟩)
    -- The first epoch of the chain is at most `2^40`.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The shared anchor state satisfies the mainnet chain bounds.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The first node built its store from the anchor state with BLS checks enabled.
    (hereReached : Store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock here)
    -- The second node built its store from the same anchor state with BLS checks enabled.
    (thereReached : Store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock' there)
    -- The first node anchor block is not after the anchor state.
    (hereAnchor : anchorBlock.slot ≤ anchorState.slot)
    -- The second node anchor block is not after the anchor state.
    (thereAnchor : anchorBlock'.slot ≤ anchorState.slot)
    -- The first node computes its current slot.
    {hereSlot thereSlot : Slot} (hereNow : here.getCurrentSlot Config.mainnet = .ok hereSlot)
    -- The second node computes its current slot.
    (thereNow : there.getCurrentSlot Config.mainnet = .ok thereSlot)
    -- No successor consensus fork is due at the first node.
    (hereEarly : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      hereSlot.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- No successor consensus fork is due at the second node.
    (thereEarly : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      thereSlot.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Assume that every block of the second node but its anchor block keeps the block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      there.blocks[root]? = some block → block ≠ anchorBlock' →
        BlockBounded BlockLimits.mainnet block.body)
    -- Assume that every branch of the second node stays within the chain allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      there.blockStates[root]? = some state → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- Assume that every held state of the second node keeps the signer bound to the current slot.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      there.blockStates[root]? = some state →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (thereSlot.toNat - state.slot.toNat))
    {seen : Seen} {slashing : ProposerSlashing}
    -- The first node accepts the proposer slashing on gossip.
    (accepts : validateProposerSlashing Config.mainnet .bls seen here slashing = .ok .accept)
    -- The proposer was already registered in the shared anchor state.
    (registered : slashing.signedHeader1.message.proposerIndex.toNat <
      anchorState.validators.data.size)
    {root : Root} {parent state : BeaconState Preset.mainnet fork} {slot : Slot}
    -- The second node holds the parent state on some branch.
    (held : there.blockStates[root]? = some parent)
    -- The target slot is not after the current slot of the second node.
    (notFuture : slot ≤ thereSlot)
    -- The epoch of the target slot is at most 6500 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Advancing the held state to the target slot succeeds.
    (advanced : processSlots Config.mainnet .bls parent slot = .ok state)
    {validator : Validator}
    -- The validator record is present in the advanced state.
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator)
    -- The validator is still slashable at the advanced state.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    -- Processing the slashing on the advanced state succeeds, and marks the validator slashed.
    ∃ after, processProposerSlashing Config.mainnet .bls state slashing = .ok after ∧
      slashedFlag after slashing.signedHeader1.message.proposerIndex = .ok true := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have slotLe := UInt64.le_iff_toNat_le.mp notFuture
  rw [processProposerSlashing_eq_slashValidator_of_validateProposerSlashing hereReached
    thereReached slots hereAnchor thereAnchor hereNow thereNow hereEarly thereEarly accepts
    registered held notFuture advanced found slashable]
  -- The state keeps the facts of a chain.
  obtain ⟨count, spent, reaches⟩ :=
    chain_of_held thereReached slots thereAnchor consensus thereNow thereEarly bounded signers held
  have spentLe := allowance _ _ held _ _ reaches
  obtain ⟨later, atSlot⟩ := processSlots_slot advanced
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  have conditions := (chainConditions_mainnet started).spend spentLe
  have parentHolds := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe ((Nat.div_le_div_right ahead.le).trans within)
  have across : processSlotsAcross Config.mainnet .bls ⟨fork, parent⟩ slot =
      .ok ⟨fork, state⟩ := by
    rw [processSlotsAcross_of_before fun next scheduled =>
      slotLe.trans_lt (thereEarly next scheduled), advanced]
    rfl
  obtain ⟨-, run⟩ := processSlotsAcross_ok_iff.mp across
  have stateHolds := ChainHolds.of_advanceSlotsAcross conditions (Nat.le_refl _) _ parentHolds
    (by dsimp only; rw [Nat.add_sub_cancel' ahead.le]; exact within)
    (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega)) run
  -- The state follows genesis, so its proposer is a validator of the registry.
  obtain ⟨toParent⟩ := held_context thereReached slots thereAnchor thereNow thereEarly held
  obtain ⟨toState⟩ := run_of_processSlots advanced fun next scheduled =>
    slotLe.trans_lt (thereEarly next scheduled)
  obtain ⟨proposer, proposes, inside⟩ :=
    ((first.append toParent).append toState).getBeaconProposerIndex_ok (by decide) begins fulu
  have room := ChainHolds.slashRoom electra (by cases fork <;> decide) conditions (Nat.le_refl _)
    (by decide) stateHolds (by rw [getCurrentEpoch_toNat, atSlot]; omega) proposes inside
    (getValidator_eq_ok_iff.mp found)
  obtain ⟨after, done⟩ :=
    slashValidator_total_of_room (Preset.slashingDivisorsPositive_mainnet fork) found room
  exact ⟨after, liftAccessor_ok.mpr done, (slashValidator_slashedFlag done).1⟩

end Mainnet

end EthLib.Consensus
