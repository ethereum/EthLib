module

public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.Containers.Forked
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.SlashingAccepted
import EthLib.Consensus.Proofs.Gossip.Block
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.Transition.AssignedProposers

/-!
# Proofs: cross-node portability of accepted proposer slashings

A proposer slashing accepted on one node slashes the proposer on every slashable branch of another.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

section Evidence

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Two states that keep the context of one state give a validator of that state one key. -/
private theorem same_key {base one other : BeaconState preset fork}
    (toOne : SigningContextKept base one)
    (toOther : SigningContextKept base other) {i : Nat} (inside : i < base.validators.data.size)
    {v w : Validator} (atOne : one.validators.data[i]? = some v)
    (atOther : other.validators.data[i]? = some w) : w.pubkey = v.pubkey := by
  have read : ∀ {s : BeaconState preset fork} {x : Validator}, SigningContextKept base s →
      s.validators.data[i]? = some x → (validatorKeys base)[i]? = some x.pubkey := by
    intro s x kept found
    have long : i < (validatorKeys base).length := by simpa [validatorKeys] using inside
    obtain ⟨rest, whole⟩ := kept.keys
    have key : (validatorKeys s)[i]? = some x.pubkey := by simp [validatorKeys, found]
    rw [← key, ← whole, List.getElem?_append_left long]
  exact Option.some.inj ((read toOther atOther).symm.trans (read toOne atOne))

/-- A header signature that the topic accepts in one state passes in the block step of another. -/
private theorem header_kept (beforePq : fork < .pq) {base one other : BeaconState preset fork}
    (toOne : SigningContextKept base one) (toOther : SigningContextKept base other)
    {v w : Validator} (key : w.pubkey = v.pubkey) {signed : SignedBeaconBlockHeader fork}
    (valid : isValidHeaderSignature config checks one v.pubkey v.xmssPubkey signed = .ok true) :
    checkHeaderSignature config checks other w.pubkey w.xmssPubkey signed = .ok () := by
  have domains : getDomain config other DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset signed.message.slot)) =
        getDomain config one DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset signed.message.slot)) := by
    simp only [getDomain, toOne.forkVersions, toOther.forkVersions, toOne.genesisValidatorsRoot,
      toOther.genesisValidatorsRoot, Option.getD_some, getCurrentEpoch]
  simp only [isValidHeaderSignature, isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch,
    signingRootAtEpoch, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at valid
  obtain ⟨signingRoot, ⟨domain, domainOk, rootOk⟩, checked⟩ := valid
  rw [SignatureChecks.verifyAt_of_lt_pq _ beforePq] at checked
  unfold checkHeaderSignature
  rw [domains, domainOk, liftAccessor_ok.mpr rfl, ok_bind, rootOk, liftSsz_ok.mpr rfl, ok_bind]
  refine ensure_ok_iff.mpr ?_
  rw [SignatureChecks.verifyAt_of_lt_pq _ beforePq, key]
  exact checked

/-- A check that rejects and is followed by an accepted outcome holds. -/
private theorem of_reject {ε : Type} {c : Bool} {reason : String}
    {next : Unit → Except ε Networking.Gossip.ValidationResult}
    (ok : (Networking.Gossip.rejectUnless c reason).andThenM next = .ok .accept) :
    c = true ∧ next () = .ok .accept := by
  cases c
  · cases ok
  · exact ⟨rfl, ok⟩

/-- A check that ignores and is followed by an accepted outcome holds. -/
private theorem of_ignore {ε : Type} {c : Bool} {reason : String}
    {next : Unit → Except ε Networking.Gossip.ValidationResult}
    (ok : (Networking.Gossip.ignoreUnless c reason).andThenM next = .ok .accept) :
    c = true ∧ next () = .ok .accept := by
  cases c
  · cases ok
  · exact ⟨rfl, ok⟩

/-- What an accepted proposer slashing says about the state of the head. -/
private theorem accepted {store : Store preset} {seen : Seen} {slashing : ProposerSlashing fork}
    -- The proposer slashing passes gossip validation.
    (ok : validateProposerSlashing config checks seen store slashing = .ok .accept) :
    -- The head state holds the proposer and both headers carry valid signatures.
    ∃ state proposer, store.headState config fork checks = .ok state ∧
      state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
        some proposer ∧
      slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot ∧
      slashing.signedHeader1.message.proposerIndex =
        slashing.signedHeader2.message.proposerIndex ∧
      slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
      isValidHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
        slashing.signedHeader1 = .ok true ∧
      isValidHeaderSignature config checks state proposer.pubkey proposer.xmssPubkey
        slashing.signedHeader2 = .ok true := by
  unfold validateProposerSlashing at ok
  obtain ⟨-, ok⟩ := of_ignore ok
  obtain ⟨slots, ok⟩ := of_reject ok
  obtain ⟨proposers, ok⟩ := of_reject ok
  obtain ⟨differ, ok⟩ := of_reject ok
  rw [bind_ok_iff] at ok
  obtain ⟨state, head, ok⟩ := ok
  cases found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? with
  | none =>
    simp only [found] at ok
    cases ok
  | some proposer =>
    simp only [found] at ok
    obtain ⟨-, ok⟩ := of_reject ok
    rw [bind_ok_iff] at ok
    obtain ⟨valid1, first, ok⟩ := ok
    obtain ⟨holds, final⟩ := of_reject ok
    subst holds
    replace ok := final
    rw [bind_ok_iff] at ok
    obtain ⟨valid2, second, ok⟩ := ok
    cases valid2
    · cases ok
    exact ⟨state, proposer, head, found, by simpa using slots, by simpa using proposers,
      by simpa using differ, first, second⟩

/-- Evidence accepted in one state does in another what slashing the proposer does. -/
private theorem process_eq
    -- The fork is before PQ.
    (beforePq : fork < .pq) {base one other : BeaconState preset fork}
    -- Both states keep the signing context of the shared base state.
    (toOne : SigningContextKept base one) (toOther : SigningContextKept base other)
    {slashing : ProposerSlashing fork} {v w : Validator}
    -- The proposer was already registered in the base state.
    (inside : slashing.signedHeader1.message.proposerIndex.toNat < base.validators.data.size)
    -- The validator record at the first state.
    (atOne : one.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? = some v)
    -- The validator record at the second state.
    (atOther : other.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? = some w)
    -- Both signed headers share the same slot.
    (sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot)
    -- Both signed headers name the same proposer.
    (sameProposer : slashing.signedHeader1.message.proposerIndex =
      slashing.signedHeader2.message.proposerIndex)
    -- The two header messages differ.
    (distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message)
    -- The first header signature verifies in the first state.
    (valid1 : isValidHeaderSignature config checks one v.pubkey v.xmssPubkey
      slashing.signedHeader1 = .ok true)
    -- The second header signature verifies in the first state.
    (valid2 : isValidHeaderSignature config checks one v.pubkey v.xmssPubkey
      slashing.signedHeader2 = .ok true)
    -- The validator is still slashable in the second state.
    (slashable : isSlashableValidator w (getCurrentEpoch other) = true) :
    -- Processing the slashing reduces to slashing the proposer.
    processProposerSlashing config checks other slashing =
      liftAccessor (slashValidator config other slashing.signedHeader1.message.proposerIndex) := by
  have key := same_key toOne toOther inside atOne atOther
  delta processProposerSlashing
  dsimp only
  rw [(ensure_ok_iff (u := ())).mpr sameSlot, ok_bind,
    (ensure_ok_iff (u := ())).mpr sameProposer, ok_bind,
    (ensure_ok_iff (u := ())).mpr distinct, ok_bind, getValidator_eq_ok_iff.mpr atOther,
    liftAccessor_ok.mpr rfl, ok_bind, (ensure_ok_iff (u := ())).mpr slashable, ok_bind,
    header_kept beforePq toOne toOther key valid1, ok_bind,
    header_kept beforePq toOne toOther key valid2, ok_bind]

end Evidence

section Room

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A state with the facts of a chain has room to slash any validator, once it has a proposer. -/
private theorem room_of_chain [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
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
  {store : Store preset}

/-- The chain of blocks from the anchor state to a held state. -/
private theorem chain_of_held {limits : BlockLimits}
    -- The store is forward-reachable from the anchor with BLS checks enabled.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Slot duration is positive and the anchor block is not after its state.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork) {current : Slot}
    -- The current slot of the store is computed.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- No successor consensus fork is due at the current slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is before the PQ fork epoch.
    (pq : current.toNat / preset.SLOTS_PER_EPOCH.toNat < config.PQ_FORK_EPOCH.toNat)
    -- Every non-anchor block satisfies the block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded limits block.body)
    -- Every held state satisfies the signer bound through the current slot.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- The target state is held in the store.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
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
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  refine ⟨_, _, .block (engine := engine) (validateResult := true) prior
    (bounded _ _ found other) ?_ (.of_lt_pq ?_) ?_⟩
  · intro steps below
    exact signers _ _ parentHeld steps (by dsimp only at below ⊢; omega)
  · dsimp only
    rw [Nat.add_sub_cancel' ahead.le]
    exact (Nat.div_le_div_right stateLe).trans_lt pq
  · rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      stateLe.trans_lt (early next scheduled)]
    exact transitioned

/-- A held state keeps the signing context of the anchor state. -/
private theorem held_context {checks : SignatureChecks}
    -- The store is forward-reachable from the anchor.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Slot duration is positive and the anchor block is not after its state.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The current slot of the store is computed.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- No successor consensus fork is due at the current slot.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {root : Root} {state : BeaconState preset fork}
    -- The target state is held in the store.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    -- A consensus run connects the anchor state to the held state.
    Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) := by
  obtain ⟨current', currentOk', -, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  exact reached.reachable.nonempty_run_of_blockState reached.blockStatesFromParents
    (fun next scheduled _ _ found =>
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ found)).trans_lt (early next scheduled)) held

/-- The head state of a store at the fork of its anchor is a held state. -/
private theorem head_held {checks : SignatureChecks}
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    {state : BeaconState preset fork} (head : store.headState config fork checks = .ok state) :
    ∃ root : Root, store.blockStates[root]? = some (ForkedBeaconState.mk fork state) := by
  obtain ⟨node, ⟨f, s⟩, -, found, read⟩ := Store.headState_ok head
  obtain rfl : f = fork := reached.reachable.fork_of_blockState found
  have own : (ForkedBeaconState.mk f s).get? f = some s :=
    ForkedBeaconState.get?_self s
  rcases read with same | ⟨none, -⟩
  · rw [own, Option.some.injEq] at same
    subst same
    exact ⟨_, found⟩
  · rw [own] at none
    cases none

end Chain

/-- Every fork multiplies the slashed balances by at least one. -/
private theorem multiplier_positive : ∀ fork : Fork,
    1 ≤ (parameters Preset.mainnet fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat := by
  intro fork
  cases fork <;> decide

section Mainnet

variable {fork : Fork} {genesis : ForkedBeaconState Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock anchorBlock' : BeaconBlock Preset.mainnet fork}
  {here there : Store Preset.mainnet}

/-- Proposer slashing accepted on one node slashes the proposer on every slashable branch. -/
theorem processProposerSlashing_of_validateProposerSlashing
    -- The fork of the chain is from Fulu, and before PQ.
    (fulu : .fusaka ≤ fork) (beforePq : fork < .pq) (consensus : fork.consensus = fork)
    -- The genesis state starts a valid mainnet chain.
    (begins : Genesis Config.mainnet .bls genesis)
    -- A run reaches the shared anchor state from genesis.
    (first : Run Config.mainnet .bls genesis ⟨fork, anchorState⟩)
    -- The starting epoch is bounded.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The shared anchor state satisfies the mainnet chain bounds.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The first node built its store from the anchor state with BLS checks enabled.
    (hereReached : here.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The second node built its store from the same anchor state with BLS checks enabled.
    (thereReached : there.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock')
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
    -- The second node lies within the 6500-epoch chain window.
    (within : thereSlot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Every non-anchor block of the second node satisfies the block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      there.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock' →
        BlockBounded BlockLimits.mainnet block.body)
    -- Every branch of the second node stays within the chain allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      there.blockStates[root]? = some ⟨fork, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- Every held state of the second node satisfies the signer bound through the current slot.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      there.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (thereSlot.toNat - state.slot.toNat))
    {seen : Seen} {slashing : ProposerSlashing fork}
    -- The first node accepts the proposer slashing on gossip.
    (accepts : validateProposerSlashing Config.mainnet .bls seen here slashing = .ok .accept)
    -- The proposer was already registered in the shared anchor state.
    (registered : slashing.signedHeader1.message.proposerIndex.toNat <
      anchorState.validators.data.size)
    {root : Root} {parent state : BeaconState Preset.mainnet fork} {slot : Slot}
    -- The second node holds the parent state on some branch and targets a non-future slot.
    (held : there.blockStates[root]? = some ⟨fork, parent⟩) (notFuture : slot ≤ thereSlot)
    -- Advancing the held state to the target slot succeeds.
    (advanced : processSlots Config.mainnet .bls parent slot = .ok state)
    {validator : Validator}
    -- The validator record is present in the advanced state.
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator)
    -- The validator is still slashable at the advanced state.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    -- The block step accepts the evidence, and the validator is slashed.
    ∃ after, processProposerSlashing Config.mainnet .bls state slashing = .ok after ∧
      slashedFlag after slashing.signedHeader1.message.proposerIndex = .ok true := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) fulu
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  -- The head state of the first node keeps the signing context of the anchor.
  obtain ⟨head, signer, headOk, atHead, sameSlot, sameProposer, distinct, valid1, valid2⟩ :=
    accepted accepts
  obtain ⟨headRoot, headHeld⟩ := head_held hereReached headOk
  obtain ⟨toHead⟩ := held_context hereReached slots hereAnchor hereNow hereEarly headHeld
  -- So does the state of the second node.
  obtain ⟨toParent⟩ := held_context thereReached slots thereAnchor thereNow thereEarly held
  have slotLe := UInt64.le_iff_toNat_le.mp notFuture
  obtain ⟨toState⟩ := run_of_processSlots advanced fun next scheduled =>
    slotLe.trans_lt (thereEarly next scheduled)
  have whole := toParent.append toState
  rw [process_eq beforePq (.of_chainSteps toHead.chainSteps) (.of_chainSteps whole.chainSteps)
    registered atHead (getValidator_eq_ok_iff.mp found) sameSlot sameProposer distinct valid1
    valid2 slashable]
  -- The state keeps the facts of a chain.
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  obtain ⟨count, spent, reaches⟩ := chain_of_held thereReached slots thereAnchor consensus thereNow
    thereEarly (by rw [far]; omega) bounded signers held
  have spentLe := allowance _ _ held _ _ reaches
  obtain ⟨later, atSlot⟩ := processSlots_slot advanced
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  have slotWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    slotLe).trans within
  have conditions := (chainConditions_mainnet started).spend spentLe
  have parentHolds := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
    (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds reaches
    spentLe ((Nat.div_le_div_right ahead.le).trans slotWithin)
  have across : processSlotsAcross Config.mainnet .bls ⟨fork, parent⟩ slot =
      .ok ⟨fork, state⟩ := by
    rw [processSlotsAcross_of_before fun next scheduled =>
      slotLe.trans_lt (thereEarly next scheduled), advanced]
    rfl
  obtain ⟨-, run⟩ := processSlotsAcross_ok_iff.mp across
  have stateHolds := ChainHolds.of_advanceSlotsAcross conditions (Nat.le_refl _) _ parentHolds
    (by dsimp only; rw [Nat.add_sub_cancel' ahead.le]; exact slotWithin)
    (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
    (.of_lt_pq (by dsimp only; rw [Nat.add_sub_cancel' ahead.le, far]; omega)) run
  -- Its proposer is a validator of the registry, so the slashing has room.
  obtain ⟨proposer, proposes, inside⟩ := (first.append whole).getBeaconProposerIndex_ok
    (by decide) begins fulu
  have room := room_of_chain electra (multiplier_positive fork) conditions (Nat.le_refl _)
    (by decide) stateHolds (by rw [getCurrentEpoch_toNat, atSlot]; omega) proposes inside
    (getValidator_eq_ok_iff.mp found)
  obtain ⟨after, done⟩ :=
    slashValidator_total_of_room (Preset.slashingDivisorsPositive_mainnet fork) found room
  exact ⟨after, liftAccessor_ok.mpr done, (slashValidator_slashedFlag done).1⟩

end Mainnet


end EthLib.Consensus
