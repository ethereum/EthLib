module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
import EthLib.Consensus.Proofs.ForkChoice.ProposerHead

/-!
# Proofs: proposer boost persistence and restoration under EIP-7732

From Gloas, take a boosted block whose parent is from the previous slot.

Within one slot, attestations and attester slashings never turn the [EIP-7732][eip-7732] boost off.

They lift a weak-parent veto exactly when its supporters and slot equivocators reach the threshold.

Only an overflow of that stake can make the decision fail.

Blocks are left out: a block can move the justified checkpoint, and with it the threshold.

[eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

namespace EthLib.Consensus.Store

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EthLib.Consensus.Models

variable {preset : Preset} {fork justifiedFork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState parentState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {justifiedState : BeaconState preset justifiedFork} {store after : Store preset} {now : Slot}
  {r : Root} {parent boosted : ForkedBeaconBlock preset}

-- If the anchor were too late, the first new block could not pass the finalized check.
private theorem slot_eq_of_anchor_late (late : ¬anchorBlock.slot ≤ anchorState.slot)
    (reach : ReachableAt config anchorState anchorBlock store) :
    ∀ ⦃r : Root⦄ ⦃x : ForkedBeaconBlock preset⦄, store.blocks[r]? = some x →
      x.slot = anchorBlock.slot := by
  let Q := fun u : Store preset => u.finalizedCheckpoint.epoch = getCurrentEpoch anchorState ∧
    u.unrealizedFinalizedCheckpoint.epoch = getCurrentEpoch anchorState ∧
    ∀ ⦃r : Root⦄ ⦃x : ForkedBeaconBlock preset⦄, u.blocks[r]? = some x →
      x.slot = anchorBlock.slot
  have tick {u v : Store preset} {time} (q : Q u) (h : u.onTickPerSlot config time = .ok v) :
      Q v := by
    obtain ⟨_, _, _, bs, _, _, move, same, _⟩ := onTickPerSlot_frame h
    unfold Q; rw [same.finalized, same.unrealizedFinalized, bs]
    rcases move with rfl | rfl <;> simpa [updateCheckpoints_eq, q.1, q.2.1] using q.2.2
  suffices Q store from this.2.2
  induction reach with
  | anchor h =>
    obtain ⟨a⟩ := getForkchoiceStore_ok h
    obtain ⟨_, _, bs, _⟩ := getForkchoiceStore_maps h
    simp [Q, a.finalizedCheckpointOk, a.unrealizedFinalizedCheckpointOk, bs, getElem?_insert_root]
  | tick _ h q =>
    obtain ⟨_, _, _, loop, step⟩ := onTick_ok h
    exact tick (tickToSlot_preserves tick q loop) step
  | block _ h q =>
    rcases onBlock_cases h with rfl | ⟨_, root, new, _⟩; · exact q
    obtain ⟨_, _, start, held, le, _⟩ := isAncestor_of_getCheckpointBlock
      (onBlock_checks root new h).2.2
    rw [q.2.2 held] at le; rw [q.1] at start
    exact (late (UInt64.le_trans le (computeStartSlotAtEpoch_le_of_epoch_le start le_rfl))).elim
  | attestation _ h q =>
    obtain ⟨_, bs, _, same, _⟩ := onAttestation_frame h
    simpa only [Q, same.finalized, same.unrealizedFinalized, bs] using q
  | attesterSlashing _ h q => obtain ⟨_, _, rfl⟩ := onAttesterSlashing_eq_ok_iff.mp h; exact q
  | payloadAttestation _ h q =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes h; exact q
  | envelope _ h q => obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes h; exact q

private theorem advanceSlot_registryIndexable {S U : BeaconState preset fork}
    (idx : S.RegistryIndexable) (step : advanceSlot config checks S = .ok U) :
    U.RegistryIndexable := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps step
  obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
  have cached : run.cached.RegistryIndexable := by rw [eq]; exact idx
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, h⟩ | ⟨_, h⟩
  · exact (processEpoch_registryIndexable cached h : run.epoched.RegistryIndexable)
  · rw [AdvanceSlotRun.result, h]; exact cached

-- The slashing handler checks the base registry, while the boost test reads its extension.
private theorem checkpointState_registry
    -- The store is forward-reachable from the anchor.
    (reach : ForwardReachableWith config checks anchorState anchorBlock store)
    -- The store caches the justified state.
    (justifiedHeld : store.checkpointStates[store.justifiedCheckpoint]? =
      some ⟨justifiedFork, justifiedState⟩) :
    -- The block state of the justified root exists at the fork of the anchor.
    ∃ D : BeaconState preset fork,
      store.blockStates[store.justifiedCheckpoint.root]? = some ⟨fork, D⟩ ∧
      -- Its registry is no larger than the one of the justified state.
      D.validators.data.size ≤ justifiedState.validators.data.size ∧
      -- An indexable anchor registry keeps the justified registry indexable.
      (anchorState.RegistryIndexable → justifiedState.RegistryIndexable) := by
  obtain ⟨_, rfl, ok⟩ := reach.checkpointStatesAdvanced justifiedHeld
  obtain ⟨_, _, base, _, step⟩ := forkedBlockStateAtEpoch_ok_iff.mp ok
  obtain ⟨D, rfl⟩ := reach.reachable.blockState_of_fork base
  have idx : anchorState.RegistryIndexable → D.RegistryIndexable := by
    refine fun anchor => reach.reachable.blockState_induction reach.blockStatesFromParents
      (fun _ S => S.RegistryIndexable) (fun _ _ => anchor) ?_ base
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ trans prev
    obtain ⟨run, rfl⟩ := stateTransition_steps trans
    exact (frame_processBlock run.block.processedOk).registryIndexable
      (invariant_of_processSlots _ (fun h ok => advanceSlot_registryIndexable h ok) prev
        run.advancedOk)
  refine ⟨D, base, ?_⟩
  rcases step with ⟨_, eq⟩ | ⟨_, slots⟩
  · cases eq; exact ⟨le_rfl, idx⟩
  have adv := (processSlotsAcross_ok_iff.mp slots).2
  refine ⟨registryGrows_of_chainSteps (advanceSlotsAcross_chainSteps adv), fun h => ?_⟩
  refine invariant_of_advanceSlotsAcross (fun S => S.state.RegistryIndexable) ?_ (idx h) adv
  intro _ _ prev step
  obtain ⟨_, slot, upgrade⟩ := bind_ok_iff.mp step
  rw [BeaconState.RegistryIndexable, processUpgrades_validators_size upgrade]
  exact advanceSlot_registryIndexable prev slot

-- Each stored vote predates the current slot, so it supports the parent exactly when it names it.
private theorem isAncestor_supportedNode_eq (gloas : .glamsterdam ≤ fork)
    (reach : ForwardReachableWith config checks anchorState anchorBlock store)
    (slot : store.getCurrentSlot config = .ok now) (adj : parent.slot.toNat + 1 = now.toNat)
    (pb : store.blocks[r]? = some parent) {i : ValidatorIndex} {m : ForkedLatestMessage}
    (msg : store.latestMessages[i]? = some m) :
    (store.getSupportedNode fork m >>=
      (store.isAncestor fork · { root := r, payloadStatus := .pending })) = .ok (m.root == r) := by
  obtain ⟨a, rfl, origin⟩ := reach.forwardReachable.votesHaveOrigins msg
  obtain ⟨_, voted, le⟩ := origin.voted
  obtain ⟨_, cur, past⟩ := origin.past; cases slot.symm.trans cur
  obtain ⟨n, hn⟩ := getSupportedNode_exists (fork := fork)
    (message := ⟨fork, LatestMessage.ofAttestation a⟩) voted
  have early := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt le past)
  have walk := getAncestor_of_le (fork := fork) (node := n) (slot := parent.slot)
    (by rw [getSupportedNode_root hn]; exact voted) (UInt64.le_iff_toNat_le.mpr (by omega))
  simp only [hn, isAncestor_pending gloas, block_ok_iff.mpr pb, walk, bind, Except.bind,
    getSupportedNode_root hn, pure, Except.pure]

/-- From Gloas, take a boosted block whose parent is from the previous slot.

Within one slot, votes and slashings never remove a validator from the stake credited to the parent.

The decision afterwards succeeds exactly when that stake is below `2 ^ 64`.

It then applies the boost exactly when it applied before or that stake reaches the threshold. -/
theorem ForwardReachableWith.shouldApplyProposerBoost_of_votes_and_slashings
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The store is forward-reachable from the anchor.
    (reach : ForwardReachableWith config checks anchorState anchorBlock store)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The boost root is set.
    (boostSet : store.proposerBoostRoot ≠ Vector.replicate 32 0)
    -- The boosted block comes one slot after its parent.
    (adj : parent.slot.toNat + 1 = boosted.slot.toNat)
    -- The store holds the boosted block.
    (boostedHeld : store.block store.proposerBoostRoot = .ok boosted)
    -- The store holds its parent.
    (parentHeld : store.block boosted.parentRoot = .ok parent)
    -- No scheduled successor fork is active at the parent.
    (window : ∀ n ∈ config.nextConsensusFork fork,
      (computeEpochAtSlot preset parent.slot).toNat < n.2.toNat)
    -- The store holds the state after the parent, at the fork of the boost rule.
    (parentStateHeld : store.blockState fork boosted.parentRoot = .ok parentState)
    -- Its registry is within the limit.
    (within : parentState.RegistryWithinLimit)
    -- At the parent's epoch, the active count times the committees per epoch is below `2 ^ 64`.
    (room : let e := computeEpochAtSlot preset parent.slot
            (getActiveValidatorIndices parentState e).length *
              ((getCommitteeCountPerSlot config parentState e).toNat *
                preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {jc : ForkedBeaconState preset}
    -- The store caches the justified state, at whatever fork it has.
    (justifiedHeld : store.checkpointState store.justifiedCheckpoint = .ok jc)
    {v : Bool}
    -- Only the initial decision is assumed to succeed.
    (start : store.shouldApplyProposerBoost config fork = .ok v)
    -- Any finite interleaving of accepted votes and slashing evidence is allowed.
    (run : Relation.ReflTransGen (fun x y : Store preset =>
      (∃ (a : Attestation preset fork) (src : AttestationSource fork),
        x.onAttestation config checks a src = .ok y) ∨
      ∃ e : AttesterSlashing preset fork, x.onAttesterSlashing config checks e = .ok y)
      store after) :
    -- The committees of the parent's slot and the reorg threshold are both computable.
    ∃ inSlot threshold,
      store.getCommitteesBetweenSlots config fork boosted.parentRoot parent.slot parent.slot =
        .ok inSlot ∧
      calculateCommitteeFraction jc.state config.REORG_HEAD_WEIGHT_THRESHOLD = .ok threshold ∧
      -- Count each validator once even when evidence replaces its vote.
      let committee := inSlot.toList.toFinset
      let node : ForkChoiceNode := { root := boosted.parentRoot, payloadStatus := .pending }
      let creditBefore := store.supportersOf fork jc.state node ∪
        (committee ∩ store.equivocatingIndices.toFinset)
      let creditAfter := after.supportersOf fork jc.state node ∪
        (committee ∩ after.equivocatingIndices.toFinset)
      let w := fun i : ValidatorIndex => balanceAt jc.state i.toNat
      let stakeAfter := stake w creditAfter
      -- Credit only grows, and each counted equivocator is registered, even on overflow.
      creditBefore ⊆ creditAfter ∧
      (∀ i ∈ committee ∩ after.equivocatingIndices.toFinset,
        jc.state.validators.data[i.toNat]?.isSome) ∧
      -- The decision succeeds when the stake fits, and boosts if it did or the stake suffices.
      ∀ y, after.shouldApplyProposerBoost config fork = .ok y ↔
        stakeAfter < 2 ^ 64 ∧ (y = true ↔ v = true ∨ threshold.toNat ≤ stakeAfter) := by
  obtain ⟨justifiedFork, justifiedState⟩ := jc
  simp only [block_ok_iff, blockState_ok_iff, checkpointState_ok_iff]
    at boostedHeld parentHeld parentStateHeld justifiedHeld
  obtain ⟨_, held, slot⟩ := reach.forwardReachable.proposerBoostRoot_current boostSet
  cases boostedHeld.symm.trans held
  -- The batch preserves the inputs other than the vote and equivocation tables.
  obtain ⟨re, sl, bs, st, br, pt, jt, inc, reg, saved⟩ :
      ForwardReachableWith config checks anchorState anchorBlock after ∧
      after.getCurrentSlot config = .ok boosted.slot ∧ after.blocks = store.blocks ∧
      after.blockStates = store.blockStates ∧
      after.proposerBoostRoot = store.proposerBoostRoot ∧
      after.ptcTimeliness = store.ptcTimeliness ∧
      after.checkpointStates[after.justifiedCheckpoint]? = some ⟨justifiedFork, justifiedState⟩ ∧
      (∀ i ∈ store.equivocatingIndices, i ∈ after.equivocatingIndices) ∧
      (∀ i ∈ after.equivocatingIndices,
        i ∈ store.equivocatingIndices ∨ i.toNat < justifiedState.validators.data.size) ∧
      ∀ (i : ValidatorIndex) (m : LatestMessage fork), store.latestMessages[i]? = some ⟨fork, m⟩ →
        m.rank.toNat + 1 = boosted.slot.toNat → after.latestMessages[i]? = some ⟨fork, m⟩ := by
    induction run with
    | refl => simp +contextual [reach, slot, justifiedHeld]
    | @tail u z _ step ih =>
      obtain ⟨re, sl, bs, hs, br, ptc, j, eqv, reg, saved⟩ := ih
      rcases step with ⟨a, src, ha⟩ | ⟨e, he⟩
      · obtain ⟨_, blocks, states, same, _⟩ := onAttestation_frame ha
        obtain ⟨stored, _, vs, valid, _, st, _, _, _, _, _, rfl⟩ := onAttestation_steps ha
        have kept : stored.ptcTimeliness = u.ptcTimeliness ∧
            stored.equivocatingIndices = u.equivocatingIndices := by
          rcases storeTargetCheckpointState_eq_ok_iff.mp st with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;>
            exact ⟨rfl, rfl⟩
        refine ⟨re.attestation ha, (onAttestation_sameClock ha).getCurrentSlot.trans sl,
          blocks.trans bs, states.trans hs, (onAttestation_boost ha).trans br, kept.1.trans ptc,
          by rw [same.justified]; exact onAttestation_checkpointStates_of_found ha j,
          by simpa only [updateLatestMessages, kept.2] using eqv,
          by simpa only [updateLatestMessages, kept.2] using reg, ?_⟩
        intro v m hm htime
        obtain ⟨_, _, _, _, cur, past⟩ := validateOnAttestation_ok valid
        cases sl.symm.trans cur
        have late : ¬m.rank < (LatestMessage.ofAttestation a).rank := by
          rw [LatestMessage.ofAttestation_rank_of_gloas gloas, UInt64.lt_iff_toNat_lt]
          have := UInt64.lt_iff_toNat_lt.mp past; omega
        -- A tie in rank keeps the stored message, even for a different root.
        refine List.foldlRecOn (motive := fun M : Std.TreeMap ValidatorIndex ForkedLatestMessage =>
          M[v]? = some ⟨fork, m⟩) vs _ ?_ ?_
        · rw [storeTargetCheckpointState_latestMessages st]; exact saved v m hm htime
        intro M held i _
        by_cases h : i = v
        · subst i; simp [recordVote, held, late]
        · unfold recordVote
          cases M[i]? <;> simp [apply_ite (fun m => m[v]?), Std.TreeMap.getElem?_insert, h, held]
      · obtain ⟨_, ⟨_, found, valid, _⟩, rfl⟩ := onAttesterSlashing_eq_ok_iff.mp he
        refine ⟨re.attesterSlashing he, sl, bs, hs, br, ptc, j,
          fun v h => mem_addEquivocators.mpr (.inl (eqv v h)), ?_, saved⟩
        intro i mem
        rcases mem_addEquivocators.mp mem with old | ⟨first, _⟩
        · exact reg i old
        obtain ⟨_, base, grows, _⟩ := checkpointState_registry re j
        cases (forkedBlockState_ok_iff.mp found).symm.trans base
        exact .inr (Nat.lt_of_lt_of_le (isValidIndexedAttestation_lt_size valid i
          (Array.mem_toList_iff.mpr first)) grows)
  simp -zeta only [shouldApplyProposerBoost_eq_ok_iff, bs, br, pt, ne_eq, boostSet, boostedHeld,
    Option.some.injEq, exists_and_left, exists_eq_left', parentHeld, adj, boosted.slot.toNat_lt,
    lt_self_iff_false,
    le_refl, true_and, false_and, false_or, not_false_eq_true] at start ⊢
  obtain ⟨_, weak⟩ : ∃ w, store.isHeadWeak config fork boosted.parentRoot = .ok w := by
    rcases start with h | h <;> exact ⟨_, h.1⟩
  have reads := isHeadWeak_ok_iff.mp weak
  simp only [justifiedHeld, parentStateHeld, parentHeld, Option.some.injEq, exists_and_left,
    exists_eq_left'] at reads
  obtain ⟨threshold, th, _, _, cs, read, _⟩ := reads
  have nd := getBeaconCommittees_nodup within room read
  obtain ⟨inSlot, cm⟩ : ∃ inSlot,
      store.getCommitteesBetweenSlots config fork boosted.parentRoot parent.slot parent.slot =
        .ok inSlot := by
    refine getCommitteesBetweenSlots_ok_of_slots (addChecked_of_lt (by
      rw [UInt64.toNat_one, adj]; exact boosted.slot.toNat_lt)) fun x low high => ?_
    obtain rfl := UInt64.le_antisymm high low
    simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr parentStateHeld, bind, Except.bind]
    refine foldlM_exists_ok_of_invariant (fun _ => True) (fun acc i inside _ => ?_) _ trivial
    obtain ⟨cs, ok⟩ := mapM_ok_of_mem read i inside
    exact ⟨cs.foldl (·.insert ·) acc, by rw [ok]; rfl, trivial⟩
  -- The one-slot window and the weak-parent loop enumerate the same validators.
  have sets : (cs.flatMap Array.toList).toFinset = inSlot.toList.toFinset := by
    ext v
    simp only [List.mem_toFinset, Std.TreeSet.mem_toList, List.mem_flatMap, Array.mem_toList_iff]
    constructor
    · rintro ⟨committee, ins, mem⟩
      obtain ⟨i, inside, ok⟩ := mapM_ok_mem read committee ins
      exact mem_getCommitteesBetweenSlots cm (UInt64.le_refl _) (UInt64.le_refl _)
        parentStateHeld
        (toUInt64_lt_of_lt (List.mem_range.mp inside)) ok mem
    · rw [mem_getCommitteesBetweenSlots_iff cm]; rintro ⟨slot, low, high, _, single, mem⟩
      obtain rfl := UInt64.le_antisymm high low
      obtain ⟨i, _, below, ok, inside⟩ := exists_mem_getBeaconCommittee_of_mem_getSlotCommittee
        single (blockState_ok_iff.mpr parentStateHeld) mem
      obtain ⟨committee, ins, got⟩ := exists_mem_of_mapM_ok read
        (List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below))
      rw [show i.toNat.toUInt64 = i from UInt64.ofNat_toNat, ok] at got
      cases got
      exact ⟨_, ins, inside⟩
  have idx : justifiedState.RegistryIndexable := by
    obtain ⟨_, _, _, fromAnchor⟩ := checkpointState_registry reach justifiedHeld
    refine fromAnchor (Nat.le_trans ?_ within.indexable)
    exact reach.reachable.blockState_induction reach.blockStatesFromParents
      (fun _ S => anchorState.validators.data.size ≤ S.validators.data.size) (fun _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ tr prev => prev.trans (runKept_stateTransition tr).grows)
      parentStateHeld
  have anc : anchorBlock.slot ≤ anchorState.slot := by
    by_contra late
    rw [slot_eq_of_anchor_late late reach.reachable parentHeld,
      slot_eq_of_anchor_late late reach.reachable boostedHeld] at adj
    omega
  have parentSlot : parentState.slot = parent.slot := by
    apply UInt64.le_antisymm _
      (reach.reachable.slot_le_of_blockState anc parentHeld parentStateHeld)
    obtain ⟨block, rfl⟩ := reach.reachable.block_of_fork boostedHeld
    simp only [ForkedBeaconBlock.slot_mk] at adj
    have earlier := UInt64.le_iff_toNat_le.mp (reach.reachable.anchorSlot_le anc parentHeld)
    obtain ⟨_, _, _, step⟩ := reach.blockStatesFromParents boostedHeld
    obtain ⟨_, _, _, _, _, rfl, found, tr⟩ := step (by rintro rfl; omega)
    cases parentStateHeld.symm.trans found
    have := UInt64.lt_iff_toNat_lt.mp (stateTransition_slot tr).1
    rw [UInt64.le_iff_toNat_le]; omega
  have last : subChecked boosted.slot 1 = .ok parent.slot := by
    rw [subChecked_ok_iff, UInt64.toNat_one]; omega
  refine ⟨inSlot, cm, threshold, th, ?_⟩
  intro committee node creditBefore creditAfter w stakeAfter
  -- The score can overflow before the committee loop, but the total bounds both sums.
  have test {u : Store preset} (ru : ForwardReachableWith config checks anchorState anchorBlock u)
      (su : u.getCurrentSlot config = .ok boosted.slot)
      (ju : u.checkpointStates[u.justifiedCheckpoint]? = some ⟨justifiedFork, justifiedState⟩)
      (hu : u.blockStates[boosted.parentRoot]? = some ⟨fork, parentState⟩)
      (pu : u.blocks[boosted.parentRoot]? = some parent) (z : Bool) :
      let E := committee ∩ u.equivocatingIndices.toFinset
      let S := stake w (u.supportersOf fork justifiedState node ∪ E)
      u.isHeadWeak config fork boosted.parentRoot = .ok z ↔
        (∀ i ∈ E, justifiedState.validators.data[i.toNat]?.isSome) ∧
        S < 2 ^ 64 ∧ (z = true ↔ S < threshold.toNat) := by
    intro E S
    have apart : Disjoint (u.supportersOf fork justifiedState node) E := by
      refine Finset.disjoint_left.mpr fun i h h' => ?_
      obtain ⟨_, _, _, no, _⟩ := u.exists_of_voteCountsFor (u.voteCountsFor_of_mem_supportersOf h)
      exact Bool.false_ne_true (no.symm.trans (List.elem_iff.mpr
        (List.mem_toFinset.mp (Finset.mem_inter.mp h').2)))
    have score := u.getAttestationScore_eq_of_checked (state := justifiedState) (fork := fork)
      (node := node)
      (fun _ _ _ msg _ => ⟨_, isAncestor_supportedNode_eq gloas ru su adj pu msg⟩)
    dsimp only at score; rw [← stake_supportersOf_eq_sum idx] at score
    unfold S stake; rw [Finset.sum_union apart]; unfold E committee
    have weq := equivocatorWeight_eq_stake u.equivocatingIndices justifiedState nd
    rw [show ((cs.flatMap Array.toList).filter u.equivocatingIndices.contains).toFinset =
      (cs.flatMap Array.toList).toFinset ∩ u.equivocatingIndices.toFinset by ext; simp] at weq
    rw [← sets, ← stake, ← stake, ← weq]
    simp only [isHeadWeak_ok_iff, ju, hu, pu, Option.some.injEq, Finset.mem_inter,
      List.mem_toFinset, List.contains_iff_mem, and_imp, exists_and_left, exists_eq_left',
      th, read, Except.ok.injEq]
    constructor
    · rintro ⟨votes, hv, known, fits, val⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq] at val
      rw [stake_supportersOf idx hv]; exact ⟨known, fits, val⟩
    · rintro ⟨known, fits, val⟩
      have lt : stake w (u.supportersOf fork justifiedState node) < 2 ^ 64 := by omega
      rw [ite_eq_right (Nat.not_le.mpr lt)] at score
      refine ⟨_, score, known, ?_, ?_⟩
      · rwa [← stake_supportersOf idx score]
      · rwa [← stake_supportersOf idx score, Bool.eq_iff_iff, decide_eq_true_eq]
  have mono : creditBefore ⊆ creditAfter := by
    intro i mem; rcases Finset.mem_union.mp mem with votes | e
    -- A supporter removed by slashing reappears in the parent committee at the same weight.
    · obtain ⟨a, latest, origin, low, high⟩ := reach.forwardReachable.votesHaveOrigins
        |>.slot_mem_range_of_mem_supportersOf (block_ok_iff.mpr parentHeld) (UInt64.le_refl _)
          slot last votes
      have atSlot := UInt64.le_antisymm high low
      have check := isAncestor_supportedNode_eq gloas reach slot adj parentHeld latest
      have counted := store.voteCountsFor_of_mem_supportersOf votes
      have root : a.data.beaconBlockRoot = boosted.parentRoot := by
        obtain ⟨_, _, _, no, _⟩ := store.exists_of_voteCountsFor counted
        exact beq_iff_eq.mp ((store.voteCountsFor_of_check latest no check).symm.trans counted)
      by_cases slash : i ∈ after.equivocatingIndices
      · obtain ⟨_, _, _, target, below, ok, member⟩ := origin.exists_mem_committee
        obtain ⟨_, rfl⟩ := reach.reachable.checkpointState_of_fork
          (fun n hn => by rw [origin.targetEpoch, atSlot]; exact window n hn) target
        have checkpoint := origin.targetRoot; rw [root] at checkpoint
        obtain ⟨_, _, bound, _⟩ := isAncestor_of_getCheckpointBlock checkpoint
        have seq := reach.runKept_of_checkpointState anc checkpoint parentHeld bound
          (computeStartSlotAtEpoch_le_of_epoch_le bound (by rw [origin.targetEpoch, atSlot]))
          target parentStateHeld
        have ep := reach.epoch_le_of_checkpointState target origin.targetEpoch
        have fixed := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr ep)
          (getCurrentEpoch_le_activityFixedEpoch _)
        obtain ⟨kept, count⟩ := seq.committees_count (config := config)
          (Nat.le_add_right_of_le ep) fixed
          (by rw [getCurrentEpoch, parentSlot, atSlot]; omega)
        have member' := mem_getCommitteesBetweenSlots cm low high parentStateHeld
          (count ▸ below)
          ((kept _ _ rfl).trans ok) member
        exact Finset.mem_union.mpr (.inr (by simpa [committee, slash] using member'))
      have kept := saved i _ latest
        (by rwa [LatestMessage.ofAttestation_rank_of_gloas gloas, atSlot])
      apply Finset.mem_union.mpr ∘ Or.inl
      simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at votes ⊢
      obtain ⟨⟨_, val⟩, ⟨inside, _⟩, rfl⟩ := votes
      refine ⟨_, ⟨inside, after.voteCountsFor_of_check kept (by simpa using slash) ?_⟩, rfl⟩
      rw [isAncestor_supportedNode_eq gloas re sl adj (by rwa [bs]) kept]
      exact congrArg Except.ok (beq_iff_eq.mpr root)
    · simp only [Finset.mem_inter, List.mem_toFinset] at e
      exact Finset.mem_union.mpr (.inr (by simp [e.1, inc i e.2]))
  have left := test reach slot justifiedHeld parentStateHeld parentHeld
  have right := test re sl jt (by rwa [st]) (by rwa [bs]); dsimp only at right
  have known : ∀ i ∈ committee ∩ after.equivocatingIndices.toFinset,
      justifiedState.validators.data[i.toNat]?.isSome := by
    intro i mem; obtain ⟨inside, slash⟩ := Finset.mem_inter.mp mem
    rcases reg i (List.mem_toFinset.mp slash) with old | fresh
    · exact ((left _).mp weak).1 i (Finset.mem_inter.mpr ⟨inside, List.mem_toFinset.mpr old⟩)
    · simp [fresh]
  refine ⟨mono, known, fun y => ?_⟩
  have weight : stakeAfter = stake w (after.supportersOf fork justifiedState node ∪
      committee ∩ after.equivocatingIndices.toFinset) := rfl
  simp only [right, and_iff_right known, ← weight]
  -- If the parent ends weak it began weak, so the unchanged timeliness scan already succeeded.
  by_cases lt : stakeAfter < threshold.toNat
  · have first : stake w creditBefore < threshold.toNat :=
      Nat.lt_of_le_of_lt (stake_mono mono) lt
    have scan :=
      start.resolve_left fun h => Bool.false_ne_true (((left _).mp h.1).2.2.mpr first)
    simp only [lt, iff_true, Bool.false_eq_true, and_false, false_and, false_or,
      and_true, not_le.mpr lt, or_false, and_iff_right scan.2.1, scan.2.2]
  · simp [lt, Nat.le_of_not_gt lt]

end EthLib.Consensus.Store
