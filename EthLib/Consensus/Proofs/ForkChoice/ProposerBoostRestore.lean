module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
import EthLib.Consensus.Proofs.ForkChoice.ProposerHead

/-!
# Proofs: proposer boost persistence and restoration under EIP-7732

Within one slot, accepted votes and attester slashings never turn proposer boost from on to off.

They lift a weak-parent veto once combined supporter and equivocator stake reaches the threshold.
-/

@[expose] public section

namespace EthLib.Consensus.Store

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EthLib.Consensus.Models

variable {P : Preset} {f g : Fork} {c : Config} {k : SignatureChecks}
  {A H : BeaconState P f} {B : BeaconBlock P f} {J : BeaconState P g}
  {s t : Store P} {now : Slot} {r : Root} {p b : ForkedBeaconBlock P}

-- If the anchor were too late, the first new block could not pass the finalized check.
private theorem only_anchor (late : ¬B.slot ≤ A.slot) (reach : ReachableAt c A B s) :
    ∀ ⦃r : Root⦄ ⦃x : ForkedBeaconBlock P⦄, s.blocks[r]? = some x → x.slot = B.slot := by
  let Q := fun u : Store P => u.finalizedCheckpoint.epoch = getCurrentEpoch A ∧
    u.unrealizedFinalizedCheckpoint.epoch = getCurrentEpoch A ∧
    ∀ ⦃r : Root⦄ ⦃x : ForkedBeaconBlock P⦄, u.blocks[r]? = some x → x.slot = B.slot
  have tick {u v : Store P} {time} (q : Q u) (h : u.onTickPerSlot c time = .ok v) : Q v := by
    obtain ⟨_, _, _, bs, _, _, move, same, _⟩ := onTickPerSlot_frame h
    unfold Q; rw [same.finalized, same.unrealizedFinalized, bs]
    rcases move with rfl | rfl <;> simpa [updateCheckpoints_eq, q.1, q.2.1] using q.2.2
  suffices Q s from this.2.2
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

private theorem slot_indexable {S U : BeaconState P f} (idx : S.RegistryIndexable)
    (step : advanceSlot c k S = .ok U) : U.RegistryIndexable := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps step
  obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
  have cached : run.cached.RegistryIndexable := by rw [eq]; exact idx
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, h⟩ | ⟨_, h⟩
  · exact (processEpoch_registryIndexable cached h : run.epoched.RegistryIndexable)
  · rw [AdvanceSlotRun.result, h]; exact cached

-- The slashing handler checks the base registry, while the boost test reads its extension.
private theorem checkpoint_registry (reach : ForwardReachableWith c k A B s)
    (js : s.checkpointStates[s.justifiedCheckpoint]? = some ⟨g, J⟩) :
    ∃ D : BeaconState P f, s.blockStates[s.justifiedCheckpoint.root]? = some ⟨f, D⟩ ∧
      D.validators.data.size ≤ J.validators.data.size ∧
      (A.RegistryIndexable → J.RegistryIndexable) := by
  obtain ⟨_, rfl, ok⟩ := reach.checkpointStatesAdvanced js
  obtain ⟨_, _, base, _, step⟩ := forkedBlockStateAtEpoch_ok_iff.mp ok
  obtain ⟨D, rfl⟩ := reach.reachable.blockState_of_fork base
  have idx : A.RegistryIndexable → D.RegistryIndexable := by
    refine fun anchor => reach.reachable.blockState_induction reach.blockStatesFromParents
      (fun _ S => S.RegistryIndexable) (fun _ _ => anchor) ?_ base
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ trans prev
    obtain ⟨run, rfl⟩ := stateTransition_steps trans
    exact (frame_processBlock run.block.processedOk).registryIndexable
      (invariant_of_processSlots _ (fun h ok => slot_indexable h ok) prev run.advancedOk)
  refine ⟨D, base, ?_⟩
  rcases step with ⟨_, eq⟩ | ⟨_, slots⟩
  · cases eq; exact ⟨le_rfl, idx⟩
  have adv := (processSlotsAcross_ok_iff.mp slots).2
  refine ⟨registryGrows_of_chainSteps (advanceSlotsAcross_chainSteps adv), fun h => ?_⟩
  refine invariant_of_advanceSlotsAcross (fun S => S.state.RegistryIndexable) ?_ (idx h) adv
  intro _ _ prev step
  obtain ⟨_, slot, upgrade⟩ := bind_ok_iff.mp step
  rw [BeaconState.RegistryIndexable, processUpgrades_validators_size upgrade]
  exact slot_indexable prev slot

private theorem equivocatorWeight_eq_stake (E vs : List ValidatorIndex) (nd : vs.Nodup) :
    equivocatorWeight E J vs = stake (fun v => balanceAt J v.toNat) (vs.toFinset ∩ E.toFinset) := by
  have inter : vs.toFinset ∩ E.toFinset = (vs.filter E.contains).toFinset := by ext; simp
  rw [inter, stake, List.sum_toFinset _ (nd.filter _), equivocatorWeight]
  generalize vs.filter E.contains = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : J.validators.data[i.toNat]? <;> simp [h, balanceAt, ih]

-- The last eligible vote cannot name a block later than the parent.
private theorem check_vote (fg : .glamsterdam ≤ f) (reach : ForwardReachableWith c k A B s)
    (slot : s.getCurrentSlot c = .ok now) (adj : p.slot.toNat + 1 = now.toNat)
    (pb : s.blocks[r]? = some p) {i : ValidatorIndex} {m : ForkedLatestMessage}
    (msg : s.latestMessages[i]? = some m) :
    (s.getSupportedNode f m >>= (s.isAncestor f · ⟨r, .pending⟩)) = .ok (m.root == r) := by
  obtain ⟨a, rfl, origin⟩ := reach.forwardReachable.votesHaveOrigins msg
  obtain ⟨_, voted, le⟩ := origin.voted
  obtain ⟨_, cur, past⟩ := origin.past; cases slot.symm.trans cur
  obtain ⟨n, hn⟩ := getSupportedNode_exists (fork := f)
    (message := ⟨f, LatestMessage.ofAttestation a⟩) voted
  have early := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt le past)
  have walk := getAncestor_of_le (fork := f) (node := n) (slot := p.slot)
    (by rw [getSupportedNode_root hn]; exact voted) (UInt64.le_iff_toNat_le.mpr (by omega))
  simp only [hn, isAncestor_pending fg, block_ok_iff.mpr pb, walk, bind, Except.bind,
    getSupportedNode_root hn, pure, Except.pure]

/-- Credit persists within a slot, and its gain determines when a veto is lifted. -/
theorem ForwardReachableWith.shouldApplyProposerBoost_of_votes_and_slashings
    -- The fork is at least Gloas.
    (fg : .glamsterdam ≤ f)
    -- The store is forward-reachable from the anchor.
    (reach : ForwardReachableWith c k A B s)
    -- The seed for the parent epoch is still in the ring.
    (ring : P.MIN_SEED_LOOKAHEAD.toNat + 1 < P.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The nonzero boost root designates the child one slot after the parent.
    (nz : s.proposerBoostRoot ≠ Vector.replicate 32 0) (adj : p.slot.toNat + 1 = b.slot.toNat)
    -- Both the designated block and its parent are held.
    (hb : s.block s.proposerBoostRoot = .ok b) (hp : s.block b.parentRoot = .ok p)
    -- No scheduled successor fork is active at the parent.
    (window : ∀ n ∈ c.nextConsensusFork f, (computeEpochAtSlot P p.slot).toNat < n.2.toNat)
    -- The parent supplies the committees and the justified state supplies the balances.
    (hs : s.blockState f b.parentRoot = .ok H) (within : H.RegistryWithinLimit)
    -- Bound the active count times the committee count just for the parent's epoch.
    (room : let e := computeEpochAtSlot P p.slot
            (getActiveValidatorIndices H e).length * ((getCommitteeCountPerSlot c H e).toNat *
              P.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {jc : ForkedBeaconState P}
    -- Use the cached justified state as returned, with no independent choice of fork.
    (js : s.checkpointState s.justifiedCheckpoint = .ok jc)
    {v : Bool}
    -- Only the initial decision is assumed to succeed.
    (start : s.shouldApplyProposerBoost c f = .ok v)
    -- Any finite interleaving of accepted votes and slashing evidence is allowed.
    (run : Relation.ReflTransGen (fun x y : Store P =>
      (∃ (a : Attestation P f) (src : AttestationSource f), x.onAttestation c k a src = .ok y) ∨
      ∃ e : AttesterSlashing P f, x.onAttesterSlashing c k e = .ok y) s t) :
    -- The one-slot window and reorganization threshold both exist.
    ∃ m T, s.getCommitteesBetweenSlots c f b.parentRoot p.slot p.slot = .ok m ∧
      calculateCommitteeFraction jc.state c.REORG_HEAD_WEIGHT_THRESHOLD = .ok T ∧
      -- Count each validator once even when evidence replaces its vote.
      let C := m.toList.toFinset
      let node : ForkChoiceNode := { root := b.parentRoot, payloadStatus := .pending }
      let X := s.supportersOf f jc.state node ∪ (C ∩ s.equivocatingIndices.toFinset)
      let Y := t.supportersOf f jc.state node ∪ (C ∩ t.equivocatingIndices.toFinset)
      let w := fun i : ValidatorIndex => balanceAt jc.state i.toNat
      let W := stake w X + stake w (Y \ X)
      -- Credit and registration hold even if the sum overflows.
      X ⊆ Y ∧
      (∀ i ∈ C ∩ t.equivocatingIndices.toFinset, jc.state.validators.data[i.toNat]?.isSome) ∧
      ∀ y, t.shouldApplyProposerBoost c f = .ok y ↔
        W < 2 ^ 64 ∧ (y = true ↔ v = true ∨ T.toNat ≤ W) := by
  obtain ⟨g, J⟩ := jc
  simp only [block_ok_iff, blockState_ok_iff, checkpointState_ok_iff] at hb hp hs js
  obtain ⟨_, held, slot⟩ := reach.forwardReachable.proposerBoostRoot_current nz
  cases hb.symm.trans held
  -- The batch preserves the inputs other than the vote and equivocation tables.
  obtain ⟨re, sl, bs, st, br, pt, jt, inc, reg, saved⟩ : ForwardReachableWith c k A B t ∧
      t.getCurrentSlot c = .ok b.slot ∧ t.blocks = s.blocks ∧ t.blockStates = s.blockStates ∧
      t.proposerBoostRoot = s.proposerBoostRoot ∧ t.ptcTimeliness = s.ptcTimeliness ∧
      t.checkpointStates[t.justifiedCheckpoint]? = some ⟨g, J⟩ ∧
      (∀ i ∈ s.equivocatingIndices, i ∈ t.equivocatingIndices) ∧
      (∀ i ∈ t.equivocatingIndices, i ∈ s.equivocatingIndices ∨ i.toNat < J.validators.data.size) ∧
      ∀ (i : ValidatorIndex) (m : LatestMessage f), s.latestMessages[i]? = some ⟨f, m⟩ →
        m.rank.toNat + 1 = b.slot.toNat → t.latestMessages[i]? = some ⟨f, m⟩ := by
    induction run with
    | refl => simp +contextual [reach, slot, js]
    | @tail u z _ step ih =>
      obtain ⟨re, sl, bs, hs, br, ptc, j, eqv, reg, saved⟩ := ih
      rcases step with ⟨a, src, ha⟩ | ⟨e, he⟩
      · obtain ⟨_, blocks, states, same, _⟩ := onAttestation_frame ha
        obtain ⟨stored, _, vs, valid, _, st, _, _, _, _, _, rfl⟩ := onAttestation_steps ha
        have kept : stored.ptcTimeliness = u.ptcTimeliness ∧
            stored.equivocatingIndices = u.equivocatingIndices := by
          unfold storeTargetCheckpointState at st
          split at st <;> simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at st
          · subst stored; simp
          · obtain ⟨_, _, rfl⟩ := st; simp
        refine ⟨re.attestation ha, (onAttestation_sameClock ha).getCurrentSlot.trans sl,
          blocks.trans bs, states.trans hs, (onAttestation_boost ha).trans br, kept.1.trans ptc,
          by rw [same.justified]; exact onAttestation_checkpointStates_of_found ha j,
          by simpa only [updateLatestMessages, kept.2] using eqv,
          by simpa only [updateLatestMessages, kept.2] using reg, ?_⟩
        intro v m hm htime
        obtain ⟨_, _, _, _, cur, past⟩ := validateOnAttestation_ok valid
        cases sl.symm.trans cur
        have late : ¬m.rank < (LatestMessage.ofAttestation a).rank := by
          rw [LatestMessage.ofAttestation_rank_of_gloas fg, UInt64.lt_iff_toNat_lt]
          have := UInt64.lt_iff_toNat_lt.mp past; omega
        -- A tie in rank keeps the stored message, even for a different root.
        refine List.foldlRecOn (motive := fun M : Std.TreeMap ValidatorIndex ForkedLatestMessage =>
          M[v]? = some ⟨f, m⟩) vs _ ?_ ?_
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
        obtain ⟨_, base, grows, _⟩ := checkpoint_registry re j
        cases (forkedBlockState_ok_iff.mp found).symm.trans base
        exact .inr (Nat.lt_of_lt_of_le (isValidIndexedAttestation_lt_size valid i
          (Array.mem_toList_iff.mpr first)) grows)
  simp -zeta only [shouldApplyProposerBoost_eq_ok_iff, bs, br, pt, ne_eq, nz, hb, Option.some.injEq,
    exists_and_left, exists_eq_left', hp, adj, b.slot.toNat_lt, lt_self_iff_false,
    le_refl, true_and, false_and, false_or, not_false_eq_true] at start ⊢
  obtain ⟨_, weak⟩ : ∃ w, s.isHeadWeak c f b.parentRoot = .ok w := by
    rcases start with h | h <;> exact ⟨_, h.1⟩
  have reads := isHeadWeak_ok_iff.mp weak
  simp only [js, hs, hp, Option.some.injEq, exists_and_left, exists_eq_left'] at reads
  obtain ⟨T, th, _, _, cs, read, _⟩ := reads
  have nd := getBeaconCommittees_nodup within room read
  obtain ⟨m, cm⟩ : ∃ m, s.getCommitteesBetweenSlots c f b.parentRoot p.slot p.slot = .ok m := by
    refine getCommitteesBetweenSlots_ok_of_slots (addChecked_of_lt (by
      rw [UInt64.toNat_one, adj]; exact b.slot.toNat_lt)) fun x low high => ?_
    obtain rfl := UInt64.le_antisymm high low
    simp only [getSlotCommittee, forkedBlockState_ok_iff.mpr hs, bind, Except.bind]
    refine foldlM_exists_ok_of_invariant (fun _ => True) (fun acc i inside _ => ?_) _ trivial
    obtain ⟨cs, ok⟩ := mapM_ok_of_mem read i inside
    exact ⟨cs.foldl (·.insert ·) acc, by rw [ok]; rfl, trivial⟩
  -- The one-slot window and the weak-parent loop enumerate the same validators.
  have sets : (cs.flatMap Array.toList).toFinset = m.toList.toFinset := by
    ext v
    simp only [List.mem_toFinset, Std.TreeSet.mem_toList, List.mem_flatMap, Array.mem_toList_iff]
    constructor
    · rintro ⟨committee, ins, mem⟩
      obtain ⟨i, inside, ok⟩ := mapM_ok_mem read committee ins
      exact mem_getCommitteesBetweenSlots cm (UInt64.le_refl _) (UInt64.le_refl _) hs
        (toUInt64_lt_of_lt (List.mem_range.mp inside)) ok mem
    · rw [mem_getCommitteesBetweenSlots_iff cm]; rintro ⟨slot, low, high, _, single, mem⟩
      obtain rfl := UInt64.le_antisymm high low
      obtain ⟨i, _, below, ok, inside⟩ := exists_mem_getBeaconCommittee_of_mem_getSlotCommittee
        single (blockState_ok_iff.mpr hs) mem
      obtain ⟨committee, ins, got⟩ := exists_mem_of_mapM_ok read
        (List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below))
      rw [show i.toNat.toUInt64 = i from UInt64.ofNat_toNat, ok] at got
      cases got
      exact ⟨_, ins, inside⟩
  have idx : J.RegistryIndexable := by
    obtain ⟨_, _, _, fromAnchor⟩ := checkpoint_registry reach js
    refine fromAnchor (Nat.le_trans ?_ within.indexable)
    exact reach.reachable.blockState_induction reach.blockStatesFromParents
      (fun _ S => A.validators.data.size ≤ S.validators.data.size) (fun _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ tr prev => prev.trans (runKept_stateTransition tr).grows) hs
  have anc : B.slot ≤ A.slot := by
    by_contra late
    rw [only_anchor late reach.reachable hp, only_anchor late reach.reachable hb] at adj; omega
  have parentSlot : H.slot = p.slot := by
    apply UInt64.le_antisymm _ (reach.reachable.slot_le_of_blockState anc hp hs)
    obtain ⟨block, rfl⟩ := reach.reachable.block_of_fork hb
    simp only [ForkedBeaconBlock.slot_mk] at adj
    have earlier := UInt64.le_iff_toNat_le.mp (reach.reachable.anchorSlot_le anc hp)
    obtain ⟨_, _, _, step⟩ := reach.blockStatesFromParents hb
    obtain ⟨_, _, _, _, _, rfl, found, tr⟩ := step (by rintro rfl; omega)
    cases hs.symm.trans found
    have := UInt64.lt_iff_toNat_lt.mp (stateTransition_slot tr).1
    rw [UInt64.le_iff_toNat_le]; omega
  have last : subChecked b.slot 1 = .ok p.slot := by
    rw [subChecked_ok_iff, UInt64.toNat_one]; omega
  refine ⟨m, cm, T, th, ?_⟩
  intro C node X Y w W
  -- The score can overflow before the committee loop, but the total bounds both sums.
  have test {u : Store P} (ru : ForwardReachableWith c k A B u)
      (su : u.getCurrentSlot c = .ok b.slot) (ju : u.checkpointStates[u.justifiedCheckpoint]? =
        some ⟨g, J⟩) (hu : u.blockStates[b.parentRoot]? = some ⟨f, H⟩)
      (pu : u.blocks[b.parentRoot]? = some p) (z : Bool) :
      let E := C ∩ u.equivocatingIndices.toFinset
      let S := stake w (u.supportersOf f J node ∪ E)
      u.isHeadWeak c f b.parentRoot = .ok z ↔ (∀ i ∈ E, J.validators.data[i.toNat]?.isSome) ∧
        S < 2 ^ 64 ∧ (z = true ↔ S < T.toNat) := by
    intro E S
    have apart : Disjoint (u.supportersOf f J node) E := by
      refine Finset.disjoint_left.mpr fun i h h' => ?_
      obtain ⟨_, _, _, no, _⟩ := u.exists_of_voteCountsFor (u.voteCountsFor_of_mem_supportersOf h)
      exact Bool.false_ne_true (no.symm.trans (List.elem_iff.mpr
        (List.mem_toFinset.mp (Finset.mem_inter.mp h').2)))
    have score := u.getAttestationScore_eq_of_checked (state := J) (fork := f) (node := node)
      (fun _ _ _ msg _ => ⟨_, check_vote fg ru su adj pu msg⟩)
    dsimp only at score; rw [← stake_supportersOf_eq_sum idx] at score
    unfold S stake; rw [Finset.sum_union apart]; unfold E C
    rw [← sets, ← stake, ← stake, ← equivocatorWeight_eq_stake _ _ nd]
    simp only [isHeadWeak_ok_iff, ju, hu, pu, Option.some.injEq, Finset.mem_inter,
      List.mem_toFinset, List.contains_iff_mem, and_imp, exists_and_left, exists_eq_left',
      th, read, Except.ok.injEq]
    constructor
    · rintro ⟨votes, hv, known, fits, val⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq] at val
      rw [stake_supportersOf idx hv]; exact ⟨known, fits, val⟩
    · rintro ⟨known, fits, val⟩
      have lt : stake w (u.supportersOf f J node) < 2 ^ 64 := by omega
      rw [ite_eq_right (Nat.not_le.mpr lt)] at score
      refine ⟨_, score, known, ?_, ?_⟩
      · rwa [← stake_supportersOf idx score]
      · rwa [← stake_supportersOf idx score, Bool.eq_iff_iff, decide_eq_true_eq]
  have mono : X ⊆ Y := by
    intro i mem; rcases Finset.mem_union.mp mem with votes | e
    -- A supporter removed by slashing reappears in the parent committee at the same weight.
    · obtain ⟨a, latest, origin, low, high⟩ := reach.forwardReachable.votesHaveOrigins
        |>.slot_mem_range_of_mem_supportersOf (block_ok_iff.mpr hp) (UInt64.le_refl _)
          slot last votes
      have atSlot := UInt64.le_antisymm high low
      have check := check_vote fg reach slot adj hp latest
      have counted := s.voteCountsFor_of_mem_supportersOf votes
      have root : a.data.beaconBlockRoot = b.parentRoot := by
        obtain ⟨_, _, _, no, _⟩ := s.exists_of_voteCountsFor counted
        exact beq_iff_eq.mp ((s.voteCountsFor_of_check latest no check).symm.trans counted)
      by_cases slash : i ∈ t.equivocatingIndices
      · obtain ⟨_, _, _, target, below, ok, member⟩ := origin.exists_mem_committee
        obtain ⟨_, rfl⟩ := reach.reachable.checkpointState_of_fork
          (fun n hn => by rw [origin.targetEpoch, atSlot]; exact window n hn) target
        have checkpoint := origin.targetRoot; rw [root] at checkpoint
        obtain ⟨_, _, bound, _⟩ := isAncestor_of_getCheckpointBlock checkpoint
        have seq := reach.runKept_of_checkpointState anc checkpoint hp bound
          (computeStartSlotAtEpoch_le_of_epoch_le bound (by rw [origin.targetEpoch, atSlot]))
          target hs
        have ep := reach.epoch_le_of_checkpointState target origin.targetEpoch
        have fixed := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr ep)
          (getCurrentEpoch_le_activityFixedEpoch _)
        obtain ⟨kept, count⟩ := seq.committees_count (config := c) (Nat.le_add_right_of_le ep) fixed
          (by rw [getCurrentEpoch, parentSlot, atSlot]; omega)
        have member' := mem_getCommitteesBetweenSlots cm low high hs (count ▸ below)
          ((kept _ _ rfl).trans ok) member
        exact Finset.mem_union.mpr (.inr (by simpa [C, slash] using member'))
      have kept := saved i _ latest (by rwa [LatestMessage.ofAttestation_rank_of_gloas fg, atSlot])
      apply Finset.mem_union.mpr ∘ Or.inl
      simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at votes ⊢
      obtain ⟨⟨_, val⟩, ⟨inside, _⟩, rfl⟩ := votes
      refine ⟨_, ⟨inside, t.voteCountsFor_of_check kept (by simpa using slash) ?_⟩, rfl⟩
      rw [check_vote fg re sl adj (by rwa [bs]) kept]
      exact congrArg Except.ok (beq_iff_eq.mpr root)
    · simp only [Finset.mem_inter, List.mem_toFinset] at e
      exact Finset.mem_union.mpr (.inr (by simp [e.1, inc i e.2]))
  have weight : W = stake w Y := by
    simpa [Finset.sdiff_eq_empty_iff_subset.mpr mono] using stake_add_stake_sdiff (w := w) X Y
  have left := test reach slot js hs hp
  have right := test re sl jt (by rwa [st]) (by rwa [bs]); dsimp only at right
  have known : ∀ i ∈ C ∩ t.equivocatingIndices.toFinset, J.validators.data[i.toNat]?.isSome := by
    intro i mem; obtain ⟨inside, slash⟩ := Finset.mem_inter.mp mem
    rcases reg i (List.mem_toFinset.mp slash) with old | fresh
    · exact ((left _).mp weak).1 i (Finset.mem_inter.mpr ⟨inside, List.mem_toFinset.mpr old⟩)
    · simp [fresh]
  refine ⟨mono, known, fun y => ?_⟩
  unfold Y at weight; simp only [right, and_iff_right known, ← weight]
  -- If the parent ends weak it began weak, so the unchanged timeliness scan already succeeded.
  by_cases lt : W < T.toNat
  · have first : stake w X < T.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lt
    have scan := start.resolve_left fun h => Bool.false_ne_true (((left _).mp h.1).2.2.mpr first)
    simp only [lt, iff_true, Bool.false_eq_true, and_false, false_and, false_or,
      and_true, not_le.mpr lt, or_false, and_iff_right scan.2.1, scan.2.2]
  · simp [lt, Nat.le_of_not_gt lt]


end EthLib.Consensus.Store
