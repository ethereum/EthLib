module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Committees

/-!
# Proofs: the fast-confirmation margin across attester slashings

An accepted attester slashing only adds validators to the known equivocators of the store.

A new equivocator loses its vote for the block, which lowers the support.

It also raises the equivocation score, which lowers the adversarial weight and the threshold.

That second effect stops once the score passes the Byzantine share of the committees.

So only the rise of the score above that share can lower the margin of a confirmed block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

/-- The weight of known equivocators above the Byzantine share of a committee weight. -/
def equivocationExcess (config : Config) (weight score : Gwei) : ℕ :=
  score.toNat - weight.toNat / 100 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {s t : Store preset fork} {src : BeaconState preset fork} {head root : Root}
  {b parent : BeaconBlock preset fork} {now : Slot}

/-- The second store only adds known equivocators to the first. -/
private abbrev EquivocatorGrowth (s t : Store preset fork) : Prop :=
  (∃ ids, t = { s with equivocatingIndices := ids }) ∧
    ∀ v ∈ s.equivocatingIndices, v ∈ t.equivocatingIndices

/-- An accepted batch of attester slashings only adds known equivocators. -/
private theorem equivocatorGrowth_of_foldlM {batch : List (AttesterSlashing preset fork)}
    (run : batch.foldlM (fun st item => st.onAttesterSlashing config checks item) s = .ok t) :
    EquivocatorGrowth s t := by
  induction batch generalizing s with
  | nil =>
    have eq : s = t := Except.ok.inj run
    subst t
    exact ⟨⟨s.equivocatingIndices, rfl⟩, fun _ h => h⟩
  | cons item rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at run
    obtain ⟨mid, step, tail⟩ := run
    obtain ⟨⟨ids, eq⟩, grow⟩ := ih tail
    refine ⟨⟨ids, ?_⟩, fun v h => grow v ?_⟩
    · rw [eq, (Store.onAttesterSlashing_eq_ok_iff.mp step).2.2]
      rfl
    · exact (Store.mem_equivocatingIndices_of_onAttesterSlashing step).mpr (.inl h)

/-- New equivocators keep the committees of every range. -/
private theorem getCommitteesBetweenSlots_of_growth (grow : EquivocatorGrowth s t) {i j : Slot} :
    t.getCommitteesBetweenSlots head i j = s.getCommitteesBetweenSlots head i j := by
  obtain ⟨ids, rfl⟩ := grow.1
  rfl

/-- New equivocators keep the committee weight of every range. -/
private theorem computeCommitteeWeightBetweenSlots_of_growth (grow : EquivocatorGrowth s t)
    {i j : Slot} :
    t.computeCommitteeWeightBetweenSlots head src i j =
      s.computeCommitteeWeightBetweenSlots head src i j := by
  simp only [Store.computeCommitteeWeightBetweenSlots, Store.computeCommitteeWeightAndMembers,
    getCommitteesBetweenSlots_of_growth grow]

/-- A counted vote still counts when its validator is not a known equivocator. -/
private theorem voteCountsFor_of_growth (grow : EquivocatorGrowth s t) {node : ForkChoiceNode}
    {v : ValidatorIndex} (vote : s.voteCountsFor node v = true)
    (clean : v ∉ t.equivocatingIndices) :
    t.voteCountsFor node v = true := by
  obtain ⟨ids, rfl⟩ := grow.1
  obtain ⟨msg, tip, latest, -, supported, desc⟩ := s.exists_of_voteCountsFor vote
  refine Store.voteCountsFor_of_check _ latest (by simpa using clean) ?_
  refine bind_ok_iff.mpr ⟨tip, supported, ?_⟩
  simp only [Store.isAncestor, bind_ok_iff] at desc ⊢
  obtain ⟨block, found, reached, walk, test⟩ := desc
  exact ⟨block, found, reached, Store.getAncestor_of_blocks (store := s) (fun h => h) walk, test⟩

/-- Each supporter of a node still supports it or is a new known equivocator. -/
private theorem supportersOf_subset_of_growth (grow : EquivocatorGrowth s t)
    (indexable : src.RegistryIndexable) {node : ForkChoiceNode}
    {members : Std.TreeSet ValidatorIndex} (cover : ∀ v ∈ s.supportersOf src node, v ∈ members) :
    s.supportersOf src node ⊆ t.supportersOf src node ∪ t.equivocatorsOf src members := by
  intro v hv
  by_cases known : v ∈ t.equivocatingIndices
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨?_, known⟩
    rw [Store.activeMembers, Finset.mem_filter, List.mem_toFinset, Std.TreeSet.mem_toList]
    exact ⟨cover v hv, Store.isActiveAt_of_mem_supportersOf indexable hv⟩
  · apply Finset.mem_union_left
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at hv ⊢
    obtain ⟨entry, ⟨inside, counts⟩, rfl⟩ := hv
    exact ⟨entry, ⟨inside, voteCountsFor_of_growth grow counts known⟩, rfl⟩

/-- Each voter for the parent still counts or is a new known equivocator. -/
private theorem parentVotersOf_subset_of_growth (grow : EquivocatorGrowth s t)
    {members : Std.TreeSet ValidatorIndex} :
    s.parentVotersOf src members b parent ⊆
      t.parentVotersOf src members b parent ∪ t.equivocatorsOf src members := by
  obtain ⟨ids, rfl⟩ := grow.1
  intro v hv
  obtain ⟨active, unslashed, -, supports⟩ := Finset.mem_filter.mp hv
  rw [Finset.mem_union, Store.parentVotersOf, Store.equivocatorsOf, Finset.mem_filter,
    Finset.mem_filter]
  by_cases known : v ∈ ids
  · exact .inr ⟨active, known⟩
  · exact .inl ⟨active, unslashed, known, supports⟩

/-- Voters and equivocators together weigh no less after the new equivocators. -/
private theorem stake_add_equivocators_le (grow : EquivocatorGrowth s t)
    {members : Std.TreeSet ValidatorIndex} {old new : Finset ValidatorIndex}
    (dis : Disjoint old (s.equivocatorsOf src members))
    (move : old ⊆ new ∪ t.equivocatorsOf src members) (wt : ValidatorIndex → Nat) :
    stake wt old + stake wt (s.equivocatorsOf src members) ≤
      stake wt new + stake wt (t.equivocatorsOf src members) := by
  have sub : old ∪ s.equivocatorsOf src members ⊆ new ∪ t.equivocatorsOf src members := by
    intro v hv
    rcases Finset.mem_union.mp hv with voter | known
    · exact move voter
    · obtain ⟨active, h⟩ := Finset.mem_filter.mp known
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨active, grow.2 v h⟩)
  have sum : stake wt (old ∪ s.equivocatorsOf src members) =
      stake wt old + stake wt (s.equivocatorsOf src members) := Finset.sum_union dis
  rw [← sum]
  exact (stake_mono sub).trans (stake_union_le _ _)

/-- The voters and the adversary of a range lose at most the rise of the excess. -/
private theorem rangeLoss_of_growth {i j : Slot} {adv0 adv1 : Gwei}
    {old new : Finset ValidatorIndex}
    -- Only the set of known equivocators grows.
    (grow : EquivocatorGrowth s t)
    -- The old adversarial weight is `adv0`.
    (before : s.computeAdversarialWeight config head src i j = .ok adv0)
    -- The new adversarial weight is `adv1`.
    (after : t.computeAdversarialWeight config head src i j = .ok adv1)
    -- Old voters either remain or become known equivocators in these committees.
    (charge : ∀ members, s.getCommitteesBetweenSlots head i j = .ok members →
      Disjoint old (s.equivocatorsOf src members) ∧
      old ⊆ new ∪ t.equivocatorsOf src members) :
    -- The increase in excess equivocation bounds the net loss.
    ∃ w q0 q1 : Gwei, s.computeCommitteeWeightBetweenSlots head src i j = .ok w ∧
      s.getEquivocationScore head src i j = .ok q0 ∧
      t.getEquivocationScore head src i j = .ok q1 ∧
      stake (fun v => balanceAt src v.toNat) old + adv1.toNat ≤
        stake (fun v => balanceAt src v.toNat) new + adv0.toNat +
          (equivocationExcess config w q1 - equivocationExcess config w q0) := by
  obtain ⟨w, a, q0, weight, share, read0, rfl⟩ := Store.computeAdversarialWeight_steps before
  obtain ⟨w', a', q1, weight', share', read1, rfl⟩ := Store.computeAdversarialWeight_steps after
  rw [computeCommitteeWeightBetweenSlots_of_growth grow, weight, Except.ok.injEq] at weight'
  subst w'
  rw [share, Except.ok.injEq] at share'
  subst a'
  obtain ⟨members, ok, st0⟩ := Store.exists_stake_equivocatorsOf_of_getEquivocationScore read0
  obtain ⟨others, ok', st1⟩ := Store.exists_stake_equivocatorsOf_of_getEquivocationScore read1
  rw [getCommitteesBetweenSlots_of_growth grow, ok, Except.ok.injEq] at ok'
  subst others
  obtain ⟨dis, move⟩ := charge members ok
  have paid := stake_add_equivocators_le grow dis move (fun v => balanceAt src v.toNat)
  rw [st0, st1] at paid
  refine ⟨w, q0, q1, weight, read0, read1, ?_⟩
  have hundred : UInt64.toNat 100 = 100 := rfl
  rw [toNat_saturatingSub, toNat_saturatingSub, (mulChecked_ok_iff.mp share).2,
    UInt64.toNat_div, hundred]
  unfold equivocationExcess
  omega

/-- New equivocators keep the blocks. -/
private theorem block_of_growth (grow : EquivocatorGrowth s t) : t.block = s.block := by
  obtain ⟨ids, rfl⟩ := grow.1
  rfl

/-- A checked difference that succeeds is the plain difference. -/
private theorem subChecked_eq_sub {a b c : Slot} (ok : subChecked a b = .ok c) : c = a - b := by
  obtain ⟨le, val⟩ := subChecked_ok_iff.mp ok
  exact UInt64.toNat_inj.mp (val.trans (UInt64.toNat_sub_of_le a b
    (UInt64.le_iff_toNat_le.mpr le)).symm)

/-- The discount for the empty slots falls by at most the rise of their excess. -/
private theorem gapLoss_of_growth {disc0 disc1 : Gwei}
    -- Slashing preserves blocks and can only add equivocators.
    (grow : EquivocatorGrowth s t)
    -- The block and its parent delimit the gap.
    (blockOk : s.block root = .ok b)
    -- The parent block is stored.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The slot after the parent fits in 64 bits.
    (firstOk : addChecked parent.slot 1 = .ok (parent.slot + 1))
    -- The old discount is `disc0`.
    (before : s.computeEmptySlotSupportDiscount config head src root = .ok disc0)
    -- The new discount is `disc1`.
    (after : t.computeEmptySlotSupportDiscount config head src root = .ok disc1) :
    -- The loss of discount is at most the excess increase in the gap.
    ∃ z r0 r1 : Gwei,
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (b.slot - 1) = .ok z ∧
      s.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r0 ∧
      t.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r1 ∧
      disc0.toNat ≤ disc1.toNat +
        (equivocationExcess config z r1 - equivocationExcess config z r0) := by
  obtain ⟨last, members, adv, sub, ok, a0, val0, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount
      blockOk parentOk firstOk before
  obtain ⟨last', others, adv', sub', ok', a1, val1, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount
      (by rw [block_of_growth grow, blockOk]) (by rw [block_of_growth grow, parentOk]) firstOk after
  obtain rfl := subChecked_eq_sub sub
  obtain rfl := subChecked_eq_sub sub'
  rw [getCommitteesBetweenSlots_of_growth grow, ok, Except.ok.injEq] at ok'
  subst others
  have charge := rangeLoss_of_growth (old := s.parentVotersOf src members b parent)
      (new := t.parentVotersOf src members b parent) grow a0 a1 (by
    intro set found
    rw [ok, Except.ok.injEq] at found
    subst set
    refine ⟨Finset.disjoint_left.mpr ?_, parentVotersOf_subset_of_growth grow⟩
    intro v voter known
    exact (Store.mem_parentVotersOf.mp voter).2.2.1 (Finset.mem_filter.mp known).2)
  obtain ⟨z, r0, r1, weight, read0, read1, loss⟩ := charge
  refine ⟨z, r0, r1, weight, read0, read1, ?_⟩
  omega

/-- The first slot of the window of the adversary of a block, given its parent.

A block of a later epoch than its parent counts from the start of its epoch, else from its slot.
-/
def confirmationWindowStart (b parent : BeaconBlock preset fork) : Slot :=
  if computeEpochAtSlot preset parent.slot < computeEpochAtSlot preset b.slot then
    computeEpochAtSlot preset b.slot * preset.SLOTS_PER_EPOCH
  else
    b.slot

/-- The window of a block starts at or before it, in the epoch of the block. -/
private theorem confirmationWindowStart_facts (b parent : BeaconBlock preset fork) :
    confirmationWindowStart b parent ≤ b.slot ∧
    computeEpochAtSlot preset (confirmationWindowStart b parent) =
      computeEpochAtSlot preset b.slot := by
  have pos : 0 < preset.SLOTS_PER_EPOCH :=
    UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos
  have ok := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) b.slot
  unfold confirmationWindowStart
  split
  · exact ⟨UInt64.le_iff_toNat_le.mpr (computeStartSlotAtEpoch_le_lt pos ok).1,
      computeEpochAtSlot_computeStartSlotAtEpoch pos ok⟩
  · exact ⟨UInt64.le_refl _, rfl⟩

/-- The adversary of a block counts from the start of its window to the last slot. -/
theorem Store.getAdversarialWeight_eq_confirmationWindowStart {last : Slot}
    -- The current slot of the store is `now`.
    (clock : s.getCurrentSlot config = .ok now)
    -- The store holds the block of `root`.
    (blockOk : s.block root = .ok b)
    -- It holds the parent of the block too.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The range ends at `last`, the last slot before the current one.
    (lastOk : subChecked now 1 = .ok last) :
    -- The adversary of the block is that of the slots from the start of its window to `last`.
    s.getAdversarialWeight config head src root =
      s.computeAdversarialWeight config head src (confirmationWindowStart b parent) last := by
  have epoch : s.getBlockEpoch root = .ok (computeEpochAtSlot preset b.slot) := by
    simp only [Store.getBlockEpoch, blockOk, bind, Except.bind, pure, Except.pure]
  have prev : s.getBlockEpoch b.parentRoot = .ok (computeEpochAtSlot preset parent.slot) := by
    simp only [Store.getBlockEpoch, parentOk, bind, Except.bind, pure, Except.pure]
  unfold confirmationWindowStart
  split
  · rename_i lt
    exact Store.getAdversarialWeight_of_lt clock blockOk epoch prev lt
      (computeStartSlotAtEpoch_computeEpochAtSlot b.slot) lastOk
  · rename_i ge
    exact Store.getAdversarialWeight_of_not_lt clock blockOk epoch prev ge lastOk

/-- A threshold has its inputs read at the window of the block, and both bounds. -/
private theorem safetyThreshold_parts {h : Gwei}
    -- The current slot determines the end of the voting window.
    (clock : s.getCurrentSlot config = .ok now)
    -- The block is held in the store.
    (blockOk : s.block root = .ok b)
    -- The parent determines where to start counting empty slots.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The rule returns this threshold without an arithmetic error.
    (read : s.computeSafetyThreshold config head root src = .ok h) :
    -- The checked inputs, and both bounds of the threshold up to rounding down.
    ∃ boost m disc adv : Gwei, computeProposerScore config src = .ok boost ∧
      addChecked parent.slot 1 = .ok (parent.slot + 1) ∧ subChecked now 1 = .ok (now - 1) ∧
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (now - 1) = .ok m ∧
      s.computeEmptySlotSupportDiscount config head src root = .ok disc ∧
      s.computeAdversarialWeight config head src (confirmationWindowStart b parent) (now - 1) =
        .ok adv ∧
      2 * h.toNat + disc.toNat ≤ m.toNat + boost.toNat + 2 * adv.toNat ∧
      m.toNat + boost.toNat + 2 * adv.toNat ≤ 2 * h.toNat + disc.toNat + 1 := by
  obtain ⟨n, block, prev, boost, first, last, m, disc, adv, time, found, prior, score,
    add, sub, weight, discount, adversary⟩ := Store.computeSafetyThreshold_eq_ok read
  rw [clock, Except.ok.injEq] at time
  subst n
  rw [blockOk, Except.ok.injEq] at found
  subst block
  rw [parentOk, Except.ok.injEq] at prior
  subst prev
  obtain rfl := Except.ok.inj (add.symm.trans (addChecked_of_lt (addChecked_ok_iff.mp add).1))
  obtain rfl := subChecked_eq_sub sub
  refine ⟨boost, m, disc, adv, score, add, sub, weight, discount,
    (Store.getAdversarialWeight_eq_confirmationWindowStart clock blockOk parentOk sub).symm.trans
      adversary,
    Store.computeSafetyThreshold_lower_bound clock blockOk parentOk score add sub weight discount
      adversary read,
    Store.computeSafetyThreshold_bound clock blockOk parentOk score add sub weight discount
      adversary read⟩

/-- A verdict is the comparison of the support with the threshold, when not optimistic. -/
private theorem isOneConfirmed_parts {opt : OptimisticStore preset fork} {kept : Bool}
    (found : s.block root = .ok b)
    (test : s.isOneConfirmed config opt head src (s.tallyVotes src) root = .ok kept) :
    ∃ v h : Gwei, s.getAttestationScore { root := root } src = .ok v ∧
      s.computeSafetyThreshold config head root src = .ok h ∧
      (kept = true ↔ h < v ∧ opt.isPendingOptimistic config root b = false) := by
  simp only [Store.isOneConfirmed, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at test
  obtain ⟨v, support, h, bound, block, ok, rfl⟩ := test
  rw [found, Except.ok.injEq] at ok
  subst block
  exact ⟨v, h, support, bound, by simp⟩

/-- The losses of the support, the adversary and the discount bound the margin loss. -/
private theorem combine_margin_loss {v0 v1 h0 h1 d0 d1 a0 a1 base x y : Nat}
    (old : base + 2 * a0 ≤ 2 * h0 + d0 + 1) (new : 2 * h1 + d1 ≤ base + 2 * a1)
    (block : v0 + a1 ≤ v1 + a0 + x) (gap : d0 ≤ d1 + y) :
    v0 + h1 ≤ v1 + h0 + x + (y + 1) / 2 := by
  omega

/-- An accepted batch of attester slashings lowers the margin of a confirmed block by little.

The margin is the support less the safety threshold, for a fixed head, clock and balance source.

It falls by at most the rise of the equivocation above the Byzantine share of the window.

To that it adds half the rise above the share of the empty slots before the block, rounded up.

The new verdict is assumed to be returned, not an error. -/
theorem Store.isOneConfirmed_of_onAttesterSlashing_foldlM
    {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
    {anchor : BeaconState preset fork} {ab : BeaconBlock preset fork}
    {s t : Store preset fork} {opt : OptimisticStore preset fork}
    {src : BeaconState preset fork} {head root : Root}
    {b parent : BeaconBlock preset fork} {now : Slot} {kept : Bool}
    (batch : List (AttesterSlashing preset fork))
    -- Every slashing in the batch is accepted by the store.
    (run : batch.foldlM (fun st item => st.onAttesterSlashing config checks item) s = .ok t)
    -- The original store was built with a forward clock and fixed signature checks.
    (reach : Store.ForwardReachableWith config checks anchor ab s)
    -- The anchor block is no later than the anchor state.
    (anchored : ab.slot ≤ anchor.slot)
    -- Every position of the balance source fits a validator index.
    (indexable : src.RegistryIndexable)
    -- The minimum seed lookahead is at least one epoch.
    (lo : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (hi : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The mix ring retains the seeds needed for committee agreement.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The current slot determines the end of the voting window.
    (clock : s.getCurrentSlot config = .ok now)
    -- The store holds the block being tested.
    (blockOk : s.block root = .ok b)
    -- Its parent determines the skipped slots.
    (parentOk : s.block b.parentRoot = .ok parent)
    -- The head descends from the tested block.
    (desc : s.isAncestor { root := head } { root := root } = .ok true)
    -- The current epoch is at most one past the block's epoch.
    (near : (computeEpochAtSlot preset now).toNat ≤ (computeEpochAtSlot preset b.slot).toNat + 1)
    -- The original tally confirms the block.
    (confirmed : s.isOneConfirmed config opt head src (s.tallyVotes src) root = .ok true)
    -- The rule returns a verdict on the new tally.
    (retest : t.isOneConfirmed config opt head src (t.tallyVotes src) root = .ok kept) :
    ∃ w q0 q1 z r0 r1 v0 v1 h0 h1 : Gwei,
      -- The committees of the window of the adversary weigh `w`.
      s.computeCommitteeWeightBetweenSlots head src (confirmationWindowStart b parent) (now - 1) =
        .ok w ∧
      -- Their known equivocators weigh `q0` before the batch.
      s.getEquivocationScore head src (confirmationWindowStart b parent) (now - 1) = .ok q0 ∧
      -- They weigh `q1` after it.
      t.getEquivocationScore head src (confirmationWindowStart b parent) (now - 1) = .ok q1 ∧
      -- The committees of the empty slots between the parent and the block weigh `z`.
      s.computeCommitteeWeightBetweenSlots head src (parent.slot + 1) (b.slot - 1) = .ok z ∧
      -- Their known equivocators weigh `r0` before the batch.
      s.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r0 ∧
      -- They weigh `r1` after it.
      t.getEquivocationScore head src (parent.slot + 1) (b.slot - 1) = .ok r1 ∧
      -- The block has the support `v0` before the batch.
      s.getAttestationScore { root := root } src = .ok v0 ∧
      -- It has the support `v1` after it.
      t.getAttestationScore { root := root } src = .ok v1 ∧
      -- Its safety threshold is `h0` before the batch.
      s.computeSafetyThreshold config head root src = .ok h0 ∧
      -- It is `h1` after it.
      t.computeSafetyThreshold config head root src = .ok h1 ∧
      -- The margin falls by at most the rise of the window's excess and half that of the gap.
      v0.toNat + h1.toNat ≤
        v1.toNat + h0.toNat + (equivocationExcess config w q1 - equivocationExcess config w q0) +
          (equivocationExcess config z r1 - equivocationExcess config z r0 + 1) / 2 ∧
      -- A margin above that fall keeps the block confirmed.
      (h0.toNat + (equivocationExcess config w q1 - equivocationExcess config w q0) +
          (equivocationExcess config z r1 - equivocationExcess config z r0 + 1) / 2 <
        v0.toNat → kept = true) := by
  have grow := equivocatorGrowth_of_foldlM run
  have clock' : t.getCurrentSlot config = .ok now := by
    obtain ⟨ids, rfl⟩ := grow.1
    exact clock
  have block' : t.block root = .ok b := by rw [block_of_growth grow, blockOk]
  have parent' : t.block b.parentRoot = .ok parent := by rw [block_of_growth grow, parentOk]
  obtain ⟨v0, h0, votes0, bound0, test0⟩ := isOneConfirmed_parts blockOk confirmed
  obtain ⟨v1, h1, votes1, bound1, test1⟩ := isOneConfirmed_parts block' retest
  obtain ⟨above, valid⟩ := test0.mp rfl
  obtain ⟨boost, m, disc0, adv0, score, firstOk, lastOk, weight, gap0, range0, -, upper⟩ :=
    safetyThreshold_parts clock blockOk parentOk bound0
  obtain ⟨boost', m', disc1, adv1, score', -, -, weight', gap1, range1, lower, -⟩ :=
    safetyThreshold_parts clock' block' parent' bound1
  rw [score, Except.ok.injEq] at score'
  subst boost'
  rw [computeCommitteeWeightBetweenSlots_of_growth grow, weight, Except.ok.injEq] at weight'
  subst m'
  obtain ⟨z, r0, r1, wz, gr0, gr1, gap⟩ := gapLoss_of_growth grow blockOk parentOk firstOk gap0 gap1
  obtain ⟨startLe, sameEpoch⟩ := confirmationWindowStart_facts b parent
  let node : ForkChoiceNode := { root := root }
  obtain ⟨w, q0, q1, ww, qr0, qr1, loss⟩ := rangeLoss_of_growth
    (old := s.supportersOf src node) (new := t.supportersOf src node) grow range0 range1 (by
      intro members read
      refine ⟨Store.disjoint_supportersOf_equivocatorsOf, supportersOf_subset_of_growth grow
        indexable ?_⟩
      exact reach.supportersOf_mem_committees_of_near anchored lo hi ring clock blockOk startLe
        lastOk desc (by rw [sameEpoch]; exact near) read)
  rw [Store.stake_supportersOf indexable votes0, Store.stake_supportersOf indexable votes1] at loss
  have margin := combine_margin_loss upper lower loss gap
  refine ⟨w, q0, q1, z, r0, r1, v0, v1, h0, h1, ww, qr0, qr1, wz, gr0, gr1,
    votes0, votes1, bound0, bound1, margin, ?_⟩
  intro surplus
  refine test1.mpr ⟨UInt64.lt_iff_toNat_lt.mpr ?_, valid⟩
  omega

end EthLib.Consensus
