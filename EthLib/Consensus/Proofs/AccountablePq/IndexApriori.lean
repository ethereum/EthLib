module

public import EthLib.Consensus.Proofs.AccountablePq.AcrossPq
public import EthLib.Consensus.Proofs.AccountablePq.DriftBridge
public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork

import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# Drift by index, bounded in advance

Shrinking the reference set of indices costs its missing stake at `x`, once in each drift.

The drift from `x` passes through any later state of the branch, as a sum of two drifts.

On a branch that does not cross PQ, the drift by index is the a priori drift read at `x`.

The gap of the reference set is added.

So accountable safety by index has a bound fixed at `x` while its window stays on one side of PQ.

The tails may cross the upgrade later.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The stake at `x` of the unslashed active indices outside a reference set.

It is what the reference set gives up against the whole unslashed active stake at `x`. -/
noncomputable def referenceGap (reference : Finset ValidatorIndex)
    (x : ForkedBeaconState preset) : Nat :=
  Models.stake (indexWeight x.state) (unslashedIndices x.state \ reference)

/-- The whole unslashed active set gives up nothing. -/
theorem referenceGap_unslashedIndices (x : ForkedBeaconState preset) :
    referenceGap (unslashedIndices x.state) x = 0 := by
  simp [referenceGap]

/-- A sum of weights inside `S` over any set is at most the stake of `S`. -/
private theorem sum_supported_le (S T : Finset ValidatorIndex) (w : ValidatorIndex → Nat) :
    (∑ i ∈ T, Models.supported S w i) ≤ Models.stake w S := by
  classical
  unfold Models.supported Models.stake
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun _ _ _ => Nat.zero_le _

open Classical in
/-- A smaller reference set drifts at most as much as a larger one, plus the stake it lacks.

The loss reads fewer indices, and the gain counts the missing indices once, at their weight at `x`.
-/
theorem indexDriftOn_le_of_subset {reference larger : Finset ValidatorIndex}
    (subset : reference ⊆ larger) (x y : ForkedBeaconState preset) :
    indexDriftOn reference x y ≤
      indexDriftOn larger x y + Models.stake (indexWeight x.state) (larger \ reference) := by
  have loss : (∑ i ∈ reference.filter (¬ SlashedIndex y.state ·),
      (indexWeight x.state i -
        Models.supported (recentIndices y.state) (indexWeight y.state) i)) ≤
      ∑ i ∈ larger.filter (¬ SlashedIndex y.state ·),
        (indexWeight x.state i -
          Models.supported (recentIndices y.state) (indexWeight y.state) i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ subset)
      fun _ _ _ => Nat.zero_le _
  have gain : (∑ i ∈ recentIndices y.state,
      (indexWeight y.state i - Models.supported reference (indexWeight x.state) i)) ≤
      (∑ i ∈ recentIndices y.state,
        (indexWeight y.state i - Models.supported larger (indexWeight x.state) i)) +
      Models.stake (indexWeight x.state) (larger \ reference) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_trans
      (Finset.sum_add_distrib).le (Nat.add_le_add_left
        (sum_supported_le (larger \ reference) _ (indexWeight x.state)) _))
    -- An index of the larger set outside the reference set loses its weight at `x`.
    show _ ≤ _ + Models.supported (larger \ reference) (indexWeight x.state) i
    unfold Models.supported
    by_cases inLarger : i ∈ larger <;> by_cases inReference : i ∈ reference
    · simp only [inLarger, inReference, ite_true, Finset.mem_sdiff, not_true, and_false,
        ite_false]
      omega
    · simp only [inLarger, inReference, ite_true, ite_false, Finset.mem_sdiff, not_false_eq_true,
        and_self]
      omega
    · exact absurd (subset inReference) inLarger
    · simp only [inLarger, inReference, ite_false, Finset.mem_sdiff, false_and]
      omega
  unfold indexDriftOn
  omega

/-- A slashed validator stays slashed at its index along a run. -/
theorem SlashedIndex.forward {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {i : ValidatorIndex} (slashed : SlashedIndex x.state i) : SlashedIndex y.state i :=
  have ⟨v, found, flag⟩ := slashed
  tail.slashedPersistence i.toNat v found flag

/-- A recent index outside the unslashed active indices is not active at the current epoch. -/
private theorem not_active_of_recent {fork : Fork} {s : BeaconState preset fork}
    {i : ValidatorIndex} (recent : i ∈ recentIndices s) (out : i ∉ unslashedIndices s) :
    i ∉ (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset := by
  classical
  intro active
  obtain ⟨-, fresh⟩ := Finset.mem_filter.mp recent
  have small := lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp active)
  refine out (Finset.mem_filter.mpr ⟨active, _, Array.getElem?_eq_getElem small, ?_⟩)
  cases flag : (s.validators.data[i.toNat]'small).slashed
  · rfl
  · exact absurd ⟨_, Array.getElem?_eq_getElem small, flag⟩ fresh

open Classical in
/-- The drift from `x` to `y` is at most the drift from `x` to a state `u` of the branch.

The drift from `u` to `y` is added, against the unslashed active indices at `u`.

The run from `u` to `y` keeps every slashed flag, which is all the proof needs of it.

Neither drift reads keys, so `u` may lie on either side of the upgrade to PQ. -/
theorem indexDriftOn_le_add (reference : Finset ValidatorIndex) (x : ForkedBeaconState preset)
    {u y : ForkedBeaconState preset} (tail : Run config checks u y) :
    indexDriftOn reference x y ≤
      indexDriftOn reference x u + indexDriftOn (unslashedIndices u.state) u y := by
  unfold indexDriftOn
  -- Names for the weights and the supports at the three states.
  set wx := indexWeight x.state
  set wu := indexWeight u.state
  set wy := indexWeight y.state
  set active := (getActiveValidatorIndices u.state (getCurrentEpoch u.state)).toFinset
  set su := Models.supported (recentIndices u.state) wu
  set sy := Models.supported (recentIndices y.state) wy
  set U := unslashedIndices u.state
  -- The loss to `y` splits at `u`; an index recent at `u` but not active there is boundary stake.
  have pointLoss : ∀ i ∈ reference.filter (¬ SlashedIndex y.state ·),
      wx i - sy i ≤ (if ¬ SlashedIndex u.state i then wx i - su i else 0) +
        (if i ∈ U.filter (¬ SlashedIndex y.state ·) then wu i - sy i else 0) +
        Models.supported (recentIndices u.state \ active) wu i := by
    intro i member
    have freshY := (Finset.mem_filter.mp member).2
    have freshU : ¬ SlashedIndex u.state i := fun early => freshY (early.forward tail)
    simp only [freshU, not_false_eq_true, ite_true, Finset.mem_filter, freshY, and_true]
    by_cases recent : i ∈ recentIndices u.state
    · by_cases inU : i ∈ U
      · have : su i = wu i := by simp [su, Models.supported, recent]
        simp only [inU, ite_true]
        omega
      · have boundary : i ∈ recentIndices u.state \ active :=
          Finset.mem_sdiff.mpr ⟨recent, not_active_of_recent recent inU⟩
        have : su i = wu i := by simp [su, Models.supported, recent]
        simp only [inU, ite_false, Models.supported, boundary, ite_true]
        omega
    · have : su i = 0 := by simp [su, Models.supported, recent]
      omega
  have loss : (∑ i ∈ reference.filter (¬ SlashedIndex y.state ·), (wx i - sy i)) ≤
      (∑ i ∈ reference.filter (¬ SlashedIndex u.state ·), (wx i - su i)) +
        (∑ i ∈ U.filter (¬ SlashedIndex y.state ·), (wu i - sy i)) +
        indexBoundaryStake u := by
    refine le_trans (Finset.sum_le_sum pointLoss) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (sum_supported_le _ _ wu)
    · rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1.1, h.2⟩)
        fun _ _ _ => Nat.zero_le _
    · rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i h => (Finset.mem_filter.mp h).2)
        fun _ _ _ => Nat.zero_le _
  -- The gain at `y` splits at `u`: support kept from `u`, then what `u` gained over `x`.
  have pointGain : ∀ i ∈ recentIndices y.state,
      wy i - Models.supported reference wx i ≤ (wy i - Models.supported U wu i) +
        (if i ∈ U then wu i - Models.supported reference wx i else 0) := by
    intro i _
    by_cases inU : i ∈ U
    · simp only [Models.supported, inU, ite_true]
      omega
    · simp only [Models.supported, inU, ite_false]
      omega
  have gain : (∑ i ∈ recentIndices y.state, (wy i - Models.supported reference wx i)) ≤
      (∑ i ∈ recentIndices y.state, (wy i - Models.supported U wu i)) +
        ∑ i ∈ recentIndices u.state, (wu i - Models.supported reference wx i) := by
    refine le_trans (Finset.sum_le_sum pointGain) ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add_left ?_ _
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right.trans (unslashedIndices_subset_recentIndices _))
      fun _ _ _ => Nat.zero_le _
  omega

/-- On a branch that does not cross PQ, the drift by index is bounded at `x` in advance.

The bound is the a priori drift of the window read at `x`, plus the gap of the reference set.

The reference set holds unslashed indices active at `x`. -/
theorem indexDriftOn_le_forkDrift {g x y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry at `y` has at most `2^40` keys.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The branch does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- Assume that no two keys of the run to `x` derive one legacy key at that upgrade.
    --
    -- Such a pair would be a collision of Keccak-256.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the run to `x` fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {high : Nat}
    -- The epoch of `y` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high)
    {reference : Finset ValidatorIndex} (referenceSubset : reference ⊆ unslashedIndices x.state) :
    indexDriftOn reference x y ≤
      forkDrift (config := config) x high + referenceGap reference x := by
  have uniqueX := shared.pubkeysDistinct_of_keys genesis keys
  obtain ⟨kept, carried⟩ := validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps within
  -- The whole unslashed active set of `x` drifts by index as its keys drift by key.
  have same := indexDriftOn_eq_stateDriftOn kept (carried uniqueX) (unslashedIndices x.state)
    fun i member =>
      lt_size_of_mem_recentIndices (unslashedIndices_subset_recentIndices _ member)
  rw [← unslashedKeys_eq_image uniqueX] at same
  have bound :
      indexDriftOn (unslashedIndices x.state) x y ≤ forkDrift (config := config) x high := by
    rw [same]
    exact stateDrift_le_forkDrift shared tail genesis parameters caps aligned twoSlots room
      within keys delays backlog window guard
  exact (indexDriftOn_le_of_subset referenceSubset x y).trans (Nat.add_le_add_right bound _)

/-- Caching the slot keeps the drift by index at the state of a quorum call. -/
theorem QuorumCall.indexDriftOn_state {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (reference : Finset ValidatorIndex)
    (x : ForkedBeaconState preset) :
    indexDriftOn reference x call.state = indexDriftOn reference x call.before := by
  obtain ⟨_, _, _, frame, validators, _⟩ := call.toEpochCall.selected_prefix
  have sameEpoch : getCurrentEpoch call.cached = getCurrentEpoch call.before.state := by
    simp only [getCurrentEpoch, frame.slot]
  have weight : indexWeight call.cached = indexWeight call.before.state := by
    funext i
    simp only [indexWeight, validators]
  have slashed : SlashedIndex call.cached = SlashedIndex call.before.state := by
    funext i
    simp only [SlashedIndex, validators]
  have indices : getActiveValidatorIndices call.cached =
      getActiveValidatorIndices call.before.state := by
    funext epoch
    unfold getActiveValidatorIndices
    rw [validators]
  have recent : recentIndices call.cached = recentIndices call.before.state := by
    unfold recentIndices getPreviousEpoch
    rw [slashed, indices, sameEpoch]
  show indexDriftOn reference x ⟨call.before.fork, call.cached⟩ = _
  unfold indexDriftOn indexBoundaryStake
  simp only [weight, slashed, recent, indices, sameEpoch]
  classical
  rw [Finset.filter_congr (q := fun i => ¬ SlashedIndex call.before.state i)
    fun i _ => by rw [slashed]]

/-- A quorum call of a tail from `x`, inside a window that does not cross PQ, drifts by index
at most the a priori drift read at `x`, plus the gap of the reference set.

The call targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`.
-/
private theorem call_indexDrift_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis config checks g) (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) {low high : Nat}
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (uncrossed : crossesPq config x high = false) (guard : forkGuardAt config x high)
    (call : QuorumCall (shared.append tail)) (lower : low ≤ call.target.epoch.toNat)
    (upper : call.target.epoch.toNat ≤ high) {reference : Finset ValidatorIndex}
    (referenceSubset : reference ⊆ unslashedIndices x.state) :
    indexDriftOn reference x call.state ≤
      forkDrift (config := config) x high + referenceGap reference x := by
  -- The call is in the tail, so a run from `x` reaches the state it caches.
  obtain ⟨pre, post, -⟩ := tail.contains_split (.slot call.advanced)
    (call_after_reference shared tail parameters low starts call lower)
  have window : (getCurrentEpoch call.before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [(call.cached_frame x).1] at target
    omega
  have rest : Run config checks call.before y := (Run.nil.snoc (.slot call.advanced)).append post
  rw [call.indexDriftOn_state]
  -- The registry only grows, so the room at the end of the tail holds at the call.
  exact indexDriftOn_le_forkDrift shared pre genesis parameters caps aligned twoSlots
    (fun later => (registryGrows_of_chainSteps rest.chainSteps).trans
      (room (Nat.le_trans later (fork_le_of_chainSteps rest.chainSteps))))
    (pqUncrossed_of_not_crossesPq pre window uncrossed) keys delays backlog window guard
    referenceSubset

open Classical in
/-- Accountable safety across a split at `x`, by index, with a bound fixed at `x`.

The window of the conflict, through one epoch past the right field, does not cross PQ.

The tails may cross it later.

Then a quorum call of each run bounds a set of indices of `x`, chosen from their target epochs.

The bound is three times the stake of its accountable indices, plus twice two terms read at `x`.

They are the a priori drift of the window and the gap of the set.

Otherwise SHA-256 collides in a root of the runs, or a root is zero.

Accountable means attributable, as in the bound by index without an a priori drift. -/
theorem accountable_safety_across_pq_apriori {g x a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The preset orders its caps, its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry at the end of each run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Assume that no two keys of the shared run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of Keccak-256.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- From PQ, assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- From PQ, assume that each consolidation backlog of the shared run fits that delay.
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded)
    (j : Checkpoint)
    -- The window from `x` through epoch `j.epoch + 1` does not cross the upgrade to PQ.
    (uncrossed : crossesPq config x j.epoch.toNat = false)
    -- Each run weighs its active indices above 1.5 increments at epoch calls after epoch 1.
    --
    -- This holds through epoch `j.epoch + 1`.
    (enoughA : EnoughIndexStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughIndexStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    -- The reference set of each pair of target epochs holds unslashed indices active at `x`.
    (reference : Nat → Nat → Finset ValidatorIndex)
    (referenceSubset : ∀ e f, reference e f ⊆ unslashedIndices x.state) :
    -- A quorum call of the left run and one of the right run target epochs between the two.
    (∃ (one : QuorumCall (shared.append left)) (two : QuorumCall (shared.append right)),
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      let r := reference one.target.epoch.toNat two.target.epoch.toNat
      Models.stake (indexWeight x.state) r ≤
        3 * Models.stake (indexWeight x.state) (r.filter
          (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) +
          2 * (forkDrift (config := config) x j.epoch.toNat + referenceGap r x)) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  rcases accountable_safety_across_pq shared left right parameters genesis j enoughA enoughB
      field ordered conflict reference referenceSubset with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩ | hashes
  · refine .inl ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, ?_⟩
    dsimp only at bound ⊢
    by_cases guard : forkGuardAt config x j.epoch.toNat
    · have starts := conflict_starts shared left right _ j ordered conflict
      have driftOne := call_indexDrift_le shared left genesis parameters caps aligned twoSlots
        roomA keys delays backlog starts uncrossed guard one lowerOne upperOne
        (referenceSubset one.target.epoch.toNat two.target.epoch.toNat)
      have driftTwo := call_indexDrift_le shared right genesis parameters caps aligned twoSlots
        roomB keys delays backlog starts uncrossed guard two lowerTwo upperTwo
        (referenceSubset one.target.epoch.toNat two.target.epoch.toNat)
      omega
    · -- The a priori drift is then the whole unslashed active stake at `x`.
      have uniqueX := shared.pubkeysDistinct_of_keys genesis keys
      have whole := stake_eq_driftWith_of_not_guard (config := config)
        (reachesGloas config x j.epoch.toNat) x j.epoch.toNat guard
      rw [unslashedKeys_eq_image uniqueX, stake_image_keyAt uniqueX _ fun i member =>
        lt_size_of_mem_recentIndices (unslashedIndices_subset_recentIndices _ member)] at whole
      have inside := Models.stake_mono (w := indexWeight x.state)
        (referenceSubset one.target.epoch.toNat two.target.epoch.toNat)
      unfold forkDrift
      omega
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
