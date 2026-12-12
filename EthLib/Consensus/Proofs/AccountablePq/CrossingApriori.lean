module

public import EthLib.Consensus.Proofs.AccountablePq.IndexApriori
public import EthLib.Consensus.Proofs.AccountablePq.UpgradeDrift
public import EthLib.Consensus.Proofs.DirectSafety.AprioriSlotPrefix

/-!
# Drift by index across the upgrade to PQ, bounded in advance

The Heze state that the upgrade to PQ reads drifts by index within the a priori drift at `x`.

The upgrade adds twice the stake of its exits, and a state after it drifts from the PQ state.

The exits weigh at most the unregistered stake at `x` plus that drift, if registrations are kept.

Kept means for each registered index of `x` still unslashed and active at the Heze state.

The drift at the PQ state is assumed at most a number, so the bound is fixed at `x` up to it.

The guard at the PQ state is not assumed.

Where it fails, that drift is the unslashed active stake there.

Then the stake at `x` is at most that stake plus three terms.

They are the drift to the Heze state, twice its exits, and the stake of indices a tail slashes.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The two parts of a crossing branch -/

/-- The Heze state inside the slot that enters PQ drifts by index within the a priori drift.

The gap of the reference set is added; the set holds only unslashed indices active at `x`. -/
theorem indexDriftOn_le_forkDrift_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high)
    {reference : Finset ValidatorIndex} (referenceSubset : reference ⊆ unslashedIndices x.state) :
    -- Without PQ, the slot ends at the Heze state that the upgrade to PQ reads.
    --
    -- That upgrade gives `t`, and the drift of that state is within the bound.
    ∃ pre : BeaconState preset .hegota, ∃ post : BeaconState preset .pq,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ ∧
        upgradeToPq config pre = .ok post ∧ t = ⟨.pq, post⟩ ∧
        indexDriftOn reference x ⟨.hegota, pre⟩ ≤
          forkDrift (config := config) x high + referenceGap reference x := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  refine ⟨pre, post, slot, upgraded, rfl, ?_⟩
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the run to `x` and the branch through the slot form a run to the Heze state.
  have bounded := indexDriftOn_le_forkDrift (config := config.withoutPq)
    (shared.withoutPq twoSlots before) ((tail.withoutPq twoSlots early).snoc (.slot slot))
    genesis.withoutPq parameters caps aligned twoSlots
    (fun _ => (upgradeToPq_validators_size upgraded).symm.trans_le room)
    (.of_lt_pq (show Fork.hegota < .pq by decide))
    (by
      rw [Run.legacyKeys_eq_nil _ before]
      simp [LegacyKeyCollision])
    (fun late => absurd late (Nat.not_le_of_lt before))
    (fun late => absurd late (Nat.not_le_of_lt before))
    (by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window)
    (by rw [forkGuardAt_withoutPq]; exact guard) referenceSubset
  rwa [forkDrift_withoutPq] at bounded

/-- A state after the slot that enters PQ drifts by index within a sum of three terms.

The first is the a priori drift at `x`, plus the gap of the reference set.

The second is twice the exits of the upgrade to PQ.

The third is the a priori drift at the PQ state `t`, so it is read at `t`, not at `x`. -/
theorem indexDriftOn_le_of_enterPq {g x s t y : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`, and a run continues it to `y`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) (rest : Run config checks t y)
    -- Assume that the registry at `y` has at most `2^40` keys.
    (room : y.state.validators.data.size ≤ 2 ^ 40)
    -- Assume that no two keys of the run to `t` derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keys : ¬ LegacyKeyCollision ((shared.append tail).snoc (.slot crossing)).legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that each consolidation backlog of the run to `t` fits that delay.
    (backlog : ((shared.append tail).snoc (.slot crossing)).ConsolidationBacklogsBounded)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (window : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the window holds at `x` and at `t`.
    (guard : forkGuardAt config x high) (guardPq : forkGuardAt config t high)
    {reference : Finset ValidatorIndex} (referenceSubset : reference ⊆ unslashedIndices x.state) :
    -- Without PQ, the slot ends at the Heze state that the upgrade to PQ reads.
    --
    -- That state drifts within the a priori drift at `x`, and `y` within the three terms.
    ∃ pre : BeaconState preset .hegota,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ ∧
        indexDriftOn reference x ⟨.hegota, pre⟩ ≤
          forkDrift (config := config) x high + referenceGap reference x ∧
        indexDriftOn reference x y ≤
          forkDrift (config := config) x high + referenceGap reference x +
            2 * upgradeExitStake pre + forkDrift (config := config) t high := by
  have roomT : t.state.validators.data.size ≤ 2 ^ 40 :=
    (registryGrows_of_chainSteps rest.chainSteps).trans room
  have windowT : (getCurrentEpoch t.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps))
      window
  obtain ⟨pre, post, slot, upgraded, same, first⟩ :=
    indexDriftOn_le_forkDrift_of_enterPq shared tail genesis parameters caps aligned twoSlots
      crossing early entered roomT windowT guard referenceSubset
  refine ⟨pre, slot, first, ?_⟩
  -- The upgrade adds at most twice its exits.
  have upgrade := indexDriftOn_upgradeToPq_le upgraded reference x
  rw [← same] at upgrade
  -- From `t`, the rest of the branch does not cross PQ.
  have second := indexDriftOn_le_forkDrift ((shared.append tail).snoc (.slot crossing)) rest
    genesis parameters caps aligned twoSlots (fun _ => room) (.of_pq_le entered) keys
    (fun _ => delays) (fun _ => backlog) window guardPq (Finset.Subset.refl _)
  rw [referenceGap_unslashedIndices] at second
  have split := indexDriftOn_le_add reference x rest
  omega

/-! ## Registrations kept until the upgrade -/

/-- A PQ registration names the index at a Heze state.

No state of another fork has a registration that counts. -/
def PqRegisteredAt : ForkedBeaconState preset → ValidatorIndex → Prop
  | ⟨.hegota, state⟩, i => PqRegistered state i
  | _, _ => False

open Classical in
/-- The stake at `x` of the unslashed active indices without a PQ registration at `x`.

Before Heze no index is registered, so it is the whole unslashed active stake. -/
noncomputable def unregisteredStake (x : ForkedBeaconState preset) : Nat :=
  Models.stake (indexWeight x.state) ((unslashedIndices x.state).filter (¬ PqRegisteredAt x ·))

/-- An index registered for PQ at `x` keeps its registration at the Heze state, if still counted.

The index is unslashed and active at `x`, and it is still unslashed and active at the Heze state.

A slashed index is not asked to keep its registration.

Registrations are not kept in general: an exit loses its registration when it is initiated.

That holds for a voluntary exit, an ejection, and an exit or consolidation by request. -/
def RegistrationsKeptAt (x : ForkedBeaconState preset) (pre : BeaconState preset .hegota) : Prop :=
  ∀ i ∈ unslashedIndices x.state, PqRegisteredAt x i → i ∈ unslashedIndices pre →
    PqRegistered pre i

open Classical in
/-- If registrations are kept, the exits of the upgrade weigh at most the unregistered stake at `x`.

The drift by index from `x` to the Heze state is added. -/
theorem upgradeExitStake_le_of_kept {x : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} (kept : RegistrationsKeptAt x pre) :
    upgradeExitStake pre ≤
      unregisteredStake x + indexDriftOn (unslashedIndices x.state) x ⟨.hegota, pre⟩ := by
  refine (upgradeExitStake_le pre (unslashedIndices x.state) x).trans
    (Nat.add_le_add_right (Models.stake_mono ?_) _)
  -- An exit inside the unslashed active set of `x` was not registered at `x`.
  intro i member
  obtain ⟨exit, fresh⟩ := Finset.mem_inter.mp member
  obtain ⟨counted, unregistered⟩ := Finset.mem_filter.mp exit
  exact Finset.mem_filter.mpr
    ⟨fresh, fun registered => unregistered (kept i fresh registered counted)⟩

/-- The branch from `x` keeps the PQ registrations of `x` until the slot where it enters PQ.

It reads the Heze state that this slot reaches without the upgrade to PQ.

That state is the one the upgrade to PQ reads.

Only a slot that enters PQ by epoch `high + 1` counts. -/
def _root_.EthLib.Consensus.Run.RegistrationsKept {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : Nat) : Prop :=
  ∀ {s t : ForkedBeaconState preset} (ok : advanceSlotAcross config checks s = .ok t),
    tail.Contains (.slot ok) → s.fork < .pq → .pq ≤ t.fork →
      (getCurrentEpoch t.state).toNat ≤ high + 1 →
      ∀ pre : BeaconState preset .hegota,
        advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ →
          RegistrationsKeptAt x pre

/-- At the PQ state of the branch, the a priori drift of the window is at most `bound`.

The state is the one after the slot where the branch enters PQ, and `bound` is a fixed number.

The a priori bound is read at that state, so the bound is assumed here, not derived from `x`.

The guard of the window at that state is not assumed.

Where it fails, the drift is the unslashed active stake at that state.

Only a slot that enters PQ by epoch `high + 1` counts. -/
def _root_.EthLib.Consensus.Run.PqEntryDriftWithin {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high bound : Nat) : Prop :=
  ∀ {s t : ForkedBeaconState preset} (ok : advanceSlotAcross config checks s = .ok t),
    tail.Contains (.slot ok) → s.fork < .pq → .pq ≤ t.fork →
      (getCurrentEpoch t.state).toNat ≤ high + 1 →
      forkDrift (config := config) t high ≤ bound

/-! ## A PQ state where the guard fails -/

open Classical in
/-- The stake at `x` of the reference indices not slashed at `y` is at most a sum of two terms.

They are the drift by index from `x` to `y`, and the unslashed active stake at `y`. -/
theorem stake_unslashedAt_le_indexDriftOn (reference : Finset ValidatorIndex)
    (x y : ForkedBeaconState preset) :
    Models.stake (indexWeight x.state) (reference.filter (¬ SlashedIndex y.state ·)) ≤
      indexDriftOn reference x y +
        Models.stake (indexWeight y.state) (unslashedIndices y.state) := by
  -- Each weight at `x` is at most its loss plus its weight at `y` among the recent indices of `y`.
  have split : Models.stake (indexWeight x.state) (reference.filter (¬ SlashedIndex y.state ·)) ≤
      (∑ i ∈ reference.filter (¬ SlashedIndex y.state ·), (indexWeight x.state i -
          Models.supported (recentIndices y.state) (indexWeight y.state) i)) +
        ∑ i ∈ reference.filter (¬ SlashedIndex y.state ·),
          Models.supported (recentIndices y.state) (indexWeight y.state) i := by
    unfold Models.stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  have inside : (∑ i ∈ reference.filter (¬ SlashedIndex y.state ·),
      Models.supported (recentIndices y.state) (indexWeight y.state) i) =
      Models.stake (indexWeight y.state)
        (reference.filter (¬ SlashedIndex y.state ·) ∩ recentIndices y.state) := by
    unfold Models.supported Models.stake
    rw [Finset.sum_ite_mem]
  -- The recent indices of `y` weigh at most its unslashed active stake plus its boundary stake.
  have recent : Models.stake (indexWeight y.state)
      (reference.filter (¬ SlashedIndex y.state ·) ∩ recentIndices y.state) ≤
      Models.stake (indexWeight y.state) (recentIndices y.state) :=
    Models.stake_mono Finset.inter_subset_right
  have parts : Models.stake (indexWeight y.state) (recentIndices y.state) =
      Models.stake (indexWeight y.state) (recentIndices y.state \ unslashedIndices y.state) +
        Models.stake (indexWeight y.state) (unslashedIndices y.state) := by
    unfold Models.stake
    exact (Finset.sum_sdiff (unslashedIndices_subset_recentIndices _)).symm
  have boundary := stake_recentIndices_sdiff_le y
  unfold indexDriftOn
  omega

/-- Where the guard fails, the a priori drift is the unslashed active stake, weighed by index.

The run to the state starts at a genesis built from deposits, with no collision of legacy keys. -/
theorem forkDrift_eq_stake_of_not_guard {g t : ForkedBeaconState preset}
    (run : Run config checks g t) (genesis : Genesis config checks g)
    (keys : ¬ LegacyKeyCollision run.legacyKeys) {high : Nat}
    (guard : ¬ forkGuardAt config t high) :
    forkDrift (config := config) t high =
      Models.stake (indexWeight t.state) (unslashedIndices t.state) := by
  have unique := run.pubkeysDistinct_of_keys genesis keys
  have total := stake_eq_driftWith_of_not_guard (config := config)
    (reachesGloas config t high) t high guard
  rw [unslashedKeys_eq_image unique, stake_image_keyAt unique _ fun i member =>
    lt_size_of_mem_recentIndices (unslashedIndices_subset_recentIndices _ member)] at total
  exact total.symm

open Classical in
/-- The unslashed active stake at `x` is at most that of the PQ entry state plus two terms.

The first is the stake at `x` of the indices that a slashing in the branch names.

The second is three times the a priori drift at `x` plus twice its unregistered stake.

Assume that the Heze state that the upgrade to PQ reads keeps the PQ registrations of `x`.

That is asked only for each index still unslashed and active there. -/
theorem stake_unslashedIndices_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (first : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`.
    (ok : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high)
    -- Assume that the Heze state that the upgrade to PQ reads keeps the registrations of `x`.
    (kept : ∀ pre : BeaconState preset .hegota,
      advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩ →
        RegistrationsKeptAt x pre) :
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
      Models.stake (indexWeight x.state)
          ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) +
        (3 * forkDrift (config := config) x high + 2 * unregisteredStake x) +
        Models.stake (indexWeight t.state) (unslashedIndices t.state) := by
  obtain ⟨hz, after, slot, upgraded, same, firstDrift⟩ :=
    indexDriftOn_le_forkDrift_of_enterPq shared first genesis parameters caps aligned
      twoSlots ok early entered room window guard (Finset.Subset.refl _)
  rw [referenceGap_unslashedIndices] at firstDrift
  -- The upgrade adds at most twice its exits, which the kept registrations bound.
  have upgrade := indexDriftOn_upgradeToPq_le upgraded (unslashedIndices x.state) x
  rw [← same] at upgrade
  have exits := upgradeExitStake_le_of_kept (kept hz slot)
  have remaining := stake_unslashedAt_le_indexDriftOn (unslashedIndices x.state) x t
  -- An index of `x` slashed at `t` is slashed by a block of the branch.
  have slashed : Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter (SlashedIndex t.state ·)) ≤
      Models.stake (indexWeight x.state)
        ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) := by
    refine Models.stake_mono fun i chosen => ?_
    obtain ⟨fresh, v, found, flag⟩ := Finset.mem_filter.mp chosen
    refine Finset.mem_filter.mpr ⟨fresh, ?_⟩
    rcases (first.snoc (.slot ok)).slashed_evidenceAt i v found flag with atX | evidence
    · exact absurd atX (not_slashedIndex_of_mem_unslashedIndices fresh)
    · exact evidence
  have parts := Finset.sum_filter_add_sum_filter_not (unslashedIndices x.state)
    (SlashedIndex t.state ·) (indexWeight x.state)
  change Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter (SlashedIndex t.state ·)) +
    Models.stake (indexWeight x.state)
      ((unslashedIndices x.state).filter (¬ SlashedIndex t.state ·)) =
    Models.stake (indexWeight x.state) (unslashedIndices x.state) at parts
  omega

/-! ## Accountable safety across PQ, bounded in advance -/

/-- A run from a state before PQ to a state at PQ or later has a slot step that enters PQ. -/
private theorem Run.split_enterPq {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (before : x.fork < .pq) (late : .pq ≤ y.fork) :
    ∃ (s t : ForkedBeaconState preset) (pre : Run config checks x s)
      (ok : advanceSlotAcross config checks s = .ok t) (post : Run config checks t y),
      run = (pre.snoc (.slot ok)).append post ∧ s.fork < .pq ∧ .pq ≤ t.fork := by
  obtain ⟨m, n, pre, step, post, split, missing, held⟩ :=
    Run.split_at_flip run (fun z => .pq ≤ z.fork) (Nat.not_le_of_lt before) late
  cases step with
  | slot ok => exact ⟨m, n, pre, ok, post, split, Nat.lt_of_not_le missing, held⟩
  | block => exact absurd held missing

open Classical in
/-- A quorum call of a tail from `x` before PQ is bounded in advance in one of two ways.

Both ways use a sum of three terms.

They are three times the a priori drift at `x`, twice its unregistered stake, and `bound`.

That number is the one assumed at the PQ state of the tail.

Either the drift by index of the call is at most that sum.

Or the unslashed active stake at `x` is at most that sum plus a stake.

That stake is the stake at `x` of the indices that a slashing in a block of the tail names.

The call targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`.
-/
private theorem call_indexDrift_le_across {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis config checks g) (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (keys : ¬ LegacyKeyCollision (shared.append tail).legacyKeys)
    (delays : config.WithdrawalDelaysOrdered)
    (backlog : (shared.append tail).ConsolidationBacklogsBounded) {low high bound : Nat}
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (before : x.fork < .pq) (guard : forkGuardAt config x high)
    (kept : tail.RegistrationsKept high) (entry : tail.PqEntryDriftWithin high bound)
    (call : QuorumCall (shared.append tail)) (lower : low ≤ call.target.epoch.toNat)
    (upper : call.target.epoch.toNat ≤ high) :
    indexDriftOn (unslashedIndices x.state) x call.state ≤
        3 * forkDrift (config := config) x high + 2 * unregisteredStake x + bound ∨
      Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        Models.stake (indexWeight x.state)
            ((unslashedIndices x.state).filter (tail.SlashingEvidenceAt ·)) +
          (3 * forkDrift (config := config) x high + 2 * unregisteredStake x + bound) := by
  -- The call is in the tail, so a run from `x` reaches the state it caches.
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced)
    (call_after_reference shared tail parameters low starts call lower)
  have window : (getCurrentEpoch call.before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [(call.cached_frame x).1] at target
    omega
  have rest : Run config checks call.before y := (Run.nil.snoc (.slot call.advanced)).append post
  -- The registry only grows, so the room at the end of the tail holds at the call.
  have roomAt : .glamsterdam ≤ call.before.fork →
      call.before.state.validators.data.size ≤ 2 ^ 40 := fun later =>
    (registryGrows_of_chainSteps rest.chainSteps).trans
      (room (Nat.le_trans later (fork_le_of_chainSteps rest.chainSteps)))
  rw [call.indexDriftOn_state]
  by_cases late : .pq ≤ call.before.fork
  · -- The tail enters PQ before the call, at a slot from `s` to `t`.
    obtain ⟨s, t, first, ok, middle, cut, early, entered⟩ := Run.split_enterPq pre before late
    have member : tail.Contains (.slot ok) := by
      rw [split, cut]
      exact (Run.contains_append _ post _).mpr
        (.inl (.earlier ((Run.contains_append _ middle _).mpr (.inl (.last _ _))) _))
    -- The run to `t` is a prefix of the whole run.
    have whole : shared.append ((((first.snoc (.slot ok)).append middle).snoc
          (.slot call.advanced)).append post) =
        ((shared.append first).snoc (.slot ok)).append
          ((middle.snoc (.slot call.advanced)).append post) :=
      (Run.append_assoc shared _ post).trans
        ((congrArg (fun r => (r.snoc (.slot call.advanced)).append post)
          (Run.append_assoc shared (first.snoc (.slot ok)) middle)).trans
        (Run.append_assoc _ (middle.snoc (.slot call.advanced)) post).symm)
    have keysT : ¬ LegacyKeyCollision ((shared.append first).snoc (.slot ok)).legacyKeys := by
      have all := keys
      rw [split, cut, whole] at all
      exact Run.not_legacyKeyCollision_prefix _ _ all
    have backlogT : ((shared.append first).snoc (.slot ok)).ConsolidationBacklogsBounded := by
      have all := backlog
      rw [split, cut, whole] at all
      exact all.prefix
    have windowT : (getCurrentEpoch t.state).toNat ≤ high + 1 :=
      Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps middle.chainSteps))
        window
    have small := entry ok member early entered windowT
    by_cases guardPq : forkGuardAt config t high
    · obtain ⟨hz, slot, firstDrift, drift⟩ :=
        indexDriftOn_le_of_enterPq shared first genesis parameters caps aligned twoSlots ok early
          entered middle (roomAt (Nat.le_trans (by decide) late)) keysT delays backlogT window
          guard guardPq (Finset.Subset.refl _)
      have exits := upgradeExitStake_le_of_kept (kept ok member early entered windowT hz slot)
      rw [referenceGap_unslashedIndices] at firstDrift drift
      exact .inl (by omega)
    · -- The guard fails at `t`, so the bound at `t` covers the unslashed active stake at `t`.
      refine .inr ?_
      have roomT : t.state.validators.data.size ≤ 2 ^ 40 :=
        (registryGrows_of_chainSteps middle.chainSteps).trans
          (roomAt (Nat.le_trans (by decide) late))
      have floor := stake_unslashedIndices_le_of_enterPq shared first genesis parameters caps
        aligned twoSlots ok early entered roomT windowT guard
        (kept ok member early entered windowT)
      have whole := forkDrift_eq_stake_of_not_guard ((shared.append first).snoc (.slot ok))
        genesis keysT guardPq
      -- Evidence in the branch to `t` is evidence in the tail.
      have lifted : Models.stake (indexWeight x.state)
          ((unslashedIndices x.state).filter ((first.snoc (.slot ok)).SlashingEvidenceAt ·)) ≤
          Models.stake (indexWeight x.state)
            ((unslashedIndices x.state).filter (tail.SlashingEvidenceAt ·)) := by
        refine Models.stake_mono fun i chosen => ?_
        obtain ⟨fresh, u, w, step, inside, evidence⟩ := Finset.mem_filter.mp chosen
        refine Finset.mem_filter.mpr ⟨fresh, u, w, step, ?_, evidence⟩
        rw [split, cut]
        exact (Run.contains_append _ post _).mpr
          (.inl (.earlier ((Run.contains_append _ middle _).mpr (.inl inside)) _))
      omega
  · -- The call is before PQ, so the branch to it does not cross PQ.
    have bounded := indexDriftOn_le_forkDrift shared pre genesis parameters caps aligned twoSlots
      roomAt (.of_lt_pq (Nat.lt_of_not_le late)) (Run.not_legacyKeyCollision_prefix _ _ keys)
      (fun _ => delays) (fun _ => backlog.prefix) window guard (Finset.Subset.refl _)
    rw [referenceGap_unslashedIndices] at bounded
    exact .inl (by omega)

open Classical in
/-- Accountable safety across a split at `x` before PQ, by index, up to an assumed number.

The window of the conflict may cross PQ.

It is fixed at `x` up to a number `bound`, under two named assumptions on each tail.

A later theorem derives the second from numbers read at `x`.

Both read only a slot of the tail that enters PQ by epoch `j.epoch + 1`.

The tail keeps the PQ registrations of the indices of `x` still unslashed and active then.

At its PQ state, the a priori drift is at most `bound`.

The guard at that state is not assumed.

Where it fails, the assumption makes `bound` at least the unslashed active stake there.

Then the unslashed active stake at `x` is at most three times the stake of its accountable indices.

The bound adds twice a sum of three terms.

They are three times the a priori drift at `x`, twice the unregistered stake at `x`, and `bound`.

It says nothing unless less than a quarter of the unslashed active stake at `x` is unregistered.

Before Heze no index is registered, so the bound then says nothing.

When the guard of the window fails at `x`, it says nothing either.

Otherwise SHA-256 collides in a root of the runs, or a root is zero.

Accountable here means attributable, not slashable in protocol.

The votes name one validator only if the checks of signatures and of key registrations are sound.

Those checks are BLS before PQ, STARK from PQ, and the source address of each registration.

This premise is on the checks that the runs applied, not a hypothesis of the statement. -/
theorem accountable_safety_across_pq_crossing_of_entry {g x a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The preset orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry at the end of each run has at most `2^40` keys.
    (roomA : .glamsterdam ≤ a.fork → a.state.validators.data.size ≤ 2 ^ 40)
    (roomB : .glamsterdam ≤ b.fork → b.state.validators.data.size ≤ 2 ^ 40)
    -- Assume that no two keys of either run derive one legacy key at the upgrade to PQ.
    --
    -- Such a pair would be a collision of SHAKE256 at 36 bytes.
    (keysA : ¬ LegacyKeyCollision (shared.append left).legacyKeys)
    (keysB : ¬ LegacyKeyCollision (shared.append right).legacyKeys)
    -- Assume the delay for unregistered validators is at least the least withdrawal delay.
    (delays : config.WithdrawalDelaysOrdered)
    -- Assume that each consolidation backlog of either run before PQ fits that delay.
    (backlogA : (shared.append left).ConsolidationBacklogsBounded)
    (backlogB : (shared.append right).ConsolidationBacklogsBounded)
    (j : Checkpoint)
    -- The split state is before PQ, so the window through epoch `j.epoch + 1` may cross it.
    (before : x.fork < .pq)
    -- Assume that each tail keeps the PQ registrations of `x` still counted when it enters PQ.
    --
    -- This reads only a slot that enters PQ by epoch `j.epoch + 1`.
    (keptA : left.RegistrationsKept j.epoch.toNat)
    (keptB : right.RegistrationsKept j.epoch.toNat)
    -- Assume that at the PQ state of each tail the a priori drift is at most `bound`.
    --
    -- This reads only a PQ state by epoch `j.epoch + 1`.
    {bound : Nat} (entryA : left.PqEntryDriftWithin j.epoch.toNat bound)
    (entryB : right.PqEntryDriftWithin j.epoch.toNat bound)
    -- Each run weighs its active indices above 1.5 increments at epoch calls after epoch 1.
    --
    -- This holds through epoch `j.epoch + 1`.
    (enoughA : EnoughIndexStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughIndexStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    -- An accountable index has matching votes from the left finalized epoch on.
    --
    -- Otherwise a tail slashes it.
    Models.stake (indexWeight x.state) (unslashedIndices x.state) ≤
        3 * Models.stake (indexWeight x.state) ((unslashedIndices x.state).filter
          (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) +
          2 * (3 * forkDrift (config := config) x j.epoch.toNat + 2 * unregisteredStake x +
            bound) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  rcases accountable_safety_across_pq shared left right parameters genesis j enoughA enoughB
      field ordered conflict with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bounded⟩ | hashes
  · refine .inl ?_
    have whole := bounded _ (Finset.Subset.refl _)
    by_cases guard : forkGuardAt config x j.epoch.toNat
    · have starts := conflict_starts shared left right _ j ordered conflict
      have driftOne := call_indexDrift_le_across shared left genesis parameters caps aligned
        twoSlots roomA keysA delays backlogA starts before guard keptA entryA one lowerOne
        upperOne
      have driftTwo := call_indexDrift_le_across shared right genesis parameters caps aligned
        twoSlots roomB keysB delays backlogB starts before guard keptB entryB two lowerTwo
        upperTwo
      -- An unslashed active index of `x` that a tail slashes is accountable.
      have slashedLeft : Models.stake (indexWeight x.state)
          ((unslashedIndices x.state).filter (left.SlashingEvidenceAt ·)) ≤
          Models.stake (indexWeight x.state) ((unslashedIndices x.state).filter
            (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) :=
        Models.stake_mono fun i chosen => by
          obtain ⟨fresh, evidence⟩ := Finset.mem_filter.mp chosen
          exact Finset.mem_filter.mpr ⟨fresh, lt_size_of_mem_recentIndices
            (unslashedIndices_subset_recentIndices _ fresh), .inr (.inl evidence)⟩
      have slashedRight : Models.stake (indexWeight x.state)
          ((unslashedIndices x.state).filter (right.SlashingEvidenceAt ·)) ≤
          Models.stake (indexWeight x.state) ((unslashedIndices x.state).filter
            (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) :=
        Models.stake_mono fun i chosen => by
          obtain ⟨fresh, evidence⟩ := Finset.mem_filter.mp chosen
          exact Finset.mem_filter.mpr ⟨fresh, lt_size_of_mem_recentIndices
            (unslashedIndices_subset_recentIndices _ fresh), .inr (.inr evidence)⟩
      rcases driftOne with driftOne | driftOne <;> rcases driftTwo with driftTwo | driftTwo <;>
        omega
    · -- The a priori drift is then the whole unslashed active stake at `x`.
      have total := forkDrift_eq_stake_of_not_guard shared genesis
        (Run.not_legacyKeyCollision_prefix _ _ keysA) guard
      omega
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
