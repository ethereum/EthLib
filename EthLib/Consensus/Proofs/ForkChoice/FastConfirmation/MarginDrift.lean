module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# The margin drift bound from a reserve over runs

A member's margin pays for the drift of the window weights from the source's balances.

The drift bound compares the source state with a near receiver's justified state.

A run joins the two states, at most four epochs apart, unless two honest stores collide.

So a reserve over every such run gives the drift bound.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The effective balance at a position, when it holds a validator active in the state's epoch. -/
def activeBalanceAt (state : BeaconState preset fork) (index : ℕ) : ℕ :=
  if isActiveAt state (getCurrentEpoch state) index then balanceAt state index else 0

/-- The active stake that a later state gains over an earlier one, position by position.

A position counts its rise only: a fall elsewhere does not offset it. -/
def activeRise (before after : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range after.validators.data.size,
    (activeBalanceAt after i - activeBalanceAt before i)

/-- The effective balance of a validator unslashed and active in the state's epoch. -/
def unslashedActiveBalanceAt (state : BeaconState preset fork) (v : ValidatorIndex) : ℕ :=
  if v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset then balanceAt state v.toNat
  else 0

/-- An assumption on the runs from a source: a reserve covers their drift over four epochs.

It asks of every state that a run reaches from the source, with an epoch at most four later.

It asks only of a state where no honest validator is slashed.

A run alone could slash them: it can carry any block that the honest keys could sign.

Three times the fall of any honest validators' unslashed active stake counts.

So does the rise of the active stake at each position, and the rise of the proposer score.

Their sum is at most the reserve. -/
def RunDriftReserve (source : BeaconState preset fork) (shift : ℕ) : Prop :=
  ∀ (state : BeaconState preset fork) (score sourceScore : Gwei),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    computeProposerScore config state = .ok score →
    computeProposerScore config source = .ok sourceScore →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    3 * stake (fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v) p +
      activeRise source state + (score.toNat - sourceScore.toNat) ≤ shift

/-- A stake read at the positions of some indices is the sum over their distinct positions. -/
private theorem stake_toNat_eq_sum (g : ℕ → ℕ) (indices : List ValidatorIndex) :
    stake (fun v => g v.toNat) indices.toFinset = ∑ i ∈ indices.toFinset.image (·.toNat), g i := by
  rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
  rfl

/-- The active balance is zero at a position outside the registry. -/
private theorem activeBalanceAt_of_le (state : BeaconState preset fork) {i : ℕ}
    (out : state.validators.data.size ≤ i) : activeBalanceAt state i = 0 := by
  have : state.validators.data[i]? = none := Array.getElem?_eq_none out
  simp [activeBalanceAt, isActiveAt, this]

/-- A rise outside the registry of the later state is zero. -/
private theorem sub_activeBalanceAt_of_le (before after : BeaconState preset fork) {i : ℕ}
    (out : after.validators.data.size ≤ i) :
    activeBalanceAt after i - activeBalanceAt before i = 0 := by
  rw [activeBalanceAt_of_le after out, Nat.zero_sub]

/-- The active stake over a set of positions is at most the earlier one plus the rise. -/
private theorem sum_activeBalanceAt_le (before after : BeaconState preset fork) (S : Finset ℕ) :
    ∑ i ∈ S, activeBalanceAt after i ≤
      ∑ i ∈ S, activeBalanceAt before i + activeRise before after := by
  have step : ∑ i ∈ S, activeBalanceAt after i ≤
      ∑ i ∈ S, activeBalanceAt before i +
        ∑ i ∈ S, (activeBalanceAt after i - activeBalanceAt before i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  refine step.trans (Nat.add_le_add_left ?_ _)
  exact Finset.sum_le_sum_of_ne_zero fun i _ ne => by
    simp only [Finset.mem_range]
    by_contra out
    exact ne (sub_activeBalanceAt_of_le before after (by omega))

namespace Store

variable {store : Store preset}

/-- A range with a whole epoch weighs the active stake over the registry, at least one increment. -/
private theorem weight_of_covered {head : Root} {state : BeaconState preset fork}
    {first finish : Slot} {weight : Gwei}
    (covered : isFullValidatorSetCovered preset first finish = .ok true)
    (weightOk : store.computeCommitteeWeightBetweenSlots config fork head state first finish =
      .ok weight) :
    weight.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (∑ i ∈ Finset.range state.validators.data.size, activeBalanceAt state i) := by
  rw [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots_of_covered covered,
    mapError_ok_iff] at weightOk
  unfold getTotalActiveBalance at weightOk
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp weightOk
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  rw [value, stake_toNat_eq_sum]
  congr 1
  have same : (Finset.range state.validators.data.size).filter
      (fun i => isActiveAt state (getCurrentEpoch state) i = true) =
        indices.toFinset.image (·.toNat) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨inside, active⟩
      obtain ⟨validator, found, isActive⟩ := isActiveAt_eq_true_iff.mp active
      have fits := lt_of_getActiveValidatorIndicesChecked_ok checked found isActive
      have fits' : i.toUInt64.toNat = i := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      exact ⟨i.toUInt64, (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mpr
        ⟨validator, by rw [fits']; exact found, isActive⟩, fits'⟩
    · rintro ⟨v, member, rfl⟩
      obtain ⟨validator, found, isActive⟩ :=
        (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp member
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1,
        isActiveAt_eq_true_iff.mpr ⟨validator, found, isActive⟩⟩
  rw [← same, Finset.sum_filter]
  rfl

/-- A range with committees weighs the active stake over their positions, from any state. -/
private theorem weight_of_partial {head : Root} {state : BeaconState preset fork}
    {first finish : Slot} {weight : Gwei} (empty : ¬ finish < first)
    (whole : ¬ isFullValidatorSetCovered preset first finish = .ok true)
    (weightOk : store.computeCommitteeWeightBetweenSlots config fork head state first finish =
      .ok weight) :
    ∃ participants, store.getCommitteesBetweenSlots config fork head first finish =
        .ok participants ∧
      weight.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (∑ i ∈ participants.toList.toFinset.image (·.toNat), activeBalanceAt state i) := by
  have notGt : ¬first > finish := empty
  simp only [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots, bind_ok_iff, pure,
    Except.pure, Except.ok.injEq] at weightOk
  obtain ⟨⟨_, members⟩, weightOk, rfl⟩ := weightOk
  simp only [EthLib.Consensus.Store.computeCommitteeWeightAndMembers, notGt, ↓reduceIte,
    bind_ok_iff] at weightOk
  obtain ⟨covered, coveredOk, weightOk⟩ := weightOk
  cases covered
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at weightOk
    obtain ⟨found, foundOk, active, activeOk, total, totalOk, final⟩ := weightOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, -⟩ := final
    refine ⟨found, foundOk, ?_⟩
    obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp totalOk
    rw [value, stake_toNat_eq_sum]
    congr 1
    have same : found.toList.toFinset.filter
        (fun v => isActiveAt state (getCurrentEpoch state) v.toNat = true) =
          active.toFinset := by
      ext v
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨member, isActive⟩
        obtain ⟨validator, found', active'⟩ := isActiveAt_eq_true_iff.mp isActive
        refine mem_filterM_ok_of_test activeOk member ?_
        simp [validatorAt, getValidator, Except.mapError, found', active', bind, Except.bind,
          pure, Except.pure]
      · intro member
        refine ⟨mem_of_filterM_ok activeOk member, ?_⟩
        have passes := passes_of_mem_filterM_ok activeOk member
        cases found' : state.validators.data[v.toNat]? with
        | none => simp [validatorAt, getValidator, Except.mapError, found', bind,
            Except.bind] at passes
        | some validator =>
          refine isActiveAt_eq_true_iff.mpr ⟨validator, found', ?_⟩
          simpa [validatorAt, getValidator, Except.mapError, found', bind, Except.bind, pure,
            Except.pure] using passes
    have inj : ∀ a b : ValidatorIndex, a.toNat = b.toNat → a = b := fun a b same =>
      UInt64.toNat_inj.mp same
    rw [Finset.sum_image fun a _ b _ => inj a b, Finset.sum_image fun a _ b _ => inj a b,
      ← same, Finset.sum_filter]
    rfl
  · exact absurd coveredOk whole

/-- A window weighs at most its weight from another source of balances plus the active rise.

Both weights read the same committees, from the head's chain. -/
theorem computeCommitteeWeightBetweenSlots_le_add_activeRise {head : Root}
    {before after : BeaconState preset fork} {first finish : Slot} {weight beforeWeight : Gwei}
    (afterOk : store.computeCommitteeWeightBetweenSlots config fork head after first
        finish = .ok weight)
    (beforeOk : store.computeCommitteeWeightBetweenSlots config fork head before first finish =
      .ok beforeWeight) :
    weight.toNat ≤ beforeWeight.toNat + activeRise before after := by
  by_cases empty : finish < first
  · rw [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots_of_gt empty,
      Except.ok.injEq] at afterOk
    subst afterOk
    simp
  by_cases whole : isFullValidatorSetCovered preset first finish = .ok true
  · rw [weight_of_covered whole afterOk, weight_of_covered whole beforeOk]
    have rise := sum_activeBalanceAt_le before after (Finset.range after.validators.data.size)
    have shrink : ∑ i ∈ Finset.range after.validators.data.size, activeBalanceAt before i ≤
        ∑ i ∈ Finset.range before.validators.data.size, activeBalanceAt before i :=
      Finset.sum_le_sum_of_ne_zero fun i _ ne => by
        simp only [Finset.mem_range]
        by_contra out
        exact ne (activeBalanceAt_of_le before (by omega))
    omega
  obtain ⟨participants, found, afterEq⟩ := weight_of_partial empty whole afterOk
  obtain ⟨participants', found', beforeEq⟩ := weight_of_partial empty whole beforeOk
  obtain rfl : participants' = participants := Except.ok.inj (found'.symm.trans found)
  rw [afterEq, beforeEq]
  have rise := sum_activeBalanceAt_le before after
    (Finset.image (·.toNat) participants'.toList.toFinset)
  omega

end Store

/-- A set's stake falls by at most the fall over any larger set. -/
private theorem stake_le_add_fall (before after : ValidatorIndex → ℕ)
    {s t : Finset ValidatorIndex} (sub : s ⊆ t) :
    stake before s ≤ stake after s + stake (fun v => before v - after v) t :=
  calc stake before s ≤ stake after s + stake (fun v => before v - after v) s := by
        unfold stake
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by omega
    _ ≤ _ := Nat.add_le_add_left (stake_mono sub) _

/-- A reserve over the runs from a call's source gives the drift bound, or two stores collide. -/
theorem Execution.windowMarginDriftNear_of_runDriftReserve {anchor : Store preset}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ}
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) last) {horizon : Epoch}
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call happens after `n` events, by the time `last`.
    (callTime : (e.world n).time ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : ForkedBeaconBlock preset}
    -- The caller's store holds `source` as the state of the checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok ⟨fork, source⟩)
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    {shift : ℕ}
    -- A reserve, with the shift `shift`, covers the drift of the runs from the source.
    (reserve : RunDriftReserve (config := config) (checks := checks) (J := J) source shift) :
    -- The drift bound holds for the windows after the parent, up to `last`.
    WindowMarginDriftNear (e := e) parentRoot parent n last checkpoint source shift ∨
      -- Or two honest stores collide on a root by `last`.
      HonestCollision (e := e) last := by
  by_cases collision : HonestCollision (e := e) last
  · exact .inr collision
  left
  intro w hw k head state score sourceScore current epoch first finish maximum sourceMaximum
    low high upToDate headOk parentHeld descends currentOk epochOk near ordered read firstOk
    finishOk stateOk scoreOk sourceScoreOk maximumOk sourceMaximumOk p q inP inQ
  -- The justified epoch is within the horizon, so before the next fork.
  have justifiedLe := (e.justified_epoch_le_horizon anchored start sound anchorSlot slots bounded
    w hw k high).1
  -- A run joins the source to the receiver's justified state, at most four epochs later.
  obtain ⟨-, -, gap, run⟩ := (e.justifiedRun_of_sourceOnParentChain anchored start anchorSlot
    sound slots positive window nonzero caller hw callTime high sourceOk onChain stateOk read
    ordered epochOk near fun next mem =>
      Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp justifiedLe)
        (forkWindow next mem)).resolve_right collision
  have honest : ∀ v ∈ p ∪ q, v ∈ J := fun v mem =>
    (Finset.mem_union.mp mem).elim (inP v) (inQ v)
  -- No honest validator is slashed there: the justified block's state is counted.
  have clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false := by
    intro v hv
    obtain ⟨base, _, baseHeld, _, kept⟩ :=
      (e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) k w
        hw).checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
    have baseClean := unslashed w hw k base high ⟨_, base, baseHeld, .inl rfl⟩ v hv
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact baseClean
    · exact (slashedFlagAt_processSlots processed v.toNat).trans baseClean
  have reserved := reserve state score sourceScore run gap clean scoreOk sourceScoreOk
    (p ∪ q) honest
  -- The window weighs at most its source weight plus the active rise.
  have windowLe := Store.computeCommitteeWeightBetweenSlots_le_add_activeRise maximumOk
    sourceMaximumOk
  -- Each honest set's unslashed stake falls by at most the fall of the two sets together.
  have fallP := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := p) (t := p ∪ q) Finset.subset_union_left
  have fallQ := stake_le_add_fall (unslashedActiveBalanceAt source)
    (unslashedActiveBalanceAt state) (s := q) (t := p ∪ q) Finset.subset_union_right
  show 2 * stake (unslashedActiveBalanceAt source) p + stake (unslashedActiveBalanceAt source) q +
      maximum.toNat + score.toNat ≤
    2 * stake (unslashedActiveBalanceAt state) p + stake (unslashedActiveBalanceAt state) q +
      sourceMaximum.toNat + sourceScore.toNat + shift
  omega

/-- An assumption on the runs from a source: honest validators lose at most `fall` of stake.

It asks of the same states as the drift reserve, for any set of honest validators.

Each validator's fall of its unslashed active balance counts alone.

A rise elsewhere does not offset it. -/
def RunFallWithin (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    stake (fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v) p ≤ fall

/-- An assumption on the runs from a source: the active stake rises by at most `rise`.

It asks of the same states as the drift reserve, position by position. -/
def RunRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    activeRise source state ≤ rise

/-- The rise of the proposer score that a rise of the active stake allows.

The score is a percent of the unslashed active stake over the slots of an epoch, rounded down twice.

That stake counts at least one increment.

So each rounding adds at most one. -/
def scoreRiseBound (preset : Preset) (config : Config) (rise : ℕ) : ℕ :=
  (rise / preset.SLOTS_PER_EPOCH.toNat + 1) * config.PROPOSER_SCORE_BOOST.toNat / 100 + 1

/-- The unslashed active stake of a state, read as the proposer score reads it. -/
private abbrev unslashedStake (state : BeaconState preset fork) : ℕ :=
  stake (fun v => balanceAt state v.toNat) ((unslashedActiveBalances state).map (·.1)).toFinset

/-- The unslashed active stake rises by at most the active rise.

A validator unslashed in the later state was unslashed in the earlier one, if it was active. -/
private theorem unslashedStake_le_add_activeRise {before after : BeaconState preset fork}
    (indexableBefore : before.RegistryIndexable) (indexableAfter : after.RegistryIndexable)
    (kept : SlashedPersistence before after) :
    unslashedStake after ≤ unslashedStake before + activeRise before after := by
  set U := ((unslashedActiveBalances after).map (·.1)).toFinset
  -- Each validator of the later set weighs its earlier unslashed balance plus its rise.
  have pointwise : ∀ v ∈ U, balanceAt after v.toNat ≤ unslashedActiveBalanceAt before v +
      (activeBalanceAt after v.toNat - activeBalanceAt before v.toNat) := by
    intro v member
    obtain ⟨w, found, active, clean⟩ :=
      (mem_unslashedActiveBalances_iff indexableAfter).mp (List.mem_toFinset.mp member)
    have now : activeBalanceAt after v.toNat = balanceAt after v.toNat := by
      simp [activeBalanceAt, isActiveAt, found, active]
    by_cases earlier : v ∈ ((unslashedActiveBalances before).map (·.1)).toFinset
    · obtain ⟨a, foundA, activeA, -⟩ :=
        (mem_unslashedActiveBalances_iff indexableBefore).mp (List.mem_toFinset.mp earlier)
      have was : activeBalanceAt before v.toNat = balanceAt before v.toNat := by
        simp [activeBalanceAt, isActiveAt, foundA, activeA]
      simp only [unslashedActiveBalanceAt, earlier, ↓reduceIte]
      omega
    · -- A validator active before was slashed there, so it is slashed after: it is not here.
      have none : activeBalanceAt before v.toNat = 0 := by
        cases foundA : before.validators.data[v.toNat]? with
        | none => simp [activeBalanceAt, isActiveAt, foundA]
        | some a =>
          cases activeA : isActiveValidator a (getCurrentEpoch before)
          · simp [activeBalanceAt, isActiveAt, foundA, activeA]
          · cases slashedA : a.slashed
            · exact absurd (List.mem_toFinset.mpr
                (mem_unslashedActiveBalances_of_found foundA activeA slashedA)) earlier
            · obtain ⟨w', found', marked⟩ := kept _ a foundA slashedA
              rw [found] at found'
              cases found'
              simp [clean] at marked
      simp only [unslashedActiveBalanceAt, earlier, ↓reduceIte]
      omega
  have split : unslashedStake after ≤ stake (unslashedActiveBalanceAt before) U +
      stake (fun v => activeBalanceAt after v.toNat - activeBalanceAt before v.toNat) U := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The earlier balances count only validators of the earlier set.
  have kept' : stake (unslashedActiveBalanceAt before) U ≤ unslashedStake before := by
    refine le_of_le_of_eq (Finset.sum_le_sum_of_ne_zero fun v _ ne => ?_)
      (Finset.sum_congr rfl fun v member => ?_)
    · by_contra out
      exact ne (by simp only [unslashedActiveBalanceAt, out, ↓reduceIte])
    · simp only [unslashedActiveBalanceAt, member, ↓reduceIte]
  -- The rises sit at distinct positions of the later registry.
  have rises : stake (fun v => activeBalanceAt after v.toNat - activeBalanceAt before v.toNat) U ≤
      activeRise before after := by
    rw [stake_toNat_eq_sum (fun i => activeBalanceAt after i - activeBalanceAt before i)]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨v, inU, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨w, found, -, -⟩ :=
      (mem_unslashedActiveBalances_iff indexableAfter).mp (List.mem_toFinset.mp inU)
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
  omega

/-- The proposer score rises by at most the bound that the unslashed stake's rise allows. -/
private theorem score_sub_le {before after : BeaconState preset fork} {score sourceScore : Gwei}
    {rise : ℕ} (scoreOk : computeProposerScore config after = .ok score)
    (sourceScoreOk : computeProposerScore config before = .ok sourceScore)
    (stakeLe : unslashedStake after ≤ unslashedStake before + rise) :
    score.toNat - sourceScore.toNat ≤ scoreRiseBound preset config rise := by
  unfold computeProposerScore calculateCommitteeFraction at scoreOk sourceScoreOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, mapError_ok_iff] at scoreOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, mapError_ok_iff] at sourceScoreOk
  obtain ⟨total, totalOk, weight, weightOk, product, productOk, rfl⟩ := scoreOk
  obtain ⟨total', totalOk', weight', weightOk', product', productOk', rfl⟩ := sourceScoreOk
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  obtain ⟨-, -, totalEq'⟩ := getTotalBalance_ok_iff_stake.mp totalOk'
  obtain ⟨slotsNe, weightEq⟩ := divChecked_ok_iff.mp weightOk
  obtain ⟨-, weightEq'⟩ := divChecked_ok_iff.mp weightOk'
  obtain ⟨-, productEq⟩ := mulChecked_ok_iff.mp productOk
  obtain ⟨-, productEq'⟩ := mulChecked_ok_iff.mp productOk'
  unfold scoreRiseBound
  rw [UInt64.toNat_div, UInt64.toNat_div, productEq, productEq', weightEq, weightEq']
  change _ / 100 - _ / 100 ≤ _
  set slots := preset.SLOTS_PER_EPOCH.toNat
  set boost := config.PROPOSER_SCORE_BOOST.toNat
  have slotsPos : 0 < slots := Nat.pos_of_ne_zero fun zero => slotsNe (UInt64.toNat_inj.mp zero)
  -- The total rises by at most the stake's rise, and its quotient by one more than the rise's.
  have totalLe : total.toNat ≤ total'.toNat + rise := by
    rw [totalEq, totalEq']
    exact max_le (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      (stakeLe.trans (Nat.add_le_add_right (le_max_right _ _) _))
  have quotientLe : total.toNat / slots ≤ total'.toNat / slots + (rise / slots + 1) := by
    refine (Nat.div_le_div_right totalLe).trans ?_
    rw [Nat.add_div slotsPos]
    split <;> omega
  have productLe : total.toNat / slots * boost ≤
      total'.toNat / slots * boost + (rise / slots + 1) * boost := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ quotientLe
  omega

/-- Separate bounds on the honest fall and the active rise give the drift reserve. -/
theorem runDriftReserve_of_within {source : BeaconState preset fork} {fall rise : ℕ}
    -- Each position of each registry that the runs reach within four epochs fits a 64-bit index.
    (indexable : ∀ state : BeaconState preset fork,
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
      state.RegistryIndexable)
    -- Within four epochs, the honest validators lose at most `fall` of unslashed active stake.
    (falls : RunFallWithin (config := config) (checks := checks) (J := J) source fall)
    -- Within four epochs, the active stake rises by at most `rise`.
    (rises : RunRiseWithin (config := config) (checks := checks) (J := J) source rise) :
    -- The drift reserve is three falls, the rise and the rise of the proposer score it allows.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * fall + rise + scoreRiseBound preset config rise) := by
  intro state score sourceScore run gap clean scoreOk sourceScoreOk p honest
  have fallLe := falls state run gap clean p honest
  have riseLe := rises state run gap clean
  have stakeLe := unslashedStake_le_add_activeRise
    (indexable source ⟨.nil⟩ (Nat.le_add_right _ _)) (indexable state run gap)
    run.some.slashedPersistence
  have scoreLe := score_sub_le scoreOk sourceScoreOk (stakeLe.trans (Nat.add_le_add_left riseLe _))
  omega

/-! ## Activity is fixed within the seed lookahead

A run's activations and exits land after the source's epoch plus `MAX_SEED_LOOKAHEAD`.

With a lookahead of at least four, the source fixes who is active in each state the reserve reads.

What remains is the change of the effective balances of the validators active at both ends. -/

/-- Stake of the source whose activation is scheduled within `epochs` epochs after it. -/
def activationReserveWithin (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  ∑ i ∈ Finset.range source.validators.data.size with
      (source.validators.data[i]?).any fun v =>
        decide ((getCurrentEpoch source).toNat < v.activationEpoch.toNat) &&
          decide (v.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs),
    balanceAt source i

/-- An assumption on the runs from a source: honest validators active later lose at most `fall`.

It asks of the same states as the drift reserve, for any set of honest validators.

Each counts the fall of its effective balance from its unslashed active balance at the source.

A validator inactive in the later state counts nothing here.

Nor does one not unslashed and active at the source: its activation is charged elsewhere. -/
def RunBalanceFallWithin (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    stake (fun v => if isActiveAt state (getCurrentEpoch state) v.toNat then
      unslashedActiveBalanceAt source v - balanceAt state v.toNat else 0) p ≤ fall

/-- An assumption on the runs from a source: unslashed active positions rise by at most `rise`.

It asks of the same states as the drift reserve.

Each position active and unslashed in the later state counts the rise of its effective balance.

The rise is over the effective balance at the source, active or not.

A position absent from the source rises from zero. -/
def RunBalanceRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ Finset.range state.validators.data.size,
      (if (state.validators.data[i]?).any (!·.slashed) then
        activeBalanceAt state i - balanceAt source i else 0) ≤ rise

/-- An assumption on the runs from a source: slashed active positions rise by at most `rise`.

It asks of the same states as the drift reserve.

Each position active and slashed in the later state counts the rise of its effective balance.

It may be slashed at the source already; honest validators are unslashed in the later state.

The rise is over the effective balance at the source, as in the unslashed rise.

The window weights count these positions, but the unslashed stake does not. -/
def RunSlashedRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ Finset.range state.validators.data.size,
      (if (state.validators.data[i]?).any (·.slashed) then
        activeBalanceAt state i - balanceAt source i else 0) ≤ rise

/-- A run from the source keeps its activity in each epoch up to four after it. -/
private theorem activeKept_four {source state : BeaconState preset fork}
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4) :
    getCurrentEpoch source ≤ getCurrentEpoch state ∧
      ∀ position, isActiveAt state (getCurrentEpoch state) position =
        isActiveAt source (getCurrentEpoch state) position := by
  have steps := run.some.chainSteps
  refine ⟨currentEpoch_le_of_chainSteps steps, fun position => ?_⟩
  refine activeKept_of_chainSteps steps (Nat.lt_or_ge _ _) _ ?_ position
  show getCurrentEpoch state ≤ activityFixedEpoch source
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := (getCurrentEpoch state).toNat_lt
  omega

/-- A seed lookahead of at least four bounds the honest fall by exits plus the effective fall.

Each position of the source's registry must fit a 64-bit index. -/
theorem runFallWithin_of_balanceFall {source : BeaconState preset fork} {fall : ℕ}
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (indexable : source.RegistryIndexable)
    (falls : RunBalanceFallWithin (config := config) (checks := checks) (J := J) source fall) :
    RunFallWithin (config := config) (checks := checks) (J := J) source
      (exitReserveWithin source 4 + fall) := by
  intro state run gap clean p honest
  obtain ⟨later, kept⟩ := activeKept_four lookahead run gap
  set exiting := {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
    validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 4}
  set exit := fun v : ValidatorIndex => if v ∈ exiting then balanceAt source v.toNat else 0
    with exitEq
  set stay := fun v : ValidatorIndex => if isActiveAt state (getCurrentEpoch state) v.toNat then
    unslashedActiveBalanceAt source v - balanceAt state v.toNat else 0 with stayEq
  have stays : stake stay p ≤ fall := falls state run gap clean p honest
  -- Each honest validator falls by its scheduled exit or by its effective fall.
  have pointwise : ∀ v ∈ p,
      unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v ≤ exit v + stay v := by
    intro v member
    by_cases counted : v ∈ ((unslashedActiveBalances source).map (·.1)).toFinset
    swap
    · simp [unslashedActiveBalanceAt, counted]
    obtain ⟨a, found, active, -⟩ :=
      (mem_unslashedActiveBalances_iff indexable).mp (List.mem_toFinset.mp counted)
    cases now : isActiveAt state (getCurrentEpoch state) v.toNat
    · -- Inactive later: the source already scheduled its exit within four epochs.
      have gone := (kept v.toNat).symm.trans now
      have inside : v ∈ exiting := by
        rw [Finset.mem_filter]
        refine ⟨List.mem_toFinset.mpr (mem_getActiveValidatorIndices_of_isActiveAt
          (isActiveAt_eq_true_iff.mpr ⟨a, found, active⟩)), ?_⟩
        simp only [isActiveAt, found, Option.map_some, Option.getD_some] at gone
        simp only [found, Option.any_some, decide_eq_true_eq]
        simp only [isActiveValidator, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq,
          decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active gone
        rw [UInt64.le_iff_toNat_le] at later
        omega
      simp only [exitEq, inside, ↓reduceIte, unslashedActiveBalanceAt, counted]
      omega
    · -- Active and unslashed later: it counts its effective balance there.
      obtain ⟨w, foundW, activeW⟩ := isActiveAt_eq_true_iff.mp now
      have cleanW : w.slashed = false := by
        simpa [slashedFlagAt, foundW] using clean v (honest v member)
      have still : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset :=
        List.mem_toFinset.mpr (mem_unslashedActiveBalances_of_found foundW activeW cleanW)
      simp only [stayEq, now, ↓reduceIte, unslashedActiveBalanceAt, still]
      omega
  have split : stake (fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v)
      p ≤ stake exit p + stake stay p := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The scheduled exits count each exiting validator once.
  have exits : stake exit p ≤ exitReserveWithin source 4 := by
    unfold exitReserveWithin stake
    refine le_of_le_of_eq (Finset.sum_le_sum_of_ne_zero fun v _ ne => ?_)
      (Finset.sum_congr rfl fun v member => ?_)
    · by_contra out
      exact ne (by rw [exitEq]; exact ite_eq_right out)
    · rw [exitEq]
      exact ite_eq_left member
  omega

/-- The rise of a position over the source splits by its slashed flag in the later state. -/
private theorem rise_le_split (source state : BeaconState preset fork) (i : ℕ) :
    activeBalanceAt state i - balanceAt source i ≤
      (if (state.validators.data[i]?).any (!·.slashed) then
        activeBalanceAt state i - balanceAt source i else 0) +
      (if (state.validators.data[i]?).any (·.slashed) then
        activeBalanceAt state i - balanceAt source i else 0) := by
  cases found : state.validators.data[i]? with
  | none => simp [activeBalanceAt, isActiveAt, found]
  | some v => cases flag : v.slashed <;> simp [flag]

/-- A seed lookahead of at least four bounds the active rise by joins plus the effective rises.

The effective rises are those of the positions unslashed and slashed in the later state. -/
theorem runRiseWithin_of_balanceRise {source : BeaconState preset fork} {rise slashedRise : ℕ}
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (rises : RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source rise)
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    RunRiseWithin (config := config) (checks := checks) (J := J) source
      (activationReserveWithin source 4 + (rise + slashedRise)) := by
  intro state run gap clean
  obtain ⟨later, kept⟩ := activeKept_four lookahead run gap
  set joining := fun i => if (source.validators.data[i]?).any (fun v =>
      decide ((getCurrentEpoch source).toNat < v.activationEpoch.toNat) &&
        decide (v.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat + 4)) then
      balanceAt source i else 0 with joiningEq
  -- Each active position rises by its effective rise, plus its balance if it joins in between.
  have pointwise : ∀ i ∈ Finset.range state.validators.data.size,
      activeBalanceAt state i - activeBalanceAt source i ≤
        joining i + (activeBalanceAt state i - balanceAt source i) := by
    intro i _
    cases now : isActiveAt state (getCurrentEpoch state) i
    · simp [activeBalanceAt, now]
    have was := (kept i).symm.trans now
    obtain ⟨a, found, activeLater⟩ := isActiveAt_eq_true_iff.mp was
    cases before : isActiveAt source (getCurrentEpoch source) i
    · -- Inactive at the source's epoch and active later: its activation is in between.
      obtain ⟨a', found', inactive⟩ : ∃ a', source.validators.data[i]? = some a' ∧
          isActiveValidator a' (getCurrentEpoch source) = false := by
        simpa [isActiveAt, found] using before
      rw [found] at found'
      cases found'
      have joins : joining i = balanceAt source i := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
          UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at activeLater
        simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at inactive
        rw [UInt64.le_iff_toNat_le] at later
        have : (getCurrentEpoch source).toNat < a.activationEpoch.toNat ∧
            a.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat + 4 := by omega
        simp [joiningEq, found, this.1, this.2]
      simp only [activeBalanceAt, before]
      omega
    · simp only [activeBalanceAt, before, ↓reduceIte]
      omega
  have split : activeRise source state ≤
      ∑ i ∈ Finset.range state.validators.data.size, joining i +
        ∑ i ∈ Finset.range state.validators.data.size,
          (activeBalanceAt state i - balanceAt source i) := by
    unfold activeRise
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The joining positions are positions of the source's registry.
  have joins : ∑ i ∈ Finset.range state.validators.data.size, joining i ≤
      activationReserveWithin source 4 := by
    unfold activationReserveWithin
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum_of_ne_zero fun i _ ne => ?_
    simp only [Finset.mem_range]
    by_contra out
    exact ne (by simp [joiningEq, Array.getElem?_eq_none (Nat.le_of_not_lt out)])
  -- The effective rise of each position is its unslashed part plus its slashed part.
  have parts : ∑ i ∈ Finset.range state.validators.data.size,
      (activeBalanceAt state i - balanceAt source i) ≤ rise + slashedRise := by
    refine (Finset.sum_le_sum fun i _ => rise_le_split source state i).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (rises state run gap clean) (slashedRises state run gap clean)
  omega

/-- With a seed lookahead of at least four, bounds on the effective balances give the reserve. -/
theorem runDriftReserve_of_balances {source : BeaconState preset fork}
    -- The bounds on the fall, on the unslashed rise and on the slashed rise.
    {fall rise slashedRise : ℕ}
    -- The seed lookahead is at least four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Each position of each registry that the runs reach within four epochs fits a 64-bit index.
    (indexable : ∀ state : BeaconState preset fork,
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
      state.RegistryIndexable)
    -- Within four epochs, the honest validators active later lose at most `fall`.
    (falls : RunBalanceFallWithin (config := config) (checks := checks) (J := J) source fall)
    -- Within four epochs, the positions unslashed later rise by at most `rise`.
    (rises : RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source rise)
    -- Within four epochs, the positions slashed later rise by at most `slashedRise`.
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    -- The runs keep a drift reserve made of three parts.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      -- Three times the sum of the source's active stake due to exit in four epochs and the fall.
      (3 * (exitReserveWithin source 4 + fall) +
        -- The stake of the source's activations due within four epochs, plus both rises.
        (activationReserveWithin source 4 + (rise + slashedRise)) +
        -- The rise of the proposer score that this rise allows.
        scoreRiseBound preset config (activationReserveWithin source 4 + (rise + slashedRise))) :=
  runDriftReserve_of_within indexable
    (runFallWithin_of_balanceFall lookahead (indexable source ⟨.nil⟩ (Nat.le_add_right _ _)) falls)
    (runRiseWithin_of_balanceRise lookahead rises slashedRises)

end EthLib.Consensus.Models.Network
