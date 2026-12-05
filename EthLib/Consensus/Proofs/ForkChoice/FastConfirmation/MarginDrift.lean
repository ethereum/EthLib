module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.Transition.SlashedFlags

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

variable {store : Store preset fork}

/-- A range with a whole epoch weighs the active stake over the registry, at least one increment. -/
private theorem weight_of_covered {head : Root} {state : BeaconState preset fork}
    {first finish : Slot} {weight : Gwei}
    (covered : isFullValidatorSetCovered preset first finish = .ok true)
    (weightOk : store.computeCommitteeWeightBetweenSlots head state first finish = .ok weight) :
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
    (weightOk : store.computeCommitteeWeightBetweenSlots head state first finish = .ok weight) :
    ∃ participants, store.getCommitteesBetweenSlots head first finish = .ok participants ∧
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
    (afterOk : store.computeCommitteeWeightBetweenSlots head after first finish = .ok weight)
    (beforeOk : store.computeCommitteeWeightBetweenSlots head before first finish =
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

/-- A reserve over the runs from a call's source gives the drift bound, or two stores collide.

The horizon bounds every honest store's epoch through the deadline, and precedes the next fork. -/
theorem Execution.windowMarginDriftNear_of_runDriftReserve {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    (unslashed : HonestCountedStatesUnslashed (e := e) last) {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    {shift : ℕ}
    (reserve : RunDriftReserve (config := config) (checks := checks) (J := J) source shift) :
    WindowMarginDriftNear (e := e) parentRoot parent n last checkpoint source shift ∨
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
      (e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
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

end EthLib.Consensus.Models.Network
