module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# `Consensus.Proofs.DirectSafety.ActiveSetChange`

How far the active set of a run's last state moves from that of its first state.

The weights are the effective balances of the first state, as in the weak subjectivity margin.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open scoped Classical in
/-- The validators active at the epoch of `x` whose exit epoch there is at most `e`. -/
private noncomputable def exitingBy (x : ForkedBeaconState preset) (e : Epoch) :
    Finset ValidatorIndex :=
  (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset.filter fun i =>
    ∃ v, x.state.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≤ e

/-- A stake at `x` is at most a sum over the registry that bounds each member's balance. -/
private theorem stake_le_registry_sum (x : ForkedBeaconState preset) (S : Finset ValidatorIndex)
    (g : Nat → Nat)
    (le : ∀ i ∈ S, ∀ v, x.state.validators.data[i.toNat]? = some v →
      v.effectiveBalance.toNat ≤ g i.toNat) :
    stake (fun i => balanceAt x.state i.toNat) S ≤
      ∑ n ∈ Finset.range x.state.validators.data.size, g n := by
  classical
  unfold stake
  rw [← Finset.sum_image (f := fun n => balanceAt x.state n)
    (fun _ _ _ _ same => UInt64.toNat_inj.mp same)]
  calc
    -- A position past the registry weighs nothing.
    _ ≤ ∑ n ∈ (S.image UInt64.toNat).filter (· < x.state.validators.data.size),
          balanceAt x.state n :=
      Finset.sum_le_sum_of_ne_zero fun n member nonzero =>
        Finset.mem_filter.mpr ⟨member, Nat.lt_of_not_le fun outside =>
          nonzero (by simp [balanceAt, Array.getElem?_eq_none_iff.mpr outside])⟩
    _ ≤ ∑ n ∈ (S.image UInt64.toNat).filter (· < x.state.validators.data.size), g n :=
      Finset.sum_le_sum fun n member => by
        obtain ⟨inImage, inside⟩ := Finset.mem_filter.mp member
        obtain ⟨i, inS, rfl⟩ := Finset.mem_image.mp inImage
        have found := Array.getElem?_eq_getElem inside
        unfold balanceAt
        rw [found]
        exact le i inS _ found
    _ ≤ _ := Finset.sum_le_sum_of_subset fun n member =>
      Finset.mem_range.mpr (Finset.mem_filter.mp member).2

/-- The validators active at the epoch of `x` with exit epoch at most `e` fit the scheduled exits.

At the epoch of `x` the window reaches the next epoch, and the set is empty. -/
private theorem stake_exitingBy_le (x : ForkedBeaconState preset) (e : Epoch)
    (early : x.fork < .glamsterdam) :
    stake (fun i => balanceAt x.state i.toNat) (exitingBy x e) ≤
      Apriori.scheduledExitStake x (e.toNat - (getCurrentEpoch x.state).toNat - 1) := by
  have within := BeaconState.registryWithinLimit_of_lt early x.state
  let F := fun v : Validator =>
    if isActiveValidator v (getCurrentEpoch x.state) &&
        decide (v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat +
          (e.toNat - (getCurrentEpoch x.state).toNat - 1) + 1) then
      v.effectiveBalance.toNat else 0
  have sum : Apriori.scheduledExitStake x (e.toNat - (getCurrentEpoch x.state).toNat - 1) =
      ∑ n ∈ Finset.range x.state.validators.data.size,
        (x.state.validators.data.toList[n]?.map fun v => (fun v (_ : Nat) => F v) v n).getD 0 := by
    unfold Apriori.scheduledExitStake
    rw [← Array.length_toList, ← funding_sum_zipIdx]
    conv_lhs => rw [← List.zipIdx_map_fst 0 x.state.validators.data.toList, List.map_map]
    rfl
  rw [sum]
  refine stake_le_registry_sum x _ _ fun i member v found => ?_
  obtain ⟨inside, v', found', exit⟩ := Finset.mem_filter.mp member
  rw [found, Option.some.injEq] at found'
  subst found'
  obtain ⟨v'', found'', active⟩ := (mem_getActiveValidatorIndices within).mp
    (List.mem_toFinset.mp inside)
  rw [found, Option.some.injEq] at found''
  subst found''
  have facts := active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at facts
  have after := UInt64.lt_iff_toNat_lt.mp facts.2
  have exitNat := UInt64.le_iff_toNat_le.mp exit
  have window : v.exitEpoch.toNat ≤ (getCurrentEpoch x.state).toNat +
      (e.toNat - (getCurrentEpoch x.state).toNat - 1) + 1 := by
    omega
  simp [Array.getElem?_toList, found, F, active, window]

/-- The bound of the change of the active set, with the exits at `x` as a set. -/
private theorem activeSetChange_le_exitingBy {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`, and it ends before Gloas.
    (tail : Run config checks x y) (early : y.fork < .glamsterdam) {e : Epoch}
    -- The epoch `e` is no earlier than the current epoch of `x`.
    (after : getCurrentEpoch x.state ≤ e)
    -- The epoch `e` is before the far future epoch.
    (notFar : e < FAR_FUTURE_EPOCH) :
    -- The validators active at `y` in epoch `e` but not at `x` in its current epoch count once.
    stake (fun i => balanceAt x.state i.toNat)
        ((getActiveValidatorIndices y.state e).toFinset \
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset) +
      -- Those active at `x` but not at `y` in epoch `e` count twice, all weighed at `x`.
      2 * stake (fun i => balanceAt x.state i.toNat)
        ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset \
          (getActiveValidatorIndices y.state e).toFinset) ≤
      -- That is at most the stake not yet active at `x`, plus twice the exits by `e` set at `x`.
      Apriori.preActiveStake x + 2 * (stake (fun i => balanceAt x.state i.toNat) (exitingBy x e) +
        -- The doubled part also counts the charges of the run at exit epochs up to `e`.
        ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum +
        -- It counts last how far the effective balances at `x` exceed those charges.
        tail.departureDrop (· ≤ e.toNat)) := by
  classical
  have xEarly : x.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have withinX := BeaconState.registryWithinLimit_of_lt xEarly x.state
  have withinY := BeaconState.registryWithinLimit_of_lt early y.state
  have lifecycle := tail.registryLifecycle
  have afterNat := UInt64.le_iff_toNat_le.mp after
  have notFarNat := UInt64.lt_iff_toNat_lt.mp notFar
  -- A validator of `x` keeps an assigned exit epoch and an assigned activation epoch at `y`.
  have kept : ∀ (i : ValidatorIndex) (vx : Validator),
      x.state.validators.data[i.toNat]? = some vx →
      ∃ vy, y.state.validators.data[i.toNat]? = some vy ∧
        (vx.exitEpoch ≠ FAR_FUTURE_EPOCH → vy.exitEpoch = vx.exitEpoch) ∧
        (vx.activationEpoch ≠ FAR_FUTURE_EPOCH → vy.activationEpoch = vx.activationEpoch) :=
    fun i vx found => by
      obtain ⟨vy, foundY, life⟩ := lifecycle.validators i.toNat vx found
      exact ⟨vy, foundY, life.exitEpoch, life.activationEpoch⟩
  -- A validator that joined since `x` is not active at `x`, and its exit epoch there is later.
  have joins : stake (fun i => balanceAt x.state i.toNat)
      ((getActiveValidatorIndices y.state e).toFinset \
        (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset) ≤
      Apriori.preActiveStake x := by
    unfold Apriori.preActiveStake
    rw [funding_sum_zipIdx x.state.validators.data.toList fun v i =>
      if !isActiveValidator v (getCurrentEpoch x.state) &&
          decide (getCurrentEpoch x.state < v.exitEpoch) then
        max (effectiveAt x i)
          (min (actualBalanceAt x i) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
      else 0, Array.length_toList]
    refine stake_le_registry_sum x _ _ fun i member vx foundX => ?_
    obtain ⟨inA, notV⟩ := Finset.mem_sdiff.mp member
    obtain ⟨vy, foundY, activeY⟩ :=
      (mem_getActiveValidatorIndices withinY).mp (List.mem_toFinset.mp inA)
    have inactive : isActiveValidator vx (getCurrentEpoch x.state) = false := by
      cases active : isActiveValidator vx (getCurrentEpoch x.state)
      · rfl
      · exact absurd (List.mem_toFinset.mpr
          ((mem_getActiveValidatorIndices withinX).mpr ⟨vx, foundX, active⟩)) notV
    -- An exit at `x` by its epoch is kept, so the validator could not be active at `e`.
    have pending : getCurrentEpoch x.state < vx.exitEpoch := by
      refine UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le fun exited => ?_)
      have assigned : vx.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
        rw [far] at exited
        omega
      obtain ⟨vy', foundY', exitKept, -⟩ := kept i vx foundX
      rw [foundY] at foundY'
      cases foundY'
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeY
      have := UInt64.lt_iff_toNat_lt.mp activeY.2
      rw [exitKept assigned] at this
      omega
    simp [Array.getElem?_toList, foundX, inactive, pending, effectiveAt]
  -- A validator that left since `x` was already exiting by `e` at `x`, or the run charged it.
  let V₀ := (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset
  let A := (getActiveValidatorIndices y.state e).toFinset
  let Ch := (V₀ \ A).filter fun i => i ∉ exitingBy x e
  have chargedStake : stake (fun i => balanceAt x.state i.toNat) Ch ≤
      ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum +
        tail.departureDrop (· ≤ e.toNat) := by
    refine tail.chargedExitStake_le (· ≤ e.toNat) (balanceAt x.state) Ch
      fun i member => ?_
    obtain ⟨inLeft, notInh⟩ := Finset.mem_filter.mp member
    obtain ⟨inV, notA⟩ := Finset.mem_sdiff.mp inLeft
    obtain ⟨vx, foundX, activeX⟩ :=
      (mem_getActiveValidatorIndices withinX).mp (List.mem_toFinset.mp inV)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeX
    have actX := UInt64.le_iff_toNat_le.mp activeX.1
    have activated : vx.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far] at actX
      omega
    obtain ⟨vy, foundY, -, actKept⟩ := kept i vx foundX
    -- Not active at `e`, with the same activation, so its exit is at most `e`.
    have inactive : isActiveValidator vy e = false := by
      cases active : isActiveValidator vy e
      · rfl
      · exact absurd (List.mem_toFinset.mpr
          ((mem_getActiveValidatorIndices withinY).mpr ⟨vy, foundY, active⟩)) notA
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactive
    have exitY : vy.exitEpoch.toNat ≤ e.toNat := by
      rcases inactive with late | gone
      · exact absurd (by rw [actKept activated]; exact UInt64.le_trans activeX.1 after) late
      · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp gone)
    have assigned : vy.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far] at exitY
      omega
    refine ⟨⟨vy, foundY, assigned, exitY⟩, fun ⟨old, oldFound, exitOld⟩ => notInh ?_⟩
    rw [foundX, Option.some.injEq] at oldFound
    subst oldFound
    exact Finset.mem_filter.mpr ⟨inV, vx, foundX, UInt64.le_iff_toNat_le.mpr exitOld⟩
  have split : V₀ \ A ⊆ exitingBy x e ∪ Ch := fun i member => by
    by_cases inherited : i ∈ exitingBy x e
    · exact Finset.mem_union_left _ inherited
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, inherited⟩)
  have := stake_mono (w := fun i : ValidatorIndex => balanceAt x.state i.toNat) split
  have := stake_union_le (w := fun i : ValidatorIndex => balanceAt x.state i.toNat)
    (exitingBy x e) Ch
  change _ + 2 * stake _ (V₀ \ A) ≤ _
  omega

/-- **Before Gloas, the change of the active set along a run is bounded by four terms.**

These are the pending stake, the exits at `x`, the charges and the drop.

The joins plus twice the leaves since the active set of `x` are weighed at the first state `x`.

They are at most the pending stake plus twice the other three terms, each by the epoch `e`.

When `e` is the epoch of `x`, the exits at `x` count up to the next epoch. -/
theorem _root_.EthLib.Consensus.Run.activeSetChange_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .glamsterdam) {e : Epoch}
    (after : getCurrentEpoch x.state ≤ e)
    -- The epoch is before the far future, where an unassigned exit would count as an exit.
    (notFar : e < FAR_FUTURE_EPOCH) :
    stake (fun i => balanceAt x.state i.toNat)
        ((getActiveValidatorIndices y.state e).toFinset \
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset) +
      2 * stake (fun i => balanceAt x.state i.toNat)
        ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset \
          (getActiveValidatorIndices y.state e).toFinset) ≤
      Apriori.preActiveStake x +
        2 * (Apriori.scheduledExitStake x (e.toNat - (getCurrentEpoch x.state).toNat - 1) +
          ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum +
          tail.departureDrop (· ≤ e.toNat)) := by
  have change := activeSetChange_le_exitingBy tail early after notFar
  have scheduled := stake_exitingBy_le x e
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)
  omega

open scoped Classical in
/-- **Before Gloas, runs from a trusted state `x` give accountable safety with a change term.**

Each justified set between two conflicting finalized ones must be an active set of a run from `x`.

Then two justified checkpoints in that range have slashable validators of both sets, of stake `s`.

The active stake of `x` is at most `3 s` plus twice the bound below, all weighed at `x`.

The bound is the pending stake, plus twice the scheduled exits by `E`, the charges and the drop.

It is informative only when that bound is small beside the active stake of `x`. -/
theorem accountable_safety_of_activeSetRuns {β : Type*} [Preorder β]
    {x : ForkedBeaconState preset} {V : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    {genesis : β} {votes : Set (Vote ValidatorIndex β)} {c₁ c₂ : Models.Ffg.Checkpoint β}
    -- Take two finalized checkpoints whose blocks conflict, weighed at `x`.
    (h₁ : Finalized V (fun i => balanceAt x.state i.toNat) genesis votes c₁)
    (h₂ : Finalized V (fun i => balanceAt x.state i.toNat) genesis votes c₂)
    (hc : Conflicting c₁.block c₂.block) {E : Epoch} (notFar : E < FAR_FUTURE_EPOCH)
    {charges drop : ℕ}
    -- Each justified set between them is an active set of the last state of a run from `x`.
    --
    -- The run ends before Gloas, and the epoch of the set is from that of `x` to `E`.
    --
    -- That epoch is chosen per checkpoint and need not be the epoch of the checkpoint.
    --
    -- The run's charges by that epoch are at most `charges`, and its drop at most `drop`.
    (runs : ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes c →
      ∃ (y : ForkedBeaconState preset) (tail : Run config checks x y) (e : Epoch),
        y.fork < .glamsterdam ∧ getCurrentEpoch x.state ≤ e ∧ e ≤ E ∧
        V c = (getActiveValidatorIndices y.state e).toFinset ∧
        ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum ≤
          charges ∧
        tail.departureDrop (· ≤ e.toNat) ≤ drop) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes l ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes r ∧
      stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset ≤
        3 * stake (fun i => balanceAt x.state i.toNat)
            {v ∈ V l ∩ V r | Models.Ffg.Slashable votes v} +
          2 * (Apriori.preActiveStake x +
            2 * (Apriori.scheduledExitStake x (E.toNat - (getCurrentEpoch x.state).toNat - 1) +
              charges + drop)) := by
  refine accountable_safety_of_change h₁ h₂ hc _ _ fun c low high justified => ?_
  obtain ⟨y, tail, e, early, after, atMost, setEq, chargesLe, dropLe⟩ :=
    runs c low high justified
  rw [setEq]
  have change := activeSetChange_le_exitingBy tail early after
    (UInt64.lt_of_le_of_lt atMost notFar)
  -- Exits at `x` by `e` are exits by `E`.
  have inherited : stake (fun i => balanceAt x.state i.toNat) (exitingBy x e) ≤
      stake (fun i => balanceAt x.state i.toNat) (exitingBy x E) := by
    unfold exitingBy
    exact stake_mono fun i member => by
      obtain ⟨inside, v, found, exit⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨inside, v, found, UInt64.le_trans exit atMost⟩
  have scheduled := stake_exitingBy_le x E
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)
  omega

end EthLib.Consensus.DirectSafety
