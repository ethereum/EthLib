module

public import EthLib.Consensus.Proofs.Models.Ffg.AccountableSafety
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Containers.State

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
/-- The stake of the validators of a state's registry that are not active at its epoch.

Each one's exit epoch is after that epoch, so it can still become active.

The stake is the state's effective balance. -/
noncomputable def pendingStake {fork : Base.Fork} (state : BeaconState preset fork) : ℕ :=
  stake (fun i : ValidatorIndex => balanceAt state i.toNat)
    (((Finset.range state.validators.data.size).image Nat.toUInt64).filter fun i =>
      ∃ v, state.validators.data[i.toNat]? = some v ∧
        isActiveValidator v (getCurrentEpoch state) = false ∧ getCurrentEpoch state < v.exitEpoch)

open scoped Classical in
/-- The stake of the validators active at a state's epoch whose exit epoch there is at most `e`.

The stake is the state's effective balance. -/
noncomputable def inheritedExitStake {fork : Base.Fork} (state : BeaconState preset fork)
    (e : Epoch) : ℕ :=
  stake (fun i : ValidatorIndex => balanceAt state i.toNat)
    ((getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.filter fun i =>
      ∃ v, state.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≤ e)

/-- For each charge with exit epoch at most `e`, how far the balance at `x` exceeds the charge.

The charge is the effective balance before the step that assigns the exit.

So this counts a fall from the run's first state `x` to that step.

`Run.departureRise` compares the charge with the end of the run instead. -/
def _root_.EthLib.Consensus.Run.departureDrop {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (e : Nat) : Nat :=
  ((tail.departureCharges.filter fun c => c.epoch ≤ e).map fun c =>
    balanceAt x.state c.index - c.amount).sum

/-- **Before Gloas, the active set at `e` of a run's last state moves little from its first.**

Its joins plus twice its leaves since the active set of `x` are weighed at the first state `x`.

They are at most `pendingStake x` plus twice the exits at `x` by `e`, the charges and the drop. -/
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
      pendingStake x.state + 2 * (inheritedExitStake x.state e +
        ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum +
        tail.departureDrop e.toNat) := by
  classical
  have xEarly : x.fork < .glamsterdam :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  have withinX := BeaconState.registryWithinLimit_of_lt xEarly x.state
  have withinY := BeaconState.registryWithinLimit_of_lt early y.state
  have lifecycle := tail.registryLifecycle
  have afterNat := UInt64.le_iff_toNat_le.mp after
  have notFarNat := UInt64.lt_iff_toNat_lt.mp notFar
  -- A validator active at the epoch of `x` keeps its activation epoch, and falls on `y` at `e`.
  have kept : ∀ (i : ValidatorIndex) (vx : Validator),
      x.state.validators.data[i.toNat]? = some vx →
      ∃ vy, y.state.validators.data[i.toNat]? = some vy ∧
        (vx.exitEpoch ≠ FAR_FUTURE_EPOCH → vy.exitEpoch = vx.exitEpoch) ∧
        (vx.activationEpoch ≠ FAR_FUTURE_EPOCH → vy.activationEpoch = vx.activationEpoch) :=
    fun i vx found => by
      obtain ⟨vy, foundY, life⟩ := lifecycle.validators i.toNat vx found
      exact ⟨vy, foundY, life.exitEpoch, life.activationEpoch⟩
  -- A validator that joined since `x` and weighs anything at `x` is pending there.
  have joins : stake (fun i => balanceAt x.state i.toNat)
      ((getActiveValidatorIndices y.state e).toFinset \
        (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset) ≤
      pendingStake x.state := by
    unfold pendingStake stake
    refine Finset.sum_le_sum_of_ne_zero fun i member nonzero => ?_
    obtain ⟨inA, notV⟩ := Finset.mem_sdiff.mp member
    obtain ⟨vy, foundY, activeY⟩ :=
      (mem_getActiveValidatorIndices withinY).mp (List.mem_toFinset.mp inA)
    cases foundX : x.state.validators.data[i.toNat]? with
    | none => exact absurd (by simp [balanceAt, foundX]) nonzero
    | some vx =>
      have inside := (Array.getElem?_eq_some_iff.mp foundX).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i.toNat, Finset.mem_range.mpr inside, by simp⟩, vx, foundX, ?_, ?_⟩
      · cases active : isActiveValidator vx (getCurrentEpoch x.state)
        · rfl
        · exact absurd (List.mem_toFinset.mpr
            ((mem_getActiveValidatorIndices withinX).mpr ⟨vx, foundX, active⟩)) notV
      · -- An exit at `x` by its epoch is kept, so the validator could not be active at `e`.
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
  -- A validator that left since `x` was already exiting by `e` at `x`, or the run charged it.
  let V₀ := (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset
  let A := (getActiveValidatorIndices y.state e).toFinset
  let charged := tail.departureCharges.filter fun c => c.epoch ≤ e.toNat
  let Inh := V₀.filter fun i =>
    ∃ v, x.state.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≤ e
  let Ch := (V₀ \ A).filter fun i => i ∉ Inh
  have chargedOf : ∀ i ∈ Ch, i.toNat ∈ charged.map (·.index) := by
    intro i member
    obtain ⟨inLeft, notInh⟩ := Finset.mem_filter.mp member
    obtain ⟨inV, notA⟩ := Finset.mem_sdiff.mp inLeft
    obtain ⟨vx, foundX, activeX⟩ :=
      (mem_getActiveValidatorIndices withinX).mp (List.mem_toFinset.mp inV)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeX
    have actX := UInt64.le_iff_toNat_le.mp activeX.1
    have exitX := UInt64.lt_iff_toNat_lt.mp activeX.2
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
    rcases tail.departure_origin_of_lt_glamsterdam early i.toNat vy foundY assigned with
      ⟨old, oldFound, same⟩ | ⟨charge, present, index, epoch⟩
    · rw [foundX, Option.some.injEq] at oldFound
      subst oldFound
      exact absurd (Finset.mem_filter.mpr ⟨inV, vx, foundX,
        UInt64.le_iff_toNat_le.mpr (same ▸ exitY)⟩) notInh
    · exact List.mem_map.mpr ⟨charge, List.mem_filter.mpr ⟨present, by
        simp only [decide_eq_true_eq]
        omega⟩, index⟩
  have unique : (charged.map (·.index)).Nodup :=
    (departureCharges_run_indices tail).sublist (List.filter_sublist.map _)
  -- The charged stake at `x` is at most the charges plus how far `x` exceeds them.
  have chargedStake : stake (fun i => balanceAt x.state i.toNat) Ch ≤
      (charged.map (·.amount)).sum + tail.departureDrop e.toNat := by
    unfold stake
    rw [← Finset.sum_image (f := fun n => balanceAt x.state n) (g := UInt64.toNat)
      (fun _ _ _ _ same => UInt64.toNat_inj.mp same)]
    calc
      _ ≤ ∑ n ∈ (charged.map (·.index)).toFinset, balanceAt x.state n :=
        Finset.sum_le_sum_of_subset (fun n member => by
          obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
          exact List.mem_toFinset.mpr (chargedOf i inside))
      _ = (charged.map fun c => balanceAt x.state c.index).sum := by
        rw [List.sum_toFinset _ unique, List.map_map]
        rfl
      _ ≤ _ := by
        unfold Run.departureDrop
        change _ ≤ (charged.map (·.amount)).sum +
          (charged.map fun c => balanceAt x.state c.index - c.amount).sum
        rw [← List.sum_map_add]
        exact List.sum_le_sum fun c _ => by omega
  have union : ∀ P Q : Finset ValidatorIndex,
      stake (fun i => balanceAt x.state i.toNat) (P ∪ Q) ≤
        stake (fun i => balanceAt x.state i.toNat) P +
          stake (fun i => balanceAt x.state i.toNat) Q := by
    intro P Q
    unfold stake
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  have leaves : stake (fun i => balanceAt x.state i.toNat) (V₀ \ A) ≤
      inheritedExitStake x.state e + (charged.map (·.amount)).sum +
        tail.departureDrop e.toNat := by
    have split : V₀ \ A ⊆ Inh ∪ Ch := fun i member => by
      by_cases inherited : i ∈ Inh
      · exact Finset.mem_union_left _ inherited
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, inherited⟩)
    have inhLe : stake (fun i => balanceAt x.state i.toNat) Inh ≤ inheritedExitStake x.state e := by
      unfold inheritedExitStake
      exact stake_mono (fun i member => by
        obtain ⟨inside, found⟩ := Finset.mem_filter.mp member
        exact Finset.mem_filter.mpr ⟨inside, found⟩)
    have := stake_mono (w := fun i : ValidatorIndex => balanceAt x.state i.toNat) split
    have := union Inh Ch
    omega
  have leaves' : stake (fun i => balanceAt x.state i.toNat)
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset \
        (getActiveValidatorIndices y.state e).toFinset) ≤
      inheritedExitStake x.state e +
        ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum +
        tail.departureDrop e.toNat := leaves
  omega

open scoped Classical in
/-- **Before Gloas, active sets of runs from a trusted state `x` keep a slashable fraction.**

Each justified set between two conflicting finalized ones must be an active set of a run from `x`.

Then two justified checkpoints in that range have slashable validators of both sets. -/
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
    -- The run's charges by that epoch are at most `charges`, and its drop at most `drop`.
    (runs : ∀ c : Models.Ffg.Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes c →
      ∃ (y : ForkedBeaconState preset) (tail : Run config checks x y) (e : Epoch),
        y.fork < .glamsterdam ∧ getCurrentEpoch x.state ≤ e ∧ e ≤ E ∧
        V c = (getActiveValidatorIndices y.state e).toFinset ∧
        ((tail.departureCharges.filter fun c => c.epoch ≤ e.toNat).map (·.amount)).sum ≤
          charges ∧
        tail.departureDrop e.toNat ≤ drop) :
    ∃ l r : Models.Ffg.Checkpoint β,
      min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes l ∧
      Justified V (fun i => balanceAt x.state i.toNat) genesis votes r ∧
      stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset ≤
        3 * stake (fun i => balanceAt x.state i.toNat) {v ∈ V l ∩ V r | Slashable votes v} +
          2 * (pendingStake x.state +
            2 * (inheritedExitStake x.state E + charges + drop)) := by
  refine accountable_safety_of_change h₁ h₂ hc _ _ fun c low high justified => ?_
  obtain ⟨y, tail, e, early, after, atMost, setEq, chargesLe, dropLe⟩ :=
    runs c low high justified
  rw [setEq]
  have change := tail.activeSetChange_le early after (UInt64.lt_of_le_of_lt atMost notFar)
  -- Exits at `x` by `e` are exits by `E`.
  have inherited : inheritedExitStake x.state e ≤ inheritedExitStake x.state E := by
    unfold inheritedExitStake
    exact stake_mono fun i member => by
      obtain ⟨inside, v, found, exit⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨inside, v, found, UInt64.le_trans exit atMost⟩
  omega

end EthLib.Consensus.DirectSafety
