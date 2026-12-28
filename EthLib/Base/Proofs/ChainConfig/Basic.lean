module

public import EthLib.Base.ChainConfig.Basic
public import EthLib.Base.Proofs.Fork
public import EthLib.Base.Proofs.ChainConfig.Activation

/-!
# Proofs: the active fork and blob schedule of a chain

The active fork is the greatest fork whose activation a block has reached, and it never decreases.

The blob schedule at a block is the last one that the block reached.

The order check of EIP-6122 passes on an ordered configuration.
-/

@[expose] public section

namespace EthLib.Base

namespace ChainConfig

variable {config : ChainConfig} {n t : Nat} {f : Fork}

/-- The active fork of a configuration with one more fork in front. -/
private theorem activeFork_cons (id : UInt64) (d : Address) (g : Fork) (a : Activation)
    -- The rest of the configuration is the forks `l` after `g` at `a`, and the blob schedules `bs`.
    (l : List (Fork × Activation)) (bs : List BlobScheduleActivation) :
    -- The active fork of the longer configuration at block `n` and time `t` is as follows.
    activeFork { chainId := id
                 depositContractAddress := d
                 activations := (g, a) :: l
                 blobSchedules := bs } n t =
      -- When the block has reached `a`, the fork `g` competes with the active fork of `l`.
      if a.reached n t then
        match activeFork { chainId := id
                           depositContractAddress := d
                           activations := l
                           blobSchedules := bs } n t with
        -- Of `g` and the active fork of `l`, the later one wins.
        | some other => if g ≤ other then some other else some g
        -- With no active fork in `l`, the fork `g` is active.
        | none => some g
      -- Otherwise the active fork is that of `l`.
      else activeFork { chainId := id
                        depositContractAddress := d
                        activations := l
                        blobSchedules := bs } n t := rfl

/-- No fork is active exactly when the block has reached no activation. -/
theorem activeFork_eq_none_iff :
    config.activeFork n t = none ↔
      ∀ g a, (g, a) ∈ config.activations → a.reached n t = false := by
  obtain ⟨id, d, l, bs⟩ := config
  induction l with
  | nil => simp [activeFork]
  | cons x l ih =>
    obtain ⟨g, a⟩ := x
    rw [activeFork_cons]
    by_cases hr : a.reached n t
    · simp only [hr, ite_true]
      constructor
      · intro h
        split at h <;> (try split at h) <;> simp at h
      · intro h
        simp [h g a (by simp)] at hr
    · simp only [hr, Bool.false_eq_true, ite_false, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro h g' a' (⟨rfl, rfl⟩ | hm)
        · simpa using hr
        · exact h g' a' hm
      · intro h g' a' hm
        exact h g' a' (Or.inr hm)

/-- The active fork has an activation that the block has reached, and it is the greatest such. -/
theorem activeFork_eq_some_iff :
    config.activeFork n t = some f ↔
      (∃ a, (f, a) ∈ config.activations ∧ a.reached n t) ∧
      ∀ g a, (g, a) ∈ config.activations → a.reached n t → g ≤ f := by
  obtain ⟨id, d, l, bs⟩ := config
  induction l generalizing f with
  | nil => simp [activeFork]
  | cons x l ih =>
    obtain ⟨g, a⟩ := x
    rw [activeFork_cons]
    simp only [List.mem_cons, Prod.mk.injEq]
    by_cases hr : a.reached n t
    · simp only [hr, ite_true]
      cases hl : activeFork ⟨id, d, l, bs⟩ n t with
      | none =>
        have hnone := activeFork_eq_none_iff.mp hl
        constructor
        · intro h
          cases h
          refine ⟨⟨a, Or.inl ⟨rfl, rfl⟩, hr⟩, ?_⟩
          rintro g' a' (⟨rfl, rfl⟩ | hm) hr'
          · exact Nat.le_refl _
          · simp [hnone g' a' hm] at hr'
        · rintro ⟨⟨a', (⟨rfl, rfl⟩ | hm), hr'⟩, -⟩
          · rfl
          · simp [hnone _ a' hm] at hr'
      | some o =>
        obtain ⟨⟨b, hb, hbr⟩, hmax⟩ := ih.mp hl
        by_cases hgo : g ≤ o
        · simp only [hgo, ite_true, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨⟨b, Or.inr hb, hbr⟩, ?_⟩
            rintro g' a' (⟨rfl, rfl⟩ | hm) hr'
            · exact hgo
            · exact hmax g' a' hm hr'
          · rintro ⟨⟨a', ha', hr'⟩, hm⟩
            have h1 : o ≤ f := hm o b (Or.inr hb) hbr
            have h2 : f ≤ o := by
              rcases ha' with ⟨rfl, rfl⟩ | ha'
              · exact hgo
              · exact hmax f a' ha' hr'
            exact Fork.ctorIdx_injective (Nat.le_antisymm h1 h2)
        · have hog : o ≤ g := Nat.le_of_lt (Nat.lt_of_not_le hgo)
          simp only [hgo, ite_false, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨⟨a, Or.inl ⟨rfl, rfl⟩, hr⟩, ?_⟩
            rintro g' a' (⟨rfl, rfl⟩ | hm) hr'
            · exact Nat.le_refl _
            · exact Nat.le_trans (hmax g' a' hm hr') hog
          · rintro ⟨⟨a', ha', hr'⟩, hm⟩
            have h1 : g ≤ f := hm g a (Or.inl ⟨rfl, rfl⟩) hr
            have h2 : f ≤ g := by
              rcases ha' with ⟨rfl, rfl⟩ | ha'
              · exact Nat.le_refl _
              · exact Nat.le_trans (hmax f a' ha' hr') hog
            exact Fork.ctorIdx_injective (Nat.le_antisymm h1 h2)
    · simp only [hr, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨⟨b, hb, hbr⟩, hm⟩
        refine ⟨⟨b, Or.inr hb, hbr⟩, ?_⟩
        rintro g' a' (⟨rfl, rfl⟩ | h) hr'
        · exact absurd hr' hr
        · exact hm g' a' h hr'
      · rintro ⟨⟨b, (⟨rfl, rfl⟩ | hb), hbr⟩, hm⟩
        · exact absurd hbr hr
        · exact ⟨⟨b, hb, hbr⟩, fun g' a' h hr' => hm g' a' (Or.inr h) hr'⟩

/-- A block no earlier in number and in time has an active fork no earlier. -/
theorem activeFork_mono {n' t' : Nat} (h : config.activeFork n t = some f) (hn : n ≤ n')
    (ht : t ≤ t') : ∃ f', config.activeFork n' t' = some f' ∧ f ≤ f' := by
  obtain ⟨⟨a, ha, hr⟩, -⟩ := activeFork_eq_some_iff.mp h
  have hr' := Activation.reached_mono hn ht hr
  cases h' : config.activeFork n' t' with
  | none => simp [activeFork_eq_none_iff.mp h' f a ha] at hr'
  | some f' => exact ⟨f', rfl, (activeFork_eq_some_iff.mp h').2 f a ha hr'⟩

/-- A fork that activates only by block number stays active at an earlier timestamp. -/
theorem activeFork_of_le_time {t' : Nat} (h : config.activeFork n t = some f) (ht : t' ≤ t)
    (hf : ∀ a, (f, a) ∈ config.activations → ∃ k, a = .block k) :
    config.activeFork n t' = some f := by
  obtain ⟨⟨a, ha, hr⟩, hmax⟩ := activeFork_eq_some_iff.mp h
  refine activeFork_eq_some_iff.mpr ⟨⟨a, ha, ?_⟩, fun g b hb hrb => hmax g b hb ?_⟩
  · obtain ⟨k, rfl⟩ := hf a ha
    simpa [Activation.reached] using hr
  -- An activation reached at the earlier timestamp is reached at the later one.
  · exact Activation.reached_mono (Nat.le_refl n) ht hrb

/-- A fork that activates only where a later fork activates too is never active. -/
theorem activeFork_ne_of_shadowed {g : Fork} (hlt : f < g)
    (hf : ∀ a, (f, a) ∈ config.activations → (g, a) ∈ config.activations) :
    config.activeFork n t ≠ some f := by
  intro h
  obtain ⟨⟨a, ha, hr⟩, hmax⟩ := activeFork_eq_some_iff.mp h
  exact Nat.not_le_of_lt hlt (hmax g a (hf a ha) hr)

/-! ## Blob schedules -/

/-- A chain sets no blob schedule at a block exactly when the block reaches none of them. -/
theorem blobScheduleAt_eq_none_iff :
    config.blobScheduleAt n t = none ↔
      ∀ entry ∈ config.blobSchedules, entry.activation.reached n t = false := by
  simp [blobScheduleAt, List.find?_eq_none]

/-- The blob schedule that a chain sets at a block is one of its blob schedules.

The block has reached the activation of that blob schedule. -/
theorem mem_of_blobScheduleAt_eq_some {s : BlobSchedule}
    (h : config.blobScheduleAt n t = some s) :
    ∃ entry ∈ config.blobSchedules,
      entry.blobSchedule = s ∧ entry.activation.reached n t = true := by
  simp only [blobScheduleAt, Option.map_eq_some_iff] at h
  obtain ⟨entry, hf, rfl⟩ := h
  have hr := List.find?_some hf
  exact ⟨entry, List.mem_reverse.mp (List.mem_of_find?_eq_some hf), rfl, hr⟩

/-- A blob schedule at the end of the list that the block has reached holds, whatever comes before.
-/
theorem blobScheduleAt_append_of_reached {entry : BlobScheduleActivation}
    -- The chain ID, the deposit contract and the forks of the configuration.
    (id : UInt64) (d : Address) (fs : List (Fork × Activation))
    -- The blob schedules before the last one, `entry`.
    (l : List BlobScheduleActivation)
    -- The block has reached the activation of `entry`.
    (hr : entry.activation.reached n t = true) :
    -- The blob schedule at the block is the one of `entry`.
    blobScheduleAt { chainId := id
                     depositContractAddress := d
                     activations := fs
                     blobSchedules := l ++ [entry] } n t = some entry.blobSchedule := by
  simp [blobScheduleAt, hr]

/-- The forks are ordered exactly when no fork by block is later than a fork by timestamp. -/
theorem blockForksPrecedeTimeForks_eq_true_iff {activations : List (Fork × Activation)} :
    blockForksPrecedeTimeForks activations = true ↔
      ∀ f t g n, (f, Activation.time t) ∈ activations → (g, Activation.block n) ∈ activations →
        ¬ f < g := by
  simp only [blockForksPrecedeTimeForks, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Prod.forall]
  constructor
  · intro h f t g n hf hg
    rcases h g _ hg with h1 | h1
    · simp at h1
    · rcases h1 f _ hf with h2 | h2 <;> simp_all
  · intro h g b hg
    cases b with
    | block n =>
      right
      intro f a hf
      cases a with
      | block _ => left; simp
      | time t => right; exact h f t g n hf hg
    | time _ => left; simp

/-- A chain whose forks are in the order of the timeline passes the order check of EIP-6122.

A fork by timestamp activates no earlier than any fork before it, so no fork by block follows it. -/
theorem blockForksPrecedeTimeForks_of_ordered (ordered : config.Ordered) :
    blockForksPrecedeTimeForks config.activations = true := by
  rw [blockForksPrecedeTimeForks_eq_true_iff]
  obtain ⟨pairwise, -⟩ := ordered
  intro f t g n hf hg earlier
  generalize config.activations = activations at pairwise hf hg
  induction pairwise with
  | nil => cases hf
  | cons rel _ ih =>
    rw [List.mem_cons] at hf hg
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · subst hf
      cases hg
    -- A fork by block after a fork by timestamp would activate before it.
    · subst hf
      exact (rel _ hg).2
    -- The fork by block comes first in the list, so it is the earlier fork.
    · subst hg
      have later : g < f := (rel _ hf).1
      exact Nat.lt_asymm later earlier
    · exact ih hf hg

end ChainConfig

end EthLib.Base
