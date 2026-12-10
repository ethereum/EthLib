module

public import EthLib.Base.ChainConfig
public import EthLib.Base.Proofs.Fork

/-!
# Proofs: the active fork of a chain

The active fork is the greatest fork whose activation a block has reached.

It also proves:

- that a later block has an active fork no earlier;
- which blob schedule a chain sets at a block, and the bounds of a schedule;
- when the order check of EIP-6122 passes;
- the active forks and blob schedules of mainnet, Hoodi and Sepolia.
-/

@[expose] public section

namespace EthLib.Base

namespace BlobSchedule

/-- Three numbers build a schedule exactly when they meet its four bounds. -/
theorem ofNat_isOk_iff (target max fraction : Nat) :
    (ofNat target max fraction).isOk ↔
      target ≤ max ∧ 0 < max ∧ GAS_PER_BLOB * max < 2 ^ 64 ∧ 0 < fraction := by
  unfold ofNat
  repeat' split
  all_goals simp_all [Except.isOk, Except.toBool]
  all_goals omega

/-- A target above the maximum is the first bound broken. -/
theorem ofNat_eq_targetAboveMax_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .targetAboveMax ↔ max < target := by
  unfold ofNat
  repeat' split
  all_goals simp_all

/-- A maximum of 0, with a target of 0, breaks the bound on the maximum. -/
theorem ofNat_eq_maxZero_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .maxZero ↔ target = 0 ∧ max = 0 := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- A positive maximum at least the target, whose blob gas reaches `2^64`, breaks that bound. -/
theorem ofNat_eq_maxBlobGasOverflow_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .maxBlobGasOverflow ↔
      target ≤ max ∧ 0 < max ∧ 2 ^ 64 ≤ GAS_PER_BLOB * max := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- Numbers that meet the bounds on the counts break the bound on the fraction when it is 0. -/
theorem ofNat_eq_fractionZero_iff (target max fraction : Nat) :
    ofNat target max fraction = .error .fractionZero ↔
      target ≤ max ∧ 0 < max ∧ GAS_PER_BLOB * max < 2 ^ 64 ∧ fraction = 0 := by
  unfold ofNat
  repeat' split
  all_goals simp_all
  all_goals omega

/-- The numbers of a built schedule, each below `2^64` by the bound on the maximum's blob gas. -/
private theorem ofNat_numbers {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) :
    s.target.toNat = target ∧ s.max.toNat = max ∧ s.baseFeeUpdateFraction = fraction := by
  unfold ofNat at h
  -- Only the branch where all four bounds hold builds a schedule.
  repeat' split at h
  all_goals try cases h
  next h₁ _ h₃ _ =>
  -- The bound on the blob gas of the maximum keeps both numbers below `2^64`.
  have hmax : max < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left max (by decide)) (Nat.lt_of_not_le h₃)
  exact ⟨UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h₁) hmax),
    UInt64.toNat_ofNat_of_lt' hmax, rfl⟩

/-- A schedule built from three numbers has the first as its target. -/
theorem target_toNat_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.target.toNat = target :=
  (ofNat_numbers h).1

/-- A schedule built from three numbers has the second as its maximum. -/
theorem max_toNat_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.max.toNat = max :=
  (ofNat_numbers h).2.1

/-- A schedule built from three numbers has the third as its update fraction. -/
theorem baseFeeUpdateFraction_of_ofNat {target max fraction : Nat} {s : BlobSchedule}
    (h : ofNat target max fraction = .ok s) : s.baseFeeUpdateFraction = fraction :=
  (ofNat_numbers h).2.2

/-- The numbers of a schedule build that schedule back. -/
theorem ofNat_toNat (s : BlobSchedule) :
    ofNat s.target.toNat s.max.toNat s.baseFeeUpdateFraction = .ok s := by
  -- No guard refuses the numbers of a schedule, since each bound is a field.
  have h₁ : ¬ s.max.toNat < s.target.toNat :=
    Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp s.target_le_max)
  have h₂ : s.max.toNat ≠ 0 := Nat.pos_iff_ne_zero.mp (UInt64.lt_iff_toNat_lt.mp s.max_pos)
  have h₃ : ¬ 2 ^ 64 ≤ GAS_PER_BLOB * s.max.toNat := Nat.not_le.mpr s.maxBlobGas_lt
  have h₄ : s.baseFeeUpdateFraction ≠ 0 := Nat.pos_iff_ne_zero.mp s.baseFeeUpdateFraction_pos
  simp [ofNat, h₁, h₂, h₃, h₄]

end BlobSchedule

namespace Activation

/-- A block that has reached an activation stays past it as the number and the time grow. -/
theorem reached_mono {a : Activation} {n n' t t' : Nat} (hn : n ≤ n') (ht : t ≤ t')
    (h : a.reached n t) : a.reached n' t' := by
  cases a <;> simp_all [reached] <;> omega

end Activation

namespace ChainConfig

variable {config : ChainConfig} {n t : Nat} {f : Fork}

/-- The active fork of a configuration with one more fork in front. -/
private theorem activeFork_cons (id : UInt64) (d : Address) (g : Fork) (a : Activation)
    (l : List (Fork × Activation)) (bs : List (Option Fork × Activation × BlobSchedule)) :
    activeFork ⟨id, d, (g, a) :: l, bs⟩ n t =
      if a.reached n t then
        match activeFork ⟨id, d, l, bs⟩ n t with
        | some other => if g ≤ other then some other else some g
        | none => some g
      else activeFork ⟨id, d, l, bs⟩ n t := rfl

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
      ∀ g a s, (g, a, s) ∈ config.blobSchedules → a.reached n t = false := by
  simp [blobScheduleAt, List.find?_eq_none]

/-- The blob schedule that a chain sets at a block is one of its schedules.

The block has reached the activation of that schedule. -/
theorem mem_of_blobScheduleAt_eq_some {s : BlobSchedule}
    (h : config.blobScheduleAt n t = some s) :
    ∃ g a, (g, a, s) ∈ config.blobSchedules ∧ a.reached n t = true := by
  simp only [blobScheduleAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, a, s'⟩, hf, rfl⟩ := h
  have hr := List.find?_some hf
  exact ⟨g, a, List.mem_reverse.mp (List.mem_of_find?_eq_some hf), hr⟩

/-- A schedule at the end of the list that the block has reached holds, whatever comes before.
-/
theorem blobScheduleAt_append_of_reached {g : Option Fork} {a : Activation} {s : BlobSchedule}
    (id : UInt64) (d : Address) (fs : List (Fork × Activation))
    (l : List (Option Fork × Activation × BlobSchedule)) (hr : a.reached n t = true) :
    blobScheduleAt ⟨id, d, fs, l ++ [(g, a, s)]⟩ n t = some s := by
  simp [blobScheduleAt, hr]

/-- The forks are ordered exactly when no fork by block is later than a fork by timestamp. -/
theorem activationsOrdered_eq_true_iff {activations : List (Fork × Activation)} :
    activationsOrdered activations = true ↔
      ∀ f t g n, (f, Activation.time t) ∈ activations → (g, Activation.block n) ∈ activations →
        ¬ f < g := by
  simp only [activationsOrdered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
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
theorem activationsOrdered_of_ordered (ordered : config.Ordered) :
    activationsOrdered config.activations = true := by
  rw [activationsOrdered_eq_true_iff]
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

/-! ## Mainnet -/

/-- Mainnet lists its forks in the order of the timeline, with activations in order. -/
theorem mainnet_ordered : mainnet.Ordered := by
  decide

/-- Some fork is active at every block of mainnet, since Frontier holds from block 0. -/
theorem mainnet_activeFork_isSome (n t : Nat) : ∃ f, mainnet.activeFork n t = some f := by
  cases h : mainnet.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Constantinople is never active on mainnet, since Petersburg activates at the same block. -/
theorem mainnet_activeFork_ne_constantinople (n t : Nat) :
    mainnet.activeFork n t ≠ some .constantinople := by
  refine activeFork_ne_of_shadowed (g := .petersburg) (by decide) fun a ha => ?_
  simp [mainnet] at ha
  subst ha
  decide

/-- The active fork of mainnet is never a fork of the consensus layer alone. -/
theorem mainnet_activeFork_ne_consensus (h : mainnet.activeFork n t = some f) :
    f ≠ .phase0 ∧ f ≠ .altair ∧ f ≠ .bellatrix := by
  obtain ⟨⟨a, ha, -⟩, -⟩ := activeFork_eq_some_iff.mp h
  have hf : f ∈ mainnet.activations.map Prod.fst := List.mem_map.mpr ⟨_, ha, rfl⟩
  revert hf
  cases f <;> decide

/-- Mainnet sets no blob schedule of its own, so each fork keeps the schedule of its EIPs. -/
theorem mainnet_blobScheduleAt (n t : Nat) : mainnet.blobScheduleAt n t = none := rfl

/-! ## Hoodi -/

/-- Hoodi lists its forks in the order of the timeline, with activations in order. -/
theorem hoodi_ordered : hoodi.Ordered := by
  decide

/-- Some fork is active at every block of Hoodi, since Frontier holds from block 0. -/
theorem hoodi_activeFork_isSome (n t : Nat) : ∃ f, hoodi.activeFork n t = some f := by
  cases h : hoodi.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Every block of Hoodi has at least the rules of Dencun. -/
theorem hoodi_dencun_le (h : hoodi.activeFork n t = some f) : .dencun ≤ f := by
  have hDencun : (Fork.dencun, Activation.time 0) ∈ hoodi.activations := by decide
  obtain ⟨-, hmax⟩ := activeFork_eq_some_iff.mp h
  exact hmax .dencun (.time 0) hDencun (by simp [Activation.reached])

/-- Hoodi sets no blob schedule of its own, so each fork keeps the schedule of its EIPs. -/
theorem hoodi_blobScheduleAt (n t : Nat) : hoodi.blobScheduleAt n t = none := rfl

/-! ## Sepolia -/

/-- Sepolia lists its forks in the order of the timeline, with activations in order. -/
theorem sepolia_ordered : sepolia.Ordered := by
  decide

/-- Some fork is active at every block of Sepolia, since Frontier holds from block 0. -/
theorem sepolia_activeFork_isSome (n t : Nat) : ∃ f, sepolia.activeFork n t = some f := by
  cases h : sepolia.activeFork n t with
  | none =>
    have := activeFork_eq_none_iff.mp h .frontier (.block 0) (by decide)
    simp [Activation.reached] at this
  | some f => exact ⟨f, rfl⟩

/-- Every block of Sepolia has at least the rules of London. -/
theorem sepolia_london_le (h : sepolia.activeFork n t = some f) : .london ≤ f := by
  have hLondon : (Fork.london, Activation.block 0) ∈ sepolia.activations := by decide
  obtain ⟨-, hmax⟩ := activeFork_eq_some_iff.mp h
  exact hmax .london (.block 0) hLondon (by simp [Activation.reached])

/-- Sepolia sets no blob schedule of its own, so each fork keeps the schedule of its EIPs. -/
theorem sepolia_blobScheduleAt (n t : Nat) : sepolia.blobScheduleAt n t = none := rfl

end ChainConfig

end EthLib.Base
