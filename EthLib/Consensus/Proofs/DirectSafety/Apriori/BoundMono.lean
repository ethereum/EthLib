module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound

/-!
# The a priori bound over shorter windows

A guard that holds for a window from a state also holds for every shorter window from it.

Under the guard of the longer window, the drift of the shorter window is at most that of the longer.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori

open Base

variable {preset : Preset} {config : Config}

/-! ## Sums and maxima over growing ranges -/

/-- A filtered sum over a range grows with the range, the filter and the summand. -/
private theorem sum_filter_range_le (p p' : Nat → Bool) (g g' : Nat → Nat) {n n' : Nat}
    (le : n ≤ n') (each : ∀ t < n, p t = true → p' t = true ∧ g t ≤ g' t) :
    (((List.range n).filter p).map g).sum ≤ (((List.range n').filter p').map g').sum := by
  -- The longer range only adds terms.
  have grow : ∀ m, n ≤ m → (((List.range n).filter p').map g').sum ≤
      (((List.range m).filter p').map g').sum := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ m _ ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
      omega
  refine le_trans ?_ (grow n' le)
  clear grow le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.map_append,
      List.map_append, List.sum_append, List.sum_append]
    refine Nat.add_le_add (ih fun t lt => each t (by omega)) ?_
    by_cases hp : p n = true
    · obtain ⟨hp', hg⟩ := each n (by omega) hp
      simp [List.filter, hp, hp', hg]
    · simp [List.filter, hp]

/-- A sum over a range grows with the range and the summand. -/
private theorem sum_range_le (g g' : Nat → Nat) {n n' : Nat} (le : n ≤ n')
    (each : ∀ t < n, g t ≤ g' t) :
    ((List.range n).map g).sum ≤ ((List.range n').map g').sum := by
  have := sum_filter_range_le (fun _ => true) (fun _ => true) g g' le
    (fun t lt _ => ⟨rfl, each t lt⟩)
  simpa using this

/-- A right fold of `max` from zero is at most a bound exactly when every entry is. -/
private theorem foldr_max_le_iff (l : List Nat) (c : Nat) :
    l.foldr max 0 ≤ c ↔ ∀ a ∈ l, a ≤ c := by
  induction l with
  | nil => simp
  | cons head tail ih => simp [List.foldr, ih]

/-- A left fold of `max` is at most a bound exactly when the start and every entry are. -/
private theorem foldl_max_le_iff (l : List Nat) (start c : Nat) :
    l.foldl max start ≤ c ↔ start ≤ c ∧ ∀ a ∈ l, a ≤ c := by
  induction l generalizing start with
  | nil => simp
  | cons head tail ih => simp [List.foldl, ih, and_assoc]

/-- A right fold of `max` over a range grows with the range. -/
private theorem foldr_max_range_le (g : Nat → Nat) {n n' : Nat} (le : n ≤ n') :
    ((List.range n).map g).foldr max 0 ≤ ((List.range n').map g).foldr max 0 := by
  refine (foldr_max_le_iff _ _).mpr fun a member => ?_
  exact (foldr_max_le_iff _ _).mp (Nat.le_refl _) a
    (List.map_subset g (List.range_subset.mpr le) member)

/-- A left fold of `max` from zero over a range grows with the range. -/
private theorem foldl_max_range_le (g : Nat → Nat) {n n' : Nat} (le : n ≤ n') :
    ((List.range n).map g).foldl max 0 ≤ ((List.range n').map g).foldl max 0 := by
  refine (foldl_max_le_iff _ _ _).mpr ⟨Nat.zero_le _, fun a member => ?_⟩
  exact ((foldl_max_le_iff _ _ _).mp (Nat.le_refl _)).2 a
    (List.map_subset g (List.range_subset.mpr le) member)

/-! ## The bound over its inputs

The epochs before Electra of two windows from one state are both zero, or both the full window.

The guard of the longer window forces this, since a crossing window fails it.
-/

/-- The epochs before Electra of two windows: both zero, or each the full window. -/
private abbrev ForkSplit (h h' f f' : Nat) : Prop :=
  (f = 0 ∧ f' = 0) ∨ (f = h + 2 ∧ f' = h' + 2)

/-- The count churn of Phase 0 grows with the active count. -/
private theorem cohortCap_le {n m : Nat} (le : n ≤ m) :
    cohortCap config n ≤ cohortCap config m :=
  max_le_max_left _ (Nat.div_le_div_right le)

/-- The non-slashing penalty grows with the weight and falls with a positive floor. -/
private theorem epochPenalty_le {score w w' l l' t : Nat} (weight : w ≤ w') (lower : l' ≤ l)
    (pos : 0 < l') :
    epochPenalty preset config score w l t ≤ epochPenalty preset config score w' l' t := by
  unfold epochPenalty
  have root : 0 < l'.sqrt := Nat.sqrt_pos.mpr pos
  refine Nat.add_le_add (Nat.div_le_div (Nat.mul_le_mul_left _ weight)
    (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt lower)) (Nat.mul_ne_zero (by decide) root.ne')) ?_
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ weight)

/-- The floor path falls when its start falls and its weights and outflows grow. -/
private theorem floorPath_le {score : Nat} {w w' o o' : Nat → Nat} {s s' : Nat} (start : s' ≤ s)
    (t : Nat) (weight : ∀ k < t, w k ≤ w' k) (outflow : ∀ k < t, o k ≤ o' k) :
    stakeFloorPath preset config score w' o' s' t ≤ stakeFloorPath preset config score w o s t := by
  induction t with
  | zero => exact start
  | succ t ih =>
    have prev := ih (fun k lt => weight k (by omega)) (fun k lt => outflow k (by omega))
    have out := outflow t (by omega)
    simp only [stakeFloorPath]
    generalize stakeFloorPath preset config score w' o' s' t = a' at prev ⊢
    generalize stakeFloorPath preset config score w o s t = a at prev ⊢
    -- A floor at zero stays at zero; otherwise the penalty of the longer window is larger.
    rcases Nat.eq_zero_or_pos a' with zero | pos
    · subst zero
      simp
    · have penalty := epochPenalty_le (preset := preset) (config := config) (score := score)
        (t := t) (weight t (by omega)) prev pos
      omega

/-- The ceiling of a window grows with the epoch. -/
private theorem ceiling_monotone (gloas : Bool)
    (count scheduled pending carry inactive funded horizon forkEpochs : Nat) :
    Monotone (stakeCeilingWith preset config gloas count scheduled pending carry inactive funded
      horizon forkEpochs) := by
  refine monotone_nat_of_le_succ fun m => ?_
  by_cases inPath : 0 < forkEpochs ∧ m + 1 ≤ forkEpochs
  · cases m with
    | zero =>
      simp [stakeCeilingWith, inPath, activeCountPath]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    | succ m =>
      have prev : 0 < forkEpochs ∧ m + 1 ≤ forkEpochs := ⟨inPath.1, by omega⟩
      simp only [stakeCeilingWith, inPath, prev, and_self, ↓reduceIte]
      exact Nat.mul_le_mul_left _ (Internal.countPath_monotone config _ (Nat.le_succ _))
  · conv_rhs => simp only [stakeCeilingWith, inPath, ↓reduceIte]
    omega

/-- The whistleblower allowance grows with the window. -/
private theorem whistleblower_le {gloas : Bool}
    {count scheduled pending carry inactive h h' f f' : Nat} (le : h ≤ h')
    (fork : ForkSplit h h' f f') :
    whistleblowerAllowanceWith preset config gloas count scheduled pending carry inactive h f ≤
      whistleblowerAllowanceWith preset config gloas count scheduled pending carry inactive h'
        f' := by
  rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [whistleblowerAllowanceWith, windowActivationsWith, Nat.lt_irrefl, ↓reduceIte]
    refine Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.div_le_div_right ?_) _) _) _))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right le 2)) _
  · have path := Internal.countPath_monotone config (count + scheduled)
      (show h + 1 ≤ h' + 1 by omega)
    simp only [whistleblowerAllowanceWith, windowActivationsWith, whistleblowerQuotient,
      Nat.zero_lt_succ, ↓reduceIte]
    refine Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)
    omega

/-- The ceilings of two windows: the shorter one is lower through its end. -/
private theorem ceiling_le {gloas : Bool}
    {count scheduled pending carry inactive funded h h' f f' : Nat} (le : h ≤ h')
    (fork : ForkSplit h h' f f') {t : Nat} (inside : t ≤ h + 2) :
    stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h f t ≤
      stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h'
        f' t := by
  rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- From Electra the start grows with the window, and each step is monotone.
    clear inside
    induction t with
    | zero =>
      simp only [stakeCeilingWith, Nat.lt_irrefl, ↓reduceIte]
      exact Nat.add_le_add_left (whistleblower_le le (Or.inl ⟨rfl, rfl⟩)) _
    | succ t ih =>
      simp only [stakeCeilingWith, Nat.lt_irrefl, false_and, ↓reduceIte]
      have issuance := preset.epochIssuanceBeforeAltair_mono ih
      omega
  · -- Before Electra both windows read the count path through the end of the shorter one.
    cases t with
    | zero => simp [stakeCeilingWith]
    | succ t =>
      have one : 0 < h + 2 ∧ t + 1 ≤ h + 2 := ⟨by omega, inside⟩
      have two : 0 < h' + 2 ∧ t + 1 ≤ h' + 2 := ⟨by omega, by omega⟩
      simp only [stakeCeilingWith, one, two, and_self, ↓reduceIte, Nat.le_refl]

/-- The last ceiling of the shorter window is at most the last ceiling of the longer one. -/
private theorem last_le {gloas : Bool}
    {count scheduled pending carry inactive funded h h' f f' : Nat} (le : h ≤ h')
    (fork : ForkSplit h h' f f') :
    stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h f
        (h + 1) ≤
      stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h' f'
        (h' + 1) :=
  (ceiling_le le fork (by omega)).trans
    (ceiling_monotone gloas count scheduled pending carry inactive funded h' f' (by omega))

/-- The departure budget grows with the window and the queue carry. -/
private theorem departureBudget_le {gloas : Bool}
    {count scheduled pending carry inactive funded q q' exitEnd consolidationEnd h h' f f' : Nat}
    (queued : q ≤ q') (le : h ≤ h') (fork : ForkSplit h h' f f') :
    departureBudgetWith preset config gloas count scheduled pending carry inactive funded q exitEnd
        consolidationEnd h f ≤
      departureBudgetWith preset config gloas count scheduled pending carry inactive funded q'
        exitEnd consolidationEnd h' f' := by
  have last := last_le (preset := preset) (config := config) (gloas := gloas)
    (count := count) (scheduled := scheduled) (pending := pending) (carry := carry)
    (inactive := inactive) (funded := funded) le fork
  have exitSpan : h + 2 - exitEnd ≤ h' + 2 - exitEnd := by omega
  have consolidationSpan : h + 2 - consolidationEnd ≤ h' + 2 - consolidationEnd := by omega
  rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [departureBudgetWith, Nat.lt_irrefl, ↓reduceIte]
    have exits := Nat.mul_le_mul exitSpan
      (exitCapFor_mono (preset := preset) (config := config) gloas last)
    have consolidations := Nat.mul_le_mul consolidationSpan
      (consolidationChurnFor_mono (preset := preset) (config := config) gloas last)
    omega
  · simp only [departureBudgetWith, Nat.zero_lt_succ, ↓reduceIte]
    have exits := Nat.mul_le_mul exitSpan (Nat.mul_le_mul_left preset.MIN_ACTIVATION_BALANCE.toNat
      (cohortCap_le (config := config) (Internal.countPath_monotone config (count + scheduled)
        (show h + 1 ≤ h' + 1 by omega))))
    omega

/-- The keys at the end of the window grow with the last ceiling. -/
private theorem finalKeyCount_le {stake count last last' : Nat} (le : last ≤ last') :
    finalKeyCount preset stake count last ≤ finalKeyCount preset stake count last' :=
  Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _

/-- The floors of two windows: the shorter one is higher through its end. -/
private theorem floor_le {gloas : Bool}
    -- The inputs of the two windows, a primed one being that of the longer window.
    {stake slashed penalised count score slack carry pending scheduled d d' p p' b b' inactive
      funded h h' f f' : Nat}
    -- The shorter window ends no later than the longer one.
    (le : h ≤ h')
    -- Both windows start from Electra, or both end before it.
    (fork : ForkSplit h h' f f')
    -- The shorter window has no more departures.
    (departures : d ≤ d')
    -- It has no more partials.
    (partials : p ≤ p')
    -- It has no more departure budget.
    (budget : b ≤ b')
    -- The epoch `t` lies in the shorter window, up to `h + 2`.
    {t : Nat} (inside : t ≤ h + 2) :
    -- At `t` the floor of the longer window is at most that of the shorter one.
    stakeFloorWith preset config gloas stake slashed penalised count score slack carry pending
        scheduled d' p' b' inactive funded h' f' t ≤
      stakeFloorWith preset config gloas stake slashed penalised count score slack carry pending
        scheduled d p b inactive funded h f t := by
  have last := last_le (preset := preset) (config := config) (gloas := gloas)
    (count := count) (scheduled := scheduled) (pending := pending) (carry := carry)
    (inactive := inactive) (funded := funded) le fork
  have quotient : minSlashingPenaltyQuotient preset f = minSlashingPenaltyQuotient preset f' := by
    rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [minSlashingPenaltyQuotient]
  unfold stakeFloorWith
  refine floorPath_le ?_ t (fun k lt => Nat.add_le_add_right (ceiling_le le fork (by omega)) _)
    (fun _ _ => Nat.le_refl _)
  -- The start loses more keys, slashing penalties, partials, departures and budget.
  have keys := Nat.mul_le_mul_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (finalKeyCount_le (preset := preset) (stake := stake) (count := count) last)
  have penalties := Nat.div_le_div_right (c := minSlashingPenaltyQuotient preset f') last
  unfold stakeFloorStart
  rw [quotient]
  omega

/-- The guard of a window holds for a shorter window with smaller departures, partials, budget. -/
private theorem guard_anti {gloas : Bool}
    -- The inputs of the two windows, a primed one being that of the longer window.
    {stake slashed penalised count score slack carry pending scheduled d d' p p' b b' inactive
      funded h h' f f' : Nat}
    -- The shorter window ends no later than the longer one.
    (le : h ≤ h')
    -- Both windows start from Electra, or both end before it.
    (fork : ForkSplit h h' f f')
    -- The shorter window has no more departures.
    (departures : d ≤ d')
    -- It has no more partials.
    (partials : p ≤ p')
    -- It has no more departure budget.
    (budget : b ≤ b')
    -- The guard holds for the longer window.
    (guard : aprioriGuardWith preset config gloas stake slashed penalised count score slack carry
      pending scheduled d' p' b' inactive funded h' f') :
    -- The guard holds for the shorter window.
    aprioriGuardWith preset config gloas stake slashed penalised count score slack carry pending
      scheduled d p b inactive funded h f := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, short, floor, ratio, cross⟩ := guard
  have quotient : minSlashingPenaltyQuotient preset f = minSlashingPenaltyQuotient preset f' := by
    rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [minSlashingPenaltyQuotient]
  have reward : whistleblowerQuotient preset f = whistleblowerQuotient preset f' := by
    rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [whistleblowerQuotient]
  have floors := fun t (inside : t ≤ h + 2) => floor_le (preset := preset) (config := config)
    (gloas := gloas) (stake := stake) (slashed := slashed) (penalised := penalised)
    (score := score) (slack := slack) (count := count) (scheduled := scheduled)
    (pending := pending) (carry := carry) (inactive := inactive) (funded := funded) le fork
    departures partials budget inside
  refine ⟨p1, p2, p3, p4, p5, p6, p7, quotient ▸ p8, reward ▸ p9, p10, by omega,
    fun t lt => Nat.lt_of_lt_of_le (floor t (by omega)) (floors t (by omega)), ?_, ?_⟩
  · rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- From Electra the ceiling is lower and the floor higher.
      intro t start inside
      have ceilings := ceiling_le (preset := preset) (config := config) (gloas := gloas)
        (count := count) (scheduled := scheduled) (pending := pending) (carry := carry)
        (inactive := inactive) (funded := funded) le (Or.inl ⟨rfl, rfl⟩) (t := t) (by omega)
      have := ratio t start (by omega)
      have := floors t (by omega)
      omega
    · -- Before Electra the clause is empty.
      intro t start inside
      omega
  · rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Nat.le_refl _)

/-- The exits of an epoch of the shorter window are at most those of a later epoch of the longer. -/
private theorem exitFlow_le {gloas : Bool}
    -- The inputs of the two windows, a primed one being that of the longer window.
    {count scheduled pending carry inactive funded h h' f f' : Nat}
    -- The shorter window ends no later than the longer one.
    (le : h ≤ h')
    -- Both windows start from Electra, or both end before it.
    (fork : ForkSplit h h' f f')
    -- The epoch `t'` is no earlier than `t`.
    {t t' : Nat} (later : t ≤ t')
    -- The epoch `t` lies in the shorter window, up to `h + 1`.
    (inside : t ≤ h + 1)
    -- The epoch `t'` lies in the longer window, up to `h' + 1`.
    (inside' : t' ≤ h' + 1) :
    -- The exits at `t` of the shorter window are at most those at `t'` of the longer one.
    exitFlowWith preset config gloas count scheduled h f
        (stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h f)
        t ≤
      exitFlowWith preset config gloas count scheduled h' f'
        (stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h' f')
        t' := by
  have ceilings := (ceiling_le (preset := preset) (config := config) (gloas := gloas)
    (count := count) (scheduled := scheduled) (pending := pending) (carry := carry)
    (inactive := inactive) (funded := funded) le fork (t := t) (by omega)).trans
    (ceiling_monotone gloas count scheduled pending carry inactive funded h' f' later)
  rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [exitFlowWith, Nat.not_lt_zero, ↓reduceIte]
    exact exitChurnFor_mono (preset := preset) (config := config) gloas ceilings
  · have one : t < h + 2 := by omega
    have two : t' < h' + 2 := by omega
    simp only [exitFlowWith, one, two, ↓reduceIte]
    exact Nat.mul_le_mul_left _ (cohortCap_le (Internal.countPath_monotone config _ (by omega)))

/-- The consolidations of an epoch of the shorter window are at most those of any epoch after. -/
private theorem consolidationFlow_le {gloas : Bool}
    -- The inputs of the two windows, a primed one being that of the longer window.
    {count scheduled pending carry inactive funded h h' f f' : Nat}
    -- The shorter window ends no later than the longer one.
    (le : h ≤ h')
    -- Both windows start from Electra, or both end before it.
    (fork : ForkSplit h h' f f') {t t' : Nat}
    -- The epoch `t` lies in the shorter window, up to `h + 1`, and `t'` is any epoch.
    (inside : t ≤ h + 1) :
    -- The consolidations at `t` of the shorter window are at most those at `t'` of the longer.
    consolidationFlowWith preset config gloas h f
        (stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h f)
        t ≤
      consolidationFlowWith preset config gloas h' f'
        (stakeCeilingWith preset config gloas count scheduled pending carry inactive funded h' f')
        t' := by
  have last := last_le (preset := preset) (config := config) (gloas := gloas)
    (count := count) (scheduled := scheduled) (pending := pending) (carry := carry)
    (inactive := inactive) (funded := funded) le fork
  rcases fork with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [consolidationFlowWith, Nat.not_lt_zero, ↓reduceIte]
    exact consolidationChurnFor_mono (preset := preset) (config := config) gloas last
  · have one : t < h + 2 := by omega
    simp only [consolidationFlowWith, one, ↓reduceIte]
    exact Nat.zero_le _

/-! ## The observables of a state over shorter windows -/

section

variable (gloas : Bool) (x : ForkedBeaconState preset) {high high' : Nat}

/-- The window length grows with its last epoch. -/
private theorem driftHorizon_le (le : high ≤ high') : driftHorizon x high ≤ driftHorizon x high' :=
  by unfold driftHorizon; omega

/-- The last epoch that the budgets read grows with the last epoch of the window. -/
private theorem horizonEnd_le (le : high ≤ high') : horizonEnd x high ≤ horizonEnd x high' :=
  Nat.add_le_add_right (Nat.add_le_add_left (driftHorizon_le x le) _) 1

/-- The queue carry grows with the window. -/
private theorem queueCarry_le (le : high ≤ high') : queueCarry x high ≤ queueCarry x high' := by
  unfold queueCarry
  split_ifs <;> omega

/-- The scheduled exits grow with the window. -/
private theorem scheduledExitStake_le {h h' : Nat} (le : h ≤ h') :
    scheduledExitStake x h ≤ scheduledExitStake x h' := by
  unfold scheduledExitStake
  refine List.sum_le_sum fun v _ => ?_
  split_ifs with one two
  · exact Nat.le_refl _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at one two
    exact absurd ⟨one.1, by omega⟩ two
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- The due partial withdrawals grow with the window. -/
private theorem duePartialWithdrawals_le {h h' : Nat} (le : h ≤ h') :
    duePartialWithdrawals x h ≤ duePartialWithdrawals x h' := by
  unfold duePartialWithdrawals
  split
  · exact List.sum_le_sum fun w _ => by split_ifs <;> omega
  · exact Nat.le_refl _

/-- The due consolidation credits grow with the window. -/
private theorem dueConsolidationCredits_le {h h' : Nat} (le : h ≤ h') :
    dueConsolidationCredits x h ≤ dueConsolidationCredits x h' := by
  unfold dueConsolidationCredits
  split
  · refine List.sum_le_sum fun c _ => ?_
    cases x.state.validators.data[c.sourceIndex.toNat]? with
    | none => exact Nat.le_refl _
    | some v =>
      dsimp only
      split_ifs <;> omega
  · exact Nat.le_refl _

/-- The excess of the pending consolidation sources grows with the window. -/
private theorem pendingSourceExcess_le (le : high ≤ high') :
    pendingSourceExcess x high ≤ pendingSourceExcess x high' := by
  have last := horizonEnd_le x le
  unfold pendingSourceExcess
  split
  · refine List.sum_le_sum fun c _ => ?_
    cases x.state.validators.data[c.sourceIndex.toNat]? with
    | none => exact Nat.le_refl _
    | some v =>
      dsimp only
      split_ifs with one two
      · exact Nat.le_refl _
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at one two
        exact absurd ⟨one.1, by omega⟩ two
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The sweep budget of the partial withdrawals grows with the window. -/
private theorem partialSweepBudget_le (le : high ≤ high') :
    partialSweepBudget (config := config) x high ≤
      partialSweepBudget (config := config) x high' := by
  have last := horizonEnd_le x le
  unfold partialSweepBudget
  split
  · refine Nat.add_le_add (List.countP_mono_left fun w _ keep => ?_) ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at keep ⊢
      exact ⟨by omega, keep.2⟩
    · split_ifs
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      · omega
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The consolidation carry due in the window grows with the window. -/
private theorem dueConsolidationCarry_le (le : high ≤ high') :
    dueConsolidationCarry (config := config) x high ≤
      dueConsolidationCarry (config := config) x high' := by
  have last := horizonEnd_le x le
  unfold dueConsolidationCarry
  split_ifs <;> omega

/-- The largest exit stake of two adjacent epochs grows with the window. -/
private theorem adjacentExitStake_le {h h' : Nat} (le : h ≤ h') :
    adjacentExitStake x h ≤ adjacentExitStake x h' := by
  unfold adjacentExitStake
  exact foldr_max_range_le _ (by omega)

/-- The growth room of an exit cohort grows with the window. -/
private theorem exitCohortGrowth_le (le : high ≤ high') :
    exitCohortGrowth x high ≤ exitCohortGrowth x high' := by
  unfold exitCohortGrowth
  exact foldl_max_range_le _ (Nat.succ_le_succ (horizonEnd_le x le))

/-- The guard of a window from `x` splits the epochs before Electra of a shorter window. -/
private theorem forkSplit_of_guard (le : high ≤ high')
    (guard : aprioriGuardAtWith config gloas x high') :
    ForkSplit (driftHorizon x high) (driftHorizon x high') (preElectraEpochs config x high)
      (preElectraEpochs config x high') := by
  have longer := driftHorizon_le x le
  unfold aprioriGuardAtWith at guard
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, cross⟩ := guard
  unfold ForkSplit
  unfold preElectraEpochs at cross ⊢
  by_cases early : x.fork < .pectra
  · by_cases first : x.fork < .altair
    · simp only [early, first, ↓reduceIte] at cross
      omega
    · by_cases before : (getCurrentEpoch x.state).toNat < config.ELECTRA_FORK_EPOCH.toNat
      · simp only [early, first, before, ↓reduceIte] at cross ⊢
        omega
      · simp only [early, first, before, ↓reduceIte] at cross
        omega
  · simp [early]

/-- The guard of a window from `x` holds for every shorter window from `x`.

It holds with or without the churns of Gloas. -/
theorem aprioriGuardAtWith_anti (le : high ≤ high')
    (guard : aprioriGuardAtWith config gloas x high') : aprioriGuardAtWith config gloas x high := by
  have fork := forkSplit_of_guard gloas x le guard
  have longer := driftHorizon_le x le
  unfold aprioriGuardAtWith at guard ⊢
  exact guard_anti longer fork (scheduledExitStake_le x longer) (duePartialWithdrawals_le x longer)
    (departureBudget_le (queueCarry_le x le) longer fork) guard

/-- The guard of a window from `x` holds for every shorter window from `x`, without Gloas. -/
theorem aprioriGuardAt_anti (le : high ≤ high') (guard : aprioriGuardAt config x high') :
    aprioriGuardAt config x high :=
  aprioriGuardAtWith_anti false x le guard

section Budgets

variable (le : high ≤ high')
  (fork : (preElectraEpochs config x high = 0 ∧ preElectraEpochs config x high' = 0) ∨
    (preElectraEpochs config x high = driftHorizon x high + 2 ∧
      preElectraEpochs config x high' = driftHorizon x high' + 2))

include le fork

/-- The floor of the shorter window is at least the floor of the longer one through its end. -/
private theorem floorAt_le {t : Nat} (inside : t ≤ driftHorizon x high + 2) :
    stakeFloorAtWith config gloas x high' t ≤ stakeFloorAtWith config gloas x high t := by
  have longer := driftHorizon_le x le
  unfold stakeFloorAtWith
  exact floor_le longer fork (scheduledExitStake_le x longer) (duePartialWithdrawals_le x longer)
    (departureBudget_le (queueCarry_le x le) longer fork) inside

/-- The departure budget of the shorter window is at most that of the longer one. -/
private theorem departureBudgetAt_le :
    departureBudgetAtWith (config := config) gloas x high ≤
      departureBudgetAtWith (config := config) gloas x high' :=
  departureBudget_le (queueCarry_le x le) (driftHorizon_le x le) fork

/-- The exits of the shorter window sum to at most those of the longer one. -/
private theorem exitFlows_le :
    ((List.range (driftHorizon x high + 1)).map
        (exitFlowAtWith (config := config) gloas x high)).sum ≤
      ((List.range (driftHorizon x high' + 1)).map
        (exitFlowAtWith (config := config) gloas x high')).sum := by
  have longer := driftHorizon_le x le
  exact sum_range_le _ _ (by omega) fun t lt =>
    exitFlow_le longer fork (Nat.le_refl t) (by omega) (by omega)

/-- The issuance of the shorter window is at most that of the longer one. -/
private theorem windowIssuance_le :
    windowIssuanceWith (config := config) gloas x high ≤
      windowIssuanceWith (config := config) gloas x high' := by
  have longer := driftHorizon_le x le
  unfold windowIssuanceWith
  refine sum_filter_range_le _ _ _ _ (by omega) fun t lt keep => ?_
  rcases fork with ⟨zero, zero'⟩ | ⟨full, full'⟩
  · refine ⟨by simp [zero'], Nat.mul_le_mul_left 2 (preset.epochIssuanceBeforeAltair_mono ?_)⟩
    exact ceiling_le longer (Or.inl ⟨zero, zero'⟩) (by omega)
  · simp only [full, decide_eq_true_eq] at keep
    omega

/-- The consolidation transfers of the shorter window are at most those of the longer one. -/
private theorem consolidationTransfers_le :
    consolidationTransfersWith (config := config) gloas x high ≤
      consolidationTransfersWith (config := config) gloas x high' := by
  have longer := driftHorizon_le x le
  unfold consolidationTransfersWith
  refine sum_filter_range_le _ _ _ _ (by omega) fun t lt keep => ?_
  rcases fork with ⟨zero, zero'⟩ | ⟨full, full'⟩
  · refine ⟨by simpa [zero, zero'] using keep, ?_⟩
    exact consolidationFlow_le longer (Or.inl ⟨zero, zero'⟩) (by omega)
  · simp only [full, decide_eq_true_eq] at keep
    omega

/-- The whistleblower allowance of the shorter window is at most that of the longer one. -/
private theorem whistleblowerAt_le :
    whistleblowerAllowanceAtWith (config := config) gloas x high ≤
      whistleblowerAllowanceAtWith (config := config) gloas x high' := by
  have longer := driftHorizon_le x le
  have allowance := whistleblower_le (preset := preset) (config := config) (gloas := gloas)
    (count := referenceCount x) (scheduled := scheduledActivationCount x)
    (pending := unassignedPreStake x) (carry := fundingCarry x)
    (inactive := exitedSlashableCount x) longer fork
  have issuance := windowIssuance_le gloas x le fork
  have flows := exitFlows_le gloas x le fork
  have same : 0 < preElectraEpochs config x high ↔ 0 < preElectraEpochs config x high' := by
    rcases fork with ⟨zero, zero'⟩ | ⟨full, full'⟩ <;> omega
  simp only [whistleblowerAllowanceAtWith]
  by_cases pos : 0 < preElectraEpochs config x high
  · simp only [pos, same.mp pos, ↓reduceIte]
    exact allowance
  · simp only [pos, mt same.mpr pos, ↓reduceIte]
    split_ifs
    · exact min_le_min allowance (Nat.div_le_div_right (by omega))
    · exact allowance

/-- The stake paid out in the shorter window is at most that of the longer one. -/
private theorem withdrawalBudget_le (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    withdrawalBudgetWith (config := config) gloas x high ≤
      withdrawalBudgetWith (config := config) gloas x high' := by
  have longer := driftHorizon_le x le
  have last := horizonEnd_le x le
  have endAt : horizonEnd x high = (getCurrentEpoch x.state).toNat + driftHorizon x high + 1 :=
    rfl
  unfold withdrawalBudgetWith
  refine Nat.add_le_add (duePartialWithdrawals_le x longer) ?_
  split_ifs with inWindow inWindow'
  · refine Nat.add_le_add_left ?_ _
    rcases fork with ⟨zero, zero'⟩ | ⟨full, full'⟩
    · rw [zero, zero']
      refine (Finset.sum_le_sum fun n member => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (Nat.le_refl _) (by omega)) fun _ _ _ => Nat.zero_le _)
      have range := Finset.mem_Ico.mp member
      exact exitFlow_le longer (Or.inl ⟨zero, zero'⟩) (Nat.le_refl _) (by omega) (by omega)
    · rw [Finset.Ico_eq_empty_of_le (by omega)]
      exact Nat.zero_le _
  · omega
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- The penalties of the shorter window are at most those of the longer one. -/
private theorem windowPenalties_le
    (pos : ∀ t < driftHorizon x high' + 2, 0 < stakeFloorAtWith config gloas x high' t) :
    windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) ≤
      windowPenaltiesWith (config := config) gloas x high' (driftHorizon x high' + 1) := by
  have longer := driftHorizon_le x le
  unfold windowPenaltiesWith
  refine sum_range_le _ _ (by omega) fun t lt => epochPenalty_le ?_
    (floorAt_le gloas x le fork (by omega)) (pos t (by omega))
  exact Nat.add_le_add_right (ceiling_le longer fork (by omega)) _

/-- The rounding budget of the shorter window is at most that of the longer one. -/
private theorem roundingBudget_le
    (pos : ∀ t < driftHorizon x high' + 2, 0 < stakeFloorAtWith config gloas x high' t)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    roundingBudgetWith (config := config) gloas x high ≤
      roundingBudgetWith (config := config) gloas x high' := by
  have losses := Nat.add_le_add_left (windowPenalties_le gloas x le fork pos) (startSlack x)
  have withdrawals := withdrawalBudget_le gloas x le fork delay
  have sweep := partialSweepBudget_le (config := config) x le
  have keys : finalKeyCount preset (referenceStake x) (referenceCount x)
        (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) ≤
      finalKeyCount preset (referenceStake x) (referenceCount x)
        (stakeCeilingAtWith config gloas x high' (driftHorizon x high' + 1)) :=
    finalKeyCount_le (last_le (driftHorizon_le x le) fork)
  have scaled := Nat.div_le_div_right (c := preset.downwardBand) losses
  unfold roundingBudgetWith
  refine Nat.mul_le_mul_left _ (min_le_min keys (min_le_min
    (Nat.div_le_div_right (by omega)) (min_le_min (by omega) (by omega))))

/-- The credits of the shorter window are at most those of the longer one. -/
private theorem creditBudget_le :
    creditBudgetWith (config := config) gloas x high ≤
      creditBudgetWith (config := config) gloas x high' := by
  have due := dueConsolidationCredits_le x (driftHorizon_le x le)
  have allowance := whistleblowerAt_le gloas x le fork
  have issuance := windowIssuance_le gloas x le fork
  have transfers := consolidationTransfers_le gloas x le fork
  unfold creditBudgetWith
  omega

/-- The activations of the shorter window are at most those of the longer one. -/
private theorem activationBudget_le :
    activationBudgetWith (config := config) gloas x high ≤
      activationBudgetWith (config := config) gloas x high' := by
  have flows := exitFlows_le gloas x le fork
  have same : 0 < preElectraEpochs config x high ↔ 0 < preElectraEpochs config x high' := by
    rcases fork with ⟨zero, zero'⟩ | ⟨full, full'⟩ <;> omega
  unfold activationBudgetWith
  by_cases pos : 0 < preElectraEpochs config x high
  · simp only [pos, same.mp pos, ↓reduceIte]
    omega
  · simp only [pos, mt same.mpr pos, ↓reduceIte]
    omega

/-- The gain budget of the shorter window is at most that of the longer one. -/
private theorem gainBudget_le
    (pos : ∀ t < driftHorizon x high' + 2, 0 < stakeFloorAtWith config gloas x high' t)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    gainBudgetWith (config := config) gloas x high ≤
      gainBudgetWith (config := config) gloas x high' := by
  have activations := activationBudget_le gloas x le fork
  have credits := creditBudget_le gloas x le fork
  have excess := pendingSourceExcess_le x le
  have rounding := roundingBudget_le gloas x le fork pos delay
  have carry := dueConsolidationCarry_le (config := config) x le
  unfold gainBudgetWith
  split_ifs <;> omega

/-- The edge load of the shorter window is at most that of the longer one. -/
private theorem windowEdgeLoad_le :
    windowEdgeLoadWith (config := config) gloas x high ≤
      windowEdgeLoadWith (config := config) gloas x high' := by
  have longer := driftHorizon_le x le
  have exits := exitFlow_le (preset := preset) (config := config) (gloas := gloas)
    (count := referenceCount x) (scheduled := scheduledActivationCount x)
    (pending := unassignedPreStake x) (carry := fundingCarry x)
    (inactive := exitedSlashableCount x) (funded := fundedStake x + previousOnlyStake x)
    longer fork longer (by omega) (by omega)
  have exits' := exitFlow_le (preset := preset) (config := config) (gloas := gloas)
    (count := referenceCount x) (scheduled := scheduledActivationCount x)
    (pending := unassignedPreStake x) (carry := fundingCarry x)
    (inactive := exitedSlashableCount x) (funded := fundedStake x + previousOnlyStake x)
    longer fork (Nat.add_le_add_right longer 1) (Nat.le_refl _) (Nat.le_refl _)
  have consolidations := consolidationFlow_le (preset := preset) (config := config)
    (gloas := gloas) (count := referenceCount x) (scheduled := scheduledActivationCount x)
    (pending := unassignedPreStake x) (carry := fundingCarry x)
    (inactive := exitedSlashableCount x) (funded := fundedStake x + previousOnlyStake x)
    longer fork (t := driftHorizon x high) (t' := driftHorizon x high') (by omega)
  have consolidations' := consolidationFlow_le (preset := preset) (config := config)
    (gloas := gloas) (count := referenceCount x) (scheduled := scheduledActivationCount x)
    (pending := unassignedPreStake x) (carry := fundingCarry x)
    (inactive := exitedSlashableCount x) (funded := fundedStake x + previousOnlyStake x)
    longer fork (t := driftHorizon x high + 1) (t' := driftHorizon x high' + 1) (Nat.le_refl _)
  unfold windowEdgeLoadWith
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le_max
    (Nat.add_le_add exits consolidations) (Nat.add_le_add exits' consolidations'))) _

end Budgets

/-- Under the guard of a window from `x`, a shorter window has at most the drift of that window.

It holds with or without the churns of Gloas. -/
theorem driftWith_mono (le : high ≤ high') (guard : aprioriGuardAtWith config gloas x high') :
    driftWith (config := config) gloas x high ≤ driftWith (config := config) gloas x high' := by
  have shorter := aprioriGuardAtWith_anti gloas x le guard
  have fork := forkSplit_of_guard gloas x le guard
  have longer := driftHorizon_le x le
  have clauses := guard
  unfold aprioriGuardAtWith at clauses
  obtain ⟨-, -, -, -, -, -, -, -, -, delay, -, pos, -, -⟩ := clauses
  have departures := departureBudgetAt_le gloas x le fork
  have partials := duePartialWithdrawals_le x longer
  have scheduled := scheduledExitStake_le x longer
  have penalties := windowPenalties_le gloas x le fork pos
  have rounding := roundingBudget_le gloas x le fork pos delay
  have gains := gainBudget_le gloas x le fork pos delay
  have adjacent := adjacentExitStake_le x longer
  have growth := exitCohortGrowth_le x le
  have edge := windowEdgeLoad_le gloas x le fork
  unfold driftWith
  simp only [shorter, guard, ↓reduceIte]
  omega

/-- Under the guard of a window from `x`, a shorter window has at most the drift of that window.

It is the form without Gloas. -/
theorem drift_mono (le : high ≤ high') (guard : aprioriGuardAt config x high') :
    drift (config := config) x high ≤ drift (config := config) x high' :=
  driftWith_mono false x le guard

end

end EthLib.Consensus.DirectSafety.Apriori
