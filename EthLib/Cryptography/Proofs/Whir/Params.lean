module

public import EthLib.Cryptography.Whir.Params

/-!
# Proofs: WHIR parameter derivation and level geometry

Every admitted WHIR shape derives a valid configuration with matching level lists.

The residual variable count stays at most the residual cap of 5.
-/

@[expose] public section

namespace EthLib.Cryptography.Whir

/-- Every admitted shape in the 4 x 15 grid derives a configuration without error. -/
private theorem all_admittedShapes_deriveConfig_isOk :
    admittedShapes.all (fun s => (deriveConfig s.1 s.2).isOk) = true := by
  decide

/-- A tabulated query lookup succeeds only inside the admitted grid bounds. -/
private theorem whirQueries_bounds {logN logInvRate : Nat} {qs : List Nat}
    (h : whirQueries logN logInvRate = some qs) :
    MIN_STACKED_LOG ≤ logN ∧ logN ≤ MAX_STACKED_LOG ∧
      MIN_LOG_INV_RATE ≤ logInvRate ∧ logInvRate ≤ MAX_LOG_INV_RATE := by
  unfold whirQueries at h
  split at h
  · assumption
  · contradiction

/-- The ladder recursion keeps folds within remaining variables and rates matched to folds.

On exit, at most 5 residual variables remain. -/
private theorem deriveLadder_invariant (fuel remaining prevFold prevRate reduction : Nat)
    (hfuel : remaining ≤ fuel) :
    let res := deriveLadder fuel remaining prevFold prevRate reduction
    res.1.sum ≤ remaining ∧ remaining - res.1.sum ≤ RESIDUAL_MAX_LOG ∧
      res.2.length = res.1.length := by
  induction fuel generalizing remaining prevFold prevRate reduction with
  | zero =>
    -- With zero fuel, `remaining` must be zero, so no further levels are needed.
    have hrem : remaining = 0 := Nat.le_zero.mp hfuel
    subst hrem
    simp [deriveLadder, RESIDUAL_MAX_LOG]
  | succ fuel ih =>
    unfold deriveLadder
    split
    · next hle =>
      simp [hle]
    · next hgt =>
      -- Each step folds at least 1 variable (in fact 4), preserving `remaining ≤ fuel`.
      have hstep : remaining - min SUBSEQUENT_FOLDING_FACTOR remaining ≤ fuel := by
        simp only [RESIDUAL_MAX_LOG, SUBSEQUENT_FOLDING_FACTOR] at hgt ⊢
        omega
      have ⟨hsum, hres, hlen⟩ :=
        ih (remaining - min SUBSEQUENT_FOLDING_FACTOR remaining)
          (min SUBSEQUENT_FOLDING_FACTOR remaining)
          (prevRate + prevFold - reduction)
          RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR hstep
      dsimp only at hsum hres hlen ⊢
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · simp only [List.sum_cons]
        omega
      · simp only [List.length_cons, hlen]

/-- Every derived configuration has at least one fold (level 0). -/
private theorem deriveConfig_folds_ne_nil {logN logInvRate : Nat} {c : WhirConfig}
    (h : deriveConfig logN logInvRate = .ok c) : c.folds ≠ [] := by
  unfold deriveConfig at h
  cases hq : whirQueries logN logInvRate with
  | none => simp [hq, bind, Except.bind] at h
  | some qs =>
    simp only [hq, bind, Except.bind] at h
    split at h
    · cases h
      simp
    · contradiction

/-- Every admitted shape derives a configuration; checked over the 60 shapes. -/
theorem deriveConfig_ok {logN logInvRate : Nat} (h : (logN, logInvRate) ∈ admittedShapes) :
    ∃ c, deriveConfig logN logInvRate = .ok c := by
  have hok := List.all_eq_true.mp all_admittedShapes_deriveConfig_isOk (logN, logInvRate) h
  cases hc : deriveConfig logN logInvRate with
  | ok c => exact ⟨c, rfl⟩
  | error e => simp [hc, Except.isOk, Except.toBool] at hok

/-- A derived configuration has matching level lists and at most 5 residual variables. -/
theorem deriveConfig_shape {logN logInvRate : Nat} {c : WhirConfig}
    (h : deriveConfig logN logInvRate = .ok c) :
    c.folds.sum ≤ logN ∧ logN - c.folds.sum ≤ RESIDUAL_MAX_LOG ∧
      c.logInvRates.length = c.folds.length ∧ c.queries.length = c.folds.length := by
  unfold deriveConfig at h
  cases hq : whirQueries logN logInvRate with
  | none => simp [hq, bind, Except.bind] at h
  | some qs =>
    have hbounds := whirQueries_bounds hq
    simp only [hq, bind, Except.bind] at h
    split at h
    · next hlen =>
      cases h
      -- Combine level 0's fold of 6 with the loop invariant on the remaining variables.
      have hinv := deriveLadder_invariant logN (logN - INITIAL_FOLDING_FACTOR)
        INITIAL_FOLDING_FACTOR logInvRate RS_DOMAIN_INITIAL_REDUCTION_FACTOR (Nat.sub_le _ _)
      dsimp only at hinv ⊢
      obtain ⟨hsum, hres, hrlen⟩ := hinv
      simp only [List.sum_cons, List.length_cons] at hlen ⊢
      have h6 : INITIAL_FOLDING_FACTOR ≤ logN := by
        simp only [MIN_STACKED_LOG, INITIAL_FOLDING_FACTOR] at hbounds ⊢
        omega
      refine ⟨by omega, by omega, by omega, hlen⟩
    · contradiction

/-- An admitted shape has at least one level. -/
theorem levelsOf_ne_nil {logN logInvRate : Nat} (h : (logN, logInvRate) ∈ admittedShapes) :
    levelsOf logN logInvRate ≠ [] := by
  obtain ⟨c, hc⟩ := deriveConfig_ok h
  have hne := deriveConfig_folds_ne_nil hc
  obtain ⟨-, -, hrlen, hqlen⟩ := deriveConfig_shape hc
  -- All three level lists are non-empty, so `buildLevels` emits at least level 0.
  cases hf : c.folds with
  | nil => exact absurd hf hne
  | cons f fs =>
    cases hr : c.logInvRates with
    | nil => simp [hf, hr] at hrlen
    | cons r rs =>
      cases hq : c.queries with
      | nil => simp [hf, hq] at hqlen
      | cons q qs =>
        simp [levelsOf, hc, hf, hr, hq, buildLevels]

end EthLib.Cryptography.Whir
