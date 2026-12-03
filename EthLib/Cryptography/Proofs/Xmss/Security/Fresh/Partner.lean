module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.SliceSteps

/-!
# Fresh leanXMSS proof: selection partners and the accounting

L12 (`prEvent_sel_le`), L13 (`expect_Phi_le`), L15 (`theta_lt_one`, `expect_V_le`,
`expect_VH_le`) and L16 (`accounting_le`).

L15 runs at each table: the cells and codeword cells of a slice are Bernoulli trials with rate
`p` (`countsTrials`), so the local copy of VCVio's Wald identities applies, and the reserve
`V H / p` is bounded on each path by L14, the cap and AM-GM (`reserve_le`). The constants are
compared as real numbers, with the exact codeword count.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

-- Membership in these sets must not unfold: `Finset.univ` over `Message × Randomness` has
-- `2^384` elements, over `HashOutput` `2^256`.
attribute [local irreducible] Slice.cells Slice.codewordCells Slice.K acceptedAnswers

/-! ## The constants as real numbers -/

/-- `p`, as a real number: `|C| / N`. -/
@[irreducible] noncomputable def rateR : ℝ := (323504418562481994618807509487594 : ℝ) / 2 ^ 128

/-- `kappa = 2^-40`, as a real number. -/
@[irreducible] noncomputable def kappaR : ℝ := (2 : ℝ)⁻¹ ^ 40

theorem rateR_pos : 0 < rateR := by unfold rateR; positivity

theorem rateR_lt_one : rateR < 1 := by unfold rateR; norm_num

theorem kappaR_pos : 0 < kappaR := by unfold kappaR; positivity

theorem codewordRate_eq_ofReal : codewordRate = ENNReal.ofReal rateR := by
  have h1 : ENNReal.ofReal rateR =
      ENNReal.ofReal (323504418562481994618807509487594 : ℝ) / ENNReal.ofReal (2 ^ 128) := by
    unfold rateR
    exact ENNReal.ofReal_div_of_pos (by positivity)
  rw [h1, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, codewordRate, codeword_card, digestCount]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

theorem one_sub_codewordRate : 1 - codewordRate = ENNReal.ofReal (1 - rateR) := by
  rw [codewordRate_eq_ofReal, ENNReal.ofReal_sub _ rateR_pos.le, ENNReal.ofReal_one]

theorem kappa_eq_ofReal : kappa = ENNReal.ofReal kappaR := by
  unfold kappaR
  rw [kappa, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

theorem digestCount_eq_ofReal : digestCount = ENNReal.ofReal (2 ^ 128) := by
  rw [digestCount, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  norm_cast

/-- The numerator of `theta'`, as a real function of the cap. -/
noncomputable def thetaNum (q : ℝ) : ℝ :=
  (2 - rateR + 3 / 2 * kappaR) * q + (1 + 3 / (2 * kappaR)) * ((1 - rateR) / rateR)

theorem theta_mul_digestCount (q' : Nat) :
    theta q' * digestCount = ENNReal.ofReal (thetaNum q') := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have h2 : (2 : ℝ≥0∞) - codewordRate = ENNReal.ofReal (2 - rateR) := by
    rw [codewordRate_eq_ofReal, ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_ofNat]
  have h32 : (3 / 2 : ℝ≥0∞) * kappa = ENNReal.ofReal (3 / 2 * kappaR) := by
    rw [kappa_eq_ofReal, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hc2 : (1 + 3 / (2 * kappa) : ℝ≥0∞) = ENNReal.ofReal (1 + 3 / (2 * kappaR)) := by
    rw [kappa_eq_ofReal, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hr : (1 - codewordRate) / codewordRate = ENNReal.ofReal ((1 - rateR) / rateR) := by
    rw [one_sub_codewordRate, codewordRate_eq_ofReal, ENNReal.ofReal_div_of_pos hp]
  have hN : digestCount ≠ 0 := by simp [digestCount]
  have hNT : digestCount ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [theta, ENNReal.div_mul_cancel hN hNT, mul_div_assoc, hr, hc2, h32, h2, ← ENNReal.ofReal_natCast q',
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by nlinarith) (by positivity),
    ← ENNReal.ofReal_add (by nlinarith [mul_pos hp hk]) (by positivity), thetaNum]
  congr 1
  ring

/-- L15: `theta' < 1` below the trivial range. -/
theorem theta_lt_one (q' : Nat) (hq : q' < 2 ^ 127) : theta q' < 1 := by
  have hN : digestCount ≠ 0 := by simp [digestCount]
  have hNT : digestCount ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_lt_mul_iff_left hN hNT, one_mul, theta_mul_digestCount, digestCount_eq_ofReal,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hq' : (q' : ℝ) + 1 ≤ 2 ^ 127 := by exact_mod_cast hq
  have hc : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by
    have : rateR < 1 := rateR_lt_one
    have : 0 < kappaR := kappaR_pos
    linarith
  have hmono : thetaNum q' ≤ thetaNum (2 ^ 127 - 1) := by
    unfold thetaNum
    have := mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ 2 ^ 127 - 1 by linarith) hc
    linarith
  refine hmono.trans_lt ?_
  unfold thetaNum rateR kappaR
  norm_num

/-! ## Expectations -/

theorem expect_mono_of_support {α : Type} (mx : ProbComp α) {f f' : α → ℝ≥0∞}
    (h : ∀ z ∈ support mx, f z ≤ f' z) : expect mx f ≤ expect mx f' := by
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support mx
  · exact mul_le_mul_right (h z hz) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hz]

theorem expect_add {α : Type} (mx : ProbComp α) (f f' : α → ℝ≥0∞) :
    expect mx (fun z => f z + f' z) = expect mx f + expect mx f' := by
  simp only [expect, mul_add, tsum_add]

theorem expect_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expect mx (fun z => c * f z) = c * expect mx f := by
  simp only [expect, ← ENNReal.tsum_mul_left, mul_left_comm]

/-- Expectation commutes with finite sums. -/
theorem expect_sum {α ι : Type} (mx : ProbComp α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect mx (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, expect mx (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- A bound on every outcome bounds the expectation. -/
theorem expect_le_const {α : Type} (mx : ProbComp α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ z ∈ support mx, f z ≤ c) : expect mx f ≤ c :=
  (expect_mono_of_support mx h).trans (tsum_prEvent_mul_of_const_on_support mx fun _ _ => rfl).le

variable (A : Adversary)

/-- A bound `E[f] ≤ c E[h]` at every table holds for `G2`. -/
theorem expect_G2_le (f h : Outcome → ℝ≥0∞) (c : ℝ≥0∞)
    (hg : ∀ g, expect (run2 A g) (fun z => f (g, z)) ≤ c * expect (run2 A g) (fun z => h (g, z))) :
    expect (G2 A) f ≤ c * expect (G2 A) h := by
  rw [expect_G2, expect_G2, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun g => ?_
  rw [mul_left_comm]
  gcongr
  exact hg g

/-! ## L15: Wald's identities on a slice -/

/-- The cells and codeword cells of a slice move as Bernoulli trials with rate `p`: a cold cell of
`a` before `a` is requested is one more cell, and a codeword cell with probability `p`. -/
theorem countsTrials (g : Table) (a : LeafIndex) :
    BernoulliMoment.CountsTrialsUncapped (impl2 g) (fun q => (q.1.slice g a).n)
      (fun q => (q.1.slice g a).V) rateR := by
  intro t q
  by_cases hcold : ∃ x, t = .inl (.inr x) ∧ ColdCell g q.1 a x
  · right
    obtain ⟨x, rfl, hsnap, hc, u, rfl⟩ := hcold
    have hu : q.1.slice g a u = none := by
      simp only [RunState.slice, hsnap, Option.getD_none]
      exact hc
    rw [impl2_encoding g a u q hc]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [prEvent_map, ← codewordRate_eq_ofReal, ← prEvent_accepted]
      refine prEvent_congr _ _ _ fun v => ?_
      beta_reduce
      rw [slice_cacheQuery_self g a u q.1 hsnap, Slice.V_update _ hu, mem_acceptedAnswers]
      by_cases h : IsCodewordDigest (truncateHash v) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero]
        exact ⟨fun hh => by omega, fun hh => hh.elim⟩
    · rw [support_map] at hz
      obtain ⟨v, -, rfl⟩ := hz
      beta_reduce
      rw [slice_cacheQuery_self g a u q.1 hsnap, Slice.n_update _ hu, Slice.V_update _ hu]
      refine ⟨rfl, ?_⟩
      by_cases h : IsCodewordDigest (truncateHash v) = true
      · exact Or.inl (by simp only [h, ↓reduceIte])
      · exact Or.inr (by simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero])
  · left
    intro z hz
    have h := impl2_slice g a t q (fun x hx hcc => hcold ⟨x, hx, hcc⟩) z hz
    exact ⟨congrArg Slice.n h, congrArg Slice.V h⟩

/-- L15 at a table: `E[V] ≤ p E[n]`. -/
theorem run2_V_le (g : Table) (a : LeafIndex) :
    expect (run2 A g) (fun z => ((z.2.1.slice g a).V : ℝ≥0∞)) ≤
      codewordRate * expect (run2 A g) (fun z => ((z.2.1.slice g a).n : ℝ≥0∞)) := by
  have h := (countsTrials g a).run_successes_le (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init)
  simp only [RunState.slice_init, Slice.n_empty, Slice.V_empty, Nat.cast_zero, mul_zero,
    add_zero, zero_add] at h
  rw [codewordRate_eq_ofReal]
  exact h

/-- L15 at a table: the centered second moment, `E[(V/p - n)^2] ≤ ((1 - p)/p) E[n]`. -/
theorem run2_sq_le (g : Table) (a : LeafIndex) :
    expect (run2 A g) (fun z => ENNReal.ofReal
        ((((z.2.1.slice g a).V : ℝ) / rateR - (z.2.1.slice g a).n) ^ 2)) ≤
      ENNReal.ofReal ((1 - rateR) / rateR) *
        expect (run2 A g) (fun z => ((z.2.1.slice g a).n : ℝ≥0∞)) := by
  have h := (countsTrials g a).run_centered_sq_le rateR_pos (advPrime A (publicKeyOfRest g.rest))
    (RunState.init, Ghost.init)
  simp only [RunState.slice_init, Slice.n_empty, Slice.V_empty, Nat.cast_zero, mul_zero,
    add_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, zero_add] at h
  exact h


/-- The algebra of L15: with `delta = V/p - n`, the reserve `V (n + V (1-p)/p) / p` is
`(2-p) n^2 + (3-2p) n delta + (1-p) delta^2`, and AM-GM splits the cross term with `kappa`. -/
theorem reserve_le_real (p κ n V q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hk : 0 < κ) (hn : 0 ≤ n)
    (hnq : n ≤ q) :
    V * (n + V * (1 - p) / p) / p ≤
      (2 - p + 3 / 2 * κ) * q * n + (1 + 3 / (2 * κ)) * (V / p - n) ^ 2 := by
  set δ := V / p - n with hδ
  have hV : V = p * (n + δ) := by rw [hδ]; field_simp; ring
  have hL : V * (n + V * (1 - p) / p) / p =
      (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2 := by
    rw [hV]; field_simp; ring
  have hX : 2 * n * δ ≤ κ * n ^ 2 + δ ^ 2 / κ := by
    have h0 : 0 ≤ (κ * n - δ) ^ 2 / κ := by positivity
    have e : (κ * n - δ) ^ 2 / κ = κ * n ^ 2 - 2 * n * δ + δ ^ 2 / κ := by field_simp; ring
    linarith
  have hK : 0 ≤ κ * n ^ 2 + δ ^ 2 / κ := by positivity
  have h3 : (3 - 2 * p) * n * δ ≤ 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) := by
    have e : (3 - 2 * p) * n * δ = (3 / 2 - p) * (2 * n * δ) := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 3 / 2 - p)
    have h2 : (3 / 2 - p) * (κ * n ^ 2 + δ ^ 2 / κ) ≤ 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) := by
      nlinarith
    linarith
  have hq : (2 - p + 3 / 2 * κ) * n ^ 2 ≤ (2 - p + 3 / 2 * κ) * q * n := by
    have h1 : n ^ 2 ≤ q * n := by nlinarith
    have hc : 0 ≤ 2 - p + 3 / 2 * κ := by linarith
    have := mul_le_mul_of_nonneg_left h1 hc
    linarith
  have hδ2 : (1 - p) * δ ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  rw [hL]
  calc (2 - p) * n ^ 2 + (3 - 2 * p) * n * δ + (1 - p) * δ ^ 2
      ≤ (2 - p) * n ^ 2 + 3 / 2 * (κ * n ^ 2 + δ ^ 2 / κ) + δ ^ 2 := by linarith
    _ = (2 - p + 3 / 2 * κ) * n ^ 2 + (1 + 3 / (2 * κ)) * δ ^ 2 := by field_simp; ring
    _ ≤ _ := by linarith

/-- L15 on one path: the reserve is at most `(2 - p + 3/2 kappa) q'` per cell plus
`(1 + 3/(2 kappa))` times the squared centered count. -/
theorem reserve_le (sl : Slice) (q : ℕ) (hn : sl.n ≤ q) :
    (sl.V : ℝ≥0∞) * sl.H / codewordRate ≤
      ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q) * sl.n +
        ENNReal.ofReal (1 + 3 / (2 * kappaR)) *
          ENNReal.ofReal (((sl.V : ℝ) / rateR - sl.n) ^ 2) := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have h1p : 0 ≤ 1 - rateR := by linarith
  have hV : (0 : ℝ) ≤ sl.V := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ sl.n := Nat.cast_nonneg _
  calc (sl.V : ℝ≥0∞) * sl.H / codewordRate
      ≤ (sl.V : ℝ≥0∞) * (sl.n + sl.V * (1 - codewordRate) / codewordRate) / codewordRate := by
        gcongr
        exact Slice.H_le sl
    _ = ENNReal.ofReal ((sl.V : ℝ) * (sl.n + sl.V * (1 - rateR) / rateR) / rateR) := by
        rw [one_sub_codewordRate, codewordRate_eq_ofReal, ← ENNReal.ofReal_natCast sl.V,
          ← ENNReal.ofReal_natCast sl.n, ← ENNReal.ofReal_mul hV,
          ← ENNReal.ofReal_div_of_pos hp, ← ENNReal.ofReal_add hn0 (by positivity),
          ← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_div_of_pos hp]
    _ ≤ ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q * sl.n +
          (1 + 3 / (2 * kappaR)) * ((sl.V : ℝ) / rateR - sl.n) ^ 2) :=
        ENNReal.ofReal_le_ofReal (reserve_le_real rateR kappaR sl.n sl.V q hp hp1 hk hn0
          (by exact_mod_cast hn))
    _ = _ := by
        have hc1 : 0 ≤ (2 - rateR + 3 / 2 * kappaR) * (q : ℝ) := by
          have : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by linarith
          positivity
        rw [ENNReal.ofReal_add (mul_nonneg hc1 hn0) (by positivity), ENNReal.ofReal_mul hc1,
          ENNReal.ofReal_mul (p := 1 + 3 / (2 * kappaR)) (by positivity), ENNReal.ofReal_natCast]

/-- L15: Wald's identity for the codeword cells of a slice. -/
theorem expect_V_le (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞)) ≤
      codewordRate * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) :=
  expect_G2_le A _ _ _ fun g => run2_V_le A g a

/-- A cell count of a reachable outcome is at most the cap. -/
theorem n_le_cap (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) : ∀ z ∈ support (G2 A), (Outcome.slice z a).n ≤ q' := by
  intro z hz
  have h := probes_add_targetQueries_add_cells_le A q' hcap z hz
  have h1 : (Outcome.slice z a).n ≤ ∑ b, (Outcome.slice z b).n :=
    Finset.single_le_sum (f := fun b => (Outcome.slice z b).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  omega

/-- L15: the second moment bounds the compensated reserve by `theta'` per cell. -/
theorem expect_VH_le (q' : Nat) (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q')
    (a : LeafIndex) :
    expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate ≤
      theta q' * digestCount * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) := by
  have hp : 0 < rateR := rateR_pos
  have hp1 : rateR < 1 := rateR_lt_one
  have hk : 0 < kappaR := kappaR_pos
  have hsq := expect_G2_le A (fun z => ENNReal.ofReal
      ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2))
    (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) _ fun g => run2_sq_le A g a
  set En := expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞))
  calc expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate
      = expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H /
          codewordRate) := by
        simp only [div_eq_mul_inv]
        rw [expect_mul_const]
    _ ≤ expect (G2 A) (fun z => ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') *
          (Outcome.slice z a).n + ENNReal.ofReal (1 + 3 / (2 * kappaR)) *
          ENNReal.ofReal ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2)) :=
        expect_mono_of_support _ fun z hz => reserve_le _ q' (n_le_cap A q' hcap a z hz)
    _ = ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') * En +
          ENNReal.ofReal (1 + 3 / (2 * kappaR)) * expect (G2 A) (fun z => ENNReal.ofReal
            ((((Outcome.slice z a).V : ℝ) / rateR - (Outcome.slice z a).n) ^ 2)) := by
        rw [expect_add, expect_const_mul, expect_const_mul]
    _ ≤ ENNReal.ofReal ((2 - rateR + 3 / 2 * kappaR) * q') * En +
          ENNReal.ofReal (1 + 3 / (2 * kappaR)) * (ENNReal.ofReal ((1 - rateR) / rateR) * En) := by
        gcongr
    _ = ENNReal.ofReal (thetaNum q') * En := by
        have hc1 : 0 ≤ (2 - rateR + 3 / 2 * kappaR) * (q' : ℝ) := by
          have : 0 ≤ 2 - rateR + 3 / 2 * kappaR := by linarith
          positivity
        have hr : 0 ≤ (1 - rateR) / rateR := div_nonneg (by linarith) hp.le
        rw [thetaNum, ENNReal.ofReal_add hc1 (by positivity),
          ENNReal.ofReal_mul (p := 1 + 3 / (2 * kappaR)) (by positivity)]
        ring
    _ = theta q' * digestCount * En := by rw [theta_mul_digestCount]

/-! ## L12 and L13: selection partners -/

/-- L12: `Sel_a` costs the partnered weight and the stopped fresh rate. -/
theorem prEvent_sel_le (a : LeafIndex) :
    Pr{let z ← G2 A}[Run.sel z.2 a] ≤
      expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
        expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
          (codewordRate * digestCount) := by
  sorry

/-- L13: the compensated potential bounds the expected partnered weight. -/
theorem expect_Phi_le (a : LeafIndex) :
    digestCount * expect (G2 A) (fun z => (Outcome.slice z a).Phi) ≤
      expect (G2 A) (fun z => ((Outcome.slice z a).V : ℝ≥0∞) * (Outcome.slice z a).H) /
        codewordRate := by
  sorry

/-! ## L16: accounting -/

/-- L16, in expectation: probes, cold target queries and `(1 + theta')` per cell cost `2q'/N`. -/
theorem accounting_le (q' : Nat) (hq : q' < 2 ^ 127)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') :
    expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount +
        expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
        ∑ a, (1 + theta q') * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) /
          digestCount ≤
      ((2 * q' : Nat) : ℝ≥0∞) / digestCount := by
  have h2 : 1 + theta q' ≤ 2 := by
    have := theta_lt_one q' hq
    calc 1 + theta q' ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  have hpath : expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞) + z.2.2.2.targetQueries +
      2 * ∑ a, ((Outcome.slice z a).n : ℝ≥0∞)) ≤ ((2 * q' : Nat) : ℝ≥0∞) :=
    expect_le_const _ fun z hz => by
      have h := probes_add_targetQueries_add_cells_le A q' hcap z hz
      exact_mod_cast h
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← add_mul, ← add_mul]
  refine mul_le_mul_left (le_trans ?_ hpath) _
  rw [expect_add, expect_add, expect_const_mul, expect_sum, Finset.mul_sum]
  gcongr with a

end XmssSecurity.Fresh
