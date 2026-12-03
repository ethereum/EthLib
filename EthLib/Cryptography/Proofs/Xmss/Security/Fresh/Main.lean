module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Keygen
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Partner

/-!
# Fresh leanXMSS proof: the assembled bound

The own-query bound `(2q + 344) / 2^128` from the statements L0 to L16.

The capped bound `(2q + 634) / 2^128` follows as a corollary.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-- Expectation is monotone in the observation. -/
theorem expect_mono {α : Type} (mx : ProbComp α) {f f' : α → ℝ≥0∞} (h : ∀ z, f z ≤ f' z) :
    expect mx f ≤ expect mx f' :=
  tsum_le_tsum fun z => mul_le_mul_right (h z) _

/-- The number of digests is not zero. -/
theorem digestCount_ne_zero : digestCount ≠ 0 := by
  simp [digestCount]

/-- The number of digests is finite. -/
theorem digestCount_ne_top : digestCount ≠ ⊤ :=
  ENNReal.natCast_ne_top _

/-- L8: a clean win of `G2` sets `Hit` or some `Sel_a`.

The link lemma turns the accepted verification into a covered replay.

The classification reads that replay. -/
theorem win_imp_hit_or_sel (A : Adversary) :
    ∀ z ∈ support (G2 A), Run.win z.2 → ¬Run.bad z.2 → Run.hit z.2 ∨ ∃ a, Run.sel z.2 a := by
  intro z hz hwin hbad
  simp only [G2, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨g, -, r, hr, rfl⟩ := hz
  have hv : r.1.2 = true := by
    simp only [Run.win, winOf, Bool.and_eq_true] at hwin
    exact hwin.2
  exact hit_or_sel_of_verifierReplays A g r hr hbad hwin
    (verifierReplays_of_verified A g r hr hv)

/-- The corollary of L12 to L15: `Sel_a` costs `(1 + theta')` per cell of `bd(a)`. -/
theorem prEvent_sel_le_theta (A : Adversary) (q' : Nat)
    (hcap : ∀ pk, IsQueryBoundP (advPrime A pk) IsAdvHash q') (a : LeafIndex) :
    Pr{let z ← G2 A}[Run.sel z.2 a] ≤
      (1 + theta q') * expect (G2 A) (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) / digestCount := by
  set En := expect (G2 A) fun z => ((Outcome.slice z a).n : ℝ≥0∞)
  have hp0 := codewordRate_ne_zero
  have hpT : codewordRate ≠ ⊤ := ne_top_of_lt codewordRate_lt_one
  -- The partnered weight: `N E[Phi] <= E[V H] / p <= theta' N E[n]`, so `E[Phi] <= theta' E[n]`.
  have hPhi : expect (G2 A) (fun z => (Outcome.slice z a).Phi) ≤ theta q' * En := by
    have h := (expect_Phi_le A a).trans (expect_VH_le A q' hcap a)
    rw [mul_comm (theta q'), mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_right digestCount_ne_zero digestCount_ne_top).1 h
  -- The fresh rate: `E[|S|] <= E[V] <= p E[n]`.
  have hS : expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) ≤ codewordRate * En :=
    (expect_mono _ fun z => by exact_mod_cast Slice.card_S_le_V _).trans (expect_V_le A a)
  calc Pr{let z ← G2 A}[Run.sel z.2 a]
      ≤ expect (G2 A) (fun z => (Outcome.slice z a).Phi) / digestCount +
          expect (G2 A) (fun z => ((Outcome.slice z a).S.card : ℝ≥0∞)) /
            (codewordRate * digestCount) := prEvent_sel_le A a
    _ ≤ theta q' * En / digestCount + codewordRate * En / (codewordRate * digestCount) :=
        add_le_add (ENNReal.div_le_div_right hPhi _) (ENNReal.div_le_div_right hS _)
    _ = (1 + theta q') * En / digestCount := by
        rw [ENNReal.mul_div_mul_left _ _ hp0 hpT, ← ENNReal.add_div, add_mul, one_mul, add_comm]

/-- The own-query bound.

An adversary with at most `q` hash queries forges with probability at most `(2q + 344) / 2^128`.
-/
theorem forgeAdvantage_le_of_adversaryBound
    (q : Nat) (adversary : Adversary)
    (hadv : ∀ publicKey, IsQueryBoundP (adversary.main publicKey) IsAdvHash q) :
    forgeAdvantage Concrete.scheme adversary ≤
      ((2 * q + 344 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
  by_cases hq : q + 172 < 2 ^ 127
  · have hcap := advPrime_isQueryBoundP adversary q hadv
    set G := G2 adversary
    set θ := theta (q + 172)
    -- L0, L1, L3, L4a: the forgery advantage is the win of `G1o`.
    rw [forgeAdvantage_eq_G0, G0_false_eq_G0_true, G0_true_eq_G1, G1_eq_G1o]
    -- L8 with the union bound: a clean win is `Hit` or some `Sel_a`.
    have hclean : Pr{let z ← G}[Run.win z.2 ∧ ¬Run.bad z.2] ≤
        Pr{let z ← G}[Run.hit z.2] + ∑ a, Pr{let z ← G}[Run.sel z.2 a] :=
      (prEvent_mono_of_support G _ _ fun z hz h =>
          win_imp_hit_or_sel adversary z hz h.1 h.2).trans
        ((prEvent_or_le G _ _).trans (add_le_add le_rfl (prEvent_exists_le G _)))
    have hsel : ∑ a, Pr{let z ← G}[Run.sel z.2 a] ≤
        ∑ a, (1 + θ) * expect G (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) / digestCount :=
      Finset.sum_le_sum fun a _ => prEvent_sel_le_theta adversary (q + 172) hcap a
    calc Pr{let b ← G1o adversary}[b = true]
        ≤ Pr{let z ← G}[Run.win z.2 ∧ ¬Run.bad z.2] + Pr{let z ← G}[Run.bad z.2] :=
          G1o_le_G2 adversary
      _ ≤ (expect G (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
            ∑ a, (1 + θ) * expect G (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) / digestCount) +
            expect G (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount :=
          add_le_add (hclean.trans (add_le_add (prEvent_hit_le adversary) hsel))
            (prEvent_bad_le adversary)
      _ = expect G (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount +
            expect G (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount +
            ∑ a, (1 + θ) * expect G (fun z => ((Outcome.slice z a).n : ℝ≥0∞)) / digestCount := by
          rw [add_comm, ← add_assoc]
      _ ≤ ((2 * (q + 172) : Nat) : ℝ≥0∞) / digestCount :=
          accounting_le adversary (q + 172) hq hcap
      _ = ((2 * q + 344 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
          rw [show 2 * (q + 172) = 2 * q + 344 by omega, digestCount]
  · -- From `q + 172 = 2^127` on, the bound is at least one.
    refine (prEvent_le_one _).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _)),
      one_mul]
    exact_mod_cast (show 2 ^ 128 ≤ 2 * q + 344 by omega)

/-- The capped bound: `(2q + 634) / 2^128`, a corollary of the own-query bound. -/
theorem capped_forgeAdvantage_le_of_adversaryBound
    (q : Nat) (adversary : Adversary)
    (hadv : ∀ publicKey, IsQueryBoundP (adversary.main publicKey) IsAdvHash q) :
    forgeAdvantage Concrete.scheme adversary ≤
      ((2 * q + 634 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) :=
  (forgeAdvantage_le_of_adversaryBound q adversary hadv).trans
    (ENNReal.div_le_div_right (by exact_mod_cast (show 2 * q + 344 ≤ 2 * q + 634 by omega)) _)

end XmssSecurity.Fresh
