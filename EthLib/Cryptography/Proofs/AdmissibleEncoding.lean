module

public import VCVio.OracleComp.Constructions.UniformPreimage
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Proofs: admissible encodings

An admissible encoding of finite sets maps a uniform input close to uniform, and samples preimages.

The definitions and lemmas are those of [Brier et al., CRYPTO 2010][bcimrt], §3 and Appendix C.

Distances are total variation, half the sum of the gaps that Brier et al. bound.

For a sampler that can fail, the distance here also counts the failures, which their sum leaves out.

[bcimrt]: https://eprint.iacr.org/2009/340
-/

@[expose] public section

namespace EthLib.Cryptography.AdmissibleEncoding

open OracleComp OracleComp.UniformPreimage

variable {S R T : Type}

section Encoding

variable [SampleableType S] [SampleableType R] [SampleableType T] [Fintype S] [DecidableEq R]
  [DecidableEq T]

/-- **An `ε`-admissible encoding** `F` with sampler `I`, Definition 4 of Brier et al.

The image of a uniform input is within `ε` of uniform.

On every point with a preimage, the sampler is within `ε` of a uniform preimage.

Neither `F` nor the sampler need be efficient. -/
structure IsAdmissible (F : S → R) (I : R → ProbComp S) (ε : ℝ) : Prop where
  /-- Regular: the image of a uniform input is within `ε` of uniform. -/
  regular : discreteTVDist (F <$> ($ᵗ S)) ($ᵗ R) ≤ ε
  /-- Samplable: on a point with a preimage, the sampler is within `ε` of a uniform preimage. -/
  samplable : ∀ r (hr : Nonempty (Preimage F r)),
    discreteTVDist (I r) (sampleUniformPreimage F r hr) ≤ ε

/-- **An `ε`-generalized admissible encoding** `F` with sampler `I`, Definition 6 of Brier et al.

The sampler returns a preimage of its input, or fails with `none`.

On a uniform input, it is within `ε` of a uniform element of `S`.

Neither `F` nor the sampler need be efficient. -/
structure IsGenAdmissible (F : S → R) (I : R → ProbComp (Option S)) (ε : ℝ) : Prop where
  /-- Every element that the sampler returns is a preimage of its input. -/
  preimage : ∀ r s, some s ∈ support (I r) → F s = r
  /-- On a uniform input, the sampler is within `ε` of a uniform element. -/
  close : discreteTVDist (($ᵗ R) >>= I) (some <$> ($ᵗ S)) ≤ ε

/-- The sampler that keeps an output of `I r` when it is a preimage of `r`, and fails otherwise. -/
def preimageOrFail (F : S → R) (I : R → ProbComp S) (r : R) : ProbComp (Option S) :=
  (fun s => if F s = r then some s else none) <$> I r

omit [SampleableType S] [SampleableType R] in
/-- Keeping only the preimages of a point leaves a uniform preimage of it unchanged. -/
private theorem map_filter_sampleUniformPreimage (F : S → R) (r : R)
    (hr : Nonempty (Preimage F r)) :
    (fun s => if F s = r then some s else none) <$> sampleUniformPreimage F r hr =
      some <$> sampleUniformPreimage F r hr := by
  simp only [sampleUniformPreimage, Functor.map_map]
  congr 1
  funext p
  simp [p.2]

/-- **An `ε`-admissible encoding is `2 ε`-generalized admissible**, Lemma 3 of Brier et al.

Its sampler keeps only the preimages. -/
theorem IsAdmissible.isGenAdmissible {F : S → R} {I : R → ProbComp S} {ε : ℝ}
    (h : IsAdmissible F I ε) : IsGenAdmissible F (preimageOrFail F I) (2 * ε) := by
  classical
  -- The hybrid sampler: a uniform preimage on a nonempty fiber, the filtered sampler otherwise.
  let H : R → ProbComp (Option S) := fun r =>
    if hr : Nonempty (Preimage F r) then some <$> sampleUniformPreimage F r hr
    else preimageOrFail F I r
  have hε : 0 ≤ ε := (discreteTVDist.nonneg _ _).trans h.regular
  refine ⟨fun r s hs => ?_, ?_⟩
  -- The filter returns `some s` only when `s` is a preimage of `r`.
  · rw [preimageOrFail, support_map] at hs
    obtain ⟨s', -, hs'⟩ := hs
    by_cases h' : F s' = r
    · simp only [h', ↓reduceIte, Option.some.injEq] at hs'
      exact hs' ▸ h'
    · simp only [h', ↓reduceIte, reduceCtorEq] at hs'
  -- On each point, the hybrid is within `ε` of the filtered sampler.
  have h₁ : discreteTVDist (($ᵗ R) >>= preimageOrFail F I) (($ᵗ R) >>= H) ≤ ε := by
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hε fun r => ?_
    by_cases hr : Nonempty (Preimage F r)
    · simp only [H, dite_eq_left hr]
      rw [← map_filter_sampleUniformPreimage F r hr, preimageOrFail]
      exact (discreteTVDist.map_le _ _ _).trans (h.samplable r hr)
    · simp only [H, dite_eq_right hr, discreteTVDist.self]
      exact hε
  -- A uniform element is a uniform preimage of its own image.
  have hU : (F <$> ($ᵗ S)) >>= H =ᵈ some <$> ($ᵗ S) := by
    let : MeasurableSpace S := ⊤
    have hH : ∀ s, H (F s) =
        some <$> sampleUniformPreimage F (F s) (preimage_apply_nonempty F s) := fun s =>
      dite_eq_left _
    simp only [bind_map_left, hH, ← map_bind]
    exact (EvalDistEq.of_evalDist_eq (bind_sampleUniformPreimage_eq_uniform F)).map some
  -- The hybrid is within the regularity bound of a uniform element.
  have h₂ : discreteTVDist (($ᵗ R) >>= H) (some <$> ($ᵗ S)) ≤ ε :=
    (discreteTVDist.congr_evalDistEq .rfl hU.symm).trans_le ((discreteTVDist.bind_le _ _ H).trans
      ((discreteTVDist.comm _ _).trans_le h.regular))
  -- The triangle inequality through the hybrid.
  rw [two_mul]
  exact (discreteTVDist.triangle _ (($ᵗ R) >>= H) _).trans (add_le_add h₁ h₂)

/-- The sampler of a composition `G ∘ F`: a preimage under `G`, then one of it under `F`. -/
def compSampler (IG : T → ProbComp (Option R)) (IF : R → ProbComp (Option S)) (t : T) :
    ProbComp (Option S) := do
  match ← IG t with
  | some r => IF r
  | none => pure none

omit [Fintype S] [DecidableEq R] [DecidableEq T] in
/-- **Generalized admissible encodings compose**, Lemma 12 of Brier et al.

The bounds add. -/
theorem IsGenAdmissible.comp {G : R → T} {F : S → R} {IG : T → ProbComp (Option R)}
    {IF : R → ProbComp (Option S)} {ε₂ ε₁ : ℝ} (hG : IsGenAdmissible G IG ε₂)
    (hF : IsGenAdmissible F IF ε₁) :
    IsGenAdmissible (G ∘ F) (compSampler IG IF) (ε₂ + ε₁) := by
  refine ⟨fun t s hs => ?_, ?_⟩
  -- A returned `s` maps under `F` to a returned `r`, which maps under `G` to `t`.
  · rw [compSampler, support_bind] at hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨o, ho, hs⟩ := hs
    cases o with
    | none => simp at hs
    | some r => exact (congrArg G (hF.preimage r s hs)).trans (hG.preimage t r ho)
  -- The middle law: a uniform element of `R` passed to the sampler of `F`.
  let k : Option R → ProbComp (Option S) := fun o => o.elim (pure none) IF
  have hk : compSampler IG IF = fun t => IG t >>= k := by
    funext t
    unfold compSampler
    congr 1
    funext o
    cases o <;> rfl
  have hmid : (some <$> ($ᵗ R)) >>= k = ($ᵗ R) >>= IF := bind_map_left _ _ _
  -- A preimage under `G` of a uniform element is within `ε₂` of a uniform element of `R`.
  have h₂ :
      discreteTVDist (($ᵗ T) >>= compSampler IG IF) ((some <$> ($ᵗ R)) >>= k) ≤ ε₂ := by
    rw [hk, ← bind_assoc]
    exact (discreteTVDist.bind_le _ _ k).trans hG.close
  have h₁ : discreteTVDist ((some <$> ($ᵗ R)) >>= k) (some <$> ($ᵗ S)) ≤ ε₁ :=
    hmid ▸ hF.close
  -- The triangle inequality through the middle law.
  exact (discreteTVDist.triangle _ _ _).trans (add_le_add h₂ h₁)

open Classical in
/-- The sampler that draws a uniform preimage, and fails on a point without one. -/
noncomputable def preimageSampler (F : S → R) (r : R) : ProbComp (Option S) :=
  if hr : Nonempty (Preimage F r) then some <$> sampleUniformPreimage F r hr else pure none

/-- **Any encoding is generalized admissible, with a sampler of uniform preimages that may fail.**

Its bound is the distance from uniform of the image of a uniform input. -/
theorem isGenAdmissible_preimageSampler (F : S → R) :
    IsGenAdmissible F (preimageSampler F) (discreteTVDist (F <$> ($ᵗ S)) ($ᵗ R)) := by
  refine ⟨fun r s hs => ?_, ?_⟩
  -- A uniform preimage of `r` is a preimage of `r`, and a failure returns no element.
  · unfold preimageSampler at hs
    split_ifs at hs with hr
    · rw [support_map] at hs
      obtain ⟨s', hs', hss'⟩ := hs
      cases Option.some_injective _ hss'
      exact mem_support_sampleUniformPreimage F r _ hs'
    · simp at hs
  -- A uniform element is a uniform preimage of its own image.
  have hU : (F <$> ($ᵗ S)) >>= preimageSampler F =ᵈ some <$> ($ᵗ S) := by
    let : MeasurableSpace S := ⊤
    have hH : ∀ s, preimageSampler F (F s) =
        some <$> sampleUniformPreimage F (F s) (preimage_apply_nonempty F s) := fun s =>
      dite_eq_left (preimage_apply_nonempty F s)
    simp only [bind_map_left, hH, ← map_bind]
    exact (EvalDistEq.of_evalDist_eq (bind_sampleUniformPreimage_eq_uniform F)).map some
  -- The sampler after a uniform point is within the regularity bound of it after the image.
  exact (discreteTVDist.congr_evalDistEq .rfl hU.symm).trans_le
    ((discreteTVDist.bind_le _ _ _).trans_eq (discreteTVDist.comm _ _))

/-- The sampler that draws a uniform preimage, for a surjective encoding.

It need not be efficient: drawing a preimage may mean inverting the encoding. -/
noncomputable def uniformPreimageSampler (F : S → R) (hF : Function.Surjective F) (r : R) :
    ProbComp (Option S) :=
  some <$> sampleUniformPreimage F r (preimage_nonempty F hF r)

omit [SampleableType S] [SampleableType R] in
/-- On a surjective encoding, the sampler that may fail is the uniform preimage sampler. -/
theorem uniformPreimageSampler_eq_preimageSampler {F : S → R} (hF : Function.Surjective F) :
    uniformPreimageSampler F hF = preimageSampler F := by
  funext r
  simp only [uniformPreimageSampler, preimageSampler]
  split_ifs with h
  · rfl
  · exact absurd (preimage_nonempty F hF r) h

/-- **A surjective encoding with its uniform preimage sampler is generalized admissible.**

Its bound is the distance from uniform of the image of a uniform input. -/
theorem isGenAdmissible_uniformPreimageSampler {F : S → R} (hF : Function.Surjective F) :
    IsGenAdmissible F (uniformPreimageSampler F hF)
      (discreteTVDist (F <$> ($ᵗ S)) ($ᵗ R)) :=
  uniformPreimageSampler_eq_preimageSampler hF ▸ isGenAdmissible_preimageSampler F

/-- **A surjective group homomorphism maps a uniform element to a uniform element.**

Each fiber is a coset of the kernel, so all fibers have one size. -/
theorem discreteTVDist_map_addMonoidHom [AddGroup S] [AddGroup R] (φ : S →+ R)
    (hφ : Function.Surjective φ) : discreteTVDist (φ <$> ($ᵗ S)) ($ᵗ R) = 0 := by
  have : Fintype R := Fintype.ofFinite R
  -- Every fiber has as many elements as the kernel.
  have hfib : ∀ r, (Finset.univ.filter fun s => φ s = r).card =
      (Finset.univ.filter fun s => φ s = 0).card := fun r =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ r) ⟨0, map_zero φ⟩
  -- The fibers partition the group.
  have hS : Fintype.card S = Fintype.card R * (Finset.univ.filter fun s => φ s = 0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _, Finset.sum_congr rfl fun r _ => hfib r, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hk : ((Finset.univ.filter fun s => φ s = 0).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨0, by simp⟩)
  -- Each point then has mass `1 / |R|` under both laws.
  rw [discreteTVDist.eq_half_sum_abs]
  simp only [map_uniform_apply_fiber, SampleableType.prEvent_uniformSample_eq_singleton,
    Fintype.card_subtype, hfib, hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ hk, sub_self,
    abs_zero, Finset.sum_const_zero, zero_div]

/-- **A surjective group homomorphism is 0-admissible**, with uniform preimages.

This is Lemma 13 of Brier et al., which they state for the multiplication by a cofactor. -/
theorem isAdmissible_addMonoidHom [AddGroup S] [AddGroup R] (φ : S →+ R)
    (hφ : Function.Surjective φ) :
    IsAdmissible φ (fun r => sampleUniformPreimage φ r (preimage_nonempty φ hφ r)) 0 :=
  ⟨(discreteTVDist_map_addMonoidHom φ hφ).le, fun _ _ => (discreteTVDist.self _).le⟩

/-- **A surjective group homomorphism is 0-generalized admissible**, with uniform preimages.

This is the generalized admissible form of Lemma 13 of Brier et al., for any such homomorphism. -/
theorem isGenAdmissible_addMonoidHom [AddGroup S] [AddGroup R] (φ : S →+ R)
    (hφ : Function.Surjective φ) : IsGenAdmissible φ (uniformPreimageSampler φ hφ) 0 :=
  discreteTVDist_map_addMonoidHom φ hφ ▸ isGenAdmissible_uniformPreimageSampler hφ

end Encoding

end EthLib.Cryptography.AdmissibleEncoding
