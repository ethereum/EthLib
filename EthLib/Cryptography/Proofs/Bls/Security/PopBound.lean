module

public import EthLib.Cryptography.Proofs.Bls.Security.PopWins

/-!
# Proofs: BLS aggregates with proofs of possession are unforgeable, from co-CDH

This is the bound for the game of aggregates with proofs of possession, in the random oracle model.

The co-CDH problem here also gives `a • g2`, stronger than the co-CDH of Boneh, Lynn and Shacham.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal MeasureTheory

variable {F G₁ G₂ M : Type} [DecidableEq M] [DecidableEq G₁] [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- In a game within `qK` key hash calls, a winning run has a nonzero honest count in `F`. -/
theorem honestCount_ne_zero
    -- A scheme and a proof-of-possession adversary.
    {scheme : Scheme G₁ G₂} {adversary : Adversary G₁ G₂ M}
    -- The budget `qK` of key hash calls is at most the characteristic of `F`.
    {q qK : ℕ} (hchar : qK ≤ ringChar F)
    -- With signing, the honest proof and verification: at most `q` message and `qK` key hash calls.
    (hq : HashCallBound F scheme adversary q qK)
    -- The secret scalar `a` and the hash scalar `t` of the honest key, and an outcome `p`.
    {a t : F} {p : Output G₁ G₂ M × State F G₁ M}
    -- `p` is a possible outcome of the game, from the state after the hash of the honest key.
    (hp : p ∈ support ((simulateQ (impl scheme.g₂ a)
      (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
        (State.withKey (a • scheme.g₁) t)))
    -- The adversary wins in `p`.
    (hwin : wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true) :
    -- The number of copies of the honest key among the output keys is not 0 in `F`.
    (honestCount (a • scheme.g₁) p : F) ≠ 0 := by
  -- The count is at least one, since the honest key is among the keys.
  have hmem : a • scheme.g₁ ∈ p.1.1.1.map Prod.fst := by
    simp only [wins, Bool.and_eq_true, decide_eq_true_eq] at hwin
    exact hwin.1.1.1.1
  have hpos : 0 < honestCount (a • scheme.g₁) p := List.count_pos_iff.mpr hmem
  have hle : honestCount (a • scheme.g₁) p ≤ p.1.1.1.length :=
    (List.count_le_length).trans (List.length_map _).le
  -- It is below `qK`, since verification hashes each key after the honest proof's hash.
  obtain ⟨z, hz⟩ := exists_mem_support_implAt 0 hp
  have hcalls := keyCalls_of_mem_support hz
  have hbound := (hq.calls_le_of_mem_support hp).2
  have hlt : honestCount (a • scheme.g₁) p < ringChar F := by
    simp only [State.withKey] at hcalls
    omega
  intro h
  rw [CharP.cast_eq_zero_iff F (ringChar F)] at h
  exact hpos.ne' (Nat.eq_zero_of_dvd_of_lt h hlt)

/-- A win is at most `(qK - 1) / |F|` plus the sum over `j < q` of the wins at `j`. -/
theorem prEvent_wins_le_zeroKey_add_sum
    -- A scheme and a proof-of-possession adversary.
    {scheme : Scheme G₁ G₂} {adversary : Adversary G₁ G₂ M}
    -- The budget `qK` of key hash calls is at most the characteristic of `F`.
    {q qK : ℕ} (hchar : qK ≤ ringChar F)
    -- With signing, the honest proof and verification: at most `q` message and `qK` key hash calls.
    (hq : HashCallBound F scheme adversary q qK)
    -- The secret scalar `a` and the hash scalar `t` of the honest key.
    (a t : F) :
    -- The probability that the adversary wins, from the state after the hash of the honest key.
    Pr{let p ← (simulateQ (impl scheme.g₂ a)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t)}[
        wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true] ≤
      -- It is at most `(qK - 1) / |F|`.
      ((qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        -- Plus the sum over `j < q` of the probability of the event below, in the same game.
        ∑ j : Fin q, Pr{let p ← ((simulateQ (impl scheme.g₂ a)
          (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
            (State.withKey (a • scheme.g₁) t))}[
          -- The message sits at position `j` of the message table, and the adversary wins.
          At j p ∧ wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true ∧
            -- No other key has the scalar 0, and the honest count is not 0 in `F`.
            ¬ZeroKey (a • scheme.g₁) p.2 ∧ (honestCount (a • scheme.g₁) p : F) ≠ 0] := by
  -- A winning run has a key other than the honest one with the scalar 0, or a position `j < q`.
  --
  -- The position is that of its message, and the honest count is then not zero in the scalars.
  refine le_trans (prEvent_mono_of_support _ _ (fun p => ZeroKey (a • scheme.g₁) p.2 ∨
      ∃ j ∈ Finset.univ, At ((j : Fin q) : ℕ) p ∧
        wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true ∧
          ¬ZeroKey (a • scheme.g₁) p.2 ∧ (honestCount (a • scheme.g₁) p : F) ≠ 0)
      fun p hp hw => ?_) ((prEvent_or_le _ _ _).trans
        (add_le_add (prEvent_zeroKey_le scheme adversary hq a t) (prEvent_exists_finset_le _ _ _)))
  by_cases hz : ZeroKey (a • scheme.g₁) p.2
  · exact Or.inl hz
  right
  obtain ⟨z, hz'⟩ := exists_mem_support_implAt 0 hp
  obtain ⟨k, s, hk, -⟩ := msgHash_of_mem_support hz'
  have hlt : k < p.2.msg.table.length :=
    (List.getElem?_eq_some_iff.mp (getElem?_of_lookup hk)).1
  have hlen : p.2.msg.table.length ≤ p.2.msg.calls :=
    simulateQ_run_preservesInv _ _ (impl_preservesInv_msgLength scheme.g₂ a) _ _
      (by simp [State.withKey, Security.State.init]) p hp
  have hcalls := (hq.calls_le_of_mem_support hp).1
  exact ⟨⟨k, by omega⟩, Finset.mem_univ _, ⟨s, hk⟩, hw, hz, honestCount_ne_zero hchar hq hp hw⟩

/-- A win at position `j` is at most `1 / |F|` plus the reduction's average success. -/
theorem prEvent_at_le_lintegral
    -- The scheme is sound: it accepts exactly the co-Diffie-Hellman tuples.
    {scheme : Scheme G₁ G₂} (hsound : scheme.Sound F)
    -- Every element of `G1` is a multiple of `g1`.
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁)
    -- An adversary, the honest secret `a`, the honest key scalar `t` and a position `j`.
    (adversary : Adversary G₁ G₂ M)
    (a t : F) (j : ℕ) :
    -- Every subset of `F` is measurable.
    letI : MeasurableSpace F := ⊤
    -- The chance of the event below, in the game after the honest key hash.
    Pr{let p ← (simulateQ (impl scheme.g₂ a)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t)}[
        -- The forged message sits at position `j`, and the adversary wins.
        At j p ∧ wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true ∧
          -- No other key has the scalar 0, and the honest count is not 0 in the scalars.
          ¬ZeroKey (a • scheme.g₁) p.2 ∧ (honestCount (a • scheme.g₁) p : F) ≠ 0] ≤
      -- It is at most `1 / |F|`, the chance that the message scalar `z` at `j` is 0.
      (Nat.card F : ℝ≥0∞)⁻¹ + ∫⁻ z,
        -- Plus the average, over a uniform `z`, of the chance that the reduction gets `(a * z) g2`.
        Pr{let p ← (simulateQ (embedImpl scheme.g₂ (a • scheme.g₂) (z • scheme.g₂)
          (a • scheme.g₁) j) (run adversary (a • scheme.g₁) (t • (a • scheme.g₂)))).run
            (State.withKey (a • scheme.g₁) t)}[
          extract (a • scheme.g₁) j p.1 p.2 = (a * z) • scheme.g₂] ∂𝒟[$ᵗ F] := by
  -- For a nonzero `z`, a win at `j` is at most as likely as the reduction's success at `Y = z g2`.
  let : MeasurableSpace F := ⊤
  rw [(run_impl_eq_uniform_implAt scheme.g₂ a j _ _).prEvent_eq,
    prEvent_bind_eq_lintegral_of_discrete]
  calc _ ≤ ∫⁻ z, (Pr{let y ← (pure z : ProbComp F)}[y = 0] +
          Pr{let p ← (simulateQ (embedImpl scheme.g₂ (a • scheme.g₂) (z • scheme.g₂)
            (a • scheme.g₁) j) (run adversary (a • scheme.g₁) (t • (a • scheme.g₂)))).run
              (State.withKey (a • scheme.g₁) t)}[
            extract (a • scheme.g₁) j p.1 p.2 = (a * z) • scheme.g₂]) ∂𝒟[$ᵗ F] :=
        lintegral_mono fun z => ?_
    _ = _ := by
      rw [lintegral_add_left Measurable.of_discrete, ← prEvent_bind_eq_lintegral_of_discrete,
        bind_pure, SampleableType.prEvent_uniformSample_eq_singleton_natCard]
  by_cases hz : z = 0
  · subst hz
    classical
    rw [prEvent_pure]
    exact (prEvent_le_one _).trans (by simp)
  · exact (prEvent_wins_le_extract hsound hgen adversary a t hz j).trans le_add_self

omit [AddCommGroup G₁] [Module F G₁] in
/-- The reduction succeeds with the average, over its guess `j < n + 1`, of its runs with `j`.

Each run is averaged over the scalar `s` of the honest key. -/
theorem prEvent_reduction_eq (g₂ : G₂) (adversary : Adversary G₁ G₂ M) (n : ℕ) (X₁ : G₁)
    (X₂ Y T : G₂) :
    letI : MeasurableSpace F := ⊤
    Pr{let g ← reduction (F := F) g₂ adversary (n + 1) X₁ X₂ Y}[g = T] =
      (∑ j : Fin (n + 1), ∫⁻ s, Pr{let p ← (simulateQ (embedImpl g₂ X₂ Y X₁ j)
        (run adversary X₁ (s • X₂))).run (State.withKey X₁ s)}[
          extract X₁ j p.1 p.2 = T] ∂𝒟[$ᵗ F]) / (n + 1) := by
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  unfold reduction
  rw [prEvent_bind_eq_lintegral_of_discrete, ProbComp.lintegral_evalDist_uniformFin]
  congr 2
  funext j
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun s => ?_
  change Pr{let g ← ((simulateQ (embedImpl g₂ X₂ Y X₁ j)
    (run adversary X₁ (s • X₂))).run (State.withKey X₁ s) >>= fun x =>
      pure (extract X₁ j x.1 x.2))}[g = T] = _
  rw [bind_pure_comp, prEvent_map]

omit [DecidableEq M] [DecidableEq G₁] [Field F] [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] in
/-- Two uniform averages over the scalars commute, also across a finite sum. -/
private theorem lintegral_sum_lintegral_comm {q : ℕ} (f : F → F → Fin q → ℝ≥0∞) :
    letI : MeasurableSpace F := ⊤
    ∫⁻ t, ∑ j, ∫⁻ z, f t z j ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] =
      ∫⁻ z, ∑ j, ∫⁻ t, f t z j ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] := by
  let : MeasurableSpace F := ⊤
  rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
    lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  exact Finset.sum_congr rfl fun j _ =>
    lintegral_lintegral_swap Measurable.of_discrete.aemeasurable

omit [DecidableEq M] [DecidableEq G₁] [Field F] [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] in
/-- The uniform average of a constant plus a function is the constant plus the average. -/
private theorem lintegral_uniform_const_add (c : ℝ≥0∞) (f : F → ℝ≥0∞) :
    letI : MeasurableSpace F := ⊤
    ∫⁻ x, (c + f x) ∂𝒟[$ᵗ F] = c + ∫⁻ x, f x ∂𝒟[$ᵗ F] := by
  let : MeasurableSpace F := ⊤
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Unforgeability of BLS aggregates with proofs of possession, from co-CDH.**

Let every run of the game make at most `q >= 1` message hash calls and `qK` key hash calls.

Let the scheme be sound, and every element of `G1` be a multiple of `g1`.

Every element of `G1` is such a multiple in a group of prime order.

A sound scheme accepts exactly the co-Diffie-Hellman tuples.

Let `qK` be at most the characteristic of `F`.

Then the forger's advantage is at most `q` times the reduction's, plus `(q + qK - 1) / |F|`. -/
theorem forgeAdvantage_le [DecidableEq G₂] (scheme : Scheme G₁ G₂) (hsound : scheme.Sound F)
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁) (adversary : Adversary G₁ G₂ M)
    {q qK : ℕ} (hq0 : 0 < q) (hchar : qK ≤ ringChar F)
    (hq : HashCallBound F scheme adversary q qK) :
    forgeAdvantage F scheme adversary ≤
      q * coCdhAdvantage F scheme.g₁ scheme.g₂ (reduction (F := F) scheme.g₂ adversary q) +
        ((q + qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  let : MeasurableSpace F := ⊤
  -- Every run hashes the honest key, so the bound on key hash calls is at least one.
  have hqK : 1 ≤ qK := by
    obtain ⟨p, hp⟩ := OracleComp.support_nonempty ((simulateQ (impl scheme.g₂ (0 : F))
      (run adversary ((0 : F) • scheme.g₁) ((0 : F) • ((0 : F) • scheme.g₂)))).run
        (State.withKey ((0 : F) • scheme.g₁) 0))
    obtain ⟨z, hz⟩ := exists_mem_support_implAt 0 hp
    have h₁ := keyCalls_of_mem_support hz
    have h₂ := (hq.calls_le_of_mem_support hp).2
    simp only [State.withKey] at h₁
    omega
  -- The reduction guesses the position `j` of the forged message among at most `q` message hashes.
  --
  -- It programs that hash to the challenge.
  --
  -- It programs the hash of every key other than the honest one to a known multiple of it.
  --
  -- The reduction signs, and proves possession of the honest key, with `a • g2`.
  --
  -- The reduction's success with the guess `j`, the honest scalar `t` and the challenge `z`.
  let G : F → F → F → Fin (n + 1) → ℝ≥0∞ := fun a t z j =>
    Pr{let p ← ((simulateQ (embedImpl scheme.g₂ (a • scheme.g₂) (z • scheme.g₂)
      (a • scheme.g₁) j) (run adversary (a • scheme.g₁) (t • (a • scheme.g₂)))).run
        (State.withKey (a • scheme.g₁) t))}[
      extract (a • scheme.g₁) j p.1 p.2 = (a * z) • scheme.g₂]
  -- A forgery at position `j` then gives the answer, unless one of two events happens.
  --
  -- - The message scalar drawn first at `j` is 0, with probability `1 / |F|` for each `j`.
  -- - A key other than the honest one has the scalar 0, with probability at most `(qK - 1) / |F|`.
  --
  -- The honest count is the number of copies of the honest key among the keys.
  --
  -- With `qK` at most the characteristic of the scalars, the honest count is not zero in `F`.
  --
  -- The coupling needs the challenge scalar to be nonzero, so the proof pays `1 / |F|` per guess.
  --
  -- So a forger wins at most `q` times as often as the reduction, plus `(q + qK - 1) / |F|`.
  have hstep : ∀ a t : F, Pr{let p ← ((simulateQ (impl scheme.g₂ a)
      (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
        (State.withKey (a • scheme.g₁) t))}[
      wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true] ≤
        (((qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
          ((n + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹) +
          ∑ j, ∫⁻ z, G a t z j ∂𝒟[$ᵗ F] := by
    intro a t
    refine (prEvent_wins_le_zeroKey_add_sum hchar hq a t).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun (j : Fin (n + 1)) _ =>
      prEvent_at_le_lintegral hsound hgen adversary a t j).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hred : ∀ a : F, ∫⁻ z, ∑ j, ∫⁻ t, G a t z j ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ c, Pr{let g ← (reduction (F := F) scheme.g₂ adversary (n + 1)
        (a • scheme.g₁) (a • scheme.g₂) (c • scheme.g₂))}[g = (a * c) • scheme.g₂] ∂𝒟[$ᵗ F] := by
    intro a
    rw [← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_congr fun c => ?_
    rw [prEvent_reduction_eq, Nat.cast_add, Nat.cast_one,
      ENNReal.mul_div_cancel (by positivity) (by simp)]
  rw [forgeAdvantage_eq_lintegral, coCdhAdvantage_eq_lintegral,
    ← lintegral_const_mul _ Measurable.of_discrete]
  calc _ ≤ ∫⁻ a, ((((qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
          ((n + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹) +
          ∫⁻ t, ∑ j, ∫⁻ z, G a t z j ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F]) ∂𝒟[$ᵗ F] :=
        lintegral_mono fun a =>
          (lintegral_mono fun t => hstep a t).trans_eq (lintegral_uniform_const_add _ _)
    _ = _ := by
      rw [lintegral_uniform_const_add, add_comm]
      congr 1
      · refine lintegral_congr fun a => ?_
        rw [lintegral_sum_lintegral_comm, hred]
      · rw [← add_mul, ← Nat.cast_add]
        congr 2
        omega

end EthLib.Cryptography.Bls.Security.Pop
