module

public import EthLib.Cryptography.Proofs.Sponge.Agree
public import EthLib.Cryptography.Proofs.Sponge.Switch

/-!
# Proofs: the sponge is indifferentiable from a random oracle

A game of cost `N` has advantage at most `N (N - 1) / (2 |S|) + (N^2 + N) / |C|`.

Here `S` is the set of sponge states and `C` the set of capacities.

It is a weaker version of Theorem 2 of [Bertoni et al., 2008][sponge], §4.3, with one squeeze.

Its simulator is simpler.

Their Lemma 5 bounds the advantage by a finite product.

Their equation (6) approximates it by about `N^2 / (2 |C|)`, for `N` well below `|C|`.

The capacity term here, `(N^2 + N) / |C|`, is about twice that to leading order in `N`.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

/-- The advantage bound for a cost `N`, with `cardS` states and `cardC` capacities. -/
noncomputable def spongeIndiffBound (cardS cardC N : ℕ) : ℝ≥0∞ :=
  -- The switch from the uniform permutation to independent answers.
  (N.choose 2 : ℝ≥0∞) / cardS +
    -- The visible and the hidden collisions, charged together.
    ((N * N + N : ℕ) : ℝ≥0∞) / cardC

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-! ## Indifferentiability -/

variable [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C] [FinEnum (SpongeState Dg E C)]

omit [Fintype C] in
/-- **An event is at most `C(N, 2) / |S| + δ` more likely in the real world than the ideal one.** -/
theorem prEvent_real_le_ideal_of_diff_le {α : Type}
    -- The game `oa`, and a bound `N` on its cost.
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    -- The calls of the game cost at most `N` in total, on every run.
    (hN : WithinCost (fun m => (P.pad m).length) oa N)
    -- The value `δ` bounds the chance of a differing answer.
    {δ : ℝ≥0∞}
    -- The ideal side of the combined game gets a differing answer with chance at most `δ`.
    (hδ : Pr{let z ← (simulateQ (foldIdeal P iv) oa).run
              ((CState.init iv : CState Dg E C Msg), ∅)}[z.2.1.diff = true] ≤ δ)
    -- The event `p` on the output of the game.
    (p : α → Prop) :
    -- The chance of `p` in the real world, which draws a uniform permutation, is at most this.
    Pr{let π ← $ᵗ (Equiv.Perm (SpongeState Dg E C))
       -- The game runs with `π` and the sponge on `π` as its oracles, and outputs `a`.
       let a ← simulateQ (realImpl (spongeHash P iv) π) oa}[p a] ≤
      -- The chance of `p` in the ideal world, which runs the simulator from `iv`.
      Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅}[p a] +
        -- Add `C(N, 2) / |S| + δ`, where `S` is the set of sponge states.
        ((N.choose 2 : ℝ≥0∞) / (Fintype.card (SpongeState Dg E C) : ℕ) + δ) := by
  -- The two sides of the combined game are identical until an answer differs.
  have hRI := (agreeUntilBad_foldReal_foldIdeal P iv).prEvent_simulateQ_run_le_add_bad_right
    (preservesInv_foldComb_diff P iv fun _ p => p.2) oa
    ((CState.init iv : CState Dg E C Msg), ∅) fun z => p z.1
  rw [prEvent_foldReal_eq_funImpl, prEvent_foldIdeal_eq_ideal] at hRI
  rw [← FinEnum.card_eq_fintypeCard]
  calc _ ≤ _ := prEvent_real_le_funImpl P iv hN p
    _ ≤ _ := add_le_add hRI le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add le_rfl ((add_comm _ _).le.trans (add_le_add le_rfl hδ))

omit [Fintype C] in
/-- **An event is at most `C(N, 2) / |S| + δ` more likely in the ideal world than the real one.** -/
theorem prEvent_ideal_le_real_of_diff_le {α : Type}
    -- The game `oa`, and a bound `N` on its cost.
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    -- The calls of the game cost at most `N` in total, on every run.
    (hN : WithinCost (fun m => (P.pad m).length) oa N)
    -- The value `δ` bounds the chance of a differing answer.
    {δ : ℝ≥0∞}
    -- The ideal side of the combined game gets a differing answer with chance at most `δ`.
    (hδ : Pr{let z ← (simulateQ (foldIdeal P iv) oa).run
              ((CState.init iv : CState Dg E C Msg), ∅)}[z.2.1.diff = true] ≤ δ)
    -- The event `p` on the output of the game.
    (p : α → Prop) :
    -- The chance of `p` in the ideal world, which runs the simulator from `iv`, is at most this.
    Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅}[p a] ≤
      -- The chance of `p` in the real world, which draws a uniform permutation.
      Pr{let π ← $ᵗ (Equiv.Perm (SpongeState Dg E C))
         -- The game runs with `π` and the sponge on `π` as its oracles, and outputs `a`.
         let a ← simulateQ (realImpl (spongeHash P iv) π) oa}[p a] +
        -- Add `C(N, 2) / |S| + δ`, where `S` is the set of sponge states.
        ((N.choose 2 : ℝ≥0∞) / (Fintype.card (SpongeState Dg E C) : ℕ) + δ) := by
  have hagree := agreeUntilBad_foldReal_foldIdeal P iv
  have hIR := hagree.symm.prEvent_simulateQ_run_le_add_bad_right
    (preservesInv_foldComb_diff P iv fun _ p => p.1) oa
    ((CState.init iv : CState Dg E C Msg), ∅) fun z => p z.1
  -- A differing answer has the same chance on both sides.
  rw [hagree.prEvent_simulateQ_run_bad_eq (preservesInv_foldComb_diff P iv fun _ p => p.1)
    (preservesInv_foldComb_diff P iv fun _ p => p.2), prEvent_foldReal_eq_funImpl,
    prEvent_foldIdeal_eq_ideal] at hIR
  rw [← FinEnum.card_eq_fintypeCard]
  refine hIR.trans ?_
  calc _ ≤ _ := add_le_add (prEvent_funImpl_le_real P iv hN p) hδ
    _ = _ := by rw [add_assoc]

omit [Fintype C] in
/-- **The sponge is indifferentiable from a random oracle with bound `C(N, 2) / |S| + δ N`.**

On the ideal side, each game of cost `N` gets a differing answer with chance `δ N` at most. -/
theorem indifferentiable_spongeHash_of_diff_le (δ : ℕ → ℝ≥0∞)
    (hδ : ∀ {α : Type} {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ},
      WithinCost (fun m => (P.pad m).length) oa N →
      Pr{let z ← (simulateQ (foldIdeal P iv) oa).run
          ((CState.init iv : CState Dg E C Msg), ∅)}[z.2.1.diff = true] ≤ δ N) :
    Indifferentiable (spongeHash P iv) (fun m => (P.pad m).length)
      (fun N => (N.choose 2 : ℝ≥0∞) / (Fintype.card (SpongeState Dg E C) : ℕ) + δ N) :=
  ⟨SimState Dg E C, SimState.init iv, simulator P, asksOnce_simulator P, fun _ _ hN =>
    ⟨prEvent_real_le_ideal_of_diff_le P iv hN (hδ hN) _,
      prEvent_ideal_le_real_of_diff_le P iv hN (hδ hN) _⟩⟩

/-- **An event is at most the bound more likely in the real world than in the ideal world.** -/
theorem prEvent_real_le_ideal {α : Type}
    -- The game `oa`, and a bound `N` on its cost.
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    -- The calls of the game cost at most `N` in total, on every run.
    (hN : WithinCost (fun m => (P.pad m).length) oa N)
    -- The event `p` on the output of the game.
    (p : α → Prop) :
    -- The chance of `p` in the real world, which draws a uniform permutation, is at most this.
    Pr{let π ← $ᵗ (Equiv.Perm (SpongeState Dg E C))
       -- The game runs with `π` and the sponge on `π` as its oracles, and outputs `a`.
       let a ← simulateQ (realImpl (spongeHash P iv) π) oa}[p a] ≤
      -- The chance of `p` in the ideal world, which runs the simulator from `iv`.
      Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅}[p a] +
        -- Add the advantage bound for the cost `N`.
        spongeIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N :=
  prEvent_real_le_ideal_of_diff_le P iv hN (prEvent_foldIdeal_diff_le P iv hN) p

/-- **An event is at most the bound more likely in the ideal world than in the real world.** -/
theorem prEvent_ideal_le_real {α : Type}
    -- The game `oa`, and a bound `N` on its cost.
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    -- The calls of the game cost at most `N` in total, on every run.
    (hN : WithinCost (fun m => (P.pad m).length) oa N)
    -- The event `p` on the output of the game.
    (p : α → Prop) :
    -- The chance of `p` in the ideal world, which runs the simulator from `iv`, is at most this.
    Pr{let a ← (simulateQ (Msg →ₒ Dg).romImpl
        ((simulateQ (idealImpl (simulator P)) oa).run' (SimState.init iv))).run' ∅}[p a] ≤
      -- The chance of `p` in the real world, which draws a uniform permutation.
      Pr{let π ← $ᵗ (Equiv.Perm (SpongeState Dg E C))
         -- The game runs with `π` and the sponge on `π` as its oracles, and outputs `a`.
         let a ← simulateQ (realImpl (spongeHash P iv) π) oa}[p a] +
        -- Add the advantage bound for the cost `N`.
        spongeIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N :=
  prEvent_ideal_le_real_of_diff_le P iv hN (prEvent_foldIdeal_diff_le P iv hN) p

/-- **The sponge is indifferentiable from a random oracle**, with the simulator from `iv`. -/
theorem indifferentiable_spongeHash :
    Indifferentiable (spongeHash P iv) (fun m => (P.pad m).length)
      (spongeIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C)) :=
  indifferentiable_spongeHash_of_diff_le P iv _ fun hN => prEvent_foldIdeal_diff_le P iv hN
