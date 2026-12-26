module

public import EthLib.Cryptography.Proofs.Indifferentiability
public import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# Proofs: games whose hash calls unfold into calls of the permutation

A hash built on a permutation is a computation that asks the permutation oracle.

Replacing each hash call of a game by that computation gives a game of the permutation alone.

Over a fixed permutation it is the real world, and over the lazy permutation it has its law.

It asks the permutation at most as often as the game costs, when each hash asks at most its cost.

The two bounds coincide when the cost of each hash is a tight bound on its calls.
-/

@[expose] public section

namespace EthLib.Cryptography.LazyPermutation

open OracleComp OracleSpec

variable {A : Type}

/-! ## Tight bounds on the calls of the permutation -/

/-- A bound `n` on the permutation calls of a computation that is tight at every value.

Each path asks at most `n` calls, and each value is the output of a path that asks `n`.

The paths range over all answers of the oracle, not only those of a permutation.

So a bound on the computation followed by `k` is `n` plus a bound on `k` at every value. -/
def IsTightQueryBound {β : Type} (oa : PermComp A β) (n : ℕ) : Prop :=
  ∀ (γ : Type) (k : β → PermComp A γ) (N : ℕ),
    IsQueryBoundP (oa >>= k) (·.isRight = true) N ↔
      n ≤ N ∧ ∀ b, IsQueryBoundP (k b) (·.isRight = true) (N - n)

/-- A tight bound is a bound. -/
theorem IsTightQueryBound.isQueryBoundP {β : Type} {oa : PermComp A β} {n : ℕ}
    (h : IsTightQueryBound oa n) : IsQueryBoundP oa (·.isRight = true) n := by
  simpa using ((h β pure n).2 ⟨le_rfl, fun b => isQueryBoundP_pure _ _ _⟩)

/-- A query asks the permutation once, or not at all for coins. -/
theorem isTightQueryBound_query (t : ℕ ⊕ (A ⊕ A)) :
    IsTightQueryBound (liftM ((unifSpec + PermSpec A).query t) : PermComp A _)
      (if t.isRight = true then 1 else 0) := by
  intro γ k N
  rcases t with n | q <;> simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- **With tight bounds, a computation costs at most `N` exactly when its unfolding does.** -/
theorem isQueryBoundP_simulateQ_iff_of_isTightQueryBound {ι : Type} {spec : OracleSpec ι}
    {impl : QueryImpl spec (PermComp A)} {c : ι → ℕ}
    (himpl : ∀ t, IsTightQueryBound (impl t) (c t)) {α : Type} (oa : OracleComp spec α) (N : ℕ) :
    IsQueryBoundP (simulateQ impl oa) (·.isRight = true) N ↔
      IsQueryBound oa N (fun t n => c t ≤ n) fun t n => n - c t := by
  induction oa using OracleComp.inductionOn generalizing N with
  | pure x => simp
  | query_bind t k ih => simp [himpl t _ _ N, ih]

end EthLib.Cryptography.LazyPermutation

namespace EthLib.Cryptography.Indifferentiability

open OracleComp OracleSpec LazyPermutation

variable {A Msg Dg : Type}

/-! ## The unfolded game -/

/-- The calls of a game, with each hash call replaced by the computation `h` of the permutation.

Coins and permutation calls stay as they are. -/
def gameToPerm (h : Msg → PermComp A Dg) : QueryImpl (GameSpec A Msg Dg) (PermComp A) where
  toFun
    | .inl t => liftM ((unifSpec + PermSpec A).query t)
    | .inr m => h m

/-- Over `π`, each call of the unfolded game answers as the real world. -/
theorem simulateQ_permImpl_gameToPerm_apply {h : Msg → PermComp A Dg}
    {H : (A → A) → Msg → Dg} {π : Equiv.Perm A}
    (hh : ∀ m, simulateQ (permImpl π) (h m) = pure (H π m)) (t : (GameSpec A Msg Dg).Domain) :
    simulateQ (permImpl π) (gameToPerm h t) = realImpl H π t := by
  rcases t with (n | x | y) | m
  · rfl
  · simp [gameToPerm]
    rfl
  · simp [gameToPerm]
    rfl
  · exact hh m

/-- Each call of the unfolded game has its cost as a tight bound. -/
theorem isTightQueryBound_gameToPerm {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsTightQueryBound (h m) (cost m)) (t : (GameSpec A Msg Dg).Domain) :
    IsTightQueryBound (gameToPerm h t) (queryCost cost t) := by
  rcases t with t | m
  · rcases t with n | q
    · exact isTightQueryBound_query (.inl n)
    · exact isTightQueryBound_query (.inr q)
  · exact hh m

/-- Each call of the unfolded game asks at most its cost. -/
theorem isQueryBoundP_gameToPerm_apply {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsQueryBoundP (h m) (·.isRight = true) (cost m))
    (t : (GameSpec A Msg Dg).Domain) :
    IsQueryBoundP (gameToPerm h t) (·.isRight = true) (queryCost cost t) := by
  rcases t with t | m
  · rcases t with n | q
    · exact (isTightQueryBound_query (A := A) (.inl n)).isQueryBoundP
    · exact (isTightQueryBound_query (A := A) (.inr q)).isQueryBoundP
  · exact hh m

/-- **The unfolded game over `π` is the real world over `π`.**

It holds when each hash computation over `π` returns the hash `H π` of its message. -/
theorem simulateQ_permImpl_gameToPerm {h : Msg → PermComp A Dg} {H : (A → A) → Msg → Dg}
    {π : Equiv.Perm A} (hh : ∀ m, simulateQ (permImpl π) (h m) = pure (H π m)) {α : Type}
    (oa : OracleComp (GameSpec A Msg Dg) α) :
    simulateQ (permImpl π) (simulateQ (gameToPerm h) oa) = simulateQ (realImpl H π) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_permImpl_gameToPerm_apply hh) oa

/-- **The real world is the unfolded game over the lazy permutation**, in law. -/
theorem simulateQ_realImpl_evalDistEq_lazy [FinEnum A] {h : Msg → PermComp A Dg}
    {H : (A → A) → Msg → Dg} (hh : ∀ π m, simulateQ (permImpl π) (h m) = pure (H π m))
    {α : Type} (oa : OracleComp (GameSpec A Msg Dg) α) :
    (do
      let π ← $ᵗ (Equiv.Perm A)
      simulateQ (realImpl H π) oa) =ᵈ
    (simulateQ lazyPermImpl (simulateQ (gameToPerm h) oa)).run' [] := by
  simp_rw [← simulateQ_permImpl_gameToPerm (hh _) oa]
  exact uniformSample_bind_simulateQ_permImpl_evalDistEq _

/-- **A game of cost `N` unfolds into at most `N` calls of the permutation.**

It holds when each hash computation asks at most what the hash costs. -/
theorem isQueryBoundP_gameToPerm {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsQueryBoundP (h m) (·.isRight = true) (cost m)) {α : Type}
    {oa : OracleComp (GameSpec A Msg Dg) α} {N : ℕ} (hN : WithinCost cost oa N) :
    IsQueryBoundP (simulateQ (gameToPerm h) oa) (·.isRight = true) N :=
  (isQueryBoundP_iff_isChargeBound _ _ _).2 <| isChargeBound_simulateQ
    (fun t => (isQueryBoundP_iff_isChargeBound _ _ _).1 (isQueryBoundP_gameToPerm_apply hh t))
    ((PFunctor.FreeM.isChargeBound_iff_isRollBound_nat _ _ _).2 hN)

/-- **A game costs at most `N` exactly when its unfolding asks at most `N` calls.**

It holds when the cost of each hash is a tight bound on the calls of its computation. -/
theorem isQueryBoundP_gameToPerm_iff {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsTightQueryBound (h m) (cost m)) {α : Type}
    (oa : OracleComp (GameSpec A Msg Dg) α) (N : ℕ) :
    IsQueryBoundP (simulateQ (gameToPerm h) oa) (·.isRight = true) N ↔ WithinCost cost oa N :=
  isQueryBoundP_simulateQ_iff_of_isTightQueryBound (isTightQueryBound_gameToPerm hh) oa N

end EthLib.Cryptography.Indifferentiability
