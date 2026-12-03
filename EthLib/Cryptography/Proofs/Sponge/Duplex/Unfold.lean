module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic
public import EthLib.Cryptography.Proofs.Sponge.Unfold

/-!
# Proofs: games with duplexing calls, unfolded into calls of the permutation

In the real world, a duplexing call is a forward call of the permutation.

Replacing each hash call by a computation of the permutation gives a game of the permutation alone.

Over the lazy permutation it has the law of the real world.

It asks the permutation at most as often as the game costs, and exactly when each hash does.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge.Duplex

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Dg Msg : Type}

/-! ## Duplexing calls as forward queries -/

/-- A duplexing call as a forward query of the permutation, and every other call as itself. -/
def toOne {A : Type} : QueryImpl (DuplexGameSpec A Msg Dg) (OracleComp (GameSpec A Msg Dg)) where
  toFun
    | .inl t => liftM ((GameSpec A Msg Dg).query t)
    | .inr x => liftM ((GameSpec A Msg Dg).query (.inl (.inr (.inl x))))

/-- The real world answers a duplexing call as the forward query. -/
theorem realImpl_comp_toOne {A : Type} (H : (A → A) → Msg → Dg) (π : Equiv.Perm A) :
    realImpl H π ∘ₛ (toOne (Msg := Msg) (Dg := Dg)) = duplexRealImpl H π := by
  refine QueryImpl.ext fun t => ?_
  rcases t with t | x
  · simp [toOne, duplexRealImpl]
  · simp [toOne, duplexRealImpl, realImpl, permOracle]

/-- The real world with duplexing calls is the real world of the sponge, on forward queries. -/
theorem duplexRealRun_eq {A : Type} [FinEnum A] (H : (A → A) → Msg → Dg) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) :
    duplexRealRun H game =
      ($ᵗ (Equiv.Perm A) >>= fun π => simulateQ (realImpl H π) (simulateQ toOne game)) := by
  simp only [duplexRealRun, ← QueryImpl.simulateQ_compose, realImpl_comp_toOne]

/-- Replacing duplexing calls by forward queries keeps a game within its cost. -/
theorem withinCost_toOne {A : Type} (hashCost : Msg → ℕ) {α : Type}
    {game : OracleComp (DuplexGameSpec A Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost hashCost game N) : WithinCost hashCost (simulateQ toOne game) N := by
  induction game using OracleComp.inductionOn generalizing N with
  | pure x => trivial
  | query_bind t k ih =>
    rw [WithinDuplexCost, isQueryBound_query_bind_iff] at hN
    obtain ⟨hle, hk⟩ := hN
    rw [simulateQ_query_bind]
    rcases t with t | x
    · exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨hle, fun u => ih u (hk u)⟩
    · exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨hle, fun u => ih u (hk u)⟩

/-- A game with duplexing calls costs exactly its forward queries. -/
theorem withinCost_toOne_iff {A : Type} (hashCost : Msg → ℕ) {α : Type}
    (game : OracleComp (DuplexGameSpec A Msg Dg) α) (N : ℕ) :
    WithinCost hashCost (simulateQ toOne game) N ↔ WithinDuplexCost hashCost game N := by
  refine ⟨fun hN => ?_, withinCost_toOne hashCost⟩
  induction game using OracleComp.inductionOn generalizing N with
  | pure x => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind] at hN
    rw [WithinDuplexCost, isQueryBound_query_bind_iff]
    rcases t with t | x
    · rw [WithinCost] at hN
      obtain ⟨hle, hk⟩ := (isQueryBound_query_bind_iff _ _ _ _ _).1 hN
      exact ⟨hle, fun u => ih u _ (hk u)⟩
    · rw [WithinCost] at hN
      obtain ⟨hle, hk⟩ := (isQueryBound_query_bind_iff _ _ _ _ _).1 hN
      exact ⟨hle, fun u => ih u _ (hk u)⟩

end EthLib.Cryptography.Sponge.Duplex

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability Duplex

variable {A Msg Dg : Type}

/-- The calls of a game with duplexing calls, with each hash call replaced by `h`.

A duplexing call is a forward call of the permutation. -/
def duplexToPerm (h : Msg → PermComp A Dg) : QueryImpl (DuplexGameSpec A Msg Dg) (PermComp A) :=
  gameToPerm h ∘ₛ toOne

/-- Unfolding a game with duplexing calls is unfolding its forward queries. -/
theorem simulateQ_duplexToPerm (h : Msg → PermComp A Dg) {α : Type}
    (oa : OracleComp (DuplexGameSpec A Msg Dg) α) :
    simulateQ (duplexToPerm h) oa = simulateQ (gameToPerm h) (simulateQ toOne oa) :=
  QueryImpl.simulateQ_compose _ _ oa

/-- **The unfolded game over `π` is the real world over `π`.**

It holds when each hash computation over `π` returns the hash `H π` of its message. -/
theorem simulateQ_permImpl_duplexToPerm {h : Msg → PermComp A Dg} {H : (A → A) → Msg → Dg}
    {π : Equiv.Perm A} (hh : ∀ m, simulateQ (permImpl π) (h m) = pure (H π m)) {α : Type}
    (oa : OracleComp (DuplexGameSpec A Msg Dg) α) :
    simulateQ (permImpl π) (simulateQ (duplexToPerm h) oa) =
      simulateQ (duplexRealImpl H π) oa := by
  rw [simulateQ_duplexToPerm, simulateQ_permImpl_gameToPerm hh, ← realImpl_comp_toOne,
    QueryImpl.simulateQ_compose]

/-- **The real world is the unfolded game over the lazy permutation**, in law. -/
theorem duplexRealRun_evalDistEq_lazy [FinEnum A] {h : Msg → PermComp A Dg}
    {H : (A → A) → Msg → Dg} (hh : ∀ π m, simulateQ (permImpl π) (h m) = pure (H π m))
    {α : Type} (oa : OracleComp (DuplexGameSpec A Msg Dg) α) :
    duplexRealRun H oa =ᵈ (simulateQ lazyPermImpl (simulateQ (duplexToPerm h) oa)).run' [] := by
  rw [duplexRealRun_eq, simulateQ_duplexToPerm]
  exact simulateQ_realImpl_evalDistEq_lazy hh _

/-- **A game of cost `N` unfolds into at most `N` calls of the permutation.**

It holds when each hash computation asks at most what the hash costs. -/
theorem isQueryBoundP_duplexToPerm {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsQueryBoundP (h m) (·.isRight = true) (cost m)) {α : Type}
    {oa : OracleComp (DuplexGameSpec A Msg Dg) α} {N : ℕ} (hN : WithinDuplexCost cost oa N) :
    IsQueryBoundP (simulateQ (duplexToPerm h) oa) (·.isRight = true) N := by
  rw [simulateQ_duplexToPerm]
  exact isQueryBoundP_gameToPerm hh (withinCost_toOne cost hN)

/-- **A game costs at most `N` exactly when its unfolding asks at most `N` calls.**

It holds when the cost of each hash is a tight bound on the calls of its computation. -/
theorem isQueryBoundP_duplexToPerm_iff {h : Msg → PermComp A Dg} {cost : Msg → ℕ}
    (hh : ∀ m, IsTightQueryBound (h m) (cost m)) {α : Type}
    (oa : OracleComp (DuplexGameSpec A Msg Dg) α) (N : ℕ) :
    IsQueryBoundP (simulateQ (duplexToPerm h) oa) (·.isRight = true) N ↔
      WithinDuplexCost cost oa N := by
  rw [simulateQ_duplexToPerm, isQueryBoundP_gameToPerm_iff hh, withinCost_toOne_iff]

end EthLib.Cryptography.Sponge
