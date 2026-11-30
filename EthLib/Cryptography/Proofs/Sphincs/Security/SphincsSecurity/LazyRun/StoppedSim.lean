module

public import EthLib.Cryptography.Proofs.SupportSim
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.Debt

/-!
# Stopped runs of a program that follows another

A finished stopped run returns a result of its program.

When one program follows another, a good finished stopped run of the first has a related one.

Both runs end with the same cache.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.HiddenOutside

variable {D R A ι : Type} [SampleableType R] (model : HiddenRows.Model D R A ι)
  (table : ι → Digest)

/-- A relation between two continuations carries over to their steps of the stopped world. -/
theorem exists_mem_support_stoppedStep {α β : Type} (input : (HiddenRows.SourceSpec D R ι).Domain)
    (left : (HiddenRows.SourceSpec D R ι).Range input → HiddenReveal.Knowledge ι →
      Cache D R → ProbComp (Option (α × Cache D R)))
    (right : (HiddenRows.SourceSpec D R ι).Range input → HiddenReveal.Knowledge ι →
      Cache D R → ProbComp (Option (β × Cache D R)))
    (P : α × Cache D R → Prop)
    (Q : α × Cache D R → β × Cache D R → Prop)
    (h : ∀ value known cache r, some r ∈ support (left value known cache) → P r →
      ∃ r', Q r r' ∧ some r' ∈ support (right value known cache))
    (known : HiddenReveal.Knowledge ι) (cache : Cache D R)
    (r : α × Cache D R)
    (hr : some r ∈ support (stoppedStep model table input left known cache))
    (hP : P r) :
    ∃ r', Q r r' ∧
      some r' ∈ support (stoppedStep model table input right known cache) := by
  rcases input with draw | (bytes | coordinate)
  · simp only [stoppedStep, mem_support_bind_iff] at hr ⊢
    obtain ⟨value, hv, hr⟩ := hr
    obtain ⟨r', hq, hr'⟩ := h value known cache r hr hP
    exact ⟨r', hq, value, hv, hr'⟩
  · have hord : ∀ (hr : some r ∈ support (outsideRead bytes cache >>=
        fun result => left result.1 known result.2)), ∃ r', Q r r' ∧
          some r' ∈ support (outsideRead bytes cache >>=
            fun result => right result.1 known result.2) := by
      intro hr
      simp only [mem_support_bind_iff] at hr ⊢
      obtain ⟨result, hres, hr⟩ := hr
      obtain ⟨r', hq, hr'⟩ := h result.1 known result.2 r hr hP
      exact ⟨r', hq, result, hres, hr'⟩
    simp only [stoppedStep] at hr ⊢
    cases hp : model.parse bytes with
    | none => rw [hp] at hr; exact hord hr
    | some query =>
        rw [hp] at hr
        dsimp only at hr ⊢
        split_ifs at hr ⊢ with h1 h2
        · simp at hr
        · exact h _ _ _ r hr hP
        · exact hord hr
  · simp only [stoppedStep] at hr ⊢
    exact h _ _ _ r hr hP

/-- A finished stopped run returns a result of the program. -/
theorem mem_support_of_some_mem_support_stopped {α : Type}
    (x : OracleComp (HiddenRows.SourceSpec D R ι) α) :
    ∀ known cache (r : α × Cache D R),
      some r ∈ support (stopped model table x known cache) → r.1 ∈ support x := by
  induction x using OracleComp.inductionOn with
  | pure a =>
      intro known cache r hr
      change some r ∈ support (pure (some (a, cache)) : ProbComp _) at hr
      rw [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr
      subst hr
      exact (mem_support_pure_iff _ _).2 rfl
  | query_bind input next ih =>
      intro known cache r hr
      rw [HiddenDebt.stopped_query_bind] at hr
      obtain ⟨r', ⟨rfl, value, hv⟩, -⟩ := exists_mem_support_stoppedStep model table input
        (fun value => stopped model table (next value))
        (fun value => stopped model table (next value))
        (fun _ => True) (fun r r' => r' = r ∧ ∃ value, r.1 ∈ support (next value))
        (fun value known cache r0 hr0 _ => ⟨r0, ⟨rfl, value, ih value known cache r0 hr0⟩, hr0⟩)
        known cache r hr trivial
      rw [support_bind]
      exact Set.mem_iUnion₂.2 ⟨value, by simp, hv⟩

/-- A good finished stopped run of the left program has a related one of the right program.

Both runs end with the same cache. -/
theorem _root_.OracleComp.SupportSim.stopped {α β : Type} {G : α → Prop}
    {R' : α → β → Prop} {x : OracleComp (HiddenRows.SourceSpec D R ι) α}
    {y : OracleComp (HiddenRows.SourceSpec D R ι) β} (h : SupportSim G R' x y) :
    ∀ known cache (a : α) (cacheF : Cache D R),
      some (a, cacheF) ∈ support (HiddenOutside.stopped model table x known cache) → G a →
      ∃ b, R' a b ∧
        some (b, cacheF) ∈ support (HiddenOutside.stopped model table y known cache) := by
  induction h with
  | pure a b h =>
      intro known cache a' cacheF ha hg
      change some (a', cacheF) ∈ support (Pure.pure (some (a, cache)) : ProbComp _) at ha
      rw [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨b, h hg, ?_⟩
      change some (b, cacheF) ∈ support (Pure.pure (some (b, cacheF)) : ProbComp _)
      exact (mem_support_pure_iff _ _).2 rfl
  | query input left right _ ih =>
      intro known cache a cacheF ha hg
      rw [HiddenDebt.stopped_query_bind] at ha ⊢
      obtain ⟨r', ⟨b, hb, rfl⟩, hr'⟩ := exists_mem_support_stoppedStep model table input
        (fun value => HiddenOutside.stopped model table (left value))
        (fun value => HiddenOutside.stopped model table (right value))
        (fun r => G r.1) (fun r r' => ∃ b, R' r.1 b ∧ r' = (b, r.2))
        (fun value known cache r hr hg => by
          obtain ⟨b, hb, hb'⟩ := ih value known cache r.1 r.2 hr hg
          exact ⟨(b, r.2), ⟨b, hb, rfl⟩, hb'⟩)
        known cache (a, cacheF) ha hg
      exact ⟨b, hb, hr'⟩
  | escape left right h =>
      intro known cache a cacheF ha hg
      exact absurd hg
        (h a (mem_support_of_some_mem_support_stopped model table left known cache (a, cacheF) ha))

end SphincsSecurity.Security.HiddenOutside
