module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Proofs: coins do not help an adversary

Take a stateful oracle that answers coins without a change of state.

Let every other answer fix the next state.

An adversary with coins then does no better than one without, under the same query bound.

At a coin, the best continuation wins; at a query, the best continuation for each answer wins.
-/

@[expose] public section

namespace EthLib.Cryptography

open OracleComp OracleSpec

variable {ι σ α γ : Type} {spec : OracleSpec ι}

/-- **Coins do not help**, against an oracle whose coins keep its state and other answers fix it.

For every continuation and event, some adversary without coins does at least as well.

Its queries outside coins obey the bound of the adversary with coins.

Each of its outcomes is an outcome of the adversary with coins.

The adversary is chosen by maximizing, so it need not be efficient. -/
theorem exists_isTotalQueryBound_prEvent_le
    (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp))
    (next : σ → (t : ι) → spec.Range t → σ)
    (hcoin : ∀ k s, ∀ z ∈ support ((impl (.inl k)).run s), z.2 = s)
    (hnext : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), z.2 = next s t z.1)
    (g : α × σ → ProbComp γ) (p : γ → Prop) {X : OracleComp (unifSpec + spec) α} {Q : ℕ}
    (hX : IsQueryBoundP X (·.isRight = true) Q) (s : σ) :
    ∃ A : OracleComp spec α, A.IsTotalQueryBound Q ∧
      Pr{let y ← (simulateQ impl X).run s >>= g}[p y] ≤
        Pr{let y ← (simulateQ (fun t => impl (.inr t)) A).run s >>= g}[p y] ∧
      ∀ z ∈ support ((simulateQ (fun t => impl (.inr t)) A).run s),
        z ∈ support ((simulateQ impl X).run s) := by
  induction X using OracleComp.inductionOn generalizing Q s with
  | pure a => exact ⟨pure a, trivial, by simp, fun z hz => hz⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    obtain ⟨ht, hk⟩ := hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    rcases t with k' | t
    · -- At a coin, the state stays; the best of the coins the oracle can give wins.
      choose A hA hle hsupp using fun u => ih u (by simpa using hk u) s
      obtain ⟨u₀, ⟨z₀, hz₀, rfl⟩, hu₀⟩ := Set.exists_max_image
        (Prod.fst '' support ((impl (.inl k')).run s))
        (fun u => Pr{let y ← (simulateQ (fun t => impl (.inr t)) (A u)).run s >>= g}[p y])
        ((Set.finite_univ (α := Fin (k' + 1))).subset (Set.subset_univ _))
        ((support_nonempty _).image _)
      refine ⟨A z₀.1, hA z₀.1, prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_,
        fun z hz => mem_support_bind_iff _ _ _ |>.2 ⟨z₀, hz₀, ?_⟩⟩
      · rw [hcoin k' s z hz]
        exact (hle z.1).trans (hu₀ z.1 ⟨z, hz, rfl⟩)
      · rw [hcoin k' s z₀ hz₀]
        exact hsupp z₀.1 z hz
    · -- At a query, ask it, then follow the best continuation for each answer.
      choose A hA hle hsupp using fun u => ih u (by simpa using hk u) (next s t u)
      refine ⟨liftM (spec.query t) >>= A, isTotalQueryBound_query_bind_iff.mpr
        ⟨by simpa using ht, hA⟩, ?_, fun z hz => ?_⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz => ?_
        rw [hnext t s z hz]
        exact hle z.1
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz ⊢
        obtain ⟨w, hw, hz⟩ := hz
        refine ⟨w, hw, ?_⟩
        rw [hnext t s w hw] at hz ⊢
        exact hsupp w.1 z hz

/-- **Coins do not help against random oracles.**

For every continuation and event, some adversary without coins does at least as well.

Its random-oracle queries obey the bound of the adversary with coins.

Each of its outcomes is an outcome of the adversary with coins.

It is chosen by maximizing, so it need not be efficient. -/
theorem exists_isTotalQueryBound_romImpl_le [DecidableEq ι]
    [∀ t, SampleableType (spec.Range t)] (g : α × spec.QueryCache → ProbComp γ) (p : γ → Prop)
    {X : OracleComp (unifSpec + spec) α} {Q : ℕ} (hX : IsQueryBoundP X (·.isRight = true) Q)
    (c : spec.QueryCache) :
    ∃ A : OracleComp spec α, A.IsTotalQueryBound Q ∧
      Pr{let y ← (simulateQ spec.romImpl X).run c >>= g}[p y] ≤
        Pr{let y ← (simulateQ spec.randomOracle A).run c >>= g}[p y] ∧
      ∀ z ∈ support ((simulateQ spec.randomOracle A).run c),
        z ∈ support ((simulateQ spec.romImpl X).run c) := by
  refine exists_isTotalQueryBound_prEvent_le spec.romImpl
    (fun c t u => match c t with
      | some _ => c
      | none => c.cacheQuery t u) (fun k c z hz => ?_) (fun t c z hz => ?_) g p hX c
  · obtain ⟨y, rfl⟩ := by simpa [unifFwdImpl] using hz
    rfl
  · rw [romImpl_apply_inr, randomOracle.run_eq] at hz
    cases h : c t with
    | some u => simp_all
    | none =>
      simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      simp

end EthLib.Cryptography
