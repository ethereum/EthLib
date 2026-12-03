module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Relabel
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Paths

/-!
# Proofs: the transcript and the cache of an adversary over relabelled states

An adversary over relabelled states and digests asks, through the bijections, the original oracles.

Its transcript and the answers of the random oracles read back through the same bijections.

So a fact about the transcript and the cache of the original run holds for the relabelled run.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {A A' Msg Dg Dg' σ γ : Type}

/-- **Relabelling the logged adversary logs the relabelled adversary.**

Its transcript is read through `e`. -/
theorem duplexLoggedAdversary_mapLens (e : A ≃ A') (g : Dg ≃ Dg')
    (adv : OracleComp (GameSpec A' Msg Dg') γ) :
    (duplexLoggedAdversary adv).mapLens (gameRelabelLens e g) =
      (fun z => (z.1, z.2.map (PermEntry.map e))) <$>
        duplexLoggedAdversary (adv.mapLens (gameRelabelLens e g)) := by
  -- From a log read through `e`, each step logs the entry read through `e`.
  suffices h : ∀ log : List (PermEntry A),
      ((simulateQ logAdv adv).run (log.map (PermEntry.map e))).mapLens (gameRelabelLens e g) =
        (fun z => (z.1, z.2.map (PermEntry.map e))) <$>
          (simulateQ logAdv (adv.mapLens (gameRelabelLens e g))).run log from h []
  induction adv using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    intro log
    simp only [logAdv, logReplyState, QueryImpl.id'_apply] at ih
    rcases t with (n | x | y) | m <;>
      simp only [logAdv, logReplyState, QueryImpl.id'_apply, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, StateT.run_mk, mapLens_bind, mapLens_liftM_query, bind_map_left,
        map_bind] <;>
      refine bind_congr fun u => ?_ <;>
      rw [← ih, List.map_append] <;>
      -- The entry of a permutation query over `A` reads through `e` as the entry over `A'`.
      simp [gameRelabelLens, PermEntry.map, Prod.map]

/-- **The adversary with a relabelled simulator is the relabelled adversary with the simulator.**

Its calls to the random oracles go through the bijections. -/
theorem duplexAdversary_duplexRelabelSim (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    (adv : OracleComp (GameSpec A' Msg Dg') γ) :
    duplexAdversary (duplexRelabelSim e g S) s₀ adv =
      (duplexAdversary S s₀ (adv.mapLens (gameRelabelLens e g))).mapLens (duplexRomLens e g) := by
  rw [duplexAdversary_eq_run'_duplexIdealImpl, duplexIdeal_relabelSim,
    duplexAdversary_eq_run'_duplexIdealImpl, mapLens_mapLens, mapLens_mapLens]
  rfl

/-- A cache of the random oracles over `A'` and `Dg'`, read over `A` and `Dg`. -/
def duplexCacheRelabel (e : A ≃ A') (g : Dg ≃ Dg')
    (c : (DuplexOracleSpec Msg Dg' A').QueryCache) : (DuplexOracleSpec Msg Dg A).QueryCache :=
  relabelCache (hs := DuplexOracleSpec Msg Dg A) (Sum.map id e)
    (fun | .inl _ => g.symm | .inr _ => e.symm) c

/-- A hash answer reads back through the bijection of digests. -/
@[simp] theorem duplexCacheRelabel_inl (e : A ≃ A') (g : Dg ≃ Dg')
    (c : (DuplexOracleSpec Msg Dg' A').QueryCache) (m : Msg) :
    duplexCacheRelabel e g c (.inl m) = (c (.inl m)).map g.symm :=
  rfl

/-- A duplexing answer reads back through the bijection of states, at the relabelled input. -/
@[simp] theorem duplexCacheRelabel_inr (e : A ≃ A') (g : Dg ≃ Dg')
    (c : (DuplexOracleSpec Msg Dg' A').QueryCache) (x : A) :
    duplexCacheRelabel e g c (.inr x) = (c (.inr (e x))).map e.symm :=
  rfl

/-- The empty cache reads as the empty cache. -/
@[simp] theorem duplexCacheRelabel_empty (e : A ≃ A') (g : Dg ≃ Dg') :
    duplexCacheRelabel (Msg := Msg) e g ∅ = ∅ :=
  relabelCache_empty _ _

/-- **A logged run with the relabelled simulator reads back as one of the relabelled adversary.**

The transcript reads back through the bijection of states, and the cache through both. -/
private theorem mem_support_duplexAdversary_duplexRelabelSim_logged [DecidableEq Msg]
    [DecidableEq A] [DecidableEq A'] [SampleableType Dg] [SampleableType Dg'] [SampleableType A]
    [SampleableType A'] (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    (adv : OracleComp (GameSpec A' Msg Dg') γ) (c : (DuplexOracleSpec Msg Dg' A').QueryCache)
    {z : (γ × List (PermEntry A')) × (DuplexOracleSpec Msg Dg' A').QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg' A').romImpl
      (duplexAdversary (duplexRelabelSim e g S) s₀ (duplexLoggedAdversary adv))).run c)) :
    ((z.1.1, z.1.2.map (PermEntry.map e.symm)), duplexCacheRelabel e g z.2) ∈
      support ((simulateQ (DuplexOracleSpec Msg Dg A).romImpl
        (duplexAdversary S s₀ (duplexLoggedAdversary (adv.mapLens (gameRelabelLens e g))))).run
          (duplexCacheRelabel e g c)) := by
  -- The relabelled run is the original logged run, its transcript read through `e`.
  rw [duplexAdversary_duplexRelabelSim, duplexLoggedAdversary_mapLens, duplexAdversary_map,
    mapLens_map,
    simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨⟨a, c'⟩, ha, rfl⟩ := hz
  have h := mem_support_romImpl_mapLens_relabel (Sum.map id e)
    (Sum.map_injective.2 ⟨fun _ _ h => h, e.injective⟩) _ _ c ha
  -- Reading the transcript through `e` and back through `e.symm` gives it back.
  have hρ : (a.2.map (PermEntry.map e)).map (PermEntry.map e.symm) = a.2 := by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => PermEntry.map_symm_map e p).trans (List.map_id _)
  dsimp only
  rw [hρ]
  exact h

/-- **A run with the relabelled simulator reads back as a logged run of the relabelled adversary.**

Its transcript reads back through the bijection of states, and its cache through both. -/
theorem exists_mem_support_logged_of_duplexRelabelSim [DecidableEq Msg]
    [DecidableEq A] [DecidableEq A'] [SampleableType Dg] [SampleableType Dg'] [SampleableType A]
    [SampleableType A'] (e : A ≃ A') (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (DuplexRomSpec Msg Dg A)))) (s₀ : σ)
    (adv : OracleComp (GameSpec A' Msg Dg') γ) (c : (DuplexOracleSpec Msg Dg' A').QueryCache)
    {z : (γ × List (PermEntry A')) × (DuplexOracleSpec Msg Dg' A').QueryCache}
    (hz : z ∈ support ((simulateQ (DuplexOracleSpec Msg Dg' A').romImpl
      (duplexAdversary (duplexRelabelSim e g S) s₀ (duplexLoggedAdversary adv))).run c)) :
    ∃ w ∈ support ((simulateQ (DuplexOracleSpec Msg Dg A).romImpl
        ((simulateQ (duplexAdvImplLog S) (adv.mapLens (gameRelabelLens e g))).run (s₀, []))).run
          (duplexCacheRelabel e g c)),
      w.1.2.2 = z.1.2.map (PermEntry.map e.symm) ∧ w.2 = duplexCacheRelabel e g z.2 := by
  have h := mem_support_duplexAdversary_duplexRelabelSim_logged e g S s₀ adv c hz
  rw [duplexAdversary_logged, simulateQ_map, StateT.run_map, support_map] at h
  obtain ⟨w, hw, hwz⟩ := h
  simp only [Prod.mk.injEq] at hwz
  exact ⟨w, hw, hwz.1.2, hwz.2⟩

end EthLib.Cryptography.Sponge
