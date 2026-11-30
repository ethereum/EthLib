module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute
import VCVio.OracleComp.EvalDist.Measure

/-!
# Proofs: a discarded computation under a lazy random oracle

Run a computation against a lazily sampled random oracle and discard its output.

A later computation against the same oracle starts from the cache that the first one leaves.

Its output has the same distribution as when it runs alone from the first cache.

The two may share queries: a query that both make is answered from the cache in the second run.
-/

@[expose] public section

namespace EthLib.Cryptography.HashSig

open OracleComp OracleSpec MeasureTheory

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]

/-- A computation whose output and cache are discarded changes nothing that follows.

The later computation's output has the same distribution with or without it. -/
theorem evalDist_simulateQ_run_bind_discard {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp spec₀ α) (ob : OracleComp spec₀ β) (cache : spec₀.QueryCache)
    (f : β → ProbComp γ) :
    𝒟[(simulateQ spec₀.randomOracle oa).run cache >>= fun w ↦
        (simulateQ spec₀.randomOracle ob).run w.2 >>= fun v ↦ f v.1] =
      𝒟[(simulateQ spec₀.randomOracle ob).run cache >>= fun v ↦ f v.1] := by
  rw [randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap oa ob cache fun _ b _ ↦ f b]
  exact evalDist_bind_congr_of_support _ _ _ fun v _ ↦
    (OracleComp.EvalDistEq.bind_const _ _).evalDist_eq

end EthLib.Cryptography.HashSig
