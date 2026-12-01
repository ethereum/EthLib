module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.IdealStatement
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem xmssRom_lift_probComp_cache_eq {α : Type} (computation : ProbComp α)
    (initialCache : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (hmem : result ∈ support
      ((simulateQ romImpl (liftM computation)).run initialCache)) :
    result.2 = initialCache := by
  rw [lift_sample_romImpl, support_map] at hmem
  obtain ⟨output, _houtput, heq⟩ := hmem
  exact (congrArg Prod.snd heq).symm

/-- The full security game with the final lazy random-oracle cache kept in its output. -/
noncomputable def gameWithCache (scheme : Scheme SecretKey) (adversary : Adversary) :
    ProbComp (Bool × QueryCache HashSpec) :=
  (simulateQ romImpl (gameCore scheme adversary)).run ∅

/-- Keeping the final cache does not change the winning probability. -/
theorem forgeAdvantage_eq_gameWithCache (scheme : Scheme SecretKey) (adversary : Adversary) :
    forgeAdvantage scheme adversary =
      Pr{let outcome ← gameWithCache scheme adversary}[outcome.1 = true] := by
  unfold forgeAdvantage gameWithCache
  rw [StateT.run'_eq, prEvent_map]

end XmssSecurity
