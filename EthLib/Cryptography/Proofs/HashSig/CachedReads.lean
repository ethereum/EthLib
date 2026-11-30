module

public import EthLib.Cryptography.Proofs.AllPathsSatisfy
public import EthLib.Cryptography.Proofs.HashSig
public import VCVio.OracleComp.QueryTracking.QueryBound.FinMOfFn
public import EthLib.Cryptography.Proofs.HashSig.Oracle

/-!
# Proofs: reached queries and resolved computations of a vector computed in order

A vector computed in order reaches only the queries that its entries reach.

A cache that resolves such a vector resolves each of its entries at its value.
-/

@[expose] public section

namespace EthLib.Cryptography.HashSig

open OracleComp OracleSpec

variable {ι : Type} {spec : OracleSpec ι}

section Paths

variable (queryPred : ι → Prop) (possible : (input : ι) → Set (spec.Range input))

/-- A vector computed in order reaches only the queries that its entries reach. -/
theorem allPathsSatisfy_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp spec α),
      (∀ i, allPathsSatisfy queryPred (fun _ => True) possible (computation i)) →
        allPathsSatisfy queryPred (fun _ => True) possible (HashSig.sequenceFin computation)
  | 0, _, _ => by simp [HashSig.sequenceFin]
  | n + 1, computation, h => by
      unfold HashSig.sequenceFin
      exact allPathsSatisfy_bind _ _ (h 0) fun _ => allPathsSatisfy_bind _ _
        (allPathsSatisfy_sequenceFin (fun i : Fin n => computation i.succ) fun i => h i.succ)
          fun _ => by simp

end Paths

/-- A mapped computation makes the queries of the computation. -/
theorem allQueriesSatisfy_map {α β : Type} {P : ι → Prop} {computation : OracleComp spec α}
    (f : α → β) :
    (f <$> computation).AllQueriesSatisfy P ↔ computation.AllQueriesSatisfy P := by
  rw [allQueriesSatisfy_def, allQueriesSatisfy_def, isQueryBound_map_iff]

/-- A vector computed in order makes only the queries that its entries make. -/
theorem allQueriesSatisfy_sequenceFin {α : Type} (P : ι → Prop) {n : ℕ}
    (computation : Fin n → OracleComp spec α) (h : ∀ i, (computation i).AllQueriesSatisfy P) :
    (HashSig.sequenceFin computation).AllQueriesSatisfy P := by
  rw [sequenceFin_eq_mOfFn n computation]
  exact allQueriesSatisfy_fin_mOfFn _ P h

variable {cache : QueryCache spec}

/-- A cache that resolves a vector computed in order resolves each entry at its value. -/
theorem Resolves.of_sequenceFin {α : Type} :
    ∀ {n : ℕ} {computation : Fin n → OracleComp spec α} {values : Fin n → α},
      cache.Resolves (HashSig.sequenceFin computation) values →
        ∀ i, cache.Resolves (computation i) (values i)
  | 0, _, _, _, i => i.elim0
  | n + 1, computation, values, h, i => by
      unfold HashSig.sequenceFin at h
      obtain ⟨head, hhead, h⟩ := QueryCache.Resolves.of_bind h
      obtain ⟨tail, htail, h⟩ := QueryCache.Resolves.of_bind h
      have hvalues : Fin.cases head tail = values := QueryCache.Resolves.pure_inv h
      subst hvalues
      cases i using Fin.cases with
      | zero => exact hhead
      | succ j => exact Resolves.of_sequenceFin htail j

end EthLib.Cryptography.HashSig
