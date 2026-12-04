module

public import EthLib.Cryptography.Proofs.HashSig.Counted
public import EthLib.Cryptography.Proofs.HashSig.Calls

/-!
# Proofs: counted computations under fixed answers and lifted to a hash oracle

Under fixed answers, a counted computation returns its result and the number of its queries.

Lifted to coins and a hash oracle, a hash computation's hash calls are all its queries.
-/

@[expose] public section

namespace EthLib.Cryptography.HashSig

open OracleComp OracleSpec

/-- Under fixed answers, the counted run returns the result and the number of queries. -/
theorem evalWithAnswerFn_counted {ι α : Type} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    (c : OracleComp spec α) :
    evalWithAnswerFn f (counted (fun _ => True) c) =
      (evalWithAnswerFn f c, (queriesWith f c).length) := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [counted_query_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      show evalWithAnswerFn f (liftM (spec.query t)) = f t from simulateQ_spec_query f t,
      ih, ite_true]
    change (_, 1 + _) = (_, (queriesWith f (k (f t))).length + 1)
    rw [Nat.add_comm 1]

/-- Counting the hash calls of a lifted hash computation counts every query of it. -/
theorem countHashQueries_liftM_hash {ι α : Type} {hs : OracleSpec ι} (c : OracleComp hs α) :
    countHashQueries (liftM c : OracleComp (unifSpec + hs) α) =
      (liftM (counted (fun _ => True) c) : OracleComp (unifSpec + hs) (α × Nat)) := by
  induction c using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, countHashQueries_pure, counted_pure]
  | query_bind input next ih =>
      simp only [liftM_bind]
      change countHashQueries
          (liftM ((unifSpec + hs).query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [countHashQueries_query_bind, counted_query_bind,
        SufCma.isHashCall_inr, ite_true, ih, liftM_bind, liftM_pure]
      rfl

end EthLib.Cryptography.HashSig
