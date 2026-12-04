module

public import EthLib.Cryptography.Proofs.Xmss.Cost
public import EthLib.Cryptography.Proofs.HashSig.Counted
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CacheReplayEval

/-!
# Proofs: an accepting model verification makes exactly 172 hash calls

The model's verifier is EthLib's `verifyWith`.

So an accepting verification makes `172` calls under fixed answers.

`Cost.length_queriesWith_verifyWith` proves that count.

A run against the random oracle is replayed from its final cache, with the same result and count.

So every accepting run of the counted verifier, from every cache, counts `172` calls.
-/

@[expose] public section

open OracleComp OracleSpec
open EthLib.Cryptography

namespace XmssSecurity.VerifierReserve

/-- Under fixed answers, the counted run returns the result and the number of queries. -/
theorem evalWithAnswerFn_counted {ι α : Type} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    (c : OracleComp spec α) :
    evalWithAnswerFn f (HashSig.counted (fun _ => True) c) =
      (evalWithAnswerFn f c, (HashSig.queriesWith f c).length) := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [HashSig.counted_query_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      show evalWithAnswerFn f (liftM (spec.query t)) = f t from simulateQ_spec_query f t,
      ih, ite_true]
    change (_, 1 + _) = (_, (HashSig.queriesWith f (k (f t))).length + 1)
    rw [Nat.add_comm 1]

/-- Under fixed answers, an accepting model verification counts exactly `172` calls. -/
theorem evalWithAnswerFn_counted_verify (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (idx : LeafIndex) (m : Message) (sig : Signature)
    (h : evalWithAnswerFn f (Concrete.verify pk idx m sig) = true) :
    evalWithAnswerFn f (HashSig.counted (fun _ => True) (Concrete.verify pk idx m sig)) =
      (true, 172) := by
  rw [evalWithAnswerFn_counted, h]
  congr 1
  exact Xmss.Cost.length_queriesWith_verifyWith f _ (fun _ => rfl) _ _ _ h

/-- Counting the hash calls of a lifted hash computation counts every query of it. -/
theorem countHashQueries_liftM {ι α : Type} {hs : OracleSpec ι} (c : OracleComp hs α) :
    HashSig.countHashQueries (liftM c : OracleComp (unifSpec + hs) α) =
      (liftM (HashSig.counted (fun _ => True) c) : OracleComp (unifSpec + hs) (α × Nat)) := by
  induction c using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, HashSig.countHashQueries_pure, HashSig.counted_pure]
  | query_bind input next ih =>
      simp only [liftM_bind]
      change HashSig.countHashQueries
          (liftM ((unifSpec + hs).query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [HashSig.countHashQueries_query_bind, HashSig.counted_query_bind,
        SufCma.isHashCall_inr, ite_true, ih, liftM_bind, liftM_pure]
      rfl

/-- A supported counted run of a hash computation is replayed by the answers of its final cache.

The replay has the run's result and its count. -/
theorem counted_eq_replay_finalCache {α : Type} (c : OracleComp HashSpec α)
    (initial final : QueryCache HashSpec) (result : α × Nat)
    (h : (result, final) ∈ support ((simulateQ romImpl
      (HashSig.countHashQueries (liftM c : OracleComp OracleWorld α))).run initial)) :
    (evalWithAnswerFn (Concrete.CacheReplay.answerFn final) c,
      (HashSig.queriesWith (Concrete.CacheReplay.answerFn final) c).length) = result := by
  rw [countHashQueries_liftM, lift_hash_romImpl] at h
  exact (evalWithAnswerFn_counted _ _).symm.trans
    (Concrete.CacheReplay.eval_answerFn_finalCache_eq_of_mem_support _ _ _ _ h)

/-- **Every accepting run of the model verifier counts exactly `172` hash calls.**

It holds from every initial cache of the random oracle. -/
theorem verify_accept_count (pk : PublicKey) (idx : LeafIndex) (msg : Message) (sig : Signature)
    (initial : QueryCache HashSpec) (z : (Bool × Nat) × QueryCache HashSpec)
    (h : z ∈ support ((simulateQ romImpl
      (HashSig.countHashQueries (Concrete.scheme.verify pk idx msg sig))).run initial))
    (ok : z.1.1 = true) : z.1.2 = 172 := by
  have hreplay := counted_eq_replay_finalCache (Concrete.verify pk idx msg sig) initial z.2 z.1 h
  exact (congrArg Prod.snd hreplay).symm.trans
    (Xmss.Cost.length_queriesWith_verifyWith _ _ (fun _ => rfl) _ _ _
      ((congrArg Prod.fst hreplay).trans ok))

end XmssSecurity.VerifierReserve
