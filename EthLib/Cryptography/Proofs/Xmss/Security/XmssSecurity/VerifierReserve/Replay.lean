module

public import EthLib.Cryptography.Proofs.Xmss.Cost
public import EthLib.Cryptography.Proofs.HashSig.CountedCalls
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

/-- Under fixed answers, an accepting model verification counts exactly `172` calls. -/
theorem evalWithAnswerFn_counted_verify (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (idx : LeafIndex) (m : Message) (sig : Signature)
    (h : evalWithAnswerFn f (Concrete.verify pk idx m sig) = true) :
    evalWithAnswerFn f (HashSig.counted (fun _ => True) (Concrete.verify pk idx m sig)) =
      (true, 172) := by
  rw [HashSig.evalWithAnswerFn_counted, h]
  congr 1
  exact Xmss.Cost.length_queriesWith_verifyWith f _ (fun _ => rfl) _ _ _ h

/-- A supported counted run of a hash computation is replayed by the answers of its final cache.

The replay has the run's result and its count. -/
theorem counted_eq_replay_finalCache {α : Type} (c : OracleComp HashSpec α)
    (initial final : QueryCache HashSpec) (result : α × Nat)
    (h : (result, final) ∈ support ((simulateQ romImpl
      (HashSig.countHashQueries (liftM c : OracleComp OracleWorld α))).run initial)) :
    (evalWithAnswerFn (Concrete.CacheReplay.answerFn final) c,
      (HashSig.queriesWith (Concrete.CacheReplay.answerFn final) c).length) = result := by
  rw [HashSig.countHashQueries_liftM_hash, lift_hash_romImpl] at h
  exact (HashSig.evalWithAnswerFn_counted _ _).symm.trans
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
