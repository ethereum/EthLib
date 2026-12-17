module

public import EthLib.Cryptography.Proofs.Bls.Security.MultiKeyBytes
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Proofs: the logged queries of a byte forger against several honest keys

The signed list of the game holds the signing requests of the forger's log, in order.

Logging the queries leaves the game's outputs and states as they were.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security

open OracleComp OracleSpec

variable {n : ℕ}

/-- The signing request of a query of the game, if it is one. -/
def MultiSpec.signRequest {M G₂ : Type} : (MultiSpec n M G₂).Domain → Option (Fin n × M)
  | .inr (.inr request) => some request
  | _ => none

/-- The signing requests of a log of the game's queries, in order. -/
def MultiSpec.signRequests {M G₂ : Type} (log : QueryLog (MultiSpec n M G₂)) :
    List (Fin n × M) :=
  log.filterMap fun entry => MultiSpec.signRequest entry.1

/-- A run that lists what a selector reads in each query lists it for a logged run, in order. -/
theorem list_of_mem_support_run_withQueryLog
    -- Oracles `spec`, a type `S` of states and a type `R` of listed items.
    {ι : Type} {spec : OracleSpec ι} {S R : Type}
    -- A run of computations to `ProbComp` from a state, such as a stateful run.
    (run : ∀ {α : Type}, OracleComp spec α → S → ProbComp (α × S))
    -- The run respects `pure`.
    (run_pure : ∀ {α : Type} (x : α) (s : S), run (pure x) s = pure (x, s))
    -- The run respects bind.
    (run_bind : ∀ {α β : Type} (oa : OracleComp spec α) (f : α → OracleComp spec β) (s : S),
      run (oa >>= f) s = run oa s >>= fun p => run (f p.1) p.2)
    -- A list kept in the state, and a selector that reads an item from some queries.
    (list : S → List R) (select : spec.Domain → Option R)
    -- Each query adds to the list what the selector reads in its own log entry.
    (step : ∀ (t : spec.Domain) (s : S) (w : spec.Range t × S),
      w ∈ support (run (liftM (OracleSpec.query t) : OracleComp spec _) s) →
        list w.2 = list s ++ ([⟨t, w.1⟩] : QueryLog spec).filterMap fun e => select e.1)
    -- A computation `oa`, a state `s`, and a result `z` with its log and state.
    {α : Type} (oa : OracleComp spec α) (s : S) {z : (α × QueryLog spec) × S}
    -- `z` is a possible outcome of the logged run of `oa` from `s`.
    (hz : z ∈ support (run oa.withQueryLog s)) :
    -- The list gains what the selector reads in the log, in order.
    list z.2 = list s ++ z.1.2.filterMap fun e => select e.1 := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure x =>
    rw [withQueryLog_pure, run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, map_eq_bind_pure_comp, run_bind, Function.comp_apply, run_pure,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    rw [ih w.1 w.2 hv, step t s w hw, List.append_assoc]
    show _ = list s ++ List.filterMap _ ([⟨t, w.1⟩] ++ v.1.2)
    rw [List.filterMap_append]

/-- One query of the game adds its request to the signed list when it is a signing request. -/
theorem signed_of_mem_support_query (a : Fin n → Scalar)
    (t : (MultiSpec n ByteArray ByteArray).Domain) (st : MultiState n Scalar ByteArray)
    {w : (MultiSpec n ByteArray ByteArray).Range t × MultiState n Scalar ByteArray}
    (hw : w ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      (query (spec := MultiSpec n ByteArray ByteArray) t))).run st)) :
    w.2.signed = st.signed ++ MultiSpec.signRequests [⟨t, w.1⟩] := by
  rcases t with k | m | request
  · simp only [simulateQ_HasQuery_query, multiEncodingImpl] at hw
    change w ∈ support ((·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) at hw
    rw [support_map] at hw
    obtain ⟨_, -, rfl⟩ := hw
    simp [MultiSpec.signRequests, MultiSpec.signRequest]
  · simp only [simulateQ_HasQuery_query, multiEncodingImpl, simulateQ_map, StateT.run_map,
      support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    rw [signed_of_mem_support_multiHash hb]
    exact (List.append_nil _).symm
  · simp only [simulateQ_HasQuery_query, multiEncodingImpl, simulateQ_map, StateT.run_map,
      support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    exact (signed_of_mem_support_multiSign (w := b) hb :)

/-- A logged run of the game adds the logged signing requests to the signed list. -/
theorem signed_of_mem_support_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (MultiSpec n ByteArray ByteArray) α) (st : MultiState n Scalar ByteArray)
    {z : (α × QueryLog (MultiSpec n ByteArray ByteArray)) × MultiState n Scalar ByteArray}
    (hz : z ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      oa.withQueryLog)).run st)) :
    z.2.signed = st.signed ++ MultiSpec.signRequests z.1.2 :=
  list_of_mem_support_run_withQueryLog
    (fun oa s => (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) oa)).run s)
    (fun x s => by simp) (fun oa f s => by simp [simulateQ_bind, StateT.run_bind])
    (fun st => st.signed) MultiSpec.signRequest
    (fun t s w hw => signed_of_mem_support_query a t s hw) oa st hz

/-- Logging the queries leaves the game's outputs and states as they were. -/
theorem map_run_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (MultiSpec n ByteArray ByteArray) α) (st : MultiState n Scalar ByteArray) :
    (fun z => (z.1.1, z.2)) <$>
        (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) oa.withQueryLog)).run st =
      (simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n) oa)).run st := by
  conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ oa]
  simp only [simulateQ_map, StateT.run_map]
  rfl

end EthLib.Cryptography.Bls.Security
