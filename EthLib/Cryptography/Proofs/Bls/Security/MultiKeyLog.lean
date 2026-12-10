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

/-- The signing requests of a log of the game's queries, in order. -/
def MultiSpec.signRequests {M G₂ : Type} (log : QueryLog (MultiSpec n M G₂)) :
    List (Fin n × M) :=
  log.filterMap fun entry => match entry.1 with
    | .inr (.inr request) => some request
    | _ => none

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
    simp [MultiSpec.signRequests]
  · simp only [simulateQ_HasQuery_query, multiEncodingImpl, simulateQ_map, StateT.run_map,
      support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    simpa [MultiSpec.signRequests] using signed_of_mem_support_multiHash hb
  · simp only [simulateQ_HasQuery_query, multiEncodingImpl, simulateQ_map, StateT.run_map,
      support_map, Set.mem_image] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    simpa [MultiSpec.signRequests] using signed_of_mem_support_multiSign hb

/-- A logged run of the game adds the logged signing requests to the signed list. -/
theorem signed_of_mem_support_withQueryLog (a : Fin n → Scalar) {α : Type}
    (oa : OracleComp (MultiSpec n ByteArray ByteArray) α) (st : MultiState n Scalar ByteArray)
    {z : (α × QueryLog (MultiSpec n ByteArray ByteArray)) × MultiState n Scalar ByteArray}
    (hz : z ∈ support ((simulateQ (multiImpl g2 a) (simulateQ (multiEncodingImpl n)
      oa.withQueryLog)).run st)) :
    z.2.signed = st.signed ++ MultiSpec.signRequests z.1.2 := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure x =>
    simp at hz
    subst hz
    simp [MultiSpec.signRequests]
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query, bind_assoc] at hz
    simp only [pure_bind, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    have hfirst := signed_of_mem_support_query a t st hw
    rw [ih w.1 w.2 hv, hfirst, List.append_assoc]
    rw [show (Prod.map id (fun x => [⟨t, w.1⟩] ++ x) v.1).2 = [⟨t, w.1⟩] ++ v.1.2 from rfl]
    unfold MultiSpec.signRequests
    rw [List.filterMap_append]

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
