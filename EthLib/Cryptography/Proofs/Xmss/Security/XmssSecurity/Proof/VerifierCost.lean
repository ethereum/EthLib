module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.ConsistentQueryBound
import EthLib.Cryptography.Proofs.Xmss.Cost
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Hash calls of an accepting leanXMSS verification

An accepting run uses 86 hash calls on each of the two layers.

Source: the leanXMSS specification draft, section "The scheme".
-/

open OracleComp OracleSpec

namespace EthLib.Cryptography.Xmss.Cost

open EthLib.Cryptography.HashSig EthLib.Cryptography.Xmss.Constants

variable {ι : Type} {spec : OracleSpec ι} (F : QueryImpl spec Id)
  (H : Array UInt64 → OracleComp spec Lanes4) (hH : ∀ x, (queriesWith F (H x)).length = 1)

include hH

/-- Recovering a leaf uses one digest hash, 68 chain steps and one leaf hash. -/
private theorem length_queriesWith_verifiedLeaf (param : PublicParam) (layer : Layer)
    (e : UInt32) (msg : Array UInt64) (r : Randomizer) (y : Vector Digest V)
    (h : (evalWithAnswerFn F (otsLeaf H param layer e msg r y)).isSome) :
    (queriesWith F (otsLeaf H param layer e msg r y)).length = 70 := by
  rw [otsLeaf, evalWithAnswerFn_bind] at h
  rw [otsLeaf, queriesWith_bind, List.length_append]
  generalize evalWithAnswerFn F (messageDigest H param layer e msg r) = d at h ⊢
  rcases hx : codeword? d with _ | x
  · rw [hx] at h
    exact absurd h (by simp)
  · simp only [messageDigest, length_queriesWith_th F H hH, queriesWith_bind, List.length_append,
      length_queriesWith_ofFnInOrder, otsLeafHash, queriesWith_pure, List.length_nil, Nat.add_zero]
    have hc : ∀ i : Fin V, (queriesWith F (chain H param layer e i x[i] (CHAIN_LENGTH - 1 - x[i])
        (by have := x[i].isLt; omega) y[i])).length = CHAIN_LENGTH - 1 - x[i] := fun i =>
      length_queriesWith_chain F _ (fun _ _ => length_queriesWith_th F H hH _ _ _) _ _ _ _
    -- The 58 endpoints lie at position 3, and the digits already account for 106 steps.
    rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_tsub_distrib Finset.univ,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, sum_of_codeword hx]
    · rfl
    · exact fun i _ => Nat.le_pred_of_lt x[i].isLt

/-- Recovering a layer root adds one node hash for each of the 16 siblings. -/
private theorem length_queriesWith_verifiedLayer (param : PublicParam) (layer : Layer) (e : Nat)
    (msg : Array UInt64) (sig : LayerSignature)
    (h : (evalWithAnswerFn F (layerRoot H param layer e msg sig)).isSome) :
    (queriesWith F (layerRoot H param layer e msg sig)).length = 86 := by
  rw [layerRoot, evalWithAnswerFn_bind] at h
  rw [layerRoot, queriesWith_bind, List.length_append]
  rcases hleaf : evalWithAnswerFn F
    (otsLeaf H param layer (UInt32.ofNat e) msg sig.randomizer sig.chainValues) with _ | leaf
  · rw [hleaf] at h
    exact absurd h (by simp)
  · rw [length_queriesWith_verifiedLeaf F H hH _ _ _ _ _ _ (by rw [hleaf]; rfl)]
    dsimp only
    rw [queriesWith_bind, List.length_append, fold,
      length_queriesWith_climb F (nodeHash H param layer)
        (fun _ _ _ => length_queriesWith_th F H hH _ _ _),
      Vector.length_toList]
    rfl

/-- An accepting run recovers both layer roots. -/
private theorem length_queriesWith_verifiedSignature (pk : PublicKey) (msg : Message)
    (sig : Signature) (h : evalWithAnswerFn F (verifyWith H pk msg sig) = true) :
    (queriesWith F (verifyWith H pk msg sig)).length = 172 := by
  rw [verifyWith, evalWithAnswerFn_bind] at h
  rw [verifyWith, queriesWith_bind, List.length_append]
  rcases hb : evalWithAnswerFn F
      (layerRoot H pk.publicParam .bottom sig.leafIndex.toNat msg.toArray sig.bottom)
      with _ | bottom <;> rw [hb] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_verifiedLayer F H hH _ _ _ _ _ (by rw [hb]; rfl)]
  dsimp only at h ⊢
  rw [evalWithAnswerFn_bind] at h
  rw [queriesWith_bind, List.length_append]
  rcases ht : evalWithAnswerFn F
      (layerRoot H pk.publicParam .top (bottomTree sig.leafIndex) bottom.toArray sig.top)
      with _ | root <;> rw [ht] at h
  · exact absurd h (by simp)
  rw [length_queriesWith_verifiedLayer F H hH _ _ _ _ _ (by rw [ht]; rfl)]
  rfl

end EthLib.Cryptography.Xmss.Cost

open EthLib.Cryptography EthLib.Cryptography.HashSig

namespace XmssSecurity

/-- A fixed answer function counts one call for every entry in its query list. -/
private theorem eval_counted_eq_length {ι α : Type} {spec : OracleSpec ι} (f : QueryImpl spec Id)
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

/-- Every query in a lifted hash computation is a hash call. -/
private theorem countHashQueries_lift_hash {ι α : Type} {hs : OracleSpec ι}
    (c : OracleComp hs α) :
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

/-- An accepting verification uses exactly 172 hash calls from any starting cache. -/
public theorem verify_hashQueries_of_accept (pk : PublicKey) (idx : LeafIndex)
    (msg : Message) (sig : Signature) (initial : QueryCache HashSpec)
    (z : (Bool × Nat) × QueryCache HashSpec)
    (h : z ∈ support ((simulateQ romImpl
      (HashSig.countHashQueries (Concrete.scheme.verify pk idx msg sig))).run initial))
    (ok : z.1.1 = true) : z.1.2 = 172 := by
  let c : OracleComp HashSpec Bool := Concrete.verify pk idx msg sig
  change z ∈ support ((simulateQ romImpl
    (HashSig.countHashQueries (liftM c : OracleComp OracleWorld Bool))).run initial) at h
  rw [countHashQueries_lift_hash, lift_hash_romImpl] at h
  -- A single answer function reproduces both the verdict and the count of this run.
  obtain ⟨f, _, hr⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
    (HashSig.counted (fun _ => True) c) initial z.1).2 ⟨z.2, h⟩
  rw [eval_counted_eq_length] at hr
  exact (congrArg Prod.snd hr).symm.trans
    (Xmss.Cost.length_queriesWith_verifiedSignature f _ (fun _ => rfl) _ _ _
      ((congrArg Prod.fst hr).trans ok))

/-- The model has zero forgery probability when its budget after key generation is below 172. -/
public theorem forgeAdvantage_zero_of_afterKeygenHashQueryBound_lt (adversary : Adversary) (q : Nat)
    (hbudget : HasAfterKeygenHashQueryBound Concrete.scheme adversary q) (hlt : q < 172) :
    forgeAdvantage Concrete.scheme adversary = 0 := by
  unfold forgeAdvantage gameCore
  apply prEvent_eq_zero_of_forall_mem_support
  intro result hr hwon
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  obtain ⟨key, hk, hrest⟩ := (mem_support_bind_iff _ _ _).1 hz
  have budget :
      HashQueryBound (Seeded.gameRest Concrete.scheme adversary key.1.1 key.1.2) key.2 q := by
    simp only [HashQueryBound, simulateQ_countHashQueries]
    exact hbudget key hk
  -- The verifier can use at most the budget of the whole run after key generation.
  unfold Seeded.gameRest at hrest budget
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨f, log⟩, cache⟩, hprefix, htail⟩ := hrest
  have hv := hashQueryBound_bind_right _ _ _ q budget _ hprefix
  simp only [bind_pure_comp] at hv htail
  rw [hashQueryBound_map_iff] at hv
  rw [simulateQ_map, StateT.run_map, support_map] at htail
  obtain ⟨verified, hverified, rfl⟩ := htail
  -- Recover the count of this accepting verification from its run.
  rw [← countHashQueries_run_forget, support_map] at hverified
  obtain ⟨counted, hcounted, rfl⟩ := hverified
  have cost := verify_hashQueries_of_accept _ _ _ _ _ counted hcounted
    (Bool.and_eq_true_iff.mp hwon).2
  have bound := (hashQueryBound_iff_run _ _ _).1 hv counted hcounted
  omega

end XmssSecurity
