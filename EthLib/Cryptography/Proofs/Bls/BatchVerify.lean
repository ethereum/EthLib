module

public import EthLib.Cryptography.Bls.BatchVerify
public import Mathlib.Data.Fintype.Pi
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.MapM
import EthLib.Cryptography.Proofs.Bls.CofactorSubgroupLanding
import EthLib.Cryptography.Proofs.Bls.KeyValidate
import EthLib.Cryptography.Proofs.Bls.PairingAte
import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: BLS batch verification is complete and sound

A non-empty batch of sets that each verify passes, with one nonzero scalar per set.

If one of `n` sets does not verify, at most `|S|^(n - 1)` scalar vectors in `S^n` pass it.

Draw nonzero 64-bit scalars uniformly and independently, after the sets are fixed.

Then the count bounds the probability that they pass by `1/(2^64 - 1)`.

The source is the small exponents test of [Bellare, Garay and Rabin][bgr].

[bgr]: https://doi.org/10.1007/BFb0054130
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open scoped EthLib.Cryptography.Bls.Fr

/-- A linear form with a nonzero coefficient vanishes on at most `|S|^(n - 1)` points of `S^n`.

It is the degree-one case of the Schwartz–Zippel lemma. -/
private theorem card_filter_sum_mul_eq_zero_le {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (d : Fin n → F) {j : Fin n} (hj : d j ≠ 0) (S : Finset F) :
    ((Fintype.piFinset fun _ : Fin n => S).filter fun r => ∑ i, r i * d i = 0).card ≤
      S.card ^ (n - 1) := by
  -- The index `j` shows that `n` is a successor.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have hcard : (Fintype.piFinset fun _ : Fin m => S).card = S.card ^ m := by
    simp [Fintype.card_piFinset]
  rw [Nat.add_sub_cancel, ← hcard]
  -- Forgetting the coordinate `j` is injective on the solutions, which fix it by the rest.
  refine Finset.card_le_card_of_injOn (fun r k => r (j.succAbove k)) ?_ ?_
  · intro r hr
    have hmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1
    rw [Fintype.mem_piFinset] at hmem
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun k => hmem _)
  · intro r hr r' hr' h
    have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).2
    rw [Fin.sum_univ_succAbove _ j] at e1 e2
    have h' : ∀ k, r (j.succAbove k) = r' (j.succAbove k) := fun k => congrFun h k
    -- The other coordinates agree, so the two sums over them agree.
    have hsum : ∑ k, r (j.succAbove k) * d (j.succAbove k) =
        ∑ k, r' (j.succAbove k) * d (j.succAbove k) :=
      Finset.sum_congr rfl fun k _ => by rw [h' k]
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · exact mul_right_cancel₀ hj (by linear_combination e1 - e2 - hsum)
    · exact h' k

namespace Signatures

open EthLib.Base

/-- A set decodes to representatives of `c • g2`, `a • g1` and `b • g2`, whatever its scalar.

It verifies exactly when `c = a * b`. -/
private def Decoded (s : SignatureSet) (R : G2) (xP : G1) (Q : G2) (c a b : Fr) : Prop :=
  (∀ r, weightedSet (s, r) = .ok (G2.mul R r, (G1.neg (G1.mul xP r), Q))) ∧
    G2.Represents R c ∧ G1.Represents xP a ∧ G2.Represents Q b ∧
    (verify s.pubkey s.message s.signature = true ↔ c = a * b)

/-- A signature set either fails to decode for every scalar, or decodes to representatives. -/
private theorem decode_cases (pk : BLSPubkey) (msg : ByteArray) (sig : BLSSignature) :
    ((∀ r, ∃ e, weightedSet ({ pubkey := pk, message := msg, signature := sig }, r) = .error e) ∧
        verify pk msg sig = false) ∨
      ∃ R xP Q c a b, Decoded { pubkey := pk, message := msg, signature := sig } R xP Q c a b := by
  -- The hash of any message under the message tag succeeds, in the subgroup.
  obtain ⟨Q, hQ, hQv, hQs⟩ := HashToCurve.hashToG2_total_inSubgroup msg DST DST_size_ne_zero
  obtain ⟨b, hb⟩ := (G2.inSubgroup_iff_exists_represents hQv).mp hQs
  cases hu : G2.uncompress sig with
  | error e =>
    left
    refine ⟨fun r => ⟨e, ?_⟩, ?_⟩
    · unfold weightedSet
      dsimp only
      rw [hu]
      rfl
    · unfold verify coreVerify
      rw [exactBytes?_bytesOfVector]
      dsimp only
      rw [hu]
  | ok R =>
    have hRv := G2.valid_of_uncompress hu
    by_cases hs : signatureSubgroupCheck R = true
    · cases hk : G1.keyValidatePoint pk.bytes with
      | error e =>
        left
        refine ⟨fun r => ⟨e, ?_⟩, ?_⟩
        · unfold weightedSet
          dsimp only
          rw [hu]
          dsimp only [bind, Except.bind]
          simp only [hs, ↓reduceIte]
          rw [hk]
        · unfold verify coreVerify
          rw [exactBytes?_bytesOfVector]
          dsimp only
          rw [hu]
          dsimp only
          rw [exactBytes?_bytesOfVector]
          dsimp only
          rw [hk]
          dsimp only
          rw [Bool.and_false]
      | ok xP =>
        right
        obtain ⟨c, hc⟩ := (signatureSubgroupCheck_iff hRv).mp hs
        obtain ⟨-, hPv, -, hPr⟩ := G1.keyValidatePoint_eq_ok_iff.mp hk
        obtain ⟨a, ha⟩ := (G1.inSubgroup_iff_exists_represents hPv).mp
          ((G1.inSubgroup_iff_modulus_smul_eq_zero hPv).mpr hPr)
        refine ⟨R, xP, Q, c, a, b, fun r => ?_, hc, ha, hb, ?_⟩
        · unfold weightedSet
          dsimp only
          rw [hu]
          dsimp only [bind, Except.bind]
          simp only [hs, ↓reduceIte]
          rw [hk]
          dsimp only [bind, Except.bind]
          rw [hQ]
          rfl
        · -- The verification accepts exactly the signatures that decode to `(a * b) • g2`.
          refine (coreVerify_iff hk ha hQ hb).trans ⟨?_, fun h => ⟨R, hu, h ▸ hc⟩⟩
          rintro ⟨R', hR', hrep⟩
          obtain rfl : R = R' := Except.ok.inj (hu.symm.trans hR')
          exact hc.unique hrep
    · left
      refine ⟨fun r => ⟨.notInSubgroup, ?_⟩, ?_⟩
      · unfold weightedSet
        dsimp only
        rw [hu]
        dsimp only [bind, Except.bind]
        simp only [hs]
        rfl
      · unfold verify coreVerify
        rw [exactBytes?_bytesOfVector]
        dsimp only
        rw [hu]
        dsimp only
        rw [Bool.eq_false_iff.mpr hs, Bool.false_and]

/-- Folding points that represent scalars into an accumulator adds those scalars. -/
private theorem foldl_add_represents {α : Type} (l : List α) (f : α → G2) (v : α → Fr)
    (hf : ∀ x ∈ l, G2.Represents (f x) (v x)) {acc : G2} {A : Fr} (hacc : G2.Represents acc A) :
    G2.Represents (l.foldl (fun acc x => G2.add acc (f x)) acc) (A + (l.map v).sum) := by
  induction l generalizing acc A with
  | nil => exact (congrArg (G2.Represents acc) (add_zero A)).mpr hacc
  | cons x l ih =>
    have h := ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) (hacc.add (hf x List.mem_cons_self))
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    exact (congrArg (G2.Represents _) (by ring)).mp h

/-- The scalars of a batch check combine into the sum of the weighted differences. -/
private theorem batch_scalars {α : Type} (l : List α) (r c a b : α → Fr) :
    (List.zipWith (· * ·) (1 :: l.map fun x => -(r x * a x))
      ((0 + (l.map fun x => r x * c x).sum) :: l.map b)).sum =
      (l.map fun x => r x * (c x - a x * b x)).sum := by
  rw [List.zipWith_cons_cons, List.sum_cons, List.zipWith_map, one_mul, zero_add]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
    linear_combination ih

/-- The sets of the pairs of a zip are sets of the batch. -/
private theorem mem_of_mem_zip_toList {sets : Array SignatureSet} {scalars : Array Fr}
    {p : SignatureSet × Fr} (hp : p ∈ (sets.zip scalars).toList) : p.1 ∈ sets :=
  (Array.of_mem_zip (Array.mem_toList_iff.mp hp)).1

/-- The weighted sum over the pairs of a batch is the sum over its indices. -/
private theorem sum_zip_ofFn (sets : Array SignatureSet) (r : Fin sets.size → Fr)
    (w : SignatureSet → Fr) :
    ((sets.zip (Array.ofFn r)).toList.map fun p => p.2 * w p.1).sum =
      ∑ i, r i * w sets[i] := by
  have h : (sets.zip (Array.ofFn r)).toList =
      (List.finRange sets.size).map fun i => (sets[i], r i) := by
    apply List.ext_getElem <;> simp
  rw [h, List.map_map, Fin.sum_univ_def]
  rfl

/-- A batch with a set that fails to decode does not verify, for any scalars. -/
private theorem batchVerify_eq_false_of_error {sets : Array SignatureSet} {s : SignatureSet}
    (hs : s ∈ sets) (herr : ∀ r, ∃ e, weightedSet (s, r) = .error e)
    (r : Fin sets.size → Fr) : batchVerify sets (Array.ofFn r) = false := by
  unfold batchVerify
  split
  · rfl
  · cases hm : (sets.zip (Array.ofFn r)).mapM weightedSet with
    | error e => rfl
    | ok terms =>
      exfalso
      obtain ⟨hsz, hidx⟩ := array_mapM_ok hm
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hs
      have hi : j < (sets.zip (Array.ofFn r)).size := by simp [hj]
      have h := hidx j hi (hsz ▸ hi)
      have hz : (sets.zip (Array.ofFn r))[j] = (sets[j], r ⟨j, hj⟩) := by simp
      obtain ⟨e, he⟩ := herr (r ⟨j, hj⟩)
      rw [hz, he] at h
      cases h

/-- A batch of decoded sets passes exactly when the weighted differences sum to zero. -/
private theorem batchVerify_iff {sets : Array SignatureSet} {scalars : Array Fr}
    (hne : sets.size ≠ 0) (hsize : sets.size = scalars.size) (hzero : (0 : Fr) ∉ scalars)
    {R : SignatureSet → G2}
    {xP : SignatureSet → G1} {Q : SignatureSet → G2} {c a b : SignatureSet → Fr}
    (hdec : ∀ s ∈ sets, Decoded s (R s) (xP s) (Q s) (c s) (a s) (b s)) :
    batchVerify sets scalars = true ↔
      ((sets.zip scalars).toList.map fun p => p.2 * (c p.1 - a p.1 * b p.1)).sum = 0 := by
  have hmem : ∀ p ∈ (sets.zip scalars).toList, p.1 ∈ sets := fun p hp =>
    mem_of_mem_zip_toList hp
  -- The weighted terms of every set are known, so the map over the batch succeeds.
  have hmapM : (sets.zip scalars).mapM weightedSet = .ok
      (((sets.zip scalars).toList.map fun p =>
        (G2.mul (R p.1) p.2, (G1.neg (G1.mul (xP p.1) p.2), Q p.1))).toArray) := by
    rw [Array.mapM_eq_mapM_toList,
      mapM_eq_ok_map fun p hp => (hdec p.1 (hmem p hp)).1 p.2]
    rfl
  unfold batchVerify
  have hempty : sets ≠ #[] := fun h => hne (by simp [h])
  rw [show (sets.isEmpty || sets.size != scalars.size || scalars.contains 0) = false by
    simp [hempty, hsize, hzero]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hmapM]
  dsimp only
  generalize (sets.zip scalars).toList = l at hmem ⊢
  have hrep : ∀ p ∈ l, G2.Represents (G2.mul (R p.1) p.2) (p.2 * c p.1) := fun p hp =>
    (hdec p.1 (hmem p hp)).2.1.mul p.2
  have hσ := foldl_add_represents l (fun p => G2.mul (R p.1) p.2) (fun p => p.2 * c p.1) hrep
    G2.represents_zero
  -- The sum of the weighted signatures is a fold over the list of terms.
  have hfold : ((l.map fun p =>
        (G2.mul (R p.1) p.2, (G1.neg (G1.mul (xP p.1) p.2), Q p.1))).toArray.foldl
        (fun acc t => G2.add acc t.1) G2.zero) =
      l.foldl (fun acc p => G2.add acc (G2.mul (R p.1) p.2)) G2.zero := by
    rw [← Array.foldl_toList, List.toList_toArray, List.foldl_map]
  rw [hfold]
  generalize l.foldl (fun acc p => G2.add acc (G2.mul (R p.1) p.2)) G2.zero = σ at hσ ⊢
  -- One pair for the sum of the signatures, then one for each set.
  have hpairs : #[(G1.generator, σ)] ++ (l.map fun p =>
        (G2.mul (R p.1) p.2, (G1.neg (G1.mul (xP p.1) p.2), Q p.1))).toArray.map (·.2) =
      ((G1.generator, σ) :: l.map fun p => (G1.neg (G1.mul (xP p.1) p.2), Q p.1)).toArray := by
    simp
  rw [hpairs]
  refine (pairingLaws.pairingCheck_iff
    ((G1.generator, σ) :: l.map fun p => (G1.neg (G1.mul (xP p.1) p.2), Q p.1))
    (1 :: l.map fun p => -(p.2 * a p.1))
    ((0 + (l.map fun p => p.2 * c p.1).sum) :: l.map fun p => b p.1)
    (by rw [List.length_cons, List.length_map, List.length_cons, List.length_map])
    (by rw [List.length_cons, List.length_map, List.length_cons, List.length_map]) ?_).trans ?_
  · intro i hi
    cases i with
    | zero => exact ⟨G1.represents_generator, hσ⟩
    | succ i =>
      simp only [List.length_cons, List.length_map, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ, List.getElem_map]
      have hd := hdec _ (hmem _ (List.getElem_mem hi))
      exact ⟨(hd.2.2.1.mul _).neg, hd.2.2.2.1⟩
  · rw [batch_scalars l (fun p => p.2) (fun p => c p.1) (fun p => a p.1) (fun p => b p.1)]

/-- An empty batch does not verify. -/
theorem batchVerify_empty (scalars : Array Fr) : batchVerify #[] scalars = false := by
  unfold batchVerify
  simp

/-- A batch whose count of scalars differs from its count of sets does not verify. -/
theorem batchVerify_eq_false_of_size_ne {sets : Array SignatureSet} {scalars : Array Fr}
    (h : sets.size ≠ scalars.size) : batchVerify sets scalars = false := by
  unfold batchVerify
  simp [h]

/-- A batch with a zero scalar does not verify. -/
theorem batchVerify_eq_false_of_zero_mem {sets : Array SignatureSet} {scalars : Array Fr}
    (h : (0 : Fr) ∈ scalars) : batchVerify sets scalars = false := by
  unfold batchVerify
  simp [h]

/-- **Completeness.** A non-empty batch of sets that each verify passes.

Each set takes one nonzero scalar. -/
theorem batchVerify_of_forall_verify {sets : Array SignatureSet} (hne : sets.size ≠ 0)
    (h : ∀ s ∈ sets, verify s.pubkey s.message s.signature = true) {scalars : Array Fr}
    (hsize : scalars.size = sets.size) (hzero : (0 : Fr) ∉ scalars) :
    batchVerify sets scalars = true := by
  -- Every set verifies, so none fails to decode.
  have hall : ∀ s ∈ sets, ∃ R xP Q c a b, Decoded s R xP Q c a b := fun s hs => by
    obtain ⟨pk, msg, sig⟩ := s
    rcases decode_cases pk msg sig with ⟨-, hv⟩ | hdec
    · exact absurd (h _ hs) (by rw [hv]; decide)
    · exact hdec
  choose! R xP Q c a b hdec using hall
  refine (batchVerify_iff hne hsize.symm hzero hdec).mpr (List.sum_eq_zero fun x hx => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  -- Each term vanishes, since the scalars of a verified set satisfy `c = a * b`.
  have hcab := ((hdec p.1 (mem_of_mem_zip_toList hp)).2.2.2.2).mp (h p.1 (mem_of_mem_zip_toList hp))
  rw [hcab, sub_self, mul_zero]

/-- **Soundness.** If one of `n` sets does not verify, at most `|S|^(n - 1)` vectors of `S^n` pass.

So scalars drawn uniformly and independently from a non-empty `S` pass with probability `≤ 1/|S|`.

They must be drawn after the sets are fixed. -/
theorem card_batchVerify_le {sets : Array SignatureSet}
    (h : ∃ s ∈ sets, verify s.pubkey s.message s.signature = false) (S : Finset Fr) :
    ((Fintype.piFinset fun _ : Fin sets.size => S).filter
      fun r => batchVerify sets (Array.ofFn r) = true).card ≤ S.card ^ (sets.size - 1) := by
  by_cases hall : ∀ s ∈ sets, ∃ R xP Q c a b, Decoded s R xP Q c a b
  · choose! R xP Q c a b hdec using hall
    obtain ⟨s, hs, hv⟩ := h
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hs
    have hne : sets.size ≠ 0 := by omega
    -- The failing set gives a nonzero coefficient of the linear form.
    have hdj : c sets[j] - a sets[j] * b sets[j] ≠ 0 := by
      refine sub_ne_zero.mpr fun hcab => ?_
      have := ((hdec _ hs).2.2.2.2).mpr hcab
      rw [hv] at this
      cases this
    refine le_trans (Finset.card_le_card fun r hr => ?_)
      (card_filter_sum_mul_eq_zero_le (fun i : Fin sets.size => c sets[i] - a sets[i] * b sets[i])
        (j := ⟨j, hj⟩) hdj S)
    obtain ⟨hrS, hr⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hrS, ?_⟩
    -- A batch that passes has no zero scalar.
    have hzero : (0 : Fr) ∉ Array.ofFn r := fun h0 => by
      rw [batchVerify_eq_false_of_zero_mem h0] at hr
      cases hr
    have hsum := (batchVerify_iff hne (by simp) hzero hdec).mp hr
    rw [sum_zip_ofFn sets r fun s => c s - a s * b s] at hsum
    exact hsum
  · -- Some set fails to decode, so no scalars pass.
    push Not at hall
    obtain ⟨s, hs, hno⟩ := hall
    rcases decode_cases s.pubkey s.message s.signature with ⟨herr, -⟩ | ⟨R, xP, Q, c, a, b, hdec⟩
    · have hempty : ((Fintype.piFinset fun _ : Fin sets.size => S).filter
          fun r => batchVerify sets (Array.ofFn r) = true) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun r _ => ?_
        rw [batchVerify_eq_false_of_error hs herr r]
        decide
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · exact absurd hdec (hno R xP Q c a b)

end Signatures

end EthLib.Cryptography.Bls
