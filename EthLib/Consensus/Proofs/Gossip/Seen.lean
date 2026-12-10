module

public import EthLib.Consensus.Gossip.Seen

/-!
# Proofs: the bits that a node has seen cover new bits

Earlier bits cover new bits when some of them have the same length and set each bit that is set.

Seeing more bits keeps every cover.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Two lists of one length: each bit set in the second is set in the first, pair by pair. -/
private theorem all_zip_implies_iff (a b : List Bool) (hlen : a.length = b.length) :
    ((a.zip b).all fun p => !p.2 || p.1) = true ↔
      ∀ (i : Nat) (hb : i < b.length), b[i] = true → a[i]'(hlen.symm ▸ hb) = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      constructor
      · intro _ i hb; simp at hb
      · intro _; rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih ys hlen]
      constructor
      · intro ⟨hhead, htail⟩ i hb hbi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hbi ⊢
          rw [hbi] at hhead
          simpa using hhead
        | succ j =>
          exact htail j (Nat.lt_of_succ_lt_succ hb) hbi
      · intro hall
        refine ⟨?_, ?_⟩
        · cases hy : y
          · rfl
          · have h0 := hall 0 (Nat.zero_lt_succ _) hy
            simp only [List.getElem_cons_zero] at h0
            simp [h0]
        · intro j hj hbj
          exact hall (j + 1) (Nat.succ_lt_succ hj) hbj

/-- Earlier bits cover new bits exactly when one of them has their length and sets their bits. -/
theorem isNonStrictSuperset_eq_true_iff (seenBits : List (List Bool)) (newBits : List Bool) :
    isNonStrictSuperset seenBits newBits = true ↔
      ∃ prior ∈ seenBits, ∃ hlen : prior.length = newBits.length,
        ∀ (i : Nat) (hi : i < newBits.length),
          newBits[i] = true → prior[i]'(hlen.symm ▸ hi) = true := by
  unfold isNonStrictSuperset
  rw [List.any_eq_true]
  constructor
  · intro ⟨prior, hmem, hcond⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨prior, hmem, hcond.1, (all_zip_implies_iff prior newBits hcond.1).mp hcond.2⟩
  · intro ⟨prior, hmem, hlen, himp⟩
    refine ⟨prior, hmem, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hlen, (all_zip_implies_iff prior newBits hlen).mpr himp⟩

/-- Earlier bits that cover new bits still cover them once more bits are seen. -/
theorem isNonStrictSuperset_mono {s1 s2 : List (List Bool)} {b : List Bool}
    (hsub : s1 ⊆ s2) (h1 : isNonStrictSuperset s1 b = true) :
    isNonStrictSuperset s2 b = true := by
  obtain ⟨p, hp, hlen, himp⟩ := (isNonStrictSuperset_eq_true_iff s1 b).mp h1
  exact (isNonStrictSuperset_eq_true_iff s2 b).mpr ⟨p, hsub hp, hlen, himp⟩

end EthLib.Consensus
