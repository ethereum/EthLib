module

public import EthLib.Cryptography.Unicode
import EthLib.Base.Proofs.Toolchain.ArrayBinSearch

/-!
# Proofs: NFKD normalization

Canonical ordering only reorders characters.

Text below U+00A0, which holds all of ASCII, is already in NFKD form.
-/

@[expose] public section

namespace EthLib.Cryptography.Unicode

/-! ## Lookups in the tables -/

/-- A value found in a table belongs to an entry of that code point. -/
theorem exists_mem_of_lookup_eq_some {α : Type} [Inhabited α] {table : Array (Nat × α)}
    {code : Nat} {value : α} (h : lookup table code = some value) :
    ∃ entry ∈ table, entry.1 = code ∧ entry.2 = value := by
  unfold lookup at h
  obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨mem, below, above⟩ := Base.Toolchain.Array.binSearch_some found
  -- The entry found is neither below nor above the code point, so it has that code point.
  refine ⟨entry, mem, ?_, rfl⟩
  simp only [decide_eq_false_iff_not, Nat.not_lt] at below above
  omega

/-- A code point below every key of a table has no value in it. -/
theorem lookup_eq_none_of_lt {α : Type} [Inhabited α] {table : Array (Nat × α)} {code bound : Nat}
    (keys : table.toList.all (fun entry => decide (bound ≤ entry.1)) = true)
    (below : code < bound) :
    lookup table code = none := by
  cases h : lookup table code with
  | none => rfl
  | some value =>
    -- A value would come from an entry of that code point, which lies below every key.
    obtain ⟨entry, mem, rfl, -⟩ := exists_mem_of_lookup_eq_some h
    have := List.all_eq_true.mp keys entry (Array.mem_toList_iff.mpr mem)
    simp only [decide_eq_true_eq] at this
    omega

/-- Every key of the combining classes is at least U+0300. -/
theorem combiningClasses_keys :
    Data.combiningClasses.toList.all (fun entry => decide (0x300 ≤ entry.1)) = true := by
  -- The table is a concatenation of small parts, and each part is checked on its own.
  simp only [Data.combiningClasses, List.toList_toArray, List.all_append, Bool.and_eq_true]
  and_intros <;> decide +kernel

/-- Every key of the decompositions is at least U+00A0. -/
theorem decompositions_keys :
    Data.decompositions.toList.all (fun entry => decide (0xA0 ≤ entry.1)) = true := by
  -- The table is a concatenation of small parts, and each part is checked on its own.
  simp only [Data.decompositions, List.toList_toArray, List.all_append, Bool.and_eq_true]
  and_intros <;> decide +kernel

/-! ## Characters below U+00A0 -/

/-- A character below U+0300 is a starter, of combining class zero. -/
theorem combiningClass_of_lt {c : Char} (below : c.toNat < 0x300) : combiningClass c = 0 := by
  unfold combiningClass
  rw [lookup_eq_none_of_lt combiningClasses_keys below]
  rfl

/-- A character below U+00A0 decomposes to itself. -/
theorem decompose_of_lt {c : Char} (below : c.toNat < 0xA0) : decompose c = [c] := by
  unfold decompose
  -- Not a Hangul syllable, and not in the table, so the character stays as it is.
  have notHangul : ¬(0xAC00 ≤ c.toNat ∧ c.toNat < 0xAC00 + 11172) := by omega
  simp only [notHangul, ↓reduceIte, lookup_eq_none_of_lt decompositions_keys below,
    Option.getD_none, List.map_cons, List.map_nil, Char.ofNat_toNat]

/-! ## Canonical ordering -/

/-- Sorting a run only reorders the run. -/
theorem sortMarks_perm (marks : List (Char × Nat)) : (sortMarks marks).Perm marks :=
  List.mergeSort_perm _ _

/-- An empty run sorts to itself. -/
@[simp] theorem sortMarks_nil : sortMarks [] = [] := by
  simp [sortMarks]

/-- A sorted run has its classes in order. -/
theorem sortMarks_sorted (marks : List (Char × Nat)) :
    (sortMarks marks).Pairwise fun a b => a.2 ≤ b.2 := by
  have := List.pairwise_mergeSort (le := fun a b : Char × Nat => decide (a.2 ≤ b.2))
    (fun _ _ _ hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total a.2 b.2) marks
  simpa [sortMarks] using this

/-- A sorted run keeps the marks of each class in their order (§3.11.5). -/
theorem sortMarks_stable (marks : List (Char × Nat)) (rank : Nat) :
    (marks.filter (·.2 = rank)).Sublist (sortMarks marks) := by
  apply List.sublist_mergeSort
    (fun _ _ _ hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simpa using Nat.le_total a.2 b.2)
  · -- The marks of one class are pairwise in order, since their classes are equal.
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    simp [ha.2, hb.2]
  · exact List.filter_sublist

/-- A fold whose steps keep the characters seen, in some order, keeps them all. -/
private theorem foldl_perm (f : Array Char × List (Char × Nat) → Char →
      Array Char × List (Char × Nat))
    (step : ∀ acc c, ((f acc c).1.toList ++ (f acc c).2.map Prod.fst).Perm
      (acc.1.toList ++ acc.2.map Prod.fst ++ [c])) :
    ∀ (chars : List Char) (acc : Array Char × List (Char × Nat)),
      ((chars.foldl f acc).1.toList ++ (chars.foldl f acc).2.map Prod.fst).Perm
        (acc.1.toList ++ acc.2.map Prod.fst ++ chars)
  | [], acc => by simp
  | c :: chars, acc => by
    simp only [List.foldl_cons]
    refine (foldl_perm f step chars (f acc c)).trans ?_
    -- One step, then the rest.
    have := (step acc c).append_right chars
    simpa [List.append_assoc] using this

/-- The output of such a fold from an empty start, then its last run, reorders the input. -/
private theorem foldl_flush_perm (f : Array Char × List (Char × Nat) → Char →
      Array Char × List (Char × Nat))
    (step : ∀ acc c, ((f acc c).1.toList ++ (f acc c).2.map Prod.fst).Perm
      (acc.1.toList ++ acc.2.map Prod.fst ++ [c]))
    (chars : List Char) :
    (match chars.foldl f ((#[] : Array Char), []) with
      | (out, marks) => (out ++ (sortMarks marks.reverse).map Prod.fst).toList).Perm chars := by
  have key := foldl_perm f step chars ((#[] : Array Char), [])
  revert key
  -- Name the result of the fold, so the match on it reduces.
  generalize chars.foldl f ((#[] : Array Char), []) = result
  obtain ⟨out, marks⟩ := result
  intro key
  refine List.Perm.trans ?_ (by simpa using key)
  simp only [Array.toList_appendList]
  exact List.Perm.append_left _
    (((sortMarks_perm _).trans (List.reverse_perm _)).map Prod.fst)

/-- Canonical ordering only reorders the characters. -/
theorem canonicalOrder_perm (chars : List Char) : (canonicalOrder chars).Perm chars := by
  unfold canonicalOrder
  apply foldl_flush_perm
  · intro acc c
    obtain ⟨out, marks⟩ := acc
    dsimp only
    split
    · simp only [Array.toList_push, Array.toList_appendList, List.map_nil, List.append_nil,
        List.append_assoc]
      refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
      exact (((sortMarks_perm _).trans (List.reverse_perm _)).map Prod.fst)
    · simp only [List.map_cons, List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact (List.perm_append_singleton c _).symm

/-- A fold whose steps push a starter onto an empty run leaves a list of starters as it is. -/
private theorem foldl_starters (f : Array Char × List (Char × Nat) → Char →
      Array Char × List (Char × Nat))
    (step : ∀ out c, combiningClass c = 0 → f (out, []) c = (out.push c, [])) :
    ∀ (chars : List Char) (out : Array Char), (∀ c ∈ chars, combiningClass c = 0) →
      chars.foldl f (out, []) = (out ++ chars.toArray, [])
  | [], out, _ => by simp
  | c :: chars, out, starters => by
    simp only [List.foldl_cons, step out c (starters c (by simp))]
    rw [foldl_starters f step chars (out.push c) (fun d hd => starters d (by simp [hd]))]
    simp

/-- Canonical ordering leaves a list of starters as it is. -/
theorem canonicalOrder_of_starters {chars : List Char}
    (starters : ∀ c ∈ chars, combiningClass c = 0) : canonicalOrder chars = chars := by
  unfold canonicalOrder
  rw [foldl_starters _ (fun out c h => by simp [h]) chars #[] starters]
  simp

/-- A fold whose steps only append to the output runs alike from any output. -/
private theorem foldl_from_output (f : Array Char × List (Char × Nat) → Char →
      Array Char × List (Char × Nat))
    (step : ∀ out marks c,
      f (out, marks) c = (out ++ (f (#[], marks) c).1, (f (#[], marks) c).2)) :
    ∀ (chars : List Char) (out : Array Char) (marks : List (Char × Nat)),
      chars.foldl f (out, marks) =
        (out ++ (chars.foldl f (#[], marks)).1, (chars.foldl f (#[], marks)).2)
  | [], out, marks => by simp
  | c :: chars, out, marks => by
    simp only [List.foldl_cons]
    rw [step out marks c, foldl_from_output f step chars (out ++ _) _,
      foldl_from_output f step chars (f (#[], marks) c).1 _]
    simp [Array.append_assoc]

/-- Canonical ordering leaves a prefix of starters in place, and orders the rest alone. -/
theorem canonicalOrder_append_of_starters {pre : List Char}
    (starters : ∀ c ∈ pre, combiningClass c = 0) (rest : List Char) :
    canonicalOrder (pre ++ rest) = pre ++ canonicalOrder rest := by
  unfold canonicalOrder
  rw [List.foldl_append, foldl_starters _ (fun out c h => by simp [h]) pre #[] starters,
    foldl_from_output _ (fun out marks c => by
      dsimp only
      split <;> simp [← Array.toList_inj]) rest]
  simp

/-! ## NFKD -/

/-- Characters below U+00A0 decompose to themselves. -/
private theorem flatMap_decompose_of_lt {chars : List Char} (low : ∀ c ∈ chars, c.toNat < 0xA0) :
    chars.flatMap decompose = chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    rw [List.flatMap_cons, decompose_of_lt (low c (by simp)),
      ih fun d hd => low d (by simp [hd])]
    rfl

/-- Text below U+00A0, which holds all of ASCII, is its own NFKD form. -/
theorem nfkd_of_lt {text : String} (below : ∀ c ∈ text.toList, c.toNat < 0xA0) :
    nfkd text = text := by
  unfold nfkd
  -- Each character decomposes to itself, and is a starter, so ordering changes nothing.
  rw [flatMap_decompose_of_lt below]
  rw [canonicalOrder_of_starters fun c hc => combiningClass_of_lt (by have := below c hc; omega)]
  exact String.ofList_toList

/-- A prefix below U+00A0 stays as it is, and the rest is normalized alone. -/
theorem nfkd_append_of_lt {pre : String} (below : ∀ c ∈ pre.toList, c.toNat < 0xA0)
    (rest : String) : nfkd (pre ++ rest) = pre ++ nfkd rest := by
  unfold nfkd
  -- Each character of the prefix decomposes to itself, and is a starter.
  rw [String.toList_append, List.flatMap_append, flatMap_decompose_of_lt below,
    canonicalOrder_append_of_starters fun c hc => combiningClass_of_lt
      (by have := below c hc; omega)]
  apply String.ext
  simp [String.toList_ofList]

end EthLib.Cryptography.Unicode
