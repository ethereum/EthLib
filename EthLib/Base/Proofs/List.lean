module

public import Batteries.Data.List.Basic
public import EthLib.Base.List
import Batteries.Data.List.Lemmas
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

/-!
# `Base.Proofs.List`

Facts about lists that Lean core does not prove and that several layers use.

They cover duplicates, sums and their bounds, the front of a list, searches in arrays and maxima.

They also read a list joined from pieces of one length.

They also split a list at the first element that fails a test, and join the two parts back.

They also read a prefix or a suffix off a list that starts or ends with it.

The prefix reader is also a test of the prefix, then a drop of its length.

They also read an index as a split of a list, and place each element after a merge sort.
-/

@[expose] public section

namespace EthLib.Base

/-- An element of lists joined by a separator is in the separator or in one of the lists. -/
theorem mem_intercalate {α : Type} {c : α} {sep : List α} {ls : List (List α)}
    (h : c ∈ sep.intercalate ls) : c ∈ sep ∨ ∃ l ∈ ls, c ∈ l := by
  match ls, h with
  | [], h => simp at h
  | [l], h => exact .inr ⟨l, by simp, by simpa using h⟩
  | l :: l' :: ls, h =>
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inr ⟨l, by simp, h⟩
    · exact .inl h
    · rcases mem_intercalate h with h | ⟨m, hm, h⟩
      · exact .inl h
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, h⟩

/-- Lists joined by one separator are the first list, then the separator before each other one. -/
theorem intercalate_singleton_cons {α : Type} (sep : α) :
    ∀ (l : List α) (ls : List (List α)), [sep].intercalate (l :: ls) = l ++ ls.flatMap (sep :: ·) :=
  fun
  | l, [] => by simp
  | l, l' :: ls => by
    rw [List.intercalate_cons_cons, intercalate_singleton_cons sep l' ls]
    simp

/-- A list that starts with a prefix leaves what follows the prefix. -/
theorem isPrefixOf?_append {α : Type} [BEq α] [ReflBEq α] :
    (pre rest : List α) → pre.isPrefixOf? (pre ++ rest) = some rest
  | [], _ => rfl
  | c :: pre, rest => by simp [List.isPrefixOf?, isPrefixOf?_append pre rest]

/-- The rest after a prefix, read as a test of the prefix, then a drop of its length. -/
theorem isPrefixOf?_eq_ite {α : Type} [BEq α] :
    (pre cs : List α) → pre.isPrefixOf? cs =
      if pre.isPrefixOf cs then some (cs.drop pre.length) else none
  | [], cs => by simp [List.isPrefixOf?]
  | _ :: _, [] => by simp [List.isPrefixOf?]
  | p :: pre, c :: cs => by
    by_cases h : (p == c) = true
    · simp [List.isPrefixOf?, List.isPrefixOf, h, isPrefixOf?_eq_ite pre cs]
    · simp [List.isPrefixOf?, List.isPrefixOf, h]

/-- A list that ends with a suffix gives back the start. -/
theorem isSuffixOf?_append {α : Type} [BEq α] [LawfulBEq α] (start suf : List α) :
    suf.isSuffixOf? (start ++ suf) = some start :=
  List.isSuffixOf?_eq_some_iff_append_eq.mpr rfl

/-- Removing the duplicates of a list leaves a list in which each element comes once. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  -- The recursion removes the head from the tail, so it runs on the length.
  suffices ∀ n, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup from this _ l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l short
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp short)]
    exact List.nodup_nil
  | succ n ih =>
    intro l short
    cases l with
    | nil => exact List.nodup_nil
    | cons head tail =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun mem => ?_, ih _ ?_⟩
      · rw [List.mem_eraseDups, List.mem_filter] at mem
        simp at mem
      · exact Nat.le_trans (List.length_filter_le _ _) (by simpa using short)

/-- Removing the duplicates of a list by a test keeps a part of it, in order. -/
theorem eraseDupsBy_sublist {α : Type} (r : α → α → Bool) :
    ∀ l : List α, (l.eraseDupsBy r).Sublist l
  | [] => List.Sublist.slnil
  | head :: tail => by
    rw [List.eraseDupsBy_cons]
    exact ((eraseDupsBy_sublist r _).trans List.filter_sublist).cons_cons head
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Two lists related item by item have the same length. -/
theorem length_eq_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => congrArg (· + 1) (length_eq_of_forall₂ rest)

/-- The first items of a zip are a prefix of the first list. -/
theorem map_fst_zip_prefix {α β : Type} (xs : List α) (ys : List β) :
    (xs.zip ys).map Prod.fst <+: xs := by
  rw [List.zip_eq_zip_take_min, List.map_fst_zip (by simp)]
  exact List.take_prefix _ _

/-- A relation that holds pairwise on a list holds pairwise on the first items of its zip. -/
theorem pairwise_zip_of_pairwise {α β : Type} {R : α → α → Prop} {xs : List α}
    (holds : xs.Pairwise R) (ys : List β) : (xs.zip ys).Pairwise fun a b => R a.1 b.1 :=
  List.pairwise_map.mp (holds.sublist (map_fst_zip_prefix xs ys).sublist)

/-- The keys of a list without repeated keys are its keys without duplicates. -/
theorem map_eraseDupsBy {α β : Type} [BEq β] (key : α → β) :
    ∀ l : List α, (l.eraseDupsBy fun a b => key a == key b).map key = (l.map key).eraseDups
  | [] => rfl
  | head :: tail => by
    rw [List.eraseDupsBy_cons, List.map_cons, map_eraseDupsBy key, List.map_cons,
      List.eraseDups_cons, List.filter_map]
    congr 3
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- An element that a filter keeps sits in the list after kept elements and dropped ones. -/
theorem eq_append_cons_of_filter {α : Type} {p : α → Bool} {l before after : List α} {a : α}
    (kept : l.filter p = before ++ a :: after) :
    ∃ front back, l = front ++ a :: back ∧ ∀ x ∈ front, x ∈ before ∨ p x = false := by
  obtain ⟨l₁, l₂, rfl, first, second⟩ := List.filter_eq_append_iff.1 kept
  obtain ⟨m₁, m₂, rfl, dropped, -, -⟩ := List.filter_eq_cons_iff.1 second
  refine ⟨l₁ ++ m₁, m₂, by simp, fun x mem => ?_⟩
  rcases List.mem_append.1 mem with early | late
  · by_cases keep : p x = true
    · exact .inl (first ▸ List.mem_filter.2 ⟨early, keep⟩)
    · exact .inr (by simpa using keep)
  · exact .inr (by simpa using dropped x late)

/-- Each element that removing repeated keys keeps is the first of its key in the list. -/
theorem eq_append_cons_of_mem_eraseDupsBy {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    {a : α} : ∀ l : List α, a ∈ l.eraseDupsBy (fun x y => key x == key y) →
      ∃ front back, l = front ++ a :: back ∧ ∀ x ∈ front, key x ≠ key a
  | [], mem => by simp at mem
  | head :: tail, mem => by
    rw [List.eraseDupsBy_cons, List.mem_cons] at mem
    rcases mem with rfl | later
    · exact ⟨[], tail, rfl, by simp⟩
    · -- The element is first of its key among the elements of another key than the head.
      obtain ⟨front, back, split, first⟩ := eq_append_cons_of_mem_eraseDupsBy key _ later
      have other : key a ≠ key head := by
        have kept := (List.mem_filter.1 (split ▸ List.mem_append_right front
          (List.mem_cons_self (a := a) (l := back))))
        simpa using kept.2
      obtain ⟨front', back', rfl, sorted⟩ := eq_append_cons_of_filter split
      refine ⟨head :: front', back', rfl, fun x mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | rest
      · exact fun same => other same.symm
      · rcases sorted x rest with known | dropped
        · exact first x known
        · -- A dropped element has the key of the head, which is not the key of the element.
          have keyed : key x = key head := by simpa using dropped
          exact fun same => other (same ▸ keyed)
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Two maps that agree on a list keep the same elements of it. -/
theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  -- Mathlib proves the same fact, and this copy keeps the base layer free of Mathlib.
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      filterMap_congr fun b hb => h b (by simp [hb])]

/-- Each term at least `low` makes the sum at least the count times `low`. -/
theorem le_sum_map {α : Type} {f : α → Nat} {low : Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, low ≤ f x) → xs.length * low ≤ (xs.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have := le_sum_map (xs := xs) fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Each term at most `high` makes the sum at most the count times `high`. -/
theorem sum_map_le {α : Type} {f : α → Nat} {high : Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ high) → (xs.map f).sum ≤ xs.length * high
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have := sum_map_le (xs := xs) fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- One piece of `k` items for each item of a list, joined, has `k` times as many items. -/
theorem length_flatMap_eq_mul {α β : Type} {f : α → List β} {k : Nat} :
    ∀ {xs : List α}, (∀ a ∈ xs, (f a).length = k) → (xs.flatMap f).length = k * xs.length
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.flatMap_cons, List.length_append, each x List.mem_cons_self,
      length_flatMap_eq_mul fun a member => each a (List.mem_cons_of_mem x member),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- For `j < k`, item `k * i + j` of pieces of `k` items each, joined, is item `j` of piece `i`.

Past the last piece, both reads are absent. -/
theorem getElem?_flatMap_mul_add {α β : Type} {f : α → List β} {k j : Nat} (inside : j < k) :
    ∀ {xs : List α}, (∀ a ∈ xs, (f a).length = k) →
      ∀ i, (xs.flatMap f)[k * i + j]? = xs[i]?.bind fun a => (f a)[j]?
  | [], _, _ => by simp
  | x :: xs, each, 0 => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [each x List.mem_cons_self]; exact inside)]
    rfl
  | x :: xs, each, i + 1 => by
    rw [List.flatMap_cons, show k * (i + 1) + j = (f x).length + (k * i + j) by
        rw [each x List.mem_cons_self, Nat.mul_succ]; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      getElem?_flatMap_mul_add inside (fun a member => each a (List.mem_cons_of_mem x member)) i]
    rfl

/-- Bounds on each term of a sum bound it by the sum of those bounds. -/
theorem sum_map_le_sum_map {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have := sum_map_le_sum_map (xs := xs) fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The sum over the entries that pass a test is at most the sum over all entries. -/
theorem sum_map_filter_le {α : Type} {test : α → Bool} {f : α → Nat} :
    ∀ {xs : List α}, ((xs.filter test).map f).sum ≤ (xs.map f).sum
  | [] => by simp
  | x :: xs => by
    have rest := sum_map_filter_le (test := test) (f := f) (xs := xs)
    cases passes : test x <;> simp [passes] <;> omega

/-- Offset sums over the first positions compare when their terms compare at one position.

Each other term of the left sum must be at most the term of the right sum at its position. -/
theorem add_sum_map_range_le {f g : Nat → Nat} {i a c : Nat} :
    ∀ {count : Nat}, i < count → a + f i ≤ c + g i → (∀ j < count, j ≠ i → f j ≤ g j) →
      a + ((List.range count).map f).sum ≤ c + ((List.range count).map g).sum
  | 0, inside, _, _ => absurd inside (Nat.not_lt_zero _)
  | count + 1, inside, here, others => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases last : i = count
    · subst last
      have below := sum_map_le_sum_map (xs := List.range i) (f := f) (g := g) fun j member =>
        others j (by have := List.mem_range.mp member; omega)
          (by have := List.mem_range.mp member; omega)
      omega
    · have below := add_sum_map_range_le (count := count) (by omega) here
        (fun j lt apart => others j (by omega) apart)
      have top := others count (by omega) (Ne.symm last)
      omega

/-- A sum over the positions of a list, each read with zero by default, is its sum. -/
theorem sum_map_range_getElem? {α : Type} (f : α → Nat) :
    ∀ xs : List α, ((List.range xs.length).map fun i => ((xs[i]?).map f).getD 0).sum =
      (xs.map f).sum
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
    rw [sum_map_range_getElem? f xs]

/-- The sum of two terms at each entry is the sum of the two sums.

Mathlib states it too, and this module imports no Mathlib. -/
theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_add f g xs]
    omega

/-- A factor on the left of every term comes out of the sum. -/
theorem sum_map_mul_left {α : Type} (factor : Nat) (f : α → Nat) :
    ∀ xs : List α, (xs.map fun x => factor * f x).sum = factor * (xs.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, sum_map_mul_left factor f xs]

/-- A factor on the right of every term comes out of the sum. -/
theorem sum_map_mul_right {α : Type} (f : α → Nat) (factor : Nat) :
    ∀ xs : List α, (xs.map fun x => f x * factor).sum = (xs.map f).sum * factor
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, sum_map_mul_right f factor xs]

/-- The quotients of the terms sum to at most the quotient of the sum. -/
theorem sum_map_div_le {α : Type} (f : α → Nat) (divisor : Nat) :
    ∀ xs : List α, (xs.map fun x => f x / divisor).sum ≤ (xs.map f).sum / divisor
  | [] => by simp
  | x :: xs => by
    have rest := sum_map_div_le f divisor xs
    simp only [List.map_cons, List.sum_cons]
    rcases Nat.eq_zero_or_pos divisor with zero | positive
    · subst zero
      simp only [Nat.div_zero] at rest ⊢
      omega
    · refine (Nat.le_div_iff_mul_le positive).mpr ?_
      have first := Nat.div_mul_le_self (f x) divisor
      have second := Nat.div_mul_le_self (xs.map f).sum divisor
      have kept := Nat.mul_le_mul_right divisor rest
      rw [Nat.add_mul]
      omega

/-- Dropping the terms that are 0 keeps a sum. -/
theorem sum_map_filter_ne_zero {α : Type} (f : α → Nat) :
    ∀ xs : List α, ((xs.filter fun x => f x ≠ 0).map f).sum = (xs.map f).sum
  | [] => rfl
  | x :: xs => by
    have ih := sum_map_filter_ne_zero f xs
    by_cases hx : f x = 0 <;> simp_all

/-- Two lists without repeats that each hold every element with a nonzero term give the same sum. -/
theorem sum_map_eq_of_nodup {α : Type} {f : α → Nat} {xs ys : List α} (dx : xs.Nodup)
    (dy : ys.Nodup) (hx : ∀ a, f a ≠ 0 → a ∈ xs) (hy : ∀ a, f a ≠ 0 → a ∈ ys) :
    (xs.map f).sum = (ys.map f).sum := by
  rw [← sum_map_filter_ne_zero f xs, ← sum_map_filter_ne_zero f ys]
  refine List.Perm.sum_nat (List.Perm.map f ?_)
  refine (List.perm_ext_iff_of_nodup (dx.filter _) (dy.filter _)).mpr fun a => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨hy a h.2, h.2⟩, fun h => ⟨hx a h.2, h.2⟩⟩

/-- A change of one term of a sum over distinct elements changes the sum by the same amount.

The two functions agree at every element other than `a`, which the list holds. -/
theorem sum_map_add_eq_of_eq_off {α : Type} {f g : α → Nat} {a : α}
    (h : ∀ x, x ≠ a → g x = f x) :
    ∀ {xs : List α}, xs.Nodup → a ∈ xs → (xs.map g).sum + f a = (xs.map f).sum + g a
  | [], _, ha => absurd ha List.not_mem_nil
  | x :: xs, d, ha => by
    obtain ⟨hx, d⟩ := List.nodup_cons.mp d
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : xs.map g = xs.map f :=
        List.map_congr_left fun y hy => h y fun e => hx (e ▸ hy)
      rw [hrest]
      omega
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hxa
        · exact e
      have := sum_map_add_eq_of_eq_off h d ha'
      rw [h x hxa]
      omega

/-- A sum of a value where a test holds, and zero elsewhere, is its sum over the passing entries. -/
theorem sum_map_ite_eq_sum_filter {α : Type} (test : α → Prop) [DecidablePred test]
    (value : α → Nat) (entries : List α) :
    (entries.map fun entry => if test entry then value entry else 0).sum =
      ((entries.filter fun entry => test entry).map value).sum := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => by_cases passes : test entry <;> simp [passes, ih]

/-- A sum of one at each entry that passes a test, and zero elsewhere, counts those entries. -/
theorem sum_map_ite_one_zero_eq_countP {α : Type} (test : α → Bool) :
    ∀ entries : List α, (entries.map fun entry => if test entry then 1 else 0).sum =
      entries.countP test
  | [] => rfl
  | entry :: rest => by
    cases passes : test entry <;>
      simp [passes, sum_map_ite_one_zero_eq_countP test rest, Nat.add_comm]

/-- Two sums over lists commute. -/
theorem sum_map_sum_comm {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction m with
  | nil => simp [List.map_const']
  | cons b rest ih => simp only [List.map_cons, List.sum_cons, sum_map_add, ih]

/-- The quotients by `k` of the `k` numbers from `n` to `n + k - 1` sum to `n`.

This is Hermite's identity for a natural number. -/
theorem sum_map_range_add_div {k : Nat} (positive : 0 < k) (n : Nat) :
    ((List.range k).map fun i => (n + i) / k).sum = n := by
  induction n with
  | zero =>
    rw [List.map_congr_left (g := fun _ => 0)
      (fun i hi => by rw [Nat.zero_add, Nat.div_eq_of_lt (List.mem_range.mp hi)])]
    simp [List.map_const']
  | succ n ih =>
    -- Moving the window up by one adds the quotient at its top and drops the one at its bottom.
    have shifted : ((List.range (k + 1)).map fun i => (n + i) / k).sum = n + 1 + n / k := by
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      have top : (n + k) / k = n / k + 1 := by simpa using Nat.add_mul_div_left n 1 positive
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, top]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map] at shifted
    simp only [Nat.add_zero] at shifted
    rw [List.map_congr_left (l := List.range k) (g := fun i => (n + 1 + i) / k)
      (fun i _ => by simp only [Function.comp_apply]; congr 1; omega)] at shifted
    omega

/-- The steps of a sequence that never decreases, plus its first term, sum to its last term. -/
theorem sum_map_range_sub_add {f : Nat → Nat} :
    ∀ {n : Nat}, (∀ j < n, f j ≤ f (j + 1)) →
      ((List.range n).map fun j => f (j + 1) - f j).sum + f 0 = f n
  | 0, _ => by simp
  | n + 1, step => by
    have before := sum_map_range_sub_add (n := n) fun j hj => step j (by omega)
    have last := step n (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- A prefix that a predicate keeps is the first elements, as many as it keeps. -/
theorem _root_.List.takeWhile_eq_take {α : Type} (p : α → Bool) :
    ∀ l : List α, l.takeWhile p = l.take (l.takeWhile p).length
  | [] => rfl
  | a :: l => by
    cases h : p a
    · simp [h]
    · simp only [List.takeWhile_cons, h, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg _ (List.takeWhile_eq_take p l)

/-- A run that a predicate keeps, then an element that it does not keep: the kept prefix is the run.

The same holds when nothing follows the run. -/
theorem _root_.List.takeWhile_append_of_head? {α : Type} {p : α → Bool} {run tail : List α}
    (all : ∀ a ∈ run, p a = true) (stop : ∀ a ∈ tail.head?, p a = false) :
    (run ++ tail).takeWhile p = run := by
  rw [List.takeWhile_append_of_pos all]
  rcases tail with _ | ⟨a, tail⟩
  · simp
  · simp [List.takeWhile_cons_of_neg (by simpa using stop a rfl : ¬p a = true)]

/-- A run that a predicate keeps, then an element that it does not keep: dropping leaves the rest.

The same holds when nothing follows the run. -/
theorem _root_.List.dropWhile_append_of_head? {α : Type} {p : α → Bool} {run tail : List α}
    (all : ∀ a ∈ run, p a = true) (stop : ∀ a ∈ tail.head?, p a = false) :
    (run ++ tail).dropWhile p = tail := by
  rw [List.dropWhile_append_of_pos all]
  rcases tail with _ | ⟨a, tail⟩
  · simp
  · simp [List.dropWhile_cons_of_neg (by simpa using stop a rfl : ¬p a = true)]

/-- The run of copies of `a` at the front of a list is that many copies of `a`. -/
theorem _root_.List.takeWhile_beq_eq_replicate {α : Type} [BEq α] [LawfulBEq α] (a : α)
    (l : List α) : l.takeWhile (· == a) = List.replicate (l.takeWhile (· == a)).length a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun b hb => ?_⟩
  simpa using List.all_eq_true.mp (List.all_takeWhile (p := (· == a)) (l := l)) b hb

/-- The loop of a split adds the elements that pass, then stops at the first that fails. -/
private theorem span_loop_append_cons {α : Type} {p : α → Bool} {c : α} {r : List α}
    (hc : p c = false) : ∀ (l acc : List α), (∀ a ∈ l, p a = true) →
      List.span.loop p (l ++ c :: r) acc = (acc.reverse ++ l, c :: r)
  | [], acc, _ => by simp [List.span.loop, hc]
  | a :: l, acc, h => by
    simp only [List.cons_append, List.span.loop, h a List.mem_cons_self]
    rw [span_loop_append_cons hc l (a :: acc) fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp

/-- The loop of a split keeps every element, the passed ones first in their order. -/
private theorem span_loop_append {α : Type} (p : α → Bool) :
    ∀ (l acc : List α), (List.span.loop p l acc).1 ++ (List.span.loop p l acc).2 =
      acc.reverse ++ l
  | [], acc => by simp [List.span.loop]
  | a :: l, acc => by
    cases h : p a
    · simp [List.span.loop, h]
    · simp [List.span.loop, h, span_loop_append p l (a :: acc)]

/-- The two parts of a split, put back together, give the list. -/
theorem _root_.List.span_fst_append_snd {α : Type} (p : α → Bool) (l : List α) :
    (l.span p).1 ++ (l.span p).2 = l := by
  unfold List.span
  simpa using span_loop_append p l []

/-- A list splits at the first element that fails a predicate. -/
theorem _root_.List.span_append_cons {α : Type} {p : α → Bool} {l r : List α} {c : α}
    (hl : ∀ a ∈ l, p a = true) (hc : p c = false) : (l ++ c :: r).span p = (l, c :: r) := by
  unfold List.span
  rw [span_loop_append_cons hc l [] hl]
  simp

/-- The loop of a split keeps every element when all of them pass. -/
private theorem span_loop_of_forall {α : Type} {p : α → Bool} :
    ∀ (l acc : List α), (∀ a ∈ l, p a = true) → List.span.loop p l acc = (acc.reverse ++ l, [])
  | [], acc, _ => by simp [List.span.loop]
  | a :: l, acc, h => by
    simp only [List.span.loop, h a List.mem_cons_self]
    rw [span_loop_of_forall l (a :: acc) fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp

/-- A split keeps the whole list when every element passes the predicate.

Mathlib states it too, and this module imports no Mathlib. -/
theorem _root_.List.span_of_forall {α : Type} {p : α → Bool} {l : List α}
    (hl : ∀ a ∈ l, p a = true) : l.span p = (l, []) := by
  unfold List.span
  rw [span_loop_of_forall l [] hl]
  simp

/-- The loop of a split keeps the run that passes, after the reversed accumulator. -/
private theorem span_loop_eq_takeWhile_dropWhile {α : Type} (p : α → Bool) :
    ∀ (l acc : List α),
      List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | a :: l, acc => by
    cases h : p a <;> simp [List.span.loop, h, span_loop_eq_takeWhile_dropWhile p l]

/-- Every element of the first part of a split passes the predicate. -/
theorem _root_.List.of_mem_span_fst {α : Type} {p : α → Bool} {l : List α} {x : α}
    (mem : x ∈ (l.span p).1) : p x = true := by
  have split : l.span p = (l.takeWhile p, l.dropWhile p) := by
    simpa [List.span] using span_loop_eq_takeWhile_dropWhile p l []
  rw [split] at mem
  exact List.all_eq_true.mp List.all_takeWhile x mem

/-- What a predicate drops from the front is the rest after the prefix it keeps. -/
theorem _root_.List.dropWhile_eq_drop {α : Type} (p : α → Bool) :
    ∀ l : List α, l.dropWhile p = l.drop (l.takeWhile p).length
  | [] => rfl
  | a :: l => by
    cases h : p a
    · simp [h]
    · simp only [List.takeWhile_cons, List.dropWhile_cons, h, ↓reduceIte, List.length_cons,
        List.drop_succ_cons]
      exact List.dropWhile_eq_drop p l

/-- A key is found in a list with one more pair when it is the new key or it was found before. -/
theorem _root_.List.isSome_lookup_cons {α β : Type} [DecidableEq α] (a : α) (b : β)
    (l : List (α × β)) (k : α) :
    (((a, b) :: l).lookup k).isSome = (decide (k = a) || (l.lookup k).isSome) := by
  by_cases h : k = a
  · subst h
    simp [List.lookup]
  · simp only [List.lookup, h, decide_false, Bool.false_or]
    split <;> simp_all

/-- A pair put in front keeps the keys distinct when the list gives its key no value. -/
theorem _root_.List.nodup_map_fst_cons_of_lookup_eq_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} (b : β) (h : l.lookup a = none) (hl : (l.map (·.1)).Nodup) :
    (((a, b) :: l).map (·.1)).Nodup := by
  refine List.nodup_cons.2 ⟨fun hm => ?_, hl⟩
  obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hm
  have := List.lookup_eq_none_iff.1 h x hx
  simp_all

/-- A list gives no value to a key once the pairs with that key are filtered out. -/
theorem _root_.List.lookup_filter_bne_self {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) : (l.filter (·.1 != k)).lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro x hx
  rw [bne_comm]
  exact (List.mem_filter.1 hx).2

/-- A list gives a key the same value once the pairs with another key are filtered out. -/
theorem _root_.List.lookup_filter_bne_of_ne {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) {k k' : α} (h : k' ≠ k) :
    (l.filter (·.1 != k)).lookup k' = l.lookup k' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    by_cases ha : a = k
    · subst ha
      have : (k' == a) = false := by simpa using h
      simp [List.lookup, List.filter, ih, this]
    · have h1 : (a != k) = true := by simpa using ha
      by_cases hk : k' = a
      · subst hk
        simp [List.lookup, List.filter, h1]
      · have : (k' == a) = false := by simpa using hk
        simp [List.lookup, List.filter, h1, ih, this]

/-- In a list without repeats, the first index of the element at `j` is `j`. -/
theorem _root_.List.findIdx?_eq_of_nodup {α : Type} [DecidableEq α] {l : List α}
    (hl : l.Nodup) {j : Nat} (hj : j < l.length) : l.findIdx? (· = l[j]) = some j := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hj, by simp, fun k hk => ?_⟩
  simp only [decide_eq_true_eq]
  intro h
  have := hl.eq_of_getElem_eq (by omega) hj h
  omega

/-- An index holds an element exactly when the list splits there around that element. -/
theorem _root_.List.getElem?_eq_some_iff_append {α : Type} {xs : List α} {i : Nat} {x : α} :
    xs[i]? = some x ↔ ∃ left right, xs = left ++ x :: right ∧ i = left.length := by
  constructor
  · intro found
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨xs.take i, xs.drop (i + 1), ?_, (List.length_take_of_le (Nat.le_of_lt hi)).symm⟩
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · rintro ⟨left, right, rfl, rfl⟩
    simp

/-- A filtered list holds a kept element at the count of the kept elements before it. -/
theorem _root_.List.getElem?_filter_eq_some_iff {α : Type} {xs : List α} {p : α → Bool}
    {i : Nat} {x : α} :
    (xs.filter p)[i]? = some x ↔
      ∃ left right, xs = left ++ x :: right ∧ p x = true ∧ i = (left.filter p).length := by
  rw [List.getElem?_eq_some_iff_append]
  constructor
  · rintro ⟨front, back, split, rfl⟩
    obtain ⟨a, b, rfl, rfl, rest⟩ := List.filter_eq_append_iff.mp split
    obtain ⟨skip, tail, rfl, rejects, keep, rfl⟩ := List.filter_eq_cons_iff.mp rest
    refine ⟨a ++ skip, tail, (List.append_assoc ..).symm, keep, ?_⟩
    rw [List.filter_append, List.filter_eq_nil_iff.mpr rejects, List.append_nil]
  · rintro ⟨left, right, rfl, keep, rfl⟩
    exact ⟨left.filter p, right.filter p, by
      rw [List.filter_append, List.filter_cons_of_pos keep], rfl⟩

/-- Merge sort by a total preorder commutes with a filter. -/
theorem _root_.List.mergeSort_filter {α : Type} {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (keep : α → Bool) (l : List α) :
    (l.filter keep).mergeSort le = (l.mergeSort le).filter keep := by
  -- Each step inserts the head after the sorted tail elements that must come before it.
  have split (a : α) (l : List α) : ∃ front back, l.mergeSort le = front ++ back ∧
      (a :: l).mergeSort le = front ++ a :: back ∧
      (∀ b ∈ front, (!le a b) = true) ∧ ∀ b ∈ back, (!le a b) = false := by
    obtain ⟨front, back, sorted, rest, before⟩ := List.mergeSort_cons trans total a l
    have ordered := List.pairwise_mergeSort trans total (a :: l)
    rw [sorted, List.pairwise_append, List.pairwise_cons] at ordered
    exact ⟨front, back, rest, sorted, before, fun b hb => by simp [ordered.2.1.1 b hb]⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨front, back, rest, sorted, before, after⟩ := split a l
    rw [sorted, List.filter_append]
    by_cases kept : keep a
    · obtain ⟨front', back', rest', sorted', before', after'⟩ := split a (l.filter keep)
      rw [ih, rest, List.filter_append] at rest'
      -- Both splits end their front at the first element that may follow the head.
      have fronts : front' = front.filter keep := by
        rw [← List.takeWhile_append_of_head? before' fun b hb =>
            after' b (List.mem_of_mem_head? hb), ← rest',
          List.takeWhile_append_of_head? (fun b hb => before b (List.mem_filter.mp hb).1)
            fun b hb => after b (List.mem_filter.mp (List.mem_of_mem_head? hb)).1]
      subst fronts
      rw [List.filter_cons_of_pos kept, sorted', List.filter_cons_of_pos kept,
        List.append_cancel_left rest'.symm]
    · rw [List.filter_cons_of_neg kept, List.filter_cons_of_neg kept, ih, rest, List.filter_append]

/-- In a sorted list, an element sits after the strictly earlier ones and its ties to its left. -/
private theorem getElem?_eq_some_iff_of_pairwise {α : Type} {R : α → α → Prop} {xs : List α}
    (ordered : xs.Pairwise R) {i : Nat} {x : α} {earlier tied : α → Bool}
    -- The element ties with itself.
    (self : tied x = true)
    -- The element is not strictly earlier than itself.
    (strict : earlier x = false)
    -- An element ordered before it is either strictly earlier or tied, not both.
    (before : ∀ y, R y x → earlier y = !tied y)
    -- An element ordered after it is not strictly earlier.
    (after : ∀ y, R x y → earlier y = false) :
    -- The index holds the element exactly when the element has a place among its ties.
    xs[i]? = some x ↔
      -- The index counts the strictly earlier elements, then the ties before that place.
      ∃ k, (xs.filter tied)[k]? = some x ∧ i = (xs.filter earlier).length + k := by
  have rank (left right : List α) (split : xs = left ++ x :: right) :
      (xs.filter earlier).length + (left.filter tied).length = left.length := by
    rw [split, List.pairwise_append] at ordered
    have front : left.filter earlier = left.filter (fun y => !tied y) :=
      List.filter_congr fun y hy => before y (ordered.2.2 y hy x List.mem_cons_self)
    have back : right.filter earlier = [] :=
      List.filter_eq_nil_iff.mpr fun y hy =>
        Bool.eq_false_iff.mp (after y ((List.pairwise_cons.mp ordered.2.1).1 y hy))
    rw [split, List.filter_append, List.filter_cons_of_neg (Bool.eq_false_iff.mp strict),
      front, back, List.append_nil, Nat.add_comm, ← List.length_append]
    exact (List.filter_append_perm tied left).length_eq
  constructor
  · intro found
    obtain ⟨left, right, split, rfl⟩ := List.getElem?_eq_some_iff_append.mp found
    exact ⟨_, List.getElem?_filter_eq_some_iff.mpr ⟨left, right, split, self, rfl⟩,
      (rank left right split).symm⟩
  · rintro ⟨k, found, rfl⟩
    obtain ⟨left, right, split, _, rfl⟩ := List.getElem?_filter_eq_some_iff.mp found
    exact List.getElem?_eq_some_iff_append.mpr ⟨left, right, split, rank left right split⟩

/-- Merge sort puts an element after those that must precede it and after its ties to its left. -/
theorem _root_.List.getElem?_mergeSort_eq_some_iff {α : Type} {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    {l : List α} {i : Nat} {x : α} :
    -- The index holds the element exactly when it splits the input there.
    (l.mergeSort le)[i]? = some x ↔
      ∃ left right, l = left ++ x :: right ∧
        -- The index counts the elements that must precede it, then its ties to its left.
        i = (l.filter fun y => !le x y).length +
          (left.filter fun y => le x y && le y x).length := by
  have reflexive : le x x = true := by simpa using total x x
  -- The ties of the element are sorted already, so the sort keeps them in place.
  have ties : (l.mergeSort le).filter (fun y => le x y && le y x) =
      l.filter fun y => le x y && le y x := by
    rw [← List.mergeSort_filter trans total]
    apply List.mergeSort_of_pairwise
    rw [List.pairwise_filter]
    exact List.pairwise_of_forall fun a b first second => by
      simp only [Bool.and_eq_true] at first second
      exact trans a x b first.2 second.1
  rw [getElem?_eq_some_iff_of_pairwise (List.pairwise_mergeSort trans total l)
      (earlier := fun y => !le x y) (tied := fun y => le x y && le y x)
      (by simp [reflexive]) (by simp [reflexive]) (fun y hy => by simp [hy])
      fun y hy => by simp [hy],
    ((List.mergeSort_perm l le).filter _).length_eq, ties]
  constructor
  · rintro ⟨k, found, rfl⟩
    obtain ⟨left, right, split, -, rfl⟩ := List.getElem?_filter_eq_some_iff.mp found
    exact ⟨left, right, split, rfl⟩
  · rintro ⟨left, right, split, rfl⟩
    exact ⟨_, List.getElem?_filter_eq_some_iff.mpr
      ⟨left, right, split, by simp [reflexive], rfl⟩, rfl⟩

/-- Dropping the front where a test holds keeps each member that fails the test. -/
theorem mem_dropWhile_of_eq_false {α : Type} {test : α → Bool} {member : α}
    (failed : test member = false) {list : List α} (found : member ∈ list) :
    member ∈ list.dropWhile test := by
  rw [← List.takeWhile_append_dropWhile (p := test) (l := list), List.mem_append] at found
  rcases found with taken | kept
  · have passed := List.all_eq_true.mp List.all_takeWhile member taken
    rw [failed] at passed
    cases passed
  · exact kept

/-- Numbering the first `i` elements of a list gives the first `i` elements of the numbered list. -/
theorem zipIdx_take {α : Type} (l : List α) (i : Nat) : (l.take i).zipIdx = l.zipIdx.take i := by
  apply List.ext_getElem?
  intro n
  simp only [List.getElem?_zipIdx, List.getElem?_take]
  split <;> simp

/-- An array holds an element that passes a test whenever a search for one finds it. -/
theorem any_eq_true_of_find?_eq_some {α : Type} {p : α → Bool} {xs : Array α} {x : α}
    (found : xs.find? p = some x) : xs.any p = true :=
  Array.any_eq_true'.mpr ⟨x, Array.mem_of_find?_eq_some found, Array.find?_some found⟩

/-- Each element of a list of numbers is at most their largest, folded from zero. -/
theorem le_foldr_max : ∀ {values : List Nat} {value : Nat}, value ∈ values →
    value ≤ values.foldr max 0
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ member => Nat.le_trans (le_foldr_max member) (Nat.le_max_right _ _)

/-- A first match of a longer array that lies in a prefix is the first match there. -/
theorem _root_.Array.findIdx?_of_prefix {α : Type} {u s : Array α} {p : α → Bool} {k : Nat}
    (inside : k < s.size) (same : ∀ j < s.size, u[j]? = s[j]?) (found : u.findIdx? p = some k) :
    s.findIdx? p = some k := by
  obtain ⟨lt, hit, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have get : ∀ j (lj : j < s.size) (lu : j < u.size), u[j] = s[j] := by
    intro j lj lu
    have := same j lj
    rw [Array.getElem?_eq_getElem lu, Array.getElem?_eq_getElem lj] at this
    exact Option.some.inj this
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨inside, ?_, fun j lt' => ?_⟩
  · rw [← get k inside lt]; exact hit
  · rw [← get j (Nat.lt_trans lt' inside) (Nat.lt_trans lt' lt)]; exact earlier j lt'

/-- If pieces of one nonzero length determine their values, so do the joined pieces. -/
theorem flatMap_inj_of_length {α β : Type} {f : α → List β} {n : Nat} (pos : 0 < n)
    (length : ∀ x, (f x).length = n) (inj : ∀ x y, f x = f y → x = y) :
    ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons y l' =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        length] at this
      omega
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        length] at this
      omega
    | cons y l' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hxy, hl⟩ := List.append_inj h (by rw [length, length])
      rw [inj x y hxy, ih hl]

/-- The set built by the pass that finds a repeated element holds exactly the list's elements. -/
private theorem foldr_later_contains {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (l : List α) (y : α) :
    (l.foldr (init := ((∅ : Std.TreeSet α), (none : Option α))) fun x (later, found) =>
      (later.insert x, if later.contains x then some x else found)).1.contains y =
      decide (y ∈ l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    -- Inserting the head adds it to the set of the tail.
    simp only [List.foldr_cons, Std.TreeSet.contains_insert, ih, List.mem_cons]
    by_cases h : x = y <;> simp [h, Ne.symm]

/-- No element of the empty list occurs again. -/
@[simp] theorem firstRepeated_nil {α : Type} [Ord α] :
    firstRepeated ([] : List α) = none :=
  rfl

/-- The first element that occurs again: the head when the tail holds it, else that of the tail. -/
theorem firstRepeated_cons {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    firstRepeated (x :: l) = if x ∈ l then some x else firstRepeated l := by
  -- One step of the pass looks the head up in the set of the tail, which holds the tail.
  simp only [firstRepeated, List.foldr_cons, foldr_later_contains, decide_eq_true_eq]

/-- A list has no element that occurs again exactly when no element occurs twice in it. -/
theorem firstRepeated_eq_none_iff {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (l : List α) :
    firstRepeated l = none ↔ l.Nodup := by
  induction l with
  | nil => simp [firstRepeated]
  | cons x l ih =>
    -- The head repeats exactly when the tail holds it, and otherwise the tail decides.
    rw [firstRepeated_cons, List.nodup_cons]
    by_cases hx : x ∈ l <;> simp [hx, ih]

/-- The scan finds nothing exactly when no element occurs twice, as a test of the list. -/
@[simp] theorem isNone_firstRepeated {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [DecidableEq α] (l : List α) : (firstRepeated l).isNone = decide l.Nodup := by
  rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, decide_eq_true_iff, firstRepeated_eq_none_iff]

/-- The scan finds an element exactly when some element occurs twice, as a test of the list. -/
@[simp] theorem isSome_firstRepeated {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [DecidableEq α] (l : List α) : (firstRepeated l).isSome = !decide l.Nodup := by
  rw [← Option.not_isNone, isNone_firstRepeated]

/-- The element that occurs again occurs at least twice. -/
theorem two_le_count_of_firstRepeated {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : firstRepeated l = some x) : 2 ≤ l.count x := by
  induction l with
  | nil => simp [firstRepeated] at h
  | cons y l ih =>
    rw [firstRepeated_cons] at h
    by_cases hy : y ∈ l
    · -- The head is the repeated element, once at the front and once in the tail.
      obtain rfl : y = x := Option.some.inj (by simpa [hy] using h)
      have := List.count_pos_iff.mpr hy
      simp only [List.count_cons_self]
      omega
    · -- Otherwise the tail already holds the element twice.
      have := ih (by simpa [hy] using h)
      have : l.count x ≤ (y :: l).count x := List.count_le_count_cons
      omega

/-- In a list without repeats, each element is first found at its own place. -/
theorem idxOf?_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (distinct : l.Nodup)
    {i : Nat} (inside : i < l.length) : l.idxOf? l[i] = some i :=
  List.idxOf?_eq_some_iff.mpr ⟨inside, rfl, fun _ before same =>
    absurd (distinct.getElem_inj.mp same) (by omega)⟩

/-- The first place of an element in two joined lists, from the places in each. -/
private theorem idxOf?_append {α : Type} [BEq α] [LawfulBEq α] (a : α) (l₁ l₂ : List α) :
    (l₁ ++ l₂).idxOf? a =
      if a ∈ l₁ then l₁.idxOf? a else (l₂.idxOf? a).map (· + l₁.length) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    by_cases hx : x = a
    · simp [List.idxOf?_cons, hx]
    · by_cases ha : a ∈ l₁ <;> simp [List.idxOf?_cons, hx, ha, ih, Ne.symm hx, Option.map_map,
        Function.comp_def, Nat.add_assoc]

/-- The scan from a place, given the set of a prefix, finds the first later repeat. -/
private theorem firstRepeatIndexFrom_eq_find? {α : Type} [Ord α] [Std.TransOrd α]
    [Std.LawfulEqOrd α] [BEq α] [LawfulBEq α] (pre l : List α) (earlier : Std.TreeSet α)
    (h : ∀ y, earlier.contains y = decide (y ∈ pre)) :
    firstRepeatIndexFrom earlier pre.length l =
      ((l.zipIdx pre.length).find? fun (c, i) => (pre ++ l).idxOf? c ≠ some i).map (·.2) := by
  induction l generalizing pre earlier with
  | nil => simp [firstRepeatIndexFrom]
  | cons x xs ih =>
    by_cases hx : x ∈ pre
    · -- The head lies in the prefix, so its first place is earlier and the scan stops here.
      obtain ⟨k, hk⟩ :=
        Option.ne_none_iff_exists'.mp (mt List.idxOf?_eq_none_iff.mp (not_not_intro hx))
      have hlt := (List.idxOf?_eq_some_iff.mp hk).1
      rw [firstRepeatIndexFrom, ite_eq_left (by simp [h, hx])]
      simp [List.zipIdx_cons, idxOf?_append, hx, hk, Nat.ne_of_lt hlt]
    · -- The head is new, so its first place is its own and the scan goes on with it in the prefix.
      rw [firstRepeatIndexFrom, ite_eq_right (by simp [h, hx])]
      have := ih (pre ++ [x]) (earlier.insert x) (fun y => by
        by_cases hy : x = y <;> simp [Std.TreeSet.contains_insert, h, hy, Ne.symm])
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at this
      rw [this]
      simp [List.zipIdx_cons, idxOf?_append, hx, List.idxOf?_cons]

/-- The scan for a repeat finds the first place whose element occurs at an earlier place. -/
theorem firstRepeatIndex_eq_find? {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (l : List α) :
    firstRepeatIndex l = (l.zipIdx.find? fun (c, i) => l.idxOf? c ≠ some i).map (·.2) := by
  -- The scan starts with the empty prefix and the empty set.
  simpa [firstRepeatIndex] using firstRepeatIndexFrom_eq_find? [] l ∅ (by simp)

/-- The scan from a set finds nothing when no element occurs twice or lies in the set. -/
private theorem firstRepeatIndexFrom_eq_none_iff {α : Type} [Ord α] [Std.TransOrd α]
    [Std.LawfulEqOrd α] (earlier : Std.TreeSet α) (place : Nat) (l : List α) :
    firstRepeatIndexFrom earlier place l = none ↔
      l.Nodup ∧ ∀ x ∈ l, earlier.contains x = false := by
  induction l generalizing earlier place with
  | nil => simp [firstRepeatIndexFrom]
  | cons x xs ih =>
    by_cases hx : earlier.contains x = true
    · simp [firstRepeatIndexFrom, hx]
    · -- Past the head, the set holds it, so the tail must avoid it.
      rw [firstRepeatIndexFrom, ite_eq_right hx, ih]
      simp only [Std.TreeSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.nodup_cons, ne_eq, Std.compare_eq_iff_eq, List.forall_mem_cons,
        Bool.not_eq_true] at hx ⊢
      constructor
      · rintro ⟨hn, ha⟩
        exact ⟨⟨fun hm => (ha x hm).1 rfl, hn⟩, hx, fun a h => (ha a h).2⟩
      · rintro ⟨⟨hm, hn⟩, -, ha⟩
        exact ⟨hn, fun a h => ⟨fun e => hm (e ▸ h), ha a h⟩⟩

/-- The scan for a repeat finds nothing exactly when no element occurs twice. -/
theorem firstRepeatIndex_eq_none_iff {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (l : List α) : firstRepeatIndex l = none ↔ l.Nodup := by
  -- The empty set holds no element.
  simp [firstRepeatIndex, firstRepeatIndexFrom_eq_none_iff]

/-- The first place of an element in an array with one more element at the end. -/
private theorem idxOf?_push {α : Type} [BEq α] [LawfulBEq α] (d : Array α) (x y : α) :
    (d.push x).idxOf? y = if y ∈ d then d.idxOf? y else if x == y then some d.size else none := by
  rcases d with ⟨d⟩
  rw [List.push_toArray, List.idxOf?_toArray, List.idxOf?_toArray, idxOf?_append]
  by_cases hy : y ∈ d <;> by_cases hx : x = y <;> simp [hy, hx, List.idxOf?_cons]

/-- From a tree that agrees with the search, the one pass gives what the search gives. -/
private theorem distinctPlaces_foldl {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (l : List α) (distinct : Array α) (places : Array Nat)
    -- The tree `seen` gives each element the index that a search of `distinct` gives.
    (seen : Std.TreeMap α Nat) (h : ∀ y, seen.get? y = distinct.idxOf? y) :
    -- The pass over `l` that looks each element up in the tree gives elements and places.
    (fun r => (r.1, r.2.1)) (l.foldl (init := (distinct, places, seen))
      fun (distinct, places, seen) x =>
        match seen.get? x with
        -- An element the tree holds at `j` adds `j` to the places.
        | some j => (distinct, places.push j, seen)
        -- A new element joins the elements, its index joins the places, and the tree records it.
        | none => (distinct.push x, places.push distinct.size, seen.insert x distinct.size)) =
    -- They are those of the pass that searches the array of elements instead.
    l.foldl (fun acc x =>
      match acc.1.idxOf? x with
      -- An element found at `j` adds `j` to the places.
      | some j => (acc.1, acc.2.push j)
      -- A new element joins the elements, and its index joins the places.
      | none => (acc.1.push x, acc.2.push acc.1.size)) (distinct, places) := by
  induction l generalizing distinct places seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    cases hc : distinct.idxOf? x with
    | some j =>
      -- A repeat leaves the distinct elements and the tree as they were.
      simp only [(h x).trans hc]
      exact ih _ _ _ h
    | none =>
      -- A new element takes the next place in both the array and the tree.
      simp only [(h x).trans hc]
      refine ih _ _ _ fun y => ?_
      have hx : x ∉ distinct := Array.idxOf?_eq_none_iff.mp hc
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        ← Std.TreeMap.get?_eq_getElem?, h, idxOf?_push]
      by_cases hxy : x = y
      · subst hxy
        simp [hx]
      · by_cases hy : y ∈ distinct
        · simp [hxy, hy]
        · simp [hxy, hy, Array.idxOf?_eq_none_iff.mpr hy]

/-- The one-pass removal of repeats gives the removal that searches the distinct elements. -/
theorem distinctPlaces_eq_foldl {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [BEq α] [LawfulBEq α] (l : List α) :
    distinctPlaces l = l.foldl (fun acc x =>
      match acc.1.idxOf? x with
      | some j => (acc.1, acc.2.push j)
      | none => (acc.1.push x, acc.2.push acc.1.size)) (#[], #[]) := by
  -- The empty tree maps nothing, as the empty array has no place to give.
  exact distinctPlaces_foldl l #[] #[] ∅ fun y => by simp [Std.TreeMap.get?_eq_getElem?]

/-! ## Folds, orderings and duplicates -/

/-- `n` is below a fold of minimums exactly when it is below the start and below every term. -/
theorem le_foldl_min_iff {α : Type} (f : α → Nat) (n : Nat) :
    (l : List α) → (start : Nat) →
      (n ≤ l.foldl (fun length entry => min length (f entry)) start ↔
        n ≤ start ∧ ∀ entry ∈ l, n ≤ f entry)
  | [], start => by simp
  | entry :: rest, start => by
    simp only [List.foldl_cons, le_foldl_min_iff f n rest, List.forall_mem_cons, Nat.le_min]
    exact and_assoc

/-- Folding by the maximum never goes below the starting value. -/
theorem le_foldl_max (values : List Nat) (initial : Nat) : initial ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil => exact Nat.le_refl _
  | cons head rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Folding by the maximum bounds every value folded. -/
theorem member_le_foldl_max {values : List Nat} {value : Nat} (member : value ∈ values)
    (initial : Nat) : value ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact Nat.le_trans (Nat.le_max_right initial value) (le_foldl_max rest _)
    · exact ih member _

/-- A left fold of `max` is at most a bound exactly when the start and every entry are. -/
theorem foldl_max_le_iff (l : List Nat) (start c : Nat) :
    l.foldl max start ≤ c ↔ start ≤ c ∧ ∀ a ∈ l, a ≤ c := by
  induction l generalizing start with
  | nil => simp
  | cons head tail ih => simp [List.foldl, ih, Nat.max_le, and_assoc]

/-- A fold of minimums does not depend on the order of its terms. -/
theorem foldl_min_perm {α : Type} (f : α → Nat) {l l' : List α} (hperm : l.Perm l')
    (start : Nat) :
    l.foldl (fun length entry => min length (f entry)) start =
      l'.foldl (fun length entry => min length (f entry)) start := by
  apply Nat.le_antisymm
  · have h := (le_foldl_min_iff f _ l start).mp (Nat.le_refl _)
    exact (le_foldl_min_iff f _ l' start).mpr
      ⟨h.1, fun entry hmem => h.2 entry (hperm.mem_iff.mpr hmem)⟩
  · have h := (le_foldl_min_iff f _ l' start).mp (Nat.le_refl _)
    exact (le_foldl_min_iff f _ l start).mpr
      ⟨h.1, fun entry hmem => h.2 entry (hperm.mem_iff.mp hmem)⟩

/-- A fold that keeps the value of the last entry that satisfies `p` gives it, or its start. -/
theorem foldl_last {α β : Type} (p : α → Bool) (value : α → β) :
    (l : List α) → (start : β) →
      l.foldl (fun acc entry => if p entry then value entry else acc) start
        = (((l.filter p).getLast?).map value).getD start
  | [], _ => rfl
  | entry :: rest, start => by
    rw [List.foldl_cons, foldl_last p value rest]
    by_cases h : p entry
    · simp only [h, ↓reduceIte, List.filter_cons_of_pos h, List.getLast?_cons]
      cases (rest.filter p).getLast? <;> rfl
    · simp [h, List.filter_cons_of_neg h]

/-- Two orderings of a list with at most one entry are the same list. -/
theorem eq_of_perm_of_length_le_one {α : Type} {l l' : List α} (hperm : l.Perm l')
    (hlength : l.length ≤ 1) : l = l' := by
  match l, hlength with
  | [], _ => exact List.Perm.nil_eq hperm
  | [x], _ => exact (List.perm_singleton.mp hperm.symm).symm

/-- A list without duplicates whose entries are all `c` has at most one entry. -/
theorem length_le_one_of_nodup {α : Type} {c : α} :
    (l : List α) → l.Nodup → (∀ x ∈ l, x = c) → l.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | x :: y :: _, hnodup, hall => by
    have hx := hall x List.mem_cons_self
    have hy := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ((List.nodup_cons.mp hnodup).1 ((hx.trans hy.symm) ▸ List.mem_cons_self)).elim

/-- A list whose image has no duplicates has none itself. -/
theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  List.Pairwise.of_map f (fun _ _ hne heq => hne (congrArg f heq)) h

/-- An injective function keeps a list free of duplicates. -/
theorem nodup_map_of_injective {α β : Type} {f : α → β} (hinjective : Function.Injective f)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinjective heq)) h

/-- When the values of `f` along a list have no repeats, two entries with one value are equal. -/
theorem _root_.List.inj_on_of_nodup_filterMap {α β : Type} {f : α → Option β} :
    {l : List α} → (l.filterMap f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ {c : β},
      f a = some c → f b = some c → a = b
  | [], _, _, _, ha, _, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, d, a, b, ha, hb, c, hfa, hfb => by
    -- An entry of the tail with the value of the head would repeat it.
    have hhead : ∀ {y}, f x = some c → y ∈ l → f y = some c → False := fun hx hy hfy => by
      rw [List.filterMap_cons, hx] at d
      exact (List.nodup_cons.1 d).1 (List.mem_filterMap.2 ⟨_, hy, hfy⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (hhead hfa hb' hfb).elim
    · exact (hhead hfb ha' hfa).elim
    · have d' : (l.filterMap f).Nodup := by
        rw [List.filterMap_cons] at d
        split at d
        · exact d
        · exact (List.nodup_cons.1 d).2
      exact List.inj_on_of_nodup_filterMap d' ha' hb' hfa hfb


/-- Every element of `xs.takeWhile p` satisfies `p`. -/
private theorem mem_takeWhile_eq_true {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, hx => nomatch hx
  | a :: xs, x, hx => by
    by_cases h : p a = true
    · simp only [List.takeWhile_cons, h, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact mem_takeWhile_eq_true p hx'
    · simp only [List.takeWhile_cons, h] at hx
      exact nomatch hx

/-- The first element of `xs.dropWhile p`, when present, fails `p`. -/
private theorem head_dropWhile_eq_false {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {c : α} {tail : List α}, xs.dropWhile p = c :: tail → p c = false
  | [], _, _, h => by simp at h
  | a :: xs, c, tail, h => by
    cases hp : p a with
    | true =>
      simp only [List.dropWhile_cons, hp, ↓reduceIte] at h
      exact head_dropWhile_eq_false p h
    | false =>
      simp only [List.dropWhile_cons, hp, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact hp

/-- Two chains concatenate when the last element of the first relates to the head of the second. -/
private theorem isChain_append_of {α : Type} {R : α → α → Prop} {xs ys : List α}
    (hxs : xs.IsChain R) (hys : ys.IsChain R)
    (hmid : ∀ a b, xs.getLast? = some a → ys.head? = some b → R a b) :
    (xs ++ ys).IsChain R := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact List.IsChain.singleton a
      | cons b tail =>
        exact List.isChain_cons_cons.mpr ⟨hmid a b rfl rfl, hys⟩
    | cons b tail =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hxs
      refine List.isChain_cons_cons.mpr ⟨hab, ih htail fun x y hx hy => hmid x y ?_ hy⟩
      simpa using hx

/-- Reversing a chain reverses its adjacent relation. -/
private theorem isChain_reverse_of {α : Type} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) : l.reverse.IsChain (fun a b => R b a) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      rw [List.reverse_cons]
      have hne : (b :: tail).reverse ≠ [] := by simp
      refine isChain_append_of (ih htail) (List.IsChain.singleton a) fun x y hx hy => ?_
      have hx' : x = b := by
        rw [List.getLast?_eq_some_getLast hne] at hx
        simp at hx
        exact hx.symm
      have hy' : y = a := by
        simp at hy
        exact hy.symm
      rw [hx', hy']
      exact hab

/-- Mapping a function over a chain preserves the relation pulled back along the map. -/
private theorem isChain_map_of {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hmap : ∀ {a b}, R a b → S (f a) (f b)) {l : List α} (h : l.IsChain R) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hmap hab, ih htail⟩

/-- Maximal runs of adjacent elements sharing one key, via `takeWhile` and `dropWhile`. -/
private def keyRuns {α β : Type} [BEq β] (key : α → β) : List α → List (List α)
  | [] => []
  | a :: xs =>
      (a :: xs.takeWhile (fun b => key b == key a)) ::
        keyRuns key (xs.dropWhile (fun b => key b == key a))
termination_by xs => xs.length
decreasing_by
  have h := (List.dropWhile_sublist (p := fun b => key b == key a) (l := xs)).length_le
  simp only [List.length_cons]
  omega

/-- The inner loop of `List.splitBy` matches `keyRuns` when grouping by a key. -/
private theorem splitBy_loop_eq_keyRuns {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    (l : List α) (b : α) (r : List α) (acc : List (List α)) :
    List.splitBy.loop (fun a b => key a == key b) l b r acc =
      acc.reverse ++
        ((b :: r).reverse ++ l.takeWhile (fun x => key x == key b)) ::
          keyRuns key (l.dropWhile (fun x => key x == key b)) := by
  induction l generalizing b r acc with
  | nil => simp [List.splitBy.loop, keyRuns]
  | cons a xs ih =>
    by_cases h : key a = key b
    · have hba : (key b == key a) = true := beq_iff_eq.mpr h.symm
      have hab : (key a == key b) = true := beq_iff_eq.mpr h
      simp only [List.splitBy.loop, hba, ↓reduceIte, List.takeWhile_cons, hab, List.dropWhile_cons]
      rw [ih a (b :: r) acc]
      have htw : xs.takeWhile (fun x => key x == key a) =
          xs.takeWhile (fun x => key x == key b) := by
        congr 1; funext x; rw [h]
      have hdw : xs.dropWhile (fun x => key x == key a) =
          xs.dropWhile (fun x => key x == key b) := by
        congr 1; funext x; rw [h]
      rw [htw, hdw]
      simp [List.append_assoc]
    · have hba : (key b == key a) = false := beq_false_of_ne (Ne.symm h)
      have hab : (key a == key b) = false := beq_false_of_ne h
      simp only [List.splitBy.loop, hba, Bool.false_eq_true, ↓reduceIte, List.takeWhile_cons, hab,
        List.dropWhile_cons, List.append_nil]
      rw [ih a [] ((b :: r).reverse :: acc)]
      simp [keyRuns, List.append_assoc]

/-- `List.splitBy` by key equality coincides with `keyRuns`. -/
private theorem splitBy_eq_keyRuns {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    (xs : List α) :
    xs.splitBy (fun a b => key a == key b) = keyRuns key xs := by
  cases xs with
  | nil => simp [List.splitBy, keyRuns]
  | cons a rest =>
    simp only [List.splitBy, splitBy_loop_eq_keyRuns]
    simp [keyRuns]

/-- Every group of `keyRuns` is nonempty and constant on `key`, and adjacent groups differ. -/
private theorem keyRuns_spec {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (xs : List α) :
    (keyRuns key xs).flatten = xs ∧
      (∀ g ∈ keyRuns key xs, g ≠ [] ∧ ∀ a ∈ g, ∀ b ∈ g, key a = key b) ∧
      (keyRuns key xs).IsChain (fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b) := by
  induction xs using keyRuns.induct key with
  | case1 => simp [keyRuns]
  | case2 a rest ih =>
    obtain ⟨hflat, hconst, hchain⟩ := ih
    have hheadConst : ∀ x ∈ a :: rest.takeWhile (fun b => key b == key a), key x = key a := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact beq_iff_eq.mp (mem_takeWhile_eq_true (fun b => key b == key a) hx')
    refine ⟨?_, ?_, ?_⟩
    · simp only [keyRuns, List.flatten_cons, hflat, List.cons_append,
        List.takeWhile_append_dropWhile]
    · intro g hg
      rw [keyRuns] at hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨List.cons_ne_nil _ _, fun x hx y hy =>
          (hheadConst x hx).trans (hheadConst y hy).symm⟩
      · exact hconst g hg'
    · rw [keyRuns]
      cases hdw : rest.dropWhile (fun b => key b == key a) with
      | nil =>
        simp [keyRuns]
      | cons c tail =>
        rw [hdw] at hchain hconst
        rw [keyRuns]
        refine List.isChain_cons_cons.mpr ⟨?_, by rwa [keyRuns] at hchain⟩
        intro x hx y hy
        have hne : key c ≠ key a :=
          beq_eq_false_iff_ne.mp (head_dropWhile_eq_false (fun b => key b == key a) hdw)
        have hyc : key y = key c := by
          have hcMem : c ∈ c :: tail.takeWhile (fun b => key b == key c) := List.mem_cons_self
          exact (hconst _ (by rw [keyRuns]; exact List.mem_cons_self)).2 y hy c hcMem
        rw [hheadConst x hx, hyc]
        exact hne.symm

/-- Maximal constant-key runs are uniquely determined by flattening, constancy, and separation. -/
private theorem eq_keyRuns_of_spec {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    (groups : List (List α))
    (hconst : ∀ g ∈ groups, g ≠ [] ∧ ∀ a ∈ g, ∀ b ∈ g, key a = key b)
    (hchain : groups.IsChain (fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b)) :
    keyRuns key groups.flatten = groups := by
  induction groups with
  | nil => simp [keyRuns]
  | cons g gs ih =>
    obtain ⟨hne, hgConst⟩ := hconst g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hne
    | cons a rest =>
      have hrestAll : ∀ x ∈ rest, (key x == key a) = true := fun x hx =>
        beq_iff_eq.mpr (hgConst x (List.mem_cons_of_mem _ hx) a List.mem_cons_self)
      have hflat : ((a :: rest) :: gs).flatten = a :: (rest ++ gs.flatten) := rfl
      rw [hflat, keyRuns]
      have htakeRest : ∀ l : List α, (∀ x ∈ l, (key x == key a) = true) →
          (l ++ gs.flatten).takeWhile (fun b => key b == key a) =
            l ++ gs.flatten.takeWhile (fun b => key b == key a) := by
        intro l hl
        induction l with
        | nil => simp
        | cons r rs ihR =>
          have hr := hl r List.mem_cons_self
          simp only [List.cons_append, List.takeWhile_cons, hr, ↓reduceIte]
          congr 1
          exact ihR (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hdropRest : ∀ l : List α, (∀ x ∈ l, (key x == key a) = true) →
          (l ++ gs.flatten).dropWhile (fun b => key b == key a) =
            gs.flatten.dropWhile (fun b => key b == key a) := by
        intro l hl
        induction l with
        | nil => simp
        | cons r rs ihR =>
          have hr := hl r List.mem_cons_self
          simp only [List.cons_append, List.dropWhile_cons, hr, ↓reduceIte]
          exact ihR (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have htail : gs.flatten.takeWhile (fun b => key b == key a) = [] ∧
          gs.flatten.dropWhile (fun b => key b == key a) = gs.flatten := by
        cases gs with
        | nil => simp
        | cons g₂ gs' =>
          have hne2 : g₂ ≠ [] := (hconst g₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
          cases g₂ with
          | nil => exact absurd rfl hne2
          | cons b rest₂ =>
            have hdiff : key a ≠ key b :=
              (List.isChain_cons_cons.mp hchain).1 a List.mem_cons_self b List.mem_cons_self
            have hfalse : (key b == key a) = false := beq_false_of_ne (Ne.symm hdiff)
            simp [List.flatten_cons, List.cons_append, hfalse]
      have hchainTail : gs.IsChain (fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b) := by
        cases gs with
        | nil => exact List.IsChain.nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hchain).2
      rw [htakeRest rest hrestAll, hdropRest rest hrestAll, htail.1, htail.2, List.append_nil]
      congr 1
      exact ih (fun h hh => hconst h (List.mem_cons_of_mem _ hh)) hchainTail

/-- Grouping by key equality gives the unique decomposition into maximal constant-key runs. -/
theorem splitBy_eq_iff {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (xs : List α)
    (groups : List (List α)) :
    -- `groups` is the key-equality grouping of `xs`.
    xs.splitBy (fun a b => key a == key b) = groups ↔
      -- The groups flatten back to `xs`.
      groups.flatten = xs ∧
      -- Every group is nonempty and all its elements share one key.
      (∀ g ∈ groups, g ≠ [] ∧ ∀ a ∈ g, ∀ b ∈ g, key a = key b) ∧
      -- Adjacent groups carry distinct keys.
      groups.IsChain (fun g₁ g₂ => ∀ a ∈ g₁, ∀ b ∈ g₂, key a ≠ key b) := by
  rw [splitBy_eq_keyRuns]
  constructor
  · rintro rfl
    exact keyRuns_spec key xs
  · rintro ⟨rfl, hconst, hchain⟩
    exact eq_keyRuns_of_spec key groups hconst hchain

/-- Grouping a reversed list by key equality reverses the groups and each group in turn. -/
theorem splitBy_reverse {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (xs : List α) :
    -- Reversing before grouping gives the reversed groups, each reversed.
    xs.reverse.splitBy (fun a b => key a == key b) =
      (xs.splitBy (fun a b => key a == key b)).reverse.map List.reverse := by
  obtain ⟨hflat, hconst, hchain⟩ := (splitBy_eq_iff key xs _).mp rfl
  refine (splitBy_eq_iff key xs.reverse _).mpr ⟨?_, ?_, ?_⟩
  · have hrevFlat : ∀ gs : List (List α),
        (gs.reverse.map List.reverse).flatten = gs.flatten.reverse := by
      intro gs
      induction gs with
      | nil => simp
      | cons g rest ih =>
        rw [List.reverse_cons, List.map_append, List.flatten_append, ih]
        simp [List.reverse_append]
    rw [hrevFlat, hflat]
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨hne, hc⟩ := hconst g' (List.mem_reverse.mp hg')
    refine ⟨by simpa using hne, fun a ha b hb =>
      hc a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb)⟩
  · have hrev := isChain_reverse_of hchain
    exact isChain_map_of List.reverse (fun {g₁ g₂} h a ha b hb =>
      Ne.symm (h b (List.mem_reverse.mp hb) a (List.mem_reverse.mp ha))) hrev

/-- Grouping an appended list splits at the boundary when the boundary keys differ. -/
theorem splitBy_append_of_ne {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (xs ys : List α)
    -- Either side is empty, or the last element of `xs` and the first element of `ys` differ.
    (boundary : ∀ a b, xs.getLast? = some a → ys.head? = some b → key a ≠ key b) :
    -- The grouping of `xs ++ ys` is the concatenation of the two groupings.
    (xs ++ ys).splitBy (fun a b => key a == key b) =
      xs.splitBy (fun a b => key a == key b) ++ ys.splitBy (fun a b => key a == key b) := by
  obtain ⟨hflatX, hconstX, hchainX⟩ := (splitBy_eq_iff key xs _).mp rfl
  obtain ⟨hflatY, hconstY, hchainY⟩ := (splitBy_eq_iff key ys _).mp rfl
  refine (splitBy_eq_iff key (xs ++ ys) _).mpr ⟨?_, ?_, ?_⟩
  · rw [List.flatten_append, hflatX, hflatY]
  · intro g hg
    rcases List.mem_append.mp hg with hx | hy
    · exact hconstX g hx
    · exact hconstY g hy
  · refine isChain_append_of hchainX hchainY fun g₁ g₂ hg₁ hg₂ a ha b hb => ?_
    obtain ⟨hne₁, hc₁⟩ := hconstX g₁ (List.mem_of_getLast? hg₁)
    obtain ⟨hne₂, hc₂⟩ := hconstY g₂ (List.mem_of_head? hg₂)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne₁)
    have hxsLast : xs.getLast? = some x := by
      have hlastFlat : ∀ (gs : List (List α)) (g : List α),
          gs.getLast? = some g → g.getLast? = some x → gs.flatten.getLast? = some x := by
        intro gs g hgs hg
        induction gs with
        | nil => cases hgs
        | cons hd tl ih =>
          cases tl with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hgs
            subst hgs
            simpa using hg
          | cons hd2 tl2 =>
            have htl : (hd2 :: tl2).getLast? = some g := by simpa using hgs
            have ih' := ih htl
            rw [List.flatten_cons, List.getLast?_append]
            rw [ih']
            rfl
      rw [← hflatX]
      exact hlastFlat _ g₁ hg₁ hx
    cases g₂ with
    | nil => exact absurd rfl hne₂
    | cons y restY =>
      have hysHead : ys.head? = some y := by
        rw [← hflatY]
        cases hys : ys.splitBy (fun a b => key a == key b) with
        | nil => rw [hys] at hg₂; cases hg₂
        | cons hd tl =>
          rw [hys] at hg₂
          cases hg₂
          simp
      rw [hc₁ a ha x (List.mem_of_getLast? hx), hc₂ b hb y List.mem_cons_self]
      exact boundary x y hxsLast hysHead

end EthLib.Base
