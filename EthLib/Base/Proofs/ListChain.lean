module

public import Batteries.Data.List.Basic
public import EthLib.Base.ListChain
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Chain

/-!
# `Base.Proofs.ListChain`

The one-pass chain check holds exactly when the relation holds between adjacent elements.

For a transitive relation, that is when it holds between each element and every later one.

The search for a break finds none exactly when the check holds.

A break that it finds is the first adjacent pair that the relation does not relate.
-/

@[expose] public section

namespace EthLib.Base

variable {α β : Type} {r : α → α → Bool}

@[simp] theorem isChain_nil : isChain r [] = true := rfl

@[simp] theorem isChain_singleton (a : α) : isChain r [a] = true := rfl

@[simp] theorem isChain_cons_cons (a b : α) (l : List α) :
    isChain r (a :: b :: l) = (r a b && isChain r (b :: l)) := rfl

/-- The check holds exactly when the relation holds between each element and the next. -/
theorem isChain_eq_true : ∀ {l : List α}, isChain r l = true ↔ l.IsChain fun a b => r a b = true
  | [] | [_] => by simp
  | _ :: _ :: _ => by simp [isChain_eq_true]

/-- The check holds exactly when the relation relates the elements at each place and the next. -/
theorem isChain_eq_true_iff_getElem {l : List α} :
    isChain r l = true ↔ ∀ (i : Nat) (h : i + 1 < l.length), r l[i] l[i + 1] = true := by
  rw [isChain_eq_true, List.isChain_iff_getElem]

/-- When the relation holds between each element and every later one, the check holds. -/
theorem isChain_of_pairwise {l : List α} (h : l.Pairwise fun a b => r a b = true) :
    isChain r l = true :=
  isChain_eq_true.mpr h.isChain

/-- When a relation holds pairwise, the check of its decision holds. -/
theorem isChain_decide_of_pairwise {R : α → α → Prop} [DecidableRel R] {l : List α}
    (h : l.Pairwise R) : isChain (fun a b => decide (R a b)) l = true :=
  isChain_of_pairwise (h.imp decide_eq_true)

/-- The check gives each element and every later one a transitive relation that it implies. -/
theorem pairwise_of_isChain {s : α → α → Prop}
    -- The relation implies the other one.
    (step : ∀ a b, r a b = true → s a b)
    -- The other one is transitive.
    (trans : ∀ a b c, s a b → s b c → s a c) {l : List α} (h : isChain r l = true) :
    l.Pairwise s :=
  have : Trans s s s := ⟨trans _ _ _⟩
  ((isChain_eq_true.mp h).imp fun a b => step a b).pairwise

/-- When a relation is transitive, the check of its decision holds exactly when it holds pairwise.
-/
theorem isChain_decide_iff_pairwise {R : α → α → Prop} [DecidableRel R]
    -- The relation is transitive.
    (trans : ∀ a b c, R a b → R b c → R a c) {l : List α} :
    isChain (fun a b => decide (R a b)) l = true ↔ l.Pairwise R :=
  ⟨pairwise_of_isChain (fun _ _ => of_decide_eq_true) trans, isChain_decide_of_pairwise⟩

/-- A list that passes the check of a transitive and irreflexive relation has no repeat. -/
theorem nodup_of_isChain_decide {R : α → α → Prop} [DecidableRel R] {l : List α}
    (h : isChain (fun a b => decide (R a b)) l = true)
    -- The relation is transitive.
    (trans : ∀ a b c, R a b → R b c → R a c)
    -- The relation relates no element to itself.
    (irrefl : ∀ a, ¬R a a) : l.Nodup :=
  ((isChain_decide_iff_pairwise trans).mp h).imp fun {a b} (hab : R a b) (heq : a = b) => by
    subst heq
    exact irrefl a hab

/-- The check holds on two lists joined at an element that ends one and starts the other. -/
theorem isChain_append_cons {x : α} {first second : List α}
    -- The check holds on the first list, which ends with the element.
    (left : isChain r (first ++ [x]) = true)
    -- The check holds on the second list, which starts with the element.
    (right : isChain r (x :: second) = true) : isChain r (first ++ x :: second) = true :=
  isChain_eq_true.mpr (List.isChain_split.mpr ⟨isChain_eq_true.mp left, isChain_eq_true.mp right⟩)

/-- The check holds on a list with one more element, related to the last one. -/
theorem isChain_append_pair {x y : α} {l : List α} (h : isChain r (l ++ [x]) = true)
    (related : r x y = true) : isChain r (l ++ [x, y]) = true :=
  isChain_append_cons h (by simp [related])

/-- Two relations that agree on the elements of a list give the same check of it. -/
theorem isChain_congr {s : α → α → Bool} {l : List α}
    -- The two relations agree on each pair of elements of the list.
    (agree : ∀ a ∈ l, ∀ b ∈ l, r a b = s a b) : isChain r l = isChain s l :=
  Bool.eq_iff_iff.mpr (by
    rw [isChain_eq_true, isChain_eq_true]
    exact List.IsChain.iff_of_mem_imp fun a b ha hb => by rw [agree a ha b hb])

/-- The check of the images of a list is the check of the list for the pulled-back relation. -/
theorem isChain_map (f : β → α) (l : List β) :
    isChain r (l.map f) = isChain (fun a b => r (f a) (f b)) l :=
  Bool.eq_iff_iff.mpr (by rw [isChain_eq_true, isChain_eq_true, List.isChain_map])

@[simp] theorem findChainBreak?_nil : findChainBreak? r ([] : List α) = none := rfl

@[simp] theorem findChainBreak?_singleton (a : α) : findChainBreak? r [a] = none := rfl

/-- The search from a later place gives the same break, at a place shifted by the difference. -/
private theorem findChainBreak?_go_add (previous : α) :
    ∀ (l : List α) (place : Nat), findChainBreak?.go r place previous l =
      (findChainBreak?.go r 0 previous l).map fun (i, a, b) => (i + place, a, b)
  | [], _ => rfl
  | b :: rest, place => by
    simp only [findChainBreak?.go]
    split
    · rw [findChainBreak?_go_add b rest (place + 1), findChainBreak?_go_add b rest 1,
        Option.map_map]
      congr 1
      funext x
      simp [Nat.add_assoc, Nat.add_comm 1]
    · simp

/-- The search on a list of two or more elements: the first pair, then the rest one place on. -/
theorem findChainBreak?_cons_cons (a b : α) (l : List α) :
    findChainBreak? r (a :: b :: l) =
      if r a b then (findChainBreak? r (b :: l)).map fun (i, x, y) => (i + 1, x, y)
      else some (0, a, b) := by
  simp only [findChainBreak?, findChainBreak?.go]
  split
  · rw [findChainBreak?_go_add b l 1]
  · rfl

/-- The search finds no break exactly when the check holds. -/
theorem findChainBreak?_eq_none_iff :
    ∀ {l : List α}, findChainBreak? r l = none ↔ isChain r l = true
  | [] | [_] => by simp
  | a :: b :: l => by
    rw [findChainBreak?_cons_cons, isChain_cons_cons]
    by_cases hab : r a b = true
    · simp [hab, findChainBreak?_eq_none_iff]
    · simp [hab]

/-- The search finds `(i, a, b)` exactly when that is the first adjacent pair the relation fails.
-/
theorem findChainBreak?_eq_some_iff {i : Nat} {a b : α} :
    -- The search finds the break `(i, a, b)`.
    ∀ {l : List α}, findChainBreak? r l = some (i, a, b) ↔
      -- The first element sits at place `i`.
      l[i]? = some a ∧
      -- The second element sits at place `i + 1`.
      l[i + 1]? = some b ∧
      -- The relation does not hold between them.
      r a b = false ∧
      -- The relation holds between each earlier element and the next.
      ∀ (j : Nat) (h : j + 1 < l.length), j < i → r l[j] l[j + 1] = true
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    rw [findChainBreak?_cons_cons]
    by_cases hxy : r x y = true
    · simp only [hxy, ite_true, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
      cases i with
      | zero =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, false_and, exists_false,
          false_iff, not_and]
        intro hx hy
        simp_all
      | succ i =>
        have found : (∃ i' a' b', findChainBreak? r (y :: l) = some (i', a', b') ∧
            i' + 1 = i + 1 ∧ a' = a ∧ b' = b) ↔ findChainBreak? r (y :: l) = some (i, a, b) :=
          ⟨fun ⟨_, _, _, h, hi, ha, hb⟩ => by
            obtain rfl := Nat.succ_injective hi
            exact ha ▸ hb ▸ h,
           fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩⟩
        rw [found, findChainBreak?_eq_some_iff, List.getElem?_cons_succ, List.getElem?_cons_succ]
        constructor
        · rintro ⟨ha, hb, hr, earlier⟩
          refine ⟨ha, hb, hr, fun j hj hji => ?_⟩
          cases j with
          | zero => simpa using hxy
          | succ j => exact earlier j (by simp at hj ⊢; omega) (by omega)
        · rintro ⟨ha, hb, hr, earlier⟩
          exact ⟨ha, hb, hr, fun j hj hji => earlier (j + 1) (by simp at hj ⊢; omega) (by omega)⟩
    · simp only [hxy, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, by simpa using hxy, fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨ha, hb, hr, earlier⟩
        cases i with
        | zero => simp_all
        | succ i => exact absurd (by simpa using earlier 0 (by simp) (by omega)) hxy

end EthLib.Base
