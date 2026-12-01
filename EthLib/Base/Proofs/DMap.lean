module

public import EthLib.Base.DMap

/-!
# `Base.Proofs.DMap`

Reads of a lawful map after any sequence of writes.

Two lawful maps read the same after the same writes, so a fact about reads holds for all of them.
-/

@[expose] public section

namespace EthLib.Base.DMap

variable {M K : Type} {V : K → Type} [DMap M K V]

/-- With decidable keys, a read after a write gives the written value at its key, else the old one.
-/
theorem get?_insert [DecidableEq K] (m : M) (k : K) (v : V k) (k' : K) :
    get? (insert m k v) k' = if h : k = k' then some (h ▸ v) else get? m k' := by
  split
  · next h =>
    subst h
    exact get?_insert_self m k v
  · next h => exact get?_insert_of_ne m v h

/-- The map built from the empty map by a list of writes, the first write first. -/
def ofList (l : List ((k : K) × V k)) : M :=
  l.foldl (fun m e => insert m e.1 e.2) empty

/-- Writes in the same order keep two maps with the same reads reading the same. -/
theorem get?_foldl_insert_congr {M' : Type} [DMap M' K V] (l : List ((k : K) × V k))
    {m : M} {m' : M'} (h : ∀ k, get? m k = get? m' k) (k : K) :
    get? (l.foldl (fun m e => insert m e.1 e.2) m) k =
      get? (l.foldl (fun m e => insert m e.1 e.2) m') k := by
  induction l generalizing m m' with
  | nil => exact h k
  | cons e l ih =>
    refine ih fun k' => ?_
    -- The write at the key of `e` gives its value in both maps; elsewhere it is ignored.
    by_cases hk : e.1 = k'
    · subst hk
      simp
    · simp [hk, h k']

/-- **Every two lawful maps read the same after the same writes.** -/
theorem get?_ofList_congr {M' : Type} [DMap M' K V] (l : List ((k : K) × V k)) (k : K) :
    get? (ofList (M := M) l) k = get? (ofList (M := M') l) k :=
  get?_foldl_insert_congr l (fun k => by simp) k

end EthLib.Base.DMap
