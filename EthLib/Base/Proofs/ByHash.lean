module

public import EthLib.Base.ByHash
public import Std.Data.TreeMap.Lemmas

/-!
# `Base.Proofs.ByHash`

A map by hash reads the value set at a hash, and the old value at every other hash.

A list of distinct hashes that it holds has at most as many entries as the map.
-/

@[expose] public section

namespace EthLib.Base.ByHash

variable {α β : Type}

/-- A map with a value set at a hash reads the old value at every other hash. -/
theorem getElem?_insert_of_ne (m : ByHash α) {hash other : Hash32} (a : α) (hne : other ≠ hash) :
    (m.insert hash a)[other]? = m[other]? := by
  simp [Std.TreeMap.getElem?_insert, Ne.symm hne]

/-- A map with a value set at a hash reads it there, and the old value elsewhere. -/
theorem getElem?_insert (m : ByHash α) (hash other : Hash32) (a : α) :
    (m.insert hash a)[other]? = if other = hash then some a else m[other]? := by
  by_cases h : other = hash
  · subst h
    simp
  · simp [getElem?_insert_of_ne m a h, h]

/-- A map with one value set on the empty map reads only that value. -/
theorem eq_of_getElem?_insert_empty {hash other : Hash32} {a b : α}
    (h : ((∅ : ByHash α).insert hash a)[other]? = some b) : b = a := by
  by_cases hne : other = hash
  · subst hne
    simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at h
    exact h.symm
  · simp [getElem?_insert_of_ne _ _ hne] at h

/-- A map with one value set on the empty map has that hash as its only key. -/
theorem keys_insert_empty (hash : Hash32) (a : α) :
    ((∅ : ByHash α).insert hash a).keys = [hash] := by
  have hl : ((∅ : ByHash α).insert hash a).keys.length = 1 := by
    simp [Std.TreeMap.length_keys, Std.TreeMap.size_insert]
  have hm : hash ∈ ((∅ : ByHash α).insert hash a).keys := Std.TreeMap.mem_keys.mpr (by simp)
  generalize ((∅ : ByHash α).insert hash a).keys = l at hl hm
  match l, hl with
  | [x], _ =>
    simp only [List.mem_singleton] at hm
    simp [hm]

/-- Distinct hashes that a map holds are at most as many as its entries. -/
theorem length_le_size {m : ByHash α} {hashes : List Hash32} (hNodup : hashes.Nodup)
    (hHeld : ∀ hash ∈ hashes, hash ∈ m) : hashes.length ≤ m.size := by
  rw [← Std.TreeMap.length_keys]
  exact hNodup.length_le_of_subset fun hash h => Std.TreeMap.mem_keys.mpr (hHeld hash h)

end EthLib.Base.ByHash
