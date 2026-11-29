module

public import EthLib.Base.ByHash
import Std.Data.TreeMap.Lemmas

/-!
# `Base.Proofs.ByHash`

A map by hash reads the value set at a hash, and the old value at every other hash.

A list of distinct hashes that it holds has at most as many entries as the map.
-/

@[expose] public section

namespace EthLib.Base.ByHash

variable {α β : Type}

/-- A lookup is the lookup of the underlying tree map. -/
theorem lookup_eq_getElem? (m : ByHash α) (hash : Hash32) : m.lookup hash = m[hash]? := rfl

/-- The empty map holds no hash. -/
@[simp] theorem lookup_empty (hash : Hash32) : (∅ : ByHash α).lookup hash = none := by
  simp [lookup]

/-- A map with a value set at a hash reads that value there. -/
@[simp] theorem lookup_insert_self (m : ByHash α) (hash : Hash32) (a : α) :
    ByHash.lookup (m.insert hash a) hash = some a := by
  simp [lookup]

/-- A map with a value set at a hash reads the old value at every other hash. -/
theorem lookup_insert_of_ne (m : ByHash α) {hash other : Hash32} (a : α) (hne : other ≠ hash) :
    ByHash.lookup (m.insert hash a) other = m.lookup other := by
  simp [lookup, Std.TreeMap.getElem?_insert, Ne.symm hne]

/-- A map with a value set at a hash reads it there, and the old value elsewhere. -/
theorem lookup_insert (m : ByHash α) (hash other : Hash32) (a : α) :
    ByHash.lookup (m.insert hash a) other = if other = hash then some a else m.lookup other := by
  by_cases h : other = hash
  · subst h
    simp
  · simp [lookup_insert_of_ne m a h, h]

/-- A map whose values pass through a function reads the image of each old value. -/
@[simp] theorem lookup_map (m : ByHash α) (f : Hash32 → α → β) (hash : Hash32) :
    ByHash.lookup (m.map f) hash = (m.lookup hash).map (f hash) := by
  simp [lookup, Std.TreeMap.getElem?_map]

/-- A hash is a key of a map exactly when the map holds a value there. -/
theorem mem_keys_iff (m : ByHash α) (hash : Hash32) :
    hash ∈ m.keys ↔ (m.lookup hash).isSome := by
  simp [lookup, Std.TreeMap.mem_keys, Std.TreeMap.isSome_getElem?_eq_contains]

/-- A map with one value set on the empty map reads only that value. -/
theorem eq_of_lookup_insert_empty {hash other : Hash32} {a b : α}
    (h : ByHash.lookup ((∅ : ByHash α).insert hash a) other = some b) : b = a := by
  by_cases hne : other = hash
  · subst hne
    simp only [lookup_insert_self, Option.some.injEq] at h
    exact h.symm
  · simp [lookup_insert_of_ne _ _ hne] at h

/-- A map with one value set on the empty map has that hash as its only key. -/
theorem keys_insert_empty (hash : Hash32) (a : α) :
    ((∅ : ByHash α).insert hash a).keys = [hash] := by
  have hl : ((∅ : ByHash α).insert hash a).keys.length = 1 := by
    simp [Std.TreeMap.length_keys, Std.TreeMap.size_insert]
  have hm : hash ∈ ((∅ : ByHash α).insert hash a).keys := (mem_keys_iff _ _).mpr (by simp)
  generalize ((∅ : ByHash α).insert hash a).keys = l at hl hm
  match l, hl with
  | [x], _ =>
    simp only [List.mem_singleton] at hm
    simp [hm]

/-- Distinct hashes that a map holds are at most as many as its entries. -/
theorem length_le_size {m : ByHash α} {hashes : List Hash32} (hNodup : hashes.Nodup)
    (hHeld : ∀ hash ∈ hashes, (m.lookup hash).isSome) : hashes.length ≤ m.size := by
  rw [← Std.TreeMap.length_keys]
  exact hNodup.length_le_of_subset fun hash h => (mem_keys_iff m hash).mpr (hHeld hash h)

end EthLib.Base.ByHash
