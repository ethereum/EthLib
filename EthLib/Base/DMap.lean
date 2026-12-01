module

/-!
# `Base.DMap`

A map from keys to values, where the type of a value may depend on its key.

The interface is three operations and three laws, and theorems about a map use only the laws.

The laws speak of reads only, so two maps with the same reads need not be equal.
-/

@[expose] public section

namespace EthLib.Base

/-- **A map from keys `K` to values `V k`, with its laws.**

One map can hold several tables, when the key names the table and the table fixes the value type.
-/
class DMap (M : Type) (K : outParam Type) (V : outParam (K → Type)) where
  /-- The map that has no key. -/
  empty : M
  /-- The value at a key, if the map has one. -/
  get? : M → (k : K) → Option (V k)
  /-- The map with a key set to a value. -/
  insert : M → (k : K) → V k → M
  /-- The empty map has no value at any key. -/
  get?_empty (k : K) : get? empty k = none
  /-- A read at the written key gives the written value. -/
  get?_insert_self (m : M) (k : K) (v : V k) : get? (insert m k v) k = some v
  /-- A read at another key ignores the write. -/
  get?_insert_of_ne (m : M) {k k' : K} (v : V k) (h : k ≠ k') :
    get? (insert m k v) k' = get? m k'

namespace DMap

attribute [simp] get?_empty get?_insert_self get?_insert_of_ne

variable {M K : Type} {V : K → Type} [DMap M K V]

/-- Whether the map has a value at a key. -/
abbrev contains (m : M) (k : K) : Bool :=
  (get? m k).isSome

/-- The map with a key set to a value, unless the map already has a value there. -/
abbrev insertIfNew (m : M) (k : K) (v : V k) : M :=
  if contains m k then m else insert m k v

/-- The empty map has no key. -/
@[simp] theorem contains_empty (k : K) : contains (empty : M) k = false := by
  simp [contains]

/-- A written key is in the map. -/
@[simp] theorem contains_insert_self (m : M) (k : K) (v : V k) :
    contains (insert m k v) k = true := by
  simp [contains]

/-- A write leaves the other keys in or out of the map as they were. -/
@[simp] theorem contains_insert_of_ne (m : M) {k k' : K} (v : V k) (h : k ≠ k') :
    contains (insert m k v) k' = contains m k' := by
  simp [contains, h]

/-- At its key, a write-if-new gives the old value if there is one, else the written value. -/
@[simp] theorem get?_insertIfNew_self (m : M) (k : K) (v : V k) :
    get? (insertIfNew m k v) k = some ((get? m k).getD v) := by
  unfold insertIfNew contains
  cases h : get? m k <;> simp [h]

/-- A write-if-new leaves the value at every other key unchanged. -/
@[simp] theorem get?_insertIfNew_of_ne (m : M) {k k' : K} (v : V k) (h : k ≠ k') :
    get? (insertIfNew m k v) k' = get? m k' := by
  unfold insertIfNew
  split
  · rfl
  · exact get?_insert_of_ne m v h

/-- After a write-if-new, its key is in the map. -/
@[simp] theorem contains_insertIfNew_self (m : M) (k : K) (v : V k) :
    contains (insertIfNew m k v) k = true := by
  simp [contains]

end DMap

/-- **The function model of a map**: the value at each key, or none. -/
instance instDMapFun {K : Type} [DecidableEq K] {V : K → Type} :
    DMap ((k : K) → Option (V k)) K V where
  empty _ := none
  get? m k := m k
  insert m k v k' := if h : k = k' then some (h ▸ v) else m k'
  get?_empty _ := rfl
  get?_insert_self _ _ _ := by simp
  get?_insert_of_ne _ _ _ _ h := by simp [h]

end EthLib.Base
