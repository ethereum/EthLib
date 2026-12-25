module

public import Std.Data.ExtTreeMap

/-!
# `Base.Proofs.ExtTreeMap`

What a tree map built from a list of entries reads at a key.

With distinct keys, that is the value that the list gives the key.
-/

@[expose] public section

namespace EthLib.Base

variable {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]

/-- A map built from a list of entries with distinct keys reads each key as the list does. -/
theorem getElem?_ofList_eq_lookup [BEq α] [LawfulBEq α] {entries : List (α × β)}
    (distinct : (entries.map (·.1)).Nodup) (key : α) :
    (Std.ExtTreeMap.ofList entries compare)[key]? = entries.lookup key := by
  cases h : entries.lookup key with
  | none =>
    apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
    simp only [List.lookup_eq_none_iff] at h
    simpa using fun x hx => h (key, x) hx
  | some v =>
    have hmem : (key, v) ∈ entries := by
      obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp h
      simp
    refine Std.ExtTreeMap.getElem?_ofList_of_mem (k := key) (by simp) ?_ hmem
    exact (List.pairwise_map.mp distinct).imp fun hne heq => hne (by simpa using heq)

/-- Each value that a map built from a list of entries reads at a key is in the list, with it. -/
theorem mem_of_getElem?_ofList {entries : List (α × β)} {key : α} {value : β}
    (h : (Std.ExtTreeMap.ofList entries compare)[key]? = some value) : (key, value) ∈ entries := by
  rw [Std.ExtTreeMap.ofList_eq_foldl] at h
  suffices ∀ (m : Std.ExtTreeMap α β),
      (entries.foldl (fun acc p => acc.insert p.1 p.2) m)[key]? = some value →
        (key, value) ∈ entries ∨ m[key]? = some value
    from (this ∅ h).resolve_right (by simp)
  clear h
  induction entries with
  | nil => exact fun m hm => .inr hm
  | cons p rest ih =>
    intro m hm
    rw [List.foldl_cons] at hm
    rcases ih _ hm with hr | hr
    · exact .inl (List.mem_cons_of_mem _ hr)
    · rw [Std.ExtTreeMap.getElem?_insert] at hr
      split at hr
      next he =>
        obtain rfl := Option.some.inj hr
        exact .inl (by simp [← (by simpa using he : p.1 = key)])
      next => exact .inr hr

end EthLib.Base
