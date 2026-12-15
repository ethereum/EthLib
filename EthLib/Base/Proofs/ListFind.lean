module

public import Init.Data.List.Find

/-!
# `Base.Proofs.ListFind`

A search over a list zipped with the images of its items, which Lean core does not state.

When some listed item has a property that the test reads off its entry, the search finds an entry.

The item of that entry is listed and has the property.
-/

@[expose] public section

namespace EthLib.Base

universe u v

/-- When a listed item has a property, the first zipped entry that passes the test has such an item.

The entries pair each item with its image, and the test on the entry of an item reads the property.
-/
theorem find?_zip_map_of_mem {α : Type u} {β : Type v} (l : List α) (g : α → β) (p : α × β → Bool)
    (P : α → Prop) (hp : ∀ c ∈ l, p (c, g c) = true ↔ P c) {c : α} (hc : c ∈ l) (hP : P c) :
    ∃ e, (l.zip (l.map g)).find? p = some e ∧ e.1 ∈ l ∧ P e.1 := by
  have hzip : l.zip (l.map g) = l.map fun c => (c, g c) := by
    simpa using List.zip_map' (f := id) (g := g) (l := l)
  rw [hzip]
  cases hf : (l.map fun c => (c, g c)).find? p with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((hp c hc).2 hP) (hf _ (List.mem_map_of_mem hc))
  | some e =>
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    exact ⟨_, rfl, hc', (hp c' hc').1 (List.find?_some hf)⟩

end EthLib.Base
