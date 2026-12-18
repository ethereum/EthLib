module

/-!
# A namespace `DocNamesTest.Json`, with a definition, a theorem and a private theorem

`scripts/test_doc_names.sh` cites them with this file and with the other one.
-/

@[expose] public section

namespace DocNamesTest.Json

/-- A definition that the documents of the test cite. -/
def read : Nat := 0

/-- A theorem in the namespace. -/
theorem read_eq_zero : read = 0 := rfl

/-- A private theorem, which a document can cite too. -/
private theorem read_le_one : read ≤ 1 := by decide

end DocNamesTest.Json
