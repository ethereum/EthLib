module

/-!
# A definition in another namespace and file

`scripts/test_doc_names.sh` cites it with this file and with the other one.
-/

@[expose] public section

namespace DocNamesTest.Other

/-- A definition that the documents of the test cite. -/
def write : Nat := 1

end DocNamesTest.Other
