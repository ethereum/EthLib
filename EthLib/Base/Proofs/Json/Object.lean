module

public import EthLib.Base.Proofs.Toolchain.JsonBasic
public import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-!
# Reading back a JSON object

A JSON object built from a list of pairs holds each pair, when no name appears twice.

A name that the list does not hold is missing from the object.

When a name repeats, the object holds its last pair.
-/

@[expose] public section

namespace EthLib.Base.Json

open Lean

/-- A name written into an object is read back from it, when no name was written twice. -/
theorem getObjVal?_mkObj {pairs : List (String × Json)} {name : String} {value : Json}
    (distinct : pairs.Pairwise fun a b => a.1 ≠ b.1) (member : (name, value) ∈ pairs) :
    (Json.mkObj pairs).getObjVal? name = .ok value := by
  -- Distinct names stay distinct under the order an object is built with.
  have keys : pairs.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    distinct.imp fun different equal => different (Std.LawfulEqOrd.compare_eq_iff_eq.mp equal)
  have read :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) Std.ReflCmp.compare_self keys member
  simp only [Toolchain.Json.mkObj_eq, Toolchain.Json.getObjVal?_eq,
    Std.TreeMap.Raw.get?_eq_getElem?, read]

/-- A name that was not written into an object is not found in it.

The lookup fails with the message that names the missing property. -/
theorem getObjVal?_mkObj_of_not_mem {pairs : List (String × Json)} {name : String}
    (absent : name ∉ pairs.map Prod.fst) :
    (Json.mkObj pairs).getObjVal? name = .error s!"property not found: {name}" := by
  have none : (Std.TreeMap.Raw.ofList pairs (cmp := compare))[name]? = none :=
    Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (by simpa using absent)
  simp only [Toolchain.Json.mkObj_eq, Toolchain.Json.getObjVal?_eq,
    Std.TreeMap.Raw.get?_eq_getElem?, none]

/-- A name is read from the last pair that holds it, when names may repeat. -/
theorem getObjVal?_mkObj_eq_lookup (pairs : List (String × Json)) (name : String) :
    (Json.mkObj pairs).getObjVal? name =
      ((pairs.reverse.lookup name).map Except.ok).getD
        (.error s!"property not found: {name}") := by
  -- The order an object is built with compares names as the lookup does.
  have same : (fun p : String × Json => if compare p.1 name = .eq then some p.2 else none) =
      fun p => if name == p.1 then some p.2 else none := by
    funext p
    simp only [beq_iff_eq, Std.LawfulEqOrd.compare_eq_iff_eq]
    by_cases h : p.1 = name
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [Toolchain.Json.mkObj_eq, Toolchain.Json.getObjVal?_eq,
    Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list Std.TreeMap.Raw.WF.emptyc,
    Std.TreeMap.Raw.getElem?_emptyc, Option.or_none, List.findSomeRev?_eq_findSome?_reverse,
    same, ← List.lookup_eq_findSome?]
  cases pairs.reverse.lookup name <;> rfl

end EthLib.Base.Json
