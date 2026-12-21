module

/-!
# `Base.ListChain`

Whether a relation holds between each element of a list and the next, in one pass.

It also finds the first adjacent pair outside the relation, with the place of its first element.
-/

@[expose] public section

namespace EthLib.Base

/-- Whether `r` holds between each element of a list and the next. -/
def isChain {α : Type} (r : α → α → Bool) : List α → Bool
  -- An empty list has no adjacent pair.
  | [] => true
  -- The walk carries the previous element, so it builds no list.
  | a :: rest => go a rest
where
  /-- Whether `r` holds between `previous` and the first element, and then along the list. -/
  go (previous : α) : List α → Bool
    -- No element follows the previous one.
    | [] => true
    -- The walk stops at the first pair that `r` does not relate.
    | b :: rest => r previous b && go b rest

/-- The first `(i, a, b)` with `a`, `b` at places `i`, `i + 1` of a list and `r a b` false. -/
def findChainBreak? {α : Type} (r : α → α → Bool) : List α → Option (Nat × α × α)
  -- An empty list has no adjacent pair.
  | [] => none
  -- The search starts at place 0, with the first element as the previous one.
  | a :: rest => go 0 a rest
where
  /-- The search after `previous`, the element at place `place`. -/
  go (place : Nat) (previous : α) : List α → Option (Nat × α × α)
    -- No element follows the previous one.
    | [] => none
    -- The first pair that `r` does not relate ends the search.
    | b :: rest => if r previous b then go (place + 1) b rest else some (place, previous, b)

end EthLib.Base
