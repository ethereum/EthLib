module

/-!
# `Base.Except`

An assertion in `Except`, the first failure of a list of checks, and the success of two steps.

It sits outside the property modules, so a specification module may import it.

The remaining success and failure properties live in `EthLib/Base/Proofs/Except.lean`.
-/

@[expose] public section

namespace EthLib.Base

/-- An assertion: success when the condition holds, and the error otherwise. -/
def ensure {ε : Type} (condition : Prop) [Decidable condition] (error : ε) : Except ε Unit :=
  if condition then .ok () else .error error

/-- The first error whose condition fails, in order, or success when every condition holds. -/
def firstFailure {ε : Type} : List (Bool × ε) → Except ε Unit
  -- Walk the list from the front and stop at the first condition that is false.
  | [] => .ok ()
  | (condition, error) :: rest => if condition then firstFailure rest else .error error

/-- Two steps in sequence succeed exactly when the first succeeds with some value.

The second step must then succeed on that value. -/
theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {y : β} :
    x >>= g = .ok y ↔ ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x <;> simp [bind, Except.bind]

end EthLib.Base
