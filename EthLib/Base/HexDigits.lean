module

/-!
# `Base.HexDigits`

The number that digits in base 16 write, the most significant first.

It imports only the Lean toolchain, so the conversions of the Python boundary can use it too.
-/

@[expose] public section

namespace EthLib.Base

/-- The number that digit values in base 16 write, the most significant first.

It splits the digits in two halves, so a large number costs a shift and an addition per level. -/
def ofHexDigits (digits : List Nat) : Nat :=
  -- Sixteen digits or fewer read one at a time, on a number below `2 ^ 64` when each is below 16.
  if digits.length ≤ 16 then digits.foldl (fun n d => 16 * n + d) 0
  else
    -- The high half moves past the four bits of each digit of the low half.
    ofHexDigits (digits.take (digits.length - digits.length / 2)) <<<
        (4 * (digits.length / 2)) +
      ofHexDigits (digits.drop (digits.length - digits.length / 2))
termination_by digits.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

end EthLib.Base
