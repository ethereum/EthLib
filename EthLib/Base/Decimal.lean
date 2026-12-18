module

/-!
# Canonical decimal numbers

A natural number has one decimal form without a leading zero.

The reader here accepts exactly that form, for numbers below a bound.
-/

@[expose] public section

namespace EthLib.Base

/-- The number below `bound` whose decimal form without a leading zero is the given text. -/
def parseCanonicalDecimal (bound : Nat) (digits : List Char) : Option Nat :=
  -- The value `sum d_i * 10^(k - 1 - i)` of the digits `d_0 ... d_(k-1)`, most significant first.
  let value := digits.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0
  -- Printing the value must give the text back.
  --
  -- That refuses the empty text, a leading zero, a sign and a character that is not a digit.
  if value < bound ∧ Nat.toDigits 10 value = digits then some value else none

end EthLib.Base
