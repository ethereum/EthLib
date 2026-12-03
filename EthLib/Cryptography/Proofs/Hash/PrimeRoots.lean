module

/-!
# The fractional bits of prime roots

SHA-256 and SHA-512 take their constants from the square and cube roots of the first primes.

FIPS 180-4 §4.2.2, §4.2.3, §5.3.3 and §5.3.5 state these derivations.

The checks below are decidable, so the kernel checks each constant against its derivation.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.PrimeRoots

/--
Whether a number below 576 is prime.

Trial division stops at 23, since every composite below 24^2 has a divisor that small.
-/
def smallPrime (candidate : Nat) : Bool :=
  2 ≤ candidate && (List.range 24).all fun divisor =>
    divisor < 2 || divisor * divisor > candidate || candidate % divisor != 0

/-- The primes below a bound, in order, for bounds up to 576. -/
def smallPrimes (bound : Nat) : List Nat := (List.range bound).filter smallPrime

/-- The largest number below 24 whose square is at most the given one. -/
def wholeSquareRoot (value : Nat) : Nat :=
  (List.range 24).foldl
    (fun best candidate => if candidate * candidate ≤ value then candidate else best) 0

/-- The largest number below 9 whose cube is at most the given one. -/
def wholeCubeRoot (value : Nat) : Nat :=
  (List.range 9).foldl
    (fun best candidate => if candidate ^ 3 ≤ value then candidate else best) 0

/--
Whether a word is the first `bits` fractional bits of the square root of a prime.

Let `root = ⌊√prime⌋ · 2^bits + word`.

The word is right exactly when `root^2 ≤ prime · 2^(2 bits) < (root + 1)^2`.
-/
def squareRootFraction (bits prime word : Nat) : Bool :=
  let root := wholeSquareRoot prime * 2 ^ bits + word
  word < 2 ^ bits && root ^ 2 ≤ prime * 2 ^ (2 * bits) && prime * 2 ^ (2 * bits) < (root + 1) ^ 2

/--
Whether a word is the first `bits` fractional bits of the cube root of a prime.

Let `root = ⌊∛prime⌋ · 2^bits + word`.

The word is right exactly when `root^3 ≤ prime · 2^(3 bits) < (root + 1)^3`.
-/
def cubeRootFraction (bits prime word : Nat) : Bool :=
  let root := wholeCubeRoot prime * 2 ^ bits + word
  word < 2 ^ bits && root ^ 3 ≤ prime * 2 ^ (3 * bits) && prime * 2 ^ (3 * bits) < (root + 1) ^ 3

end EthLib.Cryptography.Hash.PrimeRoots
