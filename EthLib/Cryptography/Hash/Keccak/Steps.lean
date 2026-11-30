module

public import EthLib.Cryptography.Hash.Keccak.State

/-!
# `Hash.Keccak.Steps`

The lane map of the step mapping π, and the step mapping ι with any round constant.

The sources are [FIPS 202][fips202], §3.2.3 and §3.2.5, and [the Keccak reference][ref], §1.2.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
[ref]: https://keccak.team/files/Keccak-reference-3.0.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- Where π moves lane `i = (x, y)`: to lane `(y, (2x + 3y) mod 5)`, the Keccak reference §1.2. -/
def piTarget (i : Fin 25) : Fin 25 :=
  -- Lane `i` is lane `(x, y)` with `x = i mod 5` and `y = i / 5`.
  laneIndex ⟨i.val / 5, by omega⟩ ⟨(2 * (i.val % 5) + 3 * (i.val / 5)) % 5, by omega⟩

/-- The lane that π moves to lane `i = (x, y)`: lane `((x + 3y) mod 5, x)`, FIPS 202 §3.2.3. -/
def piSource (i : Fin 25) : Fin 25 :=
  -- Lane `i` is lane `(x, y)` with `x = i mod 5` and `y = i / 5`.
  laneIndex ⟨(i.val % 5 + 3 * (i.val / 5)) % 5, by omega⟩ ⟨i.val % 5, by omega⟩

/-- The step mapping ι with any constant `rc`: XOR `rc` into lane `(0, 0)`, FIPS 202 §3.2.5. -/
def iotaWith (rc : UInt64) (A : State) : State :=
  -- Algorithm 6, steps 1, 4 and 5, with `rc` in place of the round constant.
  --
  -- This is the specification's XOR into a lane, and ι of round `i_r` is this map with `RC[i_r]`.
  A.xorLane 0 rc

end EthLib.Cryptography.Hash.Keccak
