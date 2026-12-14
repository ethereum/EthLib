module

-- The theorem below restates the body of `Nat.isPowerOfTwo`.
import all Init.Data.Nat.Power2.Basic

/-!
# `Base.Proofs.Toolchain.NatPower2`

The meaning of a power of two, from `Init.Data.Nat.Power2.Basic` of Lean.

Lean does not expose the body of `Nat.isPowerOfTwo` to other modules.

This module reads it and states it as a public theorem.
-/

@[expose] public section

namespace EthLib.Base.Toolchain.Nat

/-- A number is a power of two exactly when it is `2 ^ k` for some `k`. -/
theorem isPowerOfTwo_iff {n : Nat} : n.isPowerOfTwo ↔ ∃ k, n = 2 ^ k :=
  Iff.rfl

end EthLib.Base.Toolchain.Nat
