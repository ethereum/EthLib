module

public import EthLib.Execution.State.Account

/-!
# Proofs: the bound of EIP-2681 on a nonce

A nonce rises by one without wrapping when it is not the greatest nonce of [EIP-2681][eip-2681].

[eip-2681]: https://eips.ethereum.org/EIPS/eip-2681
-/

@[expose] public section

namespace EthLib.Execution.State

/-- The greatest nonce of an account is `2^64 - 1`. -/
@[simp] theorem MAX_NONCE_toNat : MAX_NONCE.toNat = 2 ^ 64 - 1 := by
  decide

/-- A nonce that is not the greatest nonce grows by exactly one. -/
theorem nonce_add_one_toNat {nonce : UInt64} (guard : nonce ≠ MAX_NONCE) :
    (nonce + 1).toNat = nonce.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one]
  have := nonce.toNat_lt
  have : nonce.toNat ≠ 2 ^ 64 - 1 := fun h =>
    guard (UInt64.toNat_inj.mp (by rw [h, MAX_NONCE_toNat]))
  exact Nat.mod_eq_of_lt (by omega)

/-- A nonce that is not the greatest nonce does not grow to zero. -/
theorem nonce_add_one_ne_zero {nonce : UInt64} (guard : nonce ≠ MAX_NONCE) : nonce + 1 ≠ 0 :=
  fun h => by simpa [h] using nonce_add_one_toNat guard

end EthLib.Execution.State
