module

public import EthLib.Execution.Proofs.Evm.Precompiles.P256Verify
public import EthLib.Cryptography.Proofs.Secp256r1.Security

/-!
# Proofs: P256VERIFY and the security game of ECDSA

A call on the digest of a message returns the word 1 exactly when the game's verification accepts.

The game is that of P-256 ECDSA as a GenDSA scheme, with `Π` the identity.

This file keeps the oracle and probability stack out of the other proofs of the precompile.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.P256Verify

open EthLib.Cryptography.Secp256r1

/-- A call on the digest of a message returns the word 1 exactly when the game accepts it.

The digest is the big-endian integer of `H m`, as the scheme reads it.

The game takes `r` and `s` in the scalar field, so they must also lie below `n`. -/
theorem p256Verify_callData_eq_ok_valid_iff_verify_ecdsaScheme {M : Type}
    -- The hash of the scheme, and the message.
    (H : M → Vector UInt8 32) (m : M) {r s qx qy : Nat}
    -- The value `r` fits in 32 bytes.
    (hr : r < 2 ^ 256)
    -- The value `s` fits in 32 bytes.
    (hs : s < 2 ^ 256)
    -- The x-coordinate of the key fits in 32 bytes.
    (hqx : qx < 2 ^ 256)
    -- The y-coordinate of the key fits in 32 bytes.
    (hqy : qy < 2 ^ 256)
    -- The call is given `gas` gas.
    (gas : Nat) :
    -- The call on the digest of `m` and the four other words returns the word 1.
    p256Verify (callData (Base.ByteOrder.ofBE (H m).toList) r s qx qy) gas = .ok VALID ↔
      -- The call has at least 6900 gas.
      GAS_P256VERIFY ≤ gas ∧
        -- Both coordinates of the key lie below `p`.
        ∃ (hx : qx < Fp.modulus) (hy : qy < Fp.modulus),
          -- Both `r` and `s` lie below `n`.
          (r < Fn.modulus ∧ s < Fn.modulus) ∧
            -- The game's verification accepts `(m, r, s)` under the key.
            Cryptography.Secp256k1.Security.verify (Security.ecdsaScheme H) (Equiv.refl _)
              (Point.affine ⟨qx, hx⟩ ⟨qy, hy⟩).toPoint m r s = true := by
  -- The digest of 32 bytes lies below `2 ^ 256`.
  have he : Base.ByteOrder.ofBE (H m).toList < 2 ^ 256 := by
    have := Base.ByteOrder.ofBE_lt (H m).toList
    simpa using this
  rw [p256Verify_callData_eq_ok_valid_iff he hr hs hqx hqy]
  simp only [Security.verify_eq_verify_ecdsaScheme, Bool.and_eq_true, decide_eq_true_eq]

end EthLib.Execution.Evm.Precompiles.P256Verify
