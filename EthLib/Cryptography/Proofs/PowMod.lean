module

public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Proofs: powers in `ZMod m` from one modular power

Lean core's modular power computes `b ^ e % m` by square-and-multiply.

Every step is a GMP-accelerated `Nat` operation, so the kernel evaluates it by `decide`.

It does so even for exponents hundreds of bits wide.

The first two lemmas turn such a computation into `(b : ZMod m) ^ e = 1` or its negation.

Lucas primality certificates consume these facts.

The third reads the negation as an obstruction: `b` has no `k`-th root modulo a prime.
-/

@[expose] public section

namespace EthLib.Cryptography.PowMod

/-- `(b : ZMod m) ^ e = 1` is decided by one modular power. -/
theorem natCast_pow_eq_one_iff (m b e : Nat) :
    ((b : ZMod m) ^ e = 1) ↔ Nat.powMod b e m = 1 % m := by
  rw [Nat.powMod_def, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m),
      ZMod.natCast_eq_natCast_iff]
  exact Iff.rfl

/-- The `≠ 1` half of a Lucas certificate.

It refutes `(b : ZMod m) ^ ((m - 1) / q) = 1` by one modular power. -/
theorem natCast_pow_div_ne_one (m b q : Nat)
    (hne : Nat.powMod b ((m - 1) / q) m ≠ 1 % m) :
    ((b : ZMod m) ^ ((m - 1) / q)) ≠ 1 := fun h =>
  hne ((natCast_pow_eq_one_iff m b _).mp h)

/-- `b` has no `k`-th root modulo the prime `p` under three conditions.

The conditions: `k` divides `p - 1`, `b` is nonzero modulo `p`, and `b ^ ((p - 1) / k) mod p ≠ 1`.

This is the easy half of Euler's criterion for `k`-th powers. -/
theorem pow_ne_natCast {p : Nat} [Fact p.Prime] (k b : Nat) (hk : k ∣ p - 1)
    (hb : (b : ZMod p) ≠ 0) (hne : Nat.powMod b ((p - 1) / k) p ≠ 1 % p) (z : ZMod p) :
    z ^ k ≠ b := by
  intro h
  -- `k` is not zero, since `p - 1` is not.
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := (Fact.out : p.Prime).two_le
    rw [zero_dvd_iff] at hk
    omega
  -- `z` is not zero, since its power `b` is not.
  have hz : z ≠ 0 := by
    rintro rfl
    exact hb (by rw [← h, zero_pow hk0])
  -- A root gives `b ^ ((p - 1) / k) = z ^ (p - 1) = 1`, by Fermat's little theorem.
  apply natCast_pow_div_ne_one p b k hne
  rw [← h, ← pow_mul, Nat.mul_div_cancel' hk]
  exact ZMod.pow_card_sub_one_eq_one hz

end EthLib.Cryptography.PowMod
