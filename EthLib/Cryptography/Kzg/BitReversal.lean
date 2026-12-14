module

/-!
# `BitReversal`

The bit reversal of an index, and the bit-reversal permutation of an array.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg.BitReversal

/-- Reverse the lower `bits` bits of `x` onto the accumulator `r`.

The accumulator starts at `0`. -/
def reverseBitsAux (x r : Nat) : Nat → Nat
  | 0 => r
  | bits + 1 => reverseBitsAux (x >>> 1) ((r <<< 1) ||| (x &&& 1)) bits

/-- Reverse the bit order of `n` over `log2 order` bits.

`order` must be a positive power of two, and `n` below it. -/
def reverseBits (n order : Nat) : Nat :=
  -- The permutation takes a proof that its size qualifies.
  --
  -- The other caller passes the constant 128.
  --
  -- The lowest `b - 1` bits of `n` are reversed, where `b` is the bit length of `order`.
  --
  -- That count `b - 1` is `log2 order`.
  reverseBitsAux n 0 order.log2

/-- With `r` on top of `bits` reversed bits, the result stays below `(r + 1) * 2^bits`. -/
theorem reverseBitsAux_lt (x r : Nat) : (bits : Nat) → reverseBitsAux x r bits < (r + 1) * 2 ^ bits
  | 0 => by simp [reverseBitsAux]
  | bits + 1 => by
    have hlow : x &&& 1 < 2 ^ 1 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hacc : (r <<< 1) ||| (x &&& 1) = 2 * r + (x &&& 1) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt hlow, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
    have := reverseBitsAux_lt (x >>> 1) ((r <<< 1) ||| (x &&& 1)) bits
    rw [hacc] at this
    have hbit : x &&& 1 ≤ 1 := Nat.and_le_right
    have hpow : (2 * r + (x &&& 1) + 1) * 2 ^ bits ≤ (r + 1) * 2 ^ (bits + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ bits) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [reverseBitsAux, hacc]
    exact Nat.lt_of_lt_of_le this hpow

/-- A reversed index stays below a positive `order`: it has `log2 order` bits. -/
theorem reverseBits_lt (n : Nat) {order : Nat} (h : 0 < order) : reverseBits n order < order :=
  Nat.lt_of_lt_of_le (by simpa [reverseBits] using reverseBitsAux_lt n 0 order.log2)
    (Nat.log2_self_le (Nat.ne_of_gt h))

/-- The sizes the bit-reversal permutation takes: zero and the powers of two.

At other sizes, such as 3, some entries would be lost and others repeated.

A size `n` qualifies exactly when `n` and `n - 1` have no bit in common. -/
def IsBitReversalSize (n : Nat) : Prop := n &&& (n - 1) = 0

instance instDecidableIsBitReversalSize (n : Nat) : Decidable (IsBitReversalSize n) :=
  inferInstanceAs (Decidable (n &&& (n - 1) = 0))

/-- Every power of two is a size the permutation takes. -/
theorem isBitReversalSize_two_pow (k : Nat) : IsBitReversalSize (2 ^ k) := by
  rw [IsBitReversalSize, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

/-- The bit-reversal permutation: entry `i` of the output is entry `rev(i)` of the input.

Here `rev` reverses the bits of an index below the size.

The size must be zero or a power of two, and the permutation is then an involution. -/
def bitReversalPermutation {α : Type _} (seq : Array α) (_hsize : IsBitReversalSize seq.size) :
    Array α :=
  -- Entry `i` of the output is entry `rev(i)` of the input, for every `i` below the size.
  Array.ofFn (n := seq.size) fun i =>
    seq[reverseBits i.val seq.size]'(reverseBits_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

end EthLib.Cryptography.Kzg.BitReversal
