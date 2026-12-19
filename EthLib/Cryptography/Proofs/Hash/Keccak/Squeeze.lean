module

public import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# Proofs: squeezing a sponge block by block

EthLib squeezes the output of FIPS 202 Algorithm 8 a byte at a time.

The same output is whole blocks, with one permutation between two blocks, then part of a block.

So the byte loop agrees with the block-wise steps 8 to 10 of Algorithm 8.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The bytes `start` to `start + len - 1` of a state, appended to `out`, with no permutation. -/
def copyStateBytes (S : State) : (len start : Nat) → ByteArray → ByteArray
  | 0, _, out => out
  | len + 1, start, out => copyStateBytes S len (start + 1) (out.push (S.byte start))

/-- Squeezing that ends within the current block copies bytes of the state, with no permutation.

This holds also when the last byte is the last of the block. -/
theorem squeezeBytes_eq_copyStateBytes (f : State → State) (rate len start : Nat) (S : State)
    (out : ByteArray) (h : start + len ≤ rate) :
    Internal.squeezeBytes f rate len S start out = copyStateBytes S len start out := by
  induction len generalizing start out with
  | zero => rfl
  | succ len ih =>
    rw [Internal.squeezeBytes, copyStateBytes]
    by_cases hlt : start + 1 < rate
    · rw [ite_eq_left hlt]
      exact ih _ _ (by omega)
    · -- The byte is the last of the block, so it is also the last byte asked for.
      have h0 : len = 0 := by omega
      subst len
      simp only [hlt, ↓reduceIte, copyStateBytes]

/-- Squeezing to the end of the block and on copies its rest, permutes, then goes on from byte 0. -/
theorem squeezeBytes_add_of_blockEnd (f : State → State) (rate len start rest : Nat) (S : State)
    (out : ByteArray)
    -- The first `len` bytes, at least one, are the rest of the block.
    (h : start + len = rate) (hlen : 0 < len) :
    Internal.squeezeBytes f rate (len + rest) S start out =
      Internal.squeezeBytes f rate rest (f S) 0 (copyStateBytes S len start out) := by
  rcases Nat.eq_zero_or_pos rest with rfl | hrest
  · -- With no byte after the block, the permutation never shows in the output.
    rw [Nat.add_zero, squeezeBytes_eq_copyStateBytes _ _ _ _ _ _ (by omega)]
    rfl
  induction len generalizing start out with
  | zero => omega
  | succ len ih =>
    rw [Nat.succ_add, Internal.squeezeBytes, copyStateBytes]
    by_cases hlt : start + 1 < rate
    · rw [ite_eq_left hlt]
      exact ih _ _ (by omega) (by omega)
    · have h0 : len = 0 := by omega
      subst len
      simp only [Nat.zero_add, hlt, Nat.ne_of_gt hrest, ↓reduceIte, copyStateBytes]

/-- Copy `blocks` whole blocks of `rate` bytes with a permutation after each, then `last` bytes. -/
def squeezeBlocks (f : State → State) (rate last : Nat) : (blocks : Nat) → State → ByteArray →
    ByteArray
  | 0, S, out => copyStateBytes S last 0 out
  | blocks + 1, S, out => squeezeBlocks f rate last blocks (f S) (copyStateBytes S rate 0 out)

/-- Whole blocks, then a last block of at most `rate` bytes, give the byte-at-a-time squeeze. -/
theorem squeezeBlocks_eq_squeezeBytes (f : State → State) (rate blocks last : Nat) (S : State)
    (out : ByteArray) (hlast : last ≤ rate) :
    squeezeBlocks f rate last blocks S out =
      Internal.squeezeBytes f rate (rate * blocks + last) S 0 out := by
  induction blocks generalizing S out with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, squeezeBlocks]
    exact (squeezeBytes_eq_copyStateBytes _ _ _ _ _ _ (by omega)).symm
  | succ blocks ih =>
    rcases Nat.eq_zero_or_pos rate with rfl | hrate
    · -- A block of no byte copies nothing, so only the empty last block is left.
      obtain rfl : last = 0 := by omega
      simp only [Nat.zero_mul, Nat.add_zero] at ih ⊢
      rw [squeezeBlocks, ih]
      rfl
    · rw [squeezeBlocks, ih, show rate * (blocks + 1) + last = rate + (rate * blocks + last) by
          rw [Nat.mul_succ]; omega,
        squeezeBytes_add_of_blockEnd _ _ _ _ _ _ _ (Nat.zero_add rate) hrate]

/-- Squeezing `len` bytes from byte 0 is whole blocks, then a last block of 1 to `rate` bytes.

There are `(len - 1) / rate` whole blocks; with no byte asked for, there are none. -/
theorem squeezeBytes_eq_squeezeBlocks (f : State → State) (rate len : Nat) (S : State)
    (out : ByteArray) (hrate : 0 < rate) :
    Internal.squeezeBytes f rate len S 0 out =
      squeezeBlocks f rate (len - rate * ((len - 1) / rate)) ((len - 1) / rate) S out := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · simp only [Nat.zero_sub, Nat.zero_div, Nat.mul_zero, squeezeBlocks, copyStateBytes,
      Internal.squeezeBytes]
  · -- The whole blocks take at most `len - 1` bytes and leave at most `rate`.
    have hdiv := Nat.div_add_mod (len - 1) rate
    have hmod := Nat.mod_lt (len - 1) hrate
    generalize (len - 1) / rate = blocks at *
    rw [squeezeBlocks_eq_squeezeBytes _ _ _ _ _ _ (by omega),
      Nat.add_sub_cancel' (by omega)]

/-- SHAKE256 is whole blocks of 136 bytes of the absorbed state, then a last block of 1 to 136.

With no byte asked for, it is empty. -/
theorem shake256_eq_squeezeBlocks (msg : ByteArray) (len : Nat) :
    -- The `len` bytes of SHAKE256 of the message.
    shake256 msg len =
      -- Whole blocks of 136 bytes, then the rest of the bytes from one more block.
      squeezeBlocks keccakF RATE_256 (len - RATE_256 * ((len - 1) / RATE_256))
        ((len - 1) / RATE_256)
        -- The state after the message and its padding are absorbed.
        (Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x1F msg.size
          (Internal.laneAt msg)))
        (ByteArray.emptyWithCapacity len) := by
  rw [shake256, squeezeBytes_eq_squeezeBlocks _ _ _ _ _ (by decide)]

end EthLib.Cryptography.Hash.Keccak
