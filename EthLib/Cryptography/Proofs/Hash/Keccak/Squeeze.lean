module

public import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# Proofs: blockwise squeezing for SHAKE256

Relates byte-at-a-time `Internal.squeezeBytes` to 136-byte block extraction and a final prefix.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak.Squeeze

open EthLib.Cryptography.Hash.Keccak

/-- Copy `n` bytes from position `p` of a single Keccak state without permuting. -/
def write (s : State) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, p, out => write s n (p + 1) (out.push (s.byte p))

theorem last (s : State) (n p : Nat) (out : ByteArray) (h : p + n ≤ 136) :
    Internal.squeezeBytes keccakF 136 n s p out = write s n p out := by
  induction n generalizing p out with
  | zero => rfl
  | succ n ih =>
    rw [Internal.squeezeBytes, write]
    by_cases hlt : p + 1 < 136
    · rw [ite_eq_left hlt]
      exact ih _ _ (by omega)
    · have h0 : n = 0 := by omega
      subst n
      simp only [hlt, ↓reduceIte, write]

theorem split (s : State) (n p r : Nat) (out : ByteArray)
    (h : p + n = 136) (hn : 0 < n) (hr : 0 < r) :
    Internal.squeezeBytes keccakF 136 (n + r) s p out =
      Internal.squeezeBytes keccakF 136 r (keccakF s) 0 (write s n p out) := by
  induction n generalizing p out with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add, Internal.squeezeBytes, write]
    by_cases hlt : p + 1 < 136
    · rw [ite_eq_left hlt]
      exact ih _ _ (by omega) (by omega)
    · have h0 : n = 0 := by omega
      subst n
      simp only [Nat.zero_add, hlt, Nat.ne_of_gt hr, ↓reduceIte, write]

/-- Extract `k` full 136-byte blocks (permuting between blocks) and a final `f`-byte block. -/
def blocks (f : Nat) : Nat → State → ByteArray → ByteArray
  | 0, s, out => write s f 0 out
  | k + 1, s, out => blocks f k (keccakF s) (write s 136 0 out)

theorem blocks_eq (k f : Nat) (s : State) (out : ByteArray) (lo : 0 < f) (hi : f ≤ 136) :
    blocks f k s out = Internal.squeezeBytes keccakF 136 (136 * k + f) s 0 out := by
  induction k generalizing s out with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, blocks]
    exact (last _ _ _ _ (by omega)).symm
  | succ k ih =>
    rw [blocks, ih, show 136 * (k + 1) + f = 136 + (136 * k + f) by omega,
      split _ 136 _ _ _ rfl (by decide) (by omega)]

/-- Absorbed state for `SHAKE256` before squeezing. -/
def initial (m : ByteArray) : State :=
  Id.run (Internal.spongeAbsorb (fun s => pure (keccakF s)) RATE_256 0x1f m.size
    (Internal.laneAt m))

/-- Blockwise squeezing agrees with `shake256` for every message and output length. -/
theorem shake_blocks (m : ByteArray) (n : Nat) :
    let k := (n - 1) / 136
    shake256 m n = blocks (n - 136 * k) k (initial m) (ByteArray.emptyWithCapacity n) := by
  by_cases hn : n = 0
  · subst n
    rfl
  · dsimp only
    rw [blocks_eq _ _ _ _ (by omega) (by omega),
      show 136 * ((n - 1) / 136) + (n - 136 * ((n - 1) / 136)) = n by omega]
    rfl

end EthLib.Cryptography.Hash.Keccak.Squeeze
