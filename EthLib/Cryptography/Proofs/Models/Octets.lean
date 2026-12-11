module

/-!
# Octets and 32-bit words of the models

Numbers read from octets and written back, least significant octet first, and the sum of two
32-bit words.

The models of RFC 8439 and RFC 7914 share them, and import nothing from the implementation.
-/

@[expose] public section

namespace EthLib.Cryptography.Models

/-- The number that octets encode, least significant octet first. -/
def leNum : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNum bs

/-- The `n` low octets of a number, least significant first. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => (x % 256).toUInt8 :: leBytes n (x / 256)

/-- The sum of two 32-bit words, modulo `2^32`. -/
def add (a b : Nat) : Nat :=
  (a + b) % 2 ^ 32

/-- The encoding of a number has `n` octets. -/
theorem length_leBytes : ∀ (n x : Nat), (leBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [leBytes, length_leBytes n]

/-- Octet `k` below `n` of the encoding is the quotient by `256 ^ k`, cut to an octet. -/
theorem getElem?_leBytes : ∀ (n x k : Nat),
    (leBytes n x)[k]? = if k < n then some (UInt8.ofNat (x / 256 ^ k)) else none
  | 0, _, k => by simp [leBytes]
  | n + 1, x, 0 => by
    simp only [leBytes, List.getElem?_cons_zero, Nat.pow_zero, Nat.div_one, Nat.toUInt8]
    rw [ite_eq_left (by omega), ← UInt8.ofNat_mod_size (x := x)]
  | n + 1, x, k + 1 => by
    simp only [leBytes, List.getElem?_cons_succ, getElem?_leBytes n (x / 256) k,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
    split <;> split <;> first | rfl | omega

/-- Octets read as a fold from the last octet down. -/
theorem leNum_eq_foldr (l : List UInt8) :
    leNum l = l.foldr (fun byte acc => byte.toNat + 256 * acc) 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [leNum, ih]

/-- An octet appended after `l` adds its value times `256` to the power of the length of `l`. -/
theorem leNum_append_singleton (l : List UInt8) (b : UInt8) :
    leNum (l ++ [b]) = leNum l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [leNum]
  | cons c l ih =>
    simp only [List.cons_append, leNum, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ l.length)]
    omega

end EthLib.Cryptography.Models
