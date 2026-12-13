module

public import EthLib.Cryptography.Kzg.BitReversal
public import Mathlib.Data.List.FinRange

/-!
# Proofs: bit reversal

The bits of a reversed index are the input bits in reverse order.

Every other property follows from that description.

So reversing twice gives back the index, and the permutation is an involution.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg.BitReversal

/-- Bit `i` of `reverseBitsAux x r bits`.

Below `bits` it is the mirrored bit of `x`.

At and above `bits` it comes from the accumulator `r`. -/
theorem testBit_reverseBitsAux (bits x r i : Nat) :
    (reverseBitsAux x r bits).testBit i =
      if i < bits then x.testBit (bits - 1 - i) else r.testBit (i - bits) := by
  induction bits generalizing x r i with
  | zero => simp [reverseBitsAux]
  | succ b ih =>
    rw [reverseBitsAux, ih]
    rcases Nat.lt_trichotomy i b with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.testBit_shiftRight]
      exact congrArg x.testBit (by omega)
    · subst h
      rw [ite_eq_right (Nat.lt_irrefl i), ite_eq_left (Nat.lt_succ_self i),
        Nat.sub_self, show i + 1 - 1 - i = 0 by omega]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show i - b = (i - (b + 1)) + 1 by omega]
      have hand : x &&& 1 < 2 ^ (i - (b + 1) + 1) :=
        Nat.lt_of_le_of_lt Nat.and_le_right
          (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_lt_two_pow hand]
      simp [Nat.le_add_left]

/-- Bit `i` of `reverseBits n (2 ^ k)` is bit `k - 1 - i` of `n` (and `false` at or above `k`). -/
theorem testBit_reverseBits (n k i : Nat) :
    (reverseBits n (2 ^ k)).testBit i =
      if i < k then n.testBit (k - 1 - i) else false := by
  rw [reverseBits, Nat.log2_two_pow, testBit_reverseBitsAux]
  simp

/-- `reverseBits _ order` stays below `order` for power-of-two `order`. -/
theorem reverseBits_lt_two_pow (n k : Nat) :
    reverseBits n (2 ^ k) < 2 ^ k := by
  rcases Nat.lt_or_ge (reverseBits n (2 ^ k)) (2 ^ k) with h | h
  · exact h
  · obtain ⟨i, hi, hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
    rw [testBit_reverseBits, ite_eq_right (by omega)] at hbit
    exact absurd hbit Bool.false_ne_true

/-- `reverseBits _ order` is an involution on `[0, order)` for power-of-two `order`. -/
theorem reverseBits_reverseBits {n k : Nat} (h : n < 2 ^ k) :
    reverseBits (reverseBits n (2 ^ k)) (2 ^ k) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_reverseBits]
  by_cases hi : i < k
  · rw [ite_eq_left hi, testBit_reverseBits, ite_eq_left (by omega)]
    exact congrArg n.testBit (by omega)
  · rw [ite_eq_right hi]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))).symm

/-- The sizes the permutation takes are exactly zero and the powers of two.

At every other size the permutation has no value, as the reversal of a size-3 array has none. -/
theorem isBitReversalSize_iff {n : Nat} :
    IsBitReversalSize n ↔ n = 0 ∨ ∃ k, n = 2 ^ k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact .inl h0
    refine .inr ⟨n.log2, ?_⟩
    have hle : 2 ^ n.log2 ≤ n := Nat.log2_self_le (Nat.ne_of_gt hpos)
    have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    refine (Nat.eq_or_lt_of_le hle).elim Eq.symm fun hgt => absurd h ?_
    -- Both `n` and `n - 1` lie in `[2^k, 2^(k+1))`, so both have bit `k`, for `k = log2 n`.
    have hbit : ∀ m, 2 ^ n.log2 ≤ m → m < 2 ^ (n.log2 + 1) → m.testBit n.log2 = true := by
      intro m hm1 hm2
      have hrest : m - 2 ^ n.log2 < 2 ^ n.log2 := by rw [Nat.pow_succ] at hm2; omega
      rw [show m = 2 ^ n.log2 + (m - 2 ^ n.log2) by omega, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hrest]
      rfl
    intro hand
    have := congrArg (Nat.testBit · n.log2) hand
    simp only [Nat.testBit_and, hbit n hle hlt, hbit (n - 1) (by omega) (by omega),
      Nat.zero_testBit] at this
    exact Bool.noConfusion this
  · rintro (h0 | ⟨k, rfl⟩)
    · subst h0; decide
    · exact isBitReversalSize_two_pow k

/-- The permutation keeps the size. -/
theorem size_bitReversalPermutation {α : Type _} (seq : Array α)
    {hseq : IsBitReversalSize seq.size} :
    (bitReversalPermutation seq hseq).size = seq.size := by
  simp [bitReversalPermutation]

/-- Equal inputs have equal permutations, whatever the proofs of their sizes. -/
theorem bitReversalPermutation_congr {α : Type _} {a b : Array α} (hab : a = b)
    (ha : IsBitReversalSize a.size) (hb : IsBitReversalSize b.size) :
    bitReversalPermutation a ha = bitReversalPermutation b hb := by
  subst hab; rfl

/-- Element `i` of the permutation is the element of the input at the reversed index. -/
theorem getElem_bitReversalPermutation {α : Type _} [Inhabited α]
    (seq : Array α) {hseq : IsBitReversalSize seq.size} (i : Nat)
    (h : i < (bitReversalPermutation seq hseq).size) :
    (bitReversalPermutation seq hseq)[i] = seq[reverseBits i seq.size]! := by
  have hi : i < seq.size := by simpa [bitReversalPermutation] using h
  rw [getElem!_pos seq _ (reverseBits_lt i (by omega))]
  simp [bitReversalPermutation]

/-- At a size the permutation takes, reversing an index below the size twice gives it back. -/
theorem reverseBits_reverseBits_of_isBitReversalSize {n i : Nat} (hn : IsBitReversalSize n)
    (hi : i < n) : reverseBits (reverseBits i n) n = i := by
  obtain h0 | ⟨k, rfl⟩ := isBitReversalSize_iff.mp hn
  · omega
  · exact reverseBits_reverseBits hi

/-- The permutation is an involution: applied twice, it gives back the input. -/
theorem bitReversalPermutation_bitReversalPermutation {α : Type _}
    [Inhabited α] (seq : Array α) (hseq : IsBitReversalSize seq.size)
    (hbrp : IsBitReversalSize (bitReversalPermutation seq hseq).size) :
    bitReversalPermutation (bitReversalPermutation seq hseq) hbrp = seq := by
  apply Array.ext
  · rw [size_bitReversalPermutation, size_bitReversalPermutation]
  · intro i h1 h2
    have hrev : reverseBits i seq.size < seq.size := reverseBits_lt i (by omega)
    rw [getElem_bitReversalPermutation _ i h1, size_bitReversalPermutation,
      getElem!_pos (bitReversalPermutation seq hseq) (reverseBits i seq.size)
        (by rwa [size_bitReversalPermutation]),
      getElem_bitReversalPermutation seq (reverseBits i seq.size)
        (by rwa [size_bitReversalPermutation]),
      reverseBits_reverseBits_of_isBitReversalSize hseq h2, getElem!_pos seq i h2]

/-- The output holds the entries of the input, each as often, in another order. -/
theorem bitReversalPermutation_perm {α : Type _} (seq : Array α)
    (hseq : IsBitReversalSize seq.size) :
    (bitReversalPermutation seq hseq).toList.Perm seq.toList := by
  -- Reversing the bits of an index is a bijection of the indices, as it is an involution.
  let rev : Fin seq.size → Fin seq.size := fun i =>
    ⟨reverseBits i.val seq.size, reverseBits_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  have hrev : Function.Involutive rev := fun i =>
    Fin.ext (reverseBits_reverseBits_of_isBitReversalSize hseq i.isLt)
  have hperm := Equiv.Perm.ofFn_comp_perm hrev.toPerm (fun i : Fin seq.size => seq[i])
  have hself : List.ofFn (fun i : Fin seq.size => seq[i]) = seq.toList := by
    rw [← Array.toList_ofFn]
    exact congrArg Array.toList (Array.ext' (by simp))
  rw [hself] at hperm
  simpa [bitReversalPermutation, rev, Function.comp_def] using hperm

end EthLib.Cryptography.Kzg.BitReversal
