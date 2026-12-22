module

public import EthLib.Base.Nat

/-!
# `Base.Proofs.Nat`

Facts about natural numbers that Lean core does not prove and that several layers use.

They cover remainders, repeated steps, hex digits, rounded quotients and the shares of a total.

The quotient rounded up is the fewest blocks that cover a number, and it grows with the number.

They also cover the bits and `log2` of a number.

Lean writes a digit `0` to `9` or `a` to `f` for a number below sixteen, and `*` from sixteen on.

Lean states each case as a public lemma, and this module gathers them into one equation.
-/

@[expose] public section

namespace EthLib.Base

/-- Rounding down to a multiple of a step keeps the order. -/
theorem rounded_mono (inc : Nat) {low high : Nat} (le : low ≤ high) :
    low - low % inc ≤ high - high % inc := by
  have one := Nat.mod_add_div low inc
  have two := Nat.mod_add_div high inc
  have three := Nat.div_le_div_right (c := inc) le
  have four := Nat.mul_le_mul_left inc three
  omega

/-- A number `x` below `p` with `x mod n = r` is `r`, when `p <= r + n`.

The quotient is then 0, since a quotient of 1 or more would put `x` at `r + n` or above. -/
theorem eq_of_mod_eq_of_lt {x n r p : Nat} (hx : x % n = r) (hlt : x < p) (hp : p ≤ r + n) :
    x = r := by
  have hdiv := Nat.mod_add_div x n
  by_cases h0 : x / n = 0
  · rw [h0, Nat.mul_zero, Nat.add_zero] at hdiv
    omega
  · have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h0)
    omega

/-- Two numbers that differ by less than a length lie at different positions modulo it. -/
theorem _root_.Nat.mod_ne_of_sub_lt {low high length : Nat} (lt : low < high)
    (close : high - low < length) : high % length ≠ low % length := by
  intro same
  have zero := Nat.sub_mod_eq_zero_of_mod_eq same
  rw [Nat.mod_eq_of_lt close] at zero
  omega

/-- Iterating `k` times from `f a` is iterating `k + 1` times from `a`. -/
theorem repeat_apply_eq_repeat_succ {α : Type} (f : α → α) (k : Nat) (a : α) :
    Nat.repeat f k (f a) = Nat.repeat f (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

/-- The digit of a number below sixteen is `0` to `9` or `a` to `f`, and `*` for any other. -/
theorem digitChar_eq (n : Nat) :
    -- The digit is this chain of tests, which `decide` can evaluate, unlike its hidden body.
    n.digitChar =
      -- Zero to nine give the characters `0` to `9`.
      if n = 0 then '0' else if n = 1 then '1' else if n = 2 then '2' else
      if n = 3 then '3' else if n = 4 then '4' else if n = 5 then '5' else
      if n = 6 then '6' else if n = 7 then '7' else if n = 8 then '8' else
      if n = 9 then '9' else
      -- Ten to fifteen give the letters `a` to `f`.
      if n = 0xa then 'a' else if n = 0xb then 'b' else if n = 0xc then 'c' else
      if n = 0xd then 'd' else if n = 0xe then 'e' else if n = 0xf then 'f' else
      -- Any other number gives `*`.
      '*' := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | n + 16 => simp

/-- Whole increments of a total, times one increment's share of a factor, are at most the total's.

The share of an increment is the increment times the factor over the root.

The share of the total is the total times the factor over the root. -/
theorem div_mul_div_le_mul_div (total increment factor root : Nat) :
    total / increment * (increment * factor / root) ≤ total * factor / root :=
  calc total / increment * (increment * factor / root)
      ≤ total / increment * (increment * factor) / root := Nat.mul_div_le_mul_div_assoc _ _ _
    _ ≤ total * factor / root := by
        refine Nat.div_le_div_right ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- The rounded-up quotient is at most its numerator. -/
theorem ceil_div_le (c q : Nat) : (c + q - 1) / q ≤ c := by
  rcases Nat.eq_zero_or_pos q with rfl | pos
  · simp
  · exact (Nat.div_le_iff_le_mul pos).mpr (by
      have := Nat.le_mul_of_pos_right c pos
      omega)

/-- The quotient of a sum is at most the floor of one quotient plus the ceiling of the other. -/
theorem floor_add_ceil_le (a b Q : Nat) (pos : 0 < Q) :
    (a + b) / Q ≤ a / Q + (b + Q - 1) / Q := by
  apply (Nat.div_le_iff_le_mul pos).mpr
  rw [Nat.add_mul, Nat.mul_comm (_ / Q) Q, Nat.mul_comm ((b + Q - 1) / Q) Q]
  have ha := Nat.div_add_mod a Q
  have hr := Nat.mod_lt a pos
  have hb := Nat.div_add_mod (b + Q - 1) Q
  have hs := Nat.mod_lt (b + Q - 1) pos
  omega

/-- Round down a sum using an upper bound that rounds the added amount up instead. -/
theorem rounded_add_ceil_le (I x C : Nat) (hI : 0 < I) :
    (x + C) - (x + C) % I ≤ (x - x % I) + I * ((C + I - 1) / I) := by
  rw [← Nat.mul_div_self_eq_mod_sub_self, ← Nat.mul_div_self_eq_mod_sub_self, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (floor_add_ceil_le x C I hI)

/-- Round down a sum by allowing for the added remainder before rounding the base down. -/
theorem rounded_add_floor_le (I x y : Nat) (hI : 0 < I) :
    (x + y) - (x + y) % I ≤ (x + I - 1) - (x + I - 1) % I + I * (y / I) := by
  have h := rounded_add_ceil_le I y x hI
  rw [Nat.add_comm y x, ← Nat.mul_div_self_eq_mod_sub_self (x := y),
    Nat.mul_div_self_eq_mod_sub_self (x := x + I - 1),
    Nat.add_comm (I * (y / I))] at h
  exact h

/-- Rounding down a number less than one increment above an aligned bound stays below it. -/
theorem floor_le_of_lt {B E I : Nat} (hI : 0 < I) (aligned : E % I = 0)
    (lt : B < E + I) : B - B % I ≤ E := by
  obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero aligned
  rw [← Nat.mul_div_self_eq_mod_sub_self]
  apply Nat.mul_le_mul_left
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hI).mpr (by
    simpa [Nat.succ_mul, Nat.mul_comm u I] using lt))

/-- A mask of `m` bits above bit `k` keeps `x` of `2 ^ k * x + y`, if `x < 2 ^ m`, `y < 2 ^ k`. -/
theorem and_mask_mul {x y k m : Nat} (hx : x < 2 ^ m) (hy : y < 2 ^ k) :
    (2 ^ k * x + y) &&& 2 ^ k * (2 ^ m - 1) = 2 ^ k * x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < k
  · simp [hj, show ¬k ≤ j by omega]
  · by_cases hm : j - k < m
    · simp [hj, hm, show k ≤ j by omega]
    · -- Above the mask, the bits of `x` are zero.
      have hz : x.testBit (j - k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj, hm, hz]

/-- A mask of `m` bits above bit `k` keeps `m` bits of a number shifted up by `k` bits. -/
theorem two_pow_mul_and_mask (x k m : Nat) :
    2 ^ k * x &&& 2 ^ k * (2 ^ m - 1) = 2 ^ k * (x % 2 ^ m) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hj : k ≤ j
  · by_cases hm : j - k < m <;> simp [hj, hm]
  · simp [hj]

/-- Let `n` be below `2 ^ (top + 1)`.

It states when bit `top` is set and `n - 2 ^ top` has highest bit `p`.

That is when `p` is below `top` and, from `p` to `top`, the only set bits are `p` and `top`. -/
theorem testBit_and_log2_sub_two_pow_eq_iff {n top p : Nat} (hn : n < 2 ^ (top + 1)) :
    (n.testBit top ∧ n - 2 ^ top ≠ 0 ∧ (n - 2 ^ top).log2 = p) ↔
      p < top ∧ ∀ k, p ≤ k → k ≤ top → (n.testBit k ↔ k = p ∨ k = top) := by
  -- Below a set bit `top`, the rest `n - 2 ^ top` holds the bits of `n` under `top`.
  have hbits : n.testBit top →
      ∀ k, (n - 2 ^ top).testBit k = (decide (k < top) && n.testBit k) := by
    intro htop k
    have hge := Nat.ge_two_pow_of_testBit htop
    have hlt : n - 2 ^ top < 2 ^ top := by rw [Nat.pow_succ] at hn; omega
    rw [← Nat.testBit_mod_two_pow, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  constructor
  · rintro ⟨htop, hr, rfl⟩
    have hlt : n - 2 ^ top < 2 ^ top := by
      have := Nat.ge_two_pow_of_testBit htop; rw [Nat.pow_succ] at hn; omega
    refine ⟨(Nat.log2_lt hr).2 hlt, fun k hpk hktop => ?_⟩
    rcases Nat.lt_or_ge k top with hk | hk
    · have hb := hbits htop k
      simp only [hk, decide_true, Bool.true_and] at hb
      rw [← hb]
      rcases Nat.lt_or_ge (n - 2 ^ top).log2 k with hpk' | hpk'
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
          (Nat.pow_le_pow_right (by decide) hpk'))]
        simp only [Bool.false_eq_true, false_iff]
        omega
      · have : k = (n - 2 ^ top).log2 := by omega
        subst this
        simp [Nat.testBit_log2 hr]
    · have : k = top := by omega
      subst this
      simp [htop]
  · rintro ⟨hptop, hk⟩
    have htop : n.testBit top := (hk top (by omega) (Nat.le_refl _)).2 (Or.inr rfl)
    have hp : (n - 2 ^ top).testBit p := by
      rw [hbits htop]; simp [hptop, (hk p (Nat.le_refl _) (Nat.le_of_lt hptop)).2 (Or.inl rfl)]
    have hr : n - 2 ^ top ≠ 0 := fun h => by
      rw [h, Nat.zero_testBit] at hp
      exact absurd hp (by decide)
    refine ⟨htop, hr, Nat.le_antisymm ?_ ((Nat.le_log2 hr).2 (Nat.ge_two_pow_of_testBit hp))⟩
    rw [← Nat.lt_succ_iff, Nat.log2_lt hr]
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [hbits htop]
    rcases Nat.lt_or_ge i top with hitop | hitop
    · have := hk i (by omega) (Nat.le_of_lt hitop)
      simp only [hitop, decide_true, Bool.true_and]
      apply Bool.eq_false_iff.2
      intro h
      rcases this.1 h with h | h <;> omega
    · simp [Nat.not_lt.2 hitop]

/-! ## The `log2` of a number -/

/-- The `log2` of `2^e + i` is `e`, for `i < 2^e`. -/
theorem log2_two_pow_add {e i : Nat} (lt : i < 2 ^ e) : Nat.log2 (2 ^ e + i) = e :=
  (Nat.log2_eq_iff (by have := Nat.two_pow_pos e; omega)).mpr
    ⟨by omega, by rw [Nat.pow_succ]; omega⟩

/-- A number from two on has a positive `log2`. -/
theorem log2_pos {gindex : Nat} (named : 2 ≤ gindex) : 0 < Nat.log2 gindex :=
  (Nat.le_log2 (by omega)).2 named

/-- A positive number is its leading power of two plus its remainder modulo that power. -/
theorem two_pow_log2_add_mod {gindex : Nat} (named : 1 ≤ gindex) :
    2 ^ Nat.log2 gindex + gindex % 2 ^ Nat.log2 gindex = gindex := by
  have lower : 2 ^ Nat.log2 gindex ≤ gindex := Nat.log2_self_le (by omega)
  have upper : gindex < 2 ^ (Nat.log2 gindex + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at upper
  rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Halving a number from two on lowers its `log2` by one. -/
theorem log2_half (index : Nat) (two : 2 ≤ index) : Nat.log2 (index / 2) + 1 = Nat.log2 index := by
  rw [Nat.log2_def index]
  -- The definition takes one halving step whenever the index is at least two.
  simp [two]

/-- Zero and one have a `log2` of zero. -/
theorem log2_small (index : Nat) (small : index ≤ 1) : Nat.log2 index = 0 := by
  rw [Nat.log2_def index]
  -- The definition stops at once below two.
  simp [show ¬ 2 ≤ index by omega]

/-- A number of at least `10^e` has a binary logarithm of at least `e`.

The reason is that `10^e` is at least `2^e`. -/
theorem le_log2_of_ten_pow_le {n e : Nat} (le : 10 ^ e ≤ n) : e ≤ n.log2 :=
  (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) le))).2 <|
    Nat.le_trans (Nat.pow_le_pow_left (by decide) e) le

/-- The quotient rounded up is at most `c` exactly when `c` blocks of `b` cover `a`. -/
theorem _root_.Nat.ceilDiv_le_iff {a : Nat} {b : Nat} (pos : 0 < b) {c : Nat} :
    a.ceilDiv b ≤ c ↔ a ≤ b * c := by
  unfold Nat.ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred pos]
  omega

/-- The blocks of the quotient rounded up cover the number. -/
theorem _root_.Nat.le_mul_ceilDiv (a : Nat) {b : Nat} (pos : 0 < b) : a ≤ b * a.ceilDiv b :=
  (Nat.ceilDiv_le_iff pos).mp (Nat.le_refl _)

/-- More to cover needs no fewer blocks. -/
theorem _root_.Nat.ceilDiv_mono {a a' : Nat} {b : Nat} (le : a ≤ a') :
    a.ceilDiv b ≤ a'.ceilDiv b :=
  Nat.div_le_div_right (by omega)

end EthLib.Base
