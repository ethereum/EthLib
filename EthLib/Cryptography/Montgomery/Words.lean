module

/-!
# Montgomery arithmetic: words of 32 bits

Numbers are written in words of 32 bits, and each word is held in 64 bits.

The borrow of one word builds the comparison of several.

A class gives the words of each limb count, unrolled at compile time.
-/

@[expose] public section

namespace EthLib.Cryptography.Montgomery

/-! ## Words of 32 bits -/

/-- The low 32 bits of `x - y - b`, and the borrow out of them. -/
@[inline] def sbb (x y b : UInt64) : UInt64 × UInt64 :=
  let d := x - y - b
  (d &&& 0xFFFFFFFF, d >>> 63)

/-- The two words of `sbb` write `x - y - b`, with the borrow as a multiple of `2 ^ 32`. -/
theorem Internal.sbb_spec {x y b : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hb : b.toNat ≤ 1) :
    (sbb x y b).1.toNat + y.toNat + b.toNat = x.toNat + 2 ^ 32 * (sbb x y b).2.toNat ∧
    (sbb x y b).1.toNat < 2 ^ 32 ∧ (sbb x y b).2.toNat ≤ 1 := by
  have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  simp only [sbb, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_sub, hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp
  omega

-- The lemmas of the internal namespace serve the Montgomery modules and their proofs alone.
open Internal

/-! ## Numbers written in words -/

/-- The integer that the words `f k` to `f (k + n - 1)` write in base `2 ^ 32`, the lowest first. -/
def num : (n : Nat) → (f : Nat → UInt64) → (k : Nat) → Nat
  | 0, _, _ => 0
  | n + 1, f, k => (f k).toNat + 2 ^ 32 * num n f (k + 1)

/-- The words `f k` to `f (k + n - 1)` are below `2 ^ 32`. -/
def Fits : (n : Nat) → (f : Nat → UInt64) → (k : Nat) → Prop
  | 0, _, _ => True
  | n + 1, f, k => (f k).toNat < 2 ^ 32 ∧ Fits n f (k + 1)

/-- The word `h`, then the words of `w`. -/
@[inline] def cons (h : UInt64) (w : Nat → UInt64) (k : Nat) : UInt64 :=
  if k = 0 then h else w (k - 1)

/-- The lowest word, then the others above it. -/
theorem Internal.num_succ (n : Nat) (f : Nat → UInt64) (k : Nat) :
    num (n + 1) f k = (f k).toNat + 2 ^ 32 * num n f (k + 1) := rfl

/-- `n + 1` words fit when the lowest one and the others fit. -/
theorem Internal.fits_succ {n : Nat} {f : Nat → UInt64} {k : Nat} :
    Fits (n + 1) f k ↔ (f k).toNat < 2 ^ 32 ∧ Fits n f (k + 1) := Iff.rfl

/-- Words that agree write the same integer. -/
theorem Internal.num_congr {n : Nat} {f g : Nat → UInt64} {j k : Nat}
    (h : ∀ i < n, f (j + i) = g (k + i)) : num n f j = num n g k := by
  induction n generalizing j k with
  | zero => rfl
  | succ n ih =>
    rw [num_succ, num_succ, show f j = g k from h 0 (by omega)]
    rw [@ih (j + 1) (k + 1) fun i hi => by
      rw [Nat.add_right_comm j 1 i, Nat.add_right_comm k 1 i]
      exact h (i + 1) (by omega)]

/-- Words that agree fit together. -/
theorem Internal.fits_congr {n : Nat} {f g : Nat → UInt64} {j k : Nat}
    (h : ∀ i < n, f (j + i) = g (k + i)) : Fits n f j ↔ Fits n g k := by
  induction n generalizing j k with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [fits_succ, fits_succ, show f j = g k from h 0 (by omega)]
    rw [@ih (j + 1) (k + 1) fun i hi => by
      rw [Nat.add_right_comm j 1 i, Nat.add_right_comm k 1 i]
      exact h (i + 1) (by omega)]

/-- The words fit when each one is below `2 ^ 32`. -/
theorem Internal.fits_of_lt {n : Nat} {f : Nat → UInt64} {k : Nat}
    (h : ∀ i < n, (f (k + i)).toNat < 2 ^ 32) : Fits n f k := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    refine ⟨h 0 (by omega), ih fun i hi => ?_⟩
    rw [Nat.add_right_comm]
    exact h (i + 1) (by omega)

/-- After its first word, a word followed by `w` reads as `w`. -/
theorem Internal.num_cons {n : Nat} (h : UInt64) (w : Nat → UInt64) (k : Nat) :
    num n (cons h w) (k + 1) = num n w k :=
  num_congr fun i _ => by
    simp only [cons, Nat.add_right_comm k 1 i, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]

/-- After its first word, a word followed by `w` fits as `w`. -/
theorem Internal.fits_cons {n : Nat} (h : UInt64) (w : Nat → UInt64) (k : Nat) :
    Fits n (cons h w) (k + 1) ↔ Fits n w k :=
  fits_congr fun i _ => by
    simp only [cons, Nat.add_right_comm k 1 i, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]

/-- The integer of a word `h` followed by words `w`. -/
theorem Internal.num_cons_zero {n : Nat} (h : UInt64) (w : Nat → UInt64) :
    num (n + 1) (cons h w) 0 = h.toNat + 2 ^ 32 * num n w 0 := by
  rw [num_succ, num_cons]
  rfl

/-- A word followed by `w` fits when the word and `w` fit. -/
theorem Internal.fits_cons_zero {n : Nat} {h : UInt64} {w : Nat → UInt64} :
    Fits (n + 1) (cons h w) 0 ↔ h.toNat < 2 ^ 32 ∧ Fits n w 0 := by
  rw [fits_succ, fits_cons]
  rfl

/-- `2 ^ (32 (n + 1))` is `2 ^ 32` times `2 ^ (32 n)`. -/
theorem Internal.radix_succ (n : Nat) : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

/-- Words that fit write an integer below `2 ^ (32 n)`. -/
theorem Internal.num_lt {n : Nat} {f : Nat → UInt64} {k : Nat} (h : Fits n f k) :
    num n f k < 2 ^ (32 * n) := by
  induction n generalizing k with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih h.2
    rw [num_succ, radix_succ]
    have := h.1
    omega

/-- Fitting words with the same integer are the same words. -/
theorem Internal.eq_of_num_eq {n : Nat} {f g : Nat → UInt64} {k : Nat} (hf : Fits n f k)
    (hg : Fits n g k) (h : num n f k = num n g k) : ∀ i < n, f (k + i) = g (k + i) := by
  induction n generalizing k with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [num_succ, num_succ] at h
    have := hf.1
    have := hg.1
    have h0 : (f k).toNat = (g k).toNat := by omega
    have h1 : num n f (k + 1) = num n g (k + 1) := by omega
    intro i hi
    rcases i with _ | i
    · exact UInt64.toNat_inj.mp h0
    · have e := ih hf.2 hg.2 h1 i (by omega)
      rwa [Nat.add_right_comm k 1 i, Nat.add_assoc] at e

/-- The top word of `n + 1` words weighs `2 ^ (32 n)`. -/
theorem Internal.num_snoc (n : Nat) (f : Nat → UInt64) (k : Nat) :
    num (n + 1) f k = num n f k + 2 ^ (32 * n) * (f (k + n)).toNat := by
  induction n generalizing k with
  | zero => simp [num]
  | succ n ih =>
    rw [num_succ, ih, num_succ, radix_succ, Nat.add_right_comm k 1 n, Nat.mul_add,
      Nat.mul_assoc, show f (k + (n + 1)) = f (k + n + 1) from rfl]
    omega

/-! ## Unrolled words

The code is written once for every limb count.
-/

/-- Words of `n` limbs, each held in 64 bits, with their load and their difference.

The instances for `0` and `n + 1` limbs build them, so a fixed count unrolls at compile time.

Each operation carries the equation of its value, proved once from the instance below it. -/
class Words (n : Nat) where
  /-- The words. -/
  W : Type
  /-- The word at an index, and `0` past the last. -/
  word : (t : W) → (i : Nat) → UInt64
  /-- The words of `0`. -/
  zero : W
  -- Each operation reads its inputs through a function of the limb index.
  --
  -- So a modulus given by a match on the index folds to immediate constants.
  /-- The words `a k` to `a (k + n - 1)`. -/
  load : (a : Nat → UInt64) → (k : Nat) → W
  /-- `t - p - br`, for the words `p` from `k`: the low words and the borrow out. -/
  subb : (t : W) → (p : Nat → UInt64) → (br : UInt64) → (k : Nat) → W × UInt64
  /-- The words of zero are `0`. -/
  word_zero : ∀ i, word zero i = 0
  /-- The loaded words are the words read. -/
  word_load : ∀ a k i, i < n → word (load a k) i = a (k + i)
  /-- The difference writes `t - p - br`, with the borrow on top. -/
  subb_spec : ∀ t p br k, Fits n (word t) 0 → Fits n p k → br.toNat ≤ 1 →
    Fits n (word (subb t p br k).1) 0 ∧ (subb t p br k).2.toNat ≤ 1 ∧
      num n (word (subb t p br k).1) 0 + num n p k + br.toNat =
        num n (word t) 0 + 2 ^ (32 * n) * (subb t p br k).2.toNat
  /-- Words with the same words at each index below `n` are equal. -/
  ext : ∀ s t, (∀ i < n, word s i = word t i) → s = t

/-- No words. -/
instance : Words 0 where
  W := Unit
  word _ _ := 0
  zero := ()
  load _ _ := ()
  subb _ _ br _ := ((), br)
  word_zero _ := rfl
  word_load _ _ _ h := absurd h (Nat.not_lt_zero _)
  subb_spec _ _ _ _ _ _ hb := ⟨trivial, hb, by simp [num]⟩
  ext _ _ _ := rfl

section Succ

variable {n : Nat} [inst : Words n]

/-- The words of `n + 1` limbs: the low word, then the others. -/
@[inline] def wordS (t : UInt64 × inst.W) : Nat → UInt64 :=
  cons t.1 (Words.word t.2)

/-- `t - p - br` on `n + 1` words: the low word, then the others and the borrow. -/
@[inline] def subbS (t : UInt64 × inst.W) (p : Nat → UInt64) (br : UInt64) (k : Nat) :
    (UInt64 × inst.W) × UInt64 :=
  let d := sbb t.1 (p k) br
  let r := Words.subb t.2 p d.2 (k + 1)
  ((d.1, r.1), r.2)

/-- The words of a pair fit when its low word and the rest fit. -/
private theorem fits_wordS {t : UInt64 × inst.W} :
    Fits (n + 1) (wordS t) 0 ↔ t.1.toNat < 2 ^ 32 ∧ Fits n (Words.word t.2) 0 :=
  fits_cons_zero

/-- The integer of a pair is its low word plus `2 ^ 32` times the rest. -/
private theorem num_wordS (t : UInt64 × inst.W) :
    num (n + 1) (wordS t) 0 = t.1.toNat + 2 ^ 32 * num n (Words.word t.2) 0 :=
  num_cons_zero _ _

/-- The words of `t - p - br` write the difference, with the borrow on top. -/
theorem Internal.subbS_spec (t : UInt64 × inst.W) (p : Nat → UInt64) (br : UInt64) (k : Nat)
    (ht : Fits (n + 1) (wordS t) 0) (hp : Fits (n + 1) p k) (hb : br.toNat ≤ 1) :
    Fits (n + 1) (wordS (subbS t p br k).1) 0 ∧ (subbS t p br k).2.toNat ≤ 1 ∧
      num (n + 1) (wordS (subbS t p br k).1) 0 + num (n + 1) p k + br.toNat =
        num (n + 1) (wordS t) 0 + 2 ^ (32 * (n + 1)) * (subbS t p br k).2.toNat := by
  rw [fits_wordS] at ht
  obtain ⟨ed, ld, bd⟩ := sbb_spec ht.1 hp.1 hb
  obtain ⟨fr, br', er⟩ := Words.subb_spec t.2 p (sbb t.1 (p k) br).2 (k + 1) ht.2 hp.2 bd
  refine ⟨fits_wordS.mpr ⟨ld, fr⟩, br', ?_⟩
  dsimp only [subbS]
  rw [num_wordS, num_wordS, num_succ n p k, radix_succ]
  generalize Words.subb t.2 p (sbb t.1 (p k) br).2 (k + 1) = r at *
  generalize sbb t.1 (p k) br = d at *
  generalize 2 ^ (32 * n) = R at *
  simp only [Nat.mul_assoc] at *
  omega

/-- The words of `n + 1` limbs: a low word and the words of `n` limbs. -/
@[inline] instance instWordsSucc : Words (n + 1) where
  -- The words are a pair, which the compiler erases, so each word stays in a register.
  W := UInt64 × inst.W
  word := wordS
  zero := (0, Words.zero)
  load a k := (a k, Words.load a (k + 1))
  subb := subbS
  word_zero i := by
    simp only [wordS, cons]
    split
    · rfl
    · exact Words.word_zero _
  word_load a k i hi := by
    simp only [wordS, cons]
    split
    · rename_i h
      subst h
      rfl
    · rw [Words.word_load _ _ _ (by omega)]
      congr 1
      omega
  subb_spec := subbS_spec
  ext s t h := by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [wordS, cons, ↓reduceIte] at h0
    refine Prod.ext h0 (Words.ext _ _ fun i hi => ?_)
    have e := h (i + 1) (by omega)
    simpa only [wordS, cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using e

end Succ

/-- The words of fitting words are below `2 ^ 32`. -/
theorem Internal.lt_of_fits {n : Nat} {f : Nat → UInt64} {k : Nat} (h : Fits n f k) :
    ∀ i < n, (f (k + i)).toNat < 2 ^ 32 := by
  induction n generalizing k with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rcases i with _ | i
    · exact h.1
    · have e := ih h.2 i (by omega)
      rwa [Nat.add_right_comm k 1 i, Nat.add_assoc] at e

section Generic

variable {n : Nat} [Words n]

/-- The words of zero fit and write `0`. -/
theorem zero_spec : Fits n (Words.word (Words.zero : Words.W n)) 0 ∧
    num n (Words.word (Words.zero : Words.W n)) 0 = 0 := by
  have h : ∀ i < n, Words.word (Words.zero : Words.W n) (0 + i) = (fun _ => 0) (0 + i) :=
    fun i _ => Words.word_zero _
  rw [fits_congr (g := fun _ => 0) (k := 0) h, num_congr (g := fun _ => 0) (k := 0) h]
  refine ⟨fits_of_lt fun _ _ => by decide, ?_⟩
  clear h
  have hz (m k : Nat) : num m (fun _ => 0) k = 0 := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih => rw [num_succ, ih]; rfl
  exact hz n 0

/-- Loaded words are the words read. -/
theorem Internal.load_spec (a : Nat → UInt64) (k : Nat) :
    (Fits n (Words.word (Words.load (n := n) a k)) 0 ↔ Fits n a k) ∧
      num n (Words.word (Words.load (n := n) a k)) 0 = num n a k := by
  have h : ∀ i < n, Words.word (Words.load (n := n) a k) (0 + i) = a (k + i) :=
    fun i hi => by rw [Nat.zero_add]; exact Words.word_load _ _ _ hi
  exact ⟨fits_congr h, num_congr h⟩

/-- Whether the integer of the words `t` is below that of the words `p`: `t - p` borrows. -/
@[inline] def ltWords (t : Words.W n) (p : Nat → UInt64) : Bool :=
  (Words.subb t p 0 0).2 != 0

end Generic

end EthLib.Cryptography.Montgomery
