module

public import EthLib.Cryptography.Word64
public import EthLib.Cryptography.Montgomery
import all EthLib.Cryptography.Montgomery
public import EthLib.Cryptography.Montgomery.Fin
import all EthLib.Cryptography.Montgomery.Fin
public import EthLib.Cryptography.Proofs.Montgomery.Core
public import EthLib.Cryptography.Proofs.Montgomery.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Proofs: integers of four 64-bit words

Four words determine their integer, and their integer determines them.

The generic Montgomery field on eight 32-bit limbs stores the same four words.

A modulus built from the operations on four words runs that field, so its laws hold for them.

A field that gives the laws of its sum, difference and product gets the other laws from here.
-/

@[expose] public section

namespace EthLib.Cryptography.Word64

open EthLib.Cryptography.Montgomery (Limbs)

/-- The integer of four words, as nested products by `2^64`. -/
private theorem Raw.val_nested (k : Raw) :
    k.val = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * k.w3.toNat + k.w2.toNat) + k.w1.toNat) + k.w0.toNat := by
  simp only [Raw.val, Raw.words, lowValue, wordRadix]
  ring

/-- Distinct words have distinct values. -/
theorem Raw.val_injective : Function.Injective Raw.val := by
  intro x y h
  have hx0 := x.w0.toNat_lt
  have hx1 := x.w1.toNat_lt
  have hx2 := x.w2.toNat_lt
  have hx3 := x.w3.toNat_lt
  have hy0 := y.w0.toNat_lt
  have hy1 := y.w1.toNat_lt
  have hy2 := y.w2.toNat_lt
  have hy3 := y.w3.toNat_lt
  rw [Raw.val_nested, Raw.val_nested] at h
  have e0 : x.w0.toNat = y.w0.toNat := by omega
  have e1 : x.w1.toNat = y.w1.toNat := by omega
  have e2 : x.w2.toNat = y.w2.toNat := by omega
  have e3 : x.w3.toNat = y.w3.toNat := by omega
  cases x
  cases y
  simp only [Raw.mk.injEq]
  exact ⟨UInt64.toNat_inj.mp e0, UInt64.toNat_inj.mp e1, UInt64.toNat_inj.mp e2,
    UInt64.toNat_inj.mp e3⟩

/-! ## Four words and eight limbs

Eight limbs of 32 bits are stored as the four words, so the two forms convert with no work.
-/

/-- The four words of eight limbs, with a zero carry word. -/
def wide (a : Cryptography.Montgomery.Limbs.T 8) : Acc4 := Raw.words a

/-- The eight limbs of the four low words. -/
def narrow (p : Acc4) : Cryptography.Montgomery.Limbs.T 8 := Raw.fromWords p

/-- Four words of eight limbs have the value of the limbs. -/
theorem value_wide (a : Cryptography.Montgomery.Limbs.T 8) :
    value (wide a) = Limbs.val (n := 8) a := by
  rw [Cryptography.Montgomery.Limbs.val_raw, Raw.val_eq]
  rfl

/-- Eight limbs of four words, with no carry, have the value of the words. -/
theorem val_narrow (w : Acc4) (h : w.top = 0) :
    Limbs.val (n := 8) (narrow w) = value w := by
  rw [Cryptography.Montgomery.Limbs.val_raw]
  exact Raw.fromWords_val w h

/-- The limbs of four words, back as words, are the words. -/
theorem wide_narrow (w : Acc4) (h : w.top = 0) : wide (narrow w) = w := by
  cases w
  cases h
  rfl

/-! ## Montgomery fields on four words

A field on four words proves the laws of its own sum, difference and product.

The other laws follow from them once, through the generic field on eight limbs.
-/

namespace Montgomery

open EthLib.Cryptography.Montgomery (Limbs)

/-- The laws of a Montgomery field on four words, mod `p`.

Each field proves the laws of its own sum, difference and product. -/
class Laws (p : Nat) [Constants p] [Add (Montgomery p)] [Sub (Montgomery p)]
    [Mul (Montgomery p)] where
  /-- A sum holds the sum mod `p`. -/
  add_val : ∀ a b : Montgomery p, (a + b).raw.val = (a.raw.val + b.raw.val) % p
  /-- A difference holds the difference mod `p`. -/
  sub_val : ∀ a b : Montgomery p, (a - b).raw.val = (a.raw.val + p - b.raw.val) % p
  /-- A product holds the product divided by `R = 2^256`, mod `p`. -/
  mul_val : ∀ a b : Montgomery p, 2^256 * (a * b).raw.val % p = a.raw.val * b.raw.val % p

/-- Two residues with the same integer are equal. -/
theorem element_ext {p : Nat} {a b : Montgomery p} (h : a.raw.val = b.raw.val) : a = b := by
  have hr := Raw.val_injective h
  cases a
  cases b
  cases hr
  rfl

/-- Two elements of the shared field with the same limb value are equal. -/
theorem mont_ext {M : Cryptography.Montgomery.Modulus 8} {a b : Cryptography.Montgomery M}
    (h : Limbs.val (n := 8) a.limbs = Limbs.val (n := 8) b.limbs) : a = b := by
  have h := Limbs.val_injective (n := 8) h
  cases a
  cases b
  cases h
  rfl

variable {p : Nat} [Constants p] [Add (Montgomery p)] [Sub (Montgomery p)] [Mul (Montgomery p)]
  [Laws p]

/-- The modulus is odd: for an even one, `R` times the product of `1` by `1` would be even. -/
theorem modulus_odd : p % 2 = 1 := by
  have hp := (Constants.bounds (p := p)).1
  have h := Laws.mul_val (rawOne : Montgomery p) rawOne
  have h1 : (rawOne : Montgomery p).raw.val = 1 :=
    show Raw.val { w0 := 1, w1 := 0, w2 := 0, w3 := 0 } = 1 by decide
  rw [h1, Nat.one_mul, Nat.mod_eq_of_lt hp] at h
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
  · have h2 := congrArg (· % 2) h
    simp only [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h0)] at h2
    omega
  · exact h0

/-- The integer of the limbs `a`, mod `p`, read into four words. -/
def readLimbs (a : Limbs.T 8) : Montgomery p := readRaw (Fin.ofNat p (Limbs.val (n := 8) a))

omit [Add (Montgomery p)] [Sub (Montgomery p)] [Mul (Montgomery p)] [Laws p] in
/-- The limbs read into four words hold their integer mod `p`. -/
theorem readLimbs_val (a : Limbs.T 8) : (readLimbs (p := p) a).raw.val = Limbs.val (n := 8) a % p :=
  (rawOfNat_val _ (Nat.lt_trans (Fin.ofNat p _).isLt (Constants.bounds (p := p)).2)).trans
    (Fin.val_ofNat _ _)

/-- The field on four words, as a modulus of the generic Montgomery arithmetic on eight limbs.

Its product, sum and difference run on the four words, after reducing each input mod `p`. -/
def sharedModulus (p : Nat) [Constants p] [Add (Montgomery p)] [Sub (Montgomery p)]
    [Mul (Montgomery p)] [Laws p] : Cryptography.Montgomery.Modulus 8 where
  p := p
  pLimbs := rawOfNat p
  r1 := Constants.one (p := p)
  r2 := Constants.square (p := p)
  pLimbs_spec := by
    rw [Cryptography.Montgomery.Limbs.val_raw, rawOfNat_val _ (Constants.bounds (p := p)).2]
  odd := modulus_odd
  r1_spec := by rw [Cryptography.Montgomery.Limbs.val_raw, Constants.one_val]
  r2_spec := by rw [Cryptography.Montgomery.Limbs.val_raw, Constants.square_val]
  mul a b := (readLimbs (p := p) a * readLimbs b).raw
  mul_lt {a} b _ := by
    rw [Cryptography.Montgomery.Limbs.val_raw]
    exact (readLimbs (p := p) a * readLimbs b).lt
  mul_val b ha := by
    rw [Cryptography.Montgomery.Limbs.val_raw, show 32 * 8 = 256 from rfl, Laws.mul_val,
      readLimbs_val, readLimbs_val, Nat.mod_eq_of_lt ha, Nat.mul_mod_mod]
  add a b := (readLimbs (p := p) a + readLimbs b).raw
  add_val ha hb := by
    rw [Cryptography.Montgomery.Limbs.val_raw, Laws.add_val, readLimbs_val, readLimbs_val,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  sub a b := (readLimbs (p := p) a - readLimbs b).raw
  sub_val ha hb := by
    rw [Cryptography.Montgomery.Limbs.val_raw, Laws.sub_val, readLimbs_val, readLimbs_val,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The shared modulus is `p`. -/
theorem sharedModulus_p : (sharedModulus p).p = p := rfl

/-- The generic Montgomery field on eight limbs, run by the operations on four words. -/
abbrev Shared (p : Nat) [Constants p] [Add (Montgomery p)] [Sub (Montgomery p)]
    [Mul (Montgomery p)] [Laws p] := Cryptography.Montgomery (sharedModulus p)

/-- Two integers below `p` with the same product by `R = 2^256` mod `p` are equal. -/
theorem eq_of_radix_mul_mod {x y : Nat} (hx : x < p) (hy : y < p)
    (he : 2^256 * x % p = 2^256 * y % p) : x = y := by
  have hc : Nat.Coprime (2^256) p :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr modulus_odd))
  have h := Nat.ModEq.cancel_left_of_coprime (c := 2^256) (by
    rw [Nat.gcd_comm]
    exact hc) he
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

/-- The same Montgomery residue on the eight limbs of the shared field. -/
def toMont (a : Montgomery p) : Shared p :=
  ⟨narrow a.raw.words, by rw [val_narrow _ rfl, ← a.raw.val_eq, sharedModulus_p]; exact a.lt⟩

/-- The limbs of a residue hold its integer. -/
theorem toMont_val (a : Montgomery p) : Limbs.val (n := 8) (toMont a).limbs = a.raw.val :=
  (val_narrow _ rfl).trans a.raw.val_eq.symm

/-- Distinct residues stay distinct on the shared limbs. -/
theorem toMont_injective : Function.Injective (toMont (p := p)) := fun a b h =>
  element_ext ((toMont_val a).symm.trans ((congrArg (fun z : Shared p =>
    Limbs.val (n := 8) z.limbs) h).trans (toMont_val b)))

/-- Zero has the same residue in either representation. -/
theorem toMont_zero : toMont (0 : Montgomery p) = 0 := by
  apply mont_ext
  rw [toMont_val, show (0 : Shared p) = Cryptography.Montgomery.zero from rfl]
  unfold Cryptography.Montgomery.zero
  rw [Limbs.val_pack Cryptography.Montgomery.zero_spec.1, Cryptography.Montgomery.zero_spec.2]
  rfl

/-- One has the same residue in either representation. -/
theorem toMont_one : toMont (1 : Montgomery p) = 1 := by
  apply mont_ext
  rw [toMont_val]
  change (Constants.one (p := p)).val = Limbs.val (sharedModulus p).r1
  rw [Constants.one_val, (sharedModulus p).r1_spec, sharedModulus_p]

/-- Addition gives the same Montgomery residue in either representation. -/
theorem toMont_add (a b : Montgomery p) : toMont (a + b) = toMont a + toMont b := by
  apply mont_ext
  let x := toMont a
  let y := toMont b
  change Limbs.val (n := 8) (toMont (a + b)).limbs =
    Limbs.val (n := 8) ((sharedModulus p).add x.limbs y.limbs)
  rw [toMont_val, Laws.add_val, (sharedModulus p).add_val x.lt y.lt,
    toMont_val, toMont_val, sharedModulus_p]

/-- Subtraction gives the same Montgomery residue in either representation. -/
theorem toMont_sub (a b : Montgomery p) : toMont (a - b) = toMont a - toMont b := by
  apply mont_ext
  let x := toMont a
  let y := toMont b
  change Limbs.val (n := 8) (toMont (a - b)).limbs =
    Limbs.val (n := 8) ((sharedModulus p).sub x.limbs y.limbs)
  rw [(sharedModulus p).sub_val x.lt y.lt, toMont_val,
    Laws.sub_val, toMont_val, toMont_val, sharedModulus_p]

/-- Multiplication gives the same Montgomery residue in either representation. -/
theorem toMont_mul (a b : Montgomery p) : toMont (a * b) = toMont a * toMont b := by
  let M := sharedModulus p
  let x := toMont a
  let y := toMont b
  have hspec := M.mul_val y.limbs x.lt
  change _ = x * y
  apply mont_ext
  have aeq := toMont_val a
  have beq := toMont_val b
  have hm := Laws.mul_val a b
  have hc := toMont_val (a * b)
  have hp : M.p = p := sharedModulus_p
  change (2^256 * Limbs.val (n := 8) (x * y).limbs) % M.p =
    (Limbs.val (n := 8) x.limbs * Limbs.val (n := 8) y.limbs) % M.p at hspec
  rw [aeq, beq, hp] at hspec
  have hxy := (x * y).lt
  rw [hp] at hxy
  have hab := (toMont (a * b)).lt
  rw [hp] at hab
  exact eq_of_radix_mul_mod hab hxy
    ((congrArg (fun v => (2^256 * v) % p) hc).trans (hm.trans hspec.symm))

/-- The integer of an element of `Fin p` has the same limbs in either representation. -/
theorem toMont_readRaw (a : Fin p) :
    (toMont (readRaw a)).limbs = Limbs.ofNat a.val := by
  apply Limbs.val_injective
  rw [toMont_val, Limbs.val_ofNat]
  change (rawOfNat a.val).val = a.val % 2^256
  have h : a.val < 2^256 := Nat.lt_trans a.isLt (Constants.bounds (p := p)).2
  rw [rawOfNat_val _ h, Nat.mod_eq_of_lt h]

/-- Both field implementations encode a canonical integer the same way. -/
theorem toMont_ofFin (a : Fin p) :
    toMont (ofFin a) = Cryptography.Montgomery.ofFin (a.cast sharedModulus_p.symm) := by
  let M := sharedModulus p
  have h : toMont (montgomerySquare : Montgomery p) = ⟨M.r2, M.r2_lt⟩ := by
    apply mont_ext
    rw [toMont_val]
    change (Constants.square (p := p)).val = Limbs.val M.r2
    rw [Constants.square_val, M.r2_spec, sharedModulus_p]
  simp only [ofFin, toMont_mul, h]
  change Cryptography.Montgomery.mulLimbs M M.r2 M.r2_lt (toMont (readRaw a)).limbs =
      Cryptography.Montgomery.mulLimbs M M.r2 M.r2_lt (Limbs.ofNat (a.val % M.p))
  rw [sharedModulus_p, Nat.mod_eq_of_lt a.isLt, toMont_readRaw]

/-- Leaving either Montgomery representation gives the same integer. -/
theorem toFin_val_eq (a : Montgomery p) :
    (toFin a).val = (Cryptography.Montgomery.toFin (toMont a)).val := by
  unfold toFin Cryptography.Montgomery.toFin
  dsimp only
  rw [rawToNat_eq, ← toMont_val, toMont_mul, Cryptography.Montgomery.toNat_eq_val]
  have h : (toMont (rawOne : Montgomery p)).limbs = Limbs.ofNat (n := 8) 1 := by
    apply Limbs.val_injective
    rw [toMont_val, Limbs.val_ofNat]
    rfl
  exact congrArg (fun limbs => Limbs.val (Cryptography.Montgomery.mulLimbs (sharedModulus p)
    (toMont a).limbs (toMont a).lt limbs).limbs) h

/-! ### The field read back -/

/-- Zero reads back as zero. -/
theorem toFin_zero : toFin (0 : Montgomery p) = 0 := by
  apply Fin.ext
  rw [toFin_val_eq, toMont_zero, Cryptography.Montgomery.toFin_zero]
  rfl

/-- One reads back as one. -/
theorem toFin_one : toFin (1 : Montgomery p) = 1 := by
  apply Fin.ext
  rw [toFin_val_eq, toMont_one, Cryptography.Montgomery.toFin_one, Fin.val_one', Fin.val_one',
    sharedModulus_p]

/-- A sum reads back as the sum. -/
theorem toFin_add (a b : Montgomery p) : toFin (a + b) = toFin a + toFin b := by
  apply Fin.ext
  rw [Fin.val_add, toFin_val_eq, toFin_val_eq, toFin_val_eq, toMont_add,
    Cryptography.Montgomery.toFin_add, Fin.val_add]
  exact congrArg _ sharedModulus_p

/-- A difference reads back as the difference. -/
theorem toFin_sub (a b : Montgomery p) : toFin (a - b) = toFin a - toFin b := by
  apply Fin.ext
  rw [Fin.sub_def, toFin_val_eq, toFin_val_eq, toFin_val_eq, toMont_sub,
    Cryptography.Montgomery.toFin_sub, Fin.sub_def]
  simp only [sharedModulus_p]

/-- A product reads back as the product. -/
theorem toFin_mul (a b : Montgomery p) : toFin (a * b) = toFin a * toFin b := by
  apply Fin.ext
  rw [Fin.val_mul, toFin_val_eq, toFin_val_eq, toFin_val_eq, toMont_mul,
    Cryptography.Montgomery.toFin_mul, Fin.val_mul]
  exact congrArg _ sharedModulus_p

/-- Distinct elements read back as distinct elements. -/
theorem toFin_injective : Function.Injective (toFin (p := p)) := by
  intro a b h
  have h := congrArg Fin.val h
  rw [toFin_val_eq, toFin_val_eq] at h
  exact toMont_injective (Cryptography.Montgomery.toFin_injective (Fin.ext h))

/-- Entering the Montgomery form and reading back gives the element itself. -/
theorem toFin_ofFin (a : Fin p) : toFin (ofFin a) = a := by
  apply Fin.ext
  rw [toFin_val_eq, toMont_ofFin, Cryptography.Montgomery.toFin_ofFin]
  rfl

/-- Reading back and entering the Montgomery form again gives the same element. -/
theorem ofFin_toFin (a : Montgomery p) : ofFin (toFin a) = a :=
  toFin_injective (toFin_ofFin _)

end Montgomery

end EthLib.Cryptography.Word64
