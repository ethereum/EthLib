module

public import EthLib.Cryptography.X25519
public import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: the X25519 clamp and coordinate encoding

It proves which bits the clamp and the coordinate decoding of [RFC 7748 §5][rfc] fix.

It also proves which scalar bits the ladder reads.

It shows that X25519 reads its coordinate only through the decoding.

These are statements about the definitions alone.

The files under `Proofs/X25519/` prove that the ladder computes a scalar multiple on the curve.

[rfc]: https://www.rfc-editor.org/rfc/rfc7748#section-5
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open EthLib.Base

/-! ## The bytes at the two ends

The clamp and the mask change only the first and the last byte, so the proofs split them off.
-/

/-- A number read from `k + 1` bytes is the number of the first `k`, plus the last at `256 ^ k`. -/
private theorem ofLE_ofFn_castSucc : ∀ {k : Nat} (f : Fin (k + 1) → UInt8),
    ByteOrder.ofLE (Vector.ofFn f)
      = ByteOrder.ofLE (Vector.ofFn fun i : Fin k => f i.castSucc)
        + (f (Fin.last k)).toNat * 256 ^ k := by
  intro k
  induction k with
  | zero => intro f; simp [ByteOrder.ofLE_eq_foldr, Vector.toList_ofFn]
  | succ k ih =>
    intro f
    rw [ByteOrder.ofLE_ofFn_succ, ByteOrder.ofLE_ofFn_succ (fun i : Fin (k + 1) => f i.castSucc),
      ih (fun i => f i.succ)]
    simp only [Fin.succ_last, Fin.castSucc_zero, Nat.pow_succ]
    rw [show (fun i : Fin k => f i.castSucc.succ) = fun i => f i.succ.castSucc from rfl]
    simp only [Nat.mul_add, Nat.add_assoc]
    congr 1
    rw [Nat.mul_left_comm, Nat.mul_comm (256 ^ k) 256]

/-- A number read from 32 bytes splits into its first byte, the 30 middle ones and its last. -/
private theorem ofLE_ofFn_32 (f : Fin 32 → UInt8) :
    ByteOrder.ofLE (Vector.ofFn f) = (f 0).toNat
      + 256 * ByteOrder.ofLE (Vector.ofFn fun i : Fin 30 => f i.succ.castSucc)
      + (f 31).toNat * 256 ^ 31 := by
  rw [ofLE_ofFn_castSucc, ByteOrder.ofLE_ofFn_succ]
  rfl

/-- The bytes of a key split in the same way. -/
private theorem ofLE_key (key : Key) :
    ByteOrder.ofLE key = key[0].toNat
      + 256 * ByteOrder.ofLE (Vector.ofFn fun i : Fin 30 => key[i.succ.castSucc])
      + key[31].toNat * 256 ^ 31 := by
  have h := ofLE_ofFn_32 fun i => key[i]
  rwa [show (Vector.ofFn fun i : Fin 32 => key[i]) = key from
    Vector.ext fun i hi => by simp] at h

/-! ## The bits that the clamp and the mask fix -/

/-- Clearing the three low bits of a byte rounds it down to a multiple of eight. -/
private theorem toNat_and_248 (b : UInt8) : (b &&& 248).toNat = b.toNat / 8 * 8 := by
  rw [UInt8.toNat_and, show (248 : UInt8).toNat = (2 ^ 5 - 1) * 2 ^ 3 from rfl,
    show (8 : Nat) = 2 ^ 3 from rfl]
  have hb := b.toNat_lt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · rw [Nat.sub_add_cancel h3]
    by_cases h8 : i - 3 < 5
    · simp [h3, h8]
    · -- A byte has no bit from bit 8 up.
      have : b.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h3, h8, this]
  · simp [h3]

/-- Clearing bit 7 of a byte keeps its remainder by 128. -/
private theorem toNat_and_127 (b : UInt8) : (b &&& 127).toNat = b.toNat % 128 := by
  rw [UInt8.toNat_and, show (127 : UInt8).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Clearing bit 7 of a byte and setting bit 6 gives 64 plus its remainder by 64. -/
private theorem toNat_clamp_high (b : UInt8) :
    ((b &&& 127) ||| 64).toNat = 64 + b.toNat % 64 := by
  rw [UInt8.toNat_or, toNat_and_127, show (64 : UInt8).toNat = 2 ^ 6 from rfl,
    show (128 : Nat) = 2 ^ 7 from rfl, show (64 : Nat) = 2 ^ 6 from rfl, Nat.add_comm,
    ← Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 6))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases h : i = 6
  · subst h; simp
  · by_cases h6 : i < 6
    · simp [h6, show i < 7 by omega]
    · simp [h6, show ¬i < 7 by omega, Ne.symm h]

/-- The clamped bytes, read back, are the key with its low bits and high bits replaced. -/
private theorem clamp_arith {a m c : Nat} (ha : a < 256) (hm : m < 256 ^ 30) :
    a / 8 * 8 + 256 * m + (64 + c % 64) * 256 ^ 31
      = 2 ^ 254 + (a + 256 * m + c * 256 ^ 31) % 2 ^ 254 / 8 * 8 := by
  simp only [Nat.reducePow] at hm ⊢
  omega

/-- The masked bytes, read back, are the number below bit 255. -/
private theorem mask_arith {l c : Nat} (hl : l < 256 ^ 31) :
    l + c % 128 * 256 ^ 31 = (l + c * 256 ^ 31) % 2 ^ 255 := by
  simp only [Nat.reducePow] at hl ⊢
  omega

/-! ## The scalar that the ladder reads -/

/-- The clamp sets bit 254, clears bits 0 to 2 and bit 255, and keeps bits 3 to 253, RFC 7748 §5.

Bits above bit 255 do not occur, since the key has 32 bytes. -/
theorem decodeScalar_eq (key : Key) :
    decodeScalar key = 2 ^ 254 + ByteOrder.ofLE key % 2 ^ 254 / 8 * 8 := by
  have hmid : (Vector.ofFn fun i : Fin 30 =>
      (fun i : Fin 32 => if i.val = 0 then key[i] &&& 248
        else if i.val = 31 then (key[i] &&& 127) ||| 64 else key[i]) i.succ.castSucc)
      = Vector.ofFn fun i : Fin 30 => key[i.succ.castSucc] := by
    apply Vector.ext
    intro i hi
    simp [show i ≠ 30 by omega]
  have hd : decodeScalar key = (key[0] &&& 248).toNat
      + 256 * ByteOrder.ofLE (Vector.ofFn fun i : Fin 30 => key[i.succ.castSucc])
      + ((key[31] &&& 127) ||| 64).toNat * 256 ^ 31 := by
    rw [decodeScalar, ofLE_ofFn_32, hmid]
    rfl
  rw [hd, ofLE_key, toNat_and_248 key[0], toNat_clamp_high key[31]]
  exact clamp_arith key[0].toNat_lt (ByteOrder.ofLE_lt _)

/-- A clamped scalar is a multiple of eight, the cofactor of Curve25519, RFC 7748 §5. -/
theorem decodeScalar_mod_eight (key : Key) : decodeScalar key % 8 = 0 := by
  rw [decodeScalar_eq]
  omega

/-- A clamped scalar is below `2 ^ 255`, RFC 7748 §5.

So bit 255 of the scalar is clear. -/
theorem decodeScalar_lt (key : Key) : decodeScalar key < 2 ^ 255 := by
  have := Nat.mod_lt (ByteOrder.ofLE key) (Nat.two_pow_pos 254)
  rw [decodeScalar_eq]
  omega

/-- A clamped scalar is at least `2 ^ 254`, RFC 7748 §5.

With the upper bound, bit 254 of the scalar is set. -/
theorem le_decodeScalar (key : Key) : 2 ^ 254 ≤ decodeScalar key := by
  rw [decodeScalar_eq]
  omega

/-- Two keys clamp to the same scalar exactly when they agree on bits 3 to 253, RFC 7748 §5. -/
theorem decodeScalar_eq_iff (a b : Key) :
    decodeScalar a = decodeScalar b ↔
      ByteOrder.ofLE a % 2 ^ 254 / 8 = ByteOrder.ofLE b % 2 ^ 254 / 8 := by
  rw [decodeScalar_eq, decodeScalar_eq]
  omega

/-- A number is a clamped scalar exactly when it is a multiple of 8 in `[2 ^ 254, 2 ^ 255)`.

The three bounds of RFC 7748 §5 are therefore exact. -/
theorem exists_decodeScalar_eq_iff (s : Nat) :
    (∃ key : Key, decodeScalar key = s) ↔ 2 ^ 254 ≤ s ∧ s < 2 ^ 255 ∧ s % 8 = 0 := by
  constructor
  · rintro ⟨key, rfl⟩
    exact ⟨le_decodeScalar key, decodeScalar_lt key, decodeScalar_mod_eight key⟩
  · rintro ⟨hlo, hhi, hmod⟩
    refine ⟨ByteOrder.toLE 32 s, ?_⟩
    have h32 : s < 256 ^ 32 := by
      have : (256 : Nat) ^ 32 = 2 ^ 256 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      omega
    rw [decodeScalar_eq, ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt h32]
    have hsub : s % 2 ^ 254 = s - 2 ^ 254 := by
      have h1 : s = 2 ^ 254 + (s - 2 ^ 254) := by omega
      have h2 : s - 2 ^ 254 < 2 ^ 254 := by omega
      calc
        s % 2 ^ 254 = (2 ^ 254 + (s - 2 ^ 254)) % 2 ^ 254 := by rw [← h1]
        _ = s - 2 ^ 254 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    have hdiv : (2 ^ 254 : Nat) % 8 = 0 := by decide
    rw [hsub]
    omega

/-! ## The coordinate that the bytes carry -/

/-- Decoding clears bit 255 and reduces modulo the field prime, RFC 7748 §5.

So a noncanonical value, from the prime up to `2 ^ 255`, is accepted and reduced. -/
theorem val_decodeUCoordinate (u : Key) :
    (decodeUCoordinate u).val = ByteOrder.ofLE u % 2 ^ 255 % modulus := by
  have hlow : (Vector.ofFn fun i : Fin 31 =>
      (fun i : Fin 32 => if i.val = 31 then u[i] &&& 127 else u[i]) i.castSucc)
      = Vector.ofFn fun i : Fin 31 => u[i.castSucc] := by
    apply Vector.ext
    intro i hi
    simp [show i ≠ 31 by omega]
  have hd : ByteOrder.ofLE (Vector.ofFn fun i : Fin 32 =>
        if i.val = 31 then u[i] &&& 127 else u[i])
      = ByteOrder.ofLE (Vector.ofFn fun i : Fin 31 => u[i.castSucc])
        + (u[31] &&& 127).toNat * 256 ^ 31 := by
    rw [ofLE_ofFn_castSucc, hlow]
    rfl
  have hu : ByteOrder.ofLE u
      = ByteOrder.ofLE (Vector.ofFn fun i : Fin 31 => u[i.castSucc]) + u[31].toNat * 256 ^ 31 := by
    have h := ofLE_ofFn_castSucc fun i : Fin 32 => u[i]
    rwa [show (Vector.ofFn fun i : Fin 32 => u[i]) = u from
      Vector.ext fun i hi => by simp] at h
  rw [decodeUCoordinate, Fin.val_ofNat, hd, hu, toNat_and_127 u[31],
    mask_arith (ByteOrder.ofLE_lt _)]

/-- Decoding the bytes of a reduced coordinate returns that coordinate, RFC 7748 §5. -/
@[simp] theorem decodeUCoordinate_encodeUCoordinate (u : Fp) :
    decodeUCoordinate (encodeUCoordinate u) = u := by
  have hmod : modulus < 2 ^ 255 := Nat.sub_lt (Nat.two_pow_pos 255) (by decide)
  have h32 : u.val < 256 ^ 32 := by
    rw [show (256 : Nat) ^ 32 = 2 ^ 256 from by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
    omega
  apply Fin.ext
  rw [val_decodeUCoordinate, encodeUCoordinate, ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt h32,
    Nat.mod_eq_of_lt (show u.val < 2 ^ 255 by omega), Nat.mod_eq_of_lt u.isLt]

/-- Re-encoding a decoded coordinate recovers the input bytes exactly when it is below the prime.

So the canonical encodings of RFC 7748 §5 are those below `2 ^ 255 - 19`. -/
theorem encodeUCoordinate_decodeUCoordinate_eq_iff (u : Key) :
    encodeUCoordinate (decodeUCoordinate u) = u ↔ ByteOrder.ofLE u < modulus := by
  have hmod : modulus < 2 ^ 255 := Nat.sub_lt (Nat.two_pow_pos 255) (by decide)
  constructor
  · intro h
    have hval : ByteOrder.ofLE (encodeUCoordinate (decodeUCoordinate u)) = ByteOrder.ofLE u :=
      congrArg ByteOrder.ofLE h
    have h32 : (decodeUCoordinate u).val < 256 ^ 32 := by
      have : (256 : Nat) ^ 32 = 2 ^ 256 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      have := (decodeUCoordinate u).isLt
      omega
    rw [encodeUCoordinate, ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt h32] at hval
    rw [← hval]
    exact (decodeUCoordinate u).isLt
  · intro hlt
    have heq : (decodeUCoordinate u).val = ByteOrder.ofLE u := by
      rw [val_decodeUCoordinate, Nat.mod_eq_of_lt (Nat.lt_trans hlt hmod), Nat.mod_eq_of_lt hlt]
    rw [encodeUCoordinate, heq, ByteOrder.toLE_ofLE]

/-- Every coordinate encoding has a distinct encoding with the same decoded value, RFC 7748 §5.

Toggling bit 255 changes the last byte while leaving the decoded coordinate unchanged. -/
theorem exists_ne_decodeUCoordinate_eq (u : Key) :
    ∃ v : Key, v ≠ u ∧ decodeUCoordinate v = decodeUCoordinate u := by
  let v : Key := Vector.ofFn fun i : Fin 32 => if i.val = 31 then u[i] ^^^ 128 else u[i]
  refine ⟨v, ?_, ?_⟩
  · intro h
    have h31 : v[31] = u[31] := congrArg (fun w : Key => w[31]) h
    have hv31 : v[31] = u[31] ^^^ 128 := by simp [v]
    rw [hv31] at h31
    have hxor : u[31].toNat ^^^ 128 = u[31].toNat := by
      simpa [UInt8.toNat_xor] using congrArg UInt8.toNat h31
    have hbit := congrArg (fun n => n.testBit 7) hxor
    have h128 : Nat.testBit 128 7 = true := by decide
    rw [Nat.testBit_xor, h128] at hbit
    cases hb : u[31].toNat.testBit 7 <;> simp [hb] at hbit
  · apply Fin.ext
    rw [val_decodeUCoordinate, val_decodeUCoordinate]
    have hv : ByteOrder.ofLE v % 2 ^ 255 = ByteOrder.ofLE u % 2 ^ 255 := by
      have hlow : (Vector.ofFn fun i : Fin 31 =>
          (fun i : Fin 32 => if i.val = 31 then u[i] ^^^ 128 else u[i]) i.castSucc) =
          Vector.ofFn fun i : Fin 31 => u[i.castSucc] := by
        apply Vector.ext
        intro i hi
        simp [show i ≠ 31 by omega]
      have hv_eq : ByteOrder.ofLE v =
          ByteOrder.ofLE (Vector.ofFn fun i : Fin 31 => u[i.castSucc]) +
            (u[31] ^^^ 128).toNat * 256 ^ 31 := by
        rw [show v = Vector.ofFn (fun i : Fin 32 => if i.val = 31 then u[i] ^^^ 128 else u[i])
          from rfl, ofLE_ofFn_castSucc, hlow]
        rfl
      have hu_eq : ByteOrder.ofLE u =
          ByteOrder.ofLE (Vector.ofFn fun i : Fin 31 => u[i.castSucc]) +
            u[31].toNat * 256 ^ 31 := by
        have h := ofLE_ofFn_castSucc fun i : Fin 32 => u[i]
        rwa [show (Vector.ofFn fun i : Fin 32 => u[i]) = u from
          Vector.ext fun i hi => by simp] at h
      have hmod128 : (u[31] ^^^ 128).toNat % 128 = u[31].toNat % 128 := by
        rw [UInt8.toNat_xor]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_mod_two_pow, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_xor]
        by_cases h : i < 7
        · simp [h, show Nat.testBit (128 : Nat) i = false from by
            rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]; simp [show 7 ≠ i by omega]]
        · simp [h]
      rw [hv_eq, hu_eq, ← mask_arith (ByteOrder.ofLE_lt _), ← mask_arith (ByteOrder.ofLE_lt _),
        hmod128]
    rw [hv]

/-- X25519 reads its coordinate only through the decoding, RFC 7748 §5. -/
theorem x25519_encodeUCoordinate_decodeUCoordinate (key u : Key) :
    x25519 key (encodeUCoordinate (decodeUCoordinate u)) = x25519 key u := by
  -- A noncanonical encoding thus gives the output of the canonical encoding of its decoded value.
  simp only [x25519, decodeUCoordinate_encodeUCoordinate]

/-- The encoding of `0` is 32 zero bytes, the all-zero output that RFC 7748 §6.1 lets one reject. -/
theorem encodeUCoordinate_zero : encodeUCoordinate 0 = Vector.replicate 32 0 := by
  decide

/-! ## The bits that the ladder reads -/

/-- The ladder reads bit 0 last, so bit 0 of the scalar is the swap that it leaves pending. -/
private theorem swap_ladder (scalar : Nat) (u : Fp) :
    (ladder scalar u).swap = scalar.testBit 0 := by
  rw [ladder, show (255 : Nat) = 254 + 1 from rfl, List.range_succ, List.foldl_append]
  simp [ladderStep]

/-- A clamped scalar leaves no swap pending at the end of the ladder.

Bit 0 of a clamped scalar is clear, RFC 7748 §5. -/
theorem swap_ladder_decodeScalar (key : Key) (u : Fp) :
    (ladder (decodeScalar key) u).swap = false := by
  have := decodeScalar_mod_eight key
  rw [swap_ladder, Nat.testBit_zero]
  simp only [decide_eq_false_iff_not]
  omega

/-- Two scalars that agree on the bits the steps read run the ladder to the same state. -/
private theorem foldl_ladderStep_congr {a b : Nat} (u : Fp) (l : List Nat)
    (h : ∀ i ∈ l, a.testBit (254 - i) = b.testBit (254 - i)) (s : LadderState) :
    l.foldl (fun s i => ladderStep u (a.testBit (254 - i)) s) s
      = l.foldl (fun s i => ladderStep u (b.testBit (254 - i)) s) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i t ih =>
    rw [List.foldl_cons, List.foldl_cons, h i (by simp)]
    exact ih (fun j hj => h j (by simp [hj])) _

/-- The ladder reads bits 254 down to 0, so the bits above bit 254 do not change its result.

A scalar runs the ladder exactly as the same scalar with bit 255 cleared does.

So the ladder cannot observe bit 255.

Only the clamp theorems record that the clamp clears it. -/
theorem ladder_mod_two_pow (scalar : Nat) (u : Fp) :
    ladder (scalar % 2 ^ 255) u = ladder scalar u := by
  unfold ladder
  refine foldl_ladderStep_congr u _ (fun i _ => ?_) _
  rw [Nat.testBit_mod_two_pow]
  have h : 254 - i < 255 := by omega
  simp [h]

end EthLib.Cryptography.X25519
