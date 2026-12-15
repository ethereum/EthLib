module

public import EthLib.Cryptography.Hash.Pbkdf2
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: PBKDF2 over HMAC

The derivation succeeds exactly for the parameters of RFC 8018 §5.2 and inputs the hash admits.

A successful derivation has exactly the requested length.

A shorter positive length then gives a prefix of its output.

The SHA-256 and SHA-512 instances inherit these facts.

With a positive iteration count, a request for zero bytes fails.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Pbkdf2

open Hmac (HashFunction)

/-- Each block appends exactly `hLen` bytes. -/
theorem blocks_size (H : HashFunction) (password salt : ByteArray)
    (iterations count index : Nat) (out : ByteArray) :
    (blocks H password salt iterations count index out).size =
      out.size + H.digestSize * count := by
  induction count generalizing index out with
  | zero => simp [blocks]
  | succ count ih =>
    simp only [blocks, ih, ByteArray.size_append]
    simp only [ByteArray.size, Vector.size_toArray]
    rw [Nat.mul_succ]
    omega

/--
The derivation succeeds exactly when its parameters and the inputs of HMAC are within bounds.

RFC 8018 §5.2 bounds the parameters, and the hash bounds the inputs.

The key is then the first `dkLen` bytes of the blocks.
-/
theorem derive_eq_ok_iff {H : HashFunction} {password salt key : ByteArray}
    {iterations length : Nat} :
    derive H password salt iterations length = .ok key ↔
      (0 < iterations ∧ 0 < length ∧ length ≤ maxLength H.digestSize ∧
        password.size < H.inputBound ∧ H.blockSize + salt.size + 4 < H.inputBound) ∧
      key = (blocks H password salt iterations ((length + H.digestSize - 1) / H.digestSize) 1
        ByteArray.empty).extract 0 length := by
  unfold derive
  by_cases zero : iterations = 0
  · simp [zero]
  by_cases empty : length = 0
  · simp [zero, empty]
  by_cases long : maxLength H.digestSize < length
  · simp only [zero, empty, long, ite_true, ite_false, reduceCtorEq, false_iff]
    omega
  by_cases input : H.inputBound ≤ password.size ∨ H.inputBound ≤ H.blockSize + salt.size + 4
  · simp only [zero, empty, long, input, ite_true, ite_false, reduceCtorEq, false_iff]
    omega
  simp only [zero, empty, long, input, ite_false, Except.ok.injEq]
  constructor
  · rintro rfl
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, rfl⟩
  · rintro ⟨-, rfl⟩
    rfl

/-- The derivation succeeds exactly when the parameters and the input sizes are within bounds. -/
theorem derive_ok_iff {H : HashFunction} {password salt : ByteArray} {iterations length : Nat} :
    (∃ key, derive H password salt iterations length = .ok key) ↔
      0 < iterations ∧ 0 < length ∧ length ≤ maxLength H.digestSize ∧
        password.size < H.inputBound ∧ H.blockSize + salt.size + 4 < H.inputBound := by
  simp only [derive_eq_ok_iff, exists_and_left, exists_eq, and_true]

/-- The block count of RFC 8018 §5.2, step 2, covers every permitted length. -/
private theorem length_le_blocks_size (H : HashFunction) (password salt : ByteArray)
    (iterations : Nat) {length : Nat} (positive : 0 < length)
    (bounded : length ≤ maxLength H.digestSize) :
    length ≤ (blocks H password salt iterations ((length + H.digestSize - 1) / H.digestSize)
      1 ByteArray.empty).size := by
  -- A positive length within `(2^32 - 1) * hLen` needs `hLen > 0`.
  unfold maxLength at bounded
  have digest : 0 < H.digestSize := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le positive bounded)
  -- The `l` blocks hold `l * hLen ≥ dkLen` bytes.
  have := Nat.div_add_mod (length + H.digestSize - 1) H.digestSize
  have := Nat.mod_lt (length + H.digestSize - 1) digest
  rw [blocks_size, ByteArray.size_empty]
  omega

/-- A successful derivation has exactly the requested number of bytes. -/
theorem derive_size {H : HashFunction} {password salt key : ByteArray} {iterations length : Nat}
    (h : derive H password salt iterations length = .ok key) : key.size = length := by
  obtain ⟨⟨-, positive, bounded, -, -⟩, rfl⟩ := derive_eq_ok_iff.mp h
  rw [ByteArray.size_extract, Nat.sub_zero,
    Nat.min_eq_left (length_le_blocks_size H password salt iterations positive bounded)]

/-- The blocks are appended after the bytes already in the accumulator. -/
theorem blocks_append (H : HashFunction) (password salt : ByteArray)
    (iterations count index : Nat) (out : ByteArray) :
    blocks H password salt iterations count index out =
      out ++ blocks H password salt iterations count index ByteArray.empty := by
  induction count generalizing index out with
  | zero => simp [blocks]
  | succ count ih =>
    simp only [blocks]
    rw [ih, ih (out := ByteArray.empty ++ _), ByteArray.empty_append, ByteArray.append_assoc]

/-- Building `a + b` blocks builds `a` blocks, then `b` more from the next index. -/
theorem blocks_add (H : HashFunction) (password salt : ByteArray)
    (iterations a b index : Nat) (out : ByteArray) :
    blocks H password salt iterations (a + b) index out =
      blocks H password salt iterations b (index + a)
        (blocks H password salt iterations a index out) := by
  induction a generalizing index out with
  | zero => simp [blocks]
  | succ a ih =>
    rw [Nat.add_right_comm, blocks, ih, blocks, Nat.add_right_comm index 1 a, Nat.add_assoc]

/-- If PBKDF2 returns an `n`-byte key, requesting `0 < m ≤ n` bytes gives its first `m` bytes.

A shorter length needs no more blocks (RFC 8018 §5.2, step 2).

Each block ignores the length (step 3), and the output keeps the first bytes (step 5). -/
theorem derive_prefix {H : HashFunction} {password salt key : ByteArray} {iterations m n : Nat}
    (h : derive H password salt iterations n = .ok key) (positive : 0 < m) (le : m ≤ n) :
    derive H password salt iterations m = .ok (key.extract 0 m) := by
  obtain ⟨⟨iterated, -, longest, passwordFits, saltFits⟩, rfl⟩ := derive_eq_ok_iff.mp h
  have bounded := Nat.le_trans le longest
  refine derive_eq_ok_iff.mpr ⟨⟨iterated, positive, bounded, passwordFits, saltFits⟩, ?_⟩
  rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left le]
  -- Rounding up the shorter length requires at most as many blocks.
  obtain ⟨extra, more⟩ := Nat.exists_eq_add_of_le
    (Nat.div_le_div_right (c := H.digestSize) (Nat.sub_le_sub_right (Nat.add_le_add_right le _) 1))
  -- The extra blocks come after the first `m` bytes.
  rw [more, blocks_add, blocks_append _ _ _ _ _ _ (blocks _ _ _ _ _ _ _), ByteArray.extract_append,
    Nat.sub_eq_zero_of_le (length_le_blocks_size H password salt iterations positive bounded),
    Nat.zero_sub, ByteArray.extract_same, ByteArray.append_empty]

/-- With a positive iteration count, PBKDF2 rejects a request for zero bytes. -/
theorem derive_zero_length (H : HashFunction) (password salt : ByteArray) {iterations : Nat}
    (positive : 0 < iterations) : derive H password salt iterations 0 = .error .emptyOutput := by
  simp [derive, Nat.ne_of_gt positive]

/-- Zero iterations are rejected for every hash, password, salt and requested length. -/
theorem derive_zero_iterations (H : HashFunction) (password salt : ByteArray) (length : Nat) :
    derive H password salt 0 length = .error .zeroIterations := by
  simp [derive]

/-! ## PBKDF2-HMAC-SHA-256 -/

/--
PBKDF2-HMAC-SHA-256 succeeds exactly when its parameters and the inputs of HMAC are within bounds.

RFC 8018 §5.2 bounds the parameters, and SHA-256 bounds the inputs.

The key is then the first `dkLen` bytes of the blocks.
-/
theorem pbkdf2Sha256_eq_ok_iff {password salt key : ByteArray} {iterations length : Nat} :
    pbkdf2Sha256 password salt iterations length = .ok key ↔
      (0 < iterations ∧ 0 < length ∧ length ≤ MAX_LENGTH ∧ password.size < 2 ^ 61 ∧
        64 + salt.size + 4 < 2 ^ 61) ∧
      key = (blocks Hmac.SHA256 password salt iterations ((length + HASH_LEN - 1) / HASH_LEN) 1
        ByteArray.empty).extract 0 length :=
  derive_eq_ok_iff

/-- PBKDF2-HMAC-SHA-256 succeeds exactly when the parameters and the input sizes are in bounds. -/
theorem pbkdf2Sha256_ok_iff {password salt : ByteArray} {iterations length : Nat} :
    (∃ key, pbkdf2Sha256 password salt iterations length = .ok key) ↔
      0 < iterations ∧ 0 < length ∧ length ≤ MAX_LENGTH ∧ password.size < 2 ^ 61 ∧
        64 + salt.size + 4 < 2 ^ 61 :=
  derive_ok_iff

/-- A successful PBKDF2-HMAC-SHA-256 derivation has exactly the requested number of bytes. -/
theorem pbkdf2Sha256_size {password salt key : ByteArray} {iterations length : Nat}
    (h : pbkdf2Sha256 password salt iterations length = .ok key) : key.size = length :=
  derive_size h

/-- For PBKDF2-HMAC-SHA-256, each shorter positive length gives a prefix of the derived key. -/
theorem pbkdf2Sha256_prefix {password salt key : ByteArray} {iterations m n : Nat}
    (h : pbkdf2Sha256 password salt iterations n = .ok key) (positive : 0 < m) (le : m ≤ n) :
    pbkdf2Sha256 password salt iterations m = .ok (key.extract 0 m) :=
  derive_prefix h positive le

/-- Zero iterations are rejected for every password, salt and requested length. -/
theorem pbkdf2Sha256_zero_iterations (password salt : ByteArray) (length : Nat) :
    pbkdf2Sha256 password salt 0 length = .error .zeroIterations :=
  derive_zero_iterations _ _ _ _

/-! ## PBKDF2-HMAC-SHA-512 -/

/-- PBKDF2-HMAC-SHA-512 succeeds exactly when the parameters and the input sizes are in bounds.

SHA-512 admits fewer than 2^128 bits, so each HMAC input has fewer than 2^125 bytes. -/
theorem pbkdf2Sha512_ok_iff {password salt : ByteArray} {iterations length : Nat} :
    (∃ key, pbkdf2Sha512 password salt iterations length = .ok key) ↔
      0 < iterations ∧ 0 < length ∧ length ≤ maxLength 64 ∧ password.size < 2 ^ 125 ∧
        128 + salt.size + 4 < 2 ^ 125 :=
  derive_ok_iff

/-- A successful PBKDF2-HMAC-SHA-512 derivation has exactly the requested number of bytes. -/
theorem pbkdf2Sha512_size {password salt key : ByteArray} {iterations length : Nat}
    (h : pbkdf2Sha512 password salt iterations length = .ok key) : key.size = length :=
  derive_size h

/-- For PBKDF2-HMAC-SHA-512, each shorter positive length gives a prefix of the derived key. -/
theorem pbkdf2Sha512_prefix {password salt key : ByteArray} {iterations m n : Nat}
    (h : pbkdf2Sha512 password salt iterations n = .ok key) (positive : 0 < m) (le : m ≤ n) :
    pbkdf2Sha512 password salt iterations m = .ok (key.extract 0 m) :=
  derive_prefix h positive le

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem Pbkdf2Error.code_injective (e₁ e₂ : Pbkdf2Error) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective Pbkdf2Error.code

end EthLib.Cryptography.Hash.Pbkdf2
