module

public import EthLib.Cryptography.Hash.Pbkdf2
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: PBKDF2 over HMAC

The derivation succeeds exactly for the parameters of RFC 8018 §5.2 and inputs the hash admits.

A successful derivation has exactly the requested length.

The SHA-256 and SHA-512 instances inherit both facts.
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

/-- A successful derivation has exactly the requested number of bytes. -/
theorem derive_size {H : HashFunction} {password salt key : ByteArray} {iterations length : Nat}
    (h : derive H password salt iterations length = .ok key) : key.size = length := by
  obtain ⟨⟨-, positive, bounded, -, -⟩, rfl⟩ := derive_eq_ok_iff.mp h
  -- A positive length within `(2^32 - 1) * hLen` needs `hLen > 0`.
  have some : 0 < H.digestSize := by
    unfold maxLength at bounded
    rcases Nat.eq_zero_or_pos H.digestSize with none | some
    · rw [none, Nat.mul_zero] at bounded
      omega
    · exact some
  -- The `l` blocks hold `l * hLen ≥ dkLen` bytes.
  have := Nat.div_add_mod (length + H.digestSize - 1) H.digestSize
  have := Nat.mod_lt (length + H.digestSize - 1) some
  simp only [ByteArray.size_extract, blocks_size, ByteArray.size_empty]
  omega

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

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem Pbkdf2Error.code_injective (e₁ e₂ : Pbkdf2Error) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective Pbkdf2Error.code

end EthLib.Cryptography.Hash.Pbkdf2
