module

public import EthLib.Cryptography.Hash.Scrypt
public import EthLib.Cryptography.Proofs.Hash.Pbkdf2
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.Nat
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: scrypt

Each step and the derivation succeed exactly for the parameters and block sizes of RFC 7914.

The derivation also needs a password and a salt that SHA-256 admits.

So within these bounds, the inner ROMix calls of a derivation succeed.

The steps preserve their block sizes, and a derivation returns the requested key length.

The table that ROMix fills holds BlockMix applied `j` times to the input at entry `j`.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Scrypt

/-- A successful Salsa20/8 call returns one 64-byte block. -/
theorem salsa208_size {input output : ByteArray} (h : salsa208 input = .ok output) :
    output.size = 64 := by
  unfold salsa208 at h
  split at h
  · obtain rfl := Except.ok.inj h
    exact State.bytes_size _
  · contradiction

/-- A successful BlockMix call returns `128 * r` bytes. -/
theorem blockMix_size {input output : ByteArray} {r : Nat}
    (h : blockMix input r = .ok output) : output.size = 128 * r := by
  unfold blockMix at h
  split at h
  · split at h
    · obtain rfl := Except.ok.inj h
      exact (blockMixCore _ _ _).property
    · contradiction
  · contradiction

/-- A successful ROMix call returns `128 * r` bytes. -/
theorem romix_size {input output : ByteArray} {n r : Nat}
    (h : romix input n r = .ok output) : output.size = 128 * r := by
  unfold romix at h
  split at h
  · split at h
    · split at h
      · obtain rfl := Except.ok.inj h
        exact (romixCore _ _ _ _ _).property
      · contradiction
    · contradiction
  · contradiction

/-- A successful scrypt call returns the requested number of bytes. -/
theorem scrypt_size {password salt key : ByteArray} {n r p length : Nat}
    (h : scrypt password salt n r p length = .ok key) : key.size = length := by
  unfold scrypt at h
  simp only [bind, Except.bind, MonadExcept.throw, Except.mapError] at h
  repeat first | contradiction | split at h
  obtain rfl := Except.ok.inj h
  exact Pbkdf2.pbkdf2Sha256_size (by assumption)

/-- The cost test is the bound of RFC 7914 §2: a power of two above 1 and below `2^(16 * r)`. -/
theorem validCost_iff {n r : Nat} :
    validCost n r = true ↔ 1 < n ∧ n.isPowerOfTwo ∧ n < 2 ^ (16 * r) := by
  simp only [validCost, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨one, pow⟩, log⟩
    exact ⟨one, (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp pow,
      (Nat.log2_lt (by omega)).mp log⟩
  · rintro ⟨one, pow, lt⟩
    exact ⟨⟨one, (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mpr pow⟩,
      (Nat.log2_lt (by omega)).mpr lt⟩

/-- Salsa20/8 succeeds exactly on 64 bytes. -/
theorem salsa208_ok_iff {input : ByteArray} :
    (∃ output, salsa208 input = .ok output) ↔ input.size = 64 := by
  unfold salsa208
  by_cases whole : input.size = 64 <;> simp [whole]

/-- BlockMix succeeds exactly for a positive `r` and `128 * r` bytes. -/
theorem blockMix_ok_iff {input : ByteArray} {r : Nat} :
    (∃ output, blockMix input r = .ok output) ↔ 0 < r ∧ input.size = 128 * r := by
  unfold blockMix
  by_cases positive : 0 < r <;> by_cases whole : input.size = 128 * r <;> simp [positive, whole]

/-- ROMix succeeds exactly for a positive `r`, a cost within RFC 7914 §2 and `128 * r` bytes. -/
theorem romix_ok_iff {input : ByteArray} {n r : Nat} :
    (∃ output, romix input n r = .ok output) ↔
      0 < r ∧ (1 < n ∧ n.isPowerOfTwo ∧ n < 2 ^ (16 * r)) ∧ input.size = 128 * r := by
  rw [← validCost_iff]
  unfold romix
  by_cases positive : 0 < r <;> by_cases cost : validCost n r = true <;>
    by_cases whole : input.size = 128 * r <;> simp [positive, cost, whole]

/-- With valid parameters and enough input, mixing succeeds with `128 * r` bytes per block. -/
theorem mixBlocks_ok {input : ByteArray} {n r : Nat} (positive : 0 < r)
    (cost : validCost n r = true) (count offset : Nat) (out : ByteArray)
    (whole : offset + 128 * r * count ≤ input.size) :
    ∃ mixed, mixBlocks input n r count offset out = .ok mixed ∧
      mixed.size = out.size + 128 * r * count := by
  induction count generalizing offset out with
  | zero => exact ⟨out, rfl, by simp⟩
  | succ count ih =>
    have size : (input.extract offset (offset + 128 * r)).size = 128 * r := by
      simp only [ByteArray.size_extract]
      rw [Nat.mul_succ] at whole
      omega
    obtain ⟨block, hblock⟩ :=
      romix_ok_iff.mpr ⟨positive, validCost_iff.mp cost, size⟩
    obtain ⟨mixed, hmixed, hsize⟩ :=
      ih (offset + 128 * r) (out ++ block) (by rw [Nat.mul_succ] at whole; omega)
    refine ⟨mixed, ?_, ?_⟩
    · simp only [mixBlocks, hblock, bind, Except.bind, hmixed]
    · rw [hsize, ByteArray.size_append, romix_size hblock, Nat.mul_succ]
      omega

/--
scrypt succeeds exactly for the parameters of RFC 7914 §2 and inputs that PBKDF2 admits.

The cost is a power of two above 1 and below `2^(16 * r)`.

The expanded password, `p * 128 * r` bytes, is at most `(2^32 - 1) * 32` bytes long.
-/
theorem scrypt_ok_iff {password salt : ByteArray} {n r p length : Nat} :
    (∃ key, scrypt password salt n r p length = .ok key) ↔
      0 < r ∧ (1 < n ∧ n.isPowerOfTwo ∧ n < 2 ^ (16 * r)) ∧
        0 < p ∧ p * 128 * r ≤ Pbkdf2.MAX_LENGTH ∧ 0 < length ∧ length ≤ Pbkdf2.MAX_LENGTH ∧
        password.size < 2 ^ 61 ∧ 64 + salt.size + 4 < 2 ^ 61 := by
  rw [← validCost_iff]
  constructor
  · rintro ⟨key, h⟩
    unfold scrypt at h
    simp only [bind, Except.bind, MonadExcept.throw, Except.mapError] at h
    by_cases hr : r = 0
    · simp [hr] at h
    cases hc : validCost n r
    · simp [hr, hc] at h
    by_cases hp : p = 0 ∨ Pbkdf2.MAX_LENGTH < p * 128 * r
    · simp [hr, hc, hp] at h
    by_cases hl : length = 0
    · simp [hr, hc, hp, hl] at h
    by_cases hL : Pbkdf2.MAX_LENGTH < length
    · simp [hr, hc, hp, hl, hL] at h
    simp only [hr, hc, hp, hl, hL] at h
    cases h1 : Pbkdf2.pbkdf2Sha256 password salt 1 (p * 128 * r) with
    | error e => simp [h1] at h
    | ok expanded =>
      obtain ⟨-, -, -, hpw, hs⟩ := Pbkdf2.pbkdf2Sha256_ok_iff.mp ⟨_, h1⟩
      exact ⟨by omega, rfl, by omega, by omega, by omega, by omega, hpw, hs⟩
  · rintro ⟨hr, hc, hp, hpm, hl, hL, hpw, hs⟩
    -- The expanded password holds `p` blocks of `128 * r` bytes.
    have order : p * 128 * r = 128 * r * p := by
      rw [Nat.mul_comm p 128, Nat.mul_assoc, Nat.mul_comm p r, Nat.mul_assoc]
    have expandedPos : 0 < p * 128 * r := Nat.mul_pos (Nat.mul_pos hp (by decide)) hr
    obtain ⟨expanded, h1⟩ := Pbkdf2.pbkdf2Sha256_ok_iff.mpr ⟨Nat.one_pos, expandedPos, hpm, hpw, hs⟩
    obtain ⟨mixed, h2, hsize⟩ := mixBlocks_ok hr hc p 0 ByteArray.empty (by
      rw [Pbkdf2.pbkdf2Sha256_size h1, order]
      omega)
    obtain ⟨key, h3⟩ := Pbkdf2.pbkdf2Sha256_ok_iff.mpr ⟨Nat.one_pos, hl, hL, hpw, by
      rw [hsize, ByteArray.size_empty, ← order]
      simp only [Pbkdf2.MAX_LENGTH, Pbkdf2.maxLength, Pbkdf2.HASH_LEN,
        Sha256.DIGEST_SIZE_BYTES] at hpm
      omega⟩
    refine ⟨key, ?_⟩
    unfold scrypt
    simp only [bind, Except.bind, MonadExcept.throw, Except.mapError]
    simp [Nat.ne_of_gt hr, hc, Nat.ne_of_gt hp, Nat.not_lt.mpr hpm, Nat.ne_of_gt hl,
      Nat.not_lt.mpr hL, h1, h2, h3]

/-! ## The values the steps compute

The theorems above fix the sizes each step returns and the inputs each step accepts.

A step that returned a constant block of the right size would satisfy all of them.

The theorems below fix the ROMix table and its index, and ROMix in terms of BlockMix.

They also show that mixing appends ROMix of each block, and that a derivation runs RFC 7914 §6.

`Scrypt/Rfc7914.lean` states the values of Salsa20/8 and BlockMix against a model of RFC 7914.
-/

/-- Integerify reads the last 64 bytes of its value as a little-endian number, RFC 7914 §5.

In ROMix, its remainder mod `N` is the index, RFC 7914 §5, step 3. -/
theorem integerify_eq (r : Nat) (x : MixBlock r) :
    integerify r x
      = Base.ByteOrder.ofLE (x.val.extract (128 * r - 64) (128 * r)).data.toVector :=
  -- Integerify is defined as this reading.
  rfl

/-- The fill leaves every entry below its starting index unchanged, RFC 7914 §5, step 2. -/
theorem romixFill_fst_get_lt (r : Nat) (positive : 0 < r) {n : Nat} (count i : Nat)
    (whole : i + count = n) (table : Vector (MixBlock r) n) (x : MixBlock r) (j : Nat)
    (below : j < i) (within : j < n) :
    (romixFill r positive count i whole table x).1[j] = table[j] := by
  induction count generalizing i table x with
  | zero => rfl
  | succ count ih =>
    rw [romixFill, ih (i + 1) (by omega) _ _ (by omega), Vector.getElem_set_ne (by omega) within
      (by omega)]

/-- The fill stores BlockMix applied `j - i` times to its start value at entry `j`.

So entry `j` is the value of X before the BlockMix step of the fill at `j`, RFC 7914 §5, step 2.
-/
theorem romixFill_fst_get (r : Nat) (positive : 0 < r) {n : Nat} (count i : Nat)
    (whole : i + count = n) (table : Vector (MixBlock r) n) (x : MixBlock r) (j : Nat)
    (from_ : i ≤ j) (before : j < i + count) :
    (romixFill r positive count i whole table x).1[j]'(by omega)
      = Nat.repeat (blockMixCore r positive) (j - i) x := by
  induction count generalizing i table x with
  | zero => omega
  | succ count ih =>
    rw [romixFill]
    rcases Nat.eq_or_lt_of_le from_ with rfl | gt
    · -- Entry `i` is written first, and the later steps leave it alone.
      rw [romixFill_fst_get_lt r positive count (i + 1) (by omega) _ _ i (by omega) (by omega),
        Vector.getElem_set_self, Nat.sub_self]
      rfl
    · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
      have step : i + 1 + d - (i + 1) = d := by omega
      have total : i + 1 + d - i = d + 1 := by omega
      rw [ih (i + 1) (by omega) _ _ (by omega) (by omega), step, Base.repeat_apply_eq_repeat_succ,
        total]

/-- The fill returns BlockMix applied `count` times to its start value, RFC 7914 §5, step 2. -/
theorem romixFill_snd (r : Nat) (positive : 0 < r) {n : Nat} (count i : Nat)
    (whole : i + count = n) (table : Vector (MixBlock r) n) (x : MixBlock r) :
    (romixFill r positive count i whole table x).2
      = Nat.repeat (blockMixCore r positive) count x := by
  induction count generalizing i table x with
  | zero => rfl
  | succ count ih => rw [romixFill, ih (i + 1) (by omega), Base.repeat_apply_eq_repeat_succ]

/-- The table that ROMix fills holds BlockMix applied `j` times to the input at entry `j`.

This is the table of RFC 7914 §5, step 2, for every entry below `N`.
-/
theorem romixFill_replicate_fst_get (r : Nat) (positive : 0 < r) (n : Nat) (input : MixBlock r)
    (j : Nat) (within : j < n) :
    (romixFill r positive n 0 (by omega) (Vector.replicate n input) input).1[j]
      = Nat.repeat (blockMixCore r positive) j input := by
  rw [romixFill_fst_get r positive n 0 (by omega) _ _ j (by omega) (by omega), Nat.sub_zero]

/-- When mixing succeeds, bytes put before its output are put before its result too. -/
theorem mixBlocks_append (input : ByteArray) (n r count offset : Nat)
    (out extra mixed : ByteArray) (h : mixBlocks input n r count offset out = .ok mixed) :
    mixBlocks input n r count offset (extra ++ out) = .ok (extra ++ mixed) := by
  induction count generalizing offset out mixed with
  | zero => simp only [mixBlocks] at h ⊢; rw [Except.ok.inj h]
  | succ count ih =>
    simp only [mixBlocks, bind, Except.bind] at h ⊢
    cases hr : romix (input.extract offset (offset + 128 * r)) n r with
    | error e => rw [hr] at h; exact absurd h (by simp)
    | ok block =>
      rw [hr] at h
      replace h : mixBlocks input n r count (offset + 128 * r) (out ++ block) = .ok mixed := h
      show mixBlocks input n r count (offset + 128 * r) (extra ++ out ++ block)
        = .ok (extra ++ mixed)
      rw [ByteArray.append_assoc]
      exact ih (offset + 128 * r) (out ++ block) mixed h

/-- When mixing from an empty output succeeds, mixing from any output puts that output first.

The blocks that follow it are the same. -/
theorem mixBlocks_eq_append (input : ByteArray) (n r count offset : Nat) (out mixed : ByteArray)
    (h : mixBlocks input n r count offset ByteArray.empty = .ok mixed) :
    mixBlocks input n r count offset out = .ok (out ++ mixed) := by
  have := mixBlocks_append input n r count offset ByteArray.empty out mixed h
  rwa [ByteArray.append_empty] at this

/-- The read loop repeats one step `count` times, RFC 7914 §5, step 3. -/
theorem romixRead_eq_repeat (r : Nat) (positive : 0 < r) (n : Nat) (nonzero : 0 < n)
    (table : Vector (MixBlock r) n) (count : Nat) (x : MixBlock r) :
    romixRead r positive n nonzero table count x
      = Nat.repeat (fun x : MixBlock r => blockMixCore r positive
          ⟨Base.xorByteArray x.val (table[integerify r x % n]'(Nat.mod_lt _ nonzero)).val,
            by rw [Base.xorByteArray_size]; exact x.property⟩) count x := by
  -- The step sets `j = Integerify(X) mod N`, then `X = BlockMix(X xor V[j])`, with `V` the table.
  induction count generalizing x with
  | zero => rfl
  | succ count ih => simp only [romixRead]; rw [ih, Base.repeat_apply_eq_repeat_succ]

/-- ROMix fills its table, then reads it from the value the fill returns, RFC 7914 §5. -/
theorem romixCore_eq (r : Nat) (positive : 0 < r) (n : Nat) (nonzero : 0 < n)
    (input : MixBlock r) :
    romixCore r positive n nonzero input
      = romixRead r positive n nonzero
          (romixFill r positive n 0 (by omega) (Vector.replicate n input) input).1 n
          (Nat.repeat (blockMixCore r positive) n input) := by
  -- The fill is step 2, the read loop is step 3, and the fill returns BlockMix applied `N` times.
  rw [← romixFill_snd r positive n 0 (by omega) (Vector.replicate n input) input]
  rfl

/-- For every input, ROMix composes BlockMix and Integerify as RFC 7914 §5 does. -/
theorem romixCore_eq_repeat
    -- The block size parameter `r` is positive.
    (r : Nat) (positive : 0 < r)
    -- The cost parameter `n` is positive.
    (n : Nat) (nonzero : 0 < n)
    -- An input block of `128 * r` bytes.
    (input : MixBlock r) :
    -- ROMix of the input is a loop of `n` steps.
    romixCore r positive n nonzero input
      -- A step maps `X` to BlockMix of `X` XOR the input mixed `Integerify(X) mod n` times.
      = Nat.repeat (fun x : MixBlock r => blockMixCore r positive
          ⟨Base.xorByteArray x.val
              (Nat.repeat (blockMixCore r positive) (integerify r x % n) input).val,
            by rw [Base.xorByteArray_size]; exact x.property⟩) n
          -- The loop starts from BlockMix applied `n` times to the input.
          (Nat.repeat (blockMixCore r positive) n input) := by
  -- Step 3 sets `j = Integerify(X) mod N` and `X = BlockMix(X xor V[j])`, `N` times.
  rw [romixCore_eq, romixRead_eq_repeat]
  -- After step 2, `V[j]` is BlockMix applied `j` times to the input.
  simp only [romixFill_replicate_fst_get]

/-- With valid parameters and `128 * r` bytes, ROMix on bytes returns ROMix on the sized block. -/
theorem romix_eq {input : ByteArray} {n r : Nat} (positive : 0 < r)
    (cost : validCost n r = true) (whole : input.size = 128 * r) :
    romix input n r
      = .ok (romixCore r positive n (by have := (validCost_iff.mp cost).1; omega)
          ⟨input, whole⟩).val := by
  unfold romix
  simp only [positive, cost, whole, dite_true]

/-- When mixing succeeds, its result starts with the output it is given. -/
theorem mixBlocks_prefix {input : ByteArray} {n r count offset : Nat} {out mixed : ByteArray}
    (h : mixBlocks input n r count offset out = .ok mixed) : ∃ rest, mixed = out ++ rest := by
  induction count generalizing offset out with
  | zero =>
    simp only [mixBlocks, Except.ok.injEq] at h
    exact ⟨ByteArray.empty, by rw [h, ByteArray.append_empty]⟩
  | succ count ih =>
    simp only [mixBlocks, bind, Except.bind] at h
    cases hr : romix (input.extract offset (offset + 128 * r)) n r with
    | error e => rw [hr] at h; exact absurd h (by simp)
    | ok block =>
      rw [hr] at h
      obtain ⟨rest, rfl⟩ := ih h
      exact ⟨block ++ rest, ByteArray.append_assoc⟩

/-- When mixing succeeds, each block `k` below `count` of its result is ROMix of input block `k`. -/
theorem mixBlocks_extract {input : ByteArray} {n r count offset : Nat} {out mixed : ByteArray}
    (h : mixBlocks input n r count offset out = .ok mixed) (k : Nat) (below : k < count) :
    romix (input.extract (offset + 128 * r * k) (offset + 128 * r * k + 128 * r)) n r
      = .ok (mixed.extract (out.size + 128 * r * k) (out.size + 128 * r * k + 128 * r)) := by
  -- Blocks of `128 * r` bytes start at `offset` in the input, and after `out` in the result.
  induction count generalizing offset out k with
  | zero => omega
  | succ count ih =>
    simp only [mixBlocks, bind, Except.bind] at h
    cases hr : romix (input.extract offset (offset + 128 * r)) n r with
    | error e => rw [hr] at h; exact absurd h (by simp)
    | ok block =>
      rw [hr] at h
      have size := romix_size hr
      cases k with
      | zero =>
        -- Block 0 is the block that mixing appends first.
        obtain ⟨rest, rfl⟩ := mixBlocks_prefix h
        simp only [Nat.mul_zero, Nat.add_zero, hr, Except.ok.injEq]
        have := ByteArray.extract_append_size_add (a := out) (b := block ++ rest) (i := 0)
          (j := 128 * r)
        rw [Nat.add_zero] at this
        rw [ByteArray.append_assoc, this, ByteArray.extract_append_eq_left size.symm]
      | succ k =>
        -- Block `k + 1` is block `k` of the blocks after the first.
        have later := ih h k (by omega)
        rw [ByteArray.size_append, size] at later
        have shift : ∀ m, m + 128 * r * (k + 1) = m + 128 * r + 128 * r * k := by
          intro m; rw [Nat.mul_succ]; omega
        rw [shift offset, shift out.size]
        exact later

/-- Mixing as scrypt calls it applies ROMix to each block, RFC 7914 §6, step 2. -/
theorem mixBlocks_ok_extract {input : ByteArray} {n r count : Nat} (positive : 0 < r)
    (cost : validCost n r = true) (whole : 128 * r * count ≤ input.size) :
    ∃ mixed, mixBlocks input n r count 0 ByteArray.empty = .ok mixed ∧
      mixed.size = 128 * r * count ∧
      ∀ k, k < count →
        romix (input.extract (128 * r * k) (128 * r * k + 128 * r)) n r
          = .ok (mixed.extract (128 * r * k) (128 * r * k + 128 * r)) := by
  -- Step 2 sets `B[i] = scryptROMix (r, B[i], N)` for `i = 0 to p - 1`, and mixing succeeds.
  obtain ⟨mixed, h, size⟩ :=
    mixBlocks_ok (input := input) positive cost count 0 ByteArray.empty (by omega)
  rw [ByteArray.size_empty, Nat.zero_add] at size
  refine ⟨mixed, h, size, fun k below => ?_⟩
  have := mixBlocks_extract h k below
  simpa only [Nat.zero_add, ByteArray.size_empty] using this

/-- A successful derivation runs the three steps of RFC 7914 §6 with the code's PBKDF2 and ROMix. -/
theorem scrypt_steps
    -- A password, a salt, a key and the parameters.
    {password salt key : ByteArray} {n r p length : Nat}
    -- The derivation returns `key`.
    (h : scrypt password salt n r p length = .ok key) :
    -- There are expanded bytes and mixed bytes that meet the three steps.
    ∃ expanded mixed,
      -- Step 1: one PBKDF2-HMAC-SHA256 iteration on the password and the salt, `p * 128 * r` bytes.
      Pbkdf2.pbkdf2Sha256 password salt 1 (p * 128 * r) = .ok expanded ∧
      -- The mixed bytes are `p` blocks of `128 * r` bytes.
      mixed.size = 128 * r * p ∧
      -- Step 2: block `k` of the mixed bytes is ROMix of block `k` of the expanded bytes.
      (∀ k, k < p →
        romix (expanded.extract (128 * r * k) (128 * r * k + 128 * r)) n r
          = .ok (mixed.extract (128 * r * k) (128 * r * k + 128 * r))) ∧
      -- Step 3: one iteration of PBKDF2-HMAC-SHA256 on the password, with the mixed bytes as salt.
      Pbkdf2.pbkdf2Sha256 password mixed 1 length = .ok key := by
  obtain ⟨hr, hc, hp, hpm, hl, hL, -, -⟩ := scrypt_ok_iff.mp ⟨key, h⟩
  have cost := validCost_iff.mpr hc
  unfold scrypt at h
  simp only [bind, Except.bind, MonadExcept.throw, Except.mapError] at h
  simp only [Nat.ne_of_gt hr, ↓reduceIte, cost, Bool.not_true, Bool.false_eq_true,
    Nat.ne_of_gt hp, Nat.not_lt.mpr hpm, or_self, Nat.ne_of_gt hl, Nat.not_lt.mpr hL] at h
  -- Step 1 succeeds with `expanded`.
  cases h1 : Pbkdf2.pbkdf2Sha256 password salt 1 (p * 128 * r) with
  | error e => simp [h1] at h
  | ok expanded =>
    simp only [h1] at h
    -- Step 2 succeeds, and its blocks are ROMix of the expanded blocks.
    obtain ⟨mixed, h2, size, blocks⟩ := mixBlocks_ok_extract (input := expanded) (count := p) hr
      cost (by
        rw [Pbkdf2.pbkdf2Sha256_size h1, Nat.mul_comm p 128, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm p r]
        exact Nat.le_refl _)
    rw [h2] at h
    refine ⟨expanded, mixed, rfl, size, blocks, ?_⟩
    -- Step 3 is the result.
    cases h3 : Pbkdf2.pbkdf2Sha256 password mixed 1 length with
    | error e => simp [h3] at h
    | ok key' => simpa [h3] using h

/-- Two byte arrays of `count` whole blocks are equal if corresponding blocks are equal. -/
private theorem eq_of_block_extracts {a b : ByteArray} {width count : Nat}
    (ha : a.size = width * count) (hb : b.size = width * count)
    (blocks : ∀ k, k < count →
      a.extract (width * k) (width * k + width) = b.extract (width * k) (width * k + width)) :
    a = b := by
  -- Compare the prefixes through each block, up to the full length.
  rw [← ByteArray.extract_zero_size (b := a), ← ByteArray.extract_zero_size (b := b), ha, hb]
  clear ha hb
  induction count with
  | zero => simp
  | succ k ih =>
    have split (bytes : ByteArray) := ByteArray.extract_eq_extract_append_extract (a := bytes)
      (width * k) (Nat.zero_le _) (Nat.le_add_right _ width)
    rw [Nat.mul_succ, split a, split b, ih (fun i lt => blocks i (Nat.lt_succ_of_lt lt)),
      blocks k (Nat.lt_succ_self k)]

/-- If the three steps of RFC 7914 §6 give a key, scrypt returns that key. -/
theorem scrypt_eq_ok_of_steps
    -- A password, a salt, a key, the expanded and mixed bytes, and the parameters.
    {password salt key expanded mixed : ByteArray} {n r p length : Nat}
    -- Step 1: one PBKDF2-HMAC-SHA256 iteration on the password and the salt gives `expanded`.
    (h1 : Pbkdf2.pbkdf2Sha256 password salt 1 (p * 128 * r) = .ok expanded)
    -- The mixed bytes are `p` blocks of `128 * r` bytes.
    (size : mixed.size = 128 * r * p)
    -- Step 2: block `k` of the mixed bytes is ROMix of block `k` of the expanded bytes.
    (h2 : ∀ k, k < p →
      romix (expanded.extract (128 * r * k) (128 * r * k + 128 * r)) n r
        = .ok (mixed.extract (128 * r * k) (128 * r * k + 128 * r)))
    -- Step 3: one PBKDF2-HMAC-SHA256 iteration, with the mixed bytes as salt, gives `key`.
    (h3 : Pbkdf2.pbkdf2Sha256 password mixed 1 length = .ok key) :
    -- The derivation returns `key`.
    scrypt password salt n r p length = .ok key := by
  -- The two PBKDF2 calls and ROMix on block zero imply all the input bounds.
  --
  -- A successful step 1 needs a positive length `p * 128 * r`, so step 2 includes block zero.
  obtain ⟨-, positive, hpm, hpw, hs⟩ := Pbkdf2.pbkdf2Sha256_ok_iff.mp ⟨_, h1⟩
  have hp : 0 < p := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right positive)
  obtain ⟨hr, hc, -⟩ := romix_ok_iff.mp ⟨_, h2 0 hp⟩
  obtain ⟨-, hl, hL, -, -⟩ := Pbkdf2.pbkdf2Sha256_ok_iff.mp ⟨_, h3⟩
  obtain ⟨key', h⟩ := scrypt_ok_iff.mpr ⟨hr, hc, hp, hpm, hl, hL, hpw, hs⟩
  -- The derivation has the same expansion and hence the same ROMix result for every block.
  obtain ⟨expanded', mixed', h1', size', h2', h3'⟩ := scrypt_steps h
  obtain rfl := Except.ok.inj (h1'.symm.trans h1)
  have same : mixed' = mixed := eq_of_block_extracts size' size fun k below =>
    Except.ok.inj ((h2' k below).symm.trans (h2 k below))
  -- The mixed blocks form the entire salt of step 3.
  rw [same] at h3'
  rw [h, Except.ok.inj (h3'.symm.trans h3)]

/-- scrypt returns a key exactly when the three steps of RFC 7914 §6 give that key. -/
theorem scrypt_eq_ok_iff_steps
    -- A password, a salt, a key and the parameters.
    {password salt key : ByteArray} {n r p length : Nat} :
    -- The derivation returns `key`.
    scrypt password salt n r p length = .ok key ↔
      -- That holds exactly when expanded bytes and mixed bytes meet the three steps.
      ∃ expanded mixed,
        -- Step 1: one PBKDF2-HMAC-SHA256 iteration on the password and the salt gives `expanded`.
        Pbkdf2.pbkdf2Sha256 password salt 1 (p * 128 * r) = .ok expanded ∧
        -- The mixed bytes are `p` blocks of `128 * r` bytes.
        mixed.size = 128 * r * p ∧
        -- Step 2: block `k` of the mixed bytes is ROMix of block `k` of the expanded bytes.
        (∀ k, k < p →
          romix (expanded.extract (128 * r * k) (128 * r * k + 128 * r)) n r
            = .ok (mixed.extract (128 * r * k) (128 * r * k + 128 * r))) ∧
        -- Step 3: one PBKDF2-HMAC-SHA256 iteration, with the mixed bytes as salt, gives `key`.
        Pbkdf2.pbkdf2Sha256 password mixed 1 length = .ok key :=
  -- `Scrypt/Rfc7914.lean` states what scrypt accepts and returns against a model of RFC 7914.
  ⟨scrypt_steps, fun ⟨_, _, h1, size, h2, h3⟩ => scrypt_eq_ok_of_steps h1 size h2 h3⟩

/-- With the other inputs kept, a shorter or equal positive length gives that many first bytes. -/
theorem scrypt_prefix {password salt key : ByteArray} {n r p length m : Nat}
    (h : scrypt password salt n r p length = .ok key) (positive : 0 < m) (le : m ≤ length) :
    scrypt password salt n r p m = .ok (key.extract 0 m) := by
  -- Past the range checks, only step 3 of RFC 7914 §6 reads the requested length.
  obtain ⟨_, _, h1, size, h2, h3⟩ := scrypt_steps h
  exact scrypt_eq_ok_of_steps h1 size h2 (Pbkdf2.pbkdf2Sha256_prefix h3 positive le)

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem ScryptError.code_injective (e₁ e₂ : ScryptError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ScryptError.code

end EthLib.Cryptography.Hash.Scrypt
