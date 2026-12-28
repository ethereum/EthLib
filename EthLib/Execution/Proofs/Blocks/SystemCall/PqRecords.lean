module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrations
public import EthLib.Execution.Proofs.Blocks.SystemCall.AddPath

/-!
# Proofs: the storage of a PQ registration

The record at the old tail has exactly the bytes of the anonymous log.

EIP-8483 gives the storage layouts for [validators][v] and [builders][b].

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.Blocks.RequestQueue

/-- The storage after a validator registration writes its five slots and moves the tail. -/
def validatorAfterAdd (caller : Address) (input : ByteArray) (read : U256 → U256) :
    U256 → U256 :=
  -- Slot 4 begins the queue and slot 3 holds the tail.
  let k := 4 + 5 * read 3
  -- Keep the two little-endian threshold bytes in order above ten zero bytes and the caller.
  let s := setSlot read k (bitwiseOr caller.toU256
    (bitwiseShl 240 (bitwiseShr 240 (loadWord input 128 32))))
  -- Store the BLS key and all 80 bytes of PQ data.
  let s := setSlot s (k + 1) (loadWord input 0 32)
  let s := setSlot s (k + 2) (loadWord input 32 32)
  let s := setSlot s (k + 3) (loadWord input 64 32)
  let s := setSlot s (k + 4) (loadWord input 96 32)
  -- Advance the tail once.
  setSlot s 3 (read 3 + 1)

/-- The storage after a builder registration writes its four slots and moves the tail. -/
def builderAfterAdd (caller : Address) (input : ByteArray) (read : U256 → U256) : U256 → U256 :=
  -- Slot 4 begins the queue and slot 3 holds the tail.
  let k := 4 + 4 * read 3
  -- Store the caller, the BLS key and the first 16 bytes of the XMSS key.
  let s := setSlot read k caller.toU256
  let s := setSlot s (k + 1) (loadWord input 0 32)
  let s := setSlot s (k + 2) (loadWord input 32 32)
  -- Keep the remaining 24 bytes of the key and clear the eight bytes of signature.
  let s := setSlot s (k + 3) (bitwiseShl 64 (bitwiseShr 64 (loadWord input 64 32)))
  -- Advance the tail once.
  setSlot s 3 (read 3 + 1)

/-- Words with equal high bytes agree on the corresponding initial segment. -/
private theorem extract_high (x y : U256) {a b : Nat} (hab : a + b = 32)
    (h : x.toNat / 256 ^ b = y.toNat / 256 ^ b) :
    (wordBytes x).extract 0 a = (wordBytes y).extract 0 a := by
  rw [wordBytes_eq_append x hab, wordBytes_eq_append y hab,
    ByteArray.extract_append_eq_left (by simp [ByteArray.size]),
    ByteArray.extract_append_eq_left (by simp [ByteArray.size]), h]

/-- SHR followed by SHL clears the low bits without changing the high bits. -/
private theorem shr_shl_high (x n : U256) :
    (bitwiseShl n (bitwiseShr n x)).toNat / 2 ^ n.toNat = x.toNat / 2 ^ n.toNat := by
  rw [toNat_bitwiseShl, toNat_bitwiseShr,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt),
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-- Bytes 12 through 31 of the first validator slot still hold the caller. -/
private theorem extract_caller (caller : Address) (x : U256) :
    (wordBytes (bitwiseOr caller.toU256 (bitwiseShl 240 (bitwiseShr 240 x)))).extract 12 32 =
      (wordBytes caller.toU256).extract 12 32 := by
  have h : (bitwiseOr caller.toU256 (bitwiseShl 240 (bitwiseShr 240 x))).toNat % 256 ^ 20 =
      caller.toU256.toNat := by
    rw [show (256 : Nat) ^ 20 = 2 ^ 160 from rfl, toNat_bitwiseOr, Nat.or_mod_two_pow,
      Nat.mod_eq_of_lt caller.toNat_toU256_lt, toNat_bitwiseShl, toNat_bitwiseShr,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (by decide) _), Nat.or_zero]
  rw [wordBytes_eq_append _ (show 12 + 20 = 32 from rfl),
    wordBytes_eq_append _ (show 12 + 20 = 32 from rfl),
    ByteArray.extract_append_eq_right (by simp [ByteArray.size]) (by simp [ByteArray.size]),
    ByteArray.extract_append_eq_right (by simp [ByteArray.size]) (by simp [ByteArray.size]),
    ← EthLib.Base.ByteOrder.toBE_mod 20, h]

/-- The first two bytes of the validator slot hold the threshold in calldata order. -/
private theorem extract_threshold (caller : Address) (x : U256) :
    (wordBytes (bitwiseOr caller.toU256 (bitwiseShl 240 (bitwiseShr 240 x)))).extract 0 2 =
      (wordBytes x).extract 0 2 := by
  apply extract_high _ _ (show 2 + 30 = 32 from rfl)
  rw [show (256 : Nat) ^ 30 = 2 ^ 240 from rfl, toNat_bitwiseOr, Nat.or_div_two_pow,
    Nat.div_eq_of_lt (Nat.lt_trans caller.toNat_toU256_lt (by decide)), Nat.zero_or]
  exact shr_shl_high x 240

/-- Only the first 24 bytes of calldata at offset 64 belong to the builder record. -/
private theorem extract_builder_key (x : U256) :
    (wordBytes (bitwiseShl 64 (bitwiseShr 64 x))).extract 0 24 = (wordBytes x).extract 0 24 :=
  extract_high _ _ (show 24 + 8 = 32 from rfl) (shr_shl_high x 64)

/-- A full word from calldata retains all its bytes in order. -/
private theorem wordBytes_load {input : ByteArray} (s : Nat) (h : s + 32 ≤ input.size) :
    wordBytes (loadWord input s 32) = input.extract s (s + 32) := by
  have e := ByteArray.extract_zero_size (b := wordBytes (loadWord input s 32))
  rw [size_wordBytes] at e
  rw [← e, extract_wordBytes_loadWord (Nat.le_refl _) h]

/-- A record wholly below the word limit begins at its ordinary integer offset. -/
private theorem toNat_first_slot (width tail : U256) (h : 4 + width.toNat * tail.toNat < 2 ^ 256) :
    (4 + width * tail).toNat = 4 + width.toNat * tail.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (4 : U256).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : width.toNat * tail.toNat < 2 ^ 256), Nat.mod_eq_of_lt h]

/-- A record slot that does not wrap is distinct from both queue pointers. -/
private theorem slot_ne (k n : U256) (hl : 4 ≤ k.toNat) (hu : k.toNat + n.toNat < 2 ^ 256) :
    2 ≠ k + n ∧ k + n ≠ 3 := by
  have h : (k + n).toNat = k.toNat + n.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hu]
  constructor
  · intro heq
    rw [← heq, show (2 : U256).toNat = 2 from rfl] at h
    omega
  · intro heq
    rw [heq, show (3 : U256).toNat = 3 from rfl] at h
    omega

/-- A validator append keeps the head, advances the tail and stores the bytes of the log. -/
private theorem validator_after_add_of_le
    -- Take the sender, calldata and storage before the append.
    (caller : Address) (input : ByteArray) (read : U256 → U256)
    -- The input includes both threshold bytes.
    (hsize : 130 ≤ input.size)
    -- None of the five record slots wraps around.
    (hbound : 4 + 5 * (read 3).toNat + 4 < 2 ^ 256) :
    -- Read the storage after all six writes.
    let after := validatorAfterAdd caller input read
    -- The head is unchanged.
    after 2 = read 2 ∧
    -- The tail advances without wraparound.
    (after 3).toNat = (read 3).toNat + 1 ∧
    -- The record includes both bytes of the sweep threshold and excludes the signature.
    validatorRecord after (read 3) = requestLog caller (input.extract 0 130) := by
  have hstart := toNat_first_slot 5 (read 3) (by change 4 + 5 * (read 3).toNat < _; omega)
  change (4 + 5 * read 3).toNat = 4 + 5 * (read 3).toNat at hstart
  dsimp only [validatorAfterAdd, validatorRecord]
  generalize 4 + 5 * read 3 = k at hstart ⊢
  -- In particular, writing the tail cannot overwrite any word of the record.
  have h := slot_ne k
  have h0 := h 0 (by omega) (by change k.toNat + 0 < _; omega)
  have h1 := h 1 (by omega) (by change k.toNat + 1 < _; omega)
  have h2 := h 2 (by omega) (by change k.toNat + 2 < _; omega)
  have h3 := h 3 (by omega) (by change k.toNat + 3 < _; omega)
  have h4 := h 4 (by omega) (by change k.toNat + 4 < _; omega)
  rw [show k + 0 = k from BitVec.add_zero _] at h0
  refine ⟨?_, ?_, ?_⟩
  · simp only [setSlot, BitVec.reduceEq, h0.1, h1.1, h2.1, h3.1, h4.1, ↓reduceIte]
  · simp only [setSlot, ↓reduceIte, BitVec.toNat_add, BitVec.reduceToNat]
    omega
  · simp only [setSlot, h0.2, h1.2, h2.2, h3.2, h4.2, BitVec.self_eq_add_right,
      BitVec.add_right_inj, BitVec.reduceEq, ↓reduceIte]
    rw [extract_caller, extract_threshold, extract_wordBytes_loadWord (by decide) (by omega),
      wordBytes_load 0 (by omega), wordBytes_load 32 (by omega), wordBytes_load 64 (by omega),
      wordBytes_load 96 (by omega)]
    simp [requestLog, ByteArray.append_assoc]

/-- A validator append keeps the head, advances the tail and stores the bytes of the log. -/
theorem validator_after_add
    -- Take the sender, calldata and storage before the append.
    (caller : Address) (input : ByteArray) (read : U256 → U256)
    -- The input is a full validator registration.
    (hsize : input.size = 2394)
    -- None of the five record slots wraps around.
    (hbound : 4 + 5 * (read 3).toNat + 4 < 2 ^ 256) :
    -- Read the storage after all six writes.
    let after := validatorAfterAdd caller input read
    -- The head is unchanged.
    after 2 = read 2 ∧
    -- The tail advances without wraparound.
    (after 3).toNat = (read 3).toNat + 1 ∧
    -- The record includes both bytes of the sweep threshold and excludes the signature.
    validatorRecord after (read 3) = requestLog caller (input.extract 0 130) := by
  exact validator_after_add_of_le caller input read (by omega) hbound

/-- A consolidation stores the entire input and a zero sweep threshold at the old tail. -/
theorem validator_after_consolidation
    -- Take the sender, calldata and storage before the append.
    (caller : Address) (input : ByteArray) (read : U256 → U256)
    -- The input ends just before the threshold.
    (hsize : input.size = 128)
    -- None of the five record slots wraps around.
    (hbound : 4 + 5 * (read 3).toNat + 4 < 2 ^ 256) :
    -- Read the storage after all six writes.
    let after := validatorAfterAdd caller input read
    -- The head is unchanged.
    after 2 = read 2 ∧
    -- The tail advances without wraparound.
    (after 3).toNat = (read 3).toNat + 1 ∧
    -- The record holds the caller, the whole input and two zero threshold bytes.
    validatorRecord after (read 3) =
      requestLog caller (input ++ ByteArray.mk (Array.replicate 2 0)) := by
  -- Zero padding leaves every CALLDATALOAD unchanged.
  have hs : (input ++ ByteArray.mk (Array.replicate 2 0)).size = 130 := by
    rw [ByteArray.size_append, hsize]
    rfl
  have h := validator_after_add_of_le caller _ read (Nat.le_of_eq hs.symm) hbound
  rw [← hs, ByteArray.extract_zero_size] at h
  simpa only [validatorAfterAdd, loadWord_append_zeros] using h

/-- A builder append keeps the head, advances the tail and stores the bytes of the log. -/
theorem builder_after_add
    -- Take the sender, calldata and storage before the append.
    (caller : Address) (input : ByteArray) (read : U256 → U256)
    -- The input is a full builder registration.
    (hsize : input.size = 2352)
    -- None of the four record slots wraps around.
    (hbound : 4 + 4 * (read 3).toNat + 3 < 2 ^ 256) :
    -- Read the storage after all five writes.
    let after := builderAfterAdd caller input read
    -- The head is unchanged.
    after 2 = read 2 ∧
    -- The tail advances without wraparound.
    (after 3).toNat = (read 3).toNat + 1 ∧
    -- The record ends at the last byte of the XMSS key.
    builderRecord after (read 3) = requestLog caller (input.extract 0 88) := by
  have hstart := toNat_first_slot 4 (read 3) (by change 4 + 4 * (read 3).toNat < _; omega)
  change (4 + 4 * read 3).toNat = 4 + 4 * (read 3).toNat at hstart
  dsimp only [builderAfterAdd, builderRecord]
  generalize 4 + 4 * read 3 = k at hstart ⊢
  -- In particular, writing the tail cannot overwrite any word of the record.
  have h := slot_ne k
  have h0 := h 0 (by omega) (by change k.toNat + 0 < _; omega)
  have h1 := h 1 (by omega) (by change k.toNat + 1 < _; omega)
  have h2 := h 2 (by omega) (by change k.toNat + 2 < _; omega)
  have h3 := h 3 (by omega) (by change k.toNat + 3 < _; omega)
  rw [show k + 0 = k from BitVec.add_zero _] at h0
  refine ⟨?_, ?_, ?_⟩
  · simp only [setSlot, BitVec.reduceEq, h0.1, h1.1, h2.1, h3.1, ↓reduceIte]
  · simp only [setSlot, ↓reduceIte, BitVec.toNat_add, BitVec.reduceToNat]
    omega
  · simp only [setSlot, h0.2, h1.2, h2.2, h3.2, BitVec.self_eq_add_right,
      BitVec.add_right_inj, BitVec.reduceEq, ↓reduceIte]
    rw [extract_builder_key, extract_wordBytes_loadWord (by decide) (by omega),
      wordBytes_load 0 (by omega), wordBytes_load 32 (by omega)]
    simp [requestLog, ByteArray.append_assoc]

end EthLib.Execution.Blocks.PqRegistrations
