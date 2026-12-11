module

public import EthLib.Cryptography.Proofs.Models.Rfc8439
public import EthLib.Cryptography.Proofs.ChaCha20Poly1305
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.List

/-!
# Proofs: ChaCha20-Poly1305 equals the model of RFC 8439

The block, Poly1305 and the one-time key equal the model of [RFC 8439][rfc] for every input.

The cipher and the AEAD accept exactly within the limits of §§2.3 and 2.8.

Then they return what the model returns.

A word of the code is read as its natural number, and its state as the model's state.

[rfc]: https://www.rfc-editor.org/rfc/rfc8439#section-2
-/

@[expose] public section

open EthLib.Cryptography.Models

/-- Entry `i` of pieces of `k` values each, joined, is entry `i % k` of piece `i / k`. -/
private theorem getElem?_flatMap_div_mod {α β : Type} {f : β → List α} {k : Nat} (pos : 0 < k)
    {l : List β} (lengths : ∀ b ∈ l, (f b).length = k) (i : Nat) :
    (l.flatMap f)[i]? = l[i / k]?.bind fun b => (f b)[i % k]? := by
  have h := EthLib.Base.getElem?_flatMap_mul_add (Nat.mod_lt i pos) lengths (i / k)
  rwa [Nat.div_add_mod] at h

namespace EthLib.Cryptography.ChaCha20Poly1305

/-! ## Words and the quarter round -/

/-- The quarter round of the code is the quarter round of the model, RFC 8439 §2.1. -/
theorem quarterRound_eq_spec (a b c d : UInt32) :
    ((quarterRound a b c d).1.toNat, (quarterRound a b c d).2.1.toNat,
        (quarterRound a b c d).2.2.1.toNat, (quarterRound a b c d).2.2.2.toNat) =
      Rfc8439.quarterRound a.toNat b.toNat c.toNat d.toNat := by
  simp only [quarterRound, Rfc8439.quarterRound, Rfc8439.add, Rfc8439.roll, UInt32.toNat_add,
    UInt32.toNat_xor, Base.toNat_rotl32 _ 16 (by decide) (by decide),
    Base.toNat_rotl32 _ 12 (by decide) (by decide), Base.toNat_rotl32 _ 8 (by decide) (by decide),
    Base.toNat_rotl32 _ 7 (by decide) (by decide)]
  rfl

/-! ## The state and the block -/

/-- The state of the code as a state of the model, word by word. -/
def toSpec (s : State) : Rfc8439.State :=
  fun i => s[i].toNat

/-- A quarter round on the state of the code is the model's `QUARTERROUND`, RFC 8439 §2.2. -/
theorem toSpec_quarterRoundState (s : State) (a b c d : Fin 16) :
    toSpec (quarterRoundState s a b c d) = Rfc8439.qround (toSpec s) a b c d := by
  have h := quarterRound_eq_spec s[a] s[b] s[c] s[d]
  funext i
  simp only [quarterRoundState, toSpec, Rfc8439.qround, Fin.getElem_fin, Vector.getElem_set,
    Fin.val_inj, eq_comm (a := i)] at h ⊢
  rw [← h]
  repeat' split
  all_goals rfl

/-- A double round of the code is the model's `inner_block`, RFC 8439 §2.3.1. -/
theorem toSpec_doubleRound (s : State) :
    toSpec (doubleRound s) = Rfc8439.innerBlock (toSpec s) := by
  simp only [doubleRound, Rfc8439.innerBlock, toSpec_quarterRoundState]

/-- `n` double rounds of the code are `n` inner blocks of the model. -/
theorem toSpec_foldl_doubleRound (s : State) (n : Nat) :
    toSpec ((List.range n).foldl (fun s _ => doubleRound s) s) =
      Nat.repeat Rfc8439.innerBlock n (toSpec s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toSpec_doubleRound,
      ih]
    rfl

/-! ## Bytes and numbers -/

/-- The code's little-endian encoding is the model's. -/
theorem toList_toLE_eq_leBytes (n x : Nat) :
    (Base.ByteOrder.toLE n x).toList = Rfc8439.leBytes n x := by
  apply List.ext_getElem?
  intro k
  rw [Rfc8439.getElem?_leBytes, Vector.getElem?_toList, Base.ByteOrder.toLE_eq_div]
  split
  · simp [*]
  · simp [*]

/-- The code's little-endian reading is the model's. -/
theorem ofLE_eq_leNum {n : Nat} (v : Vector UInt8 n) :
    Base.ByteOrder.ofLE v = Rfc8439.leNum v.toList := by
  rw [Base.ByteOrder.ofLE_eq_foldr, Rfc8439.leNum_eq_foldr]

/-- Four bytes from position `n` of a list are its entries `n` to `n + 3`. -/
private theorem take_four_drop {α : Type} (l : List α) (n : Nat) (h : n + 4 ≤ l.length) :
    (l.drop n).take 4 = [l[n], l[n + 1], l[n + 2], l[n + 3]] := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk
  · simp [List.getElem?_eq_getElem (show n < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 1 < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 2 < l.length by omega)]
  · simp [List.getElem?_eq_getElem (show n + 3 < l.length by omega)]
  · simp [show ¬k < 4 by omega]

/-- Four bytes of a vector from position `m`, read by the model, are the code's word of them. -/
private theorem leNum_take_four {n : Nat} (v : Vector UInt8 n) (m : Nat) (h : m + 4 ≤ n) :
    Rfc8439.leNum ((v.toList.drop m).take 4) =
      (Base.uint32OfBytes (v[m]'(by omega)) (v[m + 1]'(by omega)) (v[m + 2]'(by omega))
        (v[m + 3]'(by omega))).toNat := by
  rw [take_four_drop _ _ (by simp; omega), Base.toNat_uint32OfBytes]
  simp [Rfc8439.leNum]

/-- Word `i` of the code's initial state, RFC 8439 §2.3. -/
private theorem getElem_initialState (key : Key) (counter : UInt32) (nonce : Nonce) (i : Nat)
    (hi : i < 16) :
    (initialState key counter nonce)[i] =
      if h4 : i < 4 then [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574][i]
      else if h12 : i < 12 then
        Base.uint32OfBytes (key[4 * (i - 4)]'(by omega)) (key[4 * (i - 4) + 1]'(by omega))
          (key[4 * (i - 4) + 2]'(by omega)) (key[4 * (i - 4) + 3]'(by omega))
      else if i = 12 then counter
      else Base.uint32OfBytes (nonce[4 * (i - 13)]'(by omega)) (nonce[4 * (i - 13) + 1]'(by omega))
          (nonce[4 * (i - 13) + 2]'(by omega)) (nonce[4 * (i - 13) + 3]'(by omega)) := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals first | rfl | omega

/-- The code's initial state is the model's, RFC 8439 §2.3. -/
theorem toSpec_initialState (key : Key) (counter : UInt32) (nonce : Nonce) :
    toSpec (initialState key counter nonce) =
      Rfc8439.initialState key.toList counter.toNat nonce.toList := by
  funext ⟨i, hi⟩
  simp only [toSpec, Rfc8439.initialState, Fin.getElem_fin, getElem_initialState _ _ _ _ hi]
  by_cases h4 : i < 4
  · simp only [h4, dite_true, ite_true]
    rcases i with _|_|_|_|i
    all_goals first | rfl | omega
  by_cases h12 : i < 12
  · simp only [h4, h12, dite_false, dite_true, ite_false, ite_true]
    rw [leNum_take_four _ _ (by omega)]
  by_cases h13 : i = 12
  · simp [h13]
  · simp only [h4, h12, h13, dite_false, ite_false]
    rw [leNum_take_four _ _ (by omega)]

/-- The serialized state is the model's serialization, each word little-endian, RFC 8439 §2.3. -/
theorem toList_serializeState (w : State) :
    (serializeState w).toList =
      (List.finRange 16).flatMap fun j => Rfc8439.leBytes 4 w[j].toNat := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_flatMap_div_mod (k := 4) (by decide) (fun _ _ => Rfc8439.length_leBytes _ _)]
  by_cases hi : i < 64
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, getElem_serializeState,
      List.getElem?_eq_getElem (by simp; omega)]
    simp [Rfc8439.getElem?_leBytes, show i % 4 < 4 by omega]
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-- The block of the code is the model's block, for every key, counter and nonce, RFC 8439 §2.3. -/
theorem block_eq_spec (key : Key) (counter : UInt32) (nonce : Nonce) :
    (block key counter nonce).toList = Rfc8439.block key.toList counter.toNat nonce.toList := by
  -- Ten double rounds of the code are ten inner blocks of the model.
  have rounds := toSpec_foldl_doubleRound (initialState key counter nonce) 10
  rw [toSpec_initialState] at rounds
  unfold block Rfc8439.block
  rw [toList_serializeState]
  refine congrArg (fun g => List.flatMap g (List.finRange 16)) (funext fun j => ?_)
  refine congrArg (Rfc8439.leBytes 4) ?_
  have r := congrFun rounds j
  simp only [toSpec, Fin.getElem_fin] at r
  rw [Fin.getElem_fin, Vector.getElem_zipWith, UInt32.toNat_add, r, ← toSpec_initialState]
  simp only [toSpec, Fin.getElem_fin, Rfc8439.add, Nat.add_comm]

/-! ## The cipher -/

end EthLib.Cryptography.ChaCha20Poly1305

namespace EthLib.Cryptography.Models.Rfc8439

/-- The model's block has 64 bytes. -/
theorem length_block (key : List UInt8) (counter : Nat) (nonce : List UInt8) :
    (block key counter nonce).length = 64 := by
  unfold block
  rw [Base.length_flatMap_eq_mul (k := 4) (fun _ _ => length_leBytes _ _)]
  simp

/-- Byte `j` of the model's ciphertext is byte `j` of the text XOR byte `j % 64` of a block.

That block is block `j / 64` of the stream, with the counter `counter + j / 64`. -/
theorem getElem?_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8)
    (j : Nat) :
    (encrypt key counter nonce plaintext)[j]? =
      plaintext[j]?.bind fun p =>
        (block key (counter + j / 64) nonce)[j % 64]?.map (p ^^^ ·) := by
  unfold encrypt
  rw [List.getElem?_zipWith, getElem?_flatMap_div_mod (k := 64) (by decide)
    (fun _ _ => length_block _ _ _)]
  by_cases hj : j < plaintext.length
  · rw [List.getElem?_eq_getElem hj, List.getElem?_range (by omega)]
    simp only [Option.bind_some]
    cases (block key (counter + j / 64) nonce)[j % 64]? <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The model's ciphertext has the length of the text. -/
theorem length_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8) :
    (encrypt key counter nonce plaintext).length = plaintext.length := by
  unfold encrypt
  rw [List.length_zipWith,
    Base.length_flatMap_eq_mul (k := 64) (fun _ _ => length_block _ _ _)]
  simp
  omega

end EthLib.Cryptography.Models.Rfc8439

namespace EthLib.Cryptography.ChaCha20Poly1305

/-- The cipher accepts exactly within the counter bound, and then gives the model's ciphertext.

The bound is `counter + ⌈len / 64⌉ ≤ 2^32`, so no counter wraps, RFC 8439 §§2.3 and 2.4. -/
theorem crypt_eq_ok_iff_spec (key : Key) (counter : UInt32) (nonce : Nonce)
    (input output : ByteArray) :
    crypt key counter nonce input = .ok output ↔
      counter.toNat + (input.size + 63) / 64 ≤ 2 ^ 32 ∧
        output.data.toList =
          Rfc8439.encrypt key.toList counter.toNat nonce.toList input.data.toList := by
  rw [crypt_eq_ok_iff]
  apply and_congr_right
  intro bound
  -- Within the bound the counter of each block does not wrap.
  have counterOf : ∀ j < input.size,
      (counter + UInt32.ofNat (j / 64)).toNat = counter.toNat + j / 64 := by
    intro j hj
    have : counter.toNat + j / 64 < 2 ^ 32 := by
      have : j / 64 < (input.size + 63) / 64 := by omega
      omega
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (a := j / 64) (by omega),
      Nat.mod_eq_of_lt this]
  constructor
  · rintro ⟨size, bytes⟩
    apply List.ext_getElem?
    intro j
    rw [Rfc8439.getElem?_encrypt]
    by_cases hj : j < input.size
    · have hb := bytes j hj
      rw [Base.byteAtOrZero_of_lt (by omega), Base.byteAtOrZero_of_lt hj] at hb
      have key64 : j % 64 < (block key (counter + UInt32.ofNat (j / 64)) nonce).toList.length := by
        simp; omega
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show j < output.size by omega),
        Array.getElem?_toList,
        Array.getElem?_eq_getElem hj, Option.bind_some,
        ← counterOf j hj, ← block_eq_spec, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (Nat.mod_lt _ (by decide)), Option.map_some]
      exact congrArg some hb
    · rw [Array.getElem?_toList, Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega),
        Array.getElem?_toList, Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega)]
      rfl
  · intro listed
    have size : output.size = input.size := by
      have := congrArg List.length listed
      rw [Rfc8439.length_encrypt] at this
      simpa using this
    refine ⟨size, fun j hj => ?_⟩
    have hb := congrArg (·[j]?) listed
    simp only [Rfc8439.getElem?_encrypt] at hb
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show j < output.size by omega),
        Array.getElem?_toList,
        Array.getElem?_eq_getElem hj, Option.bind_some,
        ← counterOf j hj, ← block_eq_spec, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (Nat.mod_lt _ (by decide)), Option.map_some] at hb
    rw [Base.byteAtOrZero_of_lt (by omega), Base.byteAtOrZero_of_lt hj]
    exact Option.some.inj hb

/-! ## Poly1305 -/

/-- Sixteen bytes of a key from position `m` are the model's slice of the key. -/
private theorem toList_ofFn_offset (key : Key) (m : Nat) (h : m + 16 ≤ 32) :
    (Vector.ofFn fun i : Fin 16 => key[m + i.val]'(by omega)).toList =
      (key.toList.drop m).take 16 := by
  apply List.ext_getElem?
  intro k
  rw [Vector.getElem?_toList, List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < 16
  · simp [hk, show m + k < 32 by omega]
  · simp [hk]

/-- The clamped `r` of the code is the model's `clamp(r)`, RFC 8439 §2.5.1. -/
theorem clampR_eq_spec (key : Key) :
    clampR key = Rfc8439.clamp (Rfc8439.leNum (key.toList.take 16)) := by
  have := toList_ofFn_offset key 0 (by decide)
  simp only [Nat.zero_add, List.drop_zero] at this
  rw [clampR, Rfc8439.clamp, ofLE_eq_leNum, this]

/-- Chunk `i` of the code is the model's slice `msg[16 i .. 16 i + 15]`. -/
private theorem chunk_toList (message : ByteArray) (i : Nat) :
    (message.extract (16 * i) (16 * i + 16)).data.toList =
      (message.data.toList.drop (16 * i)).take 16 := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  congr 1
  omega

/-- The accumulator of the code is the model's `a` before `s` is added, RFC 8439 §2.5.1. -/
theorem poly1305Accumulator_eq_spec (key : Key) (message : ByteArray) :
    poly1305Accumulator (clampR key) message =
      (List.range ((message.data.toList.length + 15) / 16)).foldl (fun a i =>
        (Rfc8439.clamp (Rfc8439.leNum (key.toList.take 16)) *
          (a + Rfc8439.leNum ((message.data.toList.drop (16 * i)).take 16 ++ [0x01]))) %
            (2 ^ 130 - 5)) 0 := by
  unfold poly1305Accumulator
  rw [clampR_eq_spec]
  simp only [Array.length_toList, ByteArray.size_data]
  congr 1
  funext a i
  rw [Rfc8439.leNum_append_singleton, ofLE_eq_leNum]
  simp only [Vector.toList_mk, chunk_toList]
  have hsize : (message.extract (16 * i) (16 * i + 16)).size =
      ((message.data.toList.drop (16 * i)).take 16).length := by
    rw [← chunk_toList]; simp; omega
  rw [hsize]
  simp [Nat.mul_comm]

/-- Poly1305 of the code is `poly1305_mac` of RFC 8439 §2.5.1, for every key and message. -/
theorem poly1305_eq_spec (key : Key) (message : ByteArray) :
    (poly1305 key message).toList = Rfc8439.poly1305Mac message.data.toList key.toList := by
  unfold poly1305 Rfc8439.poly1305Mac
  rw [toList_toLE_eq_leBytes, poly1305Accumulator_eq_spec, ofLE_eq_leNum,
    toList_ofFn_offset key 16 (by decide)]

/-! ## The AEAD -/

/-- The one-time key of the code is the model's `poly1305_key_gen`, RFC 8439 §2.6.1. -/
theorem poly1305Key_eq_spec (key : Key) (nonce : Nonce) :
    (poly1305Key key nonce).toList = Rfc8439.poly1305KeyGen key.toList nonce.toList := by
  unfold poly1305Key Rfc8439.poly1305KeyGen
  rw [← show (0 : UInt32).toNat = 0 from rfl, ← block_eq_spec]
  apply List.ext_getElem?
  intro k
  rw [Vector.getElem?_toList, List.getElem?_take, Vector.getElem?_toList]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk]

/-- The padding of the code is the model's `pad16`, RFC 8439 §2.8.1. -/
theorem pad16_eq_spec (bytes : ByteArray) :
    (pad16 bytes).data.toList = Rfc8439.pad16 bytes.data.toList := by
  unfold pad16 Rfc8439.pad16
  simp only [Array.toList_replicate, Array.length_toList, ByteArray.size_data]
  split
  · rename_i h
    rw [h]
    rfl
  · congr 1
    omega

/-- The MAC data of the code is the model's, RFC 8439 §2.8.1. -/
theorem macData_eq_spec (aad ciphertext : ByteArray) :
    (macData aad ciphertext).data.toList =
      Rfc8439.macData aad.data.toList ciphertext.data.toList := by
  simp only [macData, Rfc8439.macData, ByteArray.data_append, Array.toList_append, pad16_eq_spec,
    Base.bytesOfVector, Vector.toList_toArray, toList_toLE_eq_leBytes, Array.length_toList,
    ByteArray.size_data]

/-- The AEAD accepts exactly within the limits of RFC 8439 §2.8, and then gives the model's output.

The limits are `2^64 - 1` bytes of AAD and `(2^32 - 1) * 64` bytes of plaintext. -/
theorem encrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) :
    encrypt key nonce aad plaintext = .ok (ciphertext, tag) ↔
      aad.size < 2 ^ 64 ∧ plaintext.size ≤ (2 ^ 32 - 1) * 64 ∧
        (ciphertext.data.toList, tag.toList) =
          Rfc8439.aeadEncrypt aad.data.toList key.toList nonce.toList plaintext.data.toList := by
  unfold encrypt checkLengths
  by_cases ha : aad.size ≥ 2 ^ 64
  · simp only [ha, ite_true, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  by_cases hp : plaintext.size > (2 ^ 32 - 1) * 64
  · simp only [ha, hp, ite_true, ite_false, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  simp only [ha, hp, ite_false, bind, Except.bind]
  cases hc : crypt key 1 nonce plaintext with
  | error e =>
    simp only [crypt] at hc
    rw [ite_eq_right (by simp; omega)] at hc
    contradiction
  | ok c =>
    have listed : c.data.toList = Rfc8439.encrypt key.toList 1 nonce.toList plaintext.data.toList :=
      ((crypt_eq_ok_iff_spec key 1 nonce plaintext c).mp hc).2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Rfc8439.aeadEncrypt]
    rw [← listed, ← macData_eq_spec, ← poly1305Key_eq_spec, ← poly1305_eq_spec]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, rfl, rfl⟩
    · rintro ⟨-, -, hc', ht⟩
      have := Base.byteArray_eq_of_toList hc'
      subst this
      exact ⟨rfl, (Vector.toList_inj.mp ht).symm⟩

/-- Decryption returns a plaintext exactly when the model returns it, within the limits of §2.8.

The model returns it only when the tag matches. -/
theorem decrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray)
    (tag : Tag) (plaintext : ByteArray) :
    decrypt key nonce aad ciphertext tag = .ok plaintext ↔
      aad.size < 2 ^ 64 ∧ ciphertext.size ≤ (2 ^ 32 - 1) * 64 ∧
        Rfc8439.aeadDecrypt aad.data.toList key.toList nonce.toList ciphertext.data.toList
          tag.toList = some plaintext.data.toList := by
  unfold decrypt checkLengths
  by_cases ha : aad.size ≥ 2 ^ 64
  · simp only [ha, ite_true, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  by_cases hp : ciphertext.size > (2 ^ 32 - 1) * 64
  · simp only [ha, hp, ite_true, ite_false, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  simp only [ha, hp, ite_false, bind, Except.bind, Rfc8439.aeadDecrypt]
  rw [← macData_eq_spec, ← poly1305Key_eq_spec, ← poly1305_eq_spec]
  by_cases ht : poly1305 (poly1305Key key nonce) (macData aad ciphertext) = tag
  · have htl : (poly1305 (poly1305Key key nonce) (macData aad ciphertext)).toList = tag.toList :=
      congrArg Vector.toList ht
    simp only [ht, ite_true, Option.some.injEq]
    rw [crypt_eq_ok_iff_spec]
    have one : (1 : UInt32).toNat = 1 := rfl
    constructor
    · rintro ⟨-, h⟩
      exact ⟨by omega, by omega, h.symm⟩
    · rintro ⟨-, -, h⟩
      exact ⟨by omega, h.symm⟩
  · have htl : (poly1305 (poly1305Key key nonce) (macData aad ciphertext)).toList ≠ tag.toList :=
      fun h => ht (Vector.toList_inj.mp h)
    simp only [ht, htl, ite_false, throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff]
    exact fun h => h.2.2

end EthLib.Cryptography.ChaCha20Poly1305
