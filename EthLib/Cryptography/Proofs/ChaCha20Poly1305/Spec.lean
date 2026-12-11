module

public import EthLib.Cryptography.Proofs.ChaCha20Poly1305
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.List

/-!
# Proofs: ChaCha20-Poly1305 equals a model of RFC 8439

The code equals a model of [RFC 8439 §§2.1 to 2.8][rfc] for every key, counter, nonce and text.

The cipher and the AEAD equal it exactly when they accept, within the limits of §§2.3 and 2.8.

[rfc]: https://www.rfc-editor.org/rfc/rfc8439#section-2
-/

@[expose] public section

namespace EthLib.Cryptography.ChaCha20Poly1305

/-! ## The model

The model follows the pseudocode and prose of RFC 8439 alone, and shares only `UInt8` with the code.

Its words are natural numbers below `2^32`, and its state is a function of the index of a word.

Its Poly1305 works over natural numbers modulo `2^130 - 5`, and it reads and writes numbers itself.
-/

namespace Spec

/-- The number that a byte string encodes, least significant byte first, RFC 8439 §2.5.1. -/
def leNum : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNum bs

/-- The `n` low bytes of a number, least significant first, RFC 8439 §2.5.1. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => (x % 256).toUInt8 :: leBytes n (x / 256)

/-- Addition of two words modulo `2^32`, the `+` of RFC 8439 §2.1. -/
def add (a b : Nat) : Nat :=
  (a + b) % 2 ^ 32

/-- The `n`-bit left roll of a word, the `<<<` of RFC 8439 §2.1.

The top `n` bits of the word come back at the bottom. -/
def roll (a n : Nat) : Nat :=
  a * 2 ^ n % 2 ^ 32 + a / 2 ^ (32 - n)

/-- The quarter round of RFC 8439 §2.1 on four words. -/
def quarterRound (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  -- 1. `a += b; d ^= a; d <<<= 16;`
  let a := add a b
  let d := roll (d ^^^ a) 16
  -- 2. `c += d; b ^= c; b <<<= 12;`
  let c := add c d
  let b := roll (b ^^^ c) 12
  -- 3. `a += b; d ^= a; d <<<= 8;`
  let a := add a b
  let d := roll (d ^^^ a) 8
  -- 4. `c += d; b ^= c; b <<<= 7;`
  let c := add c d
  let b := roll (b ^^^ c) 7
  (a, b, c, d)

/-- The ChaCha state of RFC 8439 §2.2: sixteen words, word `i` at `s i`. -/
abbrev State := Fin 16 → Nat

/-- `QUARTERROUND(x, y, z, w)` on the state, RFC 8439 §2.2.

The four words at the indices `x`, `y`, `z` and `w` are replaced, and the others kept. -/
def qround (s : State) (x y z w : Fin 16) : State :=
  let r := quarterRound (s x) (s y) (s z) (s w)
  fun i => if i = w then r.2.2.2 else if i = z then r.2.2.1 else if i = y then r.2.1 else
    if i = x then r.1 else s i

/-- `inner_block` of RFC 8439 §2.3.1: a column round, then a diagonal round. -/
def innerBlock (s : State) : State :=
  -- `QUARTERROUND(0, 4, 8, 12)` to `QUARTERROUND(3, 7, 11, 15)`.
  let s := qround s 0 4 8 12
  let s := qround s 1 5 9 13
  let s := qround s 2 6 10 14
  let s := qround s 3 7 11 15
  -- `QUARTERROUND(0, 5, 10, 15)` to `QUARTERROUND(3, 4, 9, 14)`.
  let s := qround s 0 5 10 15
  let s := qround s 1 6 11 12
  let s := qround s 2 7 8 13
  qround s 3 4 9 14

/-- The state of RFC 8439 §2.3: `constants | key | counter | nonce`.

Words 4 to 11 read the key, and words 13 to 15 the nonce, four bytes each, little-endian. -/
def initialState (key : List UInt8) (counter : Nat) (nonce : List UInt8) : State :=
  fun i =>
    if i.val < 4 then [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574].getD i.val 0
    else if i.val < 12 then leNum ((key.drop (4 * (i.val - 4))).take 4)
    else if i.val = 12 then counter
    else leNum ((nonce.drop (4 * (i.val - 13))).take 4)

/-- The ChaCha20 block function of RFC 8439 §2.3.1.

Ten inner blocks, the initial state added word by word, and the words serialized little-endian. -/
def block (key : List UInt8) (counter : Nat) (nonce : List UInt8) : List UInt8 :=
  let state := initialState key counter nonce
  -- `for i = 1 upto 10: inner_block(working_state)`.
  let working := Nat.repeat innerBlock 10 state
  -- `state += working_state`, then `serialized_block = serialize(state)`.
  (List.finRange 16).flatMap fun i => leBytes 4 (add (state i) (working i))

/-- ChaCha20 encryption of RFC 8439 §2.4.1.

Block `j` of the key stream has the counter `counter + j`, and the text is XORed with the stream.

The last block is cut to the length of the text, as the pseudocode does for a partial block. -/
def encrypt (key : List UInt8) (counter : Nat) (nonce : List UInt8) (plaintext : List UInt8) :
    List UInt8 :=
  let stream := (List.range ((plaintext.length + 63) / 64)).flatMap fun j =>
    block key (counter + j) nonce
  List.zipWith (· ^^^ ·) plaintext stream

/-- `clamp(r)` of RFC 8439 §2.5.1: `r &= 0x0ffffffc0ffffffc0ffffffc0fffffff`. -/
def clamp (r : Nat) : Nat :=
  r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- `poly1305_mac(msg, key)` of RFC 8439 §2.5.1. -/
def poly1305Mac (msg key : List UInt8) : List UInt8 :=
  -- `r = le_bytes_to_num(key[0..15])`, clamped, and `s = le_bytes_to_num(key[16..31])`.
  let r := clamp (leNum (key.take 16))
  let s := leNum ((key.drop 16).take 16)
  let p := 2 ^ 130 - 5
  -- `for i = 1 upto ceil(msg length in bytes / 16)`.
  let a := (List.range ((msg.length + 15) / 16)).foldl (fun a i =>
    -- `n = le_bytes_to_num(msg[((i-1)*16)..(i*16)] | [0x01])`.
    let n := leNum ((msg.drop (16 * i)).take 16 ++ [0x01])
    -- `a += n; a = (r * a) % p`.
    (r * (a + n)) % p) 0
  -- `a += s`, and the tag is `num_to_16_le_bytes(a)`, the 16 low bytes of `a`.
  leBytes 16 (a + s)

/-- `poly1305_key_gen(key, nonce)` of RFC 8439 §2.6.1: the first 32 bytes of block 0. -/
def poly1305KeyGen (key nonce : List UInt8) : List UInt8 :=
  (block key 0 nonce).take 32

/-- `pad16(x)` of RFC 8439 §2.8.1: no bytes for an aligned length, else zeros up to 16. -/
def pad16 (x : List UInt8) : List UInt8 :=
  if x.length % 16 = 0 then [] else List.replicate (16 - x.length % 16) 0

/-- The MAC data of RFC 8439 §2.8.1: the padded AAD, the padded ciphertext and both lengths. -/
def macData (aad ciphertext : List UInt8) : List UInt8 :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext ++ leBytes 8 aad.length ++
    leBytes 8 ciphertext.length

/-- `chacha20_aead_encrypt(aad, key, iv, constant, plaintext)` of RFC 8439 §2.8.1.

The nonce is `constant | iv`, and the result is the ciphertext and the tag. -/
def aeadEncrypt (aad key nonce plaintext : List UInt8) : List UInt8 × List UInt8 :=
  let otk := poly1305KeyGen key nonce
  let ciphertext := encrypt key 1 nonce plaintext
  (ciphertext, poly1305Mac (macData aad ciphertext) otk)

/-- Decryption of RFC 8439 §2.8: the tag is checked, then the ciphertext decrypted.

It gives nothing when the tag differs. -/
def aeadDecrypt (aad key nonce ciphertext tag : List UInt8) : Option (List UInt8) :=
  let otk := poly1305KeyGen key nonce
  if poly1305Mac (macData aad ciphertext) otk = tag then some (encrypt key 1 nonce ciphertext)
  else none

end Spec

/-! ## Words and the quarter round -/

/-- The left roll of the code is the roll of the model, for a shift from 1 to 31. -/
theorem toNat_rotl32 (x s : UInt32) (h0 : 0 < s.toNat) (h32 : s.toNat < 32) :
    (Base.rotl32 x s).toNat = Spec.roll x.toNat s.toNat := by
  have hx := x.toNat_lt
  have hs : (32 - s).toNat = 32 - s.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    rfl
  simp only [Base.rotl32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, hs,
    Spec.roll]
  rw [Nat.mod_eq_of_lt (a := s.toNat) (by omega), Nat.mod_eq_of_lt (a := 32 - s.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have two : (2 : Nat) ^ 32 = 2 ^ s.toNat * 2 ^ (32 - s.toNat) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  -- The shifted word keeps its low `32 - s` bits, above the `s` bits that come back.
  have low : x.toNat * 2 ^ s.toNat % 2 ^ 32 = 2 ^ s.toNat * (x.toNat % 2 ^ (32 - s.toNat)) := by
    rw [two, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left]
  have high : x.toNat / 2 ^ (32 - s.toNat) < 2 ^ s.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← two]
    exact hx
  rw [low, Nat.two_pow_add_eq_or_of_lt high]

/-- The quarter round of the code is the quarter round of the model, RFC 8439 §2.1. -/
theorem quarterRound_eq_spec (a b c d : UInt32) :
    ((quarterRound a b c d).1.toNat, (quarterRound a b c d).2.1.toNat,
        (quarterRound a b c d).2.2.1.toNat, (quarterRound a b c d).2.2.2.toNat) =
      Spec.quarterRound a.toNat b.toNat c.toNat d.toNat := by
  simp only [quarterRound, Spec.quarterRound, Spec.add, UInt32.toNat_add, UInt32.toNat_xor,
    toNat_rotl32 _ 16 (by decide) (by decide), toNat_rotl32 _ 12 (by decide) (by decide),
    toNat_rotl32 _ 8 (by decide) (by decide), toNat_rotl32 _ 7 (by decide) (by decide)]
  rfl

/-! ## The state and the block -/

/-- The state of the code as a state of the model, word by word. -/
def toSpec (s : State) : Spec.State :=
  fun i => s[i].toNat

/-- A quarter round on the state of the code is the model's `QUARTERROUND`, RFC 8439 §2.2. -/
theorem toSpec_quarterRoundState (s : State) (a b c d : Fin 16) :
    toSpec (quarterRoundState s a b c d) = Spec.qround (toSpec s) a b c d := by
  have h := quarterRound_eq_spec s[a] s[b] s[c] s[d]
  funext i
  simp only [quarterRoundState, toSpec, Spec.qround, Fin.getElem_fin, Vector.getElem_set,
    Fin.val_inj, eq_comm (a := i)] at h ⊢
  rw [← h]
  repeat' split
  all_goals rfl

/-- A double round of the code is the model's `inner_block`, RFC 8439 §2.3.1. -/
theorem toSpec_doubleRound (s : State) : toSpec (doubleRound s) = Spec.innerBlock (toSpec s) := by
  simp only [doubleRound, Spec.innerBlock, toSpec_quarterRoundState]

/-- `n` double rounds of the code are `n` inner blocks of the model. -/
theorem toSpec_foldl_doubleRound (s : State) (n : Nat) :
    toSpec ((List.range n).foldl (fun s _ => doubleRound s) s) =
      Nat.repeat Spec.innerBlock n (toSpec s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toSpec_doubleRound,
      ih]
    rfl

/-! ## Bytes and numbers -/

/-- Entry `i` of pieces of `k` values each, joined, is entry `i % k` of piece `i / k`. -/
private theorem getElem?_flatMap_div_mod {α β : Type} {f : β → List α} {k : Nat} (pos : 0 < k)
    {l : List β} (lengths : ∀ b ∈ l, (f b).length = k) (i : Nat) :
    (l.flatMap f)[i]? = l[i / k]?.bind fun b => (f b)[i % k]? := by
  have h := Base.getElem?_flatMap_mul_add (Nat.mod_lt i pos) lengths (i / k)
  rwa [Nat.div_add_mod] at h

/-- The model writes `n` bytes. -/
theorem Spec.length_leBytes : ∀ (n x : Nat), (Spec.leBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [Spec.leBytes, Spec.length_leBytes n]

/-- Byte `k` of the model's encoding is the quotient by `256 ^ k`, cut to a byte. -/
theorem Spec.getElem?_leBytes : ∀ (n x k : Nat),
    (Spec.leBytes n x)[k]? = if k < n then some (UInt8.ofNat (x / 256 ^ k)) else none
  | 0, _, k => by simp [Spec.leBytes]
  | n + 1, x, 0 => by
    simp only [Spec.leBytes, List.getElem?_cons_zero, Nat.pow_zero, Nat.div_one, Nat.toUInt8]
    rw [ite_eq_left (by omega), ← UInt8.ofNat_mod_size (x := x)]
  | n + 1, x, k + 1 => by
    simp only [Spec.leBytes, List.getElem?_cons_succ, Spec.getElem?_leBytes n (x / 256) k,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
    split <;> split <;> first | rfl | omega

/-- The code's little-endian encoding is the model's. -/
theorem toList_toLE (n x : Nat) : (Base.ByteOrder.toLE n x).toList = Spec.leBytes n x := by
  apply List.ext_getElem?
  intro k
  rw [Spec.getElem?_leBytes, Vector.getElem?_toList, Base.ByteOrder.toLE_eq_div]
  split
  · simp [*]
  · simp [*]

/-- The model reads a byte string as the code's fold from the last byte down. -/
theorem Spec.leNum_eq_foldr (l : List UInt8) :
    Spec.leNum l = l.foldr (fun byte acc => byte.toNat + 256 * acc) 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [Spec.leNum, ih]

/-- The code's little-endian reading is the model's. -/
theorem ofLE_eq_leNum {n : Nat} (v : Vector UInt8 n) :
    Base.ByteOrder.ofLE v = Spec.leNum v.toList := by
  rw [Base.ByteOrder.ofLE_eq_foldr, Spec.leNum_eq_foldr]

/-- A byte appended after `l` adds its value times `256` to the power of the length of `l`. -/
theorem Spec.leNum_append_singleton (l : List UInt8) (b : UInt8) :
    Spec.leNum (l ++ [b]) = Spec.leNum l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [Spec.leNum]
  | cons c l ih =>
    simp only [List.cons_append, Spec.leNum, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ l.length)]
    omega

/-- An OR with a multiple of `2 ^ k` adds it, when the other number is below `2 ^ k`. -/
private theorem or_mul_two_pow {a : Nat} (b k : Nat) (h : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

/-- Four bytes read as a word are the model's number of those bytes, RFC 8439 §2.3. -/
theorem toNat_uint32OfBytes (b0 b1 b2 b3 : UInt8) :
    (Base.uint32OfBytes b0 b1 b2 b3).toNat = Spec.leNum [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [Base.uint32OfBytes, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.shiftLeft_eq, show UInt32.toNat 8 % 32 = 8 from rfl,
    show UInt32.toNat 16 % 32 = 16 from rfl, show UInt32.toNat 24 % 32 = 24 from rfl]
  -- The four bytes fill disjoint bits, so each OR is a sum.
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    or_mul_two_pow (a := b0.toNat) _ 8 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8) _ 16 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) _ 24 (by omega)]
  simp only [Spec.leNum]
  omega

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
    Spec.leNum ((v.toList.drop m).take 4) =
      (Base.uint32OfBytes (v[m]'(by omega)) (v[m + 1]'(by omega)) (v[m + 2]'(by omega))
        (v[m + 3]'(by omega))).toNat := by
  rw [take_four_drop _ _ (by simp; omega), toNat_uint32OfBytes]
  simp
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
      Spec.initialState key.toList counter.toNat nonce.toList := by
  funext ⟨i, hi⟩
  simp only [toSpec, Spec.initialState, Fin.getElem_fin, getElem_initialState _ _ _ _ hi]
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
    (serializeState w).toList = (List.finRange 16).flatMap fun j => Spec.leBytes 4 w[j].toNat := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_flatMap_div_mod (k := 4) (by decide) (fun _ _ => Spec.length_leBytes _ _)]
  by_cases hi : i < 64
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, getElem_serializeState,
      List.getElem?_eq_getElem (by simp; omega)]
    simp [Spec.getElem?_leBytes, show i % 4 < 4 by omega]
  · rw [Vector.getElem?_toList, Vector.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-- The block of the code is the model's block, for every key, counter and nonce, RFC 8439 §2.3. -/
theorem block_eq_spec (key : Key) (counter : UInt32) (nonce : Nonce) :
    (block key counter nonce).toList = Spec.block key.toList counter.toNat nonce.toList := by
  have rounds := toSpec_foldl_doubleRound (initialState key counter nonce) 10
  rw [toSpec_initialState] at rounds
  -- Ten double rounds of the code are ten inner blocks of the model.
  unfold block Spec.block
  rw [toList_serializeState]
  simp only []
  refine congrArg (fun g => List.flatMap g (List.finRange 16)) (funext fun j => ?_)
  refine congrArg (Spec.leBytes 4) ?_
  have r := congrFun rounds j
  simp only [toSpec, Fin.getElem_fin] at r
  rw [Fin.getElem_fin, Vector.getElem_zipWith, UInt32.toNat_add, r, ← toSpec_initialState]
  simp only [toSpec, Fin.getElem_fin, Spec.add, Nat.add_comm]

/-! ## The cipher -/

/-- The model's block has 64 bytes. -/
theorem Spec.length_block (key : List UInt8) (counter : Nat) (nonce : List UInt8) :
    (Spec.block key counter nonce).length = 64 := by
  unfold Spec.block
  rw [Base.length_flatMap_eq_mul (k := 4) (fun _ _ => Spec.length_leBytes _ _)]
  simp

/-- Byte `j` of the model's ciphertext is byte `j` of the text XOR byte `j % 64` of a block.

That block is block `j / 64` of the stream, with the counter `counter + j / 64`. -/
theorem Spec.getElem?_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8)
    (j : Nat) :
    (Spec.encrypt key counter nonce plaintext)[j]? =
      plaintext[j]?.bind fun p =>
        (Spec.block key (counter + j / 64) nonce)[j % 64]?.map (p ^^^ ·) := by
  unfold Spec.encrypt
  rw [List.getElem?_zipWith, getElem?_flatMap_div_mod (k := 64) (by decide)
    (fun _ _ => Spec.length_block _ _ _)]
  by_cases hj : j < plaintext.length
  · rw [List.getElem?_eq_getElem hj, List.getElem?_range (by omega)]
    simp only [Option.bind_some]
    cases (Spec.block key (counter + j / 64) nonce)[j % 64]? <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The model's ciphertext has the length of the text. -/
theorem Spec.length_encrypt (key : List UInt8) (counter : Nat) (nonce plaintext : List UInt8) :
    (Spec.encrypt key counter nonce plaintext).length = plaintext.length := by
  unfold Spec.encrypt
  rw [List.length_zipWith,
    Base.length_flatMap_eq_mul (k := 64) (fun _ _ => Spec.length_block _ _ _)]
  simp
  omega

/-- A byte within a string reads as itself. -/
private theorem byteAtOrZero_of_lt {b : ByteArray} {j : Nat} (h : j < b.size) :
    Base.byteAtOrZero b j = b[j] := by
  simp [Base.byteAtOrZero, h]

/-- The cipher accepts exactly within the counter bound, and then gives the model's ciphertext.

That holds for every key, counter, nonce and text, RFC 8439 §2.4. -/
theorem crypt_eq_ok_iff_spec (key : Key) (counter : UInt32) (nonce : Nonce)
    (input output : ByteArray) :
    crypt key counter nonce input = .ok output ↔
      counter.toNat + (input.size + 63) / 64 ≤ 2 ^ 32 ∧
        output.data.toList =
          Spec.encrypt key.toList counter.toNat nonce.toList input.data.toList := by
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
    rw [Spec.getElem?_encrypt]
    by_cases hj : j < input.size
    · have hb := bytes j hj
      rw [byteAtOrZero_of_lt (by omega), byteAtOrZero_of_lt hj] at hb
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
      rw [Spec.length_encrypt] at this
      simpa using this
    refine ⟨size, fun j hj => ?_⟩
    have hb := congrArg (·[j]?) listed
    simp only [Spec.getElem?_encrypt] at hb
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (show j < output.size by omega),
        Array.getElem?_toList,
        Array.getElem?_eq_getElem hj, Option.bind_some,
        ← counterOf j hj, ← block_eq_spec, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (Nat.mod_lt _ (by decide)), Option.map_some] at hb
    rw [byteAtOrZero_of_lt (by omega), byteAtOrZero_of_lt hj]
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
theorem clampR_eq_spec (key : Key) : clampR key = Spec.clamp (Spec.leNum (key.toList.take 16)) := by
  have := toList_ofFn_offset key 0 (by decide)
  simp only [Nat.zero_add, List.drop_zero] at this
  rw [clampR, Spec.clamp, ofLE_eq_leNum, this]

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
        (Spec.clamp (Spec.leNum (key.toList.take 16)) *
          (a + Spec.leNum ((message.data.toList.drop (16 * i)).take 16 ++ [0x01]))) %
            (2 ^ 130 - 5)) 0 := by
  unfold poly1305Accumulator
  rw [clampR_eq_spec]
  simp only [Array.length_toList, ByteArray.size_data]
  congr 1
  funext a i
  rw [Spec.leNum_append_singleton, ofLE_eq_leNum]
  simp only [Vector.toList_mk, chunk_toList]
  have hsize : (message.extract (16 * i) (16 * i + 16)).size =
      ((message.data.toList.drop (16 * i)).take 16).length := by
    rw [← chunk_toList]; simp; omega
  rw [hsize]
  simp [Nat.mul_comm]

/-- Poly1305 of the code is the model's `poly1305_mac`, for every key and message. -/
theorem poly1305_eq_spec (key : Key) (message : ByteArray) :
    (poly1305 key message).toList = Spec.poly1305Mac message.data.toList key.toList := by
  unfold poly1305 Spec.poly1305Mac
  rw [toList_toLE, poly1305Accumulator_eq_spec, ofLE_eq_leNum,
    toList_ofFn_offset key 16 (by decide)]

/-! ## The AEAD -/

/-- The one-time key of the code is the model's `poly1305_key_gen`, RFC 8439 §2.6.1. -/
theorem poly1305Key_eq_spec (key : Key) (nonce : Nonce) :
    (poly1305Key key nonce).toList = Spec.poly1305KeyGen key.toList nonce.toList := by
  unfold poly1305Key Spec.poly1305KeyGen
  rw [← show (0 : UInt32).toNat = 0 from rfl, ← block_eq_spec]
  apply List.ext_getElem?
  intro k
  rw [Vector.getElem?_toList, List.getElem?_take, Vector.getElem?_toList]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk]

/-- The padding of the code is the model's `pad16`, RFC 8439 §2.8.1. -/
theorem pad16_eq_spec (bytes : ByteArray) :
    (pad16 bytes).data.toList = Spec.pad16 bytes.data.toList := by
  unfold pad16 Spec.pad16
  simp only [Array.toList_replicate, Array.length_toList, ByteArray.size_data]
  split
  · rename_i h
    rw [h]
    rfl
  · congr 1
    omega

/-- The MAC data of the code is the model's, RFC 8439 §2.8.1. -/
theorem macData_eq_spec (aad ciphertext : ByteArray) :
    (macData aad ciphertext).data.toList = Spec.macData aad.data.toList ciphertext.data.toList := by
  simp only [macData, Spec.macData, ByteArray.data_append, Array.toList_append, pad16_eq_spec,
    Base.bytesOfVector, Vector.toList_toArray, toList_toLE, Array.length_toList,
    ByteArray.size_data]

/-- Two byte strings with one list of bytes are one string. -/
private theorem eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  simp only [ByteArray.mk.injEq]
  exact Array.toList_inj.mp h

/-- The AEAD accepts exactly within the limits of RFC 8439 §2.8, and then gives the model's output.

That holds for every key, nonce, AAD and plaintext: the ciphertext and the tag are the model's. -/
theorem encrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) :
    encrypt key nonce aad plaintext = .ok (ciphertext, tag) ↔
      aad.size < 2 ^ 64 ∧ plaintext.size ≤ (2 ^ 32 - 1) * 64 ∧
        (ciphertext.data.toList, tag.toList) =
          Spec.aeadEncrypt aad.data.toList key.toList nonce.toList plaintext.data.toList := by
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
    have listed : c.data.toList = Spec.encrypt key.toList 1 nonce.toList plaintext.data.toList :=
      ((crypt_eq_ok_iff_spec key 1 nonce plaintext c).mp hc).2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Spec.aeadEncrypt]
    rw [← listed, ← macData_eq_spec, ← poly1305Key_eq_spec, ← poly1305_eq_spec]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, rfl, rfl⟩
    · rintro ⟨-, -, hc', ht⟩
      have := eq_of_toList hc'
      subst this
      exact ⟨rfl, (Vector.toList_inj.mp ht).symm⟩

/-- Decryption returns a plaintext exactly when the model returns it, within the limits of §2.8.

That holds for every key, nonce, AAD, ciphertext and tag, RFC 8439 §2.8. -/
theorem decrypt_eq_ok_iff_spec (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray)
    (tag : Tag) (plaintext : ByteArray) :
    decrypt key nonce aad ciphertext tag = .ok plaintext ↔
      aad.size < 2 ^ 64 ∧ ciphertext.size ≤ (2 ^ 32 - 1) * 64 ∧
        Spec.aeadDecrypt aad.data.toList key.toList nonce.toList ciphertext.data.toList
          tag.toList = some plaintext.data.toList := by
  unfold decrypt checkLengths
  by_cases ha : aad.size ≥ 2 ^ 64
  · simp only [ha, ite_true, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  by_cases hp : ciphertext.size > (2 ^ 32 - 1) * 64
  · simp only [ha, hp, ite_true, ite_false, bind, Except.bind, reduceCtorEq, false_iff]
    omega
  simp only [ha, hp, ite_false, bind, Except.bind, Spec.aeadDecrypt]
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
