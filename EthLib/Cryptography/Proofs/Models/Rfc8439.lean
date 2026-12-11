module

/-!
# ChaCha20 and Poly1305 as RFC 8439 writes them

The source is [RFC 8439][rfc]:

- sections 2.1 to 2.4 define the quarter round, the block function and the cipher;
- section 2.5 defines Poly1305, and section 2.6 its one-time key;
- section 2.8 defines the AEAD construction.

Words are natural numbers below `2^32`, and the state is a function of the index of a word.

Poly1305 works over natural numbers modulo `2^130 - 5`, one 16-byte chunk at a time.

The model has no limit on the counter or on the lengths.

It imports nothing from the implementation, and it reads and writes numbers itself.

It is a model, so it lives in the proof library and no specification imports it.

[rfc]: https://www.rfc-editor.org/rfc/rfc8439#section-2
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc8439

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

/-- `chacha20_aead_encrypt` of RFC 8439 §2.8.1, with the nonce `constant | iv` given whole.

The result is the ciphertext and the tag. -/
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

/-! ## Bytes and numbers -/

/-- The encoding of a number has `n` bytes. -/
theorem length_leBytes : ∀ (n x : Nat), (leBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [leBytes, length_leBytes n]

/-- Byte `k` of the encoding is the quotient by `256 ^ k`, cut to a byte. -/
theorem getElem?_leBytes : ∀ (n x k : Nat),
    (leBytes n x)[k]? = if k < n then some (UInt8.ofNat (x / 256 ^ k)) else none
  | 0, _, k => by simp [leBytes]
  | n + 1, x, 0 => by
    simp only [leBytes, List.getElem?_cons_zero, Nat.pow_zero, Nat.div_one, Nat.toUInt8]
    rw [ite_eq_left (by omega), ← UInt8.ofNat_mod_size (x := x)]
  | n + 1, x, k + 1 => by
    simp only [leBytes, List.getElem?_cons_succ, getElem?_leBytes n (x / 256) k,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
    split <;> split <;> first | rfl | omega

/-- A byte string reads as a fold from its last byte down. -/
theorem leNum_eq_foldr (l : List UInt8) :
    leNum l = l.foldr (fun byte acc => byte.toNat + 256 * acc) 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [leNum, ih]

/-- A byte appended after `l` adds its value times `256` to the power of the length of `l`. -/
theorem leNum_append_singleton (l : List UInt8) (b : UInt8) :
    leNum (l ++ [b]) = leNum l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [leNum]
  | cons c l ih =>
    simp only [List.cons_append, leNum, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ l.length)]
    omega

end EthLib.Cryptography.Models.Rfc8439
