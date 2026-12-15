module

public import EthLib.Cryptography.Proofs.Models.Octets

/-!
# ChaCha20 and Poly1305 as RFC 8439 writes them

The model follows [RFC 8439][rfc] §§2.1 to 2.6 and 2.8, with no limit on the counter or the lengths.

It imports nothing from the implementation.

It reads and writes numbers with the octets of the models, least significant byte first.

They are `le_bytes_to_num` and `num_to_16_le_bytes` of §2.5.1, and the `+` of words of §2.1.

[rfc]: https://www.rfc-editor.org/rfc/rfc8439#section-2
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc8439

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

/-- The ChaCha state of RFC 8439 §2.2: sixteen words, word `i` at `s i`.

A word is a natural number, below `2^32` whenever the counter is. -/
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

/-- The state of RFC 8439 §2.3.1: `constants | key | counter | nonce`.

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

The last block is cut to the length of the text, as the pseudocode does for a partial block.

The counter does not wrap at `2^32`, so the model follows the RFC only within its limit. -/
def encrypt (key : List UInt8) (counter : Nat) (nonce : List UInt8) (plaintext : List UInt8) :
    List UInt8 :=
  let stream := (List.range ((plaintext.length + 63) / 64)).flatMap fun j =>
    block key (counter + j) nonce
  List.zipWith (· ^^^ ·) plaintext stream

/-- `clamp(r)` of RFC 8439 §2.5.1: `r &= 0x0ffffffc0ffffffc0ffffffc0fffffff`. -/
def clamp (r : Nat) : Nat :=
  r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- `poly1305_mac(msg, key)` of RFC 8439 §2.5.1.

It works over natural numbers modulo `2^130 - 5`, one 16-byte chunk at a time. -/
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

/-- `pad16(x)` of RFC 8439 §2.8.1.

It gives no bytes for an aligned length, else zeros up to the next multiple of 16. -/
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

end EthLib.Cryptography.Models.Rfc8439
