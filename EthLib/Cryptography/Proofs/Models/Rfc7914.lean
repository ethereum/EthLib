module

/-!
# scrypt as RFC 7914 writes it

The model follows [RFC 7914][rfc] §§3 to 6, and leaves out §7 (ASN.1) and the vectors of §§8 to 13.

It imports nothing from the implementation, and takes HMAC-SHA-256 as the parameter `prf`.

It writes PBKDF2 from [RFC 8018 §5.2][pbkdf2], for the one iteration that §6 uses.

It reads the Salsa20/8 words little-endian, by [§8 of the Salsa20 spec][salsa], which §3 cites.

The model itself has no bound on `N`, `r`, `p` or `dkLen`; the theorems on the code carry them.

[rfc]: https://www.rfc-editor.org/rfc/rfc7914#section-3
[pbkdf2]: https://www.rfc-editor.org/rfc/rfc8018#section-5.2
[salsa]: https://cr.yp.to/snuffle/spec.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Models.Rfc7914

/-- The number that octets encode, least significant octet first. -/
def leNum : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNum bs

/-- The `n` low octets of a number, least significant first. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => (x % 256).toUInt8 :: leBytes n (x / 256)

/-- The exclusive or of two octet strings, octet by octet. -/
def xorOctets (a b : List UInt8) : List UInt8 :=
  List.zipWith (· ^^^ ·) a b

/-- Block `i` of 64 octets of an octet string. -/
def block64 (b : List UInt8) (i : Nat) : List UInt8 :=
  (b.drop (64 * i)).take 64

/-! ## Salsa20/8 Core, §3 -/

/-- Addition of two 32-bit words, the `+` of `uint32` in the C code of §3. -/
def add (a b : Nat) : Nat :=
  (a + b) % 2 ^ 32

/-- `R(a, b)` of §3: `((a) << (b)) | ((a) >> (32 - (b)))` on a 32-bit word.

The left shift of a `uint32` keeps the low 32 bits, and the two parts fill disjoint bits.

So their OR is their sum. -/
def R (a b : Nat) : Nat :=
  a * 2 ^ b % 2 ^ 32 + a / 2 ^ (32 - b)

/-- The array `x[16]` of §3: sixteen words, word `i` at `x i`. -/
abbrev State := Fin 16 → Nat

/-- One line `x[t] ^= R(x[a] + x[b], s)` of §3; the other words stay. -/
def step (x : State) (t a b : Fin 16) (s : Nat) : State :=
  fun i => if i = t then x t ^^^ R (add (x a) (x b)) s else x i

/-- The body of the loop of §3: the 32 lines, in order. -/
def doubleRound (x : State) : State :=
  let x := step x 4 0 12 7
  let x := step x 8 4 0 9
  let x := step x 12 8 4 13
  let x := step x 0 12 8 18
  let x := step x 9 5 1 7
  let x := step x 13 9 5 9
  let x := step x 1 13 9 13
  let x := step x 5 1 13 18
  let x := step x 14 10 6 7
  let x := step x 2 14 10 9
  let x := step x 6 2 14 13
  let x := step x 10 6 2 18
  let x := step x 3 15 11 7
  let x := step x 7 3 15 9
  let x := step x 11 7 3 13
  let x := step x 15 11 7 18
  let x := step x 1 0 3 7
  let x := step x 2 1 0 9
  let x := step x 3 2 1 13
  let x := step x 0 3 2 18
  let x := step x 6 5 4 7
  let x := step x 7 6 5 9
  let x := step x 4 7 6 13
  let x := step x 5 4 7 18
  let x := step x 11 10 9 7
  let x := step x 8 11 10 9
  let x := step x 9 8 11 13
  let x := step x 10 9 8 18
  let x := step x 12 15 14 7
  let x := step x 13 12 15 9
  let x := step x 14 13 12 13
  step x 15 14 13 18

/-- Salsa20/8 Core of §3 on 64 octets.

Word `i` of `in` is octets `4 i` to `4 i + 3`, least significant first, by §8 of the Salsa20 spec.

`for (i = 8;i > 0;i -= 2)` runs the body four times, and `out[i] = x[i] + in[i]`. -/
def salsa (T : List UInt8) : List UInt8 :=
  let input : State := fun i => leNum ((T.drop (4 * i.val)).take 4)
  let x := Nat.repeat doubleRound 4 input
  (List.finRange 16).flatMap fun i => leBytes 4 (add (x i) (input i))

/-! ## scryptBlockMix, §4 -/

/-- `Y[i]` of §4, step 2, from `X = B[2 * r - 1]` of step 1.

Each pass sets `T = X xor B[i]`, `X = Salsa (T)` and `Y[i] = X`. -/
def blockMixY (r : Nat) (B : List UInt8) : Nat → List UInt8
  | 0 => salsa (xorOctets (block64 B (2 * r - 1)) (block64 B 0))
  | i + 1 => salsa (xorOctets (blockMixY r B i) (block64 B (i + 1)))

/-- scryptBlockMix of §4: `B' = (Y[0], Y[2], ..., Y[2 * r - 2], Y[1], Y[3], ..., Y[2 * r - 1])`. -/
def blockMix (r : Nat) (B : List UInt8) : List UInt8 :=
  (List.range r).flatMap (fun k => blockMixY r B (2 * k)) ++
    (List.range r).flatMap (fun k => blockMixY r B (2 * k + 1))

/-! ## scryptROMix, §5 -/

/-- `Integerify (B[0] ... B[2 * r - 1])` of §5: `B[2 * r - 1]` read as a little-endian integer. -/
def integerify (r : Nat) (X : List UInt8) : Nat :=
  leNum (block64 X (2 * r - 1))

/-- Step 2 of §5, `count` passes of `V[i] = X` then `X = scryptBlockMix (X)`.

It returns the stored values `V` in order, and the last `X`. -/
def romixFill (r : Nat) : Nat → List UInt8 → List (List UInt8) × List UInt8
  | 0, X => ([], X)
  | count + 1, X =>
    let rest := romixFill r count (blockMix r X)
    (X :: rest.1, rest.2)

/-- Step 3 of §5, `count` passes of `j = Integerify (X) mod N`.

Each pass then sets `T = X xor V[j]` and `X = scryptBlockMix (T)`. -/
def romixRead (r N : Nat) (V : List (List UInt8)) : Nat → List UInt8 → List UInt8
  | 0, X => X
  | count + 1, X =>
    romixRead r N V count (blockMix r (xorOctets X (V.getD (integerify r X % N) [])))

/-- scryptROMix of §5: steps 1 and 2 fill `V` from `X = B`, step 3 reads it, step 4 returns `X`. -/
def romix (r N : Nat) (B : List UInt8) : List UInt8 :=
  let filled := romixFill r N B
  romixRead r N filled.1 N filled.2

/-! ## scrypt, §6 -/

/-- `INT (i)` of RFC 8018 §5.2: four octets of `i`, most significant first. -/
def int4 (i : Nat) : List UInt8 :=
  (leBytes 4 i).reverse

/-- PBKDF2 of RFC 8018 §5.2 with one iteration and a pseudorandom function of 32 octets.

With `c = 1`, block `T_i` is `U_1 = PRF (P, S || INT (i))`, for `i` up to `l = CEIL (dkLen / 32)`.

`DK` is the first `dkLen` octets of `T_1 || ... || T_l`. -/
def pbkdf2One (prf : List UInt8 → List UInt8 → List UInt8) (P S : List UInt8) (dkLen : Nat) :
    List UInt8 :=
  ((List.range ((dkLen + 31) / 32)).flatMap fun k => prf P (S ++ int4 (k + 1))).take dkLen

/-- scrypt of §6, with HMAC-SHA-256 as `prf`.

Step 1 expands `P` and `S` to `p` blocks of `128 * r` octets.

Step 2 applies scryptROMix to each block, and step 3 takes PBKDF2 of `P` with them as salt. -/
def scrypt (prf : List UInt8 → List UInt8 → List UInt8) (P S : List UInt8)
    (N r p dkLen : Nat) : List UInt8 :=
  let B := pbkdf2One prf P S (p * 128 * r)
  let mixed := (List.range p).flatMap fun i => romix r N ((B.drop (128 * r * i)).take (128 * r))
  pbkdf2One prf P mixed dkLen

end EthLib.Cryptography.Models.Rfc7914
