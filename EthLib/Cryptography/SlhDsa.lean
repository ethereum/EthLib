module

public import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# `Cryptography.SlhDsa`

Parametric stateless hash-based signature verification covering:

- NIST FIPS 205 pure `SLH-DSA-SHAKE` (`128s`, `128f`, `192s`, `192f`, `256s`, `256f`), and
- Ethereum `leanSPHINCS-160-v1` (WOTS+C over Keccak-256).

Sources:
- [NIST FIPS 205](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.205.pdf)
- `ethereum/lean-sphincs` normative specification (`formal/Scheme/Spec.lean`, commit `d06a1ad1`).
-/

@[expose] public section

namespace EthLib.Cryptography.SlhDsa

open EthLib.Cryptography.Hash.Keccak

/-- Primary parameters for a FIPS 205 SLH-DSA-SHAKE parameter set (§5, Table 2). -/
structure Params where
  n : Nat
  h : Nat
  d : Nat
  a : Nat
  k : Nat
  lgW : Nat
  deriving DecidableEq, Repr

/-- Number of octets needed to hold `bits` bits (`⌈bits / 8⌉`). -/
def octets (bits : Nat) : Nat := (bits + 7) / 8

/-- Per-XMSS-tree height `h' = h / d`. -/
def Params.hp (p : Params) : Nat := p.h / p.d

/-- WOTS+ message chain count `len1 = ⌈8n / lg_w⌉`. -/
def Params.len1 (p : Params) : Nat := (8 * p.n + p.lgW - 1) / p.lgW

/-- WOTS+ checksum chain count `len2 = ⌊log_w(len1 · (w - 1))⌋ + 1`. -/
def Params.len2 (p : Params) : Nat := (p.len1 * (2 ^ p.lgW - 1)).log2 / p.lgW + 1

/-- Total WOTS+ chains `len = len1 + len2`. -/
def Params.len (p : Params) : Nat := p.len1 + p.len2

/-- Message digest length `m` in bytes (FIPS 205 §9). -/
def Params.m (p : Params) : Nat :=
  octets (p.k * p.a) + octets (p.h - p.hp) + octets p.hp

/-- Signature length in bytes (FIPS 205 Fig. 17). -/
def Params.sigBytes (p : Params) : Nat :=
  (1 + p.k * (p.a + 1) + p.h + p.d * p.len) * p.n

/-- FIPS 205 Table 2 SHAKE parameter sets (`128s`, `128f`, `192s`, `192f`, `256s`, `256f`). -/
def standard : List Params :=
  [⟨16, 63, 7, 12, 14, 4⟩,
   ⟨16, 66, 22, 6, 33, 4⟩,
   ⟨24, 63, 7, 14, 17, 4⟩,
   ⟨24, 66, 22, 8, 33, 4⟩,
   ⟨32, 64, 8, 14, 22, 4⟩,
   ⟨32, 68, 17, 9, 35, 4⟩]

def shake128s : Params := ⟨16, 63, 7, 12, 14, 4⟩
def shake128f : Params := ⟨16, 66, 22, 6, 33, 4⟩
def shake192s : Params := ⟨24, 63, 7, 14, 17, 4⟩
def shake192f : Params := ⟨24, 66, 22, 8, 33, 4⟩
def shake256s : Params := ⟨32, 64, 8, 14, 22, 4⟩
def shake256f : Params := ⟨32, 68, 17, 9, 35, 4⟩

/-- Standardized FIPS 205 SHAKE parameter set predicate. -/
def Params.valid (p : Params) : Prop := p ∈ standard

/-- Verification profile: either a standardized FIPS 205 SHAKE set or `leanSPHINCS-160-v1`. -/
inductive Profile where
  | fips (p : Params) (valid : p.valid)
  | lean160

/-- All seven supported verification profiles. -/
def profiles : List Profile :=
  (standard.attach.map fun p => Profile.fips p.1 p.2) ++ [.lean160]

/-- Unified verification traversal parameters shared across FIPS 205 SHAKE and `leanSPHINCS-160`. -/
structure Plan where
  n : Nat
  hs : List Nat
  a : Nat
  k : Nat
  chains : Nat
  mb : Nat
  treeBits : Nat
  leafBits : Nat
  sigBytes : Nat
  plusC : Bool
  deriving DecidableEq, Repr

/-- Lower a profile to its verification plan. -/
def plan : Profile → Plan
  | .fips p _ =>
    ⟨p.n, List.replicate p.d p.hp, p.a, p.k, p.len, p.m,
     p.h - p.hp, p.hp, p.sigBytes, false⟩
  | .lean160 =>
    ⟨20, [5, 5, 20], 10, 17, 40, 32, 25, 5, 6772, true⟩

/-- Domain-separation prefix (`0x00`, context length byte, and context bytes). -/
def Plan.frame (p : Plan) : List UInt8 :=
  if p.plusC then [0, 18] ++ "leanSPHINCS:160-v1".toUTF8.toList else [0, 0]

/-- Address width in bytes: 22 for `leanSPHINCS-160`, 32 for FIPS 205 SHAKE. -/
def Plan.aw (p : Plan) : Nat := if p.plusC then 22 else 32

abbrev Bytes := List UInt8

/-- Big-endian `w`-byte encoding of `x`. -/
def word (w x : Nat) : Bytes :=
  (List.range w).reverse.map fun i => (x >>> (8 * i)).toUInt8

/-- Big-endian natural number value of a byte list. -/
def num (s : Bytes) : Nat := s.foldl (fun x b => 256 * x + b.toNat) 0

/-- Subslice of length `n` starting at `off`. -/
def slice (s : Bytes) (off n : Nat) : Bytes := (s.drop off).take n

/-- Extract the `i`-th `bits`-wide digit from `s`, most-significant bit first (FIPS 205 Alg. 3). -/
def baseDigit (s : Bytes) (bits i : Nat) : Nat :=
  (num s >>> (8 * s.length - (i + 1) * bits)) % 2 ^ bits

/-- Underlying hash primitive: truncated Keccak-256 for `leanSPHINCS-160`, SHAKE256 for FIPS 205. -/
def hashBytes (p : Plan) (s : Bytes) (n : Nat) : Bytes :=
  if p.plusC then (keccak256 s.toByteArray).toList.take n
  else (shake256 s.toByteArray n).toList

/-- Tree coordinates `(layer, tree, leaf)`. -/
structure Pos where
  layer : Nat
  tree : Nat
  leaf : Nat
  deriving DecidableEq, Repr

/-- Encode a fresh address (FIPS 205 §4.3 / `leanSPHINCS` 22-byte address). -/
def addr (p : Plan) (u : Pos) (ty y z : Nat) : Bytes :=
  let head :=
    if p.plusC then word 1 u.layer ++ word 8 u.tree ++ word 1 ty
    else word 4 u.layer ++ word 12 u.tree ++ word 4 ty
  head ++ word 4 (if ty = 2 then 0 else u.leaf) ++ word 4 y ++ word 4 z

/-- Tweakable hash `T_l` / `F` / `H` (FIPS 205 §11.1). -/
def th (p : Plan) (seed : Bytes) (u : Pos) (ty y z : Nat) (x : Bytes) : Bytes :=
  hashBytes p (seed ++ addr p u ty y z ++ x) p.n

/-- Authentication-path climb (FIPS 205 Algorithms 11 and 17). -/
def climb (p : Plan) (seed : Bytes) (u : Pos) (ty idx h : Nat)
    (value path : Bytes) : Bytes :=
  (List.range h).foldl (fun acc j =>
    let sib := slice path (j * p.n) p.n
    let children := if (idx >>> j) % 2 = 0 then acc ++ sib else sib ++ acc
    th p seed u ty (j + 1) (idx >>> (j + 1)) children) value

/-- FORS public-key recovery from signature (FIPS 205 Algorithm 17). -/
def fors (p : Plan) (seed : Bytes) (u : Pos) (md sig : Bytes) : Bytes :=
  let roots := (List.range p.k).flatMap fun c =>
    let idx := c * 2 ^ p.a + baseDigit md p.a c
    let s := sig.drop (c * (1 + p.a) * p.n)
    let v := th p seed u 3 0 idx (s.take p.n)
    climb p seed u 3 idx p.a v (s.drop p.n)
  th p seed u 4 0 0 roots

/-- WOTS+ / WOTS+C public-key recovery from signature (FIPS 205 Algorithm 8 / `leanSPHINCS`). -/
def wots (p : Plan) (seed : Bytes) (u : Pos) (msg sig : Bytes) : Option Bytes := do
  let c := if p.plusC then 4 else 0
  let x := if p.plusC then th p seed u 7 0 0 (msg ++ sig.take c) else msg
  let ds := (List.range (2 * p.n)).map (baseDigit x 4)
  if p.plusC && ds.sum != 375 then return ← none
  let cs := word 2 ((30 * p.n - ds.sum) <<< 4)
  let digits := if p.plusC then ds else ds ++ (List.range 3).map (baseDigit cs 4)
  let ends := digits.zipIdx.flatMap fun (start, i) =>
    let v := slice sig (c + i * p.n) p.n
    (List.range' start (15 - start)).foldl (fun a j => th p seed u 0 i j a) v
  return th p seed u 1 0 0 ends

/-- Hypertree verification (FIPS 205 Algorithm 13 / `leanSPHINCS`). -/
def hypertree (p : Plan) (seed sig value : Bytes) (index : Nat) : Option Bytes := do
  let w := p.chains * p.n + (if p.plusC then 4 else 0)
  let (v, _, _) ← p.hs.zipIdx.foldlM (fun (v, i, off) (height, l) => do
    let u : Pos := ⟨l, i >>> height, i % (2 ^ height)⟩
    let leaf ← wots p seed u v (slice sig off w)
    let root := climb p seed u 2 u.leaf height leaf (sig.drop (off + w))
    pure (root, u.tree, off + w + height * p.n)) (value, index, 0)
  return v

/-- Pure SLH-DSA verification (FIPS 205 Algorithms 20 and 24) or `leanSPHINCS-160-v1`. -/
def verify (v : Profile) (pk msg sig : Bytes) : Bool :=
  let p := plan v
  if pk.length != 2 * p.n || sig.length != p.sigBytes || (p.plusC && msg.length != 40)
  then false
  else
    let seed := pk.take p.n
    let root := pk.drop p.n
    let d := hashBytes p (sig.take p.n ++ pk ++ p.frame ++ msg) p.mb
    let b := octets (p.k * p.a)
    let t := octets p.treeBits
    let tree := num (slice d b t) % 2 ^ p.treeBits
    let leaf := num (slice d (b + t) (octets p.leafBits)) % 2 ^ p.leafBits
    let f := fors p seed ⟨0, tree, leaf⟩ (d.take b) (sig.drop p.n)
    let ht := sig.drop ((1 + p.k * (1 + p.a)) * p.n)
    hypertree p seed ht f (tree * 2 ^ p.leafBits + leaf) == some root

end EthLib.Cryptography.SlhDsa
