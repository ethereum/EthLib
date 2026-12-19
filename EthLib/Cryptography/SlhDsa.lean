module

public import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# `Cryptography.SlhDsa`

Verification of SLH-DSA with SHAKE, the stateless hash-based signature of [FIPS 205][fips205].

It covers the pure form with a context string, for the six SHAKE parameter sets of Table 2.

It is experimental and only on the PQ branch: no fork uses it, and it may be removed.

The verifier of EIP-8141 is leanSPHINCS, which EthLib imports from [lean-sphincs][leansphincs].

leanSPHINCS is a close relative: it keeps FORS, a hypertree and the context framing of FIPS 205.

Its verifier hashes with Keccak-256, its tree values have 20 bytes, its addresses 22.

Its hypertree has layers of 5, 5 and 20 levels, and its context is fixed.

Its WOTS+C keys have no checksum chains.

[fips205]: https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.205.pdf
[leansphincs]: https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean
-/

@[expose] public section

namespace EthLib.Cryptography.SlhDsa

open EthLib.Cryptography.Hash.Keccak

/-- Byte strings; a number in bytes is big-endian. -/
abbrev Bytes := List UInt8

/-! ## Parameter sets -/

/-- A parameter set of FIPS 205 by its six primary parameters (Section 11, Table 2).

Only the sets of Table 2 are in scope; others, such as `lg_w = 0` or `d = 0`, give junk. -/
structure Params where
  /-- The security parameter `n`: the bytes of every hash value. -/
  n : Nat
  /-- The height `h` of the hypertree. -/
  h : Nat
  /-- The number `d` of layers of the hypertree. -/
  d : Nat
  /-- The height `a` of each FORS tree. -/
  a : Nat
  /-- The number `k` of FORS trees. -/
  k : Nat
  /-- The bits `lg_w` of a WOTS+ digit. -/
  lgW : Nat
  deriving DecidableEq, Repr

/-- The bytes that hold `bits` bits, rounded up. -/
def octets (bits : Nat) : Nat := (bits + 7) / 8

/-- The height `h' = h / d` of each XMSS tree of the hypertree. -/
def Params.xmssHeight (p : Params) : Nat := p.h / p.d

/-- The number `len1 = ⌈8n / lg_w⌉` of WOTS+ chains for the message (Equation 5.1). -/
def Params.len1 (p : Params) : Nat := (8 * p.n + p.lgW - 1) / p.lgW

/-- The number `len2 = ⌊log2(len1 (w - 1)) / lg_w⌋ + 1` of checksum chains (Equation 5.2). -/
def Params.len2 (p : Params) : Nat := (p.len1 * (2 ^ p.lgW - 1)).log2 / p.lgW + 1

/-- The number `len = len1 + len2` of WOTS+ chains (Equation 5.3). -/
def Params.len (p : Params) : Nat := p.len1 + p.len2

/-- The bytes `m` of the message digest: the FORS indices, then the tree and the leaf indices.

The leaf index takes `⌈h / 8d⌉` bytes, as in Algorithm 20, when `d` divides `h`, as in Table 2. -/
def Params.m (p : Params) : Nat :=
  octets (p.k * p.a) + octets (p.h - p.xmssHeight) + octets p.xmssHeight

/-- The bytes `(1 + k (1 + a) + h + d len) n` of a signature (Algorithm 20, line 1). -/
def Params.sigBytes (p : Params) : Nat :=
  (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n

/-- SLH-DSA-SHAKE-128s of Table 2. -/
def shake128s : Params := { n := 16, h := 63, d := 7, a := 12, k := 14, lgW := 4 }

/-- SLH-DSA-SHAKE-128f of Table 2. -/
def shake128f : Params := { n := 16, h := 66, d := 22, a := 6, k := 33, lgW := 4 }

/-- SLH-DSA-SHAKE-192s of Table 2. -/
def shake192s : Params := { n := 24, h := 63, d := 7, a := 14, k := 17, lgW := 4 }

/-- SLH-DSA-SHAKE-192f of Table 2. -/
def shake192f : Params := { n := 24, h := 66, d := 22, a := 8, k := 33, lgW := 4 }

/-- SLH-DSA-SHAKE-256s of Table 2. -/
def shake256s : Params := { n := 32, h := 64, d := 8, a := 14, k := 22, lgW := 4 }

/-- SLH-DSA-SHAKE-256f of Table 2. -/
def shake256f : Params := { n := 32, h := 68, d := 17, a := 9, k := 35, lgW := 4 }

/-- The six SHAKE parameter sets of Table 2, small signatures first at each security level. -/
def shakeParamSets : List Params :=
  [shake128s, shake128f, shake192s, shake192f, shake256s, shake256f]

/-! ## Byte strings and addresses -/

/-- The `width`-byte big-endian encoding of `x` modulo `256^width` (Algorithm 3). -/
def toByte (x width : Nat) : Bytes :=
  (List.range width).reverse.map fun i => (x >>> (8 * i)).toUInt8

/-- The number that a byte string encodes, big-endian (Algorithm 2). -/
def toInt (s : Bytes) : Nat := s.foldl (fun acc byte => 256 * acc + byte.toNat) 0

/-- Digit `i` of `s` in base `2^b`, most significant first (Algorithm 4).

It assumes that `s` has at least `(i + 1) b` bits. -/
def base2b (s : Bytes) (b i : Nat) : Nat :=
  (toInt s >>> (8 * s.length - (i + 1) * b)) % 2 ^ b

/-- The `len` bytes of `s` from byte `start` on. -/
def slice (s : Bytes) (start len : Nat) : Bytes := (s.drop start).take len

/-- The address type of a hash in a WOTS+ chain. -/
def WOTS_HASH : Nat := 0

/-- The address type of the compression of a WOTS+ public key. -/
def WOTS_PK : Nat := 1

/-- The address type of a node of an XMSS tree. -/
def TREE : Nat := 2

/-- The address type of a node of a FORS tree. -/
def FORS_TREE : Nat := 3

/-- The address type of the compression of the FORS roots. -/
def FORS_ROOTS : Nat := 4

/-- The 32-byte address of Section 4.2: the layer, the tree in 12 bytes, the type, then three words.

The three words are the key pair and two words that the type gives a meaning, each 4 bytes. -/
def address (layer tree type keyPair word2 word3 : Nat) : Bytes :=
  toByte layer 4 ++ toByte tree 12 ++ toByte type 4 ++
    toByte keyPair 4 ++ toByte word2 4 ++ toByte word3 4

/-! ## Hashes -/

/-- The hashes `F`, `H` and `T_l` for SHAKE (Section 11.1): `n` bytes of SHAKE256 of all inputs.

SHAKE256 is the one of [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf). -/
def tweakHash (p : Params) (seed adrs x : Bytes) : Bytes :=
  (shake256 (seed ++ adrs ++ x).toByteArray p.n).toList

/-- The message hash `H_msg` for SHAKE (Section 11.1): `m` bytes of SHAKE256 of all inputs. -/
def hashMessage (p : Params) (r seed root msg : Bytes) : Bytes :=
  (shake256 (r ++ seed ++ root ++ msg).toByteArray p.m).toList

/-! ## Recovery of public keys from a signature -/

/-- The chain function (Algorithm 5): `steps` hashes along chain `i`, from position `start` on. -/
def chain (p : Params) (seed : Bytes) (layer tree keyPair i : Nat) (x : Bytes)
    (start steps : Nat) : Bytes :=
  (List.range' start steps).foldl
    (fun acc j => tweakHash p seed (address layer tree WOTS_HASH keyPair i j) acc) x

/-- The WOTS+ public key that a signature of `msg` gives (Algorithm 8). -/
def wotsPkFromSig (p : Params) (seed : Bytes) (layer tree keyPair : Nat) (sig msg : Bytes) :
    Bytes :=
  let w := 2 ^ p.lgW
  -- The `len1` digits of the message, then the checksum of their distances to `w - 1`.
  let digits := (List.range p.len1).map (base2b msg p.lgW)
  let csum := (digits.map (w - 1 - ·)).sum
  -- The checksum is shifted left so that its `len2` digits end on a byte boundary.
  let csumBytes :=
    toByte (csum <<< ((8 - p.len2 * p.lgW % 8) % 8)) (octets (p.len2 * p.lgW))
  let allDigits := digits ++ (List.range p.len2).map (base2b csumBytes p.lgW)
  -- Each chain goes from the digit to its end `w - 1`.
  let ends := allDigits.zipIdx.flatMap fun (digit, i) =>
    chain p seed layer tree keyPair i (slice sig (i * p.n) p.n) digit (w - 1 - digit)
  tweakHash p seed (address layer tree WOTS_PK keyPair 0 0) ends

/-- The root above a node at height 0 and position `index`, from its `height` siblings.

The node at height `j + 1` sits at position `index / 2^(j + 1)`, as in Algorithms 11 and 17. -/
def climb (p : Params) (seed : Bytes) (adrs : Nat → Nat → Bytes) (index height : Nat)
    (node path : Bytes) : Bytes :=
  (List.range height).foldl (fun acc j =>
    let sibling := slice path (j * p.n) p.n
    -- The bit `j` of the position says whether the node is the left or the right child.
    let children := if (index >>> j) % 2 = 0 then acc ++ sibling else sibling ++ acc
    tweakHash p seed (adrs (j + 1) (index >>> (j + 1))) children) node

/-- The root of an XMSS tree that a signature of `msg` at leaf `leaf` gives (Algorithm 11). -/
def xmssPkFromSig (p : Params) (seed : Bytes) (layer tree leaf : Nat) (sig msg : Bytes) :
    Bytes :=
  let wotsBytes := p.len * p.n
  let node := wotsPkFromSig p seed layer tree leaf (sig.take wotsBytes) msg
  -- The address of a tree node has key pair 0, then its height and its position.
  climb p seed (address layer tree TREE 0) leaf p.xmssHeight node (sig.drop wotsBytes)

/-- The FORS public key that a signature of the digest part `md` gives (Algorithm 17). -/
def forsPkFromSig (p : Params) (seed : Bytes) (tree keyPair : Nat) (sig md : Bytes) : Bytes :=
  let roots := (List.range p.k).flatMap fun i =>
    -- Tree `i` opens its leaf at position `indices[i]`, counted over all trees.
    let index := i * 2 ^ p.a + base2b md p.a i
    let part := sig.drop (i * (1 + p.a) * p.n)
    let adrs := address 0 tree FORS_TREE keyPair
    climb p seed adrs index p.a (tweakHash p seed (adrs 0 index) (part.take p.n)) (part.drop p.n)
  tweakHash p seed (address 0 tree FORS_ROOTS keyPair 0 0) roots

/-- The root of the hypertree that a signature of `msg` gives (Algorithm 13, without the check). -/
def hypertreeRoot (p : Params) (seed sig msg : Bytes) (tree leaf : Nat) : Bytes :=
  let xmssBytes := (p.len + p.xmssHeight) * p.n
  let (root, _, _) := (List.range p.d).foldl (fun (node, tree, leaf) layer =>
    -- Each layer signs the root below it; the next leaf is the low bits of the tree index.
    let up := xmssPkFromSig p seed layer tree leaf (slice sig (layer * xmssBytes) xmssBytes) node
    (up, tree >>> p.xmssHeight, tree % 2 ^ p.xmssHeight)) (msg, tree, leaf)
  root

/-! ## Verification -/

/-- Internal verification of a framed message under a public key `PK.seed ‖ PK.root` (Algorithm 20).

A signature or a public key of the wrong length fails. -/
def verifyInternal (p : Params) (msg sig pk : Bytes) : Bool :=
  if sig.length != p.sigBytes || pk.length != 2 * p.n then false
  else
    let seed := pk.take p.n
    let root := pk.drop p.n
    -- The signature is the randomizer, the FORS signature, then the hypertree signature.
    let forsBytes := p.k * (1 + p.a) * p.n
    let digest := hashMessage p (sig.take p.n) seed root msg
    -- The digest is the FORS part, then the tree index, then the leaf index.
    let mdBytes := octets (p.k * p.a)
    let treeBits := p.h - p.xmssHeight
    let tree := toInt (slice digest mdBytes (octets treeBits)) % 2 ^ treeBits
    let leaf := toInt (slice digest (mdBytes + octets treeBits) (octets p.xmssHeight)) %
      2 ^ p.xmssHeight
    let forsPk := forsPkFromSig p seed tree leaf (slice sig p.n forsBytes) (digest.take mdBytes)
    hypertreeRoot p seed (sig.drop (p.n + forsBytes)) forsPk tree leaf == root

/-- Verification of pure SLH-DSA under a context string of at most 255 bytes (Algorithm 24).

The message is framed as `0 ‖ |ctx| ‖ ctx ‖ M`. -/
def verify (p : Params) (msg sig ctx pk : Bytes) : Bool :=
  if 255 < ctx.length then false
  else verifyInternal p ([0, ctx.length.toUInt8] ++ ctx ++ msg) sig pk

end EthLib.Cryptography.SlhDsa
