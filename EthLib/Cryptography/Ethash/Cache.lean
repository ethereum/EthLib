module

public import EthLib.Base.Word32
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Ethash.Sizes

/-!
# `Ethash.Cache`

The seed, the cache and the dataset items of Ethash.

Source: Appendix J.4 of the Yellow Paper, Shanghai version: [`Paper.tex`][yp].

In three places the appendix reads differently from every client and from the tests.

There the definitions follow the Ethash specification of the Ethereum Foundation: [Ethash][ethash].

Each definition there says so.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[ethash]: https://github.com/ethereum/ethereum-org-website/blob/f4c156194260dc4c7cf5545a7bde16e99e9701d4/public/content/developers/docs/consensus-mechanisms/pow/mining/mining-algorithms/ethash/index.md
-/

@[expose] public section

namespace EthLib.Cryptography.Ethash

open EthLib.Cryptography.Hash.Keccak (keccak256 keccak512)

/-- An item of the cache or of the dataset: 16 words of 32 bits, 64 bytes. -/
abbrev Item := Vector UInt32 16

/-- The 16 words that 64 bytes spell, 4 bytes each, the first byte least significant. -/
def itemOfBytes (bytes : Vector UInt8 64) : Item :=
  Vector.ofFn fun k : Fin 16 =>
    -- Word `k` is bytes `4k` to `4k + 3`.
    Base.uint32OfBytes bytes[4 * k.val] bytes[4 * k.val + 1] bytes[4 * k.val + 2]
      bytes[4 * k.val + 3]

/-- The bytes of some words, 4 per word, the least significant first. -/
def bytesOfWords {n : Nat} (words : Vector UInt32 n) : ByteArray :=
  ⟨words.toArray.flatMap fun w : UInt32 =>
    (#[Base.uint32Byte w 0, Base.uint32Byte w 1, Base.uint32Byte w 2, Base.uint32Byte w 3] :
      Array UInt8)⟩

/-- The Keccak-512 digest of some bytes, as an item. -/
def hashItem (bytes : ByteArray) : Item :=
  itemOfBytes ((keccak512 bytes).cast rfl)

/-! ## The seed -/

/-- The seed of the epoch of a block: `C_seedhash` of the Yellow Paper, J.4.1.

It is 32 zero bytes at epoch 0, and the Keccak-256 digest of the previous seed after. -/
def seed (number : Nat) : ByteArray :=
  -- `C_seedhash`: `0_32` at epoch 0, else `KEC` of the seed of the epoch before.
  --
  -- So the seed is Keccak-256 applied to 32 zero bytes once per epoch.
  Nat.repeat (fun s => ⟨(keccak256 s).toArray⟩) (epoch number) ⟨Array.replicate 32 0⟩

/-! ## The cache -/

/-- The cache before the rounds: `c'` of the Yellow Paper, J.4.2. -/
def initialCache (n : Nat) (s : ByteArray) : Array Item :=
  -- A chain of Keccak-512 digests: item 0 of the seed, each next item of the one before.
  (List.range n).foldl
    (fun c _ =>
      c.push (match c.back? with
        -- `c_0 = KEC512(s)`.
        | none => hashItem s
        -- `c_i = KEC512(c_(i-1))`.
        | some previous => hashItem (bytesOfWords previous)))
    #[]

/-- One round of RandMemoHash over the cache: `E_RMH` of the Yellow Paper, J.4.2. -/
def cacheRound (cache : Array Item) : Array Item :=
  let n := cache.size
  -- Item `i` for `i` from 0 to `n - 1`, in order.
  (List.range n).foldl
    (fun c i =>
      -- Each index is below the size, which the round keeps, so no default is read.
      let current := c.getD i (Vector.replicate 16 0)
      -- The item before, cyclically: item `(i - 1) mod n`, which is already new for `i ≥ 1`.
      let previous := c.getD ((i + n - 1) % n) (Vector.replicate 16 0)
      -- The second item is item `v`, with `v` the first word of item `i`, mod `n`.
      --
      -- J.4.2 reads the first byte instead; this follows the specification, by the first word.
      let other := c.getD (current[0].toNat % n) (Vector.replicate 16 0)
      -- Item `i` becomes the Keccak-512 digest of the XOR of the item before and item `v`.
      --
      -- Both are taken as they are at that step.
      c.setIfInBounds i (hashItem (bytesOfWords (Vector.zipWith (· ^^^ ·) previous other))))
    cache

/-- The cache of the epoch of a block: `c` of the Yellow Paper, J.4.2.

It has one item per 64 bytes of the cache size, after three rounds over the initial cache. -/
def cache (number : Nat) : Array Item :=
  -- `c = E_cacherounds(c', J_cacherounds)`, over `n = floor(c_size / J_hashbytes)` items.
  --
  -- So one item per 64 bytes of the cache size, and `J_cacherounds = 3` rounds of RandMemoHash.
  Nat.repeat cacheRound CACHE_ROUNDS (initialCache (cacheSize number / HASH_BYTES) (seed number))

/-! ## The dataset items -/

/-- The prime of the FNV function, the constant of `E_FNV` in the Yellow Paper, J.4.3. -/
def FNV_PRIME : UInt32 := 0x01000193

/-- The FNV function of Ethash: `(a · p) ⊕ b`, mod `2^32`. -/
def fnv (a b : UInt32) : UInt32 :=
  -- `(a · p) ⊕ b mod 2^32`, with `p` the FNV prime.
  --
  -- The appendix writes `a · (p ⊕ b)`; this follows the specification and every client.
  a * FNV_PRIME ^^^ b

/-- The dataset item at an index, from the cache: `E_datasetitem` of the Yellow Paper, J.4.3.

The mix starts as the Keccak-512 digest of a cache item whose first word is XORed with the index.

Each of 256 parents is a cache item that the index and the mix choose, and FNV folds it in.

The item is the Keccak-512 digest of the last mix.

The appendix reads the cache by its size in bytes, and the specification by its count of items.

The definition follows the Ethash specification of the Ethereum Foundation.

The index is below `2^32` while the dataset has fewer than `2^32` items. -/
def datasetItem (cache : Array Item) (i : Nat) : Item :=
  -- Only the cache is read, so a verifier computes any dataset item from the cache alone.
  let n := cache.size
  -- The mix starts as cache item `i mod n`.
  --
  -- The appendix reduces by the cache size in bytes; this follows the specification, by items.
  let first := cache.getD (i % n) (Vector.replicate 16 0)
  -- Its first word is XORed with `i`, then the mix becomes its Keccak-512 digest.
  let mix := hashItem (bytesOfWords (first.set 0 (first[0] ^^^ i.toUInt32)))
  -- The 256 parents, for `j < 256`.
  let mix := (List.range DATASET_PARENTS).foldl
    (fun mix j =>
      -- Parent `j` is cache item `FNV(i ⊕ j, mix_(j mod 16)) mod n`: the index and mix choose it.
      --
      -- The appendix again reduces by the cache size in bytes; this follows the specification.
      let parent := cache.getD ((fnv (i ^^^ j).toUInt32 mix[j % 16]).toNat % n)
        (Vector.replicate 16 0)
      -- Word `w` of the mix becomes `FNV(mix_w, parent_w)`.
      Vector.zipWith fnv mix parent)
    mix
  -- The item is the Keccak-512 digest of the last mix.
  hashItem (bytesOfWords mix)

end EthLib.Cryptography.Ethash
