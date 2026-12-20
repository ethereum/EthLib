module

/-!
# `Ethash.Sizes`

The parameters of Ethash, and the sizes of its cache and dataset at each epoch.

Source: Appendix J of the Yellow Paper, Shanghai version: [`Paper.tex`][yp].

The parameters are the table of J.2, and the sizes are the functions of J.3.

The search for a prime count of items follows the Ethash specification: [Ethash][ethash].

The function `E_prime` of J.3 has no primality test, so it never lowers a size.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[ethash]: https://github.com/ethereum/ethereum-org-website/blob/f4c156194260dc4c7cf5545a7bde16e99e9701d4/public/content/developers/docs/consensus-mechanisms/pow/mining/mining-algorithms/ethash/index.md
-/

@[expose] public section

namespace EthLib.Cryptography.Ethash

/-- The bytes in a word, `J_wordbytes` of the Yellow Paper, J.2: Ethash mixes 32-bit words. -/
def WORD_BYTES : Nat := 4

/-- The bytes in the dataset at genesis, `J_datasetinit` of the Yellow Paper, J.2. -/
def DATASET_BYTES_INIT : Nat := 2 ^ 30

/-- The bytes that each epoch adds to the dataset, `J_datasetgrowth` of the Yellow Paper, J.2. -/
def DATASET_BYTES_GROWTH : Nat := 2 ^ 23

/-- The bytes in the cache at genesis, `J_cacheinit` of the Yellow Paper, J.2. -/
def CACHE_BYTES_INIT : Nat := 2 ^ 24

/-- The bytes that each epoch adds to the cache, `J_cachegrowth` of the Yellow Paper, J.2. -/
def CACHE_BYTES_GROWTH : Nat := 2 ^ 17

/-- The blocks in an epoch, `J_epoch` of the Yellow Paper, J.2.

The cache and the dataset are fixed over an epoch. -/
def EPOCH_LENGTH : Nat := 30000

/-- The bytes in the mix of the proof-of-work loop, `J_mixbytes` of the Yellow Paper, J.2.

The mix is two hashes wide. -/
def MIX_BYTES : Nat := 128

/-- The bytes in a hash, `J_hashbytes` of the Yellow Paper, J.2.

An item of the cache or of the dataset is one Keccak-512 digest. -/
def HASH_BYTES : Nat := 64

/-- The cache items that each dataset item reads, `J_parents` of the Yellow Paper, J.2. -/
def DATASET_PARENTS : Nat := 256

/-- The rounds of RandMemoHash over the cache, `J_cacherounds` of the Yellow Paper, J.2. -/
def CACHE_ROUNDS : Nat := 3

/-- The pairs of dataset items that the proof-of-work loop reads.

It is `J_accesses` of the Yellow Paper, J.2. -/
def ACCESSES : Nat := 64

/-- The epoch of a block: its number over the blocks in an epoch, rounded down. -/
def epoch (number : Nat) : Nat :=
  number / EPOCH_LENGTH

/-- Whether no divisor from `d` up divides `n`, among the divisors up to the square root of `n`. -/
def noDivisorFrom (n : Nat) : Nat → Nat → Bool
  -- The fuel bounds the divisors tried; `n` of fuel tries every divisor that matters.
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && noDivisorFrom n fuel (d + 1))

/-- Whether `n` is prime, by trial division up to its square root. -/
def isPrime (n : Nat) : Bool :=
  -- Trial division tries every divisor from 2 to `floor(sqrt(n))`.
  2 ≤ n && noDivisorFrom n n 2

/-- The largest `x - 2 · unit · k` whose quotient by `unit` is prime, from `x` down. -/
def primeSize (x unit : Nat) : Nat :=
  -- A size is cut down to the nearest multiple of its unit whose quotient by the unit is prime.
  --
  -- A prime count of items avoids regular patterns in the accesses.
  --
  -- The fuel is the quotient of `x`, which every step lowers.
  go (x / unit) x
where
  /-- Try `x`, then the next candidate below it, until the fuel runs out. -/
  go : Nat → Nat → Nat
    -- The fuel bounds the loop, which the specification leaves unbounded.
    | 0, x => x
    -- While the quotient of the size by the unit is not prime, the size drops by two units.
    --
    -- The unit is one hash, 64 bytes, for the cache, and one mix, 128 bytes, for the dataset.
    --
    -- The Ethash specification tests the quotient for primality; `E_prime` of J.3 omits the test.
    --
    -- Each step lowers the quotient by 2, so it keeps its parity.
    | fuel + 1, x => if isPrime (x / unit) then x else go fuel (x - 2 * unit)

/-- The bytes in the cache of the epoch of a block: `c_size` of the Yellow Paper, J.3.

The search for a prime count of items starts one hash, 64 bytes, below the linear size. -/
def cacheSize (number : Nat) : Nat :=
  -- The linear size is `2^24 + 2^17 · floor(number / 30000)` bytes.
  --
  -- So the cache has about 2^24 bytes at genesis, and each epoch adds 2^17 bytes.
  --
  -- One hash, 64 bytes, comes off it, so the prime search starts one hash below it.
  primeSize (CACHE_BYTES_INIT + CACHE_BYTES_GROWTH * epoch number - HASH_BYTES) HASH_BYTES

/-- The bytes in the dataset of the epoch of a block: `d_size` of the Yellow Paper, J.3.

The search for a prime count of items starts one mix, 128 bytes, below the linear size. -/
def datasetSize (number : Nat) : Nat :=
  -- The linear size is `2^30 + 2^23 · floor(number / 30000)` bytes.
  --
  -- So the dataset has about 2^30 bytes at genesis, and each epoch adds 2^23 bytes.
  --
  -- One mix, 128 bytes, comes off it, so the prime search starts one mix below it.
  primeSize (DATASET_BYTES_INIT + DATASET_BYTES_GROWTH * epoch number - MIX_BYTES) MIX_BYTES

end EthLib.Cryptography.Ethash
