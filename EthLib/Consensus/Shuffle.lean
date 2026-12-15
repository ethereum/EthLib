module

public import EthLib.Base.ByteOrder
public import EthLib.Base.Except
public import EthLib.Consensus.Preset
public import EthLib.Cryptography.Hash.Sha256

/-!
# `Consensus.Shuffle`

The beacon chain shuffles the active validators of an epoch with a public seed.

It cuts the shuffled list into committees, so each committee is a pseudorandom sample.

The shuffle is the swap-or-not cipher on a general domain, from [Hoang, Morris and Rogaway].

Each round draws a pivot, and pairs each index with its reflection about that pivot.

A pair swaps or not, by one pseudorandom bit that both members of the pair read.

[Hoang, Morris and Rogaway]: https://doi.org/10.1007/978-3-642-32009-5_1
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Why a shuffle or a committee has no value. -/
inductive ShuffleError where
  /-- The index is at or above the count.

  For a missing entry in a supplied shuffle, the count is the length of that shuffle. -/
  | indexOutOfRange (index count : UInt64)
  /-- There are no committees to cut the indices into.

  It holds the index of the committee asked for. -/
  | noCommittee (index : UInt64)
  /-- A bound of the committee is `2^64` or more.

  It holds the number of indices and the index of the committee. -/
  | overflow (size : Nat) (index : UInt64)
  /-- The count is above `2^40`, so a position has a bucket number of more than 4 bytes. -/
  | countTooLarge (count : UInt64)
  /-- The preset has more than 256 rounds, so round 256 does not fit in one byte. -/
  | roundCountTooLarge (rounds : UInt64)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning.

The custody errors take the codes from 1, and the subnet errors from 101, in the same Python class.

So the shuffle errors take the codes from 201. -/
def ShuffleError.code : ShuffleError → UInt32
  | .indexOutOfRange _ _ => 201
  | .noCommittee _ => 202
  | .overflow .. => 203
  | .countTooLarge _ => 204
  | .roundCountTooLarge _ => 205

namespace Shuffle

/-- The seed followed by the round number, as one byte.

The round number must be below 256, which the checked shuffles ensure. -/
def roundInput (seed : Bytes32) (round : Nat) : ByteArray :=
  -- `seed || r`, with the round number `r` as one byte.
  ⟨seed.toArray.push (UInt8.ofNat round)⟩

/-- The pivot of a round: the first eight bytes of a hash, little-endian, modulo the count. -/
def pivot (seed : Bytes32) (round count : Nat) : Nat :=
  -- The round key `K_i` of round `i` of the cipher, in `Z_N` for the count `N`.
  ByteOrder.ofLE ((Cryptography.Hash.Sha256.hash32 (roundInput seed round)).take 8) % count

/-- The seed and the round number, followed by the bucket number as four bytes. -/
def bucketInput (seed : Bytes32) (round bucket : Nat) : ByteArray :=
  -- `seed || r || b`, with the bucket number `b` as 4 bytes, little-endian.
  ⟨(roundInput seed round).data ++ (ByteOrder.toLE 4 bucket).toArray⟩

/-- The 256 bits of a round that decide the positions of one bucket of 256 positions. -/
def bucketBits (seed : Bytes32) (round bucket : Nat) : Bytes32 :=
  -- The SHA-256 hash of that input.
  Cryptography.Hash.Sha256.hash32 (bucketInput seed round bucket)

/-- The bit of a position in the bits of its bucket, least significant first in each byte. -/
def bitAt (bits : Bytes32) (position : Nat) : Bool :=
  have h : position % 256 / 8 < 32 := by
    have := Nat.mod_lt position (by decide : 0 < 256)
    omega
  -- For the position `x`: bit `x mod 8` of byte `floor((x mod 256) / 8)`, the round function.
  bits[position % 256 / 8] >>> (position % 8).toUInt8 &&& 1 == 1

/-- One round of swap-or-not on one index.

The index pairs with its reflection about the pivot, modulo the count.

The bit at the greater of the two decides the swap, so both read the same bit. -/
def swapOrNot (count pivot : Nat) (bit : Nat → Bool) (index : Nat) : Nat :=
  -- `X' = K_i - X mod N`, for the index `X`, as Hoang, Morris and Rogaway specify.
  --
  -- `K + N - X` stays a natural number, since `K < N` and `X < N`.
  let flip := (pivot + count - index) % count
  -- With `X^ = max(X, X')`, `X` becomes `X'` when `F_i(X^) = 1`, and else stays.
  if bit (max index flip) then flip else index

/-- One round on every index.

Each bucket of 256 positions is hashed once for the round. -/
def round (seed : Bytes32) (count roundNumber : Nat) (indices : Array Nat) : Array Nat :=
  -- The bits of every bucket of the round, from bucket 0 to `floor(N / 256)`.
  let buckets := Array.ofFn (n := count / 256 + 1) fun bucket =>
    bucketBits seed roundNumber bucket.val
  let bit position := bitAt (buckets.getD (position / 256) (Vector.replicate 32 0)) position
  -- The round on each index, with one pivot for all.
  indices.map (swapOrNot count (pivot seed roundNumber count) bit)

/-- One round of swap-or-not on one index, hashing the bucket of its position directly. -/
def indexRound (seed : Bytes32) (count roundNumber index : Nat) : Nat :=
  -- The round on the index, with the bits of the bucket of the position it reads.
  swapOrNot count (pivot seed roundNumber count)
    (fun position => bitAt (bucketBits seed roundNumber (position / 256)) position) index

/-- The pivot of each round of a seed, for a count.

A pivot does not depend on the index, so the indices of one seed can share them. -/
def pivots (rounds : Nat) (seed : Bytes32) (count : Nat) : Array Nat :=
  -- `K_r` for each round `r` below the number of rounds.
  Array.ofFn (n := rounds) fun roundNumber => pivot seed roundNumber.val count

/-- Every round on one index, in order, each with its pivot from the pivots of the seed.

Each round hashes once, for the bucket of the position it reads. -/
def shuffledIndexBy (pivots : Array Nat) (seed : Bytes32) (count index : Nat) : Nat :=
  -- Rounds `0` to `R - 1` in order, for `R` pivots.
  (List.range pivots.size).foldl (fun index roundNumber =>
    swapOrNot count (pivots.getD roundNumber 0)
      (fun position => bitAt (bucketBits seed roundNumber (position / 256)) position) index) index

/-- Every round of a preset on one index, in order.

The pivots of the seed come first, then the rounds on the index. -/
def shuffledIndex (rounds : Nat) (seed : Bytes32) (count index : Nat) : Nat :=
  shuffledIndexBy (pivots rounds seed count) seed count index

/-- Every round on each index below the count, in order, one round at a time for all of them. -/
def shuffledPositions (rounds : Nat) (seed : Bytes32) (count : Nat) : Array UInt64 :=
  -- From the identity `0, ..., N - 1`, each round in order on every index.
  ((List.range rounds).foldl (fun indices roundNumber => round seed count roundNumber indices)
    (Array.range count)).map UInt64.ofNat

end Shuffle

/-- The shuffled position of each index below the count, after every round of the preset.

The count must be at most `2^40` when there is a round, and the preset must have at most 256 rounds.

The checks come before any round, the count first.

With no round, no bucket number is hashed, and each index keeps its position at any count. -/
def computeShuffledPermutation (preset : Preset) (count : UInt64) (seed : Bytes32) :
    Except ShuffleError (Array UInt64) :=
  -- `N ≤ 2^40` when a round runs, so that each bucket number fits in 4 bytes.
  if preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40 then
    -- At most 256 rounds, so that each round number `0, ..., 255` fits in one byte.
    if preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 then
      .ok (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat)
    else .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT)
  else .error (.countTooLarge count)

/-- The shuffled position of one index, which must be below the count.

The count must be at most `2^40` when there is a round, and the preset must have at most 256 rounds.

The checks come before any round, in that order.

It runs the rounds on that index alone, so its cost does not grow with the count. -/
def computeShuffledIndex (preset : Preset) (index count : UInt64) (seed : Bytes32) :
    Except ShuffleError UInt64 :=
  -- The index is below the count `N`.
  if index < count then
    -- `N ≤ 2^40` when a round runs, so that each bucket number fits in 4 bytes.
    if preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40 then
      -- At most 256 rounds, so that each round number `0, ..., 255` fits in one byte.
      if preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 then
        .ok (UInt64.ofNat
          (Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat index.toNat))
      else .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT)
    else .error (.countTooLarge count)
  else .error (.indexOutOfRange index count)

/-- Cut committee `index` of `count` from the supplied shuffle of the indices.

Every position read must exist and point into the indices.

The result agrees with the rule when the positions are the shuffle of the list.

After the arithmetic checks, an empty range gives an empty committee, even past the end. -/
def shuffledCommittee (indices : Array ValidatorIndex)
    -- The shuffle is an argument, so the committees of an epoch can share one.
    (shuffled : Array UInt64) (index count : UInt64) :
    Except ShuffleError (Array ValidatorIndex) := do
  -- The first bound fits in 64 bits, there is at least one committee, and the second bound fits.
  ensure (indices.size * index.toNat < 2 ^ 64) (.overflow indices.size index)
  ensure (count ≠ 0) (.noCommittee index)
  ensure (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64)
    (.overflow indices.size index)
  -- The committee spans `floor(L * i / c)` up to, not including, `floor(L * (i + 1) / c)`.
  --
  -- Here `L` is the number of indices, `i` the committee and `c` the count of committees.
  let start := indices.size * index.toNat / count.toNat
  let stop := indices.size * (index.toNat + 1) / count.toNat
  -- Only a committee at or past the count can have a nonempty range past the indices.
  --
  -- Report its first position outside the indices before reading any shuffled position.
  ensure (¬ (start < stop ∧ indices.size < stop))
    (.indexOutOfRange (UInt64.ofNat (max start indices.size)) (UInt64.ofNat indices.size))
  -- Member `j` of the committee is the index at shuffled position `floor(L * i / c) + j`.
  List.toArray <$> (List.range (stop - start)).mapM fun i => do
    -- A caller can supply too few positions, or one that points past the indices.
    let some position := shuffled[start + i]?
      | throw (.indexOutOfRange (UInt64.ofNat (start + i)) (UInt64.ofNat shuffled.size))
    let some member := indices[position.toNat]?
      | throw (.indexOutOfRange position (UInt64.ofNat indices.size))
    return member

/-- Committee `index` of `count`, cut from the shuffled list of indices.

It shuffles only for a nonempty committee inside the list, whose bounds fit in 64 bits.

Such a committee fails as the shuffle does, above 256 rounds, or above `2^40` indices with a round.

Any other committee reads no shuffled position, so the cut gives it an error or no member. -/
def computeCommittee (preset : Preset) (indices : Array ValidatorIndex) (seed : Bytes32)
    (index count : UInt64) : Except ShuffleError (Array ValidatorIndex) := do
  -- The committee spans `floor(L * i / c)` up to, not including, `floor(L * (i + 1) / c)`.
  let start := indices.size * index.toNat / count.toNat
  let stop := indices.size * (index.toNat + 1) / count.toNat
  -- The shuffle of all the indices with the seed, when the committee reads a position of it.
  let shuffled ← if start < stop ∧ stop ≤ indices.size ∧
      indices.size * (index.toNat + 1) < 2 ^ 64 then
    computeShuffledPermutation preset (UInt64.ofNat indices.size) seed
  else pure #[]
  -- The committee cut from it, after the checks of its bounds.
  shuffledCommittee indices shuffled index count

end EthLib.Consensus
