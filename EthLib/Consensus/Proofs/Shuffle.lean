module

public import EthLib.Consensus.DataAvailability.Custody
public import EthLib.Consensus.Shuffle
public import EthLib.Networking.Gossip.Subnet
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the shuffle moves each index on its own

A round hashes each bucket of positions once, for all indices.

It gives each index the value that one round of swap-or-not gives it alone.

So the shuffled list holds, at each index, the result of every round on that index.

The shuffle, custody and subnet errors share one Python class, and no two of them share a code.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Two errors with one code come from one constructor. -/
theorem ShuffleError.code_injective (e₁ e₂ : ShuffleError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ShuffleError.code

/-- A shuffle error never has the code of a custody error, which shares its Python class. -/
theorem ShuffleError.code_ne_custody (e : ShuffleError)
    (c : DataAvailability.CustodyError) : e.code ≠ c.code := by
  cases e <;> cases c <;> simp only [ShuffleError.code, DataAvailability.CustodyError.code] <;>
    decide

/-- A shuffle error never has the code of a subnet error, which shares its Python class. -/
theorem ShuffleError.code_ne_subnet {ε : Type} (e : ShuffleError)
    (s : Networking.Gossip.SubnetError ε) : e.code ≠ s.code := by
  cases e <;> cases s <;> simp only [ShuffleError.code, Networking.Gossip.SubnetError.code] <;>
    decide

/-- A custody error never has the code of a subnet error, which shares its Python class. -/
theorem _root_.EthLib.Consensus.DataAvailability.CustodyError.code_ne_subnet {ε : Type}
    (c : DataAvailability.CustodyError) (s : Networking.Gossip.SubnetError ε) :
    c.code ≠ s.code := by
  cases c <;> cases s <;>
    simp only [DataAvailability.CustodyError.code, Networking.Gossip.SubnetError.code] <;> decide

namespace Shuffle

/-- The 32 bytes of the bits of a bucket are the SHA-256 digest of its input. -/
theorem bytesOfVector_bucketBits (seed : Bytes32) (round bucket : Nat) :
    bytesOfVector (bucketBits seed round bucket) =
      Cryptography.Hash.Sha256.hash (bucketInput seed round bucket) := rfl

/-- A bit reads the same from 32 bytes as from their byte array, for every position. -/
theorem bitAt_eq_byteRead (bits : Bytes32) (position : Nat) :
    bitAt bits position =
      (((bytesOfVector bits)[position % 256 / 8]?.getD 0) >>>
        (position % 8).toUInt8 &&& 1 == 1) := by
  have h : position % 256 / 8 < 32 := by
    have := Nat.mod_lt position (by decide : 0 < 256)
    omega
  have hb : position % 256 / 8 < (bytesOfVector bits).size := by
    simpa [bytesOfVector, ByteArray.size] using h
  rw [getElem?_pos (bytesOfVector bits) (position % 256 / 8) hb]
  rfl

/-- An all-zero bucket has no set bit, for every position. -/
theorem bitAt_replicate_zero (position : Nat) :
    bitAt (Vector.replicate 32 0) position = false := by
  simp [bitAt]

/-- A round that hashes each bucket once agrees with byte-array buckets, for every index. -/
theorem round_eq_byteArray (seed : Bytes32) (count roundNumber : Nat) (indices : Array Nat) :
    -- The round on the indices is the map below.
    round seed count roundNumber indices =
      -- The `count / 256 + 1` buckets are the SHA-256 digests of their inputs, as byte arrays.
      let buckets := Array.ofFn (n := count / 256 + 1) fun bucket =>
        Cryptography.Hash.Sha256.hash (bucketInput seed roundNumber bucket.val)
      -- A bit reads from its bucket, and a position whose bucket is absent reads a zero bit.
      let bit position :=
        (buckets.getD (position / 256) ByteArray.empty)[position % 256 / 8]?.getD 0 >>>
          (position % 8).toUInt8 &&& 1 == 1
      -- Each index goes through the swap or not with the pivot of the round and those bits.
      indices.map (swapOrNot count (pivot seed roundNumber count) bit) := by
  unfold round
  dsimp only
  apply Array.map_congr_left
  intro index _
  unfold swapOrNot
  dsimp only
  by_cases h : max index ((pivot seed roundNumber count + count - index) % count) / 256 <
      count / 256 + 1
  · simp [Array.getD_eq_getD_getElem?, h, bitAt_eq_byteRead,
      bytesOfVector_bucketBits]
  · simp [Array.getD_eq_getD_getElem?, h, bitAt_replicate_zero]

/-- A round on one index reads each bit from the SHA-256 digest of the input of its bucket. -/
theorem indexRound_eq_byteArray (seed : Bytes32) (count roundNumber index : Nat) :
    indexRound seed count roundNumber index =
      swapOrNot count (pivot seed roundNumber count)
        (fun position =>
          (Cryptography.Hash.Sha256.hash
            (bucketInput seed roundNumber (position / 256)))[position % 256 / 8]?.getD 0 >>>
              (position % 8).toUInt8 &&& 1 == 1) index := by
  simp [indexRound, bitAt_eq_byteRead, bytesOfVector_bucketBits]

/-- Swap-or-not keeps an index below the count. -/
theorem swapOrNot_lt {count pivot index : Nat} {bit : Nat → Bool} (lt : index < count) :
    swapOrNot count pivot bit index < count := by
  unfold swapOrNot
  dsimp only
  split
  · exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  · exact lt

/-- One round of an index below the count keeps it below the count. -/
theorem indexRound_lt {seed : Bytes32} {count roundNumber index : Nat} (lt : index < count) :
    indexRound seed count roundNumber index < count :=
  swapOrNot_lt lt

/-- A round on indices below the count is the round of each index on its own. -/
theorem round_eq_map {seed : Bytes32} {count roundNumber : Nat} {indices : Array Nat}
    (bounded : ∀ index ∈ indices, index < count) :
    round seed count roundNumber indices = indices.map (indexRound seed count roundNumber) := by
  unfold round indexRound
  apply Array.map_congr_left
  intro index mem
  have lt := bounded index mem
  unfold swapOrNot
  dsimp only
  -- The position read is below the count, so its bucket is one of the hashed buckets.
  have flipLt : (pivot seed roundNumber count + count - index) % count < count :=
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  have bucketLt : max index ((pivot seed roundNumber count + count - index) % count) / 256 <
      count / 256 + 1 := by
    have : max index ((pivot seed roundNumber count + count - index) % count) < count :=
      Nat.max_lt.mpr ⟨lt, flipLt⟩
    have := Nat.div_le_div_right (c := 256) (Nat.le_of_lt this)
    omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, bucketLt, dite_true,
    Option.getD_some]

/-- A round keeps every index below the count. -/
theorem round_bounded {seed : Bytes32} {count roundNumber : Nat} {indices : Array Nat}
    (bounded : ∀ index ∈ indices, index < count) :
    ∀ index ∈ round seed count roundNumber indices, index < count := by
  rw [round_eq_map bounded]
  intro index mem
  obtain ⟨original, member, rfl⟩ := Array.mem_map.mp mem
  exact indexRound_lt (bounded original member)

/-- Rounds on indices below the count are the rounds of each index on its own. -/
theorem foldl_round_eq_map {seed : Bytes32} {count : Nat} (rounds : List Nat)
    {indices : Array Nat} (bounded : ∀ index ∈ indices, index < count) :
    rounds.foldl (fun indices roundNumber => round seed count roundNumber indices) indices =
      indices.map fun index =>
        rounds.foldl (fun index roundNumber => indexRound seed count roundNumber index) index := by
  induction rounds generalizing indices with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons]
    rw [ih (round_bounded bounded), round_eq_map bounded, Array.map_map]
    rfl

/-- A fold gives the same result with two steps that agree on each element of the list. -/
theorem foldl_congr_mem {α β : Type} {f g : α → β → α} :
    ∀ (list : List β) (init : α), (∀ b ∈ list, ∀ a, f a b = g a b) →
      list.foldl f init = list.foldl g init
  | [], _, _ => rfl
  | b :: rest, init, agree => by
    rw [List.foldl_cons, List.foldl_cons, agree b List.mem_cons_self init]
    exact foldl_congr_mem rest _ fun b' mem => agree b' (List.mem_cons_of_mem _ mem)

/-- The shuffle of one index with the pivots computed first is each round in turn on that index.

Each round there hashes its pivot again, as the rule for one index does. -/
theorem shuffledIndex_eq_foldl (rounds : Nat) (seed : Bytes32) (count index : Nat) :
    shuffledIndex rounds seed count index =
      (List.range rounds).foldl (fun index roundNumber => indexRound seed count roundNumber index)
        index := by
  unfold shuffledIndex shuffledIndexBy
  rw [pivots, Array.size_ofFn]
  apply foldl_congr_mem
  intro roundNumber mem position
  have lt := List.mem_range.mp mem
  simp [indexRound, Array.getD_eq_getD_getElem?, lt]

/-- The batch holds, at each index below the count, every round applied to that index. -/
theorem shuffledPositions_getElem {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) :
    (shuffledPositions rounds seed count)[index]? =
      some (UInt64.ofNat (shuffledIndex rounds seed count index)) := by
  unfold shuffledPositions
  rw [foldl_round_eq_map _ (fun i mem => Array.mem_range.mp mem)]
  simp [lt, shuffledIndex_eq_foldl]

/-- The batch has one entry for each index below the count. -/
theorem shuffledPositions_size (rounds : Nat) (seed : Bytes32) (count : Nat) :
    (shuffledPositions rounds seed count).size = count := by
  unfold shuffledPositions
  rw [foldl_round_eq_map _ (fun i mem => Array.mem_range.mp mem)]
  simp

end Shuffle

/-- A count of at most `2^40`, or any count with no round, has the batch of every round.

The preset must have at most 256 rounds.

Each bucket of 256 positions has a four-byte number, so `2^32 * 256 = 2^40` positions.

Each round has a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledPermutation_eq {preset : Preset} {count : UInt64} {seed : Bytes32}
    (fits : preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    computeShuffledPermutation preset count seed =
      .ok (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat) := by
  simp [computeShuffledPermutation, fits, rounds]

/-- A count above `2^40` has no permutation, when the preset has a round. -/
theorem computeShuffledPermutation_countTooLarge {preset : Preset} {count : UInt64}
    {seed : Bytes32} (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0) (large : 2 ^ 40 < count.toNat) :
    computeShuffledPermutation preset count seed = .error (.countTooLarge count) := by
  simp [computeShuffledPermutation, shuffles, Nat.not_le.mpr large]

/-- The permutation fails for the round count exactly when the count fits and the rounds do not.

So it fails for the rounds only when the count passes its check and some round is numbered 256.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
theorem computeShuffledPermutation_eq_roundCountTooLarge_iff {preset : Preset} {count : UInt64}
    {seed : Bytes32} :
    computeShuffledPermutation preset count seed =
        .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT) ↔
      count.toNat ≤ 2 ^ 40 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat := by
  by_cases fits : count.toNat ≤ 2 ^ 40 <;>
    by_cases rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 <;>
    by_cases none : preset.SHUFFLE_ROUND_COUNT = 0 <;>
    simp [computeShuffledPermutation, fits, rounds, none] <;> omega

/-- A preset of more than 256 rounds has no permutation of a count of at most `2^40`.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledPermutation_roundCountTooLarge {preset : Preset} {count : UInt64}
    {seed : Bytes32} (fits : count.toNat ≤ 2 ^ 40)
    (large : 256 < preset.SHUFFLE_ROUND_COUNT.toNat) :
    computeShuffledPermutation preset count seed =
      .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT) :=
  computeShuffledPermutation_eq_roundCountTooLarge_iff.mpr ⟨fits, large⟩

/-- A permutation that has a value has at most 256 rounds, and a count of at most `2^40`.

The count may be larger only with no round.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledPermutation_ok {preset : Preset} {count : UInt64} {seed : Bytes32}
    {shuffled : Array UInt64}
    (computed : computeShuffledPermutation preset count seed = .ok shuffled) :
    (preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40) ∧
      preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧
      shuffled = Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat := by
  by_cases fits : preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40
  · by_cases rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256
    · rw [computeShuffledPermutation_eq fits rounds, Except.ok.injEq] at computed
      exact ⟨fits, rounds, computed.symm⟩
    · simp [computeShuffledPermutation, fits, rounds] at computed
  · simp [computeShuffledPermutation, fits] at computed

/-- The shuffled position of an index below the count is every round applied to it.

The count must be at most `2^40` when there is a round, and the preset at most 256 rounds.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledIndex_eq {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (lt : index < count) (fits : preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    computeShuffledIndex preset index count seed =
      .ok (UInt64.ofNat
        (Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat index.toNat)) := by
  simp [computeShuffledIndex, lt, fits, rounds]

/-- An index below a count above `2^40` has no shuffled position, when the preset has a round. -/
theorem computeShuffledIndex_of_large {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (lt : index < count) (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    (large : 2 ^ 40 < count.toNat) :
    computeShuffledIndex preset index count seed = .error (.countTooLarge count) := by
  simp [computeShuffledIndex, lt, shuffles, Nat.not_le.mpr large]

/-- The shuffled index fails for the round count exactly when the other inputs are valid.

That is when the index is below the count, the count fits, and there are more than 256 rounds.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
theorem computeShuffledIndex_eq_roundCountTooLarge_iff {preset : Preset}
    {index count : UInt64} {seed : Bytes32} :
    computeShuffledIndex preset index count seed =
        .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT) ↔
      index < count ∧ count.toNat ≤ 2 ^ 40 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat := by
  by_cases lt : index < count <;> by_cases fits : count.toNat ≤ 2 ^ 40 <;>
    by_cases rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 <;>
    by_cases none : preset.SHUFFLE_ROUND_COUNT = 0 <;>
    simp [computeShuffledIndex, lt, fits, rounds, none] <;> omega

/-- A preset of more than 256 rounds gives no shuffled position to an index below the count.

The count must be at most `2^40`, since a larger count fails first for the count.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledIndex_of_roundCountTooLarge {preset : Preset} {index count : UInt64}
    {seed : Bytes32} (lt : index < count) (fits : count.toNat ≤ 2 ^ 40)
    (large : 256 < preset.SHUFFLE_ROUND_COUNT.toNat) :
    computeShuffledIndex preset index count seed =
      .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT) :=
  computeShuffledIndex_eq_roundCountTooLarge_iff.mpr ⟨lt, fits, large⟩

/-- An index at or above the count has no shuffled position. -/
theorem computeShuffledIndex_of_le {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (le : count ≤ index) :
    computeShuffledIndex preset index count seed = .error (.indexOutOfRange index count) := by
  simp [computeShuffledIndex, UInt64.not_lt.mpr le]

/-- The mainnet and minimal presets shuffle with at most 256 rounds.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
theorem shuffleRoundCount_le_presets :
    Preset.mainnet.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧
      Preset.minimal.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
  decide

end EthLib.Consensus
