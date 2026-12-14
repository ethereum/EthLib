module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Shuffle
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the shuffle is a permutation

Each round of swap-or-not undoes itself on the indices below the count.

So running the rounds again in reverse order gives each index back.

The committees cut from a list of indices then hold each of its entries exactly once.

Each check of a cut fails under an exact condition, and the committee sizes differ by at most one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

namespace Shuffle

/-- The reflection of the reflection of an index about a pivot is the index. -/
theorem reflect_reflect {count pivot index : Nat} (pivotLt : pivot < count)
    (indexLt : index < count) :
    (pivot + count - (pivot + count - index) % count) % count = index := by
  by_cases le : index ≤ pivot
  · -- The reflection is `pivot - index`, below the count.
    have first : (pivot + count - index) % count = pivot - index := by
      rw [show pivot + count - index = (pivot - index) + count by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [first, show pivot + count - (pivot - index) = index + count by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt indexLt]
  · -- The reflection is `pivot + count - index`, below the count.
    have first : (pivot + count - index) % count = pivot + count - index :=
      Nat.mod_eq_of_lt (by omega)
    rw [first, show pivot + count - (pivot + count - index) = index by omega,
      Nat.mod_eq_of_lt indexLt]

/-- Swap-or-not undoes itself on an index below the count, when the pivot is below it. -/
theorem swapOrNot_swapOrNot {count pivot index : Nat} {bit : Nat → Bool}
    (pivotLt : pivot < count) (indexLt : index < count) :
    swapOrNot count pivot bit (swapOrNot count pivot bit index) = index := by
  have back := reflect_reflect pivotLt indexLt
  unfold swapOrNot
  dsimp only
  by_cases swaps : bit (max index ((pivot + count - index) % count)) = true
  · -- The pair reads the same bit from its other member, since the maximum is symmetric.
    simp only [swaps, ↓reduceIte]
    rw [back, Nat.max_comm]
    simp [swaps]
  · simp [swaps]

/-- The pivot of a round is below the count, when the count is positive. -/
theorem pivot_lt {seed : Bytes32} {roundNumber count : Nat} (positive : 0 < count) :
    pivot seed roundNumber count < count :=
  Nat.mod_lt _ positive

/-- One round of swap-or-not undoes itself on an index below the count. -/
theorem indexRound_indexRound {seed : Bytes32} {count roundNumber index : Nat}
    (lt : index < count) :
    indexRound seed count roundNumber (indexRound seed count roundNumber index) = index :=
  swapOrNot_swapOrNot (pivot_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)) lt

/-- The rounds in reverse order, which undo the shuffle. -/
def unshuffledIndex (rounds : Nat) (seed : Bytes32) (count index : Nat) : Nat :=
  (List.range rounds).reverse.foldl
    (fun index roundNumber => indexRound seed count roundNumber index) index

/-- Rounds keep an index below the count. -/
theorem foldl_indexRound_lt {seed : Bytes32} {count : Nat} (rounds : List Nat) {index : Nat}
    (lt : index < count) :
    rounds.foldl (fun index roundNumber => indexRound seed count roundNumber index) index <
      count := by
  induction rounds generalizing index with
  | nil => exact lt
  | cons first rest ih => exact ih (indexRound_lt lt)

/-- Rounds, then the same rounds in reverse order, give an index below the count back. -/
theorem foldl_reverse_foldl {seed : Bytes32} {count : Nat} (rounds : List Nat) {index : Nat}
    (lt : index < count) :
    rounds.reverse.foldl (fun index roundNumber => indexRound seed count roundNumber index)
        (rounds.foldl (fun index roundNumber => indexRound seed count roundNumber index) index) =
      index := by
  induction rounds generalizing index with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (indexRound_lt lt), indexRound_indexRound lt]

/-- The reverse rounds undo the shuffle of an index below the count. -/
theorem unshuffledIndex_shuffledIndex {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) :
    unshuffledIndex rounds seed count (shuffledIndex rounds seed count index) = index := by
  rw [shuffledIndex_eq_foldl]
  exact foldl_reverse_foldl _ lt

/-- The shuffle undoes the reverse rounds on an index below the count. -/
theorem shuffledIndex_unshuffledIndex {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) :
    shuffledIndex rounds seed count (unshuffledIndex rounds seed count index) = index := by
  rw [shuffledIndex_eq_foldl]
  have := foldl_reverse_foldl (seed := seed) (count := count) (List.range rounds).reverse lt
  rwa [List.reverse_reverse] at this

/-- The shuffle keeps an index below the count. -/
theorem shuffledIndex_lt {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) : shuffledIndex rounds seed count index < count := by
  rw [shuffledIndex_eq_foldl]
  exact foldl_indexRound_lt _ lt

/-- The reverse rounds keep an index below the count. -/
theorem unshuffledIndex_lt {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) : unshuffledIndex rounds seed count index < count :=
  foldl_indexRound_lt _ lt

/-- Two indices below the count with one shuffled position are equal. -/
theorem shuffledIndex_injective {rounds : Nat} {seed : Bytes32} {count first second : Nat}
    (firstLt : first < count) (secondLt : second < count)
    (same : shuffledIndex rounds seed count first = shuffledIndex rounds seed count second) :
    first = second := by
  rw [← unshuffledIndex_shuffledIndex (rounds := rounds) (seed := seed) firstLt, same,
    unshuffledIndex_shuffledIndex secondLt]

/-- The batch of shuffled positions is a permutation of the indices below the count.

The count must be below `2^64`, so that each position fits in 64 bits. -/
theorem shuffledPositions_perm (rounds : Nat) (seed : Bytes32) {count : Nat}
    (countFits : count < 2 ^ 64) :
    List.Perm ((shuffledPositions rounds seed count).toList.map UInt64.toNat)
      (List.range count) := by
  let shuffle := shuffledIndex rounds seed count
  -- The list is the shuffle of each index below the count.
  have listed : (shuffledPositions rounds seed count).toList.map UInt64.toNat =
      (List.range count).map shuffle := by
    apply List.ext_getElem?
    intro index
    by_cases lt : index < count
    · have fits : shuffle index < 2 ^ 64 := Nat.lt_trans (shuffledIndex_lt lt) countFits
      simp [List.getElem?_map, shuffledPositions_getElem lt, lt, shuffle,
        Nat.mod_eq_of_lt fits]
    · have size := shuffledPositions_size rounds seed count
      simp [List.getElem?_map, lt]
      omega
  rw [listed]
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro index
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨original, lt, rfl⟩
      exact shuffledIndex_lt lt
    · intro lt
      exact ⟨_, unshuffledIndex_lt lt, shuffledIndex_unshuffledIndex lt⟩
  · rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp_of_mem fun firstMem secondMem differ same =>
      differ (shuffledIndex_injective (List.mem_range.mp firstMem)
        (List.mem_range.mp secondMem) same)

/-- The indices in shuffled order: at each place, the index at the shuffled position. -/
def shuffledIndices (preset : Preset) (indices : Array ValidatorIndex) (seed : Bytes32) :
    List ValidatorIndex :=
  let shuffled := shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size
  (List.range indices.size).map fun place => indices.getD (shuffled.getD place 0).toNat 0

/-- The indices in shuffled order are a permutation of the indices. -/
theorem shuffledIndices_perm (preset : Preset) {indices : Array ValidatorIndex} (seed : Bytes32)
    (fits : indices.size < 2 ^ 64) :
    List.Perm (shuffledIndices preset indices seed) indices.toList := by
  have perm := shuffledPositions_perm preset.SHUFFLE_ROUND_COUNT.toNat seed fits
  have size' := shuffledPositions_size preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size
  -- Reading the indices at a permutation of their positions permutes them.
  have read := perm.map fun position => indices.getD position 0
  rw [List.map_map] at read
  have whole : (List.range indices.size).map (fun position => indices.getD position 0) =
      indices.toList := by
    apply List.ext_getElem (by simp)
    intro place lt _
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?,
      Array.getElem_toList]
    simp at lt
    simp [lt]
  rw [whole] at read
  refine List.Perm.trans ?_ read
  apply List.Perm.of_eq
  apply List.ext_getElem (by simp [shuffledIndices, size'])
  intro place lt _
  simp only [shuffledIndices, List.length_map, List.length_range] at lt
  simp [shuffledIndices, Function.comp_def, Array.getD_eq_getD_getElem?, size', lt]

/-- Slices between the bounds of consecutive parts, from bound zero, tile the list. -/
theorem flatMap_slices {α : Type} (list : List α) (bound : Nat → Nat) (zero : bound 0 = 0)
    (mono : ∀ part, bound part ≤ bound (part + 1)) (parts : Nat) :
    (List.range parts).flatMap (fun part =>
        (list.drop (bound part)).take (bound (part + 1) - bound part)) =
      list.take (bound parts) := by
  induction parts with
  | zero => simp [zero]
  | succ parts ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, ← List.take_add,
      Nat.add_sub_cancel' (mono parts)]

end Shuffle

/-- A committee cut from at most `2^40` indices reads the batch of shuffled positions.

The preset must have at most 256 rounds. -/
theorem computeCommittee_of_le {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    computeCommittee preset indices seed index count =
      shuffledCommittee indices
        (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size) index
        count := by
  have sizeEq : (UInt64.ofNat indices.size).toNat = indices.size :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
  rw [computeCommittee, computeShuffledPermutation_eq (by rw [sizeEq]; exact small) rounds, sizeEq]
  rfl

namespace Shuffle

/-- The gap between the bounds of committee `index` out of `count` for `size` indices.

It is zero for a zero count. -/
def committeeSize (size count index : Nat) : Nat :=
  size * (index + 1) / count - size * index / count

private theorem committeeSize_eq_add_ite {size count : Nat} (index : Nat)
    (positive : 0 < count) :
    committeeSize size count index = size / count +
      (if count ≤ size * index % count + size % count then 1 else 0) := by
  unfold committeeSize
  rw [Nat.mul_succ, Nat.add_div positive, Nat.add_assoc, Nat.add_sub_cancel_left]

/-- A committee's size is the number of indices divided by the count, rounded down, or one more. -/
theorem committeeSize_eq_div_or_add_one {size count : Nat} (index : Nat) :
    committeeSize size count index = size / count ∨
      committeeSize size count index = size / count + 1 := by
  rcases Nat.eq_zero_or_pos count with zero | positive
  · subst zero
    simp [committeeSize]
  rw [committeeSize_eq_add_ite index positive]
  split <;> simp

/-- For a positive count, a committee is one larger exactly when two remainders reach the count.

They are `L * i` and `L` modulo the count, for `L` indices and committee `i`. -/
theorem committeeSize_eq_div_add_one_iff {size count : Nat} (index : Nat)
    (positive : 0 < count) :
    committeeSize size count index = size / count + 1 ↔
      count ≤ size * index % count + size % count := by
  rw [committeeSize_eq_add_ite index positive]
  split <;> simp_all

private theorem sum_committeeSize_range (size count n : Nat) :
    ((List.range n).map (committeeSize size count)).sum = size * n / count := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton, committeeSize]
    have ordered : size * n / count ≤ size * (n + 1) / count :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ n))
    exact Nat.add_sub_of_le ordered

/-- For a positive count, the committee sizes add up to the number of indices. -/
theorem sum_committeeSize {size count : Nat} (positive : 0 < count) :
    ((List.range count).map (committeeSize size count)).sum = size := by
  rw [sum_committeeSize_range, Nat.mul_div_cancel _ positive]

private theorem sum_map_eq_length_mul_add_countP {list : List Nat} {f : Nat → Nat}
    {base : Nat} (sizes : ∀ i ∈ list, f i = base ∨ f i = base + 1) :
    (list.map f).sum = list.length * base + list.countP (fun i => decide (base < f i)) := by
  induction list with
  | nil => simp
  | cons i rest ih =>
    have tail := ih (fun j mem => sizes j (List.mem_cons_of_mem i mem))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, tail]
    rcases sizes i List.mem_cons_self with same | larger
    · simp [same, Nat.succ_mul]; omega
    · simp [larger, Nat.succ_mul]; omega

/-- For a positive count, the number of indices mod the count is the number of larger committees. -/
theorem countP_div_lt_committeeSize {size count : Nat} (positive : 0 < count) :
    (List.range count).countP (fun i => decide (size / count < committeeSize size count i)) =
      size % count := by
  have total := sum_map_eq_length_mul_add_countP (list := List.range count)
    (fun i _ => committeeSize_eq_div_or_add_one (size := size) (count := count) i)
  rw [sum_committeeSize positive, List.length_range] at total
  have split := Nat.div_add_mod size count
  omega

/-- The number of empty committees is the count minus the number of indices.

It is zero when there are at least as many indices as committees. -/
theorem countP_committeeSize_eq_zero (size count : Nat) :
    (List.range count).countP (fun i => decide (committeeSize size count i = 0)) =
      count - size := by
  rcases Nat.eq_zero_or_pos count with zero | positive
  · subst zero
    simp
  rcases Nat.lt_or_ge size count with more | atLeast
  · have large := countP_div_lt_committeeSize (size := size) positive
    rw [Nat.div_eq_of_lt more, Nat.mod_eq_of_lt more] at large
    have total := List.length_eq_countP_add_countP (l := List.range count)
      (fun i => decide (committeeSize size count i = 0))
    rw [List.length_range] at total
    have complement :
        (List.range count).countP
          (fun i => decide (¬decide (committeeSize size count i = 0) = true)) =
        (List.range count).countP (fun i => decide (0 < committeeSize size count i)) := by
      apply List.countP_congr
      intro i _
      by_cases zero : committeeSize size count i = 0
      · simp [zero]
      · simp [zero, Nat.pos_of_ne_zero zero]
    rw [complement, large] at total
    omega
  -- With at least as many indices as committees, every committee has a member.
  rw [Nat.sub_eq_zero_of_le atLeast, List.countP_eq_zero]
  intro i _
  have one : 1 ≤ size / count := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  rcases committeeSize_eq_div_or_add_one (size := size) (count := count) i with sized | sized <;>
    simp [sized] <;> omega

private theorem le_div_of_le {size index count : Nat} (positive : 0 < count)
    (past : count ≤ index) : size ≤ size * index / count :=
  (Nat.le_div_iff_mul_le positive).mpr (Nat.mul_le_mul_left _ past)

-- The bound check of a cut fails exactly for a nonempty range of a committee past the last one.
private theorem past_iff {size index count : Nat} (positive : 0 < count) :
    (size * index / count < size * (index + 1) / count ∧ size < size * (index + 1) / count) ↔
      count ≤ index ∧ size * index / count < size * (index + 1) / count := by
  constructor
  · rintro ⟨nonempty, past⟩
    refine ⟨Nat.le_of_not_lt fun lt => ?_, nonempty⟩
    have : size * (index + 1) / count ≤ size :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm count]; exact Nat.mul_le_mul_left _ lt)
    omega
  · rintro ⟨past, nonempty⟩
    exact ⟨nonempty, Nat.lt_of_le_of_lt (le_div_of_le positive past) nonempty⟩

end Shuffle

/-- A committee that has a value is cut from at most `2^40` indices.

The number of indices must be below `2^64`. -/
theorem le_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (sizeFits : indices.size < 2 ^ 64)
    (computed : computeCommittee preset indices seed index count = .ok committee) :
    indices.size ≤ 2 ^ 40 := by
  have sizeEq : (UInt64.ofNat indices.size).toNat = indices.size := Nat.mod_eq_of_lt sizeFits
  refine Nat.le_of_not_lt fun large => ?_
  rw [computeCommittee, computeShuffledPermutation_countTooLarge
    (by rw [sizeEq]; exact large)] at computed
  cases computed

/-- A committee that has a value comes from a preset of at most 256 rounds. -/
theorem shuffleRoundCount_le_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee) :
    preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
  unfold computeCommittee at computed
  cases shuffle : computeShuffledPermutation preset (UInt64.ofNat indices.size) seed with
  | error e => simp [shuffle, bind, Except.bind] at computed
  | ok shuffled => exact (computeShuffledPermutation_ok shuffle).2.1

/-- Committee `index` of `count` is the slice of the shuffled indices between its bounds. -/
theorem computeCommittee_eq {preset : Preset} {indices : Array ValidatorIndex} {seed : Bytes32}
    {index count : UInt64} (lt : index < count) (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    (fits : indices.size * count.toNat < 2 ^ 64) :
    computeCommittee preset indices seed index count =
      .ok (((Shuffle.shuffledIndices preset indices seed).drop
          (indices.size * index.toNat / count.toNat)).take
        (indices.size * (index.toNat + 1) / count.toNat -
          indices.size * index.toNat / count.toNat)).toArray := by
  have natLt : index.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp lt
  have positive : count ≠ 0 := by
    intro zero
    simp [zero] at natLt
  have bound : indices.size * (index.toNat + 1) ≤ indices.size * count.toNat :=
    Nat.mul_le_mul_left _ natLt
  have stopLe : indices.size * (index.toNat + 1) / count.toNat ≤ indices.size := by
    exact Nat.div_le_of_le_mul (Nat.le_trans bound (Nat.le_of_eq (Nat.mul_comm _ _)))
  have below : index.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt natLt count.toNat_lt
  rw [computeCommittee_of_le small rounds]
  simp only [shuffledCommittee, positive, below,
    Nat.lt_of_le_of_lt bound fits, and_self,
    Nat.not_lt.mpr stopLe, and_false, ↓reduceIte]
  congr 2
  apply List.ext_getElem (by simp [Shuffle.shuffledIndices]; omega)
  intro place lt _
  simp [Shuffle.shuffledIndices]

/-- A committee whose position is below the count is cut.

It needs the number of indices times one more than the position to be below `2^64`. -/
theorem shuffledCommittee_ok {indices : Array ValidatorIndex} {shuffled : Array UInt64}
    {index count : UInt64} (inside : index < count)
    (fits : indices.size * (index.toNat + 1) < 2 ^ 64) :
    ∃ committee, shuffledCommittee indices shuffled index count = .ok committee := by
  have natLt : index.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp inside
  have positive : count ≠ 0 := by
    intro zero
    simp [zero] at natLt
  have bound : indices.size * (index.toNat + 1) ≤ indices.size * count.toNat :=
    Nat.mul_le_mul_left _ natLt
  have stopLe : indices.size * (index.toNat + 1) / count.toNat ≤ indices.size :=
    Nat.div_le_of_le_mul (Nat.le_trans bound (Nat.le_of_eq (Nat.mul_comm _ _)))
  have below : index.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt natLt count.toNat_lt
  simp only [shuffledCommittee, positive, below, fits, and_self, Nat.not_lt.mpr stopLe, and_false,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A committee that is cut has the number of indices times one past its position below `2^64`. -/
theorem fits_of_shuffledCommittee {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex}
    (cut : shuffledCommittee indices shuffled index count = .ok committee) :
    indices.size * (index.toNat + 1) < 2 ^ 64 := by
  unfold shuffledCommittee at cut
  split at cut
  · exact (by assumption : _ ∧ _).2
  · split at cut <;> cases cut

/-- A committee that is cut has a nonzero count and the size of its range of positions. -/
theorem size_of_shuffledCommittee {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex}
    (cut : shuffledCommittee indices shuffled index count = .ok committee) :
    count ≠ 0 ∧ committee.size = indices.size * (index.toNat + 1) / count.toNat -
      indices.size * index.toNat / count.toNat := by
  unfold shuffledCommittee at cut
  by_cases zero : count = 0
  · simp [zero, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at cut
  by_cases fits : index.toNat + 1 < 18446744073709551616 ∧
      indices.size * (index.toNat + 1) < 18446744073709551616
  · by_cases past : indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat ∧
        indices.size < indices.size * (index.toNat + 1) / count.toNat
    · simp [zero, fits, past, bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw] at cut
    · simp [zero, fits, past, pure, Except.pure] at cut
      subst cut
      simp [zero]
  · simp [zero, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at cut

/-- A committee that is cut has the size of its range of positions. -/
theorem size_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee) :
    committee.size = Shuffle.committeeSize indices.size count.toNat index.toNat := by
  rw [computeCommittee, bind_ok_iff] at computed
  obtain ⟨_, _, cut⟩ := computed
  exact (size_of_shuffledCommittee cut).2

private theorem computeCommittee_size_result (preset : Preset) (indices : Array ValidatorIndex)
    (seed : Bytes32) (index count : UInt64) :
    Array.size <$> computeCommittee preset indices seed index count =
      if 2 ^ 40 < (UInt64.ofNat indices.size).toNat then
        .error (.countTooLarge (UInt64.ofNat indices.size))
      else if 256 < preset.SHUFFLE_ROUND_COUNT.toNat then
        .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT)
      else if count = 0 then .error (.noCommittee index)
      else if index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64 then
        if count ≤ index ∧ indices.size * index.toNat / count.toNat <
            indices.size * (index.toNat + 1) / count.toNat then
          .error (.indexOutOfRange (UInt64.ofNat (indices.size * index.toNat / count.toNat))
            (UInt64.ofNat indices.size))
        else .ok (Shuffle.committeeSize indices.size count.toNat index.toNat)
      else .error (.overflow indices.size index) := by
  by_cases large : 2 ^ 40 < (UInt64.ofNat indices.size).toNat
  · rw [computeCommittee, computeShuffledPermutation_countTooLarge large, ite_eq_left large]; rfl
  have small := Nat.le_of_not_lt large
  by_cases many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat
  · rw [computeCommittee, computeShuffledPermutation_roundCountTooLarge small many,
      ite_eq_right large, ite_eq_left many]; rfl
  rw [computeCommittee, computeShuffledPermutation_eq small (Nat.le_of_not_lt many),
    ok_bind, ite_eq_right large, ite_eq_right many]
  by_cases zero : count = 0
  · simp [shuffledCommittee, zero, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw, Functor.map, Except.map]
  have positive : 0 < count.toNat :=
    Nat.pos_of_ne_zero fun natZero => zero (UInt64.toNat_inj.mp (by simpa using natZero))
  by_cases fits : index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64
  · -- The bound check of the cut fails for a nonempty range past the last committee.
    by_cases past : indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat ∧
        indices.size < indices.size * (index.toNat + 1) / count.toNat
    · have last := (Shuffle.past_iff positive).mp past
      have start := Shuffle.le_div_of_le (size := indices.size) positive last.1
      simp [shuffledCommittee, zero, fits, past, UInt64.le_iff_toNat_le.mpr last.1,
        Nat.max_eq_left start, bind, Except.bind, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw, Functor.map, Except.map]
    · have notLast : ¬ (count ≤ index ∧ indices.size * index.toNat / count.toNat <
          indices.size * (index.toNat + 1) / count.toNat) := fun ⟨le, nonempty⟩ =>
        past ((Shuffle.past_iff positive).mpr ⟨UInt64.le_iff_toNat_le.mp le, nonempty⟩)
      rw [ite_eq_right notLast]
      simp [shuffledCommittee, zero, fits, past, pure, Except.pure, Functor.map, Except.map,
        Shuffle.committeeSize]
  · simp [shuffledCommittee, zero, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw, Functor.map, Except.map]

/-- The shuffle rejects more than `2^40` indices, counted modulo `2^64`, before the rounds. -/
theorem computeCommittee_eq_countTooLarge_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.countTooLarge reported) ↔
      2 ^ 40 < (UInt64.ofNat indices.size).toNat ∧ UInt64.ofNat indices.size = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- The round check fails exactly when there are at most `2^40` indices and over 256 rounds. -/
theorem computeCommittee_eq_roundCountTooLarge_iff {preset : Preset}
    {indices : Array ValidatorIndex} {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.roundCountTooLarge reported) ↔
      (UInt64.ofNat indices.size).toNat ≤ 2 ^ 40 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat ∧
      preset.SHUFFLE_ROUND_COUNT = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A zero committee count fails exactly when the shuffle checks pass. -/
theorem computeCommittee_eq_noCommittee_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.noCommittee reported) ↔
      (UInt64.ofNat indices.size).toNat ≤ 2 ^ 40 ∧
      preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧ count = 0 ∧ index = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- After the shuffle and a nonzero count, a cut overflows exactly when a bound reaches `2^64`.

The bounds are one past the committee, and the number of indices times that. -/
theorem computeCommittee_eq_overflow_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {size : Nat} {reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.overflow size reported) ↔
      (UInt64.ofNat indices.size).toNat ≤ 2 ^ 40 ∧
      preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧ count ≠ 0 ∧
      ¬ (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      indices.size = size ∧ index = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A committee past the last one fails exactly when its range is nonempty and earlier checks pass.

The error names the first position of the range, which is at or past the length of the indices. -/
theorem computeCommittee_eq_indexOutOfRange_iff {preset : Preset}
    {indices : Array ValidatorIndex} {seed : Bytes32} {index count first length : UInt64} :
    computeCommittee preset indices seed index count = .error (.indexOutOfRange first length) ↔
      indices.size ≤ 2 ^ 40 ∧
      preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧ count ≠ 0 ∧
      (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      (count ≤ index ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat) ∧
      UInt64.ofNat (indices.size * index.toNat / count.toNat) = first ∧
      UInt64.ofNat indices.size = length := by
  -- Below the overflow bound, the number of indices is below `2^64`, so it does not wrap.
  have grow := Nat.le_mul_of_pos_right indices.size (Nat.succ_pos index.toNat)
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)
  all_goals exact ⟨fun named => ⟨by omega, by omega, named⟩, fun named => named.2.2⟩

/-- A cut succeeds exactly when every shuffle and cut check passes. -/
theorem exists_computeCommittee_eq_ok_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} :
    (∃ committee, computeCommittee preset indices seed index count = .ok committee) ↔
      indices.size ≤ 2 ^ 40 ∧
      preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧ count ≠ 0 ∧
      (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      ¬ (count ≤ index ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat) := by
  have sized : (∃ committee, computeCommittee preset indices seed index count = .ok committee) ↔
      ∃ committee, computeCommittee preset indices seed index count = .ok committee ∧
        committee.size = Shuffle.committeeSize indices.size count.toNat index.toNat :=
    ⟨fun ⟨committee, computed⟩ => ⟨committee, computed, size_of_computeCommittee computed⟩,
      fun ⟨committee, computed, _⟩ => ⟨committee, computed⟩⟩
  -- Below the overflow bound, the number of indices is below `2^64`, so it does not wrap.
  have grow := Nat.le_mul_of_pos_right indices.size (Nat.succ_pos index.toNat)
  rw [sized, ← map_ok_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A committee with a position past the length of the indices fails.

The error names the first such position, as the spec's bound check on the shuffle does. -/
theorem computeCommittee_past_end {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) (positive : count ≠ 0)
    (below : index.toNat + 1 < 2 ^ 64) (fits : indices.size * (index.toNat + 1) < 2 ^ 64)
    (nonempty : indices.size * index.toNat / count.toNat <
      indices.size * (index.toNat + 1) / count.toNat)
    (past : indices.size < indices.size * (index.toNat + 1) / count.toNat) :
    computeCommittee preset indices seed index count =
      .error (.indexOutOfRange
        (UInt64.ofNat (max (indices.size * index.toNat / count.toNat) indices.size))
        (UInt64.ofNat indices.size)) := by
  have natPositive : 0 < count.toNat :=
    Nat.pos_of_ne_zero fun natZero => positive (UInt64.toNat_inj.mp (by simpa using natZero))
  have last := ((Shuffle.past_iff natPositive).mp ⟨nonempty, past⟩).1
  rw [Nat.max_eq_left (Shuffle.le_div_of_le natPositive last)]
  exact computeCommittee_eq_indexOutOfRange_iff.mpr ⟨small, rounds, positive,
    ⟨below, fits⟩, ⟨UInt64.le_iff_toNat_le.mpr last, Nat.sub_pos_of_lt nonempty⟩, rfl, rfl⟩

/-- A committee with an empty range of positions is empty, wherever the range lies. -/
theorem computeCommittee_empty {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) (positive : count ≠ 0)
    (below : index.toNat + 1 < 2 ^ 64) (fits : indices.size * (index.toNat + 1) < 2 ^ 64)
    (empty : indices.size * (index.toNat + 1) / count.toNat ≤
      indices.size * index.toNat / count.toNat) :
    computeCommittee preset indices seed index count = .ok #[] := by
  obtain ⟨committee, computed⟩ := exists_computeCommittee_eq_ok_iff.mpr
    ⟨small, rounds, positive, ⟨below, fits⟩, fun ⟨_, nonempty⟩ => by
      unfold Shuffle.committeeSize at nonempty
      omega⟩
  have none : committee.size = 0 := by
    rw [size_of_computeCommittee computed, Shuffle.committeeSize]
    omega
  rw [computed, Array.size_eq_zero_iff.mp none]

namespace Shuffle

/-- Committee `index` of `count`, as a slice of the shuffled indices. -/
def committeeSlice (preset : Preset) (indices : Array ValidatorIndex) (seed : Bytes32)
    (count index : Nat) : List ValidatorIndex :=
  ((shuffledIndices preset indices seed).drop (indices.size * index / count)).take
    (indices.size * (index + 1) / count - indices.size * index / count)

end Shuffle

/-- Each committee index below the count gives its slice.

There must be at most `2^40` indices and 256 rounds, and the bounds must fit in 64 bits. -/
theorem computeCommittee_of_mem {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    (fits : indices.size * count.toNat < 2 ^ 64) :
    ∀ index ∈ List.range count.toNat,
      computeCommittee preset indices seed (UInt64.ofNat index) count =
        .ok (Shuffle.committeeSlice preset indices seed count.toNat index).toArray := by
  intro index mem
  have lt := List.mem_range.mp mem
  have natEq : (UInt64.ofNat index).toNat = index :=
    Nat.mod_eq_of_lt (Nat.lt_trans lt count.toNat_lt)
  have ult : UInt64.ofNat index < count := Base.Uint64.toUInt64_lt_of_lt lt
  rw [computeCommittee_eq ult small rounds fits, natEq]
  rfl

/-- All committees exist, for at most `2^40` indices and 256 rounds, and bounds in 64 bits. -/
theorem computeCommittee_mapM {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    (fits : indices.size * count.toNat < 2 ^ 64) :
    (List.range count.toNat).mapM
        (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
      .ok ((List.range count.toNat).map fun index =>
        (Shuffle.committeeSlice preset indices seed count.toNat index).toArray) :=
  Base.mapM_eq_ok_map (computeCommittee_of_mem small rounds fits)

/-- For a positive count, all cuts succeed exactly when the shuffle and the last bound fit. -/
theorem exists_computeCommittee_mapM_eq_ok_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} (positive : 0 < count) :
    (∃ committees, (List.range count.toNat).mapM
      (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
        .ok committees) ↔
      indices.size ≤ 2 ^ 40 ∧ preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 ∧
        indices.size * count.toNat < 2 ^ 64 := by
  constructor
  · rintro ⟨committees, computed⟩
    -- The cut at the last index checks the product of the size and the full count.
    have pos : 0 < count.toNat := UInt64.lt_iff_toNat_lt.mp positive
    have last : count.toNat - 1 < count.toNat := by omega
    have cut := mapM_ok_of_mem computed _ (List.mem_range.mpr last)
    obtain ⟨small, rounds, _, ⟨_, fits⟩, _⟩ := exists_computeCommittee_eq_ok_iff.mp cut
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans last count.toNat_lt),
      Nat.sub_add_cancel pos] at fits
    exact ⟨small, rounds, fits⟩
  · rintro ⟨small, rounds, fits⟩
    exact ⟨_, computeCommittee_mapM small rounds fits⟩

/-- The `count` committees cut from a list of indices partition it.

Their concatenation, in order, is a permutation of the list. -/
theorem computeCommittee_partition {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} {committees : List (Array ValidatorIndex)}
    (fits : indices.size * count.toNat < 2 ^ 64) (positive : 0 < count)
    (computed : (List.range count.toNat).mapM
      (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
        .ok committees) :
    List.Perm (committees.flatMap Array.toList) indices.toList := by
  have sizeFits : indices.size < 2 ^ 64 := by
    have : 1 ≤ count.toNat := UInt64.lt_iff_toNat_lt.mp positive
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ this) fits
  -- The first committee has a value, so the shuffle has one.
  obtain ⟨committee, first⟩ : ∃ committee,
      computeCommittee preset indices seed 0 count = .ok committee := by
    obtain ⟨n, countEq⟩ : ∃ n, count.toNat = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (UInt64.lt_iff_toNat_lt.mp positive)).symm⟩
    rw [countEq, List.range_succ_eq_map, List.mapM_cons] at computed
    cases first : computeCommittee preset indices seed 0 count with
    | error e => simp [first, bind, Except.bind] at computed
    | ok committee => exact ⟨committee, rfl⟩
  have small := le_of_computeCommittee sizeFits first
  have rounds := shuffleRoundCount_le_of_computeCommittee first
  let bound := fun part => indices.size * part / count.toNat
  have listed := computeCommittee_mapM (preset := preset) (seed := seed) small rounds fits
  rw [computed, Except.ok.injEq] at listed
  subst listed
  rw [List.flatMap_map]
  simp only [Shuffle.committeeSlice]
  rw [Shuffle.flatMap_slices _ bound (by simp [bound])
    (fun part => Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ part)))]
  have whole : bound count.toNat = indices.size :=
    Nat.mul_div_cancel _ (UInt64.lt_iff_toNat_lt.mp positive)
  have length : (Shuffle.shuffledIndices preset indices seed).length = indices.size := by
    simp [Shuffle.shuffledIndices]
  rw [whole, ← length, List.take_length]
  exact Shuffle.shuffledIndices_perm preset seed sizeFits

/-- For a positive count, the committees of a successful run together permute the indices. -/
theorem computeCommittee_partition_of_mapM_eq_ok {preset : Preset}
    {indices : Array ValidatorIndex} {seed : Bytes32} {count : UInt64}
    {committees : List (Array ValidatorIndex)} (positive : 0 < count)
    (computed : (List.range count.toNat).mapM
      (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
        .ok committees) :
    List.Perm (committees.flatMap Array.toList) indices.toList := by
  have fits := ((exists_computeCommittee_mapM_eq_ok_iff positive).mp ⟨_, computed⟩).2.2
  exact computeCommittee_partition fits positive computed

/-- Cutting each committee of a count in turn gives, in order, the sizes of their ranges. -/
theorem map_size_of_computeCommittee_mapM {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} {committees : List (Array ValidatorIndex)}
    (computed : (List.range count.toNat).mapM
      (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
        .ok committees) :
    committees.map Array.size =
      (List.range count.toNat).map (Shuffle.committeeSize indices.size count.toNat) := by
  refine (Base.map_of_mapM_ok
    (q := fun i : Nat => Shuffle.committeeSize indices.size count.toNat (UInt64.ofNat i).toNat)
    (fun _ _ ok => size_of_computeCommittee ok) computed).trans ?_
  apply List.map_congr_left
  intro index mem
  have indexNat : (UInt64.ofNat index).toNat = index :=
    Nat.mod_eq_of_lt (Nat.lt_trans (List.mem_range.mp mem) count.toNat_lt)
  simp only [indexNat]

/-- The shuffled position read at a place below the count is below the count.

The count must be below `2^64`, so that each position fits in 64 bits. -/
theorem Shuffle.shuffledPositions_getD_lt {rounds : Nat} {seed : Bytes32} {count place : Nat}
    (countFits : count < 2 ^ 64) (lt : place < count) :
    ((Shuffle.shuffledPositions rounds seed count).getD place 0).toNat < count := by
  have below := Shuffle.shuffledIndex_lt (rounds := rounds) (seed := seed) lt
  rw [Array.getD_eq_getD_getElem?, Shuffle.shuffledPositions_getElem lt, Option.getD_some,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans below countFits)]
  exact below

/-- Each member of a committee is one of the indices it is cut from. -/
theorem mem_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) : member ∈ indices := by
  unfold computeCommittee at computed
  cases shuffle : computeShuffledPermutation preset (UInt64.ofNat indices.size) seed with
  | error e => simp [shuffle, bind, Except.bind] at computed
  | ok shuffled =>
  obtain ⟨_, _, shuffledEq⟩ := computeShuffledPermutation_ok shuffle
  subst shuffledEq
  simp only [shuffle, bind, Except.bind] at computed
  unfold shuffledCommittee at computed
  by_cases zero : count = 0
  · simp [zero, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
  by_cases fits : index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64
  · by_cases past : indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat ∧
        indices.size < indices.size * (index.toNat + 1) / count.toNat
    · simp [zero, fits, past, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed
    · simp [zero, fits, past, pure, Except.pure] at computed
      subst computed
      simp only [List.mem_toArray, List.mem_map, List.mem_range] at mem
      obtain ⟨i, lt, rfl⟩ := mem
      have sizeFits : indices.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) fits.2
      have sizeEq : (UInt64.ofNat indices.size).toNat = indices.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt sizeFits]
      have entry := Shuffle.shuffledPositions_getD_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
        (seed := seed) sizeFits (place := indices.size * index.toNat / count.toNat + i)
        (by omega)
      have sizeMod : indices.size % 18446744073709551616 = indices.size :=
        Nat.mod_eq_of_lt sizeFits
      rw [Array.getD_eq_getD_getElem?] at entry
      rw [sizeMod]
      rw [Array.getElem?_eq_getElem entry, Option.getD_some]
      exact Array.getElem_mem entry
  · simp [zero, fits, bind, Except.bind, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at computed

/-- Each entry of a list of indices is in one of the `count` committees cut from it.

There must be at most `2^40` indices and 256 rounds.

The bounds must fit in 64 bits, and the count must be positive. -/
theorem exists_mem_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} (small : indices.size ≤ 2 ^ 40)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) (fits : indices.size * count.toNat < 2 ^ 64)
    (positive : 0 < count)
    {member : ValidatorIndex} (mem : member ∈ indices) :
    ∃ index < count.toNat, ∃ committee,
      computeCommittee preset indices seed (UInt64.ofNat index) count = .ok committee ∧
        member ∈ committee := by
  have perm := computeCommittee_partition fits positive
    (computeCommittee_mapM (preset := preset) (seed := seed) small rounds fits)
  have inFlat := perm.symm.mem_iff.mp (Array.mem_toList_iff.mpr mem)
  obtain ⟨committee, listed, inCommittee⟩ := List.mem_flatMap.mp inFlat
  obtain ⟨index, inRange, rfl⟩ := List.mem_map.mp listed
  exact ⟨index, List.mem_range.mp inRange, _,
    computeCommittee_of_mem small rounds fits index inRange, Array.mem_toList_iff.mp inCommittee⟩

/-- No entry of a list of indices without repeats is in two of the committees cut from it.

Two committees below the count that both hold one entry are the same committee.

The bounds must fit in 64 bits. -/
theorem eq_of_mem_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} (nodup : indices.toList.Nodup)
    (fits : indices.size * count.toNat < 2 ^ 64) {first second : Nat}
    (firstLt : first < count.toNat) (secondLt : second < count.toNat)
    {firstCommittee secondCommittee : Array ValidatorIndex}
    (firstComputed :
      computeCommittee preset indices seed (UInt64.ofNat first) count = .ok firstCommittee)
    (secondComputed :
      computeCommittee preset indices seed (UInt64.ofNat second) count = .ok secondCommittee)
    {member : ValidatorIndex} (firstMem : member ∈ firstCommittee)
    (secondMem : member ∈ secondCommittee) : first = second := by
  have positive : 0 < count := UInt64.lt_iff_toNat_lt.mpr (Nat.zero_lt_of_lt firstLt)
  have sizeFits : indices.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt firstLt)) fits
  have small := le_of_computeCommittee sizeFits firstComputed
  have rounds := shuffleRoundCount_le_of_computeCommittee firstComputed
  let slice := fun index =>
    (Shuffle.committeeSlice preset indices seed count.toNat index).toArray.toList
  -- The concatenated committees are a permutation of the list, so they have no repeat either.
  have perm := computeCommittee_partition fits positive
    (computeCommittee_mapM (preset := preset) (seed := seed) small rounds fits)
  rw [List.flatMap_map] at perm
  have apart := (List.pairwise_flatMap.mp (perm.nodup_iff.mpr nodup)).2
  have firstEq :=
    computeCommittee_of_mem (preset := preset) (seed := seed) small rounds fits first
    (List.mem_range.mpr firstLt)
  have secondEq :=
    computeCommittee_of_mem (preset := preset) (seed := seed) small rounds fits second
    (List.mem_range.mpr secondLt)
  rw [firstComputed, Except.ok.injEq] at firstEq
  rw [secondComputed, Except.ok.injEq] at secondEq
  subst firstEq secondEq
  -- Committees at two different places of the range share no entry.
  have split : ∀ i j, i < count.toNat → j < count.toNat → i < j →
      ∀ x ∈ slice i, ∀ y ∈ slice j, x ≠ y := by
    intro i j iLt jLt lt
    have := List.pairwise_iff_getElem.mp apart i j (by simpa using iLt) (by simpa using jLt) lt
    simpa using this
  have firstIn : member ∈ slice first := Array.mem_toList_iff.mpr firstMem
  have secondIn : member ∈ slice second := Array.mem_toList_iff.mpr secondMem
  rcases Nat.lt_trichotomy first second with lt | same | gt
  · exact absurd rfl (split first second firstLt secondLt lt member firstIn member secondIn)
  · exact same
  · exact absurd rfl (split second first secondLt firstLt gt member secondIn member firstIn)

end EthLib.Consensus
