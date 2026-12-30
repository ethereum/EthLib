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

-- A cut reads no shuffled position unless its range is nonempty, inside the list, and fits.
private theorem shuffledCommittee_congr {indices : Array ValidatorIndex}
    {first second : Array UInt64}
    {index count : UInt64}
    -- The range is empty or ends past the list, or the indices times the index plus 1 reach `2^64`.
    (skip : ¬ (indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat ∧
      indices.size * (index.toNat + 1) / count.toNat ≤ indices.size ∧
      indices.size * (index.toNat + 1) < 2 ^ 64)) :
    -- The cut gives the same result over any two shuffles `first` and `second`.
    shuffledCommittee indices first index count = shuffledCommittee indices second index count := by
  unfold shuffledCommittee
  by_cases fits : index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64
  · by_cases past : indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat ∧
        indices.size < indices.size * (index.toNat + 1) / count.toNat
    · simp [ensure, past, bind, Except.bind]
    · have empty : indices.size * (index.toNat + 1) / count.toNat -
          indices.size * index.toNat / count.toNat = 0 := by omega
      simp [empty]
  · simp [ensure, fits, bind, Except.bind]

/-- A committee is the cut of the shuffle that the permutation of its indices gives. -/
theorem computeCommittee_eq_shuffledCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {shuffled : Array UInt64}
    (permuted : computeShuffledPermutation preset (UInt64.ofNat indices.size) seed = .ok shuffled) :
    computeCommittee preset indices seed index count =
      shuffledCommittee indices shuffled index count := by
  unfold computeCommittee
  dsimp only
  split
  · rw [permuted]
    rfl
  · rw [pure_bind]
    exact shuffledCommittee_congr ‹_›

/-- A committee reads the batch of shuffled positions, when the shuffle of its indices succeeds. -/
theorem computeCommittee_of_le {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64}
    -- The shuffle has no round, or there are at most `2^40` indices.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    -- The committee is the cut of the batch of shuffled positions of the indices.
    computeCommittee preset indices seed index count =
      shuffledCommittee indices
        (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size) index
        count := by
  unfold computeCommittee
  dsimp only
  split
  · rename_i read
    -- A committee that reads a position has fewer than `2^64` indices.
    have sizeFits : indices.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) read.2.2
    have sizeEq : (UInt64.ofNat indices.size).toNat = indices.size := Nat.mod_eq_of_lt sizeFits
    rw [computeShuffledPermutation_eq (by rw [sizeEq]; exact small) rounds, sizeEq]
    rfl
  · rw [pure_bind]
    exact shuffledCommittee_congr ‹_›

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
  rcases committeeSize_eq_div_or_add_one (size := size) (count := count) i with sized | sized <;>
    simp [sized]
  omega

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

/-- Every place below a size has a shuffled position, and that position is below the size. -/
def InBounds (size : Nat) (shuffled : Array UInt64) : Prop :=
  ∀ place < size, ∃ position, shuffled[place]? = some position ∧ position.toNat < size

/-- The batch shuffle supplies an in-range position at every place below its count. -/
theorem shuffledPositions_inBounds (rounds : Nat) (seed : Bytes32) (count : Nat) :
    InBounds count (shuffledPositions rounds seed count) := by
  intro place lt
  refine ⟨_, shuffledPositions_getElem lt, ?_⟩
  rw [UInt64.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (shuffledIndex_lt lt)

end Shuffle

/-- A cut returns a committee exactly when its bounds and reads are valid. -/
theorem shuffledCommittee_eq_ok_iff {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex} :
    -- The cut returns the committee `committee` exactly when these hold.
    shuffledCommittee indices shuffled index count = .ok committee ↔
      -- The count of committees is not 0.
      count ≠ 0 ∧
      -- The index plus 1 is below `2^64`.
      index.toNat + 1 < 2 ^ 64 ∧
      -- The number of indices times the index plus 1 is below `2^64`.
      indices.size * (index.toNat + 1) < 2 ^ 64 ∧
      -- A committee with a member has an index below the count.
      (0 < committee.size → index < count) ∧
      -- The committee has the size of its range of positions.
      committee.size = Shuffle.committeeSize indices.size count.toNat index.toNat ∧
      -- Each member reads a shuffled position from the start of the range on.
      ∀ (i : Nat) (hi : i < committee.size), ∃ position,
        shuffled[indices.size * index.toNat / count.toNat + i]? = some position ∧
        -- The member is the index at that position.
        indices[position.toNat]? = some committee[i] := by
  simp only [shuffledCommittee, bind_unit_ok_iff, ensure_ok_iff, map_ok_iff, mapM_eq_ok_iff,
    List.length_range, List.getElem_range]
  constructor
  · rintro ⟨-, nonzero, ⟨below, fits⟩, notPast, members, ⟨size, each⟩, rfl⟩
    have length : members.toArray.size = members.length := by simp
    refine ⟨nonzero, below, fits, ?_, length.trans size, ?_⟩
    · -- A nonempty range after the last committee would start at or past the end.
      have positive : 0 < count.toNat :=
        Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))
      rw [Shuffle.past_iff positive] at notPast
      rw [length, size, UInt64.lt_iff_toNat_lt]
      exact fun h => Nat.lt_of_not_le fun le => notPast ⟨le, Nat.lt_of_sub_pos h⟩
    · intro i hi
      have read := each i (by rwa [← size, ← length])
      split at read
      · rename_i position found
        refine ⟨position, found, ?_⟩
        split at read
        · cases read
          assumption
        · cases read
      · cases read
  · rintro ⟨nonzero, below, fits, inside, size, each⟩
    -- The upper product bounds the lower one.
    have low := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left indices.size (Nat.le_succ _)) fits
    unfold Shuffle.committeeSize at size
    refine ⟨low, nonzero, ⟨below, fits⟩, ?_, committee.toList, ⟨by simpa using size, ?_⟩,
      Array.toArray_toList⟩
    · have positive : 0 < count.toNat :=
        Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))
      rw [Shuffle.past_iff positive]
      intro past
      exact UInt64.not_le.mpr (inside (by omega)) (UInt64.le_iff_toNat_le.mpr past.1)
    · intro i hi
      obtain ⟨position, found, read⟩ := each i (by omega)
      simp [found, read, pure, Except.pure]

-- A committee below the count whose upper product fits passes all four checks.
private theorem cut_bounds {size : Nat} {index count : UInt64} (inside : index < count)
    (fits : size * (index.toNat + 1) < 2 ^ 64) :
    size * index.toNat < 2 ^ 64 ∧ count ≠ 0 ∧ index.toNat + 1 < 2 ^ 64 ∧
      size * (index.toNat + 1) / count.toNat ≤ size := by
  have natLt : index.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp inside
  have positive : count ≠ 0 := by
    intro zero
    simp [zero] at natLt
  have bound : size * (index.toNat + 1) ≤ size * count.toNat :=
    Nat.mul_le_mul_left _ natLt
  have stopLe : size * (index.toNat + 1) / count.toNat ≤ size :=
    Nat.div_le_of_le_mul (Nat.le_trans bound (Nat.le_of_eq (Nat.mul_comm _ _)))
  have below : index.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt natLt count.toNat_lt
  have low : size * index.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) fits
  exact ⟨low, positive, below, stopLe⟩

/-- A committee below the count is cut when the shuffle is in range at every place.

That suffices, though the cut reads only the places of its own range. -/
theorem shuffledCommittee_ok {indices : Array ValidatorIndex} {shuffled : Array UInt64}
    {index count : UInt64} (inside : index < count)
    -- The number of indices times one more than the committee position is below `2^64`.
    (fits : indices.size * (index.toNat + 1) < 2 ^ 64)
    -- The shared shuffle of an epoch has this form, whichever committee is cut.
    (bounded : Shuffle.InBounds indices.size shuffled) :
    ∃ committee, shuffledCommittee indices shuffled index count = .ok committee := by
  obtain ⟨low, positive, below, stopLe⟩ := cut_bounds inside fits
  simp only [shuffledCommittee, bind_unit_ok_iff, ensure_ok_iff, low, ne_eq, positive, below, fits,
    Nat.not_lt.mpr stopLe, and_false, true_and, not_false_eq_true, map_ok_iff]
  -- Every place in the range has both a position and a member.
  rw [exists_comm]
  simp only [exists_and_left, exists_eq', and_true]
  refine mapM_exists_ok fun i member => ?_
  have lt := List.mem_range.mp member
  obtain ⟨position, found, valid⟩ :=
    bounded (indices.size * index.toNat / count.toNat + i) (by omega)
  exact ⟨indices[position.toNat], by simp [found, valid, pure, Except.pure]⟩

/-- A committee below the count whose upper product fits fails exactly at its first bad read. -/
theorem shuffledCommittee_eq_error_iff {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {error : ShuffleError}
    -- The committee position is below the count of committees.
    (inside : index < count)
    -- The upper product is the number of indices times one more than the committee position.
    (fits : indices.size * (index.toNat + 1) < 2 ^ 64) :
    -- Cutting the committee from the shuffle fails with `error` exactly when the facts below hold.
    shuffledCommittee indices shuffled index count = .error error ↔
      -- Some member `i` is below the size of the committee.
      ∃ i, i < Shuffle.committeeSize indices.size count.toNat index.toNat ∧
        -- For each earlier member, the shuffle holds a position at its place.
        (∀ k < i, ∃ position,
          shuffled[indices.size * index.toNat / count.toNat + k]? = some position ∧
            -- That position points into the indices.
            position.toNat < indices.size) ∧
        -- The error is an index out of range, with a value `first` and a length `length`.
        ∃ first length, error = .indexOutOfRange first length ∧
          -- Either the shuffle holds no position at the place of member `i`.
          ((shuffled[indices.size * index.toNat / count.toNat + i]? = none ∧
              -- Then the error names that place and the length of the shuffle.
              first.toNat = indices.size * index.toNat / count.toNat + i ∧
              length.toNat = shuffled.size) ∨
            -- Or the shuffle holds a position at the place of member `i`.
            ∃ position, shuffled[indices.size * index.toNat / count.toNat + i]? = some position ∧
              -- That position points past the indices, and the error names it.
              indices.size ≤ position.toNat ∧ first = position ∧
              -- The error names the number of indices as the length.
              length.toNat = indices.size) := by
  obtain ⟨low, positive, below, stopLe⟩ := cut_bounds inside fits
  simp only [shuffledCommittee, ensure, low, ne_eq, positive, below, fits, and_self,
    Nat.not_lt.mpr stopLe, and_false, not_false_eq_true, ↓reduceIte, ok_bind, map_eq_error_iff]
  constructor
  · intro failed
    -- The map stops at the first error, after reading a validator at each earlier place.
    obtain ⟨i, here, bad, earlier⟩ := mapM_error failed
    simp only [List.getElem_range] at bad earlier
    refine ⟨i, by rwa [List.length_range] at here, ?_, ?_⟩
    · intro k lt
      obtain ⟨member, read⟩ := earlier k lt
      split at read
      · rename_i position found
        split at read
        · rename_i value present
          obtain ⟨valid, _⟩ := Array.getElem?_eq_some_iff.mp present
          exact ⟨position, found, valid⟩
        · cases read
      · cases read
    · -- The upper product bounds the length of the indices.
      have sizeFits : indices.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) fits
      cases found : shuffled[indices.size * index.toNat / count.toNat + i]? with
      | none =>
        -- A missing place also bounds the length of the shuffle, so both fit.
        have short := Array.getElem?_eq_none_iff.mp found
        rw [List.length_range] at here
        have placeFits : indices.size * index.toNat / count.toNat + i < 2 ^ 64 := by omega
        rw [found] at bad
        cases bad
        exact ⟨_, _, rfl, .inl ⟨rfl, UInt64.toNat_ofNat_of_lt' placeFits,
          UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt short placeFits)⟩⟩
      | some position =>
        simp only [found] at bad
        cases read : indices[position.toNat]? with
        | none =>
          rw [read] at bad
          cases bad
          exact ⟨_, _, rfl, .inr ⟨position, rfl, Array.getElem?_eq_none_iff.mp read, rfl,
            UInt64.toNat_ofNat_of_lt' sizeFits⟩⟩
        | some member => rw [read] at bad; cases bad
  · rintro ⟨i, here, earlier, first, length, rfl, bad⟩
    refine mapM_eq_error_of_getElem (i := i) (by rw [List.length_range]; exact here) ?_ ?_
    · intro k lt
      obtain ⟨position, found, valid⟩ := earlier k lt
      exact ⟨indices[position.toNat], by simp [found, valid, pure, Except.pure]⟩
    · rw [List.getElem_range]
      rcases bad with ⟨missing, place, size⟩ | ⟨position, found, past, rfl, size⟩
      · rw [missing]
        simp only [← place, ← size, UInt64.ofNat_toNat]
        rfl
      · simp only [found, Array.getElem?_eq_none past]
        rw [← size, UInt64.ofNat_toNat]
        rfl

/-- A committee that is cut has the number of indices times one past its position below `2^64`. -/
theorem fits_of_shuffledCommittee {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex}
    (cut : shuffledCommittee indices shuffled index count = .ok committee) :
    indices.size * (index.toNat + 1) < 2 ^ 64 :=
  (shuffledCommittee_eq_ok_iff.mp cut).2.2.1

/-- A committee that is cut has a nonzero count and the size of its range of positions. -/
theorem size_of_shuffledCommittee {indices : Array ValidatorIndex}
    {shuffled : Array UInt64} {index count : UInt64} {committee : Array ValidatorIndex}
    (cut : shuffledCommittee indices shuffled index count = .ok committee) :
    count ≠ 0 ∧ committee.size = indices.size * (index.toNat + 1) / count.toNat -
      indices.size * index.toNat / count.toNat := by
  obtain ⟨nonzero, _, _, _, size, _⟩ := shuffledCommittee_eq_ok_iff.mp cut
  exact ⟨nonzero, size⟩

/-- A committee that is cut has the size of its range of positions. -/
theorem size_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee) :
    committee.size = Shuffle.committeeSize indices.size count.toNat index.toNat := by
  unfold computeCommittee at computed
  dsimp only at computed
  split at computed <;>
  · obtain ⟨_, _, cut⟩ := bind_ok_iff.mp computed
    exact (size_of_shuffledCommittee cut).2

-- The size of a committee, or its error, in the order the checks run.
private theorem computeCommittee_size_result (preset : Preset) (indices : Array ValidatorIndex)
    (seed : Bytes32) (index count : UInt64) :
    -- The size of the committee, or its error, is the result below.
    Array.size <$> computeCommittee preset indices seed index count =
      -- The number of indices times the index overflows 64 bits.
      if ¬ indices.size * index.toNat < 2 ^ 64 then .error (.overflow indices.size index)
      -- The count of committees is 0.
      else if count = 0 then .error (.noCommittee index)
      -- The index plus 1, and the number of indices times the index plus 1, fit 64 bits.
      else if index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64 then
        -- The index is not below the count, and its range of positions is nonempty.
        if count ≤ index ∧ indices.size * index.toNat / count.toNat <
            indices.size * (index.toNat + 1) / count.toNat then
          .error (.indexOutOfRange (UInt64.ofNat (indices.size * index.toNat / count.toNat))
            (UInt64.ofNat indices.size))
        -- The committee has a member, so the shuffle runs.
        else if 0 < Shuffle.committeeSize indices.size count.toNat index.toNat then
          -- The shuffle has rounds and more than `2^40` indices.
          --
          -- Each bucket of 256 positions has a four-byte number, and each round a one-byte number.
          --
          -- The Phase 0 beacon chain specification encodes them so, §Helpers, Misc.
          if preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size then
            .error (.countTooLarge (UInt64.ofNat indices.size))
          -- The shuffle has more than 256 rounds.
          else if 256 < preset.SHUFFLE_ROUND_COUNT.toNat then
            .error (.roundCountTooLarge preset.SHUFFLE_ROUND_COUNT)
          -- Otherwise the committee has the size of its range.
          else .ok (Shuffle.committeeSize indices.size count.toNat index.toNat)
        -- An empty committee has size 0, the size of its range.
        else .ok (Shuffle.committeeSize indices.size count.toNat index.toNat)
      -- Else the index plus 1, or the number of indices times the index plus 1, overflows.
      else .error (.overflow indices.size index) := by
  unfold computeCommittee
  dsimp only
  split
  · rename_i read
    obtain ⟨nonempty, inside, fits⟩ := read
    -- The committee reads a position, so its bounds fit and it is not past the last one.
    have sizeFits : indices.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) fits
    have sizeEq : (UInt64.ofNat indices.size).toNat = indices.size := Nat.mod_eq_of_lt sizeFits
    have low : indices.size * index.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) fits
    have zero : count ≠ 0 := by
      rintro rfl
      simp at nonempty
    have positive : 0 < count.toNat :=
      Nat.pos_of_ne_zero fun natZero => zero (UInt64.toNat_inj.mp (by simpa using natZero))
    have below : index.toNat + 1 < 2 ^ 64 := by
      have : 0 < indices.size := by
        rcases Nat.eq_zero_or_pos indices.size with empty | pos
        · simp [empty] at nonempty
        · exact pos
      exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ this) fits
    have notLast : ¬ (count ≤ index ∧ indices.size * index.toNat / count.toNat <
        indices.size * (index.toNat + 1) / count.toNat) := fun ⟨le, ne⟩ =>
      absurd inside (Nat.not_le.mpr ((Shuffle.past_iff positive).mpr
        ⟨UInt64.le_iff_toNat_le.mp le, ne⟩).2)
    have sized : 0 < Shuffle.committeeSize indices.size count.toNat index.toNat := by
      unfold Shuffle.committeeSize
      omega
    rw [ite_eq_right (Decidable.not_not.mpr low), ite_eq_right zero, ite_eq_left ⟨below, fits⟩,
      ite_eq_right notLast, ite_eq_left sized]
    by_cases large : preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size
    · rw [computeShuffledPermutation_countTooLarge large.1 (by rw [sizeEq]; exact large.2),
        ite_eq_left large]
      rfl
    rw [ite_eq_right large]
    have small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ (UInt64.ofNat indices.size).toNat ≤ 2 ^ 40 := by
      rw [sizeEq]
      by_cases none : preset.SHUFFLE_ROUND_COUNT = 0
      · exact .inl none
      · exact .inr (Nat.le_of_not_lt fun more => large ⟨none, more⟩)
    by_cases many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat
    · rw [computeShuffledPermutation_eq_roundCountTooLarge_iff.mpr ⟨?_, many⟩,
        ite_eq_left many]
      · rfl
      · rcases small with none | fitsIn
        · simp [none] at many
        · exact fitsIn
    -- The computed shuffle always has positions in range, so only the bounds matter.
    rw [computeShuffledPermutation_eq small (Nat.le_of_not_lt many), ok_bind,
      ite_eq_right many, sizeEq]
    have lt := UInt64.not_le.mp fun last => notLast ⟨last, nonempty⟩
    obtain ⟨committee, cut⟩ := shuffledCommittee_ok lt fits
      (Shuffle.shuffledPositions_inBounds preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size)
    rw [cut, map_ok, (size_of_shuffledCommittee cut).2]
    rfl
  · rename_i skip
    rw [pure_bind]
    -- The committee reads no position, so it is empty unless an earlier check fails.
    by_cases high : ¬ indices.size * index.toNat < 2 ^ 64
    · simp [shuffledCommittee, ensure, high, bind, Except.bind, Functor.map, Except.map]
    have low := Decidable.not_not.mp high
    by_cases zero : count = 0
    · simp [shuffledCommittee, ensure, low, zero, bind, Except.bind, Functor.map, Except.map]
    have positive : 0 < count.toNat :=
      Nat.pos_of_ne_zero fun natZero => zero (UInt64.toNat_inj.mp (by simpa using natZero))
    by_cases fits : index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64
    · by_cases last : count ≤ index ∧ indices.size * index.toNat / count.toNat <
          indices.size * (index.toNat + 1) / count.toNat
      · have past := (Shuffle.past_iff positive).mpr ⟨UInt64.le_iff_toNat_le.mp last.1, last.2⟩
        have start := Shuffle.le_div_of_le (size := indices.size) positive
          (UInt64.le_iff_toNat_le.mp last.1)
        simp [shuffledCommittee, ensure, low, zero, fits, last, past, Nat.max_eq_left start,
          bind, Except.bind, Functor.map, Except.map]
      have empty : Shuffle.committeeSize indices.size count.toNat index.toNat = 0 := by
        unfold Shuffle.committeeSize
        refine Nat.sub_eq_zero_of_le (Nat.le_of_not_lt fun nonempty => skip ⟨nonempty, ?_, fits.2⟩)
        have inside := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp fun le => last ⟨le, nonempty⟩)
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ inside)
          (Nat.le_of_eq (Nat.mul_comm _ _)))
      have noRead : ¬ indices.size * index.toNat / count.toNat <
          indices.size * (index.toNat + 1) / count.toNat := by
        unfold Shuffle.committeeSize at empty
        omega
      simp [shuffledCommittee, ensure, low, zero, fits, noRead, empty, Nat.sub_eq_zero_of_le
        (Nat.le_of_not_lt noRead), bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
    · simp [shuffledCommittee, ensure, low, zero, fits, bind, Except.bind, Functor.map, Except.map]

/-- The cut overflows exactly when a bound reaches `2^64`, first that of the committee itself.

That bound comes before the check of the count, and the next one after it. -/
theorem computeCommittee_eq_overflow_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {size : Nat} {reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.overflow size reported) ↔
      (¬ indices.size * index.toNat < 2 ^ 64 ∨
        count ≠ 0 ∧ ¬ (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64)) ∧
      indices.size = size ∧ index = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A zero committee count fails exactly when the first bound fits in 64 bits. -/
theorem computeCommittee_eq_noCommittee_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.noCommittee reported) ↔
      indices.size * index.toNat < 2 ^ 64 ∧ count = 0 ∧ index = reported := by
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A committee past the last one fails exactly when its range is nonempty and both bounds fit.

The error names the first position of the range, which is at or past the length of the indices. -/
theorem computeCommittee_eq_indexOutOfRange_iff {preset : Preset}
    {indices : Array ValidatorIndex} {seed : Bytes32} {index count first length : UInt64} :
    computeCommittee preset indices seed index count = .error (.indexOutOfRange first length) ↔
      count ≠ 0 ∧ (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      (count ≤ index ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat) ∧
      UInt64.ofNat (indices.size * index.toNat / count.toNat) = first ∧
      UInt64.ofNat indices.size = length := by
  -- The first bound is at most the second, so it fits when the second does.
  have grow := Nat.mul_le_mul_left indices.size (Nat.le_succ index.toNat)
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- The shuffle rejects more than `2^40` indices with a round, only for a committee that reads it.

That committee is nonempty, inside the list, and has both bounds in 64 bits. -/
theorem computeCommittee_eq_countTooLarge_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.countTooLarge reported) ↔
      count ≠ 0 ∧ (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      index < count ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat ∧
      preset.SHUFFLE_ROUND_COUNT ≠ 0 ∧ 2 ^ 40 < indices.size ∧
      UInt64.ofNat indices.size = reported := by
  have grow := Nat.mul_le_mul_left indices.size (Nat.le_succ index.toNat)
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  by_cases zeroRounds : preset.SHUFFLE_ROUND_COUNT = 0
  all_goals repeat' split
  all_goals
    (simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, Shuffle.committeeSize]; try omega)

/-- The round check fails exactly for a committee that reads the shuffle, with over 256 rounds.

That committee is nonempty, inside a list of at most `2^40` indices, with both bounds in 64 bits.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeCommittee_eq_roundCountTooLarge_iff {preset : Preset}
    {indices : Array ValidatorIndex} {seed : Bytes32} {index count reported : UInt64} :
    computeCommittee preset indices seed index count = .error (.roundCountTooLarge reported) ↔
      count ≠ 0 ∧ (index.toNat + 1 < 2 ^ 64 ∧ indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      index < count ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat ∧
      indices.size ≤ 2 ^ 40 ∧ 256 < preset.SHUFFLE_ROUND_COUNT.toNat ∧
      preset.SHUFFLE_ROUND_COUNT = reported := by
  have grow := Nat.mul_le_mul_left indices.size (Nat.le_succ index.toNat)
  rw [← map_eq_error_iff (f := Array.size), computeCommittee_size_result]
  by_cases zeroRounds : preset.SHUFFLE_ROUND_COUNT = 0
  all_goals repeat' split
  all_goals
    (simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, Shuffle.committeeSize]; try omega)

/-- A cut succeeds exactly when its checks pass, and those of the shuffle for a nonempty one. -/
theorem exists_computeCommittee_eq_ok_iff {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} :
    -- The cut gives some committee exactly when these hold.
    (∃ committee, computeCommittee preset indices seed index count = .ok committee) ↔
      -- The count of committees is not 0.
      count ≠ 0 ∧
      -- The index plus 1 is below `2^64`.
      (index.toNat + 1 < 2 ^ 64 ∧
        -- The number of indices times the index plus 1 is below `2^64`.
        indices.size * (index.toNat + 1) < 2 ^ 64) ∧
      -- A committee with a member has an index below the count.
      ¬ (count ≤ index ∧ 0 < Shuffle.committeeSize indices.size count.toNat index.toNat) ∧
      -- The committee is empty, or the checks of the shuffle pass.
      (Shuffle.committeeSize indices.size count.toNat index.toNat = 0 ∨
        -- The shuffle has no round or at most `2^40` indices, and at most 256 rounds.
        --
        -- Each bucket of 256 positions has a four-byte number, and each round a one-byte number.
        --
        -- The Phase 0 beacon chain specification encodes them so, §Helpers, Misc.
        (preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40) ∧
          preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) := by
  have sized : (∃ committee, computeCommittee preset indices seed index count = .ok committee) ↔
      ∃ committee, computeCommittee preset indices seed index count = .ok committee ∧
        committee.size = Shuffle.committeeSize indices.size count.toNat index.toNat :=
    ⟨fun ⟨committee, computed⟩ => ⟨committee, computed, size_of_computeCommittee computed⟩,
      fun ⟨committee, computed, _⟩ => ⟨committee, computed⟩⟩
  have grow := Nat.mul_le_mul_left indices.size (Nat.le_succ index.toNat)
  rw [sized, ← map_ok_iff (f := Array.size), computeCommittee_size_result]
  by_cases zeroRounds : preset.SHUFFLE_ROUND_COUNT = 0
  all_goals repeat' split
  all_goals (simp_all [UInt64.le_iff_toNat_le, Shuffle.committeeSize]; try omega)

/-- A nonempty committee comes from at most `2^40` indices, or from a preset with no round. -/
theorem le_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee)
    (nonempty : 0 < committee.size) :
    preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40 := by
  obtain ⟨_, _, _, shuffles⟩ := exists_computeCommittee_eq_ok_iff.mp ⟨_, computed⟩
  rw [← size_of_computeCommittee computed] at shuffles
  rcases shuffles with empty | ⟨small, _⟩
  · omega
  · exact small

/-- A nonempty committee comes from a preset of at most 256 rounds.

Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc. -/
theorem shuffleRoundCount_le_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee)
    (nonempty : 0 < committee.size) :
    preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
  obtain ⟨_, _, _, shuffles⟩ := exists_computeCommittee_eq_ok_iff.mp ⟨_, computed⟩
  rw [← size_of_computeCommittee computed] at shuffles
  rcases shuffles with empty | ⟨_, rounds⟩
  · omega
  · exact rounds

/-- Committee `index` of `count` is the slice of the shuffled indices between its bounds. -/
theorem computeCommittee_eq {preset : Preset} {indices : Array ValidatorIndex} {seed : Bytes32}
    {index count : UInt64}
    -- The index is below the count of committees.
    (lt : index < count)
    -- The shuffle has no round, or there are at most `2^40` indices.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The number of indices times the count is below `2^64`.
    (fits : indices.size * count.toNat < 2 ^ 64) :
    -- The committee is the shuffled indices from the start of its range, for the range's length.
    computeCommittee preset indices seed index count =
      .ok (((Shuffle.shuffledIndices preset indices seed).drop
          (indices.size * index.toNat / count.toNat)).take
        (indices.size * (index.toNat + 1) / count.toNat -
          indices.size * index.toNat / count.toNat)).toArray := by
  have endFits := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left indices.size (UInt64.lt_iff_toNat_lt.mp lt)) fits
  obtain ⟨_, positive, below, stopLe⟩ := cut_bounds lt endFits
  rw [computeCommittee_of_le small rounds, shuffledCommittee_eq_ok_iff]
  refine ⟨positive, below, endFits, fun _ => lt, ?_, ?_⟩
  · simp [Shuffle.shuffledIndices, Shuffle.committeeSize]
    omega
  · -- The index and its shuffled position both lie in the list.
    intro i hi
    simp only [List.size_toArray, List.length_take, List.length_drop, Shuffle.shuffledIndices,
      List.length_map, List.length_range] at hi
    obtain ⟨position, found, valid⟩ :=
      Shuffle.shuffledPositions_inBounds preset.SHUFFLE_ROUND_COUNT.toNat seed indices.size
        (indices.size * index.toNat / count.toNat + i) (by omega)
    refine ⟨position, found, ?_⟩
    simp [Shuffle.shuffledIndices, Array.getD_eq_getD_getElem?, found, valid]

/-- A committee with a position past the length of the indices fails. -/
theorem computeCommittee_past_end {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64}
    -- The count of committees is not 0.
    (positive : count ≠ 0)
    -- The index plus 1 is below `2^64`.
    (below : index.toNat + 1 < 2 ^ 64)
    -- The number of indices times the index plus 1 is below `2^64`.
    (fits : indices.size * (index.toNat + 1) < 2 ^ 64)
    -- The range of positions of the committee is nonempty.
    (nonempty : indices.size * index.toNat / count.toNat <
      indices.size * (index.toNat + 1) / count.toNat)
    -- The range ends past the length of the indices.
    (past : indices.size < indices.size * (index.toNat + 1) / count.toNat) :
    -- The cut fails out of range at the first position of its range past the list, and its length.
    computeCommittee preset indices seed index count =
      .error (.indexOutOfRange
        (UInt64.ofNat (max (indices.size * index.toNat / count.toNat) indices.size))
        (UInt64.ofNat indices.size)) := by
  have natPositive : 0 < count.toNat :=
    Nat.pos_of_ne_zero fun natZero => positive (UInt64.toNat_inj.mp (by simpa using natZero))
  have last := ((Shuffle.past_iff natPositive).mp ⟨nonempty, past⟩).1
  rw [Nat.max_eq_left (Shuffle.le_div_of_le natPositive last)]
  exact computeCommittee_eq_indexOutOfRange_iff.mpr ⟨positive,
    ⟨below, fits⟩, ⟨UInt64.le_iff_toNat_le.mpr last, Nat.sub_pos_of_lt nonempty⟩, rfl, rfl⟩

/-- A committee with an empty range of positions is empty, wherever the range lies.

It needs no shuffle, so it has a value at any number of indices and rounds. -/
theorem computeCommittee_empty {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} (positive : count ≠ 0)
    (below : index.toNat + 1 < 2 ^ 64) (fits : indices.size * (index.toNat + 1) < 2 ^ 64)
    (empty : indices.size * (index.toNat + 1) / count.toNat ≤
      indices.size * index.toNat / count.toNat) :
    computeCommittee preset indices seed index count = .ok #[] := by
  have none : Shuffle.committeeSize indices.size count.toNat index.toNat = 0 := by
    unfold Shuffle.committeeSize
    omega
  obtain ⟨committee, computed⟩ := exists_computeCommittee_eq_ok_iff.mpr
    ⟨positive, ⟨below, fits⟩, fun ⟨_, nonempty⟩ => by omega, .inl none⟩
  have zero : committee.size = 0 := by
    rw [size_of_computeCommittee computed, none]
  rw [computed, Array.size_eq_zero_iff.mp zero]

namespace Shuffle

/-- Committee `index` of `count`, as a slice of the shuffled indices. -/
def committeeSlice (preset : Preset) (indices : Array ValidatorIndex) (seed : Bytes32)
    (count index : Nat) : List ValidatorIndex :=
  ((shuffledIndices preset indices seed).drop (indices.size * index / count)).take
    (indices.size * (index + 1) / count - indices.size * index / count)

end Shuffle

/-- Each committee index below the count gives its slice. -/
theorem computeCommittee_of_mem {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64}
    -- The shuffle has no round, or there are at most `2^40` indices.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The number of indices times the count is below `2^64`.
    (fits : indices.size * count.toNat < 2 ^ 64) :
    -- Each index below the count gives the committee of its slice of the shuffled indices.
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

/-- All committees exist, for at most `2^40` indices or no round, and bounds in 64 bits.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeCommittee_mapM {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64}
    -- The shuffle has no round, or there are at most `2^40` indices.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The number of indices times the count is below `2^64`.
    (fits : indices.size * count.toNat < 2 ^ 64) :
    -- Cutting each committee below the count in turn gives, in order, their slices.
    (List.range count.toNat).mapM
        (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
      .ok ((List.range count.toNat).map fun index =>
        (Shuffle.committeeSlice preset indices seed count.toNat index).toArray) :=
  Base.mapM_eq_ok_map (computeCommittee_of_mem small rounds fits)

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

/-- For a positive count, committees that all have a value, joined in order, permute the list. -/
theorem computeCommittee_partition {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64} {committees : List (Array ValidatorIndex)}
    (positive : 0 < count)
    (computed : (List.range count.toNat).mapM
      (fun index => computeCommittee preset indices seed (UInt64.ofNat index) count) =
        .ok committees) :
    List.Perm (committees.flatMap Array.toList) indices.toList := by
  have natPositive : 0 < count.toNat := UInt64.lt_iff_toNat_lt.mp positive
  -- With no index, each committee is empty.
  rcases Nat.eq_zero_or_pos indices.size with empty | nonempty
  · have sizes := map_size_of_computeCommittee_mapM computed
    have none : committees.flatMap Array.toList = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun committee mem => ?_
      have sized : committee.size ∈ (List.range count.toNat).map
          (Shuffle.committeeSize indices.size count.toNat) :=
        sizes ▸ List.mem_map_of_mem mem
      obtain ⟨_, _, sizeEq⟩ := List.mem_map.mp sized
      rw [empty] at sizeEq
      simp only [Shuffle.committeeSize, Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at sizeEq
      exact Array.toList_eq_nil_iff.mpr (Array.size_eq_zero_iff.mp sizeEq.symm)
    rw [none, Array.toList_eq_nil_iff.mpr (Array.size_eq_zero_iff.mp empty)]
  -- The last committee holds the last index, so the shuffle has one and the full product fits.
  have last : count.toNat - 1 < count.toNat := by omega
  have lastNat : (UInt64.ofNat (count.toNat - 1)).toNat = count.toNat - 1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans last count.toNat_lt)]
  obtain ⟨_, ⟨_, fits⟩, _, shuffles⟩ :=
    exists_computeCommittee_eq_ok_iff.mp (mapM_ok_of_mem computed _ (List.mem_range.mpr last))
  rw [lastNat, Nat.sub_add_cancel natPositive] at fits
  rw [lastNat] at shuffles
  have lastLt : indices.size * (count.toNat - 1) / count.toNat < indices.size := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_comm count.toNat]
    exact Nat.mul_lt_mul_of_pos_left (by omega) nonempty
  obtain ⟨small, rounds⟩ := shuffles.resolve_left (by
    rw [Shuffle.committeeSize, Nat.sub_add_cancel natPositive, Nat.mul_div_cancel _ natPositive]
    omega)
  have sizeFits : indices.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ natPositive) fits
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

/-- Every member of a successful cut is one of the indices, even for a caller's own shuffle. -/
theorem mem_of_shuffledCommittee {indices : Array ValidatorIndex} {shuffled : Array UInt64}
    {index count : UInt64} {committee : Array ValidatorIndex}
    (cut : shuffledCommittee indices shuffled index count = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) : member ∈ indices := by
  obtain ⟨_, _, _, _, _, each⟩ := shuffledCommittee_eq_ok_iff.mp cut
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem mem
  obtain ⟨_, _, found⟩ := each i hi
  obtain ⟨inside, same⟩ := Array.getElem?_eq_some_iff.mp found
  exact same ▸ Array.getElem_mem inside

/-- Each member of a committee is one of the indices it is cut from. -/
theorem mem_of_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {index count : UInt64} {committee : Array ValidatorIndex}
    (computed : computeCommittee preset indices seed index count = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) : member ∈ indices := by
  unfold computeCommittee at computed
  dsimp only at computed
  split at computed <;>
  · obtain ⟨_, _, cut⟩ := bind_ok_iff.mp computed
    exact mem_of_shuffledCommittee cut mem

/-- Each entry of a list of indices is in one of the `count` committees cut from it. -/
theorem exists_mem_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64}
    -- The shuffle has no round, or there are at most `2^40` indices.
    (small : preset.SHUFFLE_ROUND_COUNT = 0 ∨ indices.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The number of indices times the count is below `2^64`.
    (fits : indices.size * count.toNat < 2 ^ 64)
    -- The count of committees is positive.
    (positive : 0 < count)
    -- An entry `member` of the list.
    {member : ValidatorIndex} (mem : member ∈ indices) :
    -- Some committee index below the count gives a committee `committee`.
    ∃ index < count.toNat, ∃ committee,
      computeCommittee preset indices seed (UInt64.ofNat index) count = .ok committee ∧
        -- The committee holds the entry.
        member ∈ committee := by
  have perm := computeCommittee_partition positive
    (computeCommittee_mapM (preset := preset) (seed := seed) small rounds fits)
  have inFlat := perm.symm.mem_iff.mp (Array.mem_toList_iff.mpr mem)
  obtain ⟨committee, listed, inCommittee⟩ := List.mem_flatMap.mp inFlat
  obtain ⟨index, inRange, rfl⟩ := List.mem_map.mp listed
  exact ⟨index, List.mem_range.mp inRange, _,
    computeCommittee_of_mem small rounds fits index inRange, Array.mem_toList_iff.mp inCommittee⟩

/-- A member of two committees cut from a list without repeats fixes the raw committee index.

The committee indices need no bound: a cut past the count is empty. -/
theorem index_eq_of_mem_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {first second count : UInt64}
    -- The list of indices has no repeats.
    (nodup : indices.toList.Nodup)
    -- The number of indices is below `2^64`.
    (size : indices.size < 2 ^ 64)
    {firstCommittee secondCommittee : Array ValidatorIndex}
    -- The first index gives the committee `firstCommittee`.
    (firstComputed : computeCommittee preset indices seed first count = .ok firstCommittee)
    -- The second index gives the committee `secondCommittee`.
    (secondComputed : computeCommittee preset indices seed second count = .ok secondCommittee)
    -- The first committee holds the entry `member`.
    {member : ValidatorIndex} (firstMem : member ∈ firstCommittee)
    -- The second committee holds the same entry.
    (secondMem : member ∈ secondCommittee) :
    -- The two committee indices are the same.
    first = second := by
  let bound := fun index => indices.size * index / count.toNat
  let order := Shuffle.shuffledIndices preset indices seed
  have distinct := (Shuffle.shuffledIndices_perm preset seed size).nodup_iff.mpr nodup
  -- The entry sits in the shuffled order between the bounds of each committee that holds it.
  have locate {index : UInt64} {committee : Array ValidatorIndex}
      (computed : computeCommittee preset indices seed index count = .ok committee)
      (mem : member ∈ committee) :
      bound index.toNat ≤ order.idxOf member ∧ order.idxOf member < bound (index.toNat + 1) := by
    have nonempty := Array.size_pos_of_mem mem
    rw [computeCommittee_of_le (le_of_computeCommittee computed nonempty)
      (shuffleRoundCount_le_of_computeCommittee computed nonempty)] at computed
    obtain ⟨-, -, -, -, length, each⟩ := shuffledCommittee_eq_ok_iff.mp computed
    obtain ⟨place, inside, rfl⟩ := Array.getElem_of_mem mem
    obtain ⟨_, hit, found⟩ := each place inside
    have lt := (Array.getElem?_eq_some_iff.mp hit).choose
    rw [Shuffle.shuffledPositions_size] at lt
    have atPlace : order[bound index.toNat + place]? = some committee[place] := by
      simp [order, bound, Shuffle.shuffledIndices, lt,
        Array.getD_eq_getD_getElem?, hit, found]
    obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp atPlace
    rw [← eq, distinct.idxOf_getElem]
    rw [length, Shuffle.committeeSize] at inside
    unfold bound
    omega
  have mono {low high : Nat} (le : low ≤ high) : bound low ≤ bound high :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ le)
  obtain ⟨firstLow, firstHigh⟩ := locate firstComputed firstMem
  obtain ⟨secondLow, secondHigh⟩ := locate secondComputed secondMem
  -- A later committee starts at or after the end of an earlier one.
  exact UInt64.toNat_inj.mp (Nat.le_antisymm
    (Nat.le_of_not_gt fun gt => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le secondHigh (Nat.le_trans (mono gt) firstLow)))
    (Nat.le_of_not_gt fun gt => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le firstHigh (Nat.le_trans (mono gt) secondLow))))

/-- No entry of a list of indices without repeats is in two of the committees cut from it. -/
theorem eq_of_mem_computeCommittee {preset : Preset} {indices : Array ValidatorIndex}
    {seed : Bytes32} {count : UInt64}
    -- The list of indices has no repeats.
    (nodup : indices.toList.Nodup)
    -- The number of indices times the count is below `2^64`.
    (fits : indices.size * count.toNat < 2 ^ 64) {first second : Nat}
    -- The first committee index is below the count.
    (firstLt : first < count.toNat)
    -- The second committee index is below the count.
    (secondLt : second < count.toNat)
    {firstCommittee secondCommittee : Array ValidatorIndex}
    -- The first index gives the committee `firstCommittee`.
    (firstComputed :
      computeCommittee preset indices seed (UInt64.ofNat first) count = .ok firstCommittee)
    -- The second index gives the committee `secondCommittee`.
    (secondComputed :
      computeCommittee preset indices seed (UInt64.ofNat second) count = .ok secondCommittee)
    -- The first committee holds the entry `member`.
    {member : ValidatorIndex} (firstMem : member ∈ firstCommittee)
    -- The second committee holds the same entry.
    (secondMem : member ∈ secondCommittee) :
    -- The two committee indices are the same.
    first = second := by
  have size : indices.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt firstLt)) fits
  have same := congrArg UInt64.toNat
    (index_eq_of_mem_computeCommittee nodup size firstComputed secondComputed firstMem secondMem)
  have firstSmall := Nat.lt_trans firstLt count.toNat_lt
  have secondSmall := Nat.lt_trans secondLt count.toNat_lt
  simpa [UInt64.toNat_ofNat_of_lt' firstSmall, UInt64.toNat_ofNat_of_lt' secondSmall] using same

end EthLib.Consensus
