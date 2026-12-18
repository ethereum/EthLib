module

public import EthLib.Consensus.AggregationCommittee
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.AggregationCommittee
import EthLib.Consensus.Proofs.PayloadTimeliness

/-!
# Proofs: the contracts of the aggregation committees

Each beacon committee has an aggregation committee, drawn from its members by effective balance.

Each draw picks one member among those not yet picked, with the seed of the number of the draw.

The draws stop at `AGGREGATORS_PER_COMMITTEE` members, or once every member is picked.

The aggregation committees of a slot are those of its beacon committees, in committee order.

The seed of a committee and the seed of each draw hash fixed bytes with SHA-256.

[EIP-8530] adds the aggregation committees.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#aggregation-committees
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- Leaving out none of the candidates keeps them all. -/
private theorem filter_take_zero (candidates : Array ValidatorIndex) (picks : List ValidatorIndex) :
    candidates.filter (fun candidate => !(picks.take 0).contains candidate) = candidates :=
  Array.filter_eq_self.mpr (by simp)

/-- Leaving out the first `k + 1` picks is leaving out the first pick, then the next `k`. -/
private theorem filter_take_succ (candidates : Array ValidatorIndex) (first : ValidatorIndex)
    (rest : List ValidatorIndex) (k : Nat) :
    candidates.filter (fun candidate => !((first :: rest).take (k + 1)).contains candidate) =
      (candidates.filter (· != first)).filter fun candidate =>
        !(rest.take k).contains candidate := by
  rw [Array.filter_filter]
  congr 1
  funext candidate
  by_cases same : candidate = first <;> simp [same, bne, Bool.and_comm]

/-- The draws give the aggregators drawn before, then their picks in order.

There are as many picks as draws left, or fewer once every candidate is picked.

Pick `k` is the one balance-weighted pick, in candidate order, among the candidates not yet picked.

Its seed is that of draw number `d + k`, for `d` aggregators drawn before. -/
theorem drawAggregators_eq_ok_iff {state : BeaconState preset fork} {seed : Bytes32}
    {remaining : Nat} {drawn candidates result : Array ValidatorIndex} :
    drawAggregators state seed remaining drawn candidates = .ok result ↔
      ∃ picks : List ValidatorIndex, result = drawn ++ picks.toArray ∧
        picks.length ≤ remaining ∧
        (picks.length < remaining → ∀ candidate ∈ candidates, candidate ∈ picks) ∧
        ∀ (k : Nat) (lt : k < picks.length), ∃ pick,
          computeBalanceWeightedSelection state
              (candidates.filter fun candidate => !(picks.take k).contains candidate)
              (aggregatorSeed seed (drawn.size + k)) 1 false = .ok pick ∧
            pick[0]'(by decide) = picks[k] := by
  induction remaining generalizing drawn candidates result with
  | zero =>
    simp only [drawAggregators, Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨[], by simp, by simp, by simp, by simp⟩
    · rintro ⟨picks, rfl, length, -, -⟩
      obtain rfl : picks = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp
  | succ remaining ih =>
    unfold drawAggregators
    by_cases empty : candidates.size = 0
    · have none := Array.eq_empty_of_size_eq_zero empty
      subst none
      simp only [empty, ↓reduceIte, Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨[], by simp, by simp, by simp, by simp⟩
      · rintro ⟨picks, rfl, -, -, each⟩
        cases picks with
        | nil => simp
        | cons first rest =>
          obtain ⟨pick, picked, -⟩ := each 0 (by simp)
          have := mem_of_computeBalanceWeightedSelection picked pick[0] (by simp)
          simp at this
    · simp only [empty, ↓reduceIte, bind_ok_iff]
      constructor
      · rintro ⟨pick, picked, rest⟩
        obtain ⟨picks, rfl, length, all, each⟩ := ih.mp rest
        refine ⟨pick[0] :: picks, by simp, by simp; omega, ?_, ?_⟩
        · intro short candidate mem
          by_cases same : candidate = pick[0]
          · simp [same]
          · refine List.mem_cons_of_mem _ (all (by simp at short; omega) candidate ?_)
            exact Array.mem_filter.mpr ⟨mem, by simpa using same⟩
        · intro k lt
          cases k with
          | zero => exact ⟨pick, by rw [filter_take_zero]; exact picked, rfl⟩
          | succ k =>
            obtain ⟨other, picked', same⟩ := each k (by simp at lt; omega)
            refine ⟨other, ?_, by simpa using same⟩
            rw [filter_take_succ]
            have seeds : drawn.size + (k + 1) = (drawn.push pick[0]).size + k := by simp; omega
            rw [seeds]
            exact picked'
      · rintro ⟨picks, rfl, length, all, each⟩
        cases picks with
        | nil =>
          exfalso
          have : 0 < candidates.size := Nat.pos_of_ne_zero empty
          simpa using all (by simp) candidates[0] (Array.getElem_mem this)
        | cons first rest =>
          obtain ⟨pick, picked, same⟩ := each 0 (by simp)
          rw [filter_take_zero, Nat.add_zero] at picked
          refine ⟨pick, picked, ?_⟩
          simp only [List.getElem_cons_zero] at same
          rw [same]
          refine ih.mpr ⟨rest, by simp, by simp at length; omega, ?_, ?_⟩
          · intro short candidate mem
            have ⟨inCandidates, differs⟩ := Array.mem_filter.mp mem
            rcases List.mem_cons.mp (all (by simp; omega) candidate inCandidates) with eq | inRest
            · simp [eq] at differs
            · exact inRest
          · intro k lt
            obtain ⟨other, picked', same'⟩ := each (k + 1) (by simp; omega)
            refine ⟨other, ?_, by simpa using same'⟩
            rw [filter_take_succ] at picked'
            have seeds : drawn.size + (k + 1) = (drawn.push first).size + k := by simp; omega
            rw [seeds] at picked'
            exact picked'

/-- An aggregation committee is the picks of the draws from its beacon committee, in order.

There are `AGGREGATORS_PER_COMMITTEE` picks, or fewer once every member is picked.

Pick `k` is the one balance-weighted pick, in committee order, among the members not yet picked.

Its seed is that of draw number `k`, from the seed of the aggregation committee. -/
theorem computeAggregationCommitteeOf_eq_ok_iff {state : BeaconState preset fork}
    {seed : Bytes32} {committee : Array ValidatorIndex} {aggregators : AggregationCommittee} :
    computeAggregationCommitteeOf state seed committee = .ok aggregators ↔
      ∃ picks : List ValidatorIndex, aggregators = ⟨picks.toArray⟩ ∧
        picks.length ≤ AGGREGATORS_PER_COMMITTEE.toNat ∧
        (picks.length < AGGREGATORS_PER_COMMITTEE.toNat →
          ∀ member ∈ committee, member ∈ picks) ∧
        ∀ (k : Nat) (lt : k < picks.length), ∃ pick,
          computeBalanceWeightedSelection state
              (committee.filter fun member => !(picks.take k).contains member)
              (aggregatorSeed seed k) 1 false = .ok pick ∧
            pick[0]'(by decide) = picks[k] := by
  simp only [computeAggregationCommitteeOf, map_ok_iff, drawAggregators_eq_ok_iff,
    List.size_toArray, List.length_nil, Nat.zero_add, Array.empty_append]
  constructor
  · rintro ⟨_, ⟨picks, rfl, rest⟩, rfl⟩
    exact ⟨picks, rfl, rest⟩
  · rintro ⟨picks, rfl, rest⟩
    exact ⟨_, ⟨picks, rfl, rest⟩, rfl⟩

/-- The aggregation committees of a slot from the inputs of its epoch, one per beacon committee.

Aggregation committee `i` is that of beacon committee `i` of the slot, with the seed of `i`. -/
theorem computeAggregationCommitteesOf_eq_ok_iff {state : BeaconState preset fork} {slot : Slot}
    {epochSeed : Bytes32} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {committees : AggregationCommittees} :
    computeAggregationCommitteesOf state slot epochSeed perSlot active shuffled =
        .ok committees ↔
      committees.data.size = perSlot.toNat ∧
        ∀ (index : Nat) (lt : index < committees.data.size), ∃ committee,
          beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled = .ok committee ∧
          computeAggregationCommitteeOf state
            (aggregationCommitteeSeed epochSeed slot index.toUInt64) committee =
              .ok committees.data[index] := by
  refine ⟨computeAggregationCommitteesOf_spec, ?_⟩
  rintro ⟨size, each⟩
  obtain ⟨data⟩ := committees
  simp only [computeAggregationCommitteesOf, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  refine ⟨data.toList, mapM_eq_ok_iff.mpr ⟨by simpa using size, fun index lt => ?_⟩, rfl⟩
  have inRange : index < data.size := by simpa [size] using lt
  obtain ⟨committee, cut, drew⟩ := each index inRange
  simp only [List.getElem_range, bind_ok_iff]
  exact ⟨committee, cut, by simpa using drew⟩

/-- The inputs that the aggregation committees of an epoch share.

They are its seed for selection proofs, its count of committees per slot and its shuffle. -/
theorem aggregationInputs_eq_ok_iff {state : BeaconState preset fork} {epoch : Epoch}
    {inputs : Bytes32 × UInt64 × Array ValidatorIndex × Array UInt64} :
    aggregationInputs config state epoch = .ok inputs ↔
      getSeed state epoch DOMAIN_SELECTION_PROOF = .ok inputs.1 ∧
        inputs.2.1 = getCommitteeCountPerSlot config state epoch ∧
        attesterShuffle state epoch = .ok inputs.2.2 := by
  obtain ⟨epochSeed, perSlot, shuffle⟩ := inputs
  simp only [aggregationInputs, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, seedOk, _, shuffleOk, rfl, rfl, rfl⟩
    exact ⟨seedOk, rfl, shuffleOk⟩
  · rintro ⟨seedOk, rfl, shuffleOk⟩
    exact ⟨_, seedOk, _, shuffleOk, rfl, rfl, rfl⟩

/-- The aggregation committees of a slot from given inputs.

A slot without committees has none, whatever the inputs.

Otherwise the inputs must succeed, and the committees are those cut from them. -/
theorem aggregationCommitteesAt_eq_ok_iff {state : BeaconState preset fork} {slot : Slot}
    {inputs : Except AccessorError (Bytes32 × UInt64 × Array ValidatorIndex × Array UInt64)}
    {committees : AggregationCommittees} :
    aggregationCommitteesAt config state slot inputs = .ok committees ↔
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) = 0 ∧
          committees = ⟨#[]⟩) ∨
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) ≠ 0 ∧
          ∃ epochSeed perSlot active shuffled,
            inputs = .ok (epochSeed, perSlot, active, shuffled) ∧
            computeAggregationCommitteesOf state slot epochSeed perSlot active shuffled =
              .ok committees) := by
  unfold aggregationCommitteesAt
  by_cases none : getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) = 0
  · simp only [none, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl
      exact .inl ⟨trivial, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨absurd, -⟩)
      · rfl
      · simp at absurd
  · simp only [none, ↓reduceIte, bind_ok_iff, false_and, false_or, ne_eq, not_false_eq_true,
      true_and]
    constructor
    · rintro ⟨⟨epochSeed, perSlot, active, shuffled⟩, given, computed⟩
      exact ⟨epochSeed, perSlot, active, shuffled, given, computed⟩
    · rintro ⟨epochSeed, perSlot, active, shuffled, given, computed⟩
      exact ⟨(epochSeed, perSlot, active, shuffled), given, computed⟩

/-- The aggregation committees of a slot, one per beacon committee, in committee order.

Aggregation committee `i` is that of beacon committee `i` of the slot.

Its seed hashes the seed of the epoch for selection proofs with the slot and `i`.

A slot without committees reads nothing.

The shuffle of the epoch must have a value, as an empty beacon committee reads no shuffle. -/
theorem computeAggregationCommittees_eq_ok_iff {state : BeaconState preset fork} {slot : Slot}
    {committees : AggregationCommittees}
    -- The shuffle of attesters of the epoch of the slot has a value.
    (shuffle : ∃ inputs, attesterShuffle state (computeEpochAtSlot preset slot) = .ok inputs) :
    computeAggregationCommittees config state slot = .ok committees ↔
      committees.data.size =
          (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat ∧
        (committees.data.size ≠ 0 → ∃ epochSeed,
          getSeed state (computeEpochAtSlot preset slot) DOMAIN_SELECTION_PROOF = .ok epochSeed ∧
          ∀ (index : Nat) (lt : index < committees.data.size), ∃ committee,
            getBeaconCommittee config state slot index.toUInt64 = .ok committee ∧
            computeAggregationCommitteeOf state
              (aggregationCommitteeSeed epochSeed slot index.toUInt64) committee =
                .ok committees.data[index]) := by
  constructor
  · intro computed
    obtain ⟨size, each⟩ := computeAggregationCommittees_spec computed
    refine ⟨size, fun nonempty => ?_⟩
    obtain ⟨epochSeed, -, seedOk, -⟩ := each 0 (Nat.pos_of_ne_zero nonempty)
    refine ⟨epochSeed, seedOk, fun index lt => ?_⟩
    obtain ⟨epochSeed', committee, seedOk', cut, drew⟩ := each index lt
    have same : epochSeed = epochSeed' := by simpa [seedOk] using seedOk'
    subst same
    exact ⟨committee, cut, drew⟩
  · rintro ⟨size, rest⟩
    unfold computeAggregationCommittees
    rw [aggregationCommitteesAt_eq_ok_iff]
    by_cases empty : committees.data.size = 0
    · refine .inl ⟨UInt64.toNat_inj.mp (by simp [← size, empty]), ?_⟩
      obtain ⟨data⟩ := committees
      simp only at empty
      simp [Array.eq_empty_of_size_eq_zero empty]
    obtain ⟨epochSeed, seedOk, each⟩ := rest empty
    have positive : 0 < committees.data.size := Nat.pos_of_ne_zero empty
    obtain ⟨⟨active, shuffled⟩, shuffleOk⟩ := shuffle
    refine .inr ⟨fun zero => empty (by simp [size, zero]), epochSeed,
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot), active, shuffled,
      ?_, ?_⟩
    · simp [aggregationInputs, seedOk, shuffleOk, bind, Except.bind, pure, Except.pure]
    · refine computeAggregationCommitteesOf_eq_ok_iff.mpr ⟨size, fun index lt => ?_⟩
      obtain ⟨committee, cut, drew⟩ := each index lt
      rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk] at cut
      exact ⟨committee, cut, drew⟩

/-- The aggregation committee at an index of the committees of a slot is the entry there. -/
theorem aggregationCommitteeAt_eq_ok_iff {committees : AggregationCommittees}
    {index : CommitteeIndex} {committee : AggregationCommittee} :
    aggregationCommitteeAt committees index = .ok committee ↔
      committees.data[index.toNat]? = some committee := by
  unfold aggregationCommitteeAt
  split <;> simp_all

/-- An index past the committees of a slot is an error, which names the index and their count. -/
theorem aggregationCommitteeAt_eq_error_iff {committees : AggregationCommittees}
    {index : CommitteeIndex} {error : AccessorError} :
    aggregationCommitteeAt committees index = .error error ↔
      committees.data.size ≤ index.toNat ∧
        error = .aggregationIndexOutOfRange index committees.data.size := by
  unfold aggregationCommitteeAt
  split
  · rename_i found
    simp only [reduceCtorEq, false_iff, not_and]
    intro past
    simp [Array.getElem?_eq_none past] at found
  · rename_i missing
    simp only [Except.error.injEq]
    have past : committees.data.size ≤ index.toNat := by simpa using missing
    constructor
    · rintro rfl
      exact ⟨past, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- The seed of an aggregation committee hashes 48 bytes with SHA-256.

They are the seed of the epoch, then the slot and the index, in 8 little-endian bytes each. -/
theorem aggregationCommitteeSeed_eq (epochSeed : Bytes32) (slot : Slot) (index : CommitteeIndex) :
    aggregationCommitteeSeed epochSeed slot index = Cryptography.Hash.Sha256.hash32
      ⟨epochSeed.toArray ++
        (Array.ofFn fun k : Fin 8 => (slot >>> (8 * k.val).toUInt64).toUInt8) ++
        Array.ofFn fun k : Fin 8 => (index >>> (8 * k.val).toUInt64).toUInt8⟩ := by
  unfold aggregationCommitteeSeed
  congr 1

/-- The seed of the draw of aggregator `k` hashes 40 bytes with SHA-256.

They are the seed of the aggregation committee, then `k` in 8 little-endian bytes.

Only the low 64 bits of `k` count. -/
theorem aggregatorSeed_eq (seed : Bytes32) (k : Nat) :
    aggregatorSeed seed k = Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++
      Array.ofFn fun i : Fin 8 => UInt8.ofNat (k >>> (8 * i.val))⟩ := by
  unfold aggregatorSeed
  congr 1

end EthLib.Consensus
