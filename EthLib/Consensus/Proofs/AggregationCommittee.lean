module

public import EthLib.Base.Proofs.Except
public import EthLib.Consensus.AggregationCommittee
public import EthLib.Consensus.Proofs.Accessors.DrawBounds
public import EthLib.Consensus.Proofs.PayloadTimeliness

/-!
# Proofs: the aggregation committees

An aggregation committee draws only members of its beacon committee, and none of them twice.

It has `AGGREGATORS_PER_COMMITTEE` members, or every member of a smaller beacon committee.

A first member of the beacon committee at the cap of the draw is first in a computed committee.

The window of aggregation committees: what initializing, reading and moving it computes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The draws of one aggregation committee -/

/-- Each aggregator of the draws was drawn before, or is one of the candidates. -/
theorem mem_of_drawAggregators {state : BeaconState preset fork} {seed : Bytes32} :
    ∀ {remaining : Nat} {drawn candidates result : Array ValidatorIndex},
      drawAggregators state seed remaining drawn candidates = .ok result →
      ∀ index ∈ result, index ∈ drawn ∨ index ∈ candidates
  | 0, drawn, candidates, result, computed => by
    simp only [drawAggregators, Except.ok.injEq] at computed
    subst computed
    exact fun _ member => .inl member
  | remaining + 1, drawn, candidates, result, computed => by
    unfold drawAggregators at computed
    split at computed
    · cases computed
      exact fun _ member => .inl member
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i pick picked
    intro index member
    rcases mem_of_drawAggregators computed index member with old | kept
    · rcases Array.mem_push.mp old with old | new
      · exact .inl old
      · exact .inr (new ▸ mem_of_computeBalanceWeightedSelection picked _ (by simp))
    · exact .inr (Array.mem_filter.mp kept).1

/-- The draws add no aggregator twice, nor one drawn before.

The aggregators drawn before must be distinct, and none of them a candidate. -/
theorem nodup_of_drawAggregators {state : BeaconState preset fork} {seed : Bytes32} :
    ∀ {remaining : Nat} {drawn candidates result : Array ValidatorIndex},
      drawn.toList.Nodup → (∀ index ∈ drawn, index ∉ candidates) →
      drawAggregators state seed remaining drawn candidates = .ok result → result.toList.Nodup
  | 0, drawn, candidates, result, distinct, _, computed => by
    simp only [drawAggregators, Except.ok.injEq] at computed
    exact computed ▸ distinct
  | remaining + 1, drawn, candidates, result, distinct, apart, computed => by
    unfold drawAggregators at computed
    split at computed
    · cases computed
      exact distinct
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i pick picked
    have candidate : pick[0] ∈ candidates :=
      mem_of_computeBalanceWeightedSelection picked _ (by simp)
    refine nodup_of_drawAggregators ?_ ?_ computed
    · -- The new aggregator is a candidate, so it was not drawn before.
      rw [Array.toList_push, List.nodup_append]
      refine ⟨distinct, by simp, ?_⟩
      intro old oldMem new newMem same
      simp only [List.mem_singleton] at newMem
      subst newMem same
      exact apart _ (Array.mem_toList_iff.mp oldMem) candidate
    · -- No aggregator, old or new, stays a candidate.
      intro index member kept
      have ⟨inCandidates, differs⟩ := Array.mem_filter.mp kept
      rcases Array.mem_push.mp member with old | new
      · exact apart index old inCandidates
      · simp [new] at differs

/-- The draws add one aggregator for each draw left, until no candidate is left.

The candidates must be distinct. -/
theorem size_drawAggregators {state : BeaconState preset fork} {seed : Bytes32} :
    ∀ {remaining : Nat} {drawn candidates result : Array ValidatorIndex},
      candidates.toList.Nodup →
      drawAggregators state seed remaining drawn candidates = .ok result →
      result.size = drawn.size + min remaining candidates.size
  | 0, drawn, candidates, result, _, computed => by
    simp only [drawAggregators, Except.ok.injEq] at computed
    simp [computed]
  | remaining + 1, drawn, candidates, result, distinct, computed => by
    unfold drawAggregators at computed
    split at computed
    · cases computed
      simp_all
    rename_i nonempty
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i pick picked
    have candidate : pick[0] ∈ candidates.toList :=
      Array.mem_toList_iff.mpr (mem_of_computeBalanceWeightedSelection picked _ (by simp))
    -- The candidates are distinct, so exactly one leaves with the new aggregator.
    have left : (candidates.filter (· != pick[0])).size = candidates.size - 1 := by
      rw [← Array.length_toList, Array.toList_filter, ← distinct.erase_eq_filter,
        List.length_erase_of_mem candidate, Array.length_toList]
    have remainingDistinct : (candidates.filter (· != pick[0])).toList.Nodup := by
      rw [Array.toList_filter]
      exact distinct.filter _
    rw [size_drawAggregators remainingDistinct computed, left, Array.size_push]
    omega

/-- The draws add at most one aggregator for each draw left. -/
theorem size_drawAggregators_le {state : BeaconState preset fork} {seed : Bytes32} :
    ∀ {remaining : Nat} {drawn candidates result : Array ValidatorIndex},
      drawAggregators state seed remaining drawn candidates = .ok result →
      result.size ≤ drawn.size + remaining
  | 0, drawn, candidates, result, computed => by
    simp only [drawAggregators, Except.ok.injEq] at computed
    simp [computed]
  | remaining + 1, drawn, candidates, result, computed => by
    unfold drawAggregators at computed
    split at computed
    · cases computed
      omega
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    have := size_drawAggregators_le computed
    rw [Array.size_push] at this
    omega

/-! ## One aggregation committee -/

/-- Each member of an aggregation committee is a member of its beacon committee. -/
theorem mem_of_computeAggregationCommitteeOf {state : BeaconState preset fork} {seed : Bytes32}
    {committee : Array ValidatorIndex} {aggregators : AggregationCommittee}
    (computed : computeAggregationCommitteeOf state seed committee = .ok aggregators) :
    ∀ index ∈ aggregators.data, index ∈ committee := by
  simp only [computeAggregationCommitteeOf, map_ok_iff] at computed
  obtain ⟨result, drew, rfl⟩ := computed
  intro index member
  simpa using mem_of_drawAggregators drew index member

/-- No validator is twice in an aggregation committee. -/
theorem nodup_of_computeAggregationCommitteeOf {state : BeaconState preset fork}
    {seed : Bytes32} {committee : Array ValidatorIndex} {aggregators : AggregationCommittee}
    (computed : computeAggregationCommitteeOf state seed committee = .ok aggregators) :
    aggregators.data.toList.Nodup := by
  simp only [computeAggregationCommitteeOf, map_ok_iff] at computed
  obtain ⟨result, drew, rfl⟩ := computed
  exact nodup_of_drawAggregators (by simp) (by simp) drew

/-- An aggregation committee has at most `AGGREGATORS_PER_COMMITTEE` members. -/
theorem size_computeAggregationCommitteeOf_le {state : BeaconState preset fork}
    {seed : Bytes32} {committee : Array ValidatorIndex} {aggregators : AggregationCommittee}
    (computed : computeAggregationCommitteeOf state seed committee = .ok aggregators) :
    aggregators.data.size ≤ AGGREGATORS_PER_COMMITTEE.toNat := by
  simp only [computeAggregationCommitteeOf, map_ok_iff] at computed
  obtain ⟨result, drew, rfl⟩ := computed
  simpa using size_drawAggregators_le drew

/-- An aggregation committee has `AGGREGATORS_PER_COMMITTEE` members, or all of a smaller one.

The members of the beacon committee must be distinct. -/
theorem size_computeAggregationCommitteeOf {state : BeaconState preset fork} {seed : Bytes32}
    {committee : Array ValidatorIndex} {aggregators : AggregationCommittee}
    (distinct : committee.toList.Nodup)
    (computed : computeAggregationCommitteeOf state seed committee = .ok aggregators) :
    aggregators.data.size = min AGGREGATORS_PER_COMMITTEE.toNat committee.size := by
  simp only [computeAggregationCommitteeOf, map_ok_iff] at computed
  obtain ⟨result, drew, rfl⟩ := computed
  simpa using size_drawAggregators distinct drew

/-! ## The first aggregator at the cap of the draw -/

/-- An unshuffled search for one member takes the candidate at position 0 if draw 0 accepts it. -/
private theorem balanceWeightedSearch_one_of_accepts {indices : Array ValidatorIndex}
    {balances : Array Gwei} {seed : Bytes32}
    (accepts : drawAccepts preset fork (drawHash fork seed 0) 0 (balances.getD 0 0) = .ok true) :
    balanceWeightedSearch preset fork indices balances id seed 1 #[] (Nat.zero_le _) 0
      ⟨drawHash fork seed 0, rfl⟩ = .ok #v[indices.getD 0 0] := by
  rw [balanceWeightedSearch]
  simp only [Array.size_empty, zero_ne_one, ↓reduceDIte, Nat.zero_mod, id, bind, Except.bind,
    accepts, ↓reduceIte]
  rw [ite_eq_left (by decide), balanceWeightedSearch]
  simp

/-- A search for one member that succeeds made draw 0 without an error. -/
private theorem drawAccepts_ok_of_balanceWeightedSearch_one {indices : Array ValidatorIndex}
    {balances : Array Gwei} {seed : Bytes32} {out : Vector ValidatorIndex 1}
    (searched : balanceWeightedSearch preset fork indices balances id seed 1 #[] (Nat.zero_le _) 0
      ⟨drawHash fork seed 0, rfl⟩ = .ok out) :
    ∃ accepted, drawAccepts preset fork (drawHash fork seed 0) 0 (balances.getD 0 0) =
      .ok accepted := by
  rw [balanceWeightedSearch] at searched
  simp only [Array.size_empty, zero_ne_one, ↓reduceDIte, Nat.zero_mod, id, bind,
    Except.bind] at searched
  split at searched
  · cases searched
  · exact ⟨_, by assumption⟩

/-- A draw of a balance at the cap that succeeds shows that the products of the draw fit.

Its second product is the balance times `2^16 - 1`, or `2^8 - 1` before Electra. -/
theorem drawFits_of_drawAccepts {random : Bytes32} {i : Nat} {e : Gwei} {accepted : Bool}
    (atCap : e.toNat = drawCap preset fork)
    (draw : drawAccepts preset fork random i e = .ok accepted) :
    (if .pectra ≤ fork then
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * (2 ^ 16 - 1) < 2 ^ 64
      else preset.MAX_EFFECTIVE_BALANCE.toNat * (2 ^ 8 - 1) < 2 ^ 64) := by
  unfold drawCap at atCap
  unfold drawAccepts liftArith at draw
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceIte, mapError_ok_iff, bind_ok_iff] at atCap draw ⊢
    -- The second checked product is the balance at the cap times `2^16 - 1`.
    obtain ⟨_, _, z, hz, _⟩ := draw
    have fits := (mulChecked_ok_iff.mp hz).1
    rwa [atCap, show (2 ^ 16 - 1 : UInt64).toNat = 2 ^ 16 - 1 by decide] at fits
  · simp only [electra, ↓reduceIte, mapError_ok_iff, bind_ok_iff] at atCap draw ⊢
    -- The second checked product is the balance at the cap times `2^8 - 1`.
    obtain ⟨_, _, z, hz, _⟩ := draw
    have fits := (mulChecked_ok_iff.mp hz).1
    rwa [atCap, show (2 ^ 8 - 1 : UInt64).toNat = 2 ^ 8 - 1 by decide] at fits

/-- The balances that a selection reads hold at position 0 the balance of its first candidate. -/
private theorem getD_zero_of_mapM_effectiveBalance {state : BeaconState preset fork}
    {indices : Array ValidatorIndex} {balances : Array Gwei} {validator : Validator}
    (nonempty : 0 < indices.size)
    (mapped : indices.mapM (fun index => return (← getValidator state index).effectiveBalance) =
      .ok balances)
    (found : getValidator state indices[0] = .ok validator) :
    balances.getD 0 0 = validator.effectiveBalance := by
  obtain ⟨sizeEq, each⟩ := array_mapM_ok mapped
  have step := each 0 nonempty (sizeEq ▸ nonempty)
  rw [found] at step
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizeEq ▸ nonempty),
    Option.getD_some]
  exact (Except.ok.inj step).symm

/-- An unshuffled selection of one member takes a first candidate at the cap of the draw. -/
private theorem computeBalanceWeightedSelection_one_of_first_at_cap
    {state : BeaconState preset fork} {indices : Array ValidatorIndex} {seed : Bytes32}
    (nonempty : 0 < indices.size) (small : indices.size < 2 ^ 64)
    (fits : if .pectra ≤ fork then
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * (2 ^ 16 - 1) < 2 ^ 64
    else preset.MAX_EFFECTIVE_BALANCE.toNat * (2 ^ 8 - 1) < 2 ^ 64)
    (known : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator)
    (atCap : ∃ validator, getValidator state indices[0] = .ok validator ∧
      validator.effectiveBalance.toNat = drawCap preset fork) :
    computeBalanceWeightedSelection state indices seed 1 false = .ok #v[indices[0]] := by
  obtain ⟨validator, found, cap⟩ := atCap
  unfold computeBalanceWeightedSelection
  simp only [show indices.size ≠ 0 by omega, small, ↓reduceIte, bind, Except.bind]
  split
  · next err mapped =>
    refine absurd mapped (array_mapM_ne_error fun x mem => ?_)
    obtain ⟨v, read⟩ := known x mem
    exact ⟨_, by rw [read]; rfl⟩
  rename_i balances mapped
  -- The balance at position 0 is the effective balance of the first candidate.
  have first := getD_zero_of_mapM_effectiveBalance nonempty mapped found
  simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  obtain ⟨accepted, draw, top⟩ := drawAccepts_ok_of_le_of_products fits (drawHash fork seed 0) 0
    (e := balances.getD 0 0) (by rw [first, cap])
  rw [top (by rw [first, cap])] at draw
  refine (balanceWeightedSearch_one_of_accepts (indices := indices) draw).trans ?_
  simp [Array.getD, nonempty]

/-- With a first candidate at the cap of the draw, the first aggregator is that candidate.

Every copy of it then leaves the candidates. -/
private theorem drawAggregators_first_at_cap {state : BeaconState preset fork} {seed : Bytes32}
    {remaining : Nat} {committee : Array ValidatorIndex} (nonempty : 0 < committee.size)
    (small : committee.size < 2 ^ 64)
    (fits : if .pectra ≤ fork then
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * (2 ^ 16 - 1) < 2 ^ 64
    else preset.MAX_EFFECTIVE_BALANCE.toNat * (2 ^ 8 - 1) < 2 ^ 64)
    (known : ∀ index ∈ committee, ∃ validator, getValidator state index = .ok validator)
    (atCap : ∃ validator, getValidator state committee[0] = .ok validator ∧
      validator.effectiveBalance.toNat = drawCap preset fork) :
    drawAggregators state seed (remaining + 1) #[] committee =
      drawAggregators state seed remaining #[committee[0]]
        (committee.filter (· != committee[0])) := by
  rw [drawAggregators, ite_eq_right (by omega)]
  simp only [bind, Except.bind, computeBalanceWeightedSelection_one_of_first_at_cap nonempty small
    fits known atCap]
  rfl

/-- The aggregators drawn before stay first, in their order. -/
theorem prefix_of_drawAggregators {state : BeaconState preset fork} {seed : Bytes32} :
    ∀ {remaining : Nat} {drawn candidates result : Array ValidatorIndex},
      drawAggregators state seed remaining drawn candidates = .ok result →
      drawn.toList <+: result.toList
  | 0, drawn, candidates, result, computed => by
    simp only [drawAggregators, Except.ok.injEq] at computed
    rw [computed]
  | remaining + 1, drawn, candidates, result, computed => by
    unfold drawAggregators at computed
    split at computed
    · cases computed
      exact List.prefix_refl _
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    exact (List.prefix_append _ _).trans (by
      simpa using prefix_of_drawAggregators computed)

/-- A beacon committee whose first member is at the cap of the draw has it as first aggregator. -/
theorem computeAggregationCommitteeOf_first_at_cap {state : BeaconState preset fork}
    {seed : Bytes32} {committee : Array ValidatorIndex} {aggregators : AggregationCommittee}
    (nonempty : 0 < committee.size)
    (atCap : ∃ validator, getValidator state committee[0] = .ok validator ∧
      validator.effectiveBalance.toNat = drawCap preset fork)
    (computed : computeAggregationCommitteeOf state seed committee = .ok aggregators) :
    aggregators.data[0]? = some committee[0] := by
  simp only [computeAggregationCommitteeOf, map_ok_iff] at computed
  obtain ⟨result, drew, rfl⟩ := computed
  have four : AGGREGATORS_PER_COMMITTEE.toNat = 3 + 1 := by decide
  rw [four] at drew
  -- The first draw succeeded, so the committee has fewer than `2^64` members, each a validator.
  have first := drew
  rw [drawAggregators, ite_eq_right (by omega)] at first
  simp only [bind, Except.bind] at first
  split at first
  · cases first
  rename_i pick picked
  unfold computeBalanceWeightedSelection at picked
  simp only [show committee.size ≠ 0 by omega, ↓reduceIte, bind, Except.bind] at picked
  by_cases small : committee.size < 2 ^ 64
  swap
  · rw [ite_eq_right (by simpa using small)] at picked
    simp [throw, throwThe, MonadExceptOf.throw] at picked
  simp only [small, ↓reduceIte] at picked
  split at picked
  · cases picked
  rename_i balances mapped
  obtain ⟨sizeEq, each⟩ := array_mapM_ok mapped
  have known : ∀ index ∈ committee, ∃ validator, getValidator state index = .ok validator := by
    intro index member
    obtain ⟨k, kLt, rfl⟩ := Array.getElem_of_mem member
    have step := each k kLt (sizeEq ▸ kLt)
    cases read : getValidator state committee[k] with
    | error e => simp [read] at step
    | ok v => exact ⟨v, rfl⟩
  -- Draw 0 compared a balance at the cap, so the products of the draw fit.
  simp only [Bool.false_eq_true, false_and, ↓reduceIte] at picked
  obtain ⟨accepted, draw⟩ := drawAccepts_ok_of_balanceWeightedSearch_one picked
  obtain ⟨validator, found, cap⟩ := atCap
  have firstBalance := getD_zero_of_mapM_effectiveBalance nonempty mapped found
  have fits := drawFits_of_drawAccepts (by rw [firstBalance, cap]) draw
  rw [drawAggregators_first_at_cap nonempty small fits known ⟨validator, found, cap⟩] at drew
  obtain ⟨rest, split⟩ := prefix_of_drawAggregators drew
  simp [← Array.getElem?_toList, ← split]

/-! ## The aggregation committees of a slot -/

/-- The aggregation committees of a slot are one for each beacon committee, in committee order.

Each is the aggregation committee of the beacon committee at its index, with the seed of that index.
-/
theorem computeAggregationCommitteesOf_spec {state : BeaconState preset fork} {slot : Slot}
    {epochSeed : Bytes32} {perSlot : UInt64} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} {committees : AggregationCommittees}
    (computed : computeAggregationCommitteesOf state slot epochSeed perSlot active shuffled =
      .ok committees) :
    committees.data.size = perSlot.toNat ∧
      ∀ (index : Nat) (lt : index < committees.data.size), ∃ committee,
        beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled = .ok committee ∧
        computeAggregationCommitteeOf state (aggregationCommitteeSeed epochSeed slot index.toUInt64)
          committee = .ok committees.data[index] := by
  simp only [computeAggregationCommitteesOf, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨list, mapped, rfl⟩ := computed
  obtain ⟨length, each⟩ := mapM_eq_ok_iff.mp mapped
  simp only [List.length_range] at length
  refine ⟨by simpa using length, fun index lt => ?_⟩
  have inRange : index < (List.range perSlot.toNat).length := by
    simp only [List.size_toArray] at lt
    simpa [length] using lt
  have entry := each index inRange
  simp only [List.getElem_range, bind_ok_iff] at entry
  obtain ⟨committee, cut, drew⟩ := entry
  exact ⟨committee, cut, by simpa using drew⟩

/-- The aggregation committees of a slot are one for each of its beacon committees, in order.

Each is the aggregation committee of the beacon committee at its index, with the seed of that index.

The seed of each reads the seed of the epoch of the slot for selection proofs. -/
theorem computeAggregationCommittees_spec {state : BeaconState preset fork} {slot : Slot}
    {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config state slot = .ok committees) :
    committees.data.size =
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat ∧
      ∀ (index : Nat) (lt : index < committees.data.size), ∃ epochSeed committee,
        getSeed state (computeEpochAtSlot preset slot) DOMAIN_SELECTION_PROOF = .ok epochSeed ∧
        getBeaconCommittee config state slot index.toUInt64 = .ok committee ∧
        computeAggregationCommitteeOf state (aggregationCommitteeSeed epochSeed slot index.toUInt64)
          committee = .ok committees.data[index] := by
  by_cases none : getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) = 0
  · -- A slot with no committee has no aggregation committee.
    simp only [computeAggregationCommittees, aggregationCommitteesAt, none, ↓reduceIte, pure,
      Except.pure,
      Except.ok.injEq] at computed
    subst computed
    exact ⟨by simp [none], fun _ lt => absurd lt (by simp)⟩
  simp only [computeAggregationCommittees, aggregationCommitteesAt, none, ↓reduceIte,
    aggregationInputs] at computed
  cases seedOk : getSeed state (computeEpochAtSlot preset slot) DOMAIN_SELECTION_PROOF with
  | error _ => simp [seedOk, bind, Except.bind] at computed
  | ok seed =>
  cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) with
  | error _ => simp [seedOk, shuffleOk, bind, Except.bind] at computed
  | ok shuffle =>
  obtain ⟨active, shuffled⟩ := shuffle
  simp only [seedOk, shuffleOk, bind, Except.bind, pure, Except.pure] at computed
  have rest := computed
  obtain ⟨size, each⟩ := computeAggregationCommitteesOf_spec rest
  refine ⟨size, fun index lt => ?_⟩
  obtain ⟨committee, cut, drew⟩ := each index lt
  refine ⟨seed, committee, rfl, ?_, drew⟩
  rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
  exact cut

/-- Each member of an aggregation committee of a slot is in its beacon committee. -/
theorem mem_getBeaconCommittee_of_computeAggregationCommittees {state : BeaconState preset fork}
    {slot : Slot} {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config state slot = .ok committees) {index : Nat}
    (lt : index < committees.data.size) :
    ∃ committee, getBeaconCommittee config state slot index.toUInt64 = .ok committee ∧
      ∀ member ∈ committees.data[index].data, member ∈ committee := by
  obtain ⟨_, each⟩ := computeAggregationCommittees_spec computed
  obtain ⟨_, committee, _, cut, drew⟩ := each index lt
  exact ⟨committee, cut, mem_of_computeAggregationCommitteeOf drew⟩

/-- No validator is twice in an aggregation committee of a slot. -/
theorem nodup_of_computeAggregationCommittees {state : BeaconState preset fork} {slot : Slot}
    {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config state slot = .ok committees) {index : Nat}
    (lt : index < committees.data.size) : committees.data[index].data.toList.Nodup := by
  obtain ⟨_, each⟩ := computeAggregationCommittees_spec computed
  obtain ⟨_, _, _, _, drew⟩ := each index lt
  exact nodup_of_computeAggregationCommitteeOf drew

/-- An aggregation committee of a slot has `AGGREGATORS_PER_COMMITTEE` members.

A beacon committee smaller than that gives all of its members.

The registry must stay within its limit, and the bounds of the epoch must fit in 64 bits. -/
theorem size_of_computeAggregationCommittees {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) {slot : Slot}
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config state slot = .ok committees) {index : Nat}
    (lt : index < committees.data.size) :
    ∃ committee, getBeaconCommittee config state slot index.toUInt64 = .ok committee ∧
      committees.data[index].data.size = min AGGREGATORS_PER_COMMITTEE.toNat committee.size := by
  obtain ⟨size, each⟩ := computeAggregationCommittees_spec computed
  obtain ⟨_, committee, _, cut, drew⟩ := each index lt
  have below : index.toUInt64 < getCommitteeCountPerSlot config state
    (computeEpochAtSlot preset slot) :=
    Base.Uint64.toUInt64_lt_of_lt (size ▸ lt)
  exact ⟨committee, cut,
    size_computeAggregationCommitteeOf (nodup_of_getBeaconCommittee within below fits cut) drew⟩

/-! ## The window of aggregation committees -/

/-- With the inputs of the epoch of a slot, the committees of the slot are as computed. -/
theorem aggregationCommitteesAt_aggregationInputs (state : BeaconState preset fork) (slot : Slot) :
    aggregationCommitteesAt config state slot (aggregationInputs config state
      (computeEpochAtSlot preset slot)) =
      computeAggregationCommittees config state slot :=
  rfl

/-- The window of aggregation committees, when it first appears, is the shared first window.

The epoch after the lookahead must also fit 64 bits, and so must its first slot. -/
theorem initializeAggregationCommitteeWindow_eq_ok_iff_entries {state : BeaconState preset fork}
    {window : AggregationCommitteeWindow preset} :
    initializeAggregationCommitteeWindow config state = .ok window ↔
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      ∃ rooted, initializeCommitteeWindow state ⟨#[]⟩ (aggregationInputs config state)
          (aggregationCommitteesAt config state) (.aggregationSlotOutOfRange · state.slot) =
        .ok rooted ∧ rooted.elements = window := by
  have one : (1 : UInt64).toNat = 1 := rfl
  unfold initializeAggregationCommitteeWindow
  simp only [bind_ok_iff, discard_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff,
    computeStartSlotAtEpoch, mulChecked_ok_iff, map_ok_iff]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨-, lookNat⟩, _, ⟨nextFits, nextNat⟩, startFits, -⟩, rest⟩
    rw [nextNat, lookNat, one] at startFits
    rw [lookNat, one] at nextFits
    exact ⟨nextFits, startFits, rest⟩
  · rintro ⟨nextFits, startFits, rest⟩
    have lookFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
      omega
    have lookNat := Base.Uint64.toNat_add_of_lt lookFits
    have nextFits' : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
        (1 : UInt64).toNat < 2 ^ 64 := by
      rw [lookNat, one]
      exact nextFits
    have nextNat := Base.Uint64.toNat_add_of_lt nextFits'
    have startFits' : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [nextNat, lookNat, one]
      exact startFits
    obtain ⟨start, startNat⟩ := Base.Uint64.exists_toNat_eq startFits'
    exact ⟨(), ⟨start, _, ⟨lookFits, lookNat⟩, _, ⟨nextFits', nextNat⟩, startFits', startNat⟩,
      rest⟩

/-- After the window is initialized, the previous epoch holds no aggregation committee. -/
theorem initializeAggregationCommitteeWindow_previous {state : BeaconState preset fork}
    {window : AggregationCommitteeWindow preset}
    (initialized : initializeAggregationCommitteeWindow config state = .ok window) {position : Nat}
    (previous : position < preset.SLOTS_PER_EPOCH.toNat) :
    window[position]'(Nat.lt_of_lt_of_le previous
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) = ⟨#[]⟩ := by
  obtain ⟨-, -, rooted, inner, rfl⟩ :=
    initializeAggregationCommitteeWindow_eq_ok_iff_entries.mp initialized
  exact initializeCommitteeWindow_previous inner previous

/-- After the window is initialized, it reads the computed committee of a slot at an index.

It needs an epoch of at least one slot.

The slot must be in the current epoch or the lookahead.

The window must fit in 64 bits, and so must the last epoch of the lookahead. -/
theorem windowAggregationCommittee_initialize {state : BeaconState preset fork}
    {window : AggregationCommitteeWindow preset}
    (initialized : initializeAggregationCommitteeWindow config state = .ok window) {slot : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (index : CommitteeIndex) :
    windowAggregationCommittee window state slot index =
      (computeAggregationCommittees config state slot >>= (aggregationCommitteeAt · index)) := by
  obtain ⟨-, -, rooted, inner, rfl⟩ :=
    initializeAggregationCommitteeWindow_eq_ok_iff_entries.mp initialized
  obtain ⟨position, positionOk, inRange, computed⟩ :=
    initializeCommitteeWindow_entry (direct := computeAggregationCommittees config state)
      (fun _ => rfl) inner (.aggregationSlotOutOfRange slot state.slot) positive current
      lookahead fits windowFits
  rw [computed]
  simp [windowAggregationCommittee, positionOk, bind, Except.bind, inRange]

/-- Moving the window moves each kept entry one epoch toward its start.

The last epoch holds the computed committees of the epoch after the lookahead. -/
theorem shiftAggregationCommitteeWindow_spec {state : BeaconState preset fork}
    {window after : AggregationCommitteeWindow preset}
    (computed : shiftAggregationCommitteeWindow config state window = .ok after) :
    (∀ (position : Nat) (kept : position + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      after[position] = window[position + preset.SLOTS_PER_EPOCH.toNat]) ∧
    ∃ nextEpoch : Epoch,
      nextEpoch.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
          position + preset.SLOTS_PER_EPOCH.toNat →
        ∃ slot, committeeWindowSlot preset nextEpoch (position + preset.SLOTS_PER_EPOCH.toNat -
            (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) = .ok slot ∧
          computeAggregationCommittees config state slot = .ok after[position] := by
  obtain ⟨rooted, inner, rfl⟩ := map_ok_iff.mp computed
  exact shiftCommitteeWindow_spec (direct := computeAggregationCommittees config state)
    (fun _ => rfl) inner

end EthLib.Consensus
