module

public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.ForkChoice.Head

/-!
# Proofs: the supporters of a node and their stake

The supporters of a node are the validators that count in a state and whose vote counts for it.

They are active and not slashed in that state.

Their stake, by effective balance, is the store's votes for the node, at every fork.

That needs each position of the state's registry to fit a 64-bit index, so that indices stay apart.

The support that one store counts and another excludes is at most the stake on exactly one list.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork}

/-- An index that names a validator active and not slashed is in the unslashed active list. -/
theorem mem_unslashedActiveBalances_of_found {state : BeaconState preset fork} {v : ValidatorIndex}
    {validator : Validator} (found : state.validators.data[v.toNat]? = some validator)
    (active : isActiveValidator validator (getCurrentEpoch state) = true)
    (slashed : validator.slashed = false) :
    v ∈ (unslashedActiveBalances state).map (·.1) := by
  simp only [List.mem_map, unslashedActiveBalances, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists]
  refine ⟨v, validator.effectiveBalance, ⟨validator, v.toNat,
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using found), by simp [active, slashed], ?_⟩, rfl⟩
  simp

/-- Each index of the unslashed active list is an active index of the same state.

Both lists read the same registry position, so the registry needs no bound. -/
theorem mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
    {state : BeaconState preset fork} {v : ValidatorIndex}
    (member : v ∈ (unslashedActiveBalances state).map (·.1)) :
    v ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
  simp only [List.mem_map, unslashedActiveBalances, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  simp only [Bool.and_eq_true] at flags
  simp only [getActiveValidatorIndices, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.exists]
  exact ⟨validator, position, inZip, flags.1, rfl⟩

/-- An index is in the unslashed active list when it names a validator active and not slashed.

Each position of the registry must fit a 64-bit index, so that indices keep their value. -/
theorem mem_unslashedActiveBalances_iff {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {v : ValidatorIndex} :
    v ∈ (unslashedActiveBalances state).map (·.1) ↔
      ∃ validator, state.validators.data[v.toNat]? = some validator ∧
        isActiveValidator validator (getCurrentEpoch state) = true ∧ validator.slashed = false := by
  refine ⟨fun member => ?_, fun ⟨validator, found, active, slashed⟩ =>
    mem_unslashedActiveBalances_of_found found active slashed⟩
  simp only [List.mem_map, unslashedActiveBalances, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  have found := List.mem_zipIdx_iff_getElem?.mp inZip
  have lt : position < state.validators.data.size := by
    simpa using (List.getElem?_eq_some_iff.mp found).1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
  refine ⟨validator, ?_, flags.1, flags.2⟩
  rw [toNat_toUInt64_of_indexable indexable lt]
  simpa using found

namespace Store

variable (store : Store preset fork)

/-- The validators whose votes the store counts for a node, from a state.

They are active and not slashed in that state, and their latest vote counts for the node. -/
def supportersOf (state : BeaconState preset fork) (node : ForkChoiceNode) :
    Finset ValidatorIndex :=
  (((unslashedActiveBalances state).filter (store.voteCountsFor node ·.1)).map (·.1)).toFinset

variable {store}

/-- The stake of the supporters of a node is the sum of the balances whose vote counts for it.

A validator weighs its effective balance in the state.

Each position of the state's registry must fit a 64-bit index. -/
theorem stake_supportersOf_eq_sum {node : ForkChoiceNode} {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) =
      ((unslashedActiveBalances state).map fun entry =>
        if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by
  set entries := unslashedActiveBalances state
  -- Each entry is a position of the registry with its effective balance.
  have balance : ∀ entry ∈ entries, balanceAt state entry.1.toNat = entry.2.toNat := by
    rintro ⟨index, gwei⟩ member
    simp only [entries, unslashedActiveBalances, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at member
    obtain ⟨validator, i, inZip, -, rfl, rfl⟩ := member
    have found := (List.mem_zipIdx_iff_getElem?.mp inZip)
    have lt : i < state.validators.data.size := by
      simpa using (List.getElem?_eq_some_iff.mp found).1
    rw [toNat_toUInt64_of_indexable indexable lt]
    simp [balanceAt, by simpa using found]
  -- The positions are distinct.
  have distinct : (entries.map (·.1)).Nodup := by
    have sorted := validatorPositions_sorted_of_fits
      (fun validator => isActiveValidator validator (getCurrentEpoch state) && !validator.slashed)
      fun entry member _ =>
        Nat.lt_of_lt_of_le (by simpa using (List.mem_zipIdx' member).1) indexable
    have same : entries.map (·.1) = state.validators.data.toList.zipIdx.filterMap
        fun (validator, index) =>
          if isActiveValidator validator (getCurrentEpoch state) && !validator.slashed then
            some index.toUInt64
          else none := by
      simp only [entries, unslashedActiveBalances, List.map_filterMap]
      congr 1
      funext entry
      split <;> rfl
    rw [same]
    exact sorted.imp UInt64.ne_of_lt
  have chosen := ((List.filter_sublist (p := fun entry : ValidatorIndex × Gwei =>
    store.voteCountsFor node entry.1) (l := entries)).map (·.1)).nodup distinct
  rw [supportersOf, stake, List.sum_toFinset _ chosen, List.map_map]
  exact (congrArg List.sum (List.map_congr_left (g := fun entry => entry.2.toNat)
    fun entry member => balance entry (List.mem_of_mem_filter member))).trans
      (by simpa using (EthLib.Base.sum_map_ite_eq_sum_filter
        (fun entry => store.voteCountsFor node entry.1 = true) _ entries).symm)

/-- The votes that the store counts for a node are the stake of its supporters.

A validator weighs its effective balance in the state.

Each position of the state's registry must fit a 64-bit index. -/
theorem stake_supportersOf {node : ForkChoiceNode} {state : BeaconState preset fork}
    {score : Gwei} (indexable : state.RegistryIndexable)
    (computed : store.getAttestationScore node state = .ok score) :
    stake (fun v => balanceAt state v.toNat) (store.supportersOf state node) = score.toNat := by
  rw [stake_supportersOf_eq_sum indexable, store.getAttestationScore_toNat_eq_sum computed]

/-- The vote of each supporter of a node counts for that node. -/
theorem voteCountsFor_of_mem_supportersOf {state : BeaconState preset fork}
    {node : ForkChoiceNode} {v : ValidatorIndex} (member : v ∈ store.supportersOf state node) :
    store.voteCountsFor node v = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at member
  obtain ⟨⟨index, gwei⟩, ⟨-, counts⟩, rfl⟩ := member
  exact counts

/-- A supporter is active in the state that it counts in.

Each position of the state's registry must fit a 64-bit index. -/
theorem isActiveAt_of_mem_supportersOf {state : BeaconState preset fork} {node : ForkChoiceNode}
    {v : ValidatorIndex} (indexable : state.RegistryIndexable)
    (member : v ∈ store.supportersOf state node) :
    isActiveAt state (getCurrentEpoch state) v.toNat = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at member
  obtain ⟨⟨index, gwei⟩, ⟨inside, -⟩, rfl⟩ := member
  obtain ⟨validator, found, active, -⟩ :=
    (mem_unslashedActiveBalances_iff indexable).mp (List.mem_map.mpr ⟨_, inside, rfl⟩)
  simp [isActiveAt, found, active]

/-- A supporter is an active unslashed voter whose vote counts for the node. -/
theorem mem_supportersOf {state : BeaconState preset fork} {node : ForkChoiceNode}
    {i : ValidatorIndex} :
    i ∈ store.supportersOf state node ↔
      i ∈ (unslashedActiveBalances state).map (·.1) ∧ store.voteCountsFor node i = true := by
  simp only [supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists]
  grind

/-- Before Gloas a nonexcluded vote supports a node through its root alone. -/
theorem mem_supportersOf_iff_of_lt {state : BeaconState preset fork} {node : ForkChoiceNode}
    {i : ValidatorIndex}
    -- The fork precedes Gloas.
    (before : fork < .glamsterdam) :
    -- The store counts the validator as a supporter exactly under these conditions.
    i ∈ store.supportersOf state node ↔
      -- The validator is active and unslashed.
      i ∈ (unslashedActiveBalances state).map (·.1) ∧
      -- The store keeps its latest message and does not exclude it.
      ∃ m, store.latestMessages[i]? = some m ∧ store.equivocatingIndices.contains i = false ∧
        -- The block of that message descends from the node.
        store.isAncestor { root := m.root } node = .ok true := by
  rw [mem_supportersOf]
  constructor
  · rintro ⟨active, counts⟩
    obtain ⟨m, n, latest, included, supported, descends⟩ := store.exists_of_voteCountsFor counts
    rw [getSupportedNode_of_lt before, Except.ok.injEq] at supported
    subst n
    exact ⟨active, m, latest, included, descends⟩
  · rintro ⟨active, m, latest, included, descends⟩
    refine ⟨active, store.voteCountsFor_of_check latest included ?_⟩
    rw [getSupportedNode_of_lt before]
    exact descends

/-- The stake of the supporters of a node that the other store excludes as equivocators. -/
def excludedSupport (counting excluding : Store preset fork) (state : BeaconState preset fork)
    (node : ForkChoiceNode) : Nat :=
  stake (fun i => balanceAt state i.toNat)
    (counting.supportersOf state node ∩ excluding.equivocatingIndices.toFinset)

/-- The active unslashed voters that exactly one store lists as equivocators. -/
def disputedVoters (a b : Store preset fork) (state : BeaconState preset fork) :
    Finset ValidatorIndex :=
  ((unslashedActiveBalances state).map (·.1)).toFinset.filter fun i =>
    a.equivocatingIndices.contains i ≠ b.equivocatingIndices.contains i

/-- The support that each store counts and the other excludes is at most the disputed stake. -/
theorem excludedSupport_add_excludedSupport_le (a b : Store preset fork)
    (state : BeaconState preset fork)
    -- The nodes may differ.
    (x y : ForkChoiceNode) :
    -- The excluded support of each side, summed, is at most the stake of the voters on one list.
    a.excludedSupport b state x + b.excludedSupport a state y ≤
      stake (fun i => balanceAt state i.toNat) (a.disputedVoters b state) := by
  have side {s t : Store preset fork} {n : ForkChoiceNode} {i : ValidatorIndex}
      (mem : i ∈ s.supportersOf state n ∩ t.equivocatingIndices.toFinset) :
      i ∈ (unslashedActiveBalances state).map (·.1) ∧
      s.equivocatingIndices.contains i = false ∧ t.equivocatingIndices.contains i = true := by
    obtain ⟨support, excluded⟩ := Finset.mem_inter.mp mem
    obtain ⟨active, counts⟩ := mem_supportersOf.mp support
    obtain ⟨_, _, _, honest, _⟩ := s.exists_of_voteCountsFor counts
    exact ⟨active, honest, List.contains_iff_mem.mpr (List.mem_toFinset.mp excluded)⟩
  unfold excludedSupport stake
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset
    intro i mem
    simp only [disputedVoters, Finset.mem_filter, List.mem_toFinset]
    rcases Finset.mem_union.mp mem with left | right
    · obtain ⟨active, ha, hb⟩ := side left
      exact ⟨active, by rw [ha, hb]; decide⟩
    · obtain ⟨active, hb, ha⟩ := side right
      exact ⟨active, by rw [ha, hb]; decide⟩
  -- A supporter in one store cannot also be excluded there.
  · exact Finset.disjoint_left.mpr fun _ l r =>
      Bool.false_ne_true ((side l).2.1.symm.trans (side r).2.2)

end Store

end EthLib.Consensus
