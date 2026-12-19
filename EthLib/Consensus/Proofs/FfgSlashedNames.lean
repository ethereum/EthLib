module

public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: the validators that the slashings of a run name

A key slashed at the end of a run was slashed at its start or is named by a slashing of the run.

Each effective balance reached from genesis is at most the largest cap of the preset.

So the two slashed terms of the change bound are at most a count of keys times that cap.

The count of the keys of a block is `blockSlashingCount`, as in the totality proofs.

One form keeps the stake of the keys of attester slashings as a term, and one counts them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The proposers that the proposer slashings of the block of a step name; a slot names none. -/
def Step.proposerNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block _ signed _ _ =>
    signed.message.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex)

/-- The indices that both attestations of an attester slashing of the block of a step hold. -/
def Step.attesterNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block _ signed _ _ => signed.message.body.attesterSlashings.data.toList.flatMap slashingIndices

/-- The proposers that the proposer slashings of the blocks of a run name. -/
def Run.proposerNamed {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Finset ValidatorIndex :=
  (run.stepList fun step => step.proposerNamed).toFinset

/-- The indices that the attester slashings of the blocks of a run name. -/
def Run.attesterNamed {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Finset ValidatorIndex :=
  (run.stepList fun step => step.attesterNamed).toFinset

/-- The proposer slashings of a run name at most `MAX_PROPOSER_SLASHINGS` keys for each block. -/
theorem Run.card_proposerNamed_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.proposerNamed.card ≤ run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat :=
  (List.toFinset_card_le _).trans <|
    Run.length_stepList_le (fun step => step.proposerNamed) _ (fun _ => rfl)
      (fun _ signed _ _ => by
        simpa [Step.proposerNamed] using
          signed.message.body.proposerSlashings.size_le_limit)
      run

/-- The count of validators that the slashings of the block of a step name; a slot has none. -/
def Step.slashingCount {x y : ForkedBeaconState preset} : Step config checks x y → ℕ
  | .slot _ => 0
  | .block _ signed _ _ => blockSlashingCount signed.message.body

/-- The slashings of a step name at most as many keys as `blockSlashingCount` counts. -/
theorem Step.length_named_le {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    (step.proposerNamed ++ step.attesterNamed).length ≤ step.slashingCount := by
  cases step with
  | slot _ => simp [Step.proposerNamed, Step.attesterNamed]
  | block engine signed due ok =>
    simp only [Step.proposerNamed, Step.attesterNamed, Step.slashingCount, blockSlashingCount,
      List.length_append, List.length_map, Array.length_toList, List.length_flatMap]
    refine Nat.add_le_add_left (List.sum_le_sum fun slashing _ => ?_) _
    exact (length_sortedSet_le _).trans ((List.length_filter_le _ _).trans (by simp))

/-- **The slashings of a run name at most `limit` keys for each block.**

The count of each block is `blockSlashingCount`, which the totality proofs also bound. -/
theorem Run.card_named_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {limit : ℕ}
    -- The slashings of each block of the run name at most `limit` validators.
    (each : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → step.slashingCount ≤ limit) :
    (run.proposerNamed ∪ run.attesterNamed).card ≤ run.blockCount * limit := by
  induction run with
  | nil => simp [Run.proposerNamed, Run.attesterNamed, Run.stepList]
  | snoc pre step ih =>
    have earlier := ih fun inner member => each inner (.earlier member step)
    have last := step.length_named_le.trans (each step (.last pre step))
    have split : (pre.snoc step).proposerNamed ∪ (pre.snoc step).attesterNamed =
        (pre.proposerNamed ∪ pre.attesterNamed) ∪
          (step.proposerNamed ++ step.attesterNamed).toFinset := by
      ext index
      simp only [Run.proposerNamed, Run.attesterNamed, Run.stepList, List.toFinset_append,
        Finset.mem_union, List.mem_toFinset]
      tauto
    have counted := (Finset.card_union_le _ _).trans
      (Nat.add_le_add earlier ((List.toFinset_card_le _).trans last))
    rw [split]
    cases step with
    | slot _ =>
      simpa [Step.proposerNamed, Step.attesterNamed, Run.blockCount] using earlier
    | block engine signed due ok =>
      simp only [Run.blockCount, Nat.add_mul, Nat.one_mul]
      exact counted

/-- **A key slashed at the end of a run was slashed at its start or is named by a slashing.**

It is then the proposer of a proposer slashing of a block of the run.

Otherwise both attestations of an attester slashing of such a block hold it. -/
theorem Run.slashedIn_subset {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (S : Finset ValidatorIndex) :
    slashedIn y.state S ⊆ slashedIn x.state S ∪ (run.proposerNamed ∪ run.attesterNamed) := by
  intro index member
  simp only [slashedIn, Finset.mem_filter] at member
  obtain ⟨inside, marked⟩ := member
  rcases run.slashed_of_slashed (position := index.toNat) marked with
    start | ⟨_, _, step, contained, named⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inside, start⟩)
  refine Finset.mem_union_right _ ?_
  cases step with
  | slot _ => exact named.elim
  | block engine signed due ok =>
    rcases named with ⟨slashing, listed, same⟩ | ⟨slashing, listed, other, held, same⟩
    · refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      refine Run.mem_stepList_of_contains (fun step => step.proposerNamed) contained ?_
      simp only [Step.proposerNamed, List.mem_map]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same⟩
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
      refine Run.mem_stepList_of_contains (fun step => step.attesterNamed) contained ?_
      simp only [Step.attesterNamed, List.mem_flatMap]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same ▸ held⟩

/-- **The stake slashed at the end of a run is bounded by that at its start and its slashings.**

Each key weighs at most `most`.

The proposer slashings name at most `MAX_PROPOSER_SLASHINGS` keys for each block.

The term of the keys that the attester slashings name stays as it is. -/
theorem Run.stake_slashedIn_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (S : Finset ValidatorIndex)
    -- Each key weighs at most `most`.
    {weight : ValidatorIndex → ℕ} {most : ℕ} (bounded : ∀ index, weight index ≤ most) :
    -- The keys of `S` slashed at `y` weigh at most the bound.
    stake weight (slashedIn y.state S) ≤
      stake weight (slashedIn x.state S) +
        run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat * most +
          stake weight run.attesterNamed := by
  have proposers : stake weight run.proposerNamed ≤ run.proposerNamed.card * most := by
    simpa [stake] using Finset.sum_le_card_nsmul _ _ _ fun index _ => bounded index
  have := Nat.mul_le_mul_right most run.card_proposerNamed_le
  calc stake weight (slashedIn y.state S)
      ≤ stake weight (slashedIn x.state S ∪ (run.proposerNamed ∪ run.attesterNamed)) :=
        stake_mono (run.slashedIn_subset S)
    _ ≤ stake weight (slashedIn x.state S) +
        (stake weight run.proposerNamed + stake weight run.attesterNamed) :=
        (stake_union_le _ _).trans (Nat.add_le_add_left (stake_union_le _ _) _)
    _ ≤ _ := by omega

/-- **Each effective balance reached from genesis is at most the largest cap of the preset.**

The caps of the preset are assumed in order. -/
theorem Run.balanceAt_le {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (caps : CapOrder preset) (index : ℕ) :
    balanceAt x.state index ≤ preset.largestEffectiveBalance := by
  unfold balanceAt
  cases found : x.state.validators.data[index]? with
  | none => simp
  | some validator =>
    simpa using (UInt64.le_iff_toNat_le.mp (run.effectiveBalance_capped genesis caps validator
      (Array.mem_of_getElem? found))).trans
        (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset x.fork validator)

/-- **The two slashed terms at a state after `x` are at most a count of keys, plus attester terms.**

Each key weighs at most the largest effective balance of the preset. -/
theorem Run.slashedTerms_le {g x u : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A set of keys, such as the active set of a checkpoint.
    (S : Finset ValidatorIndex) :
    -- The two terms that `RunWindowBounds.slashedTerms` asks for.
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat) (slashedIn u.state S) ≤
    (3 * (pre.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat) + (slashedIn x.state S).card) *
        preset.largestEffectiveBalance +
      2 * stake (fun i => balanceAt x.state i.toNat) pre.attesterNamed +
        stake (fun i => balanceAt u.state i.toNat) pre.attesterNamed := by
  -- Proposer-slashing keys count three times, keys of `S` slashed at `x` once, at the cap.
  have first := pre.stake_slashedIn_le (unslashedSetAt x.state)
    fun index => shared.balanceAt_le genesis caps index.toNat
  have second := pre.stake_slashedIn_le S
    fun index => (shared.append pre).balanceAt_le genesis caps index.toNat
  -- No key of the unslashed set of `x` is slashed at `x`.
  have clean : slashedIn x.state (unslashedSetAt x.state) = ∅ := by
    ext index
    simp only [slashedIn, unslashedSetAt, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨-, unmarked⟩, marked⟩
    exact absurd (unmarked.symm.trans marked) (by simp)
  -- The keys of `S` slashed at `x` weigh at most their count times the largest cap.
  have start : stake (fun i => balanceAt u.state i.toNat) (slashedIn x.state S) ≤
      (slashedIn x.state S).card * preset.largestEffectiveBalance := by
    have each := Finset.sum_le_card_nsmul (slashedIn x.state S)
      (fun i => balanceAt u.state i.toNat) preset.largestEffectiveBalance fun index _ =>
        (shared.append pre).balanceAt_le genesis caps index.toNat
    rw [smul_eq_mul] at each
    exact each
  rw [clean] at first
  simp only [stake, Finset.sum_empty, zero_add] at first second start ⊢
  nlinarith [first, second, start]

/-- **The two slashed terms at a state after `x` are at most a count of keys times a cap.**

Each block counts as `blockSlashingCount` counts it, attester slashings included. -/
theorem Run.slashedTerms_le_count {g x u : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A set of keys, such as the active set of a checkpoint.
    (S : Finset ValidatorIndex) {limit : ℕ}
    -- The slashings of each block from `x` to `u` name at most `limit` validators.
    (each : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      pre.Contains step → step.slashingCount ≤ limit) :
    -- The two terms that `RunWindowBounds.slashedTerms` asks for.
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat) (slashedIn u.state S) ≤
    (3 * (pre.blockCount * limit) + (slashedIn x.state S).card) *
      preset.largestEffectiveBalance := by
  -- Under a weight within the cap, the keys that the slashings name weigh at most their count.
  have named : ∀ {weight : ValidatorIndex → ℕ},
      (∀ index, weight index ≤ preset.largestEffectiveBalance) →
      stake weight (pre.proposerNamed ∪ pre.attesterNamed) ≤
        pre.blockCount * limit * preset.largestEffectiveBalance := fun bounded =>
    (Finset.sum_le_card_nsmul _ _ _ fun index _ => bounded index).trans
      (Nat.mul_le_mul_right _ (pre.card_named_le each))
  have atX := fun index : ValidatorIndex => shared.balanceAt_le genesis caps index.toNat
  have atU := fun index : ValidatorIndex =>
    (shared.append pre).balanceAt_le genesis caps index.toNat
  -- No key of the unslashed set of `x` is slashed at `x`.
  have clean : slashedIn x.state (unslashedSetAt x.state) = ∅ := by
    ext index
    simp only [slashedIn, unslashedSetAt, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨-, unmarked⟩, marked⟩
    exact absurd (unmarked.symm.trans marked) (by simp)
  have first := (stake_mono (w := fun i => balanceAt x.state i.toNat)
    (pre.slashedIn_subset (unslashedSetAt x.state))).trans (stake_union_le _ _)
  have second := (stake_mono (w := fun i => balanceAt u.state i.toNat)
    (pre.slashedIn_subset S)).trans (stake_union_le _ _)
  -- The keys of `S` slashed at `x` weigh at most their count times the largest cap.
  have start : stake (fun i => balanceAt u.state i.toNat) (slashedIn x.state S) ≤
      (slashedIn x.state S).card * preset.largestEffectiveBalance :=
    Finset.sum_le_card_nsmul _ _ _ fun index _ => atU index
  have namedX := named atX
  have namedU := named atU
  rw [clean] at first
  simp only [stake, Finset.sum_empty, zero_add] at first second start namedX namedU ⊢
  nlinarith [first, second, start, namedX, namedU]

/-- On mainnet the caps are in order, so the bound needs only a run from a genesis state. -/
example {g x u : ForkedBeaconState Preset.mainnet} (shared : Run config checks g x)
    (pre : Run config checks x u) (genesis : Genesis config checks g)
    (S : Finset ValidatorIndex) :=
  Run.slashedTerms_le shared pre genesis CapOrder.mainnet S

/-- On mainnet the largest cap is 2048 ether, in Gwei. -/
example : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide

/-- A run without steps has no block, so the limit on the slashings of each block can hold. -/
example {x a b : ForkedBeaconState preset} (step : Step config checks a b)
    (member : (Run.nil : Run config checks x x).Contains step) : step.slashingCount ≤ 0 :=
  nomatch member

end EthLib.Consensus
