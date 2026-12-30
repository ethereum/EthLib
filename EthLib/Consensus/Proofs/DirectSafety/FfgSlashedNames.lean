module

public import EthLib.Consensus.Proofs.DirectSafety.FfgWeightChange
public import EthLib.Consensus.Proofs.Transition.NewlySlashed
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.SlashedNames
public import EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: the validators that the slashings of a run name

A key slashed at the end of a run was slashed at its start or is named by a slashing of the run.

Each effective balance reached from genesis is at most the largest cap, when the caps are in order.

So the two slashed terms of the change bound are bounded by keys counted at that cap.

One form keeps the stake of the keys slashed at the start, and of attester slashings, as terms.

The other counts them, at most as many for each block as the totality proofs count.

A third form holds at every step of a run after a state.

Of the keys slashed at that state, it counts only those still active there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The proposers that the proposer slashings of the block of a step name; a slot names none. -/
def Step.proposerNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block (fork := fork) _ signed _ _ => signed.message.proposerSlashingIndices

/-- The indices that both attestations of an attester slashing of the block of a step hold. -/
def Step.attesterNamed {x y : ForkedBeaconState preset} :
    Step config checks x y → List ValidatorIndex
  | .slot _ => []
  | .block (fork := fork) _ signed _ _ =>
    signed.message.body.attesterSlashings.data.toList.flatMap slashingIndices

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
        simpa [Step.proposerNamed, BeaconBlock.proposerSlashingIndices] using
          signed.message.body.proposerSlashings.size_le_limit)
      run

/-- The count of validators that the slashings of the block of a step name; a slot has none. -/
def Step.slashingCount {x y : ForkedBeaconState preset} : Step config checks x y → ℕ
  | .slot _ => 0
  | .block (fork := fork) _ signed _ _ => blockSlashingCount signed.message.body

/-- The count of validators that the slashings of the blocks of a run name, block by block. -/
def Run.slashingCount {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => pre.slashingCount + step.slashingCount

/-- The slashing count of two runs in sequence is the sum of their counts. -/
theorem Run.slashingCount_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).slashingCount = pre.slashingCount + tail.slashingCount := by
  induction tail with
  | nil => rfl
  | snoc tail step ih => simp only [Run.append, Run.slashingCount, ih, Nat.add_assoc]

/-- The slashings of a step name at most as many keys as the slashing count of its block. -/
theorem Step.length_named_le_slashingCount {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    (step.proposerNamed ++ step.attesterNamed).length ≤ step.slashingCount := by
  cases step with
  | slot _ => simp [Step.proposerNamed, Step.attesterNamed]
  | block engine signed due ok =>
    simp only [Step.proposerNamed, BeaconBlock.proposerSlashingIndices, Step.attesterNamed,
      Step.slashingCount, blockSlashingCount, List.length_append, List.length_map,
      List.length_flatMap]
    refine Nat.add_le_add_left (List.sum_le_sum fun slashing _ => ?_) _
    exact (length_sortedSet_le _).trans ((List.length_filter_le _ _).trans (by simp))

/-- **The slashings of a run name at most as many keys as the slashing counts of its blocks.** -/
theorem Run.card_named_le_slashingCount {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (run.proposerNamed ∪ run.attesterNamed).card ≤ run.slashingCount := by
  induction run with
  | nil => simp [Run.proposerNamed, Run.attesterNamed, Run.stepList]
  | snoc pre step ih =>
    have split : (pre.snoc step).proposerNamed ∪ (pre.snoc step).attesterNamed =
        (pre.proposerNamed ∪ pre.attesterNamed) ∪
          (step.proposerNamed ++ step.attesterNamed).toFinset := by
      ext index
      simp only [Run.proposerNamed, Run.attesterNamed, Run.stepList, List.toFinset_append,
        Finset.mem_union, List.mem_toFinset]
      tauto
    rw [split, Run.slashingCount]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih
      ((List.toFinset_card_le _).trans step.length_named_le_slashingCount))

/-- The slashings of two runs in sequence name the keys that the slashings of either run name. -/
theorem Run.proposerNamed_union_attesterNamed_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).proposerNamed ∪ (pre.append tail).attesterNamed =
      (pre.proposerNamed ∪ pre.attesterNamed) ∪ (tail.proposerNamed ∪ tail.attesterNamed) := by
  ext index
  simp only [Run.proposerNamed, Run.attesterNamed, Run.stepList_append, List.toFinset_append,
    Finset.mem_union]
  tauto

/-- **A key slashed at the end of a run was slashed at its start or is named by a slashing.**

It is then the proposer of a proposer slashing of a block of the run.

Otherwise both attestations of an attester slashing of such a block hold it. -/
theorem Run.slashedIn_subset {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (S : Finset ValidatorIndex) :
    slashedIn y.state S ⊆
      slashedIn x.state S ∪ ((run.proposerNamed ∩ S) ∪ (run.attesterNamed ∩ S)) := by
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
    · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_, inside⟩)
      refine Run.mem_stepList_of_contains (fun step => step.proposerNamed) contained ?_
      simp only [Step.proposerNamed, BeaconBlock.proposerSlashingIndices, List.mem_map]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same⟩
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_, inside⟩)
      refine Run.mem_stepList_of_contains (fun step => step.attesterNamed) contained ?_
      simp only [Step.attesterNamed, List.mem_flatMap]
      exact ⟨slashing, listed, UInt64.toNat_inj.mp same ▸ held⟩

/-- In any set of validators the new slashed flags are exactly the listed indices in the set. -/
theorem NewlySlashed.slashedIn_sdiff {fork : Fork} {s t : BeaconState preset fork}
    {xs : List ValidatorIndex} (h : NewlySlashed s t xs) (S : Finset ValidatorIndex) :
    slashedIn t S \ slashedIn s S = xs.toFinset ∩ S := by
  ext i
  simp only [slashedIn, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter,
    List.mem_toFinset, h.mem_iff, slashedFlagAt]
  tauto

/-- Without attester slashings, the block slashing counts number the new flags of a covering set. -/
theorem NewlySlashed.card_slashedIn_sdiff {fork : Fork} {s t : BeaconState preset fork}
    {blocks : List (BeaconBlock preset fork)}
    -- The proposer slashings list exactly the newly slashed validators, once each.
    (h : NewlySlashed s t (blocks.flatMap BeaconBlock.proposerSlashingIndices))
    -- The blocks carry no attester slashings.
    (empty : ∀ b ∈ blocks, b.body.attesterSlashings.data.isEmpty = true)
    {S : Finset ValidatorIndex}
    -- The set contains every proposer that these slashings name.
    (covers : (blocks.flatMap BeaconBlock.proposerSlashingIndices).toFinset ⊆ S) :
    -- The number of new flags equals the sum of the slashing counts.
    (slashedIn t S \ slashedIn s S).card = (blocks.map fun b => blockSlashingCount b.body).sum := by
  rw [h.slashedIn_sdiff, Finset.inter_eq_left.mpr covers, List.toFinset_card_of_nodup h.nodup,
    List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun b mem => ?_)
  simp [BeaconBlock.proposerSlashingIndices, blockSlashingCount, Array.isEmpty_iff.mp (empty b mem)]

/-- Keys within a cap weigh at most their count times the cap. -/
private theorem stake_le_card_mul {weight : ValidatorIndex → ℕ} {ceiling : ℕ}
    (bounded : ∀ index, weight index ≤ ceiling) (keys : Finset ValidatorIndex) :
    stake weight keys ≤ keys.card * ceiling := by
  simpa [stake] using Finset.sum_le_card_nsmul keys weight ceiling fun index _ => bounded index

/-- **The stake of a set slashed at the end of a run is bounded by its start and its slashings.**

Each key weighs at most `ceiling`.

The proposer slashings name at most `MAX_PROPOSER_SLASHINGS` keys for each block.

The keys of the set that the attester slashings name keep their stake as a term. -/
theorem Run.stake_slashedIn_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (S : Finset ValidatorIndex)
    -- A weight of the keys and a ceiling.
    {weight : ValidatorIndex → ℕ} {ceiling : ℕ}
    -- Each key weighs at most `ceiling`.
    (bounded : ∀ index, weight index ≤ ceiling) :
    -- The keys of `S` slashed at `y` weigh at most the bound.
    stake weight (slashedIn y.state S) ≤
      stake weight (slashedIn x.state S) +
        run.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat * ceiling +
          stake weight (run.attesterNamed ∩ S) := by
  have proposers := stake_le_card_mul bounded (run.proposerNamed ∩ S)
  have := Nat.mul_le_mul_right ceiling
    ((Finset.card_le_card (Finset.inter_subset_left (s₂ := S))).trans run.card_proposerNamed_le)
  calc stake weight (slashedIn y.state S)
      ≤ stake weight
          (slashedIn x.state S ∪ ((run.proposerNamed ∩ S) ∪ (run.attesterNamed ∩ S))) :=
        stake_mono (run.slashedIn_subset S)
    _ ≤ stake weight (slashedIn x.state S) +
        (stake weight (run.proposerNamed ∩ S) + stake weight (run.attesterNamed ∩ S)) :=
        (stake_union_le _ _).trans (Nat.add_le_add_left (stake_union_le _ _) _)
    _ ≤ _ := by omega

/-- **Each effective balance reached from genesis is at most the largest cap of the preset.**

The caps of the preset are assumed in order. -/
theorem Run.balanceAt_le_largestEffectiveBalance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) (caps : CapOrder preset)
    (index : ℕ) : balanceAt x.state index ≤ preset.largestEffectiveBalance := by
  unfold balanceAt
  cases found : x.state.validators.data[index]? with
  | none => simp
  | some validator =>
    simpa using (UInt64.le_iff_toNat_le.mp (run.effectiveBalance_capped genesis caps validator
      (Array.mem_of_getElem? found))).trans
        (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset x.fork validator)

/-- No key of the unslashed set of a state is slashed at that state. -/
private theorem slashedIn_unslashedSetAt {fork : Fork} (state : BeaconState preset fork) :
    slashedIn state (unslashedSetAt state) = ∅ := by
  ext index
  simp only [slashedIn, unslashedSetAt, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨-, unmarked⟩, marked⟩
  exact absurd (unmarked.symm.trans marked) (by simp)

/-- **The two slashed terms at a state after `x` are bounded by proposer counts and stake terms.**

Each key that a proposer slashing names weighs at most the largest effective balance.

The keys of the set slashed at `x` keep their stake.

So do the keys of the two sets that attester slashings name. -/
theorem Run.slashedTerms_le {g x u : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A set of keys, such as the active set of a checkpoint.
    (S : Finset ValidatorIndex) :
    -- The two slashed terms of the change bound.
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat) (slashedIn u.state S) ≤
    3 * (pre.blockCount * preset.MAX_PROPOSER_SLASHINGS.toNat) * preset.largestEffectiveBalance +
      stake (fun i => balanceAt u.state i.toNat) (slashedIn x.state S) +
      2 * stake (fun i => balanceAt x.state i.toNat)
          (pre.attesterNamed ∩ unslashedSetAt x.state) +
        stake (fun i => balanceAt u.state i.toNat) (pre.attesterNamed ∩ S) := by
  have atX := fun index : ValidatorIndex =>
    shared.balanceAt_le_largestEffectiveBalance genesis caps index.toNat
  have atU := fun index : ValidatorIndex =>
    (shared.append pre).balanceAt_le_largestEffectiveBalance genesis caps index.toNat
  -- The proposer-slashing limit of each block counts three times: twice at `x`, once at `u`.
  have first := pre.stake_slashedIn_le (unslashedSetAt x.state) atX
  have second := pre.stake_slashedIn_le S atU
  rw [slashedIn_unslashedSetAt, stake_empty] at first
  simp only [Nat.mul_assoc] at first second ⊢
  omega

/-- **The two slashed terms at a state after `x` are at most a count of keys times a cap.**

Each block counts as the totality proofs count it, attester slashings included. -/
theorem Run.slashedTerms_le_slashingCount {g x u : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A set of keys, such as the active set of a checkpoint.
    (S : Finset ValidatorIndex) :
    -- The two slashed terms of the change bound.
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat) (slashedIn u.state S) ≤
    (3 * pre.slashingCount + (slashedIn x.state S).card) * preset.largestEffectiveBalance := by
  have atX := fun index : ValidatorIndex =>
    shared.balanceAt_le_largestEffectiveBalance genesis caps index.toNat
  have atU := fun index : ValidatorIndex =>
    (shared.append pre).balanceAt_le_largestEffectiveBalance genesis caps index.toNat
  -- Under a weight within the cap, the keys that the slashings name weigh at most their count.
  have named : ∀ {weight : ValidatorIndex → ℕ} {T : Finset ValidatorIndex},
      (∀ index, weight index ≤ preset.largestEffectiveBalance) →
      stake weight ((pre.proposerNamed ∩ T) ∪ (pre.attesterNamed ∩ T)) ≤
        pre.slashingCount * preset.largestEffectiveBalance := fun bounded =>
    (stake_le_card_mul bounded _).trans (Nat.mul_le_mul_right _
      ((Finset.card_le_card
        (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left)).trans
          pre.card_named_le_slashingCount))
  have first := (stake_mono (w := fun i => balanceAt x.state i.toNat)
    (pre.slashedIn_subset (unslashedSetAt x.state))).trans (stake_union_le _ _)
  have second := (stake_mono (w := fun i => balanceAt u.state i.toNat)
    (pre.slashedIn_subset S)).trans (stake_union_le _ _)
  have start := stake_le_card_mul atU (slashedIn x.state S)
  have namedX := named (T := unslashedSetAt x.state) atX
  have namedU := named (T := S) atU
  rw [slashedIn_unslashedSetAt, stake_empty] at first
  simp only [Nat.add_mul, Nat.mul_assoc] at first second start namedX namedU ⊢
  omega

/-- **A key slashed at `x` and active later on a run from `x` is active at `x`.**

A slashed key has reached its activation.

A slashing assigns its exit, and a run keeps that exit, so the exit is after the later epoch. -/
theorem Run.slashedIn_activeSetAt_subset {g x last : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `last`.
    (shared : Run config checks g x) (tail : Run config checks x last)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch at or after the current epoch of `x`.
    {epoch : Epoch} (from_x : getCurrentEpoch x.state ≤ epoch) :
    -- The keys slashed at `x` and active at that epoch at `last` are active at `x`.
    slashedIn x.state (activeSetAt last.state epoch.toNat) ⊆
      slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat) := by
  -- Each registry reached from genesis fits 64-bit indices.
  have indexable :=
    (Run.invariant (Genesis.invariant genesis) (shared.append tail)).registryIndexable
  have indexableX := (Run.invariant (Genesis.invariant genesis) shared).registryIndexable
  intro index member
  simp only [slashedIn, Finset.mem_filter, activeSetAt_toNat, List.mem_toFinset] at member ⊢
  obtain ⟨active, marked⟩ := member
  refine ⟨?_, marked⟩
  obtain ⟨later, read, isActive⟩ :=
    (mem_getActiveValidatorIndices_of_indexable indexable).mp active
  cases found : x.state.validators.data[index.toNat]? with
  | none => simp [found] at marked
  | some validator =>
    have flag : validator.slashed = true := by simpa [found] using marked
    -- The slashing assigned the exit by `x`, and the run kept it up to `last`.
    have assigned := run_slashed_exit_assigned shared genesis caps delay _ _ found flag
    have same :=
      ((Internal.CapStep.run tail caps).1.frozen _ _ _ found read assigned).1
    -- A slashed validator of a run from genesis has reached its activation epoch.
    have activated := (shared.slashed_activated genesis _ _ found flag).1
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
    refine (mem_getActiveValidatorIndices_of_indexable indexableX).mpr ⟨validator, found, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨activated, UInt64.lt_of_le_of_lt from_x (same ▸ isActive.2)⟩

/-- **The slashed terms at each step of a run after `x` have one bound, read at `x` and the run.**

It is the bound that the window needs at a step, for an epoch at or after the current epoch of `x`.

It counts the slashings of the run three times, plus the slashed keys active at `x`.

Each of them weighs at most the largest effective balance. -/
theorem Run.slashedTerms_le_of_contains {g x last u w : ForkedBeaconState preset}
    -- A run from genesis reaches `x`, and goes on to `last`.
    (shared : Run config checks g x) (tail : Run config checks x last)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive, so a slashing assigns an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A step of the run after `x`, from `u`.
    (step : Step config checks u w) (inTail : tail.Contains step)
    -- An epoch at or after the current epoch of `x`.
    {epoch : Epoch} (from_x : getCurrentEpoch x.state ≤ epoch) :
    -- The two slashed terms of the change bound.
    2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn u.state (unslashedSetAt x.state)) +
      stake (fun i => balanceAt u.state i.toNat)
        (slashedIn u.state (activeSetAt last.state epoch.toNat)) ≤
    -- The slashings of the run, three times, and the slashed keys active at `x`, at the cap.
    (3 * tail.slashingCount +
        (slashedIn x.state (activeSetAt x.state (getCurrentEpoch x.state).toNat)).card) *
      preset.largestEffectiveBalance := by
  obtain ⟨pre, post, split⟩ := tail.contains_split step inTail
  -- The run from `x` to the step counts at most the slashings of the whole run.
  have counted : pre.slashingCount ≤ tail.slashingCount := by
    rw [split, Run.slashingCount_append, Run.slashingCount]
    omega
  have bound := shared.slashedTerms_le_slashingCount pre genesis caps
    (activeSetAt last.state epoch.toNat)
  have old := Finset.card_le_card
    (shared.slashedIn_activeSetAt_subset tail genesis caps delay from_x)
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

end EthLib.Consensus
