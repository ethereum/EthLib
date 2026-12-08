module

public import EthLib.Consensus.Proofs.AccountablePq.IndexDrift
public import EthLib.Consensus.Proofs.DirectSafety.EvidenceAt

/-!
# Accountable safety across PQ, counted by index

Two branches split at a state `x`, at any fork, and either may cross the upgrade to PQ.

A finalized checkpoint of one conflicts with a justified or finalized one of the other, no earlier.

Then a reference set of unslashed indices active at `x` weighs at most thrice its accountable part.

The drift by index at the state of each of two quorums is added, or the hashes show evidence.

Accountable here means attributable, not slashable in protocol.

A pair of votes across PQ, or under keys that differ between the branches, has no slashing.

Votes name one validator only under assumptions on the checks that the runs applied.

- The BLS checks before PQ and the STARK checks from PQ are sound.
- The execution layer authenticates the source address of each key registration soundly.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator slashed at index `i` at the state of a quorum in a tail was slashed there at `x`.

Otherwise a block of the tail carries a slashing that names index `i`.

The quorum targets epoch `low` or later, and `x` is no later than the first slot of `low`. -/
private theorem view_slashedIndex_evidence {g x z : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x z)
    (parameters : Parameters preset) {low : Nat}
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    {view : TerminalView config z} (call : ViewQuorum (shared.append tail) view)
    (lower : low ≤ call.target.epoch.toNat) {i : ValidatorIndex}
    (slashed : SlashedIndex call.state.state i) :
    SlashedIndex x.state i ∨ tail.SlashingEvidenceAt i := by
  obtain ⟨v, found, flag⟩ := slashed
  cases call with
  | inr c => exact tail.slashed_evidenceAt i v found flag
  | inl c =>
    -- The call is in the tail, so the run up to it starts at `x`.
    obtain ⟨pre, post, split⟩ := tail.contains_split (.slot c.advanced)
      (call_after_reference shared tail parameters low starts c lower)
    obtain ⟨_, _, _, _, validators, _⟩ := c.toEpochCall.selected_prefix
    refine (pre.slashed_evidenceAt i v
      (by simpa only [ViewQuorum.state, validators] using found) flag).imp_right ?_
    rintro ⟨u, w, step, inside, evidence⟩
    refine ⟨u, w, step, ?_, evidence⟩
    rw [split]
    exact (Run.contains_append _ post step).mpr (.inl (.earlier inside _))

open Classical in
/-- The facts of one quorum in a tail that the transfer of two quorums needs, by index.

Its indices are recent and weigh at least two thirds of the unslashed active stake.

Its loss outside the indices of `bad` is at most its loss term.

The set `bad` holds every reference index that the tail slashes.
-/
private theorem view_index_facts {g x z : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x z)
    (parameters : Parameters preset) (genesis : Genesis config checks g) {low high : Nat}
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (enough : EnoughIndexStake (shared.append tail) high) {view : TerminalView config z}
    (terminal : view.enoughIndices high) (call : ViewQuorum (shared.append tail) view)
    (lower : low ≤ call.target.epoch.toNat) (within : call.target.epoch.toNat ≤ high)
    {reference : Finset ValidatorIndex} (referenceSubset : reference ⊆ unslashedIndices x.state)
    {bad : Finset ValidatorIndex}
    (included : ∀ i ∈ reference, tail.SlashingEvidenceAt i → i ∈ bad) :
    call.indices.toFinset ⊆ recentIndices call.state.state ∧
    2 * Models.stake (indexWeight call.state.state) (unslashedIndices call.state.state) ≤
      3 * Models.stake (indexWeight call.state.state) call.indices.toFinset ∧
    (∑ i ∈ reference \ bad,
      (indexWeight x.state i - Models.supported (recentIndices call.state.state)
        (indexWeight call.state.state) i)) ≤
    ∑ i ∈ reference.filter (¬ SlashedIndex call.state.state ·),
      (indexWeight x.state i - Models.supported (recentIndices call.state.state)
        (indexWeight call.state.state) i) := by
  -- Removing slashed indices from the denominator keeps a quorum.
  refine ⟨call.indices_subset_recentIndices _ parameters genesis,
    (Nat.mul_le_mul_left 2 (Models.stake_mono (Finset.filter_subset _ _))).trans
      (view_quorum_index_count enough terminal call within), ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i member
    obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp member
    refine Finset.mem_filter.mpr ⟨fresh, fun slashed => ?_⟩
    rcases view_slashedIndex_evidence shared tail parameters starts call lower slashed with
      early | evidence
    · exact not_slashedIndex_of_mem_unslashedIndices (referenceSubset fresh) early
    · exact absent (included i fresh evidence)
  · intros
    exact Nat.zero_le _

open Classical in
/-- Two quorums whose common indices have matching votes bound any reference set at `x`.

The reference set holds unslashed indices active at `x`.

The bound is three times the stake of the accountable indices, plus the drift at each quorum.

Both quorums target epoch `low` or later, and `x` is no later than the first slot of `low`.

The stake floors are weighed by index.

No key is read, so either tail may cross the upgrade to PQ. -/
theorem view_pair_index_bound {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (enoughA : EnoughIndexStake (shared.append left) high)
    (enoughB : EnoughIndexStake (shared.append right) high)
    {va : TerminalView config a} {vb : TerminalView config b} (terminalA : va.enoughIndices high)
    (terminalB : vb.enoughIndices high)
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    (lowerOne : low ≤ one.target.epoch.toNat) (lowerTwo : low ≤ two.target.epoch.toNat)
    (withinOne : one.target.epoch.toNat ≤ high) (withinTwo : two.target.epoch.toNat ≤ high)
    (overlap : ∀ i ∈ one.indices.toFinset ∩ two.indices.toFinset,
      SlashableAtFrom (shared.append left) (shared.append right) low i)
    (reference : Finset ValidatorIndex) (referenceSubset : reference ⊆ unslashedIndices x.state) :
    Models.stake (indexWeight x.state) reference ≤
      3 * Models.stake (indexWeight x.state)
          (reference.filter (AccountableAtFrom shared left right low)) +
      indexDriftOn reference x one.state + indexDriftOn reference x two.state := by
  classical
  let bad := reference.filter (AccountableAtFrom shared left right low)
  have size {i : ValidatorIndex} (fresh : i ∈ reference) : i.toNat < x.state.validators.data.size :=
    lt_size_of_mem_recentIndices (unslashedIndices_subset_recentIndices _ (referenceSubset fresh))
  obtain ⟨recentOne, quorumOne, lossOne⟩ :=
    view_index_facts shared left parameters genesis starts enoughA terminalA one lowerOne
      withinOne referenceSubset (bad := bad)
      fun i fresh evidence => Finset.mem_filter.mpr ⟨fresh, size fresh, .inr (.inl evidence)⟩
  obtain ⟨recentTwo, quorumTwo, lossTwo⟩ :=
    view_index_facts shared right parameters genesis starts enoughB terminalB two lowerTwo
      withinTwo referenceSubset (bad := bad)
      fun i fresh evidence => Finset.mem_filter.mpr ⟨fresh, size fresh, .inr (.inr evidence)⟩
  -- Include the overlap outside the reference set; it contributes no reference weight.
  let accountable := bad ∪ (one.indices.toFinset ∩ two.indices.toFinset)
  have outsideLoss (s : ForkedBeaconState preset)
      (bound : (∑ i ∈ reference \ bad,
        (indexWeight x.state i - Models.supported (recentIndices s.state)
          (indexWeight s.state) i)) ≤
        ∑ i ∈ reference.filter (¬ SlashedIndex s.state ·),
          (indexWeight x.state i - Models.supported (recentIndices s.state)
            (indexWeight s.state) i)) :
      (∑ i ∈ reference \ accountable,
        (indexWeight x.state i - Models.supported (recentIndices s.state)
          (indexWeight s.state) i)) ≤
        ∑ i ∈ reference.filter (¬ SlashedIndex s.state ·),
          (indexWeight x.state i - Models.supported (recentIndices s.state)
            (indexWeight s.state) i) := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; omega)) bound
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have same : reference ∩ accountable = bad := by
    ext i
    simp only [accountable, bad, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨fresh, h | h⟩
      · exact h
      · exact ⟨fresh, size fresh, .inl (overlap i (Finset.mem_inter.mpr h))⟩
    · intro h
      exact ⟨h.1, .inl h⟩
  have bound := Models.stake_le_accountable_add_change reference
    (unslashedIndices one.state.state) (unslashedIndices two.state.state)
    (recentIndices one.state.state) (recentIndices two.state.state)
    one.indices.toFinset two.indices.toFinset accountable (indexWeight x.state)
    (indexWeight one.state.state) (indexWeight two.state.state)
    (∑ i ∈ reference.filter (¬ SlashedIndex one.state.state ·),
      (indexWeight x.state i - Models.supported (recentIndices one.state.state)
        (indexWeight one.state.state) i))
    (∑ i ∈ reference.filter (¬ SlashedIndex two.state.state ·),
      (indexWeight x.state i - Models.supported (recentIndices two.state.state)
        (indexWeight two.state.state) i))
    (∑ i ∈ recentIndices one.state.state, (indexWeight one.state.state i -
      Models.supported reference (indexWeight x.state) i))
    (∑ i ∈ recentIndices two.state.state, (indexWeight two.state.state i -
      Models.supported reference (indexWeight x.state) i))
    (indexBoundaryStake one.state) (indexBoundaryStake two.state)
    (unslashedIndices_subset_recentIndices _) (unslashedIndices_subset_recentIndices _)
    recentOne recentTwo quorumOne quorumTwo Finset.subset_union_right
    (outsideLoss one.state lossOne) (outsideLoss two.state lossTwo) (Nat.le_refl _)
    (Nat.le_refl _) (stake_recentIndices_sdiff_le one.state)
    (stake_recentIndices_sdiff_le two.state)
  rw [same] at bound
  dsimp only [bad] at bound
  unfold indexDriftOn
  omega

/-- The state of a quorum call: the state of its run after caching the slot. -/
def QuorumCall.state {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (call : QuorumCall run) : ForkedBeaconState preset :=
  ⟨call.before.fork, call.cached⟩

open Classical in
/-- Accountable safety across a split at `x`, counted by index.

A finalized checkpoint of the left run conflicts with a right field at its epoch or later.

Then a quorum call of each run, between the two epochs, bounds a set of indices of `x`.

The set is chosen from the two target epochs, and holds unslashed indices active at `x`.

The bound is three times the stake of its accountable indices, plus the drift at each call.

Otherwise SHA-256 collides in a root of the runs, or a root is zero.

Accountable here means attributable, not slashable in protocol.

The votes name one validator only if the checks of signatures and of key registrations are sound.

Those checks are BLS before PQ, STARK from PQ, and the source address of each registration.

This premise is on the checks that the runs applied, not a hypothesis of the statement.

Neither tail is kept on one side of PQ, and no assumption on keys is made. -/
theorem accountable_safety_across_pq {g x a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- Each run weighs its active indices above 1.5 increments at epoch calls after epoch 1.
    --
    -- This holds through epoch `j.epoch + 1`.
    (enoughA : EnoughIndexStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughIndexStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    -- The reference set of each pair of target epochs holds unslashed indices active at `x`.
    (reference : Nat → Nat → Finset ValidatorIndex)
    (referenceSubset : ∀ e f, reference e f ⊆ unslashedIndices x.state) :
    -- A quorum call of the left run and one of the right run target epochs between the two.
    (∃ (one : QuorumCall (shared.append left)) (two : QuorumCall (shared.append right)),
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      let r := reference one.target.epoch.toNat two.target.epoch.toNat
      -- An accountable index has matching votes from the left finalized epoch on.
      --
      -- Otherwise a tail slashes it.
      Models.stake (indexWeight x.state) r ≤
        3 * Models.stake (indexWeight x.state) (r.filter
          (AccountableAtFrom shared left right a.state.finalizedCheckpoint.epoch.toNat)) +
          indexDriftOn r x one.state + indexDriftOn r x two.state) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  have starts := conflict_starts shared left right _ j ordered conflict
  rcases view_conflicting_fields_quorum_indices (shared.append left) (shared.append right)
      parameters genesis .realized .realized j field ordered conflict with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have bound := view_pair_index_bound shared left right parameters genesis starts enoughA
      enoughB (va := .realized) (vb := .realized) trivial trivial one two lowerOne lowerTwo
      upperOne upperTwo overlap (reference one.target.epoch.toNat two.target.epoch.toNat)
      (referenceSubset _ _)
    obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩
  · exact .inr hashes

end EthLib.Consensus.DirectSafety
